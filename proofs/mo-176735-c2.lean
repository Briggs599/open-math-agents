import OMAStatements.S_mo_176735_c2
import Mathlib

/-!
Proof of `mo-176735-c2`.

Write `d u` for the degree, `h` for the largest dual Cheeger ratio and `r` for the largest
normalized Laplacian eigenvalue.

* `r` is the supremum of the Rayleigh quotient of the symmetric operator
  `I - D^{-1/2} A D^{-1/2}` on `EuclideanSpace ℝ V`; it is an eigenvalue, and every eigenvalue is
  a Rayleigh quotient, so `r` is the greatest element of the spectrum.
* `2 h ≤ r`: test the Rayleigh quotient on `x u = √(d u) σ u`, where `σ = 1` on `s`, `-1` on `t`.
* `r ≤ 1 + √(1 - (1 - h)^2)`: trivial if `r ≤ 1`. Otherwise take an eigenvector `f`,
  put `g = f / √d`, `p = max g 0`, `m = max (-g) 0`, `W = ∑ d g^2`. The eigen-equation gives
  `∑_{u~v} (g u + g v)^2 = (4 - 2 r) W` (ordered pairs). A peeling induction on the support
  (the Lovász-extension form of the sweep argument, applied to the sets `{p^2 ≥ τ}`, `{m^2 ≥ τ}`)
  gives `2 (1 - h) W ≤ Y := ∑_{u~v} (|p_u^2 - m_v^2| + |m_u^2 - p_v^2|)`.
  Cauchy-Schwarz gives `Y^2 ≤ A B` with `A = ∑ ((p_u - m_v)^2 + (m_u - p_v)^2) ≤ (4 - 2r) W`
  and `A + B = 4 W`, hence `(1 - h)^2 ≤ r (2 - r)`, i.e. `(r - 1)^2 ≤ 1 - (1 - h)^2`.
-/

namespace OMA.mo176735c2_proof

open Finset OMA.S_mo_176735_c2

section general

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sum over ordered adjacent pairs. -/
noncomputable def Es (F : V → V → ℝ) : ℝ := ∑ u, ∑ v, if G.Adj u v then F u v else 0

lemma Es_swap (F : V → V → ℝ) : Es G F = Es G (fun u v => F v u) := by
  unfold Es
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · have h' : G.Adj v u := h.symm
    rw [if_pos h, if_pos h']
  · have h' : ¬ G.Adj v u := fun h' => h h'.symm
    rw [if_neg h, if_neg h']

lemma Es_add (F H : V → V → ℝ) :
    Es G (fun u v => F u v + H u v) = Es G F + Es G H := by
  unfold Es
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma Es_sub (F H : V → V → ℝ) :
    Es G (fun u v => F u v - H u v) = Es G F - Es G H := by
  unfold Es
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma Es_smul (c : ℝ) (F : V → V → ℝ) : Es G (fun u v => c * F u v) = c * Es G F := by
  unfold Es
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma Es_mono {F H : V → V → ℝ} (h : ∀ u v, G.Adj u v → F u v ≤ H u v) : Es G F ≤ Es G H := by
  unfold Es
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  split_ifs with huv
  · exact h u v huv
  · exact le_refl _

lemma Es_congr {F H : V → V → ℝ} (h : ∀ u v, G.Adj u v → F u v = H u v) : Es G F = Es G H :=
  le_antisymm (Es_mono G fun u v huv => (h u v huv).le) (Es_mono G fun u v huv => (h u v huv).ge)

lemma Es_zero : Es G (fun _ _ => (0:ℝ)) = 0 := by
  unfold Es
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split_ifs <;> rfl

lemma Es_nonneg {F : V → V → ℝ} (h : ∀ u v, G.Adj u v → 0 ≤ F u v) : 0 ≤ Es G F :=
  (Es_zero G).symm.le.trans (Es_mono G h)

lemma degR_eq (u : V) : degR G u = ∑ v, if G.Adj u v then (1:ℝ) else 0 := by
  simp only [degR, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma deg_nonneg (u : V) : 0 ≤ degR G u := Nat.cast_nonneg _

lemma deg_pos {u v : V} (h : G.Adj u v) : 0 < degR G u := by
  unfold degR
  exact_mod_cast Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

lemma Es_left (F : V → ℝ) : Es G (fun u _ => F u) = ∑ u, degR G u * F u := by
  unfold Es
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [degR_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma Es_right (F : V → ℝ) : Es G (fun _ v => F v) = ∑ u, degR G u * F u := by
  rw [Es_swap]
  exact Es_left G F

lemma vol_eq (s : Finset V) : volR G s = ∑ u, degR G u * (if u ∈ s then (1:ℝ) else 0) := by
  unfold volR
  rw [← Fintype.sum_ite_mem s]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

lemma vol_nonneg (s : Finset V) : 0 ≤ volR G s :=
  Finset.sum_nonneg fun u _ => deg_nonneg G u

lemma cross_eq (s t : Finset V) : crossR G s t =
    Es G (fun u v => (if u ∈ s then (1:ℝ) else 0) * (if v ∈ t then (1:ℝ) else 0)) := by
  unfold crossR Es
  rw [← Fintype.sum_ite_mem s]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ s
  · rw [if_pos hu]
    have hc : (((t.filter (fun v => G.Adj u v)).card : ℕ) : ℝ) =
        ∑ v ∈ t, (if G.Adj u v then (1:ℝ) else 0) := by
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hc, ← Fintype.sum_ite_mem t]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ t <;> by_cases h : G.Adj u v <;> simp [hu, hv, h]
  · rw [if_neg hu]
    symm
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [hu]

lemma cross_nonneg (s t : Finset V) : 0 ≤ crossR G s t :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma cross_comm (s t : Finset V) : crossR G s t = crossR G t s := by
  rw [cross_eq, cross_eq, Es_swap]
  apply Es_congr
  intro u v _
  ring

lemma cross_le_vol (s t : Finset V) : crossR G s t ≤ volR G s := by
  rw [cross_eq, vol_eq, ← Es_left G (fun u => if u ∈ s then (1:ℝ) else 0)]
  apply Es_mono
  intro u v _
  split_ifs <;> norm_num

/-! ### The dual Cheeger constant -/

lemma exists_h (hE : ∃ u v, G.Adj u v) : ∃ h, IsGreatest (ratios G) h := by
  have hfin : (ratios G).Finite := by
    have hsub : ratios G ⊆ (fun q : Finset V × Finset V =>
        2 * crossR G q.1 q.2 / (volR G q.1 + volR G q.2)) '' Set.univ := by
      rintro x ⟨s, t, -, -, rfl⟩
      exact ⟨(s, t), Set.mem_univ _, rfl⟩
    exact (Set.finite_univ.image _).subset hsub
  have hne : (ratios G).Nonempty := by
    obtain ⟨u, v, huv⟩ := hE
    refine ⟨_, {u}, {v}, Finset.disjoint_singleton.2 huv.ne, ?_, rfl⟩
    unfold volR
    rw [Finset.sum_singleton, Finset.sum_singleton]
    have h1 := deg_pos G huv
    have h2 := deg_nonneg G v
    linarith
  exact ⟨sSup (ratios G), hne.csSup_mem hfin, fun x hx => le_csSup hfin.bddAbove hx⟩

lemma hh_of (h : ℝ) (hG : IsGreatest (ratios G) h) (s t : Finset V) (hst : Disjoint s t) :
    2 * crossR G s t ≤ h * (volR G s + volR G t) := by
  have hvs := vol_nonneg G s
  have hvt := vol_nonneg G t
  rcases (add_nonneg hvs hvt).lt_or_eq with hpos | hzero
  · have := hG.2 ⟨s, t, hst, hpos, rfl⟩
    rwa [div_le_iff₀ hpos] at this
  · have h1 := cross_le_vol G s t
    have h0 := cross_nonneg G s t
    rw [← hzero, mul_zero]
    linarith

lemma h_le_one (h : ℝ) (hG : IsGreatest (ratios G) h) : h ≤ 1 := by
  obtain ⟨s, t, _, hpos, rfl⟩ := hG.1
  rw [div_le_one hpos]
  have h1 := cross_le_vol G s t
  have h2 := cross_le_vol G t s
  rw [cross_comm G t s] at h2
  linarith

/-! ### Peeling (sweep) lemma -/

/-- Indicator of the support of `a`. -/
noncomputable def ind (a : V → ℝ) (u : V) : ℝ := if a u = 0 then 0 else 1

/-- Lower every positive value of `a` by `τ`. -/
noncomputable def shift (τ : ℝ) (a : V → ℝ) (u : V) : ℝ := a u - τ * ind a u

lemma ind_eq (a : V → ℝ) (u : V) :
    ind a u = if u ∈ Finset.univ.filter (fun w => a w ≠ 0) then 1 else 0 := by
  by_cases hu : a u = 0 <;> simp [ind, hu]

lemma abs_shift (τ x y i j : ℝ)
    (hi : (i = 0 ∧ x = 0) ∨ (i = 1 ∧ τ ≤ x)) (hj : (j = 0 ∧ y = 0) ∨ (j = 1 ∧ τ ≤ y))
    (hτ : 0 ≤ τ) :
    |x - y| = τ * (i + j - 2 * (i * j)) + |(x - τ * i) - (y - τ * j)| := by
  have kp : ∀ z : ℝ, 0 ≤ z → |z| = z := fun z hz => abs_of_nonneg hz
  have kn : ∀ z : ℝ, z ≤ 0 → |z| = -z := fun z hz => abs_of_nonpos hz
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, hx⟩ <;> rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, hy⟩
  · simp
  · rw [kn ((0:ℝ) - y) (by linarith), kn ((0:ℝ) - τ * 0 - (y - τ * 1)) (by linarith)]
    ring
  · rw [kp (x - (0:ℝ)) (by linarith), kp (x - τ * 1 - ((0:ℝ) - τ * 0)) (by linarith)]
    ring
  · rw [show x - τ * 1 - (y - τ * 1) = x - y by ring]
    ring

lemma peel_zero (h : ℝ) (a b : V → ℝ) (hz : ∀ u, a u = 0 ∧ b u = 0) :
    2 * (1 - h) * ∑ u, degR G u * (a u + b u) ≤
      Es G (fun u v => |a u - b v| + |b u - a v|) := by
  have h1 : ∑ u, degR G u * (a u + b u) = 0 :=
    Finset.sum_eq_zero fun u _ => by rw [(hz u).1, (hz u).2]; ring
  have h2 : Es G (fun u v => |a u - b v| + |b u - a v|) = 0 := by
    rw [← Es_zero G]
    apply Es_congr
    intro u v _
    rw [(hz u).1, (hz u).2, (hz v).1, (hz v).2]
    simp
  rw [h1, h2, mul_zero]

lemma peel (h : ℝ)
    (hh : ∀ s t : Finset V, Disjoint s t → 2 * crossR G s t ≤ h * (volR G s + volR G t)) :
    ∀ n : ℕ, ∀ a b : V → ℝ, (Finset.univ.filter (fun u => a u + b u ≠ 0)).card ≤ n →
      (∀ u, 0 ≤ a u) → (∀ u, 0 ≤ b u) → (∀ u, a u = 0 ∨ b u = 0) →
      2 * (1 - h) * ∑ u, degR G u * (a u + b u) ≤
        Es G (fun u v => |a u - b v| + |b u - a v|) := by
  intro n
  induction n with
  | zero =>
    intro a b hc ha hb _
    apply peel_zero G h a b
    intro u
    have hu : a u + b u = 0 := by
      by_contra hne
      have hmem : u ∈ Finset.univ.filter (fun u => a u + b u ≠ 0) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
      have := Finset.card_pos.2 ⟨u, hmem⟩
      omega
    exact ⟨by linarith [ha u, hb u], by linarith [ha u, hb u]⟩
  | succ n ih =>
    intro a b hc ha hb hab
    by_cases hS : ∃ u, a u + b u ≠ 0
    swap
    · apply peel_zero G h a b
      intro u
      have hu : a u + b u = 0 := by
        by_contra hne
        exact hS ⟨u, hne⟩
      exact ⟨by linarith [ha u, hb u], by linarith [ha u, hb u]⟩
    obtain ⟨w, hw⟩ := hS
    have hwS : w ∈ Finset.univ.filter (fun u => a u + b u ≠ 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩
    obtain ⟨u0, hu0S, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun u => a u + b u ≠ 0)) (fun u => a u + b u) ⟨w, hwS⟩
    obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = a u0 + b u0 := ⟨_, rfl⟩
    have hτ : 0 < τ := by
      rw [hτdef]
      exact lt_of_le_of_ne (add_nonneg (ha u0) (hb u0)) (Ne.symm (Finset.mem_filter.1 hu0S).2)
    have hageτ : ∀ u, a u ≠ 0 → τ ≤ a u := by
      intro u hu
      have hbu : b u = 0 := (hab u).resolve_left hu
      have huS : u ∈ Finset.univ.filter (fun u => a u + b u ≠ 0) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hbu, add_zero]; exact hu⟩
      have := hmin u huS
      rw [hbu, add_zero] at this
      linarith
    have hbgeτ : ∀ u, b u ≠ 0 → τ ≤ b u := by
      intro u hu
      have hau : a u = 0 := (hab u).resolve_right hu
      have huS : u ∈ Finset.univ.filter (fun u => a u + b u ≠ 0) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hau, zero_add]; exact hu⟩
      have := hmin u huS
      rw [hau, zero_add] at this
      linarith
    have I1 : ∀ u, (ind a u = 0 ∧ a u = 0) ∨ (ind a u = 1 ∧ τ ≤ a u) := by
      intro u
      by_cases hu : a u = 0
      · left; exact ⟨by simp [ind, hu], hu⟩
      · right; exact ⟨by simp [ind, hu], hageτ u hu⟩
    have I2 : ∀ u, (ind b u = 0 ∧ b u = 0) ∨ (ind b u = 1 ∧ τ ≤ b u) := by
      intro u
      by_cases hu : b u = 0
      · left; exact ⟨by simp [ind, hu], hu⟩
      · right; exact ⟨by simp [ind, hu], hbgeτ u hu⟩
    have hna : ∀ u, 0 ≤ shift τ a u := by
      intro u
      rcases I1 u with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [shift, h1] <;> linarith
    have hnb : ∀ u, 0 ≤ shift τ b u := by
      intro u
      rcases I2 u with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [shift, h1] <;> linarith
    have hza : ∀ u, a u = 0 → shift τ a u = 0 := by
      intro u hu
      simp [shift, ind, hu]
    have hzb : ∀ u, b u = 0 → shift τ b u = 0 := by
      intro u hu
      simp [shift, ind, hu]
    have hdisj : ∀ u, shift τ a u = 0 ∨ shift τ b u = 0 := by
      intro u
      rcases hab u with h1 | h1
      · exact Or.inl (hza u h1)
      · exact Or.inr (hzb u h1)
    have hsub : Finset.univ.filter (fun u => shift τ a u + shift τ b u ≠ 0) ⊆
        (Finset.univ.filter (fun u => a u + b u ≠ 0)).erase u0 := by
      intro u hu
      have hne := (Finset.mem_filter.1 hu).2
      rw [Finset.mem_erase]
      constructor
      · intro heq
        apply hne
        rw [heq]
        rcases hab u0 with h1 | h1
        · have hb0 : b u0 = τ := by rw [hτdef, h1, zero_add]
          have hb0' : b u0 ≠ 0 := by rw [hb0]; exact hτ.ne'
          have hib : ind b u0 = 1 := by simp [ind, hb0']
          rw [hza u0 h1, shift, hib, hb0]
          ring
        · have ha0 : a u0 = τ := by rw [hτdef, h1, add_zero]
          have ha0' : a u0 ≠ 0 := by rw [ha0]; exact hτ.ne'
          have hia : ind a u0 = 1 := by simp [ind, ha0']
          rw [hzb u0 h1, shift, hia, ha0]
          ring
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => hne ?_⟩
        have h3 : a u = 0 := by linarith [ha u, hb u]
        have h4 : b u = 0 := by linarith [ha u, hb u]
        rw [hza u h3, hzb u h4, add_zero]
    have hcard : (Finset.univ.filter (fun u => shift τ a u + shift τ b u ≠ 0)).card ≤ n := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu0S] at h1
      omega
    have hIH := ih (shift τ a) (shift τ b) hcard hna hnb hdisj
    -- decomposition of the edge sum
    have hY : Es G (fun u v => |a u - b v| + |b u - a v|) =
        τ * Es G (fun u v => (ind a u + ind b v - 2 * (ind a u * ind b v)) +
          (ind b u + ind a v - 2 * (ind b u * ind a v))) +
        Es G (fun u v => |shift τ a u - shift τ b v| + |shift τ b u - shift τ a v|) := by
      rw [← Es_smul, ← Es_add]
      apply Es_congr
      intro u v _
      rw [abs_shift τ (a u) (b v) (ind a u) (ind b v) (I1 u) (I2 v) hτ.le,
        abs_shift τ (b u) (a v) (ind b u) (ind a v) (I2 u) (I1 v) hτ.le]
      simp only [shift]
      ring
    have hW : ∑ u, degR G u * (a u + b u) =
        τ * ∑ u, degR G u * (ind a u + ind b u) +
          ∑ u, degR G u * (shift τ a u + shift τ b u) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [shift]
      ring
    -- the sets
    have e1 : Es G (fun u _ => ind a u) = volR G (Finset.univ.filter (fun w => a w ≠ 0)) := by
      rw [Es_left, vol_eq]
      exact Finset.sum_congr rfl fun u _ => by rw [ind_eq]
    have e2 : Es G (fun u _ => ind b u) = volR G (Finset.univ.filter (fun w => b w ≠ 0)) := by
      rw [Es_left, vol_eq]
      exact Finset.sum_congr rfl fun u _ => by rw [ind_eq]
    have e3 : Es G (fun _ v => ind b v) = volR G (Finset.univ.filter (fun w => b w ≠ 0)) := by
      rw [Es_right, vol_eq]
      exact Finset.sum_congr rfl fun u _ => by rw [ind_eq]
    have e4 : Es G (fun _ v => ind a v) = volR G (Finset.univ.filter (fun w => a w ≠ 0)) := by
      rw [Es_right, vol_eq]
      exact Finset.sum_congr rfl fun u _ => by rw [ind_eq]
    have e5 : Es G (fun u v => ind a u * ind b v) = crossR G (Finset.univ.filter (fun w => a w ≠ 0))
        (Finset.univ.filter (fun w => b w ≠ 0)) := by
      rw [cross_eq]
      apply Es_congr
      intro u v _
      rw [ind_eq, ind_eq]
    have e6 : Es G (fun u v => ind b u * ind a v) = crossR G (Finset.univ.filter (fun w => b w ≠ 0))
        (Finset.univ.filter (fun w => a w ≠ 0)) := by
      rw [cross_eq]
      apply Es_congr
      intro u v _
      rw [ind_eq, ind_eq]
    have hq : Es G (fun u v => (ind a u + ind b v - 2 * (ind a u * ind b v)) +
          (ind b u + ind a v - 2 * (ind b u * ind a v))) =
        2 * (volR G (Finset.univ.filter (fun w => a w ≠ 0)) +
          volR G (Finset.univ.filter (fun w => b w ≠ 0))) -
        4 * crossR G (Finset.univ.filter (fun w => a w ≠ 0))
          (Finset.univ.filter (fun w => b w ≠ 0)) := by
      rw [Es_add, Es_sub, Es_sub, Es_add, Es_add, Es_smul, Es_smul, e1, e2, e3, e4, e5, e6,
        cross_comm G (Finset.univ.filter (fun w => b w ≠ 0))]
      ring
    have hWP : ∑ u, degR G u * (ind a u + ind b u) =
        volR G (Finset.univ.filter (fun w => a w ≠ 0)) +
          volR G (Finset.univ.filter (fun w => b w ≠ 0)) := by
      rw [vol_eq, vol_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ind_eq, ind_eq]
      ring
    have hPN : Disjoint (Finset.univ.filter (fun w => a w ≠ 0))
        (Finset.univ.filter (fun w => b w ≠ 0)) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      have h1 := (Finset.mem_filter.1 hu).2
      have h2 := (Finset.mem_filter.1 hu').2
      rcases hab u with h3 | h3
      · exact h1 h3
      · exact h2 h3
    have hhPN := mul_le_mul_of_nonneg_left (hh _ _ hPN) hτ.le
    rw [hY, hW, hq, hWP]
    linarith

/-! ### Elementary real inequalities -/

lemma pm_sq (x : ℝ) : max x 0 ^ 2 + max (-x) 0 ^ 2 = x ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (show -x ≤ 0 by linarith)]
    ring
  · rw [max_eq_right hx, max_eq_left (show 0 ≤ -x by linarith)]
    ring

lemma pm_zero (x : ℝ) : max x 0 ^ 2 = 0 ∨ max (-x) 0 ^ 2 = 0 := by
  rcases le_total 0 x with hx | hx
  · right
    simp [max_eq_right (show -x ≤ 0 by linarith)]
  · left
    simp [max_eq_right hx]

lemma pm_ineq (x y : ℝ) :
    (max x 0 - max (-y) 0) ^ 2 + (max (-x) 0 - max y 0) ^ 2 ≤ (x + y) ^ 2 := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_left hx, max_eq_right (show -y ≤ 0 by linarith),
      max_eq_right (show -x ≤ 0 by linarith), max_eq_left hy]
    nlinarith [mul_nonneg hx hy]
  · rw [max_eq_left hx, max_eq_left (show 0 ≤ -y by linarith),
      max_eq_right (show -x ≤ 0 by linarith), max_eq_right hy]
    nlinarith
  · rw [max_eq_right hx, max_eq_right (show -y ≤ 0 by linarith),
      max_eq_left (show 0 ≤ -x by linarith), max_eq_left hy]
    nlinarith
  · rw [max_eq_right hx, max_eq_left (show 0 ≤ -y by linarith),
      max_eq_left (show 0 ≤ -x by linarith), max_eq_right hy]
    nlinarith [mul_nonneg (neg_nonneg.2 hx) (neg_nonneg.2 hy)]

lemma pm_sum (x y : ℝ) :
    (max x 0 - max (-y) 0) ^ 2 + (max (-x) 0 - max y 0) ^ 2 +
      ((max x 0 + max (-y) 0) ^ 2 + (max (-x) 0 + max y 0) ^ 2) = 2 * (x ^ 2 + y ^ 2) := by
  have h1 := pm_sq x
  have h2 := pm_sq y
  nlinarith [h1, h2]

lemma absq (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) : |P ^ 2 - Q ^ 2| = |P - Q| * (P + Q) := by
  rw [show P ^ 2 - Q ^ 2 = (P - Q) * (P + Q) by ring, abs_mul, abs_of_nonneg (add_nonneg hP hQ)]

/-! ### Cauchy-Schwarz over the bipartite double cover -/

/-- First Cauchy-Schwarz factor, indexed by an ordered pair and a sheet. -/
noncomputable def cs1 (p m : V → ℝ) (x : (V × V) × Bool) : ℝ :=
  if G.Adj x.1.1 x.1.2 then (if x.2 then |p x.1.1 - m x.1.2| else |m x.1.1 - p x.1.2|) else 0

/-- Second Cauchy-Schwarz factor. -/
noncomputable def cs2 (p m : V → ℝ) (x : (V × V) × Bool) : ℝ :=
  if G.Adj x.1.1 x.1.2 then (if x.2 then p x.1.1 + m x.1.2 else m x.1.1 + p x.1.2) else 0

lemma Es_bool (F1 F2 : V → V → ℝ) :
    ∑ x : (V × V) × Bool, (if G.Adj x.1.1 x.1.2 then
      (if x.2 then F1 x.1.1 x.1.2 else F2 x.1.1 x.1.2) else 0) =
    Es G (fun u v => F1 u v + F2 u v) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  unfold Es
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v <;> simp [h]

lemma cs_lemma (p m : V → ℝ) (hp : ∀ u, 0 ≤ p u) (hm : ∀ u, 0 ≤ m u) :
    (Es G (fun u v => |p u ^ 2 - m v ^ 2| + |m u ^ 2 - p v ^ 2|)) ^ 2 ≤
      Es G (fun u v => (p u - m v) ^ 2 + (m u - p v) ^ 2) *
        Es G (fun u v => (p u + m v) ^ 2 + (m u + p v) ^ 2) := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (cs1 G p m) (cs2 G p m)
  have e1 : ∑ x ∈ Finset.univ, cs1 G p m x * cs2 G p m x =
      Es G (fun u v => |p u ^ 2 - m v ^ 2| + |m u ^ 2 - p v ^ 2|) := by
    rw [← Es_bool]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold cs1 cs2
    split_ifs
    · exact (absq _ _ (hp _) (hm _)).symm
    · exact (absq _ _ (hm _) (hp _)).symm
    · ring
  have e2 : ∑ x ∈ Finset.univ, cs1 G p m x ^ 2 =
      Es G (fun u v => (p u - m v) ^ 2 + (m u - p v) ^ 2) := by
    rw [← Es_bool]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold cs1
    split_ifs
    · exact sq_abs _
    · exact sq_abs _
    · ring
  have e3 : ∑ x ∈ Finset.univ, cs2 G p m x ^ 2 =
      Es G (fun u v => (p u + m v) ^ 2 + (m u + p v) ^ 2) := by
    rw [← Es_bool]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold cs2
    split_ifs
    · rfl
    · rfl
    · ring
  rw [e1, e2, e3] at key
  exact key

/-! ### The operator -/

/-- The normalized Laplacian as a matrix. -/
noncomputable def Mx : Matrix V V ℝ := Matrix.of fun u v =>
  (if u = v then (1:ℝ) else 0) -
    (if G.Adj u v then 1 / (Real.sqrt (degR G u) * Real.sqrt (degR G v)) else 0)

/-- The normalized Laplacian on functions. -/
noncomputable def Tf (f : V → ℝ) (u : V) : ℝ :=
  f u - ∑ v : V, if G.Adj u v then f v / (Real.sqrt (degR G u) * Real.sqrt (degR G v)) else 0

lemma mulVec_eq (f : V → ℝ) : Matrix.mulVec (Mx G) f = Tf G f := by
  funext u
  show ∑ v, Mx G u v * f v = Tf G f u
  have hterm : ∀ v, Mx G u v * f v = (if u = v then f v else 0) -
      (if G.Adj u v then f v / (Real.sqrt (degR G u) * Real.sqrt (degR G v)) else 0) := by
    intro v
    simp only [Mx, Matrix.of_apply]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_univ u)]
  rfl

lemma sum_mul_Tf (c f : V → ℝ) : ∑ u, c u * Tf G f u = ∑ u, c u * f u -
    Es G (fun u v => c u * f v / (Real.sqrt (degR G u) * Real.sqrt (degR G v))) := by
  unfold Tf Es
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma T_apply (x : EuclideanSpace ℝ V) (u : V) :
    (Matrix.toEuclideanLin (Mx G) x) u = Tf G (WithLp.ofLp x) u := by
  rw [← mulVec_eq]
  rfl

lemma inner_eq (x y : EuclideanSpace ℝ V) : inner ℝ x y = ∑ u, x u * y u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

lemma T_symm : (Matrix.toEuclideanLin (Mx G)).IsSymmetric := by
  intro x y
  rw [inner_eq, inner_eq]
  simp only [T_apply]
  rw [show ∑ u, Tf G (WithLp.ofLp x) u * y u = ∑ u, y u * Tf G (WithLp.ofLp x) u from
    Finset.sum_congr rfl fun u _ => mul_comm _ _]
  rw [sum_mul_Tf, sum_mul_Tf]
  congr 1
  · exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  · rw [Es_swap]
    apply Es_congr
    intro u v _
    ring

/-- Supremum of the Rayleigh quotient. -/
noncomputable def rsup : ℝ :=
  ⨆ x : { x : EuclideanSpace ℝ V // x ≠ 0 },
    RCLike.re (inner ℝ (Matrix.toEuclideanLin (Mx G) x) (x : EuclideanSpace ℝ V)) /
      ‖(x : EuclideanSpace ℝ V)‖ ^ 2

lemma rq_bdd : BddAbove (Set.range fun x : { x : EuclideanSpace ℝ V // x ≠ 0 } =>
    RCLike.re (inner ℝ (Matrix.toEuclideanLin (Mx G) x) (x : EuclideanSpace ℝ V)) /
      ‖(x : EuclideanSpace ℝ V)‖ ^ 2) := by
  refine ⟨‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Mx G))‖, ?_⟩
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  have hpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  show RCLike.re (inner ℝ (Matrix.toEuclideanLin (Mx G) x) x) / ‖x‖ ^ 2 ≤ _
  rw [div_le_iff₀ hpos]
  have h1 : RCLike.re (inner ℝ (Matrix.toEuclideanLin (Mx G) x) x) ≤
      ‖Matrix.toEuclideanLin (Mx G) x‖ * ‖x‖ := by
    rw [show ∀ z : ℝ, RCLike.re z = z from fun z => rfl]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have h2 := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Mx G))).le_opNorm x
  rw [LinearMap.coe_toContinuousLinearMap'] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
  nlinarith [h1, h3]

lemma spec_le (μ : ℝ) (hμ : μ ∈ normalizedSpectrum G) : μ ≤ rsup G := by
  obtain ⟨f, hf0, hf⟩ := hμ
  have hx : (WithLp.toLp 2 f : EuclideanSpace ℝ V) ≠ 0 := by
    intro h0
    apply hf0
    funext u
    have := congrArg (fun z : EuclideanSpace ℝ V => z u) h0
    simpa using this
  have hTx : ∀ u, (Matrix.toEuclideanLin (Mx G) (WithLp.toLp 2 f)) u =
      μ * (WithLp.toLp 2 f : EuclideanSpace ℝ V) u := by
    intro u
    rw [T_apply]
    exact hf u
  have hin : inner ℝ (Matrix.toEuclideanLin (Mx G) (WithLp.toLp 2 f))
      (WithLp.toLp 2 f : EuclideanSpace ℝ V) = μ * ‖(WithLp.toLp 2 f : EuclideanSpace ℝ V)‖ ^ 2 := by
    rw [inner_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hTx]
    ring
  have hq : RCLike.re (inner ℝ (Matrix.toEuclideanLin (Mx G) (WithLp.toLp 2 f))
      (WithLp.toLp 2 f : EuclideanSpace ℝ V)) /
        ‖(WithLp.toLp 2 f : EuclideanSpace ℝ V)‖ ^ 2 = μ := by
    rw [show ∀ z : ℝ, RCLike.re z = z from fun z => rfl, hin, mul_div_assoc,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)), mul_one]
  rw [← hq]
  exact le_ciSup (rq_bdd G) ⟨WithLp.toLp 2 f, hx⟩

lemma rsup_mem [Nonempty V] : rsup G ∈ normalizedSpectrum G := by
  obtain ⟨u1⟩ := ‹Nonempty V›
  haveI : Nontrivial (EuclideanSpace ℝ V) := ⟨⟨0, WithLp.toLp 2 (fun _ => (1:ℝ)), by
    intro h0
    have := congrArg (fun z : EuclideanSpace ℝ V => z u1) h0
    simp at this⟩⟩
  have hev := (T_symm G).hasEigenvalue_iSup_of_finiteDimensional
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  have hTv := hv.apply_eq_smul
  have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.1 hv).2
  refine ⟨WithLp.ofLp v, ?_, ?_⟩
  · intro h0
    apply hv0
    ext u
    have := congrFun h0 u
    simpa using this
  · intro u
    have := congrArg (fun z : EuclideanSpace ℝ V => z u) hTv
    simp only [T_apply, PiLp.smul_apply, smul_eq_mul] at this
    exact this

/-! ### Lower bound -/

lemma lower (h : ℝ) (hG : IsGreatest (ratios G) h) : 2 * h ≤ rsup G := by
  obtain ⟨s, t, hst, hpos, rfl⟩ := hG.1
  obtain ⟨σ, hσ⟩ : ∃ σ : V → ℝ, ∀ u,
      σ u = (if u ∈ s then (1:ℝ) else 0) - (if u ∈ t then (1:ℝ) else 0) := ⟨_, fun u => rfl⟩
  have hσ2 : ∀ u, σ u ^ 2 = (if u ∈ s then (1:ℝ) else 0) + (if u ∈ t then (1:ℝ) else 0) := by
    intro u
    rw [hσ]
    by_cases hs : u ∈ s
    · have ht : u ∉ t := Finset.disjoint_left.1 hst hs
      norm_num [hs, ht]
    · by_cases ht : u ∈ t <;> norm_num [hs, ht]
  have hdσ : ∑ u, degR G u * σ u ^ 2 = volR G s + volR G t := by
    rw [vol_eq, vol_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hσ2]
    ring
  obtain ⟨x, hxu⟩ : ∃ x : EuclideanSpace ℝ V, ∀ u, x u = Real.sqrt (degR G u) * σ u :=
    ⟨WithLp.toLp 2 (fun u => Real.sqrt (degR G u) * σ u), fun u => rfl⟩
  have hnorm : ‖x‖ ^ 2 = volR G s + volR G t := by
    rw [EuclideanSpace.real_norm_sq_eq, ← hdσ]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hxu, mul_pow, Real.sq_sqrt (deg_nonneg G u)]
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 : 0 < ‖x‖ ^ 2 := by rw [hnorm]; exact hpos
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hin : inner ℝ (Matrix.toEuclideanLin (Mx G) x) x =
      (volR G s + volR G t) - Es G (fun u v => σ u * σ v) := by
    rw [inner_eq]
    simp only [T_apply]
    rw [show ∑ u, Tf G (WithLp.ofLp x) u * x u = ∑ u, x u * Tf G (WithLp.ofLp x) u from
      Finset.sum_congr rfl fun u _ => mul_comm _ _]
    rw [sum_mul_Tf]
    congr 1
    · rw [← hnorm, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun u _ => (sq _).symm
    · apply Es_congr
      intro u v huv
      have h1 : Real.sqrt (degR G u) ≠ 0 := Real.sqrt_ne_zero'.2 (deg_pos G huv)
      have h2 : Real.sqrt (degR G v) ≠ 0 := Real.sqrt_ne_zero'.2 (deg_pos G huv.symm)
      rw [hxu, hxu, div_eq_iff (mul_ne_zero h1 h2)]
      ring
  have hpt : ∀ u v, G.Adj u v →
      4 * ((if u ∈ s then (1:ℝ) else 0) * (if v ∈ t then (1:ℝ) else 0) +
        (if u ∈ t then (1:ℝ) else 0) * (if v ∈ s then (1:ℝ) else 0)) ≤ (σ u - σ v) ^ 2 := by
    intro u v _
    have cls : ∀ w, (w ∈ s ∧ w ∉ t) ∨ (w ∉ s ∧ w ∈ t) ∨ (w ∉ s ∧ w ∉ t) := by
      intro w
      by_cases hs : w ∈ s
      · exact Or.inl ⟨hs, Finset.disjoint_left.1 hst hs⟩
      · by_cases ht : w ∈ t
        · exact Or.inr (Or.inl ⟨hs, ht⟩)
        · exact Or.inr (Or.inr ⟨hs, ht⟩)
    rw [hσ u, hσ v]
    rcases cls u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases cls v with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      norm_num [h1, h2, h3, h4]
  have hcross : 8 * crossR G s t ≤ Es G (fun u v => (σ u - σ v) ^ 2) := by
    have e : Es G (fun u v => 4 * ((if u ∈ s then (1:ℝ) else 0) * (if v ∈ t then (1:ℝ) else 0) +
        (if u ∈ t then (1:ℝ) else 0) * (if v ∈ s then (1:ℝ) else 0))) = 8 * crossR G s t := by
      rw [Es_smul, Es_add, ← cross_eq, ← cross_eq, cross_comm G t s]
      ring
    rw [← e]
    exact Es_mono G hpt
  have hsq : Es G (fun u v => (σ u - σ v) ^ 2) = Es G (fun u _ => σ u ^ 2) +
      Es G (fun _ v => σ v ^ 2) - 2 * Es G (fun u v => σ u * σ v) := by
    rw [← Es_smul, ← Es_add, ← Es_sub]
    apply Es_congr
    intro u v _
    ring
  have hEl : Es G (fun u _ => σ u ^ 2) = volR G s + volR G t := by
    rw [Es_left G (fun u => σ u ^ 2)]
    exact hdσ
  have hEr : Es G (fun _ v => σ v ^ 2) = volR G s + volR G t := by
    rw [Es_right G (fun u => σ u ^ 2)]
    exact hdσ
  have hrq : 2 * (2 * crossR G s t / (volR G s + volR G t)) ≤
      RCLike.re (inner ℝ (Matrix.toEuclideanLin (Mx G) x) x) / ‖x‖ ^ 2 := by
    rw [show ∀ z : ℝ, RCLike.re z = z from fun z => rfl, hin, hnorm, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hpos]
    linarith
  exact hrq.trans (le_ciSup (rq_bdd G) ⟨x, hx0⟩)

/-! ### Upper bound -/

lemma upper_core (h r : ℝ) (hG : IsGreatest (ratios G) h) (hr : 1 < r) (f : V → ℝ)
    (hf0 : f ≠ 0)
    (hf : ∀ u, f u - (∑ v : V, if G.Adj u v then
      f v / (Real.sqrt (degR G u) * Real.sqrt (degR G v)) else 0) = r * f u) :
    r ≤ 1 + Real.sqrt (1 - (1 - h) ^ 2) := by
  have hh := hh_of G h hG
  have h1 : h ≤ 1 := h_le_one G h hG
  have hiso : ∀ u, degR G u = 0 → f u = 0 := by
    intro u hu
    have hs : (∑ v : V, if G.Adj u v then
        f v / (Real.sqrt (degR G u) * Real.sqrt (degR G v)) else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => if_neg fun huv => (deg_pos G huv).ne' hu
    have h2 := hf u
    rw [hs, sub_zero] at h2
    have h3 : (r - 1) * f u = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact h4
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, ∀ u, g u = f u / Real.sqrt (degR G u) := ⟨_, fun u => rfl⟩
  have hfg : ∀ u, f u ^ 2 = degR G u * g u ^ 2 := by
    intro u
    rcases (deg_nonneg G u).lt_or_eq with hd | hd
    · have hd' : degR G u ≠ 0 := hd.ne'
      have e : degR G u * (f u ^ 2 / degR G u) = f u ^ 2 := by field_simp
      rw [hg, div_pow, Real.sq_sqrt hd.le, e]
    · rw [hiso u hd.symm, ← hd]
      ring
  have hgg : ∀ u v, G.Adj u v →
      f u * f v / (Real.sqrt (degR G u) * Real.sqrt (degR G v)) = g u * g v := by
    intro u v _
    rw [hg, hg, div_mul_div_comm]
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = ∑ u, degR G u * g u ^ 2 := ⟨_, rfl⟩
  have hsumf : ∑ u, f u * f u = W := by
    rw [hWdef]
    exact Finset.sum_congr rfl fun u _ => by rw [← sq, hfg]
  have heig : W - Es G (fun u v => g u * g v) = r * W := by
    have hT : ∑ u, f u * Tf G f u = r * ∑ u, f u * f u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [show Tf G f u = r * f u from hf u]
      ring
    rw [sum_mul_Tf, Es_congr G hgg, hsumf] at hT
    exact hT
  have hWpos : 0 < W := by
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hf0
    have hu' : f u ≠ 0 := by simpa using hu
    rw [← hsumf]
    exact lt_of_lt_of_le (mul_self_pos.2 hu')
      (Finset.single_le_sum (f := fun u => f u * f u) (fun i _ => mul_self_nonneg (f i))
        (Finset.mem_univ u))
  obtain ⟨p, hp⟩ : ∃ p : V → ℝ, ∀ u, p u = max (g u) 0 := ⟨_, fun u => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : V → ℝ, ∀ u, m u = max (-g u) 0 := ⟨_, fun u => rfl⟩
  have hp0 : ∀ u, 0 ≤ p u := fun u => by rw [hp]; exact le_max_right _ _
  have hm0 : ∀ u, 0 ≤ m u := fun u => by rw [hm]; exact le_max_right _ _
  have hpm : ∀ u, p u ^ 2 + m u ^ 2 = g u ^ 2 := fun u => by rw [hp, hm]; exact pm_sq (g u)
  have hpm0 : ∀ u, p u ^ 2 = 0 ∨ m u ^ 2 = 0 := fun u => by rw [hp, hm]; exact pm_zero (g u)
  have hpeel := peel G h hh _ (fun u => p u ^ 2) (fun u => m u ^ 2) le_rfl
    (fun u => sq_nonneg _) (fun u => sq_nonneg _) hpm0
  beta_reduce at hpeel
  have hWeq : ∑ u, degR G u * (p u ^ 2 + m u ^ 2) = W := by
    rw [hWdef]
    exact Finset.sum_congr rfl fun u _ => by rw [hpm]
  rw [hWeq] at hpeel
  have hCS := cs_lemma G p m hp0 hm0
  have hA : Es G (fun u v => (p u - m v) ^ 2 + (m u - p v) ^ 2) ≤
      Es G (fun u v => (g u + g v) ^ 2) := by
    apply Es_mono
    intro u v _
    rw [hp, hp, hm, hm]
    exact pm_ineq (g u) (g v)
  have hAB : Es G (fun u v => (p u - m v) ^ 2 + (m u - p v) ^ 2) +
      Es G (fun u v => (p u + m v) ^ 2 + (m u + p v) ^ 2) =
        2 * Es G (fun u v => g u ^ 2 + g v ^ 2) := by
    rw [← Es_add, ← Es_smul]
    apply Es_congr
    intro u v _
    rw [hp, hp, hm, hm]
    exact pm_sum (g u) (g v)
  have hE2 : Es G (fun u v => g u ^ 2 + g v ^ 2) = 2 * W := by
    rw [Es_add, Es_left G (fun u => g u ^ 2), Es_right G (fun u => g u ^ 2), ← hWdef]
    ring
  have hEsq : Es G (fun u v => (g u + g v) ^ 2) =
      Es G (fun u v => g u ^ 2 + g v ^ 2) + 2 * Es G (fun u v => g u * g v) := by
    rw [← Es_smul, ← Es_add]
    apply Es_congr
    intro u v _
    ring
  have hA0 : 0 ≤ Es G (fun u v => (p u - m v) ^ 2 + (m u - p v) ^ 2) :=
    Es_nonneg G fun u v _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  -- final algebra
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Es G (fun u v => (p u - m v) ^ 2 + (m u - p v) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = Es G (fun u v => (p u + m v) ^ 2 + (m u + p v) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = Es G (fun u v => |p u ^ 2 - m v ^ 2| + |m u ^ 2 - p v ^ 2|) :=
    ⟨_, rfl⟩
  rw [← hAdef, ← hBdef, ← hYdef] at hCS
  rw [← hYdef] at hpeel
  rw [← hAdef, hEsq, hE2] at hA
  rw [← hAdef, ← hBdef, hE2] at hAB
  rw [← hAdef] at hA0
  have hgg' : Es G (fun u v => g u * g v) = W - r * W := by linarith
  rw [hgg'] at hA
  -- hA : A ≤ 2 * W + 2 * (W - r * W); hAB : A + B = 2 * (2 * W)
  have hX : (4 - 2 * r) * W ≤ 2 * r * W := by nlinarith [mul_pos (sub_pos.2 hr) hWpos]
  have hXA : 0 ≤ ((4 - 2 * r) * W - A) * (2 * r * W - A) :=
    mul_nonneg (by linarith) (by linarith)
  have hB : B = 4 * W - A := by linarith
  have hABle : A * B ≤ (4 - 2 * r) * W * (2 * r * W) := by
    rw [hB]
    nlinarith [hXA]
  have hYn : 0 ≤ 2 * (1 - h) * W := by
    have := mul_nonneg (sub_nonneg.2 h1) hWpos.le
    linarith
  have hYsq : (2 * (1 - h) * W) * (2 * (1 - h) * W) ≤ Y * Y := mul_self_le_mul_self hYn hpeel
  have hfin : (2 * (1 - h) * W) * (2 * (1 - h) * W) ≤ (4 - 2 * r) * W * (2 * r * W) := by
    nlinarith [hYsq, hCS, hABle]
  have hW2 : 0 < 4 * (W * W) := by have := mul_pos hWpos hWpos; linarith
  have key : (1 - h) ^ 2 ≤ r * (2 - r) :=
    le_of_mul_le_mul_right (by nlinarith [hfin]) hW2
  have hsq : (r - 1) ^ 2 ≤ 1 - (1 - h) ^ 2 := by nlinarith [key]
  have := (le_abs_self (r - 1)).trans (Real.abs_le_sqrt hsq)
  linarith

/-! ### Assembly -/

theorem result : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∃ u v, G.Adj u v) →
    ∃ h r : ℝ, IsGreatest (ratios G) h ∧ IsGreatest (normalizedSpectrum G) r ∧
      2 * h ≤ r ∧ r ≤ 1 + Real.sqrt (1 - (1 - h) ^ 2) := by
  intro V _ _ G _ hE
  obtain ⟨h, hG⟩ := exists_h G hE
  obtain ⟨u0, _, _⟩ := hE
  haveI : Nonempty V := ⟨u0⟩
  refine ⟨h, rsup G, hG, ⟨rsup_mem G, fun μ hμ => spec_le G μ hμ⟩, lower G h hG, ?_⟩
  by_cases hr : rsup G ≤ 1
  · have := Real.sqrt_nonneg (1 - (1 - h) ^ 2)
    linarith
  · rw [not_le] at hr
    obtain ⟨f, hf0, hf⟩ := rsup_mem G
    exact upper_core G h (rsup G) hG hr f hf0 hf

end general

end OMA.mo176735c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_176735_c2.main :=
  OMA.mo176735c2_proof.result
