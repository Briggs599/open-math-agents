import OMAStatements.S_mo_447673_roots
import Mathlib

/-!
Plan. All zero counts come from Rolle's theorem. If `F` has `m` zeros on a half-line, then
`F * (y - c) ^ (-s)` has the same zeros, and its derivative is a nonzero factor times a
function of the same type with exponent `s - 1`; so that function has at least `m - 1` zeros.

For `f = sum k_i (x - a_i) ^ (1/2)` we divide by `(x - a_n) ^ (1/2)`: the new function has one
term less, which gives at most `n - 1` zeros on the open half-line. The endpoint `a_n` is handled
by noting that the new function equals `-f` at `a_n`.

For `g` we use `sqrt (x - a) - sqrt (x - b) = (1/2) * integral over [a, b] of (x - t) ^ (-1/2)`.
So `2 g` is an integral of `(x - t) ^ (-1/2)` against the weight equal to `k_i` on `[a_i, b_i]`.
We divide by `(x - c) ^ (1/2)` with `c` in a gap where the sign of the weight changes; the new
weight is multiplied by `t - c`, which removes that sign change. There are at most `n - 1` such
gaps, and a weight of constant sign gives a positive function.

The sharpness clauses are linear algebra: `n - 1` linear conditions on `n` coefficients.
-/

namespace Zc447673

open OMA.S_mo_447673_roots Set

/-! ### Counting zeros with Rolle's theorem -/

theorem rolle_count {F F' : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hc : ContinuousOn F S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ Ioo x y, HasDerivAt F (F' z) z)
    (Z : Finset ℝ) (hZ : ∀ x ∈ Z, x ∈ S ∧ F x = 0) :
    ∃ W : Finset ℝ, Z.card ≤ W.card + 1 ∧
      ∀ w ∈ W, (∃ x ∈ Z, ∃ y ∈ Z, x < w ∧ w < y) ∧ F' w = 0 := by
  revert hZ
  refine Finset.induction_on_max Z ?_ ?_
  · intro _
    exact ⟨∅, by simp, by simp⟩
  · intro m Z hlt ih hZ
    have hZ' : ∀ x ∈ Z, x ∈ S ∧ F x = 0 := fun x hx => hZ x (Finset.mem_insert_of_mem hx)
    obtain ⟨W, hW1, hW2⟩ := ih hZ'
    have hm := hZ m (Finset.mem_insert_self m Z)
    have hmZ : m ∉ Z := fun h => lt_irrefl m (hlt m h)
    rcases Z.eq_empty_or_nonempty with hE | hne
    · subst hE
      exact ⟨∅, by simp, by simp⟩
    · have hm'Z : Z.max' hne ∈ Z := Finset.max'_mem Z hne
      have hm'lt : Z.max' hne < m := hlt _ hm'Z
      have hm' := hZ' _ hm'Z
      have hsub : Icc (Z.max' hne) m ⊆ S := hS.out hm'.1 hm.1
      obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_zero hm'lt (hc.mono hsub)
        (by rw [hm'.2, hm.2]) (fun z hz => hd _ hm'.1 m hm.1 z hz)
      have hcW : c ∉ W := by
        intro hcw
        obtain ⟨⟨x, hx, y, hy, hxw, hwy⟩, _⟩ := hW2 c hcw
        have hy' : y ≤ Z.max' hne := Finset.le_max' Z y hy
        linarith [hc1.1]
      refine ⟨insert c W, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hmZ, Finset.card_insert_of_notMem hcW]
        omega
      · intro w hw
        rcases Finset.mem_insert.1 hw with h | hw
        · rw [h]
          exact ⟨⟨Z.max' hne, Finset.mem_insert_of_mem hm'Z, m, Finset.mem_insert_self m Z,
            hc1.1, hc1.2⟩, hc2⟩
        · obtain ⟨⟨x, hx, y, hy, hxw, hwy⟩, h0⟩ := hW2 w hw
          exact ⟨⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hxw, hwy⟩, h0⟩

/-! ### Finite sums of powers -/

noncomputable def D {ι : Type*} (I : Finset ι) (c p : ι → ℝ) (s x : ℝ) : ℝ :=
  ∑ i ∈ I, c i * (x - p i) ^ s

theorem D_step {ι : Type*} [DecidableEq ι] (I : Finset ι) (j : ι) (hj : j ∉ I) (c p : ι → ℝ)
    (s x : ℝ) (hx : ∀ i ∈ insert j I, p i < x) :
    HasDerivAt (fun y => D (insert j I) c p s y * (y - p j) ^ (-s))
      (s * (x - p j) ^ (-s - 1) * D I (fun i => c i * (p i - p j)) p (s - 1) x) x := by
  have hpos : ∀ i ∈ insert j I, 0 < x - p i := fun i hi => sub_pos.2 (hx i hi)
  have hjpos : 0 < x - p j := hpos j (Finset.mem_insert_self j I)
  have hterm : ∀ i ∈ insert j I, HasDerivAt (fun y => c i * (y - p i) ^ s)
      (c i * (1 * s * (x - p i) ^ (s - 1))) x := by
    intro i hi
    have h0 : HasDerivAt (fun y => (y - p i) ^ s) (1 * s * (x - p i) ^ (s - 1)) x :=
      ((hasDerivAt_id' x).sub_const (p i)).rpow_const (Or.inl (hpos i hi).ne')
    exact h0.const_mul (c i)
  have h1 : HasDerivAt (fun y => D (insert j I) c p s y)
      (∑ i ∈ insert j I, c i * (1 * s * (x - p i) ^ (s - 1))) x := by
    unfold D
    exact HasDerivAt.fun_sum hterm
  have h2 : HasDerivAt (fun y => (y - p j) ^ (-s)) (1 * (-s) * (x - p j) ^ (-s - 1)) x :=
    ((hasDerivAt_id' x).sub_const (p j)).rpow_const (Or.inl hjpos.ne')
  have e1 : (x - p j) ^ (-s) = (x - p j) ^ (-s - 1) * (x - p j) := by
    rw [← Real.rpow_add_one hjpos.ne', sub_add_cancel]
  have e2 : ∀ i ∈ insert j I, (x - p i) ^ s = (x - p i) ^ (s - 1) * (x - p i) := by
    intro i hi
    rw [← Real.rpow_add_one (hpos i hi).ne', sub_add_cancel]
  have e3 : D (insert j I) c p s x =
      ∑ i ∈ insert j I, c i * ((x - p i) ^ (s - 1) * (x - p i)) := by
    unfold D
    exact Finset.sum_congr rfl (fun i hi => by rw [e2 i hi])
  have e4 : D I (fun i => c i * (p i - p j)) p (s - 1) x =
      ∑ i ∈ insert j I, c i * (p i - p j) * (x - p i) ^ (s - 1) := by
    unfold D
    rw [Finset.sum_insert hj]
    simp
  refine (h1.mul h2).congr_deriv ?_
  rw [e3, e4, e1, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem disc_open {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (R : ℝ) (I : Finset ι) :
    ∀ (c : ι → ℝ) (s : ℝ), (∀ N : ℕ, s ≠ N) → Set.InjOn p ↑I → (∃ i ∈ I, c i ≠ 0) →
      (∀ i ∈ I, p i ≤ R) → ∀ Z : Finset ℝ, (∀ x ∈ Z, R < x ∧ D I c p s x = 0) →
        Z.card + 1 ≤ I.card := by
  refine Finset.induction_on I ?_ ?_
  · intro c s _ _ h
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  · intro j I hj ih c s hs hinj hc hR Z hZ
    have hinjI : Set.InjOn p ↑I := hinj.mono (Finset.coe_subset.2 (Finset.subset_insert j I))
    rw [Finset.card_insert_of_notMem hj]
    by_cases h0 : ∀ i ∈ I, c i = 0
    · have hcj : c j ≠ 0 := by
        obtain ⟨i, hi, hci⟩ := hc
        rcases Finset.mem_insert.1 hi with h | h
        · rw [h] at hci
          exact hci
        · exact absurd (h0 i h) hci
      have hZe : Z.card = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < Z.card)
        obtain ⟨hRx, hDx⟩ := hZ x hx
        have hxp : 0 < x - p j := by linarith [hR j (Finset.mem_insert_self j I)]
        have hD : D (insert j I) c p s x = c j * (x - p j) ^ s := by
          unfold D
          rw [Finset.sum_insert hj, Finset.sum_eq_zero (fun i hi => by rw [h0 i hi, zero_mul]),
            add_zero]
        rw [hD] at hDx
        exact (mul_ne_zero hcj (Real.rpow_pos_of_pos hxp s).ne') hDx
      omega
    · push_neg at h0
      obtain ⟨i0, hi0, hci0⟩ := h0
      have hs0 : s ≠ 0 := by simpa using hs 0
      have hs1 : ∀ N : ℕ, s - 1 ≠ N := by
        intro N h
        apply hs (N + 1)
        push_cast
        linarith
      have hc'ne : ∃ i ∈ I, c i * (p i - p j) ≠ 0 := by
        refine ⟨i0, hi0, mul_ne_zero hci0 (sub_ne_zero.2 ?_)⟩
        intro h
        have := hinj (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi0))
          (Finset.mem_coe.2 (Finset.mem_insert_self j I)) h
        rw [this] at hi0
        exact hj hi0
      have hRI : ∀ i ∈ I, p i ≤ R := fun i hi => hR i (Finset.mem_insert_of_mem hi)
      have hderiv : ∀ x, R < x → HasDerivAt (fun y => D (insert j I) c p s y * (y - p j) ^ (-s))
          (s * (x - p j) ^ (-s - 1) * D I (fun i => c i * (p i - p j)) p (s - 1) x) x :=
        fun x hx => D_step I j hj c p s x (fun i hi => lt_of_le_of_lt (hR i hi) hx)
      obtain ⟨W, hW1, hW2⟩ := rolle_count (S := Ioi R)
        (F := fun y => D (insert j I) c p s y * (y - p j) ^ (-s))
        (F' := fun x => s * (x - p j) ^ (-s - 1) * D I (fun i => c i * (p i - p j)) p (s - 1) x)
        ordConnected_Ioi
        (fun x hx => (hderiv x (Set.mem_Ioi.1 hx)).continuousAt.continuousWithinAt)
        (fun x hx y _ z hz => hderiv z (lt_trans (Set.mem_Ioi.1 hx) hz.1)) Z
        (fun x hx => ⟨Set.mem_Ioi.2 (hZ x hx).1, by
          show D (insert j I) c p s x * (x - p j) ^ (-s) = 0
          rw [(hZ x hx).2, zero_mul]⟩)
      have hWZ : ∀ w ∈ W, R < w ∧ D I (fun i => c i * (p i - p j)) p (s - 1) w = 0 := by
        intro w hw
        obtain ⟨⟨x, hx, y, hy, hxw, hwy⟩, h0⟩ := hW2 w hw
        have hRw : R < w := lt_trans (hZ x hx).1 hxw
        refine ⟨hRw, ?_⟩
        have hwp : 0 < w - p j := by linarith [hR j (Finset.mem_insert_self j I)]
        have h0' : s * (w - p j) ^ (-s - 1) * D I (fun i => c i * (p i - p j)) p (s - 1) w = 0 :=
          h0
        have hne : s * (w - p j) ^ (-s - 1) ≠ 0 :=
          mul_ne_zero hs0 (Real.rpow_pos_of_pos hwp _).ne'
        exact (mul_eq_zero.1 h0').resolve_left hne
      have := ih (fun i => c i * (p i - p j)) (s - 1) hs1 hinjI hc'ne hRI W hWZ
      omega

/-! ### Integrals of powers -/

noncomputable def Q {n : ℕ} (k a b : Fin n → ℝ) (q : ℝ → ℝ) (s x : ℝ) : ℝ :=
  ∑ i, k i * ∫ t in a i..b i, q t * (x - t) ^ s

theorem int_deriv (q : ℝ → ℝ) (hq : Continuous q) (s : ℝ) (hs : s ≤ 1) (a b x0 : ℝ)
    (hab : a ≤ b) (hx0 : b < x0) :
    HasDerivAt (fun x => ∫ t in a..b, q t * (x - t) ^ s)
      (∫ t in a..b, q t * (s * (x0 - t) ^ (s - 1))) x0 := by
  have hεpos : 0 < (x0 - b) / 2 := by linarith
  have key : ∀ x ∈ Ioi (x0 - (x0 - b) / 2), ∀ t ∈ Set.uIoc a b, (x0 - b) / 2 ≤ x - t := by
    intro x hx t ht
    rw [Set.uIoc_of_le hab] at ht
    have h1 := Set.mem_Ioi.1 hx
    have h2 := ht.2
    linarith
  have hcont : ContinuousOn (fun t => q t * (x0 - t) ^ s) (uIcc a b) := by
    refine hq.continuousOn.mul
      (ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_id' _)) ?_)
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    left
    have h2 := ht.2
    exact (by linarith : (0:ℝ) < x0 - t).ne'
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume)
    (F := fun x t => q t * (x - t) ^ s) (F' := fun x t => q t * (s * (x - t) ^ (s - 1)))
    (bound := fun t => |q t| * (|s| * ((x0 - b) / 2) ^ (s - 1)))
    (Ioi_mem_nhds (by linarith : x0 - (x0 - b) / 2 < x0))
    (Filter.Eventually.of_forall (fun x =>
      (hq.measurable.mul ((measurable_const.sub measurable_id').pow_const s)).aestronglyMeasurable))
    hcont.intervalIntegrable
    ((hq.measurable.mul (measurable_const.mul
      ((measurable_const.sub measurable_id').pow_const (s - 1)))).aestronglyMeasurable)
    (MeasureTheory.ae_of_all _ (fun t ht x hx => ?_))
    ((hq.abs.mul continuous_const).intervalIntegrable a b)
    (MeasureTheory.ae_of_all _ (fun t ht x hx => ?_))).2
  · have h1 := key x hx t ht
    have hpos : 0 < x - t := lt_of_lt_of_le hεpos h1
    show ‖q t * (s * (x - t) ^ (s - 1))‖ ≤ |q t| * (|s| * ((x0 - b) / 2) ^ (s - 1))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hεpos h1 (by linarith)) (abs_nonneg _)) (abs_nonneg _)
  · have hpos : 0 < x - t := lt_of_lt_of_le hεpos (key x hx t ht)
    show HasDerivAt (fun y => q t * (y - t) ^ s) (q t * (s * (x - t) ^ (s - 1))) x
    have h0 : HasDerivAt (fun y => (y - t) ^ s) (1 * s * (x - t) ^ (s - 1)) x :=
      ((hasDerivAt_id' x).sub_const t).rpow_const (Or.inl hpos.ne')
    exact (h0.const_mul (q t)).congr_deriv (by ring)

theorem Q_deriv {n : ℕ} (k a b : Fin n → ℝ) (q : ℝ → ℝ) (hq : Continuous q) (s : ℝ)
    (hs : s ≤ 1) (hab : ∀ i, a i ≤ b i) (x : ℝ) (hx : ∀ i, b i < x) :
    HasDerivAt (fun y => Q k a b q s y)
      (∑ i, k i * ∫ t in a i..b i, q t * (s * (x - t) ^ (s - 1))) x := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun y => k i * ∫ t in a i..b i, q t * (y - t) ^ s)
        (k i * ∫ t in a i..b i, q t * (s * (x - t) ^ (s - 1))) x :=
    fun i _ => (int_deriv q hq s hs (a i) (b i) x (hab i) (hx i)).const_mul (k i)
  unfold Q
  exact HasDerivAt.fun_sum hterm

theorem Q_step {n : ℕ} (k a b : Fin n → ℝ) (q : ℝ → ℝ) (hq : Continuous q) (s : ℝ)
    (hs : s ≤ 1) (hab : ∀ i, a i ≤ b i) (τ0 x : ℝ) (hx : ∀ i, b i < x) (hτ : τ0 < x) :
    HasDerivAt (fun y => Q k a b q s y * (y - τ0) ^ (-s))
      (s * (x - τ0) ^ (-s - 1) * Q k a b (fun t => q t * (t - τ0)) (s - 1) x) x := by
  have hu : 0 < x - τ0 := sub_pos.2 hτ
  have h2 : HasDerivAt (fun y => (y - τ0) ^ (-s)) (1 * (-s) * (x - τ0) ^ (-s - 1)) x :=
    ((hasDerivAt_id' x).sub_const τ0).rpow_const (Or.inl hu.ne')
  refine ((Q_deriv k a b q hq s hs hab x hx).mul h2).congr_deriv ?_
  have e1 : (x - τ0) ^ (-s) = (x - τ0) ^ (-s - 1) * (x - τ0) := by
    rw [← Real.rpow_add_one hu.ne', sub_add_cancel]
  rw [e1]
  simp only [Q]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hxt : ∀ t ∈ uIcc (a i) (b i), 0 < x - t := by
    intro t ht
    rw [Set.uIcc_of_le (hab i)] at ht
    linarith [ht.2, hx i]
  have hc1 : ContinuousOn (fun t => q t * (x - t) ^ (s - 1)) (uIcc (a i) (b i)) :=
    hq.continuousOn.mul (ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_id' _))
      (fun t ht => Or.inl (hxt t ht).ne'))
  have hc2 : ContinuousOn (fun t => q t * (x - t) ^ (s - 1) * (x - t)) (uIcc (a i) (b i)) :=
    hc1.mul (continuousOn_const.sub (continuousOn_id' _))
  have I1 : ∫ t in a i..b i, q t * (s * (x - t) ^ (s - 1)) =
      s * ∫ t in a i..b i, q t * (x - t) ^ (s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => by first | (dsimp only; ring) | ring)
  have I2 : ∫ t in a i..b i, q t * (x - t) ^ s =
      ∫ t in a i..b i, q t * (x - t) ^ (s - 1) * (x - t) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    show q t * (x - t) ^ s = q t * (x - t) ^ (s - 1) * (x - t)
    rw [mul_assoc, ← Real.rpow_add_one (hxt t ht).ne', sub_add_cancel]
  have I3 : ∫ t in a i..b i, q t * (t - τ0) * (x - t) ^ (s - 1) =
      (x - τ0) * (∫ t in a i..b i, q t * (x - t) ^ (s - 1)) -
        ∫ t in a i..b i, q t * (x - t) ^ (s - 1) * (x - t) := by
    have hcongr : ∫ t in a i..b i, q t * (t - τ0) * (x - t) ^ (s - 1) =
        ∫ t in a i..b i, ((x - τ0) * (q t * (x - t) ^ (s - 1)) -
          q t * (x - t) ^ (s - 1) * (x - t)) :=
      intervalIntegral.integral_congr (fun t _ => by first | (dsimp only; ring) | ring)
    rw [hcongr, intervalIntegral.integral_sub ((hc1.intervalIntegrable).const_mul _)
      hc2.intervalIntegrable, intervalIntegral.integral_const_mul]
  rw [I1, I2, I3]
  ring

theorem int_formula (α β x : ℝ) :
    ∫ t in α..β, (1:ℝ) * (x - t) ^ (-1/2 : ℝ) = 2 * (Real.sqrt (x - α) - Real.sqrt (x - β)) := by
  have h1 : ∫ t in α..β, (1:ℝ) * (x - t) ^ (-1/2 : ℝ) = ∫ t in α..β, (x - t) ^ (-1/2 : ℝ) := by
    simp only [one_mul]
  have h2 : ∫ t in α..β, (x - t) ^ (-1/2 : ℝ) = ∫ u in x - β..x - α, u ^ (-1/2 : ℝ) :=
    intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-1/2 : ℝ)) x
  have h3 : ∫ u in x - β..x - α, u ^ (-1/2 : ℝ) =
      ((x - α) ^ ((-1/2 : ℝ) + 1) - (x - β) ^ ((-1/2 : ℝ) + 1)) / ((-1/2 : ℝ) + 1) :=
    integral_rpow (Or.inl (by norm_num))
  have h4 : (-1/2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h1, h2, h3, h4, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  ring

/-! ### Sign pattern of the weight -/

noncomputable def sg (K : ℕ → ℝ) (m : ℕ) : ℝ := if 0 ≤ K m then 1 else -1

noncomputable def mid (A B : ℕ → ℝ) (m : ℕ) : ℝ := (B m + A (m + 1)) / 2

noncomputable def W (A B K : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j + 1, t => if sg K j = sg K (j + 1) then W A B K j t else (t - mid A B j) * W A B K j t

noncomputable def C (K : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if sg K j = sg K (j + 1) then C K j else C K j + 1

theorem C_le (K : ℕ → ℝ) : ∀ j, C K j ≤ j := by
  intro j
  induction j with
  | zero => exact Nat.le_of_eq rfl
  | succ j ih =>
    have hCs : C K (j + 1) = if sg K j = sg K (j + 1) then C K j else C K j + 1 := rfl
    rw [hCs]
    split_ifs <;> omega

theorem sg_cases (K : ℕ → ℝ) (m : ℕ) : sg K m = 1 ∨ sg K m = -1 := by
  unfold sg
  split_ifs
  · left; rfl
  · right; rfl

theorem sg_sq (K : ℕ → ℝ) (m : ℕ) : sg K m * sg K m = 1 := by
  rcases sg_cases K m with h | h <;> rw [h] <;> norm_num

theorem sg_mul_nonneg (K : ℕ → ℝ) (m : ℕ) : 0 ≤ K m * sg K m := by
  unfold sg
  split_ifs with h
  · rw [mul_one]; exact h
  · push_neg at h; linarith

theorem sg_mul_pos (K : ℕ → ℝ) (m : ℕ) (hK : K m ≠ 0) : 0 < K m * sg K m := by
  unfold sg
  split_ifs with h
  · rw [mul_one]; exact lt_of_le_of_ne h (Ne.symm hK)
  · push_neg at h; linarith

theorem sg_ne (K : ℕ → ℝ) (i j : ℕ) (h : sg K i ≠ sg K j) : sg K j = - sg K i := by
  rcases sg_cases K i with h1 | h1 <;> rcases sg_cases K j with h2 | h2
  · exact absurd (h1.trans h2.symm) h
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (h1.trans h2.symm) h

theorem B_mono (A B : ℕ → ℝ) (n : ℕ) (hAB : ∀ m < n, A m < B m)
    (hBA : ∀ m, m + 1 < n → B m < A (m + 1)) : ∀ j, j < n → ∀ i ≤ j, B i ≤ B j := by
  intro j
  induction j with
  | zero =>
    intro _ i hi
    rw [Nat.le_zero.1 hi]
  | succ j ih =>
    intro hj i hi
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · have h1 := ih (by omega) i (by omega)
      have h2 := hBA j hj
      have h3 := hAB (j + 1) hj
      linarith
    · rw [show i = j + 1 by omega]

theorem sign_W (A B K : ℕ → ℝ) (n : ℕ) (hAB : ∀ m < n, A m < B m)
    (hBA : ∀ m, m + 1 < n → B m < A (m + 1)) :
    ∀ j, j < n → (∀ t, A j ≤ t → 0 < W A B K j t) ∧
      ∀ i ≤ j, ∀ t, A i ≤ t → t ≤ B i → 0 < sg K i * sg K j * W A B K j t := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun t _ => ?_, fun i hi t _ _ => ?_⟩
    · show (0:ℝ) < 1
      norm_num
    · rw [Nat.le_zero.1 hi, sg_sq]
      show (0:ℝ) < 1 * 1
      norm_num
  | succ j ih =>
    intro hj
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hWs : ∀ t, W A B K (j + 1) t = if sg K j = sg K (j + 1) then W A B K j t
        else (t - mid A B j) * W A B K j t := fun t => rfl
    have hmidlt : mid A B j < A (j + 1) := by unfold mid; linarith [hBA j hj]
    have hmidgt : B j < mid A B j := by unfold mid; linarith [hBA j hj]
    have hAj : A j < A (j + 1) := by linarith [hAB j (by omega), hBA j hj]
    have P1 : ∀ t, A (j + 1) ≤ t → 0 < W A B K (j + 1) t := by
      intro t ht
      rw [hWs]
      split_ifs
      · exact ih1 t (by linarith)
      · exact mul_pos (by linarith) (ih1 t (by linarith))
    refine ⟨P1, fun i hi t hti1 hti2 => ?_⟩
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · have hij : i ≤ j := by omega
      have hBi : B i ≤ B j := B_mono A B n hAB hBA j (by omega) i hij
      have h0 := ih2 i hij t hti1 hti2
      rw [hWs]
      split_ifs with hsg
      · rw [← hsg]; exact h0
      · rw [sg_ne K j (j + 1) hsg]
        have e : sg K i * -sg K j * ((t - mid A B j) * W A B K j t) =
            (sg K i * sg K j * W A B K j t) * (mid A B j - t) := by ring
        rw [e]
        exact mul_pos h0 (by linarith)
    · have hieq : i = j + 1 := by omega
      subst hieq
      rw [sg_sq, one_mul]
      exact P1 t hti1

/-! ### The zero count on the open half-line -/

theorem int_open {n : ℕ} (k a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) (A B K : ℕ → ℝ) (R : ℝ)
    (hbR : ∀ i, b i ≤ R) (j : ℕ) :
    (∀ m < j, mid A B m ≤ R) → ∀ (q : ℝ → ℝ) (s : ℝ), Continuous q → (∀ N : ℕ, s ≠ N) →
      s ≤ 1 →
      (∀ i, ∀ t ∈ Icc (a i) (b i), 0 ≤ k i * (q t * W A B K j t)) →
      (∃ i, a i < b i ∧ ∀ t ∈ Ioo (a i) (b i), 0 < k i * (q t * W A B K j t)) →
      ∀ Z : Finset ℝ, (∀ x ∈ Z, R < x ∧ Q k a b q s x = 0) → Z.card ≤ C K j := by
  induction j with
  | zero =>
    intro _ q s hq _ _ h1 h2 Z hZ
    have hW : ∀ t, W A B K 0 t = 1 := fun t => rfl
    simp only [hW, mul_one] at h1 h2
    show Z.card ≤ 0
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < Z.card)
    obtain ⟨hRx, hQx⟩ := hZ x hx
    have hxt : ∀ i, ∀ t ∈ uIcc (a i) (b i), 0 < x - t := by
      intro i t ht
      rw [Set.uIcc_of_le (hab i)] at ht
      linarith [ht.2, hbR i]
    have hint : ∀ i, IntervalIntegrable (fun t => k i * (q t * (x - t) ^ s))
        MeasureTheory.volume (a i) (b i) := by
      intro i
      exact ContinuousOn.intervalIntegrable (continuousOn_const.mul (hq.continuousOn.mul
        (ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_id' _))
          (fun t ht => Or.inl (hxt i t ht).ne'))))
    have hterm : ∀ i, k i * ∫ t in a i..b i, q t * (x - t) ^ s =
        ∫ t in a i..b i, k i * (q t * (x - t) ^ s) :=
      fun i => (intervalIntegral.integral_const_mul (k i) _).symm
    have hQpos : 0 < Q k a b q s x := by
      unfold Q
      simp only [hterm]
      obtain ⟨i0, hi0, hpos⟩ := h2
      refine Finset.sum_pos' (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
      · refine intervalIntegral.integral_nonneg (hab i) (fun t ht => ?_)
        have hxt' : 0 < x - t := by linarith [ht.2, hbR i]
        have h3 := h1 i t ht
        calc (0:ℝ) ≤ k i * q t * (x - t) ^ s :=
              mul_nonneg (by linarith) (Real.rpow_pos_of_pos hxt' s).le
          _ = k i * (q t * (x - t) ^ s) := by ring
      · refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint i0) (fun t ht => ?_) hi0
        have hxt' : 0 < x - t := by linarith [ht.2, hbR i0]
        have h3 := hpos t ht
        calc (0:ℝ) < k i0 * q t * (x - t) ^ s :=
              mul_pos (by linarith) (Real.rpow_pos_of_pos hxt' s)
          _ = k i0 * (q t * (x - t) ^ s) := by ring
    linarith
  | succ j ih =>
    intro hmid q s hq hs hs1 h1 h2 Z hZ
    have hWs : ∀ t, W A B K (j + 1) t = if sg K j = sg K (j + 1) then W A B K j t
        else (t - mid A B j) * W A B K j t := fun t => rfl
    have hCs : C K (j + 1) = if sg K j = sg K (j + 1) then C K j else C K j + 1 := rfl
    have hmid' : ∀ m < j, mid A B m ≤ R := fun m hm => hmid m (Nat.lt_succ_of_lt hm)
    by_cases hsg : sg K j = sg K (j + 1)
    · simp only [hWs, if_pos hsg] at h1 h2
      rw [hCs, if_pos hsg]
      exact ih hmid' q s hq hs hs1 h1 h2 Z hZ
    · simp only [hWs, if_neg hsg] at h1 h2
      rw [hCs, if_neg hsg]
      have hτR : mid A B j ≤ R := hmid j (Nat.lt_succ_self j)
      have hs0 : s ≠ 0 := by simpa using hs 0
      have hs' : ∀ N : ℕ, s - 1 ≠ N := by
        intro N h
        apply hs (N + 1)
        push_cast
        linarith
      have hderiv : ∀ x, R < x → HasDerivAt (fun y => Q k a b q s y * (y - mid A B j) ^ (-s))
          (s * (x - mid A B j) ^ (-s - 1) * Q k a b (fun t => q t * (t - mid A B j)) (s - 1) x) x :=
        fun x hx => Q_step k a b q hq s hs1 hab (mid A B j) x
          (fun i => lt_of_le_of_lt (hbR i) hx) (lt_of_le_of_lt hτR hx)
      obtain ⟨Wf, hW1, hW2⟩ := rolle_count (S := Ioi R)
        (F := fun y => Q k a b q s y * (y - mid A B j) ^ (-s))
        (F' := fun x => s * (x - mid A B j) ^ (-s - 1) *
          Q k a b (fun t => q t * (t - mid A B j)) (s - 1) x)
        ordConnected_Ioi
        (fun x hx => (hderiv x (Set.mem_Ioi.1 hx)).continuousAt.continuousWithinAt)
        (fun x hx y _ z hz => hderiv z (lt_trans (Set.mem_Ioi.1 hx) hz.1)) Z
        (fun x hx => ⟨Set.mem_Ioi.2 (hZ x hx).1, by
          show Q k a b q s x * (x - mid A B j) ^ (-s) = 0
          rw [(hZ x hx).2, zero_mul]⟩)
      have hWZ : ∀ w ∈ Wf, R < w ∧ Q k a b (fun t => q t * (t - mid A B j)) (s - 1) w = 0 := by
        intro w hw
        obtain ⟨⟨x, hx, y, hy, hxw, hwy⟩, h0⟩ := hW2 w hw
        have hRw : R < w := lt_trans (hZ x hx).1 hxw
        refine ⟨hRw, ?_⟩
        have h0' : s * (w - mid A B j) ^ (-s - 1) *
            Q k a b (fun t => q t * (t - mid A B j)) (s - 1) w = 0 := h0
        have hne : s * (w - mid A B j) ^ (-s - 1) ≠ 0 :=
          mul_ne_zero hs0 (Real.rpow_pos_of_pos (by linarith) _).ne'
        exact (mul_eq_zero.1 h0').resolve_left hne
      have hq' : Continuous (fun t => q t * (t - mid A B j)) :=
        hq.mul (continuous_id.sub continuous_const)
      have h1' : ∀ i, ∀ t ∈ Icc (a i) (b i),
          0 ≤ k i * (q t * (t - mid A B j) * W A B K j t) := by
        intro i t ht
        have e : k i * (q t * (t - mid A B j) * W A B K j t) =
            k i * (q t * ((t - mid A B j) * W A B K j t)) := by ring
        rw [e]
        exact h1 i t ht
      have h2' : ∃ i, a i < b i ∧ ∀ t ∈ Ioo (a i) (b i),
          0 < k i * (q t * (t - mid A B j) * W A B K j t) := by
        obtain ⟨i, hi, hp⟩ := h2
        refine ⟨i, hi, fun t ht => ?_⟩
        have e : k i * (q t * (t - mid A B j) * W A B K j t) =
            k i * (q t * ((t - mid A B j) * W A B K j t)) := by ring
        rw [e]
        exact hp t ht
      have := ih hmid' (fun t => q t * (t - mid A B j)) (s - 1) hq' hs' (by linarith) h1' h2'
        Wf hWZ
      omega

/-! ### The zero count on the closed half-line, exponent `-1/2` -/

theorem int_closed {n : ℕ} (k a b : Fin n → ℝ) (hab : ∀ i, a i < b i) (A B K : ℕ → ℝ) (R : ℝ)
    (hbR : ∀ i, b i ≤ R)
    (hform : ∀ x, R ≤ x → Q k a b (fun _ => 1) (-1/2) x =
      ∑ i, k i * (2 * (Real.sqrt (x - a i) - Real.sqrt (x - b i))))
    (j : ℕ) : (∀ m < j, mid A B m ≤ R) →
      (∀ i, ∀ t ∈ Icc (a i) (b i), 0 ≤ k i * (1 * W A B K j t)) →
      (∃ i, a i < b i ∧ ∀ t ∈ Ioo (a i) (b i), 0 < k i * (1 * W A B K j t)) →
      ∀ Z : Finset ℝ, (∀ x ∈ Z, R ≤ x ∧ Q k a b (fun _ => 1) (-1/2) x = 0) →
        Z.card ≤ C K j := by
  induction j with
  | zero =>
    intro _ h1 h2 Z hZ
    show Z.card ≤ 0
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < Z.card)
    obtain ⟨hRx, hQx⟩ := hZ x hx
    have hk0 : ∀ i, 0 ≤ k i := by
      intro i
      have h3 := h1 i (a i) ⟨le_refl _, (hab i).le⟩
      have hW0 : W A B K 0 (a i) = 1 := rfl
      rw [hW0, mul_one, mul_one] at h3
      exact h3
    obtain ⟨i0, hi0, hp⟩ := h2
    have hk0' : 0 < k i0 := by
      have h3 := hp ((a i0 + b i0) / 2) ⟨by linarith, by linarith⟩
      have hW0 : W A B K 0 ((a i0 + b i0) / 2) = 1 := rfl
      rw [hW0, mul_one, mul_one] at h3
      exact h3
    have hd : ∀ i, 0 < Real.sqrt (x - a i) - Real.sqrt (x - b i) := by
      intro i
      have hb := (hbR i).trans hRx
      have h3 := Real.sqrt_lt_sqrt (by linarith : 0 ≤ x - b i)
        (by linarith [hab i] : x - b i < x - a i)
      linarith
    have hpos : 0 < Q k a b (fun _ => 1) (-1/2) x := by
      rw [hform x hRx]
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hk0 i) (by linarith [hd i]))
        ⟨i0, Finset.mem_univ _, mul_pos hk0' (by linarith [hd i0])⟩
    linarith
  | succ j ih =>
    intro hmid h1 h2 Z hZ
    have hWs : ∀ t, W A B K (j + 1) t = if sg K j = sg K (j + 1) then W A B K j t
        else (t - mid A B j) * W A B K j t := fun t => rfl
    have hCs : C K (j + 1) = if sg K j = sg K (j + 1) then C K j else C K j + 1 := rfl
    have hmid' : ∀ m < j, mid A B m ≤ R := fun m hm => hmid m (Nat.lt_succ_of_lt hm)
    by_cases hsg : sg K j = sg K (j + 1)
    · simp only [hWs, if_pos hsg] at h1 h2
      rw [hCs, if_pos hsg]
      exact ih hmid' h1 h2 Z hZ
    · simp only [hWs, if_neg hsg] at h1 h2
      rw [hCs, if_neg hsg]
      have hτR : mid A B j ≤ R := hmid j (Nat.lt_succ_self j)
      have hcont : ContinuousOn
          (fun y => Q k a b (fun _ => 1) (-1/2) y * (y - mid A B j) ^ (-(-1/2 : ℝ))) (Ici R) := by
        have hf : Continuous (fun y => (∑ i, k i * (2 * (Real.sqrt (y - a i) -
            Real.sqrt (y - b i)))) * (y - mid A B j) ^ (-(-1/2 : ℝ))) := by
          refine Continuous.mul (continuous_finsetSum _ (fun i _ => ?_)) ?_
          · exact continuous_const.mul (continuous_const.mul
              (((continuous_id.sub continuous_const).sqrt).sub
                ((continuous_id.sub continuous_const).sqrt)))
          · exact (continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
        refine hf.continuousOn.congr (fun y hy => ?_)
        show Q k a b (fun _ => 1) (-1/2) y * (y - mid A B j) ^ (-(-1/2 : ℝ)) =
          (∑ i, k i * (2 * (Real.sqrt (y - a i) - Real.sqrt (y - b i)))) *
            (y - mid A B j) ^ (-(-1/2 : ℝ))
        rw [hform y (Set.mem_Ici.1 hy)]
      have hderiv : ∀ x, R < x → HasDerivAt
          (fun y => Q k a b (fun _ => 1) (-1/2) y * (y - mid A B j) ^ (-(-1/2 : ℝ)))
          ((-1/2) * (x - mid A B j) ^ (-(-1/2 : ℝ) - 1) *
            Q k a b (fun t => 1 * (t - mid A B j)) (-1/2 - 1) x) x :=
        fun x hx => Q_step k a b (fun _ => 1) continuous_const (-1/2) (by norm_num)
          (fun i => (hab i).le) (mid A B j) x (fun i => lt_of_le_of_lt (hbR i) hx)
          (lt_of_le_of_lt hτR hx)
      obtain ⟨Wf, hW1, hW2⟩ := rolle_count (S := Ici R)
        (F := fun y => Q k a b (fun _ => 1) (-1/2) y * (y - mid A B j) ^ (-(-1/2 : ℝ)))
        (F' := fun x => (-1/2) * (x - mid A B j) ^ (-(-1/2 : ℝ) - 1) *
          Q k a b (fun t => 1 * (t - mid A B j)) (-1/2 - 1) x)
        ordConnected_Ici hcont
        (fun x hx y _ z hz => hderiv z (lt_of_le_of_lt (Set.mem_Ici.1 hx) hz.1)) Z
        (fun x hx => ⟨Set.mem_Ici.2 (hZ x hx).1, by
          show Q k a b (fun _ => 1) (-1/2) x * (x - mid A B j) ^ (-(-1/2 : ℝ)) = 0
          rw [(hZ x hx).2, zero_mul]⟩)
      have hWZ : ∀ w ∈ Wf, R < w ∧
          Q k a b (fun t => 1 * (t - mid A B j)) (-1/2 - 1) w = 0 := by
        intro w hw
        obtain ⟨⟨x, hx, y, hy, hxw, hwy⟩, h0⟩ := hW2 w hw
        have hRw : R < w := lt_of_le_of_lt (hZ x hx).1 hxw
        refine ⟨hRw, ?_⟩
        have h0' : (-1/2) * (w - mid A B j) ^ (-(-1/2 : ℝ) - 1) *
            Q k a b (fun t => 1 * (t - mid A B j)) (-1/2 - 1) w = 0 := h0
        have hne : (-1/2 : ℝ) * (w - mid A B j) ^ (-(-1/2 : ℝ) - 1) ≠ 0 :=
          mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (by linarith) _).ne'
        exact (mul_eq_zero.1 h0').resolve_left hne
      have h1' : ∀ i, ∀ t ∈ Icc (a i) (b i),
          0 ≤ k i * (1 * (t - mid A B j) * W A B K j t) := by
        intro i t ht
        have e : k i * (1 * (t - mid A B j) * W A B K j t) =
            k i * (1 * ((t - mid A B j) * W A B K j t)) := by ring
        rw [e]
        exact h1 i t ht
      have h2' : ∃ i, a i < b i ∧ ∀ t ∈ Ioo (a i) (b i),
          0 < k i * (1 * (t - mid A B j) * W A B K j t) := by
        obtain ⟨i, hi, hp⟩ := h2
        refine ⟨i, hi, fun t ht => ?_⟩
        have e : k i * (1 * (t - mid A B j) * W A B K j t) =
            k i * (1 * ((t - mid A B j) * W A B K j t)) := by ring
        rw [e]
        exact hp t ht
      have hs' : ∀ N : ℕ, (-1/2 - 1 : ℝ) ≠ N := by
        intro N h
        have h3 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        linarith
      have := int_open k a b (fun i => (hab i).le) A B K R hbR j hmid'
        (fun t => 1 * (t - mid A B j)) (-1/2 - 1)
        (continuous_const.mul (continuous_id.sub continuous_const)) hs' (by norm_num) h1' h2'
        Wf hWZ
      omega

/-! ### The two bounds -/

theorem part1 (n : ℕ) (hn : 2 ≤ n) (a b : Fin n → ℝ) (hab : ∀ i, a i < b i)
    (hba : ∀ i j : Fin n, i < j → b i < a j) (k : Fin n → ℝ) (hk : k ≠ 0) (Z : Finset ℝ)
    (hZ : ∀ x ∈ Z, (∀ i, a i ≤ x) ∧ f a k x = 0) : Z.card ≤ n - 1 := by
  classical
  obtain ⟨j, hjv⟩ : ∃ j : Fin n, j.val = n - 1 := ⟨⟨n - 1, by omega⟩, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin n), I = Finset.univ.erase j := ⟨_, rfl⟩
  have hmemI : ∀ i, i ∈ I ↔ i ≠ j := by
    intro i
    rw [hI, Finset.mem_erase]
    simp
  have hjI : j ∉ I := fun h => (hmemI j).1 h rfl
  have hins : insert j I = Finset.univ := by
    rw [hI]
    exact Finset.insert_erase (Finset.mem_univ j)
  have hIcard : I.card = n - 1 := by
    rw [hI, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have ainj : Function.Injective a := by
    intro x y hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hxy (ne_of_lt (lt_trans (hab x) (hba x y h)))
    · exact absurd hxy (ne_of_gt (lt_trans (hab y) (hba y x h)))
  have hlt : ∀ i ∈ I, a i < a j := by
    intro i hi
    have hij : i ≠ j := (hmemI i).1 hi
    have hij' : i < j := by
      rw [Fin.lt_def, hjv]
      have h1 := i.isLt
      have h2 : i.val ≠ n - 1 := fun h => hij (Fin.ext (h.trans hjv.symm))
      omega
    exact lt_trans (hab i) (hba i j hij')
  have hfD : ∀ x, f a k x = D (insert j I) k a (1/2) x := by
    intro x
    rw [hins]
    unfold f D
    exact Finset.sum_congr rfl (fun i _ => by rw [Real.sqrt_eq_rpow])
  by_cases h0 : ∀ i ∈ I, k i = 0
  · have hfx : ∀ x, f a k x = k j * Real.sqrt (x - a j) := by
      intro x
      unfold f
      rw [← hins, Finset.sum_insert hjI,
        Finset.sum_eq_zero (fun i hi => by rw [h0 i hi, zero_mul]), add_zero]
    have hkj : k j ≠ 0 := by
      intro hkj
      apply hk
      funext i
      by_cases hij : i = j
      · simp [hij, hkj]
      · exact h0 i ((hmemI i).2 hij)
    have hsub : Z ⊆ {a j} := by
      intro x hx
      obtain ⟨hxa, hfx0⟩ := hZ x hx
      rw [hfx] at hfx0
      have h1 : Real.sqrt (x - a j) = 0 := (mul_eq_zero.1 hfx0).resolve_left hkj
      have h2 : x - a j ≤ 0 := Real.sqrt_eq_zero'.1 h1
      have h3 := hxa j
      rw [Finset.mem_singleton]
      linarith
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_singleton] at h4
    omega
  · push_neg at h0
    obtain ⟨i0, hi0, hki0⟩ := h0
    have hIne : I.Nonempty := ⟨i0, hi0⟩
    have hs1 : ∀ N : ℕ, (1/2 : ℝ) - 1 ≠ N := by
      intro N h
      have h3 : (0:ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    have hderiv : ∀ x, a j < x → HasDerivAt
        (fun y => D (insert j I) k a (1/2) y * (y - a j) ^ (-(1/2 : ℝ)))
        ((1/2) * (x - a j) ^ (-(1/2 : ℝ) - 1) * D I (fun i => k i * (a i - a j)) a (1/2 - 1) x)
        x := by
      intro x hx
      refine D_step I j hjI k a (1/2) x (fun i hi => ?_)
      rcases Finset.mem_insert.1 hi with h | h
      · rw [h]
        exact hx
      · exact lt_trans (hlt i h) hx
    obtain ⟨W, hW1, hW2⟩ := rolle_count (S := Ioi (a j))
      (F := fun y => D (insert j I) k a (1/2) y * (y - a j) ^ (-(1/2 : ℝ)))
      (F' := fun x => (1/2) * (x - a j) ^ (-(1/2 : ℝ) - 1) *
        D I (fun i => k i * (a i - a j)) a (1/2 - 1) x)
      ordConnected_Ioi
      (fun x hx => (hderiv x (Set.mem_Ioi.1 hx)).continuousAt.continuousWithinAt)
      (fun x hx y _ z hz => hderiv z (lt_trans (Set.mem_Ioi.1 hx) hz.1))
      (Z.filter (fun x => a j < x))
      (fun x hx => by
        rw [Finset.mem_filter] at hx
        refine ⟨Set.mem_Ioi.2 hx.2, ?_⟩
        show D (insert j I) k a (1/2) x * (x - a j) ^ (-(1/2 : ℝ)) = 0
        rw [← hfD, (hZ x hx.1).2, zero_mul])
    have hWZ : ∀ w ∈ W, a j < w ∧ D I (fun i => k i * (a i - a j)) a (1/2 - 1) w = 0 := by
      intro w hw
      obtain ⟨⟨x, hx, y, hy, hxw, hwy⟩, h0⟩ := hW2 w hw
      have hx' : a j < x := (Finset.mem_filter.1 hx).2
      have hRw : a j < w := lt_trans hx' hxw
      refine ⟨hRw, ?_⟩
      have h0' : (1/2) * (w - a j) ^ (-(1/2 : ℝ) - 1) *
          D I (fun i => k i * (a i - a j)) a (1/2 - 1) w = 0 := h0
      have hne : (1/2 : ℝ) * (w - a j) ^ (-(1/2 : ℝ) - 1) ≠ 0 :=
        mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (by linarith) _).ne'
      exact (mul_eq_zero.1 h0').resolve_left hne
    have hR'lt : I.sup' hIne a < a j := (Finset.sup'_lt_iff hIne).2 hlt
    have hR'le : ∀ i ∈ I, a i ≤ I.sup' hIne a := fun i hi => Finset.le_sup' a hi
    have hc'ne : ∃ i ∈ I, k i * (a i - a j) ≠ 0 := by
      refine ⟨i0, hi0, mul_ne_zero hki0 (sub_ne_zero.2 ?_)⟩
      intro h
      exact (hmemI i0).1 hi0 (ainj h)
    have hZsub : Z ⊆ insert (a j) (Z.filter (fun x => a j < x)) := by
      intro x hx
      rcases eq_or_lt_of_le ((hZ x hx).1 j) with h | h
      · rw [h]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hx, h⟩)
    have hcardZ : Z.card ≤ (Z.filter (fun x => a j < x)).card + 1 :=
      (Finset.card_le_card hZsub).trans (Finset.card_insert_le _ _)
    by_cases hjZ : a j ∈ Z
    · have hfj : f a k (a j) = 0 := (hZ _ hjZ).2
      have hsum : ∑ i ∈ I, k i * (a j - a i) ^ (1/2 : ℝ) = 0 := by
        have h1 := hfj
        rw [hfD] at h1
        have h2 : D (insert j I) k a (1/2) (a j) =
            k j * (a j - a j) ^ (1/2 : ℝ) + ∑ i ∈ I, k i * (a j - a i) ^ (1/2 : ℝ) := by
          unfold D
          rw [Finset.sum_insert hjI]
        rw [h2, sub_self, Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0), mul_zero, zero_add] at h1
        exact h1
      have hG : D I (fun i => k i * (a i - a j)) a (1/2 - 1) (a j) = 0 := by
        have e : D I (fun i => k i * (a i - a j)) a (1/2 - 1) (a j) =
            -∑ i ∈ I, k i * (a j - a i) ^ (1/2 : ℝ) := by
          unfold D
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hpos : 0 < a j - a i := sub_pos.2 (hlt i hi)
          have e2 : (a j - a i) ^ (1/2 : ℝ) = (a j - a i) ^ ((1/2 : ℝ) - 1) * (a j - a i) := by
            rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
          show k i * (a i - a j) * (a j - a i) ^ ((1/2 : ℝ) - 1) =
            -(k i * (a j - a i) ^ (1/2 : ℝ))
          rw [e2]
          ring
        rw [e, hsum, neg_zero]
      have hW' : ∀ x ∈ insert (a j) W, I.sup' hIne a < x ∧
          D I (fun i => k i * (a i - a j)) a (1/2 - 1) x = 0 := by
        intro x hx
        rcases Finset.mem_insert.1 hx with h | h
        · rw [h]
          exact ⟨hR'lt, hG⟩
        · exact ⟨lt_trans hR'lt (hWZ x h).1, (hWZ x h).2⟩
      have hajW : a j ∉ W := fun h => lt_irrefl _ (hWZ _ h).1
      have h5 := disc_open a (I.sup' hIne a) I (fun i => k i * (a i - a j)) (1/2 - 1) hs1
        (fun x _ y _ hxy => ainj hxy) hc'ne hR'le (insert (a j) W) hW'
      rw [Finset.card_insert_of_notMem hajW] at h5
      omega
    · have hZsub2 : Z ⊆ Z.filter (fun x => a j < x) := by
        intro x hx
        refine Finset.mem_filter.2 ⟨hx, ?_⟩
        rcases eq_or_lt_of_le ((hZ x hx).1 j) with h | h
        · exact (hjZ (by rw [h]; exact hx)).elim
        · exact h
      have hW'' : ∀ x ∈ W, I.sup' hIne a < x ∧
          D I (fun i => k i * (a i - a j)) a (1/2 - 1) x = 0 :=
        fun x hx => ⟨lt_trans hR'lt (hWZ x hx).1, (hWZ x hx).2⟩
      have h5 := disc_open a (I.sup' hIne a) I (fun i => k i * (a i - a j)) (1/2 - 1) hs1
        (fun x _ y _ hxy => ainj hxy) hc'ne hR'le W hW''
      have h6 := Finset.card_le_card hZsub2
      omega

theorem part2 (n : ℕ) (hn : 2 ≤ n) (a b : Fin n → ℝ) (hab : ∀ i, a i < b i)
    (hba : ∀ i j : Fin n, i < j → b i < a j) (k : Fin n → ℝ) (hk : k ≠ 0) (Z : Finset ℝ)
    (hZ : ∀ x ∈ Z, (∀ i, b i ≤ x) ∧ g a b k x = 0) : Z.card ≤ n - 1 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ m (hm : m < n), A m = a ⟨m, hm⟩ :=
    ⟨fun m => if h : m < n then a ⟨m, h⟩ else 0, fun m hm => dif_pos hm⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, ∀ m (hm : m < n), B m = b ⟨m, hm⟩ :=
    ⟨fun m => if h : m < n then b ⟨m, h⟩ else 0, fun m hm => dif_pos hm⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℝ, ∀ m (hm : m < n), K m = k ⟨m, hm⟩ :=
    ⟨fun m => if h : m < n then k ⟨m, h⟩ else 0, fun m hm => dif_pos hm⟩
  have hAi : ∀ i : Fin n, A i.val = a i := fun i => hA i.val i.isLt
  have hBi : ∀ i : Fin n, B i.val = b i := fun i => hB i.val i.isLt
  have hKi : ∀ i : Fin n, K i.val = k i := fun i => hK i.val i.isLt
  have hAB : ∀ m < n, A m < B m := fun m hm => by
    rw [hA m hm, hB m hm]
    exact hab _
  have hBA : ∀ m, m + 1 < n → B m < A (m + 1) := fun m hm => by
    rw [hB m (by omega), hA (m + 1) hm]
    exact hba _ _ (by rw [Fin.lt_def]; simp)
  have hNn : n - 1 < n := by omega
  have hW := sign_W A B K n hAB hBA (n - 1) hNn
  have hbR : ∀ i : Fin n, b i ≤ B (n - 1) := by
    intro i
    rw [← hBi i]
    exact B_mono A B n hAB hBA (n - 1) hNn i.val (by have := i.isLt; omega)
  have hmid : ∀ m < n - 1, mid A B m ≤ B (n - 1) := by
    intro m hm
    have h1 : mid A B m < A (m + 1) := by unfold mid; linarith [hBA m (by omega)]
    have h2 := hAB (m + 1) (by omega)
    have h3 := B_mono A B n hAB hBA (n - 1) hNn (m + 1) (by omega)
    linarith
  obtain ⟨k', hk'⟩ : ∃ k' : Fin n → ℝ, ∀ i, k' i = sg K (n - 1) * k i := ⟨_, fun i => rfl⟩
  have h1 : ∀ i : Fin n, ∀ t ∈ Icc (a i) (b i), 0 ≤ k' i * (1 * W A B K (n - 1) t) := by
    intro i t ht
    have hp := hW.2 i.val (by have := i.isLt; omega) t (by rw [hAi]; exact ht.1)
      (by rw [hBi]; exact ht.2)
    have hnn : 0 ≤ k i * sg K i.val := by
      rw [← hKi i]
      exact sg_mul_nonneg K i.val
    have e : k' i * (1 * W A B K (n - 1) t) =
        (k i * sg K i.val) * (sg K i.val * sg K (n - 1) * W A B K (n - 1) t) := by
      rw [hk']
      calc sg K (n - 1) * k i * (1 * W A B K (n - 1) t)
          = (sg K i.val * sg K i.val) * (sg K (n - 1) * k i * W A B K (n - 1) t) := by
            rw [sg_sq]; ring
        _ = (k i * sg K i.val) * (sg K i.val * sg K (n - 1) * W A B K (n - 1) t) := by ring
    rw [e]
    exact mul_nonneg hnn hp.le
  have h2 : ∃ i : Fin n, a i < b i ∧ ∀ t ∈ Ioo (a i) (b i), 0 < k' i * (1 * W A B K (n - 1) t) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    refine ⟨i, hab i, fun t ht => ?_⟩
    have hp := hW.2 i.val (by have := i.isLt; omega) t (by rw [hAi]; exact ht.1.le)
      (by rw [hBi]; exact ht.2.le)
    have hps : 0 < k i * sg K i.val := by
      rw [← hKi i]
      exact sg_mul_pos K i.val (by rw [hKi i]; exact hi)
    have e : k' i * (1 * W A B K (n - 1) t) =
        (k i * sg K i.val) * (sg K i.val * sg K (n - 1) * W A B K (n - 1) t) := by
      rw [hk']
      calc sg K (n - 1) * k i * (1 * W A B K (n - 1) t)
          = (sg K i.val * sg K i.val) * (sg K (n - 1) * k i * W A B K (n - 1) t) := by
            rw [sg_sq]; ring
        _ = (k i * sg K i.val) * (sg K i.val * sg K (n - 1) * W A B K (n - 1) t) := by ring
    rw [e]
    exact mul_pos hps hp
  have hform : ∀ x, B (n - 1) ≤ x → Q k' a b (fun _ => 1) (-1/2) x =
      ∑ i, k' i * (2 * (Real.sqrt (x - a i) - Real.sqrt (x - b i))) := by
    intro x _
    unfold Q
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    exact int_formula (a i) (b i) x
  have hZ' : ∀ x ∈ Z, B (n - 1) ≤ x ∧ Q k' a b (fun _ => 1) (-1/2) x = 0 := by
    intro x hx
    obtain ⟨hbx, hgx⟩ := hZ x hx
    have hRx : B (n - 1) ≤ x := by
      rw [hB (n - 1) hNn]
      exact hbx _
    refine ⟨hRx, ?_⟩
    rw [hform x hRx]
    unfold g at hgx
    have e : ∑ i, k' i * (2 * (Real.sqrt (x - a i) - Real.sqrt (x - b i))) =
        (2 * sg K (n - 1)) * ∑ i, k i * (Real.sqrt (x - a i) - Real.sqrt (x - b i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hk']
      ring
    rw [e, hgx, mul_zero]
  have h7 := int_closed k' a b hab A B K (B (n - 1)) hbR hform (n - 1) hmid h1 h2 Z hZ'
  have h8 := C_le K (n - 1)
  omega

/-! ### Sharpness -/

theorem sharp {n : ℕ} (hn : 1 ≤ n) (φ : Fin n → ℝ → ℝ) (Z : Finset ℝ) (hZ : Z.card = n - 1) :
    ∃ k : Fin n → ℝ, k ≠ 0 ∧ ∀ x ∈ Z, ∑ i, k i * φ i x = 0 := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ := fun r i =>
    if h : r.val < n - 1 then φ i (Z.orderEmbOfFin hZ ⟨r.val, h⟩) else 0
  have hdet : M.det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero (⟨n - 1, by omega⟩ : Fin n) (fun i => by simp [M])
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨v, hv0, fun x hx => ?_⟩
  have hxr : x ∈ Set.range (Z.orderEmbOfFin hZ) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨m, rfl⟩ := hxr
  have hm := m.isLt
  have h1 : ∑ i, M ⟨m.val, by omega⟩ i * v i = 0 := congrFun hv ⟨m.val, by omega⟩
  have h2 : ∀ i, M ⟨m.val, by omega⟩ i = φ i (Z.orderEmbOfFin hZ m) := by
    intro i
    first
      | exact dif_pos hm
      | simp [M]
  calc ∑ i, v i * φ i (Z.orderEmbOfFin hZ m) = ∑ i, M ⟨m.val, by omega⟩ i * v i :=
        Finset.sum_congr rfl (fun i _ => by rw [h2 i, mul_comm])
    _ = 0 := h1

end Zc447673

theorem OMA.solution : type_of% @OMA.S_mo_447673_roots.main := by
  intro n hn a b hab hba
  refine ⟨fun k hk Z hZ => Zc447673.part1 n hn a b hab hba k hk Z hZ,
    fun k hk Z hZ => Zc447673.part2 n hn a b hab hba k hk Z hZ, fun Z hZc _ => ?_,
    fun Z hZc _ => ?_⟩
  · obtain ⟨k, hk, hz⟩ := Zc447673.sharp (by omega) (fun i x => Real.sqrt (x - a i)) Z hZc
    exact ⟨k, hk, hz⟩
  · obtain ⟨k, hk, hz⟩ := Zc447673.sharp (by omega)
      (fun i x => Real.sqrt (x - a i) - Real.sqrt (x - b i)) Z hZc
    exact ⟨k, hk, hz⟩
