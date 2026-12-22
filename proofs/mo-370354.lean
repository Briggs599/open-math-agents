import OMAStatements.S_mo_370354
import Mathlib

namespace D266mo370354
open OMA.S_mo_370354

/-! ## Dynkin-index derivations -/

theorem I_zero {r : ℕ} {d idx : Fin r → ℤ} {I : MvPolynomial (Fin r) ℤ → ℤ}
    (hI : isDynkinDerivation d idx I) : I 0 = 0 := by
  have h := hI.1 0 0
  rw [add_zero] at h
  omega

theorem I_one {r : ℕ} {d idx : Fin r → ℤ} {I : MvPolynomial (Fin r) ℤ → ℤ}
    (hI : isDynkinDerivation d idx I) : I 1 = 0 := by
  have h := hI.2.1 1 1
  rw [mul_one, map_one] at h
  omega

theorem I_C {r : ℕ} {d idx : Fin r → ℤ} {I : MvPolynomial (Fin r) ℤ → ℤ}
    (hI : isDynkinDerivation d idx I) (a : ℤ) : I (MvPolynomial.C a) = 0 := by
  induction a using Int.induction_on
  · rw [map_zero]; exact I_zero hI
  · rename_i n ih
    rw [map_add, map_one, hI.1, ih, I_one hI] <;> norm_num
  · rename_i n ih
    have e : (MvPolynomial.C (-(n : ℤ) - 1) : MvPolynomial (Fin r) ℤ) + 1 =
        MvPolynomial.C (-(n : ℤ)) := by
      rw [map_sub, map_one, sub_add_cancel]
    have h := hI.1 (MvPolynomial.C (-(n : ℤ) - 1)) 1
    rw [e, ih, I_one hI] at h
    omega

theorem deriv_dvd {r : ℕ} (d idx : Fin r → ℤ) (I : MvPolynomial (Fin r) ℤ → ℤ) (g : ℤ)
    (hI : isDynkinDerivation d idx I) (hg : ∀ i : Fin r, g ∣ idx i)
    (p : MvPolynomial (Fin r) ℤ) : g ∣ I p := by
  induction p using MvPolynomial.induction_on
  · rename_i a
    rw [I_C hI a]
    exact dvd_zero g
  · rename_i p q hp hq
    rw [hI.1]
    exact dvd_add hp hq
  · rename_i p i hp
    rw [hI.2.1, hI.2.2]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right (hg i) _)

theorem pderivX_eval {r : ℕ} (d : Fin r → ℤ) (i n : Fin r) :
    MvPolynomial.eval d (MvPolynomial.pderiv i (MvPolynomial.X n : MvPolynomial (Fin r) ℤ)) =
      if i = n then 1 else 0 := by
  by_cases h : i = n
  · subst h
    rw [MvPolynomial.pderiv_X_self, map_one, if_pos rfl]
  · rw [if_neg h]
    first
    | rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h), map_zero]
    | rw [MvPolynomial.pderiv_X_of_ne h, map_zero]
    | simp [MvPolynomial.pderiv_X, Pi.single_apply, h, Ne.symm h]

theorem deriv_formula {r : ℕ} (d idx : Fin r → ℤ) (I : MvPolynomial (Fin r) ℤ → ℤ)
    (hI : isDynkinDerivation d idx I) (p : MvPolynomial (Fin r) ℤ) :
    I p = ∑ i, idx i * MvPolynomial.eval d (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on
  · rename_i a
    rw [I_C hI a]
    simp [MvPolynomial.pderiv_C]
  · rename_i p q hp hq
    rw [hI.1, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, mul_add]
  · rename_i p n hp
    rw [hI.2.1, hI.2.2, MvPolynomial.eval_X, hp]
    have expand : ∀ i, idx i * MvPolynomial.eval d (MvPolynomial.pderiv i (p * MvPolynomial.X n)) =
        MvPolynomial.eval d p * (idx i * (if i = n then 1 else 0)) +
          d n * (idx i * MvPolynomial.eval d (MvPolynomial.pderiv i p)) := by
      intro i
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        pderivX_eval d i n, MvPolynomial.eval_X]
      ring
    rw [Finset.sum_congr rfl (fun i _ => expand i), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hs : ∑ i, idx i * (if i = n then (1 : ℤ) else 0) = idx n := by
      simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    rw [hs]
    ring

theorem e6_selfdual (I : MvPolynomial (Fin 6) ℤ → ℤ)
    (hI : isDynkinDerivation ![27, 78, 351, 2925, 351, 27] ![6, 24, 150, 1800, 150, 6] I)
    (p : MvPolynomial (Fin 6) ℤ) (hp : dualE6 p = p) : (12 : ℤ) ∣ I p := by
  set d : Fin 6 → ℤ := ![27, 78, 351, 2925, 351, 27] with hd
  set σ : Fin 6 → Fin 6 := ![5, 1, 4, 3, 2, 0] with hσdef
  have hσ : Function.Injective σ := by
    rw [hσdef]; decide
  have hdσ : d ∘ σ = d := by
    funext i; fin_cases i <;> rfl
  have hp' : MvPolynomial.rename σ p = p := hp
  have key : ∀ i, MvPolynomial.eval d (MvPolynomial.pderiv (σ i) p) =
      MvPolynomial.eval d (MvPolynomial.pderiv i p) := by
    intro i
    have h1 : MvPolynomial.pderiv (σ i) (MvPolynomial.rename σ p) =
        MvPolynomial.rename σ (MvPolynomial.pderiv i p) := MvPolynomial.pderiv_rename hσ i p
    rw [hp'] at h1
    rw [h1, MvPolynomial.eval_rename, hdσ]
  have k5 : MvPolynomial.eval d (MvPolynomial.pderiv 5 p) =
      MvPolynomial.eval d (MvPolynomial.pderiv 0 p) := key 0
  have k4 : MvPolynomial.eval d (MvPolynomial.pderiv 4 p) =
      MvPolynomial.eval d (MvPolynomial.pderiv 2 p) := key 2
  rw [deriv_formula _ _ I hI p, Fin.sum_univ_six, k5, k4]
  have e0 : (![6, 24, 150, 1800, 150, 6] : Fin 6 → ℤ) 0 = 6 := rfl
  have e1 : (![6, 24, 150, 1800, 150, 6] : Fin 6 → ℤ) 1 = 24 := rfl
  have e2 : (![6, 24, 150, 1800, 150, 6] : Fin 6 → ℤ) 2 = 150 := rfl
  have e3 : (![6, 24, 150, 1800, 150, 6] : Fin 6 → ℤ) 3 = 1800 := rfl
  have e4 : (![6, 24, 150, 1800, 150, 6] : Fin 6 → ℤ) 4 = 150 := rfl
  have e5 : (![6, 24, 150, 1800, 150, 6] : Fin 6 → ℤ) 5 = 6 := rfl
  rw [e0, e1, e2, e3, e4, e5]
  exact ⟨MvPolynomial.eval d (MvPolynomial.pderiv 0 p) +
      2 * MvPolynomial.eval d (MvPolynomial.pderiv 1 p) +
      25 * MvPolynomial.eval d (MvPolynomial.pderiv 2 p) +
      150 * MvPolynomial.eval d (MvPolynomial.pderiv 3 p), by ring⟩

/-! ## Monotonicity of the E7 index -/

theorem dotVec_eq {m : ℕ} (u v : Fin m → ℚ) : dotVec u v = ∑ t, u t * v t := by
  unfold dotVec
  rw [Fin.sum_univ_def]

theorem dotL {r m : ℕ} (a : Fin r → ℚ) (ω : Fin r → Fin m → ℚ) (v : Fin m → ℚ) :
    dotVec (fun t => ∑ i, a i * ω i t) v = ∑ i, a i * dotVec (ω i) v := by
  simp only [dotVec_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  ring

theorem dotR {r m : ℕ} (u : Fin m → ℚ) (b : Fin r → ℚ) (ω : Fin r → Fin m → ℚ) :
    dotVec u (fun t => ∑ j, b j * ω j t) = ∑ j, b j * dotVec u (ω j) := by
  simp only [dotVec_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  ring

def lamv (n : Fin 7 → ℕ) : Fin 8 → ℚ :=
  fun t => ((List.finRange 7).map fun i => (n i : ℚ) * e7Omegas i t).sum
def rhov : Fin 8 → ℚ := fun t => ((List.finRange 7).map fun i => e7Omegas i t).sum

def factor (n : Fin 7 → ℕ) (α : Fin 8 → ℚ) : ℚ :=
  (∑ i, ((n i : ℚ) + 1) * dotVec (e7Omegas i) α) / dotVec rhov α

def quadv (n : Fin 7 → ℕ) : ℚ :=
  ∑ i, (n i : ℚ) * ∑ j, ((n j : ℚ) + 2) * dotVec (e7Omegas i) (e7Omegas j)

theorem factor_eq (n : Fin 7 → ℕ) (α : Fin 8 → ℚ) :
    dotVec (fun t => lamv n t + rhov t) α / dotVec rhov α = factor n α := by
  have e : (fun t => lamv n t + rhov t) = fun t => ∑ i, ((n i : ℚ) + 1) * e7Omegas i t := by
    funext t
    simp only [lamv, rhov, ← Fin.sum_univ_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, dotL] <;> rfl

theorem quad_eq (n : Fin 7 → ℕ) :
    dotVec (lamv n) (fun t => lamv n t + 2 * rhov t) = quadv n := by
  have e1 : lamv n = fun t => ∑ i, (n i : ℚ) * e7Omegas i t := by
    funext t
    simp only [lamv, ← Fin.sum_univ_def]
  have e2 : (fun t => lamv n t + 2 * rhov t) = fun t => ∑ j, ((n j : ℚ) + 2) * e7Omegas j t := by
    funext t
    simp only [lamv, rhov, ← Fin.sum_univ_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e2, e1, dotL]
  unfold quadv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotR]

theorem idx_eq (n : Fin 7 → ℕ) : dynkinIdxSU e7PosRoots e7Omegas 133 n =
    (e7PosRoots.map (factor n)).prod / 133 * quadv n := by
  have hW : weylDim e7PosRoots e7Omegas n = (e7PosRoots.map (factor n)).prod := by
    show (e7PosRoots.map fun α => dotVec (fun t => lamv n t + rhov t) α / dotVec rhov α).prod = _
    congr 1
    first
    | exact List.map_congr_left (fun α _ => factor_eq n α)
    | exact List.map_congr (fun α _ => factor_eq n α)
    | (congr 1; funext α; exact factor_eq n α)
  show weylDim e7PosRoots e7Omegas n / 133 * dotVec (lamv n) (fun t => lamv n t + 2 * rhov t) = _
  rw [hW, quad_eq]

theorem prod_mono {X : Type} (L : List X) (f g : X → ℚ)
    (h : ∀ x ∈ L, 0 ≤ f x ∧ f x ≤ g x) :
    (L.map f).prod ≤ (L.map g).prod ∧ 0 ≤ (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_le_mul ha.2 ih'.1 ih'.2 (le_trans ha.1 ha.2), mul_nonneg ha.1 ih'.2⟩

theorem omega_root_nonneg : ∀ α ∈ e7PosRoots, ∀ i : Fin 7, 0 ≤ dotVec (e7Omegas i) α := by
  decide +kernel

theorem rho_root_pos : ∀ α ∈ e7PosRoots, 0 < dotVec rhov α := by
  decide +kernel

theorem gram_nonneg : ∀ i j : Fin 7, 0 ≤ dotVec (e7Omegas i) (e7Omegas j) := by
  decide +kernel

theorem rhov_pos (α : Fin 8 → ℚ) (hα : α ∈ e7PosRoots) : 0 < dotVec rhov α :=
  rho_root_pos α hα

theorem factor_mono (n n' : Fin 7 → ℕ) (hn : ∀ i, n i ≤ n' i) (α : Fin 8 → ℚ)
    (hα : α ∈ e7PosRoots) : 0 ≤ factor n α ∧ factor n α ≤ factor n' α := by
  have hD := rhov_pos α hα
  have hc := omega_root_nonneg α hα
  unfold factor
  constructor
  · apply div_nonneg _ hD.le
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hc i)
  · have hnum : ∑ i, ((n i : ℚ) + 1) * dotVec (e7Omegas i) α ≤
        ∑ i, ((n' i : ℚ) + 1) * dotVec (e7Omegas i) α := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hc i)
      have : (n i : ℚ) ≤ n' i := by exact_mod_cast hn i
      linarith
    first
    | exact div_le_div_of_nonneg_right hnum hD.le
    | exact (div_le_div_iff_of_pos_right hD).2 hnum
    | gcongr

theorem quad_mono (n n' : Fin 7 → ℕ) (hn : ∀ i, n i ≤ n' i) :
    0 ≤ quadv n ∧ quadv n ≤ quadv n' := by
  have hS : ∀ i, 0 ≤ ∑ j, ((n j : ℚ) + 2) * dotVec (e7Omegas i) (e7Omegas j) ∧
      ∑ j, ((n j : ℚ) + 2) * dotVec (e7Omegas i) (e7Omegas j) ≤
        ∑ j, ((n' j : ℚ) + 2) * dotVec (e7Omegas i) (e7Omegas j) := by
    intro i
    constructor
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (gram_nonneg i j)
    · refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (gram_nonneg i j)
      have : (n j : ℚ) ≤ n' j := by exact_mod_cast hn j
      linarith
  unfold quadv
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hS i).1
  · refine Finset.sum_le_sum fun i _ => ?_
    have : (n i : ℚ) ≤ n' i := by exact_mod_cast hn i
    exact mul_le_mul this (hS i).2 (hS i).1 (by positivity)

theorem idx_mono (n n' : Fin 7 → ℕ) (hn : ∀ i, n i ≤ n' i) :
    0 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n ∧
      dynkinIdxSU e7PosRoots e7Omegas 133 n ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n' := by
  rw [idx_eq, idx_eq]
  have hW := prod_mono e7PosRoots (factor n) (factor n')
    (fun α hα => factor_mono n n' hn α hα)
  have hQ := quad_mono n n' hn
  have hW1 : (e7PosRoots.map (factor n)).prod / 133 ≤ (e7PosRoots.map (factor n')).prod / 133 := by
    first
    | exact div_le_div_of_nonneg_right hW.1 (by norm_num)
    | linarith [hW.1]
  have hW0 : 0 ≤ (e7PosRoots.map (factor n)).prod / 133 := div_nonneg hW.2 (by norm_num)
  exact ⟨mul_nonneg hW0 hQ.1, mul_le_mul hW1 hQ.2 hQ.1 (le_trans hW0 hW1)⟩

theorem fund_vals_12 : ∀ i : Fin 7, 12 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt i) := by
  decide +kernel

theorem fund_vals_36 : ∀ i : Fin 7, i ≠ 6 → 36 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt i) := by
  decide +kernel

theorem two_w6 : 36 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 (fun j => if j = 6 then 2 else 0) := by
  decide +kernel

theorem I_w0 : dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt 0) = 36 := by decide +kernel
theorem I_w6 : dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt 6) = 12 := by decide +kernel

theorem fund_le (n : Fin 7 → ℕ) (i : Fin 7) (h : n i ≠ 0) : ∀ j, fundWt i j ≤ n j := by
  intro j
  unfold fundWt
  split_ifs with hj
  · subst hj; omega
  · exact Nat.zero_le _

theorem bound12 (n : Fin 7 → ℕ) (hn : n ≠ 0) : 12 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hn (funext hc)
  exact le_trans (fund_vals_12 i) (idx_mono _ _ (fund_le n i hi)).2

theorem bound36 (n : Fin 7 → ℕ) (hn : n ≠ 0) (hpar : (n 1 + n 4 + n 6) % 2 = 0) :
    36 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n := by
  by_cases h : ∃ i, i ≠ 6 ∧ n i ≠ 0
  · obtain ⟨i, hi6, hi⟩ := h
    exact le_trans (fund_vals_36 i hi6) (idx_mono _ _ (fund_le n i hi)).2
  · push_neg at h
    have h1 : n 1 = 0 := h 1 (by decide)
    have h4 : n 4 = 0 := h 4 (by decide)
    have h6 : n 6 ≠ 0 := by
      intro h6
      apply hn
      funext i
      by_cases hi : i = 6
      · subst hi; exact h6
      · exact h i hi
    have h62 : 2 ≤ n 6 := by omega
    refine le_trans two_w6 (idx_mono _ _ ?_).2
    intro j
    show (if j = 6 then 2 else 0) ≤ n j
    split_ifs with hj
    · subst hj; exact h62
    · exact Nat.zero_le _

theorem idx_zero : dynkinIdxSU e7PosRoots e7Omegas 133 0 = 0 := by decide +kernel

theorem idx_gap (n : Fin 7 → ℕ) :
    dynkinIdxSU e7PosRoots e7Omegas 133 n = 0 ∨ 12 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n := by
  by_cases hn : n = 0
  · subst hn
    exact Or.inl idx_zero
  · exact Or.inr (bound12 n hn)

theorem idx_gap_orth (n : Fin 7 → ℕ) (hpar : (n 1 + n 4 + n 6) % 2 = 0) :
    dynkinIdxSU e7PosRoots e7Omegas 133 n / 2 = 0 ∨
      12 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n / 2 := by
  by_cases hn : n = 0
  · subst hn
    left
    rw [idx_zero]
    norm_num
  · right
    have := bound36 n hn hpar
    linarith

theorem sum_gap (L : List ℚ) (h : ∀ x ∈ L, x = 0 ∨ 12 ≤ x) : L.sum = 0 ∨ 12 ≤ L.sum := by
  induction L with
  | nil => left; simp
  | cons a L ih =>
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    rw [List.sum_cons]
    have hL : 0 ≤ L.sum := by rcases ih' with h' | h' <;> linarith
    rcases ha with ha | ha
    · rw [ha, zero_add]; exact ih'
    · right; linarith

theorem not_six (T : ℚ) (hT : T = 0 ∨ 12 ≤ T) (k : ℤ) : ((6 : ℤ) : ℚ) ≠ (k : ℚ) * T := by
  intro h
  push_cast at h
  rcases hT with hT | hT
  · rw [hT, mul_zero] at h; norm_num at h
  · rcases lt_trichotomy k 0 with hk | hk | hk
    · have : (k : ℚ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith
    · rw [hk] at h; norm_num at h
    · have : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith

theorem not_classical_six : ¬ isClassicalE7 6 := by
  intro h
  unfold isClassicalE7 at h
  rcases h with ⟨k, L, hc⟩ | ⟨k, Lo, Ls, hpar, hc⟩
  · refine not_six _ (sum_gap _ ?_) k hc
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨n, _, rfl⟩ := hx
    exact idx_gap n
  · refine not_six _ ?_ k hc
    have hA := sum_gap (Lo.map (fun n => dynkinIdxSU e7PosRoots e7Omegas 133 n / 2)) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      exact idx_gap_orth n (hpar n hn))
    have hB := sum_gap (Ls.map (dynkinIdxSU e7PosRoots e7Omegas 133)) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨n, _, rfl⟩ := hx
      exact idx_gap n)
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · left; rw [hA, hB, add_zero]
    · right; rw [hA, zero_add]; exact hB
    · right; rw [hB, add_zero]; exact hA
    · right; linarith

theorem classical12 : isClassicalE7 12 := by
  unfold isClassicalE7
  left
  refine ⟨1, [fundWt 6], ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, I_w6]
  norm_num

theorem classical18 : isClassicalE7 18 := by
  unfold isClassicalE7
  right
  refine ⟨1, [fundWt 0], [], ?_, ?_⟩
  · intro n hn
    rw [List.mem_singleton] at hn
    subst hn
    decide
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, I_w0]
    norm_num

theorem vc_of_dvd (c : ℤ) (hc : (6 : ℤ) ∣ c) : isVirtuallyClassicalE7 c := by
  unfold isVirtuallyClassicalE7
  have h12 : (12 : ℤ) ∈ AddSubgroup.closure {x : ℤ | isClassicalE7 x} :=
    AddSubgroup.subset_closure classical12
  have h18 : (18 : ℤ) ∈ AddSubgroup.closure {x : ℤ | isClassicalE7 x} :=
    AddSubgroup.subset_closure classical18
  have h6 : (6 : ℤ) ∈ AddSubgroup.closure {x : ℤ | isClassicalE7 x} := by
    have := AddSubgroup.sub_mem _ h18 h12
    norm_num at this
    exact this
  obtain ⟨q, rfl⟩ := hc
  have := AddSubgroup.zsmul_mem _ h6 q
  rw [smul_eq_mul, mul_comm] at this
  exact this

theorem rep_sum0 (a : ℕ) : ((List.replicate a (fundWt 0)).map
    (fun n => dynkinIdxSU e7PosRoots e7Omegas 133 n / 2)).sum = (a : ℚ) * 18 := by
  induction a with
  | zero => simp
  | succ a ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, ih, I_w0]
    push_cast
    ring

theorem rep_sum6 (b : ℕ) : ((List.replicate b (fundWt 6)).map
    (dynkinIdxSU e7PosRoots e7Omegas 133)).sum = (b : ℚ) * 12 := by
  induction b with
  | zero => simp
  | succ b ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, ih, I_w6]
    push_cast
    ring

theorem classical_mul (m : ℤ) (hm : 2 ≤ |m|) : isClassicalE7 (6 * m) := by
  have key : ∀ (k : ℤ) (a b : ℕ), m = k * (3 * (a : ℤ) + 2 * (b : ℤ)) →
      isClassicalE7 (6 * m) := by
    intro k a b hk
    unfold isClassicalE7
    right
    refine ⟨k, List.replicate a (fundWt 0), List.replicate b (fundWt 6), ?_, ?_⟩
    · intro n hn
      rw [List.eq_of_mem_replicate hn]
      decide
    · rw [rep_sum0, rep_sum6, hk]
      push_cast
      ring
  by_cases h0 : 0 ≤ m
  · obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le h0
    rw [abs_of_nonneg h0, hM] at hm
    refine key 1 (M % 2) ((M - 3 * (M % 2)) / 2) ?_
    rw [hM]
    omega
  · obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    rw [abs_of_neg (by omega), hM] at hm
    refine key (-1) (M % 2) ((M - 3 * (M % 2)) / 2) ?_
    omega

end D266mo370354

open D266mo370354 in
theorem OMA.solution : type_of% @OMA.S_mo_370354.main := by
  refine ⟨by decide +kernel, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro r d idx I g hI hg p
    exact deriv_dvd d idx I g hI hg p
  · intro I hI p hp
    exact e6_selfdual I hI p hp
  · intro n hn
    exact bound12 n hn
  · intro n hn hpar
    exact bound36 n hn hpar
  · exact vc_of_dvd 6 (dvd_refl 6)
  · exact not_classical_six
  · intro c hc
    exact vc_of_dvd c hc
  · intro m hm
    exact classical_mul m hm
