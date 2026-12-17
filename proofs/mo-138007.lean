import OMAStatements.S_mo_138007
import Mathlib

/-! Own proof of mo-138007 (lane D183).
Part 1 (Schmidt). With `A n` the number of effective divisors of degree `n`, put
`p m = A m - (q+1) A (m-1) + q A (m-2)` (negative indices give `0`); then
`(1-T)(1-qT) Z = Σ p m T^m`. Riemann–Roch for `n ≥ 2g-1` gives `A n = h (1 + q + ⋯ + q^{n-g})`,
which kills `p m` for `m > 2g` and makes `Σ p m = A(2g) - q A(2g-1) = h`. With
`E n = Σ_c q^{dimL n c}` for `n ≥ 0` and `E n = h` for `n < 0` one has
`(q-1) p m = E m - (q+1) E (m-1) + q E (m-2)` and the duality
`q^g E n = q^{n+1} E (2g-2-n)` for `n ≥ -1`, which yields `q^m p (2g-m) = q^g p m`;
`m = 2g` gives the leading coefficient `q^g`.
Part 2. `(1 - T^d) E_d = 1` and `(1 - T^d) G_d = d T^d` for `G_d = Σ_{k ≥ 1} d T^{dk}`, so
`T E_d' = E_d G_d`; the logarithmic derivative of a product of powers is the weighted sum, and
the coefficients of `Σ_d c_d G_d` up to degree `M` are the point counts. -/

namespace OMA.S_mo_138007.Proof

open OMA.S_mo_138007
open PowerSeries

/-! ## Part 2 -/

/-- `Σ_{k ≥ 1} d T^{dk}`. -/
noncomputable def Gd (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if d ∣ n ∧ n ≠ 0 then (d : ℤ) else 0

theorem dvd_sub_iff (d n : ℕ) (h : d ≤ n) : d ∣ n - d ↔ d ∣ n := by
  have e : n = n - d + d := (Nat.sub_add_cancel h).symm
  constructor
  · intro h1
    rw [e]
    exact dvd_add h1 (dvd_refl d)
  · intro h1
    rw [e] at h1
    exact (Nat.dvd_add_right (dvd_refl d)).mp (by rwa [add_comm] at h1)

theorem E_inv (d : ℕ) (hd : 1 ≤ d) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) * eulerFactor d = 1 := by
  ext n
  simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', eulerFactor, coeff_mk, coeff_one]
  by_cases hn : n = 0
  · subst hn
    have : ¬ d ≤ 0 := by omega
    simp [this]
  · rw [if_neg hn]
    by_cases hdn : d ≤ n
    · rw [if_pos hdn]
      simp [dvd_sub_iff d n hdn]
    · rw [if_neg hdn]
      have hnd : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
      simp [hnd]

theorem G_rel (d : ℕ) (hd : 1 ≤ d) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) * Gd d = PowerSeries.C (d : ℤ) * PowerSeries.X ^ d := by
  ext n
  simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', Gd, coeff_mk, coeff_C_mul, coeff_X_pow]
  by_cases hnd : n = d
  · have h1 : d ∣ n := ⟨1, by omega⟩
    have h2 : n ≠ 0 := by omega
    have h3 : n - d = 0 := by omega
    rw [if_pos hnd, if_pos (show d ≤ n by omega), h3]
    simp [h1, h2]
  · rw [if_neg hnd, mul_zero]
    by_cases hdn : d ≤ n
    · have h1 : n ≠ 0 := by omega
      have h2 : n - d ≠ 0 := by omega
      rw [if_pos hdn]
      simp [dvd_sub_iff d n hdn, h1, h2]
    · rw [if_neg hdn]
      by_cases hn : n = 0
      · simp [hn]
      · have hnd' : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
        simp [hnd']

theorem one_sub_ne (d : ℕ) (hd : 1 ≤ d) : (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 0) h
  rw [map_sub, coeff_one, coeff_X_pow] at this
  have hd0 : (0 : ℕ) ≠ d := by omega
  simp [hd0] at this

theorem XDE (d : ℕ) (hd : 1 ≤ d) :
    PowerSeries.X * derivative ℤ (eulerFactor d) = eulerFactor d * Gd d := by
  have hD := congrArg (derivative ℤ) (E_inv d hd)
  simp only [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, mul_one, zero_sub] at hD
  have hXd : (PowerSeries.X : PowerSeries ℤ) * PowerSeries.X ^ (d - 1) = PowerSeries.X ^ d := by
    rw [← pow_succ']
    congr 1
    omega
  have hG := G_rel d hd
  have hC : (PowerSeries.C (d : ℤ) : PowerSeries ℤ) = ((d : ℕ) : PowerSeries ℤ) := map_natCast _ d
  rw [hC] at hG
  have key : (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) *
      (PowerSeries.X * derivative ℤ (eulerFactor d)) =
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) * (eulerFactor d * Gd d) := by
    linear_combination PowerSeries.X * hD + (eulerFactor d) * (d : PowerSeries ℤ) * hXd -
      (eulerFactor d) * hG
  exact mul_left_cancel₀ (one_sub_ne d hd) key

theorem XD_pow (f g : PowerSeries ℤ) (h : PowerSeries.X * derivative ℤ f = f * g) (e : ℕ) :
    PowerSeries.X * derivative ℤ (f ^ e) = f ^ e * ((e : PowerSeries ℤ) * g) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination (f ^ e) * h + f * ih

theorem XD_prod (s : Finset ℕ) (f g : ℕ → PowerSeries ℤ) (e : ℕ → ℕ)
    (h : ∀ d ∈ s, PowerSeries.X * derivative ℤ (f d) = f d * g d) :
    PowerSeries.X * derivative ℤ (∏ d ∈ s, f d ^ e d) =
      (∏ d ∈ s, f d ^ e d) * ∑ d ∈ s, (e d : PowerSeries ℤ) * g d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 := XD_pow (f a) (g a) (h a (Finset.mem_insert_self a s)) (e a)
    have h2 := ih (fun d hd => h d (Finset.mem_insert_of_mem hd))
    linear_combination (f a ^ e a) * h2 + (∏ d ∈ s, f d ^ e d) * h1

theorem coeff_Gtot (c : ℕ → ℕ) (M j : ℕ) (hj : j ≤ M) :
    PowerSeries.coeff j (∑ d ∈ Finset.Icc 1 M, (c d : PowerSeries ℤ) * Gd d) =
      PowerSeries.coeff j (PowerSeries.mk fun k => if k = 0 then 0 else (pointCount c k : ℤ)) := by
  rw [map_sum, coeff_mk]
  have hterm : ∀ d ∈ Finset.Icc 1 M, PowerSeries.coeff j ((c d : PowerSeries ℤ) * Gd d) =
      if d ∣ j ∧ j ≠ 0 then (d : ℤ) * (c d : ℤ) else 0 := by
    intro d _
    rw [← map_natCast (PowerSeries.C (R := ℤ)) (c d), coeff_C_mul, Gd, coeff_mk]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hj0 : j = 0
  · simp [hj0]
  · rw [if_neg hj0, pointCount]
    push_cast
    simp only [hj0, ne_eq, not_false_eq_true, and_true]
    refine (Finset.sum_subset (fun d hd => ?_) (fun d hd hnot => ?_)).symm
    · rw [Finset.mem_Icc] at hd ⊢
      omega
    · rw [Finset.mem_Icc] at hd hnot
      have hnd : ¬ d ∣ j := fun h => hnot ⟨hd.1, Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) h⟩
      simp [hnd]

theorem part2 (c : ℕ → ℕ) (M m : ℕ) (hm : m ≤ M) :
    PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative ℤ (eulerProduct c M)) =
    PowerSeries.coeff m
      (eulerProduct c M * PowerSeries.mk fun k => if k = 0 then 0 else (pointCount c k : ℤ)) := by
  have hX : PowerSeries.X * derivative ℤ (eulerProduct c M) =
      eulerProduct c M * ∑ d ∈ Finset.Icc 1 M, (c d : PowerSeries ℤ) * Gd d := by
    unfold eulerProduct
    exact XD_prod _ _ _ _ (fun d hd => XDE d (Finset.mem_Icc.mp hd).1)
  rw [hX, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp2 : p.2 ≤ m := Finset.HasAntidiagonal.antidiagonal.snd_le hp
  rw [coeff_Gtot c M p.2 (by omega)]

/-! ## Part 1 -/

section Part1

variable (q h : ℕ) (dimL : ℕ → Fin h → ℕ)

/-- `1 + q + ⋯ + q^{k-1}`. -/
def S (k : ℕ) : ℤ := ∑ j ∈ Finset.range k, (q : ℤ) ^ j

theorem S_succ (k : ℕ) : S q (k + 1) = (q : ℤ) * S q k + 1 := by
  unfold S
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ∑ j ∈ Finset.range (k + 1), (q : ℤ) ^ j =
        ∑ j ∈ Finset.range k, (q : ℤ) ^ j + (q : ℤ) ^ k := Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ _ (k + 1)]
    linear_combination ih - (q : ℤ) * hs

/-- `A n` as an integer. -/
def Aq (n : ℕ) : ℤ := (effDivCount q h dimL n : ℤ)

theorem Aq_eq (n : ℕ) : Aq q h dimL n = ∑ c : Fin h, S q (dimL n c) := by
  simp [Aq, effDivCount, S]

theorem Aq_big (g : ℕ) (H1 : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g)
    (n : ℕ) (hn : 2 * g ≤ n + 1) : Aq q h dimL n = (h : ℤ) * S q (n + 1 - g) := by
  rw [Aq_eq]
  simp only [H1 n hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The coefficients of `P`. -/
def pc : ℕ → ℤ
  | 0 => Aq q h dimL 0
  | 1 => Aq q h dimL 1 - ((q : ℤ) + 1) * Aq q h dimL 0
  | m + 2 => Aq q h dimL (m + 2) - ((q : ℤ) + 1) * Aq q h dimL (m + 1) + (q : ℤ) * Aq q h dimL m

theorem series_eq :
    (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) * zetaSeries q h dimL =
      PowerSeries.mk (pc q h dimL) := by
  have e : (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) * zetaSeries q h dimL =
      zetaSeries q h dimL - PowerSeries.C ((q : ℤ) + 1) * (PowerSeries.X * zetaSeries q h dimL) +
        PowerSeries.C (q : ℤ) * (PowerSeries.X * (PowerSeries.X * zetaSeries q h dimL)) := by
    rw [map_add, map_one]
    ring
  rw [e]
  have hF : ∀ n, PowerSeries.coeff n (zetaSeries q h dimL) = Aq q h dimL n := fun n => by
    simp only [zetaSeries, coeff_mk]
    rfl
  ext n
  rw [coeff_mk, map_add (PowerSeries.coeff n), map_sub (PowerSeries.coeff n), coeff_C_mul,
    coeff_C_mul]
  rcases n with _ | _ | k
  · rw [coeff_zero_X_mul, coeff_zero_X_mul, hF]
    show Aq q h dimL 0 - ((q : ℤ) + 1) * 0 + (q : ℤ) * 0 = Aq q h dimL 0
    ring
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul, hF, hF]
    show Aq q h dimL 1 - ((q : ℤ) + 1) * Aq q h dimL 0 + (q : ℤ) * 0 =
      Aq q h dimL 1 - ((q : ℤ) + 1) * Aq q h dimL 0
    ring
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, hF, hF, hF]
    rfl

theorem pc_vanish (g : ℕ) (H1 : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g)
    (m : ℕ) (hm : 2 * g + 1 ≤ m) : pc q h dimL m = 0 := by
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    obtain rfl : g = 0 := by omega
    show Aq q h dimL 1 - ((q : ℤ) + 1) * Aq q h dimL 0 = 0
    rw [Aq_big q h dimL 0 H1 1 (by omega), Aq_big q h dimL 0 H1 0 (by omega)]
    simp only [S, Nat.add_zero, Nat.sub_zero, zero_add, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, pow_zero, pow_one]
    ring
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk : 2 * g ≤ k + 1 := by omega
  rw [pc, Aq_big q h dimL g H1 (k + 2) (by omega), Aq_big q h dimL g H1 (k + 1) (by omega),
    Aq_big q h dimL g H1 k hk]
  have e2 : k + 2 + 1 - g = (k + 1 - g) + 2 := by omega
  have e1 : k + 1 + 1 - g = (k + 1 - g) + 1 := by omega
  rw [e2, e1]
  simp only [S, Finset.sum_range_succ]
  ring

theorem pc_tsum (M : ℕ) :
    ∑ m ∈ Finset.range (M + 2), pc q h dimL m = Aq q h dimL (M + 1) - (q : ℤ) * Aq q h dimL M := by
  induction M with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pc, zero_add]
    ring
  | succ M ih =>
    show ∑ m ∈ Finset.range (M + 2 + 1), pc q h dimL m =
      Aq q h dimL (M + 2) - (q : ℤ) * Aq q h dimL (M + 1)
    rw [Finset.sum_range_succ, ih, pc]
    ring

/-- The polynomial `P`. -/
noncomputable def Ppoly (g : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (2 * g + 1), Polynomial.monomial m (pc q h dimL m)

theorem Ppoly_coeff (g : ℕ) (H1 : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g)
    (m : ℕ) : (Ppoly q h dimL g).coeff m = pc q h dimL m := by
  rw [Ppoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [Finset.mem_range] at hm
    exact (pc_vanish q h dimL g H1 m (by omega)).symm

/-! ### Duality via `E` -/

/-- `Σ_c q^{dimL n c}` in `ℚ`. -/
def Bq (n : ℕ) : ℚ := ∑ c : Fin h, (q : ℚ) ^ (dimL n c)

/-- `E n = Bq n` for `n ≥ 0` and `h` otherwise. -/
noncomputable def Ez (z : ℤ) : ℚ := if 0 ≤ z then Bq q h dimL z.toNat else (h : ℚ)

theorem Ez_nat (n : ℕ) : Ez q h dimL (n : ℤ) = Bq q h dimL n := by
  rw [Ez, if_pos (Int.natCast_nonneg n), Int.toNat_natCast]

theorem Ez_neg (z : ℤ) (hz : z < 0) : Ez q h dimL z = (h : ℚ) := by
  rw [Ez, if_neg (not_le.mpr hz)]

theorem hAB (n : ℕ) : ((q : ℚ) - 1) * (Aq q h dimL n : ℚ) = Bq q h dimL n - (h : ℚ) := by
  rw [Aq_eq, Bq]
  push_cast
  rw [Finset.mul_sum]
  have : ∀ c : Fin h, ((q : ℚ) - 1) * ((S q (dimL n c) : ℤ) : ℚ) = (q : ℚ) ^ (dimL n c) - 1 := by
    intro c
    rw [S]
    push_cast
    exact mul_geom_sum (q : ℚ) (dimL n c)
  rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_sub_distrib]
  simp

theorem hEp (m : ℕ) : ((q : ℚ) - 1) * (pc q h dimL m : ℚ) =
    Ez q h dimL (m : ℤ) - ((q : ℚ) + 1) * Ez q h dimL ((m : ℤ) - 1) +
      (q : ℚ) * Ez q h dimL ((m : ℤ) - 2) := by
  match m with
  | 0 =>
    rw [Ez_neg q h dimL (((0 : ℕ) : ℤ) - 1) (by norm_num),
      Ez_neg q h dimL (((0 : ℕ) : ℤ) - 2) (by norm_num), Ez_nat]
    simp only [pc]
    linear_combination hAB q h dimL 0
  | 1 =>
    have e1 : ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) := by norm_num
    rw [e1, Ez_nat, Ez_nat, Ez_neg q h dimL (((1 : ℕ) : ℤ) - 2) (by norm_num)]
    simp only [pc]
    push_cast
    linear_combination hAB q h dimL 1 - ((q : ℚ) + 1) * hAB q h dimL 0
  | k + 2 =>
    have e1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((k + 2 : ℕ) : ℤ) - 2 = ((k : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, Ez_nat, Ez_nat, Ez_nat]
    simp only [pc]
    push_cast
    linear_combination hAB q h dimL (k + 2) - ((q : ℚ) + 1) * hAB q h dimL (k + 1) +
      (q : ℚ) * hAB q h dimL k

theorem Bq_big (g : ℕ) (H1 : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g)
    (n : ℕ) (hn : 2 * g ≤ n + 1) : Bq q h dimL n = (h : ℚ) * (q : ℚ) ^ (n + 1 - g) := by
  rw [Bq]
  simp only [H1 n hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem duality (g : ℕ) (H1 : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g)
    (H2 : ∀ n : ℕ, n + 2 ≤ 2 * g →
      ∃ dual : Fin h ≃ Fin h, ∀ c : Fin h, dimL n c + g = dimL (2 * g - 2 - n) (dual c) + n + 1)
    (n : ℤ) (hn : -1 ≤ n) :
    (q : ℚ) ^ g * Ez q h dimL n =
      (q : ℚ) ^ ((n + 1).toNat) * Ez q h dimL (2 * (g : ℤ) - 2 - n) := by
  rcases lt_or_ge n 0 with hneg | hpos
  · -- n = -1
    have hn1 : n = -1 := by omega
    subst hn1
    rw [Ez_neg q h dimL (-1) (by norm_num), show ((-1 : ℤ) + 1).toNat = 0 by norm_num, pow_zero,
      one_mul]
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      rw [Ez_neg q h dimL (2 * ((0 : ℕ) : ℤ) - 2 - -1) (by norm_num)]
      simp
    · have e : 2 * (g : ℤ) - 2 - -1 = ((2 * g - 1 : ℕ) : ℤ) := by omega
      rw [e, Ez_nat, Bq_big q h dimL g H1 (2 * g - 1) (by omega)]
      have e2 : 2 * g - 1 + 1 - g = g := by omega
      rw [e2]
      ring
  · obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    rw [show ((n' : ℤ) + 1).toNat = n' + 1 by omega, Ez_nat]
    by_cases hsmall : n' + 2 ≤ 2 * g
    · have e : 2 * (g : ℤ) - 2 - (n' : ℤ) = ((2 * g - 2 - n' : ℕ) : ℤ) := by omega
      rw [e, Ez_nat]
      obtain ⟨dual, hd⟩ := H2 n' hsmall
      rw [Bq, Bq, Finset.mul_sum, Finset.mul_sum]
      refine Fintype.sum_equiv dual _ _ (fun c => ?_)
      rw [← pow_add, ← pow_add]
      congr 1
      have := hd c
      omega
    · have hbig : 2 * g ≤ n' + 1 := by omega
      rw [Ez_neg q h dimL (2 * (g : ℤ) - 2 - (n' : ℤ)) (by omega), Bq_big q h dimL g H1 n' hbig]
      have e : (q : ℚ) ^ g * (q : ℚ) ^ (n' + 1 - g) = (q : ℚ) ^ (n' + 1) := by
        rw [← pow_add]
        congr 1
        omega
      linear_combination (h : ℚ) * e

theorem funeq (g : ℕ) (hq : 2 ≤ q) (H1 : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g)
    (H2 : ∀ n : ℕ, n + 2 ≤ 2 * g →
      ∃ dual : Fin h ≃ Fin h, ∀ c : Fin h, dimL n c + g = dimL (2 * g - 2 - n) (dual c) + n + 1)
    (m : ℕ) (hm : m ≤ 2 * g) :
    (q : ℤ) ^ m * pc q h dimL (2 * g - m) = (q : ℤ) ^ g * pc q h dimL m := by
  have hQ1 : (q : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have hQ0 : (q : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have hp' := hEp q h dimL (2 * g - m)
  have hp := hEp q h dimL m
  have c1 : ((2 * g - m : ℕ) : ℤ) = 2 * (g : ℤ) - (m : ℤ) := by omega
  rw [c1] at hp'
  have ha := duality q h dimL g H1 H2 (2 * (g : ℤ) - (m : ℤ)) (by omega)
  rw [show (2 * (g : ℤ) - (m : ℤ) + 1).toNat = 2 * g - m + 1 by omega,
    show 2 * (g : ℤ) - 2 - (2 * (g : ℤ) - (m : ℤ)) = (m : ℤ) - 2 by ring] at ha
  have hb := duality q h dimL g H1 H2 (2 * (g : ℤ) - (m : ℤ) - 1) (by omega)
  rw [show (2 * (g : ℤ) - (m : ℤ) - 1 + 1).toNat = 2 * g - m by omega,
    show 2 * (g : ℤ) - 2 - (2 * (g : ℤ) - (m : ℤ) - 1) = (m : ℤ) - 1 by ring] at hb
  have hc := duality q h dimL g H1 H2 (m : ℤ) (by omega)
  rw [show ((m : ℤ) + 1).toNat = m + 1 by omega,
    show 2 * (g : ℤ) - 2 - (m : ℤ) = 2 * (g : ℤ) - (m : ℤ) - 2 by ring] at hc
  have hw1 : (q : ℚ) ^ m * (q : ℚ) ^ (2 * g - m + 1) = (q : ℚ) ^ g * (q : ℚ) ^ g * (q : ℚ) := by
    rw [← pow_add, ← pow_add, ← pow_succ]
    congr 1
    omega
  have hw2 : (q : ℚ) ^ m * (q : ℚ) ^ (2 * g - m) = (q : ℚ) ^ g * (q : ℚ) ^ g := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have key : ((q : ℚ) - 1) * (q : ℚ) ^ g * ((q : ℚ) ^ m * (pc q h dimL (2 * g - m) : ℚ)) =
      ((q : ℚ) - 1) * (q : ℚ) ^ g * ((q : ℚ) ^ g * (pc q h dimL m : ℚ)) := by
    linear_combination ((q : ℚ) ^ g * (q : ℚ) ^ m) * hp' - ((q : ℚ) ^ g * (q : ℚ) ^ g) * hp +
      (q : ℚ) ^ m * ha - ((q : ℚ) + 1) * (q : ℚ) ^ m * hb - (q : ℚ) ^ g * hc +
      Ez q h dimL ((m : ℤ) - 2) * hw1 - ((q : ℚ) + 1) * Ez q h dimL ((m : ℤ) - 1) * hw2
  have key2 := mul_left_cancel₀ (mul_ne_zero hQ1 (pow_ne_zero g hQ0)) key
  exact_mod_cast key2

theorem part1 (g : ℕ) (hq : 2 ≤ q) (H0 : ∃ c0 : Fin h, dimL 0 c0 = 1 ∧ ∀ c : Fin h, c ≠ c0 → dimL 0 c = 0)
    (H1 : ∀ n : ℕ, 2 * g ≤ n + 1 → ∀ c : Fin h, dimL n c = n + 1 - g)
    (H2 : ∀ n : ℕ, n + 2 ≤ 2 * g →
      ∃ dual : Fin h ≃ Fin h, ∀ c : Fin h, dimL n c + g = dimL (2 * g - 2 - n) (dual c) + n + 1) :
    ∃ P : Polynomial ℤ,
      (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) *
          zetaSeries q h dimL = (P : PowerSeries ℤ) ∧
      P.natDegree = 2 * g ∧
      P.coeff 0 = 1 ∧
      P.coeff (2 * g) = (q : ℤ) ^ g ∧
      P.eval 1 = (h : ℤ) ∧
      ∀ m : ℕ, m ≤ 2 * g →
        (q : ℤ) ^ m * P.coeff (2 * g - m) = (q : ℤ) ^ g * P.coeff m := by
  have hcoef := Ppoly_coeff q h dimL g H1
  -- p 0 = 1
  have hp0 : pc q h dimL 0 = 1 := by
    obtain ⟨c0, hc0, hc⟩ := H0
    show Aq q h dimL 0 = 1
    rw [Aq_eq, Finset.sum_eq_single c0]
    · rw [hc0]
      simp [S]
    · intro c _ hne
      rw [hc c hne]
      simp [S]
    · intro hc0'
      exact absurd (Finset.mem_univ c0) hc0'
  have hfe := funeq q h dimL g hq H1 H2
  have hq0 : (q : ℤ) ≠ 0 := by
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    omega
  have hlead : pc q h dimL (2 * g) = (q : ℤ) ^ g := by
    have h2g := hfe (2 * g) le_rfl
    rw [Nat.sub_self, hp0, mul_one,
      show (q : ℤ) ^ (2 * g) = (q : ℤ) ^ g * (q : ℤ) ^ g by rw [← pow_add, two_mul]] at h2g
    exact (mul_left_cancel₀ (pow_ne_zero g hq0) h2g).symm
  refine ⟨Ppoly q h dimL g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [series_eq]
    ext n
    rw [coeff_mk, Polynomial.coeff_coe, hcoef]
  · apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Ppoly]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      rw [Finset.mem_range] at hi
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · rw [hcoef, hlead]
      exact pow_ne_zero g hq0
  · rw [hcoef, hp0]
  · rw [hcoef, hlead]
  · rw [Ppoly, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial, one_pow, mul_one]
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      simp only [Nat.mul_zero, zero_add, Finset.sum_range_one]
      show Aq q h dimL 0 = h
      rw [Aq_big q h dimL 0 H1 0 (by omega)]
      simp [S]
    · have e : 2 * g + 1 = (2 * g - 1) + 2 := by omega
      rw [e, pc_tsum, show 2 * g - 1 + 1 = 2 * g by omega,
        Aq_big q h dimL g H1 (2 * g) (by omega), Aq_big q h dimL g H1 (2 * g - 1) (by omega),
        show 2 * g + 1 - g = g + 1 by omega, show 2 * g - 1 + 1 - g = g by omega, S_succ]
      ring
  · intro m hm
    rw [hcoef, hcoef]
    exact hfe m hm

end Part1

end OMA.S_mo_138007.Proof

open OMA.S_mo_138007 OMA.S_mo_138007.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_138007.main :=
  ⟨fun q g h dimL hq _ H0 H1 H2 => part1 q h dimL g hq H0 H1 H2,
    fun c M m hm => part2 c M m hm⟩
