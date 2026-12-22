import OMAStatements.S_mo_87647
import Mathlib

namespace OMA.Polya

open Metric Finset

/-- The product of `w - i` over `i < n`. -/
noncomputable def Q (n : ℕ) (w : ℂ) : ℂ := ∏ i ∈ Finset.range n, (w - (i : ℂ))

/-- The Cauchy type integral that gives the remainder of Newton interpolation. -/
noncomputable def T (f : ℂ → ℂ) (R : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ w in C(0, R), (w - z)⁻¹ * (f w * (Q n w)⁻¹)

theorem Q_zero (w : ℂ) : Q 0 w = 1 := by
  simp [Q]

theorem Q_succ (n : ℕ) (w : ℂ) : Q (n + 1) w = Q n w * (w - (n : ℂ)) :=
  Finset.prod_range_succ _ _

theorem Q_cont (n : ℕ) : Continuous (Q n) := by
  show Continuous (fun w : ℂ => ∏ i ∈ Finset.range n, (w - (i : ℂ)))
  exact continuous_finsetProd _ fun i _ => continuous_id.sub continuous_const

theorem Q_ne {n : ℕ} {R : ℝ} (hR : (n : ℝ) ≤ R) {w : ℂ} (hw : ‖w‖ = R) : Q n w ≠ 0 := by
  unfold Q
  refine Finset.prod_ne_zero_iff.2 fun i hi h => ?_
  have h1 : w = (i : ℂ) := sub_eq_zero.1 h
  have h2 : (i : ℝ) < (n : ℝ) := by exact_mod_cast Finset.mem_range.1 hi
  rw [h1, Complex.norm_natCast] at hw
  linarith

theorem cont {f : ℂ → ℂ} (hf : Continuous f) {R : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ R) {z : ℂ}
    (hz : ‖z‖ < R) :
    ContinuousOn (fun w => (w - z)⁻¹ * (f w * (Q n w)⁻¹)) (sphere (0 : ℂ) R) := by
  have h1 : ContinuousOn (fun w : ℂ => (w - z)⁻¹) (sphere (0 : ℂ) R) := by
    refine ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn ?_
    intro w hw h
    have h3 : w = z := sub_eq_zero.1 h
    have h4 : ‖w‖ = R := mem_sphere_zero_iff_norm.1 hw
    rw [h3] at h4
    linarith
  have h2 : ContinuousOn (fun w : ℂ => (Q n w)⁻¹) (sphere (0 : ℂ) R) := by
    refine ContinuousOn.inv₀ (Q_cont n).continuousOn ?_
    intro w hw
    exact Q_ne hn (mem_sphere_zero_iff_norm.1 hw)
  exact h1.mul (hf.continuousOn.mul h2)

theorem step {f : ℂ → ℂ} (hf : Continuous f) {R : ℝ} {n : ℕ} (hn : (n : ℝ) < R) {z : ℂ}
    (hz : ‖z‖ < R) :
    T f R n z = T f R n (n : ℂ) + (z - (n : ℂ)) * T f R (n + 1) z := by
  have hnn : ‖(n : ℂ)‖ < R := by
    rw [Complex.norm_natCast]
    exact hn
  have hR : 0 ≤ R := le_trans (Nat.cast_nonneg n) hn.le
  have i1 := (cont hf hn.le hz).circleIntegrable hR
  have i2 := (cont hf hn.le hnn).circleIntegrable hR
  have e : (∮ w in C(0, R), (w - z)⁻¹ * (f w * (Q n w)⁻¹)) -
      (∮ w in C(0, R), (w - (n : ℂ))⁻¹ * (f w * (Q n w)⁻¹)) =
      (z - (n : ℂ)) * ∮ w in C(0, R), (w - z)⁻¹ * (f w * (Q (n + 1) w)⁻¹) := by
    rw [← circleIntegral.integral_sub i1 i2, ← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hR fun w hw => ?_
    have hw' : ‖w‖ = R := mem_sphere_zero_iff_norm.1 hw
    have a1 : w - z ≠ 0 := by
      intro h
      rw [sub_eq_zero.1 h] at hw'
      linarith
    have a2 : w - (n : ℂ) ≠ 0 := by
      intro h
      rw [sub_eq_zero.1 h] at hw'
      linarith
    have key : (w - z)⁻¹ - (w - (n : ℂ))⁻¹ =
        (z - (n : ℂ)) * ((w - z)⁻¹ * (w - (n : ℂ))⁻¹) := by
      have h3 : w - (n : ℂ) - (w - z) = z - (n : ℂ) := by ring
      rw [inv_sub_inv a1 a2, h3, div_eq_mul_inv, mul_inv]
    have h4 : (Q (n + 1) w)⁻¹ = (Q n w)⁻¹ * (w - (n : ℂ))⁻¹ := by
      rw [Q_succ, mul_inv]
    show (w - z)⁻¹ * (f w * (Q n w)⁻¹) - (w - (n : ℂ))⁻¹ * (f w * (Q n w)⁻¹) =
      (z - (n : ℂ)) * ((w - z)⁻¹ * (f w * (Q (n + 1) w)⁻¹))
    rw [h4]
    linear_combination (f w * (Q n w)⁻¹) * key
  simp only [T, smul_eq_mul]
  linear_combination (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * e

theorem T_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) :
    T f R 0 z = f z := by
  have hd : DiffContOnCl ℂ f (ball (0 : ℂ) R) := hf.diffContOnCl
  have h := hd.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 hz)
  simp only [T, Q_zero, inv_one, mul_one]
  simp only [smul_eq_mul] at h ⊢
  exact h

theorem newton {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) :
    ∀ n : ℕ, (n : ℝ) ≤ R →
      f z = ∑ j ∈ Finset.range n, T f R j (j : ℂ) * Q j z + Q n z * T f R n z := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [T_zero hf hz, Q_zero, Finset.sum_range_zero, zero_add, one_mul]
  | succ n ih =>
    intro hn
    have hn' : (n : ℝ) < R := by
      push_cast at hn
      linarith
    have h1 := ih hn'.le
    have h2 := step hf.continuous hn' hz
    rw [Finset.sum_range_succ, Q_succ]
    linear_combination h1 + Q n z * h2

theorem Q_nat (m : ℕ) : ∀ j : ℕ, Q j (m : ℂ) = ((m.descFactorial j : ℕ) : ℂ) := by
  intro j
  induction j with
  | zero => rw [Q_zero, Nat.descFactorial_zero, Nat.cast_one]
  | succ j ih =>
    rw [Q_succ, ih, Nat.descFactorial_succ]
    rcases Nat.lt_or_ge m j with h | h
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]
      simp
    · rw [Nat.cast_mul, Nat.cast_sub h]
      exact mul_comm _ _

theorem integ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hi : ∀ n : ℕ, ∃ m : ℤ, f (n : ℂ) = (m : ℂ)) :
    ∀ n : ℕ, ∃ g : ℤ, ∀ R : ℝ, ((n + 1 : ℕ) : ℝ) ≤ R →
      T f R n (n : ℂ) * ((n.factorial : ℕ) : ℂ) = (g : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    choose! g hg using ih
    obtain ⟨F, hF⟩ := hi n
    refine ⟨F - ∑ j ∈ Finset.range n, g j * ((n.choose j : ℕ) : ℤ), fun R hR => ?_⟩
    have hnR : (n : ℝ) < R := by
      push_cast at hR
      linarith
    have hz : ‖(n : ℂ)‖ < R := by
      rw [Complex.norm_natCast]
      exact hnR
    have h := newton hf hz n hnR.le
    have hs : ∑ j ∈ Finset.range n, T f R j (j : ℂ) * Q j (n : ℂ) =
        ∑ j ∈ Finset.range n, (g j : ℂ) * ((n.choose j : ℕ) : ℂ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := Finset.mem_range.1 hj
      have h5 : ((j + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hj'.le
      have h6 := hg j hj' R (h5.trans hR)
      rw [Q_nat, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc, h6]
    rw [hs, hF, Q_nat, Nat.descFactorial_self] at h
    have h7 : ((F - ∑ j ∈ Finset.range n, g j * ((n.choose j : ℕ) : ℤ) : ℤ) : ℂ) =
        (F : ℂ) - ∑ j ∈ Finset.range n, (g j : ℂ) * ((n.choose j : ℕ) : ℂ) := by
      rw [Int.cast_sub, Int.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul, Int.cast_natCast]
    rw [h7]
    linear_combination -h

theorem Q_lower {n : ℕ} {w : ℂ} (hw : ‖w‖ = ((2 * n : ℕ) : ℝ)) :
    ∀ k : ℕ, k ≤ 2 * n → (((2 * n).descFactorial k : ℕ) : ℝ) ≤ ‖Q k w‖ := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Q_zero, Nat.descFactorial_zero, Nat.cast_one, norm_one]
  | succ k ih =>
    intro hk
    have h1 : ((2 * n - k : ℕ) : ℝ) ≤ ‖w - (k : ℂ)‖ := by
      have h2 := norm_sub_norm_le w (k : ℂ)
      rw [Complex.norm_natCast, hw] at h2
      rw [Nat.cast_sub (show k ≤ 2 * n by omega)]
      exact h2
    have h3 := ih (by omega)
    rw [Q_succ, norm_mul, Nat.descFactorial_succ, Nat.cast_mul]
    refine le_trans (le_of_eq (mul_comm _ _)) ?_
    exact mul_le_mul h3 h1 (Nat.cast_nonneg _) (norm_nonneg _)

theorem Q_upper {M : ℕ} {z : ℂ} (hz : ‖z‖ ≤ (M : ℝ)) :
    ∀ k : ℕ, ‖Q k z‖ ≤ (((M + 1).ascFactorial k : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero => rw [Q_zero, Nat.ascFactorial_zero, Nat.cast_one, norm_one]
  | succ k ih =>
    have h1 : ‖z - (k : ℂ)‖ ≤ ((M + 1 + k : ℕ) : ℝ) := by
      have h2 := norm_sub_le z (k : ℂ)
      rw [Complex.norm_natCast] at h2
      push_cast
      linarith
    rw [Q_succ, norm_mul, Nat.ascFactorial_succ, Nat.cast_mul]
    refine le_trans ?_ (le_of_eq (mul_comm _ _))
    exact mul_le_mul ih h1 (norm_nonneg _) (Nat.cast_nonneg _)

theorem Q_upper' {M n : ℕ} {z : ℂ} (hz : ‖z‖ ≤ (M : ℝ)) (hn : M ≤ n) :
    ‖Q n z‖ ≤ (n.factorial : ℝ) * (2 ^ M * (n : ℝ) ^ M) := by
  have h1 := Q_upper hz n
  have h2 : (M + n).choose n ≤ (2 * n) ^ M := by
    rw [← Nat.choose_symm_add]
    exact (Nat.choose_le_pow (M + n) M).trans (Nat.pow_le_pow_left (by omega) M)
  have h3 : (M + 1).ascFactorial n ≤ n.factorial * (2 * n) ^ M := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ h2
  have h4 : (((M + 1).ascFactorial n : ℕ) : ℝ) ≤ ((n.factorial * (2 * n) ^ M : ℕ) : ℝ) :=
    Nat.cast_le.2 h3
  refine h1.trans (h4.trans (le_of_eq ?_))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, mul_pow, Nat.cast_ofNat]

theorem T_bound {f : ℂ → ℂ} {c k : ℝ} (hb : ∀ z : ℂ, ‖f z‖ ≤ c * Real.exp (k * ‖z‖))
    {n : ℕ} {z : ℂ} (hz : ‖z‖ + 1 ≤ ((2 * n : ℕ) : ℝ)) :
    ‖T f ((2 * n : ℕ) : ℝ) n z‖ ≤ ((2 * n : ℕ) : ℝ) *
      (c * Real.exp (k * ((2 * n : ℕ) : ℝ)) * (((2 * n).descFactorial n : ℕ) : ℝ)⁻¹) := by
  have hD : (0 : ℝ) < (((2 * n).descFactorial n : ℕ) : ℝ) := by
    have h : (2 * n).descFactorial n ≠ 0 := by
      intro h
      have h8 := Nat.descFactorial_eq_zero_iff_lt.1 h
      omega
    exact_mod_cast Nat.pos_of_ne_zero h
  unfold T
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (Nat.cast_nonneg _) fun w hw => ?_
  have hw' : ‖w‖ = ((2 * n : ℕ) : ℝ) := mem_sphere_zero_iff_norm.1 hw
  have h1 : 1 ≤ ‖w - z‖ := by
    have h := norm_sub_norm_le w z
    linarith
  have h2 := Q_lower hw' n (by omega)
  have h3 := hb w
  rw [hw'] at h3
  have h4 : ‖w - z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h5 : ‖Q n w‖⁻¹ ≤ (((2 * n).descFactorial n : ℕ) : ℝ)⁻¹ := inv_anti₀ hD h2
  have h6 : 0 ≤ c * Real.exp (k * ((2 * n : ℕ) : ℝ)) := le_trans (norm_nonneg _) h3
  have h7 : 0 ≤ ‖Q n w‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  show ‖(w - z)⁻¹ * (f w * (Q n w)⁻¹)‖ ≤ _
  rw [norm_mul, norm_mul, norm_inv, norm_inv]
  calc ‖w - z‖⁻¹ * (‖f w‖ * ‖Q n w‖⁻¹)
      ≤ 1 * (‖f w‖ * ‖Q n w‖⁻¹) :=
        mul_le_mul_of_nonneg_right h4 (mul_nonneg (norm_nonneg _) h7)
    _ = ‖f w‖ * ‖Q n w‖⁻¹ := one_mul _
    _ ≤ c * Real.exp (k * ((2 * n : ℕ) : ℝ)) * (((2 * n).descFactorial n : ℕ) : ℝ)⁻¹ :=
        mul_le_mul h3 h5 h7 h6

theorem T_bound2 {f : ℂ → ℂ} {c k : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z : ℂ, ‖f z‖ ≤ c * Real.exp (k * ‖z‖))
    {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ + 1 ≤ ((2 * n : ℕ) : ℝ)) :
    (n.factorial : ℝ) * ‖T f ((2 * n : ℕ) : ℝ) n z‖ ≤
      4 * c * ((n : ℝ) ^ 2 * (Real.exp (2 * k) / 4) ^ n) := by
  have hC : (0 : ℝ) < (n.centralBinom : ℝ) := by exact_mod_cast n.centralBinom_pos
  have hF : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hD : (((2 * n).descFactorial n : ℕ) : ℝ) = (n.factorial : ℝ) * (n.centralBinom : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.centralBinom_eq_two_mul_choose,
      Nat.cast_mul]
  have h4 : (4 : ℝ) ^ n ≤ 2 * (n : ℝ) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
  have h40 : ((4 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have he : Real.exp (k * ((2 * n : ℕ) : ℝ)) = (Real.exp (2 * k) / 4) ^ n * 4 ^ n := by
    rw [div_pow, div_mul_cancel₀ _ h40, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hq : 0 ≤ (Real.exp (2 * k) / 4) ^ n :=
    pow_nonneg (div_nonneg (Real.exp_pos _).le (by norm_num)) _
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h := T_bound hb hz
  rw [hD, he] at h
  generalize (Real.exp (2 * k) / 4) ^ n = q at h hq ⊢
  have h2n : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have h5 : (4 : ℝ) ^ n * (n.centralBinom : ℝ)⁻¹ ≤ 2 * (n : ℝ) := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hC).2 h4
  have h6 : (n.factorial : ℝ) * (n.factorial : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hF.ne'
  calc (n.factorial : ℝ) * ‖T f ((2 * n : ℕ) : ℝ) n z‖
      ≤ (n.factorial : ℝ) * (((2 * n : ℕ) : ℝ) *
          (c * (q * 4 ^ n) * ((n.factorial : ℝ) * (n.centralBinom : ℝ))⁻¹)) :=
        mul_le_mul_of_nonneg_left h hF.le
    _ = 2 * (n : ℝ) * c * q * (4 ^ n * (n.centralBinom : ℝ)⁻¹) := by
        rw [h2n, mul_inv]
        linear_combination
          (2 * (n : ℝ) * c * q * 4 ^ n * (n.centralBinom : ℝ)⁻¹) * h6
    _ ≤ 2 * (n : ℝ) * c * q * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h5
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnn) hc) hq)
    _ = 4 * c * ((n : ℝ) ^ 2 * q) := by ring

theorem polya (f : ℂ → ℂ) (c k : ℝ) (hf : Differentiable ℂ f) (hc : 0 ≤ c)
    (hb : ∀ z : ℂ, ‖f z‖ ≤ c * Real.exp (k * ‖z‖)) (hk : k < Real.log 2)
    (hi : ∀ n : ℕ, ∃ m : ℤ, f (n : ℂ) = (m : ℂ)) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, P.eval z = f z := by
  have hq0 : 0 ≤ Real.exp (2 * k) / 4 := div_nonneg (Real.exp_pos _).le (by norm_num)
  have hq1 : Real.exp (2 * k) / 4 < 1 := by
    have h1 : Real.exp (2 * k) < Real.exp (Real.log 2 + Real.log 2) :=
      Real.exp_lt_exp.2 (by linarith)
    have h2 : Real.exp (Real.log 2 + Real.log 2) = 4 := by
      rw [Real.exp_add, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
      norm_num
    linarith
  choose g hg using integ hf hi
  have lim : ∀ (a : ℕ) (b : ℝ), Filter.Tendsto
      (fun n : ℕ => b * ((n : ℝ) ^ a * (Real.exp (2 * k) / 4) ^ n)) Filter.atTop (nhds 0) := by
    intro a b
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one a hq0 hq1).const_mul b
    rw [mul_zero] at h
    exact h
  have ev : ∀ᶠ n : ℕ in Filter.atTop,
      4 * c * ((n : ℝ) ^ 2 * (Real.exp (2 * k) / 4) ^ n) < 1 :=
    (lim 2 (4 * c)).eventually (eventually_lt_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ev
  have g0 : ∀ n : ℕ, N + 1 ≤ n → g n = 0 := by
    intro n hn
    have h1 := hN n (by omega)
    have hz : ‖(n : ℂ)‖ + 1 ≤ ((2 * n : ℕ) : ℝ) := by
      rw [Complex.norm_natCast]
      have h9 : n + 1 ≤ 2 * n := by omega
      exact_mod_cast h9
    have h2 := T_bound2 hc hb (by omega) hz
    have h3 := hg n ((2 * n : ℕ) : ℝ) (Nat.cast_le.2 (by omega))
    have h4 : ‖((g n : ℤ) : ℂ)‖ < 1 := by
      rw [← h3, norm_mul, Complex.norm_natCast]
      exact lt_of_eq_of_lt (mul_comm _ _) (lt_of_le_of_lt h2 h1)
    rw [Complex.norm_intCast] at h4
    have h5 : |g n| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 h5
  refine ⟨∑ j ∈ Finset.range (N + 1), Polynomial.C ((g j : ℂ) * ((j.factorial : ℕ) : ℂ)⁻¹) *
    ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℂ)), fun z => ?_⟩
  have hP : (∑ j ∈ Finset.range (N + 1), Polynomial.C ((g j : ℂ) * ((j.factorial : ℕ) : ℂ)⁻¹) *
      ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℂ))).eval z =
      ∑ j ∈ Finset.range (N + 1), (g j : ℂ) * ((j.factorial : ℕ) : ℂ)⁻¹ * Q j z := by
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    unfold Q
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [hP]
  obtain ⟨M, hM⟩ := exists_nat_ge ‖z‖
  have key : ∀ n : ℕ, N + 1 + (M + 1) ≤ n →
      ‖f z - ∑ j ∈ Finset.range (N + 1), (g j : ℂ) * ((j.factorial : ℕ) : ℂ)⁻¹ * Q j z‖ ≤
        2 ^ M * (4 * c) * ((n : ℝ) ^ (M + 2) * (Real.exp (2 * k) / 4) ^ n) := by
    intro n hn
    have hz1 : ‖z‖ + 1 ≤ ((2 * n : ℕ) : ℝ) := by
      have h9 : ((M + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      rw [Nat.cast_add, Nat.cast_one] at h9
      linarith
    have hz2 : ‖z‖ < ((2 * n : ℕ) : ℝ) := by linarith
    have h1 := newton hf hz2 n (Nat.cast_le.2 (by omega))
    have h2 : ∑ j ∈ Finset.range n, T f ((2 * n : ℕ) : ℝ) j (j : ℂ) * Q j z =
        ∑ j ∈ Finset.range (N + 1), (g j : ℂ) * ((j.factorial : ℕ) : ℂ)⁻¹ * Q j z := by
      have hsub : Finset.range (N + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
      have hsum : ∑ j ∈ Finset.range (N + 1), (g j : ℂ) * ((j.factorial : ℕ) : ℂ)⁻¹ * Q j z =
          ∑ j ∈ Finset.range n, (g j : ℂ) * ((j.factorial : ℕ) : ℂ)⁻¹ * Q j z := by
        refine Finset.sum_subset hsub fun j _ hj => ?_
        have hj2 : N + 1 ≤ j := by
          by_contra h
          exact hj (Finset.mem_range.2 (by omega))
        rw [g0 j hj2, Int.cast_zero, zero_mul, zero_mul]
      rw [hsum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := Finset.mem_range.1 hj
      have h3 := hg j ((2 * n : ℕ) : ℝ) (Nat.cast_le.2 (by omega))
      have h4 : ((j.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
      rw [← h3, mul_assoc (T f ((2 * n : ℕ) : ℝ) j (j : ℂ)), mul_inv_cancel₀ h4, mul_one]
    rw [h2] at h1
    have h5 : f z - ∑ j ∈ Finset.range (N + 1), (g j : ℂ) * ((j.factorial : ℕ) : ℂ)⁻¹ * Q j z =
        Q n z * T f ((2 * n : ℕ) : ℝ) n z := by
      linear_combination h1
    rw [h5, norm_mul]
    have h6 := Q_upper' hM (show M ≤ n by omega)
    have h7 := T_bound2 hc hb (show 0 < n by omega) hz1
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc ‖Q n z‖ * ‖T f ((2 * n : ℕ) : ℝ) n z‖
        ≤ (n.factorial : ℝ) * (2 ^ M * (n : ℝ) ^ M) * ‖T f ((2 * n : ℕ) : ℝ) n z‖ :=
          mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
      _ = 2 ^ M * (n : ℝ) ^ M * ((n.factorial : ℝ) * ‖T f ((2 * n : ℕ) : ℝ) n z‖) := by ring
      _ ≤ 2 ^ M * (n : ℝ) ^ M * (4 * c * ((n : ℝ) ^ 2 * (Real.exp (2 * k) / 4) ^ n)) :=
          mul_le_mul_of_nonneg_left h7 (mul_nonneg (pow_nonneg (by norm_num) _)
            (pow_nonneg hnn _))
      _ = 2 ^ M * (4 * c) * ((n : ℝ) ^ (M + 2) * (Real.exp (2 * k) / 4) ^ n) := by
          rw [pow_add]
          ring
  have h8 : ‖f z - ∑ j ∈ Finset.range (N + 1), (g j : ℂ) * ((j.factorial : ℕ) : ℂ)⁻¹ * Q j z‖
      ≤ 0 :=
    ge_of_tendsto (lim (M + 2) (2 ^ M * (4 * c)))
      (Filter.eventually_atTop.2 ⟨N + 1 + (M + 1), key⟩)
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h8)).symm

end OMA.Polya

theorem OMA.solution : type_of% @OMA.S_mo_87647.main := by
  intro f c k hf hc hb hk hi
  exact OMA.Polya.polya f c k hf hc hb hk hi
