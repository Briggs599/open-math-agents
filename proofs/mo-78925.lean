import OMAStatements.S_mo_78925
import Mathlib

/-! Own disproof. Take `L = π` and `x = π / 2`. For `τ > 0` the integrated kernel
`G τ = ∫ y in 0..π, kernel π τ (π / 2) y` equals `(4 / π) * ∑ (-1)^j e^{-(2j+1)^2 τ} / (2j+1)`
(termwise integration under a geometric domination), an alternating series with decreasing
terms, so `c₀ ≤ G τ ≤ 4 / π` for `0 < τ < 1`, where `c₀ = (4 / π) (e⁻¹ - 1/3) > 0`; also
`G τ = 0` for `τ ≤ 0`. The inner integral is `f s * G (t - s)`. Integrability at `t = 1` gives
the integrable majorant `(M / c₀) |f s * G (1 - s)|` of `f s * G (t - s)` on `(0, t]` for all
`t < 1`, so the integral at time `t` tends to `0` as `t → 0⁺`, contradicting the value `1`. -/

open scoped Real

namespace OMA.D72_78925

/-- The integrated kernel at `L = π`, `x = π / 2`. -/
noncomputable def G (τ : ℝ) : ℝ := ∫ y in (0:ℝ)..π, OMA.S_mo_78925.kernel π τ (π / 2) y

noncomputable def a (τ : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(2 * (j : ℝ) + 1) ^ 2 * τ) / (2 * (j : ℝ) + 1)

noncomputable def c (τ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) + 1) ^ 2 * τ) * Real.sin (((n : ℝ) + 1) * (π / 2))

noncomputable def d (τ : ℝ) (n : ℕ) : ℝ :=
  c τ n * ((1 - Real.cos (((n : ℝ) + 1) * π)) / ((n : ℝ) + 1))

lemma kernel_eq (τ : ℝ) (hτ : 0 < τ) (y : ℝ) :
    OMA.S_mo_78925.kernel π τ (π / 2) y
      = (2 / π) * ∑' n : ℕ, c τ n * Real.sin (((n : ℝ) + 1) * y) := by
  have hpp : π / π = 1 := div_self Real.pi_ne_zero
  rw [OMA.S_mo_78925.kernel, if_pos hτ]
  simp only [c, hpp, mul_one]

lemma G_nonpos (τ : ℝ) (h : τ ≤ 0) : G τ = 0 := by
  have hk : ∀ y : ℝ, OMA.S_mo_78925.kernel π τ (π / 2) y = 0 := by
    intro y
    rw [OMA.S_mo_78925.kernel, if_neg (not_lt.2 h)]
  unfold G
  simp only [hk, intervalIntegral.integral_zero]

lemma sin_int (m : ℝ) (hm : 0 < m) :
    ∫ y in (0:ℝ)..π, Real.sin (m * y) = (1 - Real.cos (m * π)) / m := by
  first
    | (rw [intervalIntegral.integral_comp_mul_left Real.sin hm.ne', integral_sin, smul_eq_mul,
        mul_zero, Real.cos_zero]
       ring)
    | (have hd : ∀ y ∈ Set.uIcc (0:ℝ) π,
          HasDerivAt (fun y => -(Real.cos (m * y) / m)) (Real.sin (m * y)) y := by
          intro y _
          have h1 := (((hasDerivAt_id y).const_mul m).cos.div_const m).neg
          have h2 : HasDerivAt (fun y => -(Real.cos (m * y) / m))
              (-(-Real.sin (m * id y) * (m * 1) / m)) y := h1
          refine h2.congr_deriv ?_
          simp only [id, mul_one, neg_mul, neg_div, neg_neg]
          first
            | exact mul_div_cancel_right₀ _ hm.ne'
            | field_simp
       rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
       simp only [mul_zero, Real.cos_zero]
       ring)

lemma c_bound (τ : ℝ) (hτ : 0 < τ) (n : ℕ) : |c τ n| ≤ Real.exp (-τ) ^ n := by
  unfold c
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc Real.exp (-((n : ℝ) + 1) ^ 2 * τ) * |Real.sin (((n : ℝ) + 1) * (π / 2))|
      ≤ Real.exp (-((n : ℝ) + 1) ^ 2 * τ) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le
    _ = Real.exp (-((n : ℝ) + 1) ^ 2 * τ) := mul_one _
    _ ≤ Real.exp (-τ) ^ n := by
        have p1 : 0 ≤ (n : ℝ) ^ 2 * τ := mul_nonneg (sq_nonneg (n : ℝ)) hτ.le
        have p2 : 0 ≤ (n : ℝ) * τ := mul_nonneg hn hτ.le
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by nlinarith [p1, p2])

lemma exp_neg_lt_one (τ : ℝ) (hτ : 0 < τ) : Real.exp (-τ) < 1 := by
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by linarith)

lemma G_eq (τ : ℝ) (hτ : 0 < τ) : G τ = (2 / π) * ∑' n : ℕ, d τ n := by
  unfold G
  simp only [kernel_eq τ hτ]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hr0 : 0 ≤ Real.exp (-τ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-τ) < 1 := exp_neg_lt_one τ hτ
  have hgeo := summable_geometric_of_lt_one hr0 hr1
  have hb : ∀ (n : ℕ) (y : ℝ), ‖c τ n * Real.sin (((n : ℝ) + 1) * y)‖ ≤ Real.exp (-τ) ^ n := by
    intro n y
    rw [Real.norm_eq_abs, abs_mul]
    calc |c τ n| * |Real.sin (((n : ℝ) + 1) * y)| ≤ Real.exp (-τ) ^ n * 1 :=
          mul_le_mul (c_bound τ hτ n) (Real.abs_sin_le_one _) (abs_nonneg _) (pow_nonneg hr0 _)
      _ = Real.exp (-τ) ^ n := mul_one _
  have hcont : ∀ n : ℕ, Continuous fun y : ℝ => c τ n * Real.sin (((n : ℝ) + 1) * y) := by
    intro n
    first
      | fun_prop
      | exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hbi : IntervalIntegrable (fun t : ℝ => ∑' n : ℕ, (fun (n : ℕ) (_ : ℝ) => Real.exp (-τ) ^ n) n t)
      MeasureTheory.volume 0 π := by
    show IntervalIntegrable (fun _ : ℝ => ∑' n : ℕ, Real.exp (-τ) ^ n) MeasureTheory.volume 0 π
    exact intervalIntegrable_const
  have hs : HasSum (fun n : ℕ => ∫ y in (0:ℝ)..π, c τ n * Real.sin (((n : ℝ) + 1) * y))
      (∫ y in (0:ℝ)..π, ∑' n : ℕ, c τ n * Real.sin (((n : ℝ) + 1) * y)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun (n : ℕ) (y : ℝ) => c τ n * Real.sin (((n : ℝ) + 1) * y))
      (fun (n : ℕ) (_ : ℝ) => Real.exp (-τ) ^ n)
      (fun n => (hcont n).aestronglyMeasurable)
      (fun n => MeasureTheory.ae_of_all _ (fun y _ => hb n y))
      (MeasureTheory.ae_of_all _ (fun _ _ => hgeo))
      hbi
      (MeasureTheory.ae_of_all _ (fun y _ => (Summable.of_norm
        (f := fun n : ℕ => c τ n * Real.sin (((n : ℝ) + 1) * y)) (Summable.of_nonneg_of_le
        (fun n => norm_nonneg _) (fun n => hb n y) hgeo)).hasSum))
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro n
  rw [intervalIntegral.integral_const_mul, sin_int ((n : ℝ) + 1) (by positivity)]
  try rfl

lemma d_odd (τ : ℝ) (k : ℕ) : d τ (2 * k + 1) = 0 := by
  unfold d
  rw [show (((2 * k + 1 : ℕ) : ℝ) + 1) * π = ((k + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
    Real.cos_nat_mul_two_pi]
  simp

lemma d_even (τ : ℝ) (i : ℕ) : d τ (2 * (2 * i)) = 2 * a τ (2 * i) := by
  unfold d c a
  have hs : (((2 * (2 * i) : ℕ) : ℝ) + 1) * (π / 2) = π / 2 + ((2 * i : ℕ) : ℝ) * π := by
    push_cast; ring
  have hc : (((2 * (2 * i) : ℕ) : ℝ) + 1) * π = π + ((2 * i : ℕ) : ℝ) * (2 * π) := by
    push_cast; ring
  rw [hs, hc, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_two_pi, Real.sin_pi_div_two,
    Real.cos_pi, (even_two_mul i).neg_one_pow]
  have hcast : ((2 * (2 * i) : ℕ) : ℝ) = 2 * ((2 * i : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  ring

lemma d_odd2 (τ : ℝ) (i : ℕ) : d τ (2 * (2 * i + 1)) = -(2 * a τ (2 * i + 1)) := by
  unfold d c a
  have hs : (((2 * (2 * i + 1) : ℕ) : ℝ) + 1) * (π / 2) = π / 2 + ((2 * i + 1 : ℕ) : ℝ) * π := by
    push_cast; ring
  have hc : (((2 * (2 * i + 1) : ℕ) : ℝ) + 1) * π = π + ((2 * i + 1 : ℕ) : ℝ) * (2 * π) := by
    push_cast; ring
  rw [hs, hc, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_two_pi, Real.sin_pi_div_two,
    Real.cos_pi, (odd_two_mul_add_one i).neg_one_pow]
  have hcast : ((2 * (2 * i + 1) : ℕ) : ℝ) = 2 * ((2 * i + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  ring

lemma d_even' (τ : ℝ) (i : ℕ) : d τ (2 * (2 * i + 1 + 1)) = 2 * a τ (2 * i + 1 + 1) := by
  rw [show 2 * (2 * i + 1 + 1) = 2 * (2 * (i + 1)) by ring, d_even τ (i + 1),
    show 2 * (i + 1) = 2 * i + 1 + 1 by ring]

lemma a_nonneg (τ : ℝ) (j : ℕ) : 0 ≤ a τ j :=
  div_nonneg (Real.exp_pos _).le (by positivity)

lemma a_anti (τ : ℝ) (hτ : 0 < τ) (j : ℕ) : a τ (j + 1) ≤ a τ j := by
  unfold a
  push_cast
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : 0 < 2 * (j : ℝ) + 1 := by positivity
  have h2 : 2 * (j : ℝ) + 1 ≤ 2 * ((j : ℝ) + 1) + 1 := by linarith
  have he : Real.exp (-(2 * ((j : ℝ) + 1) + 1) ^ 2 * τ) ≤ Real.exp (-(2 * (j : ℝ) + 1) ^ 2 * τ) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hj hτ.le])
  calc Real.exp (-(2 * ((j : ℝ) + 1) + 1) ^ 2 * τ) / (2 * ((j : ℝ) + 1) + 1)
      ≤ Real.exp (-(2 * (j : ℝ) + 1) ^ 2 * τ) / (2 * ((j : ℝ) + 1) + 1) :=
        div_le_div_of_nonneg_right he (by positivity)
    _ ≤ Real.exp (-(2 * (j : ℝ) + 1) ^ 2 * τ) / (2 * (j : ℝ) + 1) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le h1 h2

lemma a_le (τ : ℝ) (hτ : 0 < τ) (j : ℕ) : a τ j ≤ Real.exp (-τ) ^ j := by
  unfold a
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc Real.exp (-(2 * (j : ℝ) + 1) ^ 2 * τ) / (2 * (j : ℝ) + 1)
      ≤ Real.exp (-(2 * (j : ℝ) + 1) ^ 2 * τ) :=
        div_le_self (Real.exp_pos _).le (by linarith)
    _ ≤ Real.exp (-τ) ^ j := by
        have p1 : 0 ≤ (j : ℝ) * τ := mul_nonneg hj hτ.le
        have p2 : 0 ≤ (j : ℝ) ^ 2 * τ := mul_nonneg (sq_nonneg (j : ℝ)) hτ.le
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by nlinarith [p1, p2])

lemma a_sum (τ : ℝ) (hτ : 0 < τ) (g : ℕ → ℕ) (hg : ∀ i, i ≤ g i) :
    Summable (fun i => a τ (g i)) :=
  Summable.of_nonneg_of_le (fun i => a_nonneg τ (g i))
    (fun i => (a_le τ hτ (g i)).trans
      (pow_le_pow_of_le_one (Real.exp_pos _).le (exp_neg_lt_one τ hτ).le (hg i)))
    (summable_geometric_of_lt_one (Real.exp_pos _).le (exp_neg_lt_one τ hτ))

lemma G_bounds (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ < 1) :
    (2 / π) * (2 * (Real.exp (-1) - 1 / 3)) ≤ G τ ∧ G τ ≤ (2 / π) * 2 := by
  rw [G_eq τ hτ]
  have sEE : Summable (fun i => d τ (2 * (2 * i))) :=
    ((a_sum τ hτ (fun i => 2 * i) (fun i => by show i ≤ 2 * i; omega)).mul_left 2).congr
      (fun i => (d_even τ i).symm)
  have sEO : Summable (fun i => d τ (2 * (2 * i + 1))) :=
    ((a_sum τ hτ (fun i => 2 * i + 1) (fun i => by show i ≤ 2 * i + 1; omega)).mul_left 2).neg.congr
      (fun i => (d_odd2 τ i).symm)
  have sOO : Summable (fun i => d τ (2 * (2 * i + 1 + 1))) :=
    ((a_sum τ hτ (fun i => 2 * i + 1 + 1) (fun i => by show i ≤ 2 * i + 1 + 1; omega)).mul_left 2).congr
      (fun i => (d_even' τ i).symm)
  have sE : Summable (fun k => d τ (2 * k)) :=
    Summable.even_add_odd (f := fun k => d τ (2 * k)) sEE sEO
  have sOdd : Summable (fun k => d τ (2 * k + 1)) :=
    (summable_zero : Summable (fun _ : ℕ => (0 : ℝ))).congr (fun k => (d_odd τ k).symm)
  have h1 : ∑' n : ℕ, d τ n = ∑' k : ℕ, d τ (2 * k) := by
    rw [← tsum_even_add_odd (f := d τ) sE sOdd]
    simp only [d_odd, tsum_zero, add_zero]
  have h2 : ∑' k : ℕ, d τ (2 * k)
      = ∑' i : ℕ, (d τ (2 * (2 * i)) + d τ (2 * (2 * i + 1))) := by
    rw [Summable.tsum_add sEE sEO]
    exact (tsum_even_add_odd (f := fun k => d τ (2 * k)) sEE sEO).symm
  have h3 : ∑' k : ℕ, d τ (2 * k) = d τ (2 * 0) + ∑' k : ℕ, d τ (2 * (k + 1)) :=
    sE.tsum_eq_zero_add
  have h4 : ∑' k : ℕ, d τ (2 * (k + 1))
      = ∑' i : ℕ, (d τ (2 * (2 * i + 1)) + d τ (2 * (2 * i + 1 + 1))) := by
    rw [Summable.tsum_add sEO sOO]
    exact (tsum_even_add_odd (f := fun k => d τ (2 * (k + 1))) sEO sOO).symm
  have hpair : ∀ j : ℕ, 0 ≤ d τ (2 * (2 * j)) + d τ (2 * (2 * j + 1)) := by
    intro j
    rw [d_even, d_odd2]
    have := a_anti τ hτ (2 * j)
    linarith
  have hpair' : ∀ j : ℕ, d τ (2 * (2 * j + 1)) + d τ (2 * (2 * j + 1 + 1)) ≤ 0 := by
    intro j
    rw [d_odd2, d_even']
    have := a_anti τ hτ (2 * j + 1)
    linarith
  -- lower bound
  have hlow : d τ (2 * (2 * 0)) + d τ (2 * (2 * 0 + 1))
      ≤ ∑' i : ℕ, (d τ (2 * (2 * i)) + d τ (2 * (2 * i + 1))) :=
    Summable.le_tsum (sEE.add sEO) 0 (fun j _ => hpair j)
  have ha0 : Real.exp (-1) ≤ a τ (2 * 0) := by
    have : a τ (2 * 0) = Real.exp (-τ) := by
      first
        | simp [a]
        | (unfold a; norm_num)
        | (unfold a; push_cast; ring_nf)
    rw [this]
    exact Real.exp_le_exp.2 (by linarith)
  have ha1 : a τ (2 * 0 + 1) ≤ 1 / 3 := by
    have hx : Real.exp (-(2 * ((2 * 0 + 1 : ℕ) : ℝ) + 1) ^ 2 * τ) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg (sq_nonneg (2 * ((2 * 0 + 1 : ℕ) : ℝ) + 1)) hτ.le])
    calc a τ (2 * 0 + 1)
        = Real.exp (-(2 * ((2 * 0 + 1 : ℕ) : ℝ) + 1) ^ 2 * τ) / (2 * ((2 * 0 + 1 : ℕ) : ℝ) + 1) := rfl
      _ ≤ 1 / (2 * ((2 * 0 + 1 : ℕ) : ℝ) + 1) := div_le_div_of_nonneg_right hx (by positivity)
      _ = 1 / 3 := by norm_num
  have hS_low : 2 * (Real.exp (-1) - 1 / 3) ≤ ∑' n : ℕ, d τ n := by
    rw [h1, h2]
    refine le_trans ?_ hlow
    rw [d_even, d_odd2]
    linarith
  -- upper bound
  have hd0 : d τ (2 * 0) ≤ 2 := by
    have h := d_even τ 0
    have h' : a τ (2 * 0) ≤ 1 := by
      have := a_le τ hτ (2 * 0)
      simpa using this
    calc d τ (2 * 0) = d τ (2 * (2 * 0)) := rfl
      _ = 2 * a τ (2 * 0) := h
      _ ≤ 2 := by linarith
  have hS_up : ∑' n : ℕ, d τ n ≤ 2 := by
    rw [h1, h3, h4]
    have : ∑' i : ℕ, (d τ (2 * (2 * i + 1)) + d τ (2 * (2 * i + 1 + 1))) ≤ 0 :=
      tsum_nonpos hpair'
    linarith
  have hpi : 0 ≤ 2 / π := by positivity
  exact ⟨mul_le_mul_of_nonneg_left hS_low hpi, mul_le_mul_of_nonneg_left hS_up hpi⟩

lemma exp_neg_one_gt : 1 / 3 < Real.exp (-1) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hm : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  by_contra hcon
  push_neg at hcon
  nlinarith [mul_le_mul_of_nonneg_right hcon (Real.exp_pos 1).le, Real.exp_pos 1]

end OMA.D72_78925

open OMA.D72_78925 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78925.main) := by
  intro H
  obtain ⟨f, hf⟩ := H π Real.pi_pos (π / 2) (by positivity) (by linarith [Real.pi_pos])
  have hfeq : ∀ t : ℝ, 0 < t → ∫ s in (0:ℝ)..t, f s * G (t - s) = 1 := by
    intro t ht
    have hfun : (fun s => ∫ y in (0:ℝ)..π, f s * OMA.S_mo_78925.kernel π (t - s) (π / 2) y)
        = fun s => f s * G (t - s) := by
      funext s
      rw [intervalIntegral.integral_const_mul]
      try rfl
    first
      | (rw [← hfun]; exact hf t ht)
      | (have h := hf t ht; rwa [hfun] at h)
      | exact (intervalIntegral.integral_congr (fun s _ => (congrFun hfun s).symm)).trans (hf t ht)
  obtain ⟨c0, hc0, M, hM, hGb⟩ : ∃ c0 : ℝ, 0 < c0 ∧ ∃ M : ℝ, 0 < M ∧
      ∀ τ : ℝ, 0 < τ → τ < 1 → c0 ≤ G τ ∧ G τ ≤ M :=
    ⟨(2 / π) * (2 * (Real.exp (-1) - 1 / 3)),
      mul_pos (by positivity) (mul_pos two_pos (sub_pos.2 exp_neg_one_gt)),
      (2 / π) * 2, by positivity, G_bounds⟩
  have hGabs : ∀ τ : ℝ, 0 ≤ τ → τ < 1 → |G τ| ≤ M := by
    intro τ h0 h1
    rcases h0.lt_or_eq with h | h
    · obtain ⟨hl, hu⟩ := hGb τ h h1
      rw [abs_of_nonneg (hc0.le.trans hl)]
      exact hu
    · rw [← h, G_nonpos 0 le_rfl, abs_zero]
      exact hM.le
  have hGlow : ∀ τ : ℝ, 0 < τ → τ < 1 → c0 ≤ |G τ| :=
    fun τ h h1 => (hGb τ h h1).1.trans (le_abs_self _)
  have hint1 : IntervalIntegrable (fun s => f s * G (1 - s)) MeasureTheory.volume 0 1 := by
    by_contra hni
    have h := hfeq 1 one_pos
    first
      | (rw [intervalIntegral.integral_undef hni] at h; norm_num at h)
      | (simp [intervalIntegral.integral_undef hni] at h)
  have hK0 : 0 ≤ M / c0 := div_nonneg hM.le hc0.le
  have hKc : M / c0 * c0 = M := div_mul_cancel₀ M hc0.ne'
  have hgi : IntervalIntegrable (fun s => M / c0 * ‖f s * G (1 - s)‖) MeasureTheory.volume 0 1 :=
    hint1.norm.const_mul (M / c0)
  have hcont := intervalIntegral.continuousOn_primitive_interval' hgi Set.left_mem_uIcc
  have hcw := hcont 0 Set.left_mem_uIcc
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 hcw 1 one_pos
  obtain ⟨t, ht0, ht1, htδ⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t < δ :=
    ⟨min (δ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num),
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have htmem : t ∈ Set.uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ⟨ht0.le, ht1.le⟩
  have hsmall := hδ' htmem (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htδ)
  simp only [intervalIntegral.integral_same, Real.dist_eq, sub_zero] at hsmall
  have hle : ‖∫ s in (0:ℝ)..t, f s * G (t - s)‖
      ≤ ∫ s in (0:ℝ)..t, M / c0 * ‖f s * G (1 - s)‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le ht0.le
    · apply MeasureTheory.ae_of_all
      intro s hs
      try beta_reduce
      have hs1 : 0 < s := hs.1
      have hs2 : s ≤ t := hs.2
      have hA : |G (t - s)| ≤ M := hGabs (t - s) (by linarith) (by linarith)
      have hB : c0 ≤ |G (1 - s)| := hGlow (1 - s) (by linarith) (by linarith)
      rw [norm_mul, norm_mul, Real.norm_eq_abs (G (t - s)), Real.norm_eq_abs (G (1 - s))]
      calc ‖f s‖ * |G (t - s)| ≤ ‖f s‖ * M := mul_le_mul_of_nonneg_left hA (norm_nonneg _)
        _ = M / c0 * (‖f s‖ * c0) := by linear_combination (-‖f s‖) * hKc
        _ ≤ M / c0 * (‖f s‖ * |G (1 - s)|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (norm_nonneg _)) hK0
    · exact hgi.mono_set (by
        rw [Set.uIcc_of_le ht0.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl ht1.le)
  rw [hfeq t ht0, norm_one] at hle
  have := le_abs_self (∫ s in (0:ℝ)..t, M / c0 * ‖f s * G (1 - s)‖)
  linarith
