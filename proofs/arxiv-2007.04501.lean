import OMAStatements.S_arxiv_2007_04501

open OMA.S_arxiv_2007_04501 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_04501.main := by
  intro χ hχ _ hnn _ _
  have hχc : Continuous χ := hχ.continuous
  have hint : ∀ y : ℝ, IntegrableOn (fun ξ => χ ξ * Real.cos (y * ξ))
      (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) := by
    intro y
    have hc : Continuous (fun ξ => χ ξ * Real.cos (y * ξ)) := by fun_prop
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hintχ : IntegrableOn χ (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) :=
    hχc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hK0 : inverseCutoff χ 0 =
      (2 * Real.pi)⁻¹ * ∫ ξ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), χ ξ := by
    unfold inverseCutoff
    simp only [zero_mul, Real.cos_zero, mul_one]
  have hKabs : ∀ x, |inverseCutoff χ x| ≤ inverseCutoff χ 0 := by
    intro x
    rw [hK0]
    unfold inverseCutoff
    rw [abs_mul, abs_of_pos hpi]
    refine mul_le_mul_of_nonneg_left ?_ hpi.le
    calc |∫ ξ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), χ ξ * Real.cos (x * ξ)|
        ≤ ∫ ξ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), ‖χ ξ * Real.cos (x * ξ)‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), χ ξ := by
          refine setIntegral_mono_on (hint x).norm hintχ measurableSet_Ioc (fun ξ _ => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn ξ)]
          exact mul_le_of_le_one_right (hnn ξ) (Real.abs_cos_le_one _)
  have hK0nn : 0 ≤ inverseCutoff χ 0 := (abs_nonneg _).trans (hKabs 0)
  have hKlip : ∀ x y, |inverseCutoff χ y - inverseCutoff χ x| ≤
      inverseCutoff χ 0 * (1 / 2) * |y - x| := by
    intro x y
    rw [hK0]
    unfold inverseCutoff
    rw [← mul_sub, ← integral_sub (hint y) (hint x), abs_mul, abs_of_pos hpi, mul_assoc,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hpi.le
    calc |∫ ξ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), (χ ξ * Real.cos (y * ξ) - χ ξ * Real.cos (x * ξ))|
        ≤ ∫ ξ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2),
            ‖χ ξ * Real.cos (y * ξ) - χ ξ * Real.cos (x * ξ)‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), χ ξ * (1 / 2 * |y - x|) := by
          refine setIntegral_mono_on ((hint y).sub (hint x)).norm (hintχ.mul_const _)
            measurableSet_Ioc (fun ξ hξ => ?_)
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hnn ξ)]
          refine mul_le_mul_of_nonneg_left ?_ (hnn ξ)
          have hξ' : |ξ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hξ.1], hξ.2⟩
          calc |Real.cos (y * ξ) - Real.cos (x * ξ)| ≤ |y * ξ - x * ξ| :=
                Real.abs_cos_sub_cos_le _ _
            _ = |ξ| * |y - x| := by rw [← sub_mul, abs_mul, mul_comm]
            _ ≤ 1 / 2 * |y - x| := mul_le_mul_of_nonneg_right hξ' (abs_nonneg _)
      _ = (∫ ξ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), χ ξ) * (1 / 2 * |y - x|) :=
          integral_mul_const _ _
  refine ⟨2, by norm_num, fun n x => ⟨?_, ?_⟩⟩
  · have hQ0 : 0 < Real.sqrt 2 ^ n := by positivity
    have ha0 : 0 < ((Real.sqrt 2 ^ n) ^ 3)⁻¹ := by positivity
    unfold highProfile
    rw [abs_mul, abs_mul, abs_of_pos ha0]
    calc ((Real.sqrt 2 ^ n) ^ 3)⁻¹ * |inverseCutoff χ x| *
          |Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * x)|
        ≤ ((Real.sqrt 2 ^ n) ^ 3)⁻¹ * inverseCutoff χ 0 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hKabs x) ha0.le) (Real.abs_sin_le_one _)
            (abs_nonneg _) (mul_nonneg ha0.le hK0nn)
      _ ≤ 2 * ((Real.sqrt 2 ^ n) ^ 3)⁻¹ * inverseCutoff χ 0 := by
          have := mul_nonneg ha0.le hK0nn
          linarith
  · have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      have := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
      rwa [Real.sqrt_one] at this
    have hQ1 : 1 ≤ Real.sqrt 2 ^ n := one_le_pow₀ h2
    have hQ0 : 0 < Real.sqrt 2 ^ n := by positivity
    have hQ2 : (Real.sqrt 2 ^ n) ^ 2 = (2 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    have ha0 : 0 < ((Real.sqrt 2 ^ n) ^ 3)⁻¹ := by positivity
    have haQ : ((Real.sqrt 2 ^ n) ^ 3)⁻¹ * (2 : ℝ) ^ n = (Real.sqrt 2 ^ n)⁻¹ := by
      rw [← hQ2]
      have e : (Real.sqrt 2 ^ n) ^ 3 = Real.sqrt 2 ^ n * (Real.sqrt 2 ^ n) ^ 2 := by ring
      rw [e, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hQ0.ne'), mul_one]
    have haQ' : ((Real.sqrt 2 ^ n) ^ 3)⁻¹ ≤ (Real.sqrt 2 ^ n)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hQ0]
      nlinarith [mul_nonneg (mul_nonneg hQ0.le (sub_nonneg.2 hQ1))
        (by linarith : (0 : ℝ) ≤ Real.sqrt 2 ^ n + 1)]
    have hc0 : (0 : ℝ) < 17 / 12 * 2 ^ n := by positivity
    have hlip : ∀ y, |highProfile χ n y - highProfile χ n x| ≤
        ((Real.sqrt 2 ^ n) ^ 3)⁻¹ * (inverseCutoff χ 0 * (1 / 2) +
          inverseCutoff χ 0 * (17 / 12 * 2 ^ n)) * |y - x| := by
      intro y
      unfold highProfile
      have e : ((Real.sqrt 2 ^ n) ^ 3)⁻¹ * inverseCutoff χ y *
            Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * y) -
          ((Real.sqrt 2 ^ n) ^ 3)⁻¹ * inverseCutoff χ x *
            Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * x) =
          ((Real.sqrt 2 ^ n) ^ 3)⁻¹ *
            ((inverseCutoff χ y - inverseCutoff χ x) * Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * y) +
              inverseCutoff χ x * (Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * y) -
                Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * x))) := by ring
      rw [e, abs_mul, abs_of_pos ha0, mul_assoc ((Real.sqrt 2 ^ n) ^ 3)⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ ha0.le
      have hsin : |Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * y) -
          Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * x)| ≤ 17 / 12 * 2 ^ n * |y - x| :=
        (Real.abs_sin_sub_sin_le _ _).trans
          (le_of_eq (by rw [← mul_sub, abs_mul, abs_of_pos hc0]))
      calc |(inverseCutoff χ y - inverseCutoff χ x) * Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * y) +
            inverseCutoff χ x * (Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * y) -
              Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * x))|
          ≤ |(inverseCutoff χ y - inverseCutoff χ x) * Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * y)| +
            |inverseCutoff χ x * (Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * y) -
              Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * x))| := abs_add_le _ _
        _ = |inverseCutoff χ y - inverseCutoff χ x| *
              |Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * y)| +
            |inverseCutoff χ x| * |Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * y) -
              Real.sin ((17 / 12 : ℝ) * (2 : ℝ) ^ n * x)| := by rw [abs_mul, abs_mul]
        _ ≤ (inverseCutoff χ 0 * (1 / 2) * |y - x|) * 1 +
            inverseCutoff χ 0 * (17 / 12 * 2 ^ n * |y - x|) :=
          add_le_add
            (mul_le_mul (hKlip x y) (Real.abs_sin_le_one _) (abs_nonneg _)
              (mul_nonneg (mul_nonneg hK0nn (by norm_num)) (abs_nonneg _)))
            (mul_le_mul (hKabs x) hsin (abs_nonneg _) hK0nn)
        _ = (inverseCutoff χ 0 * (1 / 2) + inverseCutoff χ 0 * (17 / 12 * 2 ^ n)) * |y - x| := by
          ring
    have hL0 : 0 ≤ ((Real.sqrt 2 ^ n) ^ 3)⁻¹ * (inverseCutoff χ 0 * (1 / 2) +
        inverseCutoff χ 0 * (17 / 12 * 2 ^ n)) :=
      mul_nonneg ha0.le (add_nonneg (mul_nonneg hK0nn (by norm_num)) (mul_nonneg hK0nn hc0.le))
    have hd := norm_deriv_le_of_lip' (f := highProfile χ n) (x₀ := x) hL0
      (Filter.Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact hlip y))
    rw [Real.norm_eq_abs] at hd
    refine hd.trans ?_
    have e2 : ((Real.sqrt 2 ^ n) ^ 3)⁻¹ * (inverseCutoff χ 0 * (1 / 2) +
        inverseCutoff χ 0 * (17 / 12 * 2 ^ n)) =
        inverseCutoff χ 0 * (((Real.sqrt 2 ^ n) ^ 3)⁻¹ * (1 / 2)) +
          inverseCutoff χ 0 * (17 / 12) * (((Real.sqrt 2 ^ n) ^ 3)⁻¹ * (2 : ℝ) ^ n) := by ring
    rw [e2, haQ]
    nlinarith [mul_le_mul_of_nonneg_left haQ' hK0nn,
      mul_nonneg hK0nn (inv_nonneg.mpr hQ0.le)]
