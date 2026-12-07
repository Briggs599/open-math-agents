import OMAStatements.S_mo_228935
open Set Filter Topology OMA.S_mo_228935

theorem OMA.solution : type_of% @OMA.S_mo_228935.main := by
  set F : ℝ → ℝ := fun u => u + (2/3:ℝ) * u ^ (3/2:ℝ) with hFdef
  have hF : ∀ u, HasDerivAt F (1 + Real.sqrt u) u := by
    intro u
    have h : HasDerivAt (fun y : ℝ => y + (2/3:ℝ) * y ^ (3/2:ℝ))
        (1 + (2/3:ℝ) * ((3/2:ℝ) * u ^ ((3/2:ℝ) - 1))) u :=
      (hasDerivAt_id' u).add
        ((Real.hasDerivAt_rpow_const (x := u) (p := 3/2) (Or.inr (by norm_num))).const_mul (2/3:ℝ))
    have e : 1 + Real.sqrt u = 1 + (2/3:ℝ) * ((3/2:ℝ) * u ^ ((3/2:ℝ) - 1)) := by
      rw [Real.sqrt_eq_rpow, show (3/2:ℝ) - 1 = 1/2 by norm_num]
      ring
    rw [e]
    exact h
  have hF0 : F 0 = 0 := by
    simp [hFdef, Real.zero_rpow (show (3/2:ℝ) ≠ 0 by norm_num)]
  -- FTC
  have ftc : ∀ x : ℝ → ℝ, ContDiff ℝ 1 x →
      ∫ t in (0:ℝ)..1, (1 + Real.sqrt (x t)) * deriv x t = F (x 1) - F (x 0) := by
    intro x hx
    have hxd : Differentiable ℝ x := hx.differentiable (by norm_num)
    have hdc : Continuous (deriv x) := hx.continuous_deriv (by norm_num)
    have hxc : Continuous x := hxd.continuous
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (x t))
      (f' := fun t => (1 + Real.sqrt (x t)) * deriv x t) (a := 0) (b := 1)
      (fun t _ => (hF (x t)).comp t (hxd t).hasDerivAt)
      (by apply Continuous.intervalIntegrable; fun_prop)
  have part1 : ∀ a b, 0 ≤ a → D a b = F a := by
    intro a b ha
    unfold D
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨fun t => a * t, fun _ => b, by fun_prop, by fun_prop, by simp, by simp, rfl,
        fun t ht => mul_nonneg ha ht.1, ?_⟩
      have hda : ∀ t, deriv (fun t => a * t) t = a := by
        intro t
        simpa using ((hasDerivAt_id t).const_mul a).deriv
      have hs : ∀ t, speed (fun t => a * t) (fun _ => b) t
          = (1 + Real.sqrt ((fun t => a * t) t)) * deriv (fun t => a * t) t := by
        intro t
        show Real.sqrt (((1 + Real.sqrt (a * t)) * deriv (fun t => a * t) t)^2
            + ((a * t) * deriv (fun _ => b) t)^2) = (1 + Real.sqrt (a * t)) * deriv (fun t => a * t) t
        rw [hda t, deriv_const, mul_zero, zero_pow two_ne_zero, add_zero,
          Real.sqrt_sq (mul_nonneg (by positivity) ha)]
      rw [intervalIntegral.integral_congr (fun t _ => hs t), ftc _ (by fun_prop)]
      simp [hF0]
    · rintro L ⟨x, y, hx, hy, hx0, hx1, hy1, hnn, rfl⟩
      have hxd : Differentiable ℝ x := hx.differentiable (by norm_num)
      have hdc : Continuous (deriv x) := hx.continuous_deriv (by norm_num)
      have hdyc : Continuous (deriv y) := hy.continuous_deriv (by norm_num)
      have hxc : Continuous x := hxd.continuous
      calc F a = F (x 1) - F (x 0) := by rw [hx1, hx0, hF0, sub_zero]
        _ = ∫ t in (0:ℝ)..1, (1 + Real.sqrt (x t)) * deriv x t := (ftc x hx).symm
        _ ≤ ∫ t in (0:ℝ)..1, speed x y t := by
          apply intervalIntegral.integral_mono_on zero_le_one
          · apply Continuous.intervalIntegrable; fun_prop
          · apply Continuous.intervalIntegrable; unfold speed; fun_prop
          · intro t _
            unfold speed
            exact (le_abs_self _).trans
              (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  refine ⟨part1, ?_⟩
  intro r hr h
  have h2 : ContDiffOn ℝ 2 F (Icc 0 r) := h.congr (fun u hu => (part1 u 0 hu.1).symm)
  set G := derivWithin F (Icc 0 r) with hG
  have hGd : ContDiffOn ℝ 1 G (Icc 0 r) := h2.derivWithin (uniqueDiffOn_Icc hr) (by norm_num)
  have hG0 : G 0 = 1 := by
    rw [hG, ((hF 0).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hr 0 ⟨le_rfl, hr.le⟩)]
    simp
  have hGu : ∀ u ∈ Ioo 0 r, G u = 1 + Real.sqrt u := by
    intro u hu
    rw [hG, derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2), (hF u).deriv]
  have hdiff : DifferentiableWithinAt ℝ G (Ioo 0 r) 0 :=
    ((hGd.differentiableOn one_ne_zero) 0 ⟨le_rfl, hr.le⟩).mono Ioo_subset_Icc_self
  have hsq : DifferentiableWithinAt ℝ (fun u => G u - 1) (Ioo 0 r) 0 :=
    hdiff.sub (differentiableWithinAt_const _)
  have hsq2 : DifferentiableWithinAt ℝ Real.sqrt (Ioo 0 r) 0 := by
    refine hsq.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rw [hGu u hu]; ring
    · simp [hG0]
  have hsq3 : DifferentiableWithinAt ℝ Real.sqrt (Ioi 0) 0 := by
    rw [← differentiableWithinAt_inter (t := Iio r) (Iio_mem_nhds hr)]
    rwa [Ioi_inter_Iio]
  refine not_differentiableWithinAt_of_deriv_tendsto_atTop_Ioi Real.sqrt ?_ hsq3
  have h2s : Tendsto (fun u : ℝ => 2 * Real.sqrt u) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun u : ℝ => 2 * Real.sqrt u) (𝓝 0) (𝓝 (2 * Real.sqrt 0)) :=
        (continuous_const.mul Real.continuous_sqrt).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_pos two_pos (Real.sqrt_pos.2 hu)
  refine (tendsto_inv_nhdsGT_zero.comp h2s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [show deriv Real.sqrt u = 1 / (2 * Real.sqrt u) from (Real.hasDerivAt_sqrt hu.ne').deriv]
  simp only [Function.comp, one_div]

