import OMAStatements.S_mo_312310

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_312310.main := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x => ((b x : ℝ) : ℂ), ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp b.contDiff
  · exact b.hasCompactSupport.comp_left Complex.ofReal_zero
  intro ψ hψ h0 hpde
  have hFd : Differentiable ℝ (Function.uncurry ψ) := hψ.differentiable (by simp)
  -- the function z ↦ ψ (Im z) (Re z) is complex differentiable
  have hcd : ∀ z : ℂ, HasFDerivAt (fun w : ℂ => ψ w.im w.re)
      (((ContinuousLinearMap.id ℂ ℂ).smulRight
        (fderiv ℝ (Function.uncurry ψ) (z.im, z.re) ((0 : ℝ), (1 : ℝ))))) z := by
    intro z
    obtain ⟨D, hD⟩ : ∃ D, HasFDerivAt (Function.uncurry ψ) D (z.im, z.re) :=
      ⟨_, (hFd _).hasFDerivAt⟩
    have hDe : fderiv ℝ (Function.uncurry ψ) (z.im, z.re) = D := hD.fderiv
    rw [hDe]
    have hp1 : HasDerivAt (fun s : ℝ => (s, z.re)) ((1 : ℝ), (0 : ℝ)) z.im :=
      (hasDerivAt_id (x := z.im)).prodMk (hasDerivAt_const (x := z.im) (c := z.re))
    have hp2 : HasDerivAt (fun y : ℝ => (z.im, y)) ((0 : ℝ), (1 : ℝ)) z.re :=
      (hasDerivAt_const (x := z.re) (c := z.im)).prodMk (hasDerivAt_id (x := z.re))
    have h1 : HasDerivAt (fun s => ψ s z.re) (D ((1 : ℝ), (0 : ℝ))) z.im :=
      by have h := HasFDerivAt.comp_hasDerivAt (l := Function.uncurry ψ) (f := fun s : ℝ => (s, z.re)) z.im hD hp1; exact h
    have h2 : HasDerivAt (ψ z.im) (D ((0 : ℝ), (1 : ℝ))) z.re :=
      by have h := HasFDerivAt.comp_hasDerivAt (l := Function.uncurry ψ) (f := fun y : ℝ => (z.im, y)) z.re hD hp2; exact h
    have hrel : D ((1 : ℝ), (0 : ℝ)) = Complex.I * D ((0 : ℝ), (1 : ℝ)) := by
      rw [← h1.deriv, ← h2.deriv]; exact hpde z.im z.re
    have hD' : HasFDerivAt (Function.uncurry ψ) D ((Complex.imCLM.prod Complex.reCLM) z) := hD
    have hR : HasFDerivAt (fun w : ℂ => ψ w.im w.re)
        (D.comp (Complex.imCLM.prod Complex.reCLM)) z :=
      hD'.comp z (Complex.imCLM.prod Complex.reCLM).hasFDerivAt
    refine hasFDerivAt_of_restrictScalars ℝ hR ?_
    refine ContinuousLinearMap.ext fun w => ?_
    show w • D ((0 : ℝ), (1 : ℝ)) = D ((Complex.imCLM.prod Complex.reCLM) w)
    have hw : (Complex.imCLM.prod Complex.reCLM) w
        = w.im • ((1 : ℝ), (0 : ℝ)) + w.re • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hw, map_add, map_smul, map_smul, hrel]
    simp only [Complex.real_smul, smul_eq_mul]
    linear_combination (-(D ((0 : ℝ), (1 : ℝ)))) * Complex.re_add_im w
  have hdiff : Differentiable ℂ (fun w : ℂ => ψ w.im w.re) :=
    fun z => (hcd z).differentiableAt
  have hAn : AnalyticOnNhd ℂ (fun w : ℂ => ψ w.im w.re) Set.univ :=
    fun z _ => hdiff.analyticAt z
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] (3 : ℝ), (fun w : ℂ => ψ w.im w.re) ((x : ℝ) : ℂ) = 0 := by
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (2 : ℝ) < 3))] with x hx
    have hx' : (2 : ℝ) < x := hx
    show ψ (x : ℂ).im (x : ℂ).re = 0
    rw [Complex.ofReal_im, Complex.ofReal_re, h0]
    show ((b x : ℝ) : ℂ) = 0
    rw [b.zero_of_le_dist, Complex.ofReal_zero]
    show (2 : ℝ) ≤ dist x 0
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have htend : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (3 : ℝ)) (𝓝[≠] ((3 : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin ?_
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
    exact fun h => hx (Complex.ofReal_injective h)
  have hfreq : ∃ᶠ z in 𝓝[≠] ((3 : ℝ) : ℂ), (fun w : ℂ => ψ w.im w.re) z = 0 :=
    htend.frequently hev.frequently
  have hzero := hAn.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ _) hfreq (Set.mem_univ (0 : ℂ))
  change ψ (0 : ℂ).im (0 : ℂ).re = 0 at hzero
  rw [Complex.zero_im, Complex.zero_re, h0] at hzero
  change ((b 0 : ℝ) : ℂ) = 0 at hzero
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at hzero
  simp at hzero
