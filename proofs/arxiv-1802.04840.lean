import OMAStatements.S_arxiv_1802_04840

open scoped Manifold

namespace OMA.S_arxiv_1802_04840

theorem d294_main : ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    (h : M → ℝ) (κ : M → E →L[ℝ] ℝ),
    (∀ x, 0 < h x) →
    (∀ x, HasMFDerivAt I 𝓘(ℝ, ℝ) h x ((-h x) • κ x)) →
    ∀ x : M,
      HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => h y ^ (1 / 2 : ℝ)) x
          ((-(1 / 2 : ℝ) * h x ^ (1 / 2 : ℝ)) • κ x) ∧
      HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => h y ^ (-(1 / 2) : ℝ)) x
          (((1 / 2 : ℝ) * h x ^ (-(1 / 2) : ℝ)) • κ x) := by
  intro E H M _ _ _ I _ _ h κ hpos hd x
  have hx := hpos x
  have key : ∀ p : ℝ, HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => h y ^ p) x
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (p * h x ^ (p - 1))).comp
        ((-h x) • κ x)) := by
    intro p
    have hg : HasDerivAt (fun t : ℝ => t ^ p) (p * h x ^ (p - 1)) (h x) :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hgM := hg.hasFDerivAt.hasMFDerivAt
    exact HasMFDerivAt.comp x hgM (hd x)
  have epow : ∀ p : ℝ, h x ^ p = h x ^ (p - 1) * h x := by
    intro p
    rw [← Real.rpow_add_one hx.ne']
    norm_num
  constructor
  · refine (key (1 / 2)).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    change (-h x * κ x v) * ((1 / 2 : ℝ) * h x ^ ((1 / 2 : ℝ) - 1)) =
      (-(1 / 2 : ℝ) * h x ^ (1 / 2 : ℝ)) * κ x v
    rw [epow (1 / 2)]
    ring
  · refine (key (-(1 / 2))).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    change (-h x * κ x v) * ((-(1 / 2) : ℝ) * h x ^ ((-(1 / 2) : ℝ) - 1)) =
      ((1 / 2 : ℝ) * h x ^ (-(1 / 2) : ℝ)) * κ x v
    rw [epow (-(1 / 2))]
    ring

end OMA.S_arxiv_1802_04840

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_04840.main := OMA.S_arxiv_1802_04840.d294_main
