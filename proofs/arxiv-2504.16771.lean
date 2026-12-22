import OMAStatements.S_arxiv_2504_16771

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16771.main := by
  intro m S line _hinj
  have h1 : OMA.S_arxiv_2504_16771.quadricsThrough (Set.range line ∪ S) =
      (LinearMap.ker (OMA.S_arxiv_2504_16771.restrictToLine S line)).map
        (OMA.S_arxiv_2504_16771.quadricsThrough S).subtype := by
    ext q
    rw [Submodule.mem_map]
    constructor
    · intro hq
      have hqS : q ∈ OMA.S_arxiv_2504_16771.quadricsThrough S := fun v hv => hq v (Or.inr hv)
      refine ⟨⟨q, hqS⟩, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      ext w
      exact hq (line w) (Or.inl ⟨w, rfl⟩)
    · rintro ⟨y, hy, rfl⟩
      rw [LinearMap.mem_ker] at hy
      refine fun v hv => ?_
      rcases hv with ⟨w, rfl⟩ | hv
      · exact congrArg (fun f : QuadraticForm ℂ (Fin 2 → ℂ) => f w) hy
      · exact y.2 v hv
  refine ⟨h1, ?_⟩
  constructor
  · intro h x y hxy
    have hmem : ((x : QuadraticForm ℂ (Fin (m + 1) → ℂ)) - y) ∈
        OMA.S_arxiv_2504_16771.quadricsThrough (Set.range line ∪ S) := by
      refine fun v hv => ?_
      simp only [QuadraticMap.sub_apply]
      rcases hv with ⟨w, rfl⟩ | hv
      · have hw := congrArg (fun F : QuadraticForm ℂ (Fin 2 → ℂ) => F w) hxy
        rw [sub_eq_zero]
        exact hw
      · rw [x.2 v hv, y.2 v hv, sub_zero]
    rw [h, Submodule.mem_bot, sub_eq_zero] at hmem
    exact Subtype.ext hmem
  · intro hinj
    rw [h1, eq_bot_iff]
    rintro _ ⟨y, hy, rfl⟩
    have hy' : OMA.S_arxiv_2504_16771.restrictToLine S line y = 0 := hy
    have h0 : y = 0 := hinj (hy'.trans (LinearMap.map_zero _).symm)
    rw [h0]
    exact Submodule.zero_mem _
