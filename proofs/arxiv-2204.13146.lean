import OMAStatements.S_arxiv_2204_13146

open OMA.S_arxiv_2204_13146 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13146.main := by
  intro V _ _ _ N₁ N₂ h _ _
  have hc : ∀ v, N₁ (N₂ v) = N₂ (N₁ v) := fun v => by
    have := LinearMap.congr_fun h.eq v
    simpa only [Module.End.mul_apply] using this
  refine ⟨?_, ?_⟩
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp [secondDifferential, firstDifferential, hc]
  · rintro ⟨y, v, rfl⟩
    refine ⟨(⟨N₁ v, v, rfl⟩, 0), ?_⟩
    apply Subtype.ext
    simp [secondDifferential, hc]
