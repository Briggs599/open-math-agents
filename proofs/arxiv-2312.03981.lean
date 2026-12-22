import OMAStatements.S_arxiv_2312_03981

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_03981.main := by
  intro G _ H hH
  constructor
  · intro h
    infer_instance
  · intro h
    rw [Group.residuallyFinite_iff_exists_finiteIndex]
    intro g hg
    by_cases hgH : g ∈ H
    · have hg' : (⟨g, hgH⟩ : H) ≠ 1 := by
        intro h1
        exact hg (congrArg Subtype.val h1)
      obtain ⟨K, hK, hgK⟩ := (Group.residuallyFinite_iff_exists_finiteIndex.mp h) _ hg'
      refine ⟨K.map H.subtype, ?_, ?_⟩
      · rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
        exact mul_ne_zero hK.index_ne_zero hH.index_ne_zero
      · rintro ⟨k, hk, hkg⟩
        apply hgK
        have : k = ⟨g, hgH⟩ := Subtype.ext hkg
        rw [← this]
        exact hk
    · exact ⟨H, hH, hgH⟩
