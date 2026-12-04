import OMAStatements.S_mo_478461

open CategoryTheory CategoryTheory.Limits SimplexCategory Simplicial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478461.main) := by
  intro h
  have key := h ⦋0⦌ ⦋0⦌ ⦋1⦌ ⦋0⦌ (𝟙 _) (δ 0) (𝟙 _) (σ 0) (Subsingleton.elim _ _)
  have hR : OMA.S_mo_478461.RelativeBicartesian (𝟙 ⦋0⦌) (δ 0 : ⦋0⦌ ⟶ ⦋1⦌) (𝟙 ⦋0⦌) (σ 0) := by
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⦋0⦌, ⦋0⦌, ⦋0⦌, ⦋0⦌, ⦋0⦌, 𝟙 _, 𝟙 _, 𝟙 _, δ 0, 𝟙 _, σ 0, 𝟙 _, 𝟙 _,
        𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance, by simp, by simp, by simp,
        by simp, IsPushout.of_horiz_isIso ⟨rfl⟩, IsPullback.of_horiz_isIso ⟨rfl⟩, rfl,
        Subsingleton.elim _ _⟩
    · intro Q e u v he _ _
      have hm : Mono e := by
        rw [SimplexCategory.mono_iff_injective]
        intro a b _
        exact Subsingleton.elim (α := Fin 1) a b
      exact isIso_of_mono_of_epi e
    · intro F m u v hm _ _
      have he : Epi m := by
        rw [SimplexCategory.epi_iff_surjective]
        intro y
        exact ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
      exact isIso_of_mono_of_epi m
  have := key.mpr hR
  simp at this
