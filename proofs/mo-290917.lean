import OMAStatements.S_mo_290917

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_290917.main := by
  intro A B C _ _ _ f g h η
  constructor
  · intro hK k
    exact (Functor.homEquivOfIsLeftKanExtension h η k).bijective
  · intro hB
    refine ⟨⟨Limits.IsInitial.ofUniqueHom
      (fun Y => StructuredArrow.homMk ((hB Y.right).2 Y.hom).choose
        ((hB Y.right).2 Y.hom).choose_spec) ?_⟩⟩
    intro Y m
    apply StructuredArrow.hom_ext
    apply (hB Y.right).1
    exact (StructuredArrow.w m).trans ((hB Y.right).2 Y.hom).choose_spec.symm
