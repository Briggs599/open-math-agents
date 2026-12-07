import OMAStatements.S_mo_159344

open OMA.S_mo_159344 in
theorem OMA.solution : type_of% @OMA.S_mo_159344.main := by
  intro C _ hstep F
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun M hM => h2 M (Relation.TransGen.single hM)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun M hM => ?_⟩
    have hM' : Relation.TransGen Step F M := hM
    clear hM
    induction hM' with
    | single h => exact h2 _ h
    | tail _ hbc ih => exact hstep _ _ hbc ih
