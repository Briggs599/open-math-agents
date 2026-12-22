import OMAStatements.S_mo_439853

/-! Own proof. Closed immersions are stable under base change, and the map in question is the
base change of the closed immersion `family` along `𝟙 S × ηbar` (Mathlib's instance
`IsClosedImmersion (pullback.fst f g)` for `[IsClosedImmersion g]`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_439853.main := by
  intro S B C G family _ ηbar
  first
    | infer_instance
    | exact MorphismProperty.pullback_fst _ _ ‹IsClosedImmersion family›
