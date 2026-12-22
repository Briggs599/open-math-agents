import OMAStatements.S_mo_296792

open CategoryTheory OMA.S_mo_296792 in
theorem OMA.solution : type_of% @OMA.S_mo_296792.main := by
  intro X J _ A H B R inc res alg hol hcomp halg hhol hres
  subst hcomp
  have hinc : onAffines inc := by
    intro U
    have h1 := halg U
    rw [Functor.map_comp] at h1
    haveI := hhol U
    haveI := h1
    first
      | exact quasiIso_of_comp_right _ ((((evaluation X.affineOpensᵒᵖ (ModuleCat.{0} ℂ)).obj U).mapHomologicalComplex (ComplexShape.up ℕ)).map hol)
      | exact HomologicalComplex.quasiIso_of_comp_right _ ((((evaluation X.affineOpensᵒᵖ (ModuleCat.{0} ℂ)).obj U).mapHomologicalComplex (ComplexShape.up ℕ)).map hol)
  have hq : QuasiIso (inc ≫ res) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro U
    rw [Functor.map_comp]
    haveI := hinc U
    haveI := hres U
    infer_instance
  first
    | exact HomologicalComplex.quasiIso_map_of_preservesHomology (inc ≫ res) (presheafToSheaf J (ModuleCat.{0} ℂ))
    | infer_instance
