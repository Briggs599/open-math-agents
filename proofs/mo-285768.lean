import OMAStatements.S_mo_285768
import Mathlib

namespace OMA.S_mo_285768

open CategoryTheory AlgebraicGeometry

theorem d193_main :
    ∀ (X Y S : Scheme.{0}) (f : X ⟶ Y) (g : Y ⟶ S)
      [IsSeparated g] [LocallyOfFiniteType g] [IsProper (f ≫ g)] [Surjective f],
      IsProper g ∧ (ConnectedSpace X → ConnectedSpace Y) := by
  intro X Y S f g _ _ _ _
  have hU : UniversallyClosed g := UniversallyClosed.of_comp_surjective f g
  refine ⟨(isProper_iff g).mpr ⟨inferInstance, hU, inferInstance⟩, fun hX => ?_⟩
  exact f.surjective.connectedSpace f.continuous

end OMA.S_mo_285768

theorem OMA.solution : type_of% @OMA.S_mo_285768.main := OMA.S_mo_285768.d193_main
