import OMAStatements.S_mo_285768
import Mathlib

namespace OMA.mo_285768_proof

open CategoryTheory AlgebraicGeometry

universe u

theorem solve :
    ∀ (k : Type u) [Field k] (A B : Over (Spec (CommRingCat.of k)))
      [GrpObj A] [GrpObj B] (f : A ⟶ B) [IsMonHom f],
      IsProper A.hom → ConnectedSpace A.left →
      IsSeparated B.hom → LocallyOfFiniteType B.hom → Smooth B.hom →
      Surjective f.left →
      IsProper B.hom ∧ ConnectedSpace B.left := by
  intro k _ A B _ _ f _ hA hAc hBs hBl _ hf
  have hcomp : IsProper (f.left ≫ B.hom) := by
    rw [Over.w f]
    exact hA
  have hU : UniversallyClosed B.hom := UniversallyClosed.of_comp_surjective f.left B.hom
  refine ⟨(isProper_iff B.hom).mpr ⟨hBs, hU, hBl⟩, ?_⟩
  exact f.left.surjective.connectedSpace f.left.continuous

end OMA.mo_285768_proof

theorem OMA.solution : type_of% @OMA.S_mo_285768.main := OMA.mo_285768_proof.solve
