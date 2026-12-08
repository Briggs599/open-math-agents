import OMAStatements.S_mo_33666
import Mathlib
namespace OMA.mo_33666_proof
open CategoryTheory MonoidalCategory

theorem gen {G : Type} [Group G] [Fintype G] (U X : FDRep ℂ G) :
    (Module.finrank ℂ (U ⟶ X) : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, X.character g * U.character g⁻¹ := by
  haveI : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← FDRep.scalar_product_char_eq_finrank_equivariant, Nat.card_eq_fintype_card]

end OMA.mo_33666_proof

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_33666.main := by
  intro K _ _ _ n U V W _ _ _
  rw [OMA.mo_33666_proof.gen U (V ⊗ W), FDRep.char_tensor]
  rfl
