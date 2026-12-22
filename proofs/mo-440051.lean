import OMAStatements.S_mo_440051
import Mathlib

/-! Own proof of mo-440051 (lane D261): duality via the exact pairing
`Hom(X, U[n]) ≃ Hom(𝟙 ⊗ X, U[n]) ≃ Hom(𝟙, U[n] ⊗ Y) ≃ Hom(U, Y[n])`. -/

namespace D261M440

open CategoryTheory MonoidalCategory

variable {D : Type*} [Category D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]

theorem trhe (X Y W : D) [ExactPairing X Y] (ψ : X ⟶ W) :
    tensorRightHomEquiv (𝟙_ D) X Y W ((λ_ X).hom ≫ ψ) = η_ X Y ≫ ψ ▷ Y := by
  rw [tensorRightHomEquiv_naturality]
  congr 1
  show (ρ_ _).inv ≫ _ ◁ η_ X Y ≫ (α_ _ _ _).inv ≫ (λ_ X).hom ▷ Y = η_ X Y
  first
  | monoidal
  | coherence
  | simp

variable [HasShift D ℤ]

noncomputable def E (U' X Y : D) [ExactPairing X Y] (n : ℤ) (u : U' ≅ 𝟙_ D)
    (τ : tensorLeft (U'⟦n⟧) ≅ shiftFunctor D n) : (X ⟶ U'⟦n⟧) ≃ (U' ⟶ Y⟦n⟧) :=
  ((Iso.homCongr (λ_ X).symm (Iso.refl _)).trans (tensorRightHomEquiv (𝟙_ D) X Y (U'⟦n⟧))).trans
    (Iso.homCongr u.symm (τ.app Y))

theorem E_apply (U' X Y : D) [ExactPairing X Y] (n : ℤ) (u : U' ≅ 𝟙_ D)
    (τ : tensorLeft (U'⟦n⟧) ≅ shiftFunctor D n) (ψ : X ⟶ U'⟦n⟧) :
    E U' X Y n u τ ψ = u.hom ≫ η_ X Y ≫ ψ ▷ Y ≫ τ.hom.app Y := by
  simp only [E, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Category.comp_id, Iso.app_hom]
  rw [trhe]
  simp only [Category.assoc]

noncomputable def Φ (U' X Y : D) [ExactPairing X Y] (n : ℤ) (u : U' ≅ 𝟙_ D)
    (τ : tensorLeft (U'⟦n⟧) ≅ shiftFunctor D n) : (X ⟶ U'⟦n⟧) ≃+ (U' ⟶ Y⟦n⟧) :=
  AddEquiv.mk' (E U' X Y n u τ) (fun a b => by
    rw [E_apply, E_apply, E_apply]
    simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add])

theorem Φ_apply (U' X Y : D) [ExactPairing X Y] (n : ℤ) (u : U' ≅ 𝟙_ D)
    (τ : tensorLeft (U'⟦n⟧) ≅ shiftFunctor D n) (ψ : X ⟶ U'⟦n⟧) :
    Φ U' X Y n u τ ψ = u.hom ≫ η_ X Y ≫ ψ ▷ Y ≫ τ.hom.app Y := E_apply U' X Y n u τ ψ

end D261M440

open CategoryTheory MonoidalCategory Abelian in
theorem OMA.solution : type_of% @OMA.S_mo_440051.main := by
  intro A _ _ _ _ _ _ U u Dm _pair n τ
  refine ⟨fun M => Ext.homAddEquiv.trans ((D261M440.Φ ((OMA.S_mo_440051.heart A).obj U)
    ((OMA.S_mo_440051.heart A).obj M) ((OMA.S_mo_440051.heart A).obj (Dm M)) (n : ℤ) u τ).trans
    Ext.homAddEquiv.symm), ?_⟩
  intro M N f g hfg y
  apply Ext.ext
  have hsym : ∀ {X Y : A}
      (x : ShiftedHom ((DerivedCategory.singleFunctor A 0).obj X)
        ((DerivedCategory.singleFunctor A 0).obj Y) (n : ℤ)),
      (Ext.homAddEquiv.symm x : Ext X Y n).hom = x :=
    fun x => Ext.homAddEquiv.apply_symm_apply x
  simp only [AddEquiv.trans_apply]
  rw [Ext.comp_hom, hsym, hsym, Ext.homAddEquiv_apply, Ext.homAddEquiv_apply, Ext.comp_hom,
    Ext.mk₀_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, D261M440.Φ_apply,
    D261M440.Φ_apply]
  have h3 : (((OMA.S_mo_440051.heart A).obj U)⟦(n : ℤ)⟧) ◁ (OMA.S_mo_440051.heart A).map g ≫
      τ.hom.app ((OMA.S_mo_440051.heart A).obj (Dm M)) =
      τ.hom.app ((OMA.S_mo_440051.heart A).obj (Dm N)) ≫
        (shiftFunctor (DerivedCategory A) (n : ℤ)).map ((OMA.S_mo_440051.heart A).map g) :=
    τ.hom.naturality ((OMA.S_mo_440051.heart A).map g)
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% hfg.symm, reassoc_of% (whisker_exchange _ _), h3]
