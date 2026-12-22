import OMAStatements.S_mo_473540

open CategoryTheory OMA.S_mo_473540 in
theorem OMA.solution : type_of% @OMA.S_mo_473540.main := by
  have hC : ∀ a b : Classes, a = b := fun a b => by
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  have hD : ∀ (X : Baseᵒᵖ) (a b : X.unop ⟶ (⟨()⟩ : Base)), a = b :=
    fun X a b => Subsingleton.elim a b
  refine ⟨⟨⟨()⟩, ⟨NatIso.ofComponents (fun X => Equiv.toIso
    (show Classes ≃ (X.unop ⟶ (⟨()⟩ : Base)) from
    { toFun := fun _ => Discrete.eqToHom (Subsingleton.elim (α := Unit) _ _)
      invFun := fun _ => Quot.mk _ (SingleObj.star (Multiplicative (ZMod 2)))
      left_inv := fun q => hC _ _
      right_inv := fun f => hD X _ _ })) ?_⟩⟩, ?_⟩
  · intro X Y f
    exact ConcreteCategory.hom_ext _ _ fun q => hD Y _ _
  · rintro ⟨E, ⟨α⟩⟩
    have key : ∀ a b : (E ⟶ E), a = b := fun a b =>
      (α.app (Opposite.op E)).toEquiv.symm.injective (@Subsingleton.elim Unit _ _ _)
    have h1 := key (show E ⟶ E from Multiplicative.ofAdd (0 : ZMod 2))
      (show E ⟶ E from Multiplicative.ofAdd (1 : ZMod 2))
    have h2 : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd h1
    exact absurd h2 (by decide)
