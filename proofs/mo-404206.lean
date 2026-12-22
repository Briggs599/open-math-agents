import OMAStatements.S_mo_404206

namespace OMA.P404206

open CategoryTheory Opposite OMA.S_mo_404206

universe u v w m

section gluing

variable {C : Type v} [Category.{w} C] (J : GrothendieckTopology C)

theorem types_isSheaf_of_over {Q : Cᵒᵖ ⥤ Type m}
    (h : ∀ x : C, Presieve.IsSheaf (J.over x) ((Over.forget x).op ⋙ Q)) :
    Presieve.IsSheaf J Q := by
  intro X S hS
  have hT : (Sieve.overEquiv (Over.mk (𝟙 X))).symm S ∈ (J.over X) (Over.mk (𝟙 X)) :=
    J.overEquiv_symm_mem_over (Over.mk (𝟙 X)) S hS
  have hsh := h X _ hT
  intro x hx
  let y : Presieve.FamilyOfElements ((Over.forget X).op ⋙ Q)
      ((Sieve.overEquiv (Over.mk (𝟙 X))).symm S).arrows :=
    fun Z g hg => x g.left ((Sieve.overEquiv_symm_iff S g).1 hg)
  have hy : y.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ heq
    exact hx g₁.left g₂.left ((Sieve.overEquiv_symm_iff S f₁).1 h₁)
      ((Sieve.overEquiv_symm_iff S f₂).1 h₂) (congrArg CommaMorphism.left heq)
  obtain ⟨t, ht, huniq⟩ := hsh y hy
  refine ⟨t, fun Y f hf => ?_, fun t' ht' => huniq t' fun Z g hg => ?_⟩
  · exact ht (Over.homMk f (by simp) : Over.mk f ⟶ Over.mk (𝟙 X))
      ((Sieve.overEquiv_symm_iff (Y := Over.mk (𝟙 X)) S _).2 hf)
  · exact ht' g.left ((Sieve.overEquiv_symm_iff S g).1 hg)

theorem isSheaf_of_over {A : Type*} [Category A] {P : Cᵒᵖ ⥤ A}
    (h : ∀ x : C, Presheaf.IsSheaf (J.over x) ((Over.forget x).op ⋙ P)) :
    Presheaf.IsSheaf J P :=
  fun E => types_isSheaf_of_over J (fun x => h x E)

end gluing

section equiv

variable {C : Type v} [Category.{w} C]

/-- The identity arrows. -/
def diagF : C ⥤ Arrow C where
  obj X := Arrow.mk (𝟙 X)
  map f := Arrow.homMk' f f (by simp)
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The square from the identity of the source to an arrow. -/
def cArr (a : Arrow C) : diagF.obj a.left ⟶ a :=
  Arrow.homMk' (𝟙 a.left) a.hom (by simp)

theorem cArr_nat {a b : Arrow C} (g : a ⟶ b) :
    cArr a ≫ g = diagF.map g.left ≫ cArr b := by
  ext
  · change 𝟙 a.left ≫ g.left = g.left ≫ 𝟙 b.left
    simp
  · change a.hom ≫ g.right = g.left ≫ b.hom
    exact (Arrow.w g).symm

variable (J : GrothendieckTopology C) (R : Cᵒᵖ ⥤ RingCat.{u})

theorem prop1 (M : Modules.{u, v, w, m} J R) :
    (fun N : PresheafOfModules.{m} (Arrow.leftFunc.op ⋙ R) =>
      (∀ x : C, Presheaf.IsSheaf (J.over x) ((slice x).op ⋙ N.presheaf)) ∧
      (∀ ⦃a b : Arrow C⦄ (f : a ⟶ b), IsIso f.left → IsIso (N.presheaf.map f.op)))
      ((PresheafOfModules.pushforward₀ Arrow.leftFunc R).obj M.obj) := by
  refine ⟨fun x => ?_, fun a b f hf => ?_⟩
  · exact Functor.op_comp_isSheaf_of_isSheaf (Over.forget x) (J.over x) J M.obj.presheaf M.property
  · exact Functor.map_isIso M.obj.presheaf f.left.op

theorem cArr_left_isIso (a : Arrow C) : IsIso (cArr a).left := by
  first
  | exact (inferInstance : IsIso (𝟙 a.left))
  | (simp only [cArr, Arrow.homMk'_left]; infer_instance)

theorem prop2 (N : CartesianFamilies.{u, v, w, m} J R) :
    Presheaf.IsSheaf J (diagF.op ⋙ N.obj.presheaf) := by
  refine isSheaf_of_over J (fun x => ?_)
  have e : (slice x).op ⋙ N.obj.presheaf ≅ (Over.forget x).op ⋙ diagF.op ⋙ N.obj.presheaf :=
    NatIso.ofComponents
      (fun a => @asIso _ _ _ _ (N.obj.presheaf.map (cArr ((slice x).obj a.unop)).op)
        (N.property.2 _ (cArr_left_isIso _)))
      (fun {a b} g => by
        show N.obj.presheaf.map ((slice x).map g.unop).op ≫
            N.obj.presheaf.map (cArr ((slice x).obj b.unop)).op =
          N.obj.presheaf.map (cArr ((slice x).obj a.unop)).op ≫
            N.obj.presheaf.map (diagF.map g.unop.left).op
        have key := congrArg (fun φ => N.obj.presheaf.map φ.op) (cArr_nat ((slice x).map g.unop))
        simp only [op_comp, Functor.map_comp] at key
        exact key)
  exact (Presheaf.isSheaf_of_iso_iff e).1 (N.property.1 x)

noncomputable def F1 : Modules.{u, v, w, m} J R ⥤ CartesianFamilies.{u, v, w, m} J R :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ PresheafOfModules.pushforward₀ Arrow.leftFunc R)
    (fun M => prop1 J R M)

noncomputable def G1 : CartesianFamilies.{u, v, w, m} J R ⥤ Modules.{u, v, w, m} J R :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ PresheafOfModules.pushforward₀ diagF (Arrow.leftFunc.op ⋙ R) :
      CartesianFamilies.{u, v, w, m} J R ⥤ PresheafOfModules.{m} R)
    (fun N => prop2 J R N)

noncomputable def phiN (N : CartesianFamilies.{u, v, w, m} J R) :
    N.obj.presheaf ⟶ ((F1 J R).obj ((G1 J R).obj N)).obj.presheaf where
  app a := N.obj.presheaf.map (cArr a.unop).op
  naturality {a b} g := by
    show N.obj.presheaf.map g ≫ N.obj.presheaf.map (cArr b.unop).op =
      N.obj.presheaf.map (cArr a.unop).op ≫ N.obj.presheaf.map (diagF.map g.unop.left).op
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Quiver.Hom.unop_op]
    exact cArr_nat g.unop

noncomputable def f0 (N : CartesianFamilies.{u, v, w, m} J R) :
    N.obj ⟶ ((F1 J R).obj ((G1 J R).obj N)).obj :=
  PresheafOfModules.homMk (phiN J R N) (fun X r m => by
    have h1 := N.obj.map_smul (cArr X.unop).op r m
    refine h1.trans ?_
    congr 1
    have e : (Arrow.leftFunc.map (cArr X.unop)).op = 𝟙 (op X.unop.left) := rfl
    first
    | (simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, e]; rw [R.map_id]; rfl)
    | (simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, e]; erw [R.map_id]; rfl)
    | (simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, e, R.map_id]; rfl)
    | (simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, e, R.map_id,
        RingCat.id_apply]; done)
    | simp [e])

instance f0_isIso (N : CartesianFamilies.{u, v, w, m} J R) : IsIso (f0 J R N) := by
  have hφ : IsIso (phiN J R N) :=
    (NatTrans.isIso_iff_isIso_app _).2 (fun X => N.property.2 _ (cArr_left_isIso _))
  have h : (PresheafOfModules.toPresheaf _).map (f0 J R N) = phiN J R N := by
    ext X x
    rfl
  haveI : IsIso ((PresheafOfModules.toPresheaf _).map (f0 J R N)) := by rw [h]; exact hφ
  exact isIso_of_reflects_iso (f0 J R N) (PresheafOfModules.toPresheaf _)

noncomputable def equivGen : Modules.{u, v, w, m} J R ≌ CartesianFamilies.{u, v, w, m} J R :=
  CategoryTheory.Equivalence.mk (F1 J R : Modules.{u, v, w, m} J R ⥤ CartesianFamilies.{u, v, w, m} J R)
    (G1 J R : CartesianFamilies.{u, v, w, m} J R ⥤ Modules.{u, v, w, m} J R)
    (NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (Iso.refl _)) (fun {M M'} f => by
      apply ObjectProperty.hom_ext
      apply PresheafOfModules.hom_ext
      intro X
      first
      | rfl
      | (simp; done)
      | (simp; rfl)))
    (NatIso.ofComponents (fun N => ObjectProperty.isoMk _ (asIso (f0 J R N))) (fun {N N'} h => by
      apply ObjectProperty.hom_ext
      apply PresheafOfModules.hom_ext
      intro X
      ext x
      first
      | exact (PresheafOfModules.naturality_apply h.hom (cArr X.unop).op x)
      | exact (PresheafOfModules.naturality_apply h.hom (cArr X.unop).op x).symm
      | (dsimp; exact (PresheafOfModules.naturality_apply h.hom (cArr X.unop).op x))
      | (simp [f0, phiN]; exact (PresheafOfModules.naturality_apply h.hom (cArr X.unop).op x))
      | (simp [f0, phiN, PresheafOfModules.naturality_apply]; done))).symm

end equiv

end OMA.P404206

open OMA.P404206 in
theorem OMA.solution : type_of% @OMA.S_mo_404206.main := by
  intros
  exact ⟨equivGen _ _⟩
