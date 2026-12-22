import OMAStatements.S_mo_261706

namespace D248TW

open CategoryTheory CategoryTheory.Limits OMA.S_mo_261706

universe u v w u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

theorem gen {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃} {C₄ : Type u₄}
    [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃] [Category.{v₄} C₄]
    (J : Type w) [HasColimitsOfShape (Discrete J) C₁] [HasColimitsOfShape (Discrete J) C₂]
    (Rf : C₁ ⥤ C₂) (RfU : C₃ ⥤ C₄) (uY : C₂ ⥤ C₄) (uX : C₁ ⥤ C₃)
    [uY.ReflectsIsomorphisms] [PreservesColimitsOfShape (Discrete J) uY]
    [PreservesColimitsOfShape (Discrete J) uX] [PreservesColimitsOfShape (Discrete J) RfU]
    (e : Rf ⋙ uY ≅ uX ⋙ RfU) :
    ReflectsColimitsOfShape (Discrete J) uY ∧
      PreservesColimitsOfShape (Discrete J) Rf ∧
      ∀ (F : J → C₁),
        IsIso (Sigma.desc (fun i => Rf.map (Sigma.ι F i)) :
          (∐ fun i => Rf.obj (F i)) ⟶ Rf.obj (∐ F)) := by
  haveI h1 : ReflectsColimitsOfShape (Discrete J) uY :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  haveI : PreservesColimitsOfShape (Discrete J) (Rf ⋙ uY) :=
    preservesColimitsOfShape_of_natIso e.symm
  haveI h2 : PreservesColimitsOfShape (Discrete J) Rf :=
    preservesColimitsOfShape_of_reflects_of_preserves Rf uY
  refine ⟨h1, h2, fun F => ?_⟩
  exact (inferInstance : IsIso (sigmaComparison Rf F))

theorem rs_reflects {R A : Type u} [Ring R] [Ring A] (f : R →+* A) :
    (ModuleCat.restrictScalars.{u} f).ReflectsIsomorphisms := by
  constructor
  intro M N g hg
  haveI : IsIso ((forget (ModuleCat.{u} A)).map g) :=
    (inferInstance : IsIso ((forget (ModuleCat.{u} R)).map ((ModuleCat.restrictScalars.{u} f).map g)))
  exact isIso_of_reflects_iso g (forget (ModuleCat.{u} A))

theorem rs_pres {R A : Type u} [Ring R] [Ring A] (f : R →+* A) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (ModuleCat.restrictScalars.{u} f) := by
  constructor
  intro F
  infer_instance

section Twisted

variable {U R : Type u} [CommRing R] {α : CechCocycle2 U R}

theorem hext {M N : CocycleTwistedMod U R α} (f g : M ⟶ N)
    (h : ∀ x, CocycleTwistedModHom.app f x = CocycleTwistedModHom.app g x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

variable {I : Type u}

/-- The fiberwise coproduct. -/
noncomputable def cobj (F : Discrete I ⥤ CocycleTwistedMod U R α) : CocycleTwistedMod U R α where
  fiber x := ∐ fun i : I => (F.obj ⟨i⟩).fiber x
  trans x y := Sigma.mapIso fun i => (F.obj ⟨i⟩).trans x y
  trans_refl x := by
    apply Iso.ext
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_mapIso_hom, (F.obj ⟨i⟩).trans_refl x]
    simp
  trans_cocycle x y z := by
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc, Sigma.ι_mapIso_hom, Category.assoc, Sigma.ι_mapIso_hom,
      ← Category.assoc, (F.obj ⟨i⟩).trans_cocycle x y z, Linear.comp_smul, Sigma.ι_mapIso_hom,
      Linear.smul_comp]

/-- The coproduct cocone. -/
noncomputable def ccone (F : Discrete I ⥤ CocycleTwistedMod U R α) : Cocone F where
  pt := cobj F
  ι := Discrete.natTrans fun j =>
    ({ app := fun x => Sigma.ι (fun i : I => (F.obj ⟨i⟩).fiber x) j.as
       comm := fun x y => Sigma.ι_mapIso_hom _ _ } : CocycleTwistedModHom (F.obj j) (cobj F))

/-- The coproduct cocone is a colimit. -/
noncomputable def ccolim (F : Discrete I ⥤ CocycleTwistedMod U R α) : IsColimit (ccone F) where
  desc s := ({ app := fun x => Sigma.desc fun i => CocycleTwistedModHom.app (s.ι.app ⟨i⟩) x
               comm := fun x y => by
                 apply Sigma.hom_ext
                 intro i
                 simp only [cobj, Category.assoc, Sigma.ι_mapIso_hom_assoc, Sigma.ι_desc,
                   Sigma.ι_desc_assoc]
                 exact (s.ι.app ⟨i⟩).comm x y } : CocycleTwistedModHom (cobj F) s.pt)
  fac s j := hext _ _ (fun x => Sigma.ι_desc _ _)
  uniq s m hm := hext _ _ (fun x => Sigma.hom_ext _ _ (fun i => by
    show Sigma.ι (fun i : I => (F.obj ⟨i⟩).fiber x) i ≫ CocycleTwistedModHom.app m x =
      Sigma.ι (fun i : I => (F.obj ⟨i⟩).fiber x) i ≫
        Sigma.desc (fun i => CocycleTwistedModHom.app (s.ι.app ⟨i⟩) x)
    rw [Sigma.ι_desc]
    exact congrArg (fun g => CocycleTwistedModHom.app g x) (hm ⟨i⟩)))

theorem hasCol : HasColimitsOfShape (Discrete I) (CocycleTwistedMod U R α) :=
  ⟨fun F => HasColimit.mk ⟨ccone F, ccolim F⟩⟩

theorem ue_reflects : (untwistEval U R α).ReflectsIsomorphisms := by
  constructor
  intro M N f hf
  let g : ∀ x, N.fiber x ⟶ M.fiber x := fun x => inv ((untwistEval U R α).map f) x
  have h1 : ∀ x, CocycleTwistedModHom.app f x ≫ g x = 𝟙 _ :=
    fun x => congrFun (IsIso.hom_inv_id ((untwistEval U R α).map f)) x
  have h2 : ∀ x, g x ≫ CocycleTwistedModHom.app f x = 𝟙 _ :=
    fun x => congrFun (IsIso.inv_hom_id ((untwistEval U R α).map f)) x
  have hc : ∀ x y, g x ≫ (M.trans x y).hom = (N.trans x y).hom ≫ g y := by
    intro x y
    have e1 : g x ≫ (M.trans x y).hom =
        g x ≫ ((M.trans x y).hom ≫ (CocycleTwistedModHom.app f y ≫ g y)) := by
      rw [h1 y, Category.comp_id]
    have e2 : g x ≫ ((M.trans x y).hom ≫ (CocycleTwistedModHom.app f y ≫ g y)) =
        g x ≫ ((CocycleTwistedModHom.app f x ≫ (N.trans x y).hom) ≫ g y) := by
      rw [← Category.assoc (M.trans x y).hom, ← f.comm x y]
    have e3 : g x ≫ ((CocycleTwistedModHom.app f x ≫ (N.trans x y).hom) ≫ g y) =
        (N.trans x y).hom ≫ g y := by
      rw [← Category.assoc, ← Category.assoc, h2 x, Category.id_comp]
    exact e1.trans (e2.trans e3)
  let gi : N ⟶ M := ({ app := g, comm := hc } : CocycleTwistedModHom N M)
  exact ⟨⟨gi, hext _ _ h1, hext _ _ h2⟩⟩

theorem ue_pres : PreservesColimitsOfShape (Discrete I) (untwistEval U R α) := by
  constructor
  intro F
  apply preservesColimit_of_preserves_colimit_cocone (ccolim F)
  exact
    { desc := fun s x => Sigma.desc fun i => s.ι.app ⟨i⟩ x
      fac := fun s j => funext fun x => by
        show Sigma.ι (fun i : I => (F.obj ⟨i⟩).fiber x) j.as ≫
          Sigma.desc (fun i => s.ι.app ⟨i⟩ x) = s.ι.app j x
        exact Sigma.ι_desc _ _
      uniq := fun s m hm => funext fun x => Sigma.hom_ext _ _ fun i =>
        (congrFun (hm ⟨i⟩) x).trans (Sigma.ι_desc (fun i => s.ι.app ⟨i⟩ x) i).symm }

end Twisted

section Cover

variable {U : Type u} {S : Type u} [CommRing S] {I : Type u}

/-- The pointwise coproduct cocone in a product of module categories. -/
noncomputable def pcone (F : Discrete I ⥤ (U → ModuleCat.{u} S)) : Cocone F where
  pt := fun x => ∐ fun i : I => F.obj ⟨i⟩ x
  ι := Discrete.natTrans fun j =>
    ((fun x => Sigma.ι (fun i : I => F.obj ⟨i⟩ x) j.as) : F.obj j ⟶ fun x => ∐ fun i : I => F.obj ⟨i⟩ x)

/-- The pointwise coproduct cocone is a colimit. -/
noncomputable def pcolim (F : Discrete I ⥤ (U → ModuleCat.{u} S)) : IsColimit (pcone F) where
  desc s := fun x => Sigma.desc fun i => s.ι.app ⟨i⟩ x
  fac s j := funext fun x => by
    show Sigma.ι (fun i : I => F.obj ⟨i⟩ x) j.as ≫ Sigma.desc (fun i => s.ι.app ⟨i⟩ x) =
      s.ι.app j x
    exact Sigma.ι_desc _ _
  uniq s m hm := funext fun x => Sigma.hom_ext _ _ fun i =>
    (congrFun (hm ⟨i⟩) x).trans (Sigma.ι_desc (fun i => s.ι.app ⟨i⟩ x) i).symm

theorem cover_pres {R : Type u} [CommRing R] (ρ : R →+* S) :
    PreservesColimitsOfShape (Discrete I) (untwistedCoverPushforward U ρ) := by
  constructor
  intro F
  apply preservesColimit_of_preserves_colimit_cocone (pcolim F)
  have H : ∀ x, IsColimit ((ModuleCat.restrictScalars.{u} ρ).mapCocone
      (Cofan.mk (∐ fun i : I => F.obj ⟨i⟩ x) (Sigma.ι fun i : I => F.obj ⟨i⟩ x))) := fun x => by
    haveI : PreservesColimit (Discrete.functor fun i : I => F.obj ⟨i⟩ x)
        (ModuleCat.restrictScalars.{u} ρ) := ModuleCat.preservesColimit_restrictScalars ρ _
    exact isColimitOfPreserves _ (coproductIsCoproduct _)
  let cc : ∀ (s : Cocone (F ⋙ untwistedCoverPushforward U ρ)) (x : U),
      Cocone (Discrete.functor (fun i : I => F.obj ⟨i⟩ x) ⋙ ModuleCat.restrictScalars.{u} ρ) :=
    fun s x => { pt := s.pt x, ι := Discrete.natTrans fun j => s.ι.app j x }
  exact
    { desc := fun s x => (H x).desc (cc s x)
      fac := fun s j => funext fun x => (H x).fac (cc s x) j
      uniq := fun s m hm => funext fun x => (H x).uniq (cc s x) (m x) (fun j => congrFun (hm j) x) }

end Cover

end D248TW

open D248TW in
theorem OMA.solution : type_of% @OMA.S_mo_261706.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro DXα DYβ DXU DU _ _ _ _ I _ _ Rf RfU uY uX _ _ _ _ he
    exact D248TW.gen I Rf RfU uY uX he.some
  · intro R S A B _ _ _ _ φ ηR ηS ψ I h
    haveI := D248TW.rs_pres ψ I
    exact ⟨D248TW.rs_reflects ηR, D248TW.rs_pres ηR I,
      ⟨(ModuleCat.restrictScalarsComp' ηR ψ (ψ.comp ηR) rfl).symm ≪≫
        ModuleCat.restrictScalarsComp' φ ηS (ψ.comp ηR) h⟩, this⟩
  · intro U R S _ _ ρ α I
    haveI : HasColimitsOfShape (Discrete I) (OMA.S_mo_261706.CocycleTwistedMod U R α) :=
      D248TW.hasCol
    haveI : HasColimitsOfShape (Discrete I)
        (OMA.S_mo_261706.CocycleTwistedMod U S (α.map ρ)) := D248TW.hasCol
    haveI : (OMA.S_mo_261706.untwistEval U R α).ReflectsIsomorphisms := D248TW.ue_reflects
    haveI : PreservesColimitsOfShape (Discrete I) (OMA.S_mo_261706.untwistEval U R α) :=
      D248TW.ue_pres
    haveI : PreservesColimitsOfShape (Discrete I)
        (OMA.S_mo_261706.untwistEval U S (α.map ρ)) := D248TW.ue_pres
    haveI : PreservesColimitsOfShape (Discrete I)
        (OMA.S_mo_261706.untwistedCoverPushforward U ρ) := D248TW.cover_pres ρ
    have e : OMA.S_mo_261706.twistedPushforward ρ α ⋙ OMA.S_mo_261706.untwistEval U R α ≅
        OMA.S_mo_261706.untwistEval U S (α.map ρ) ⋙
          OMA.S_mo_261706.untwistedCoverPushforward U ρ := Iso.refl _
    obtain ⟨-, hP, -⟩ := D248TW.gen I (OMA.S_mo_261706.twistedPushforward ρ α)
      (OMA.S_mo_261706.untwistedCoverPushforward U ρ) (OMA.S_mo_261706.untwistEval U R α)
      (OMA.S_mo_261706.untwistEval U S (α.map ρ)) e
    exact ⟨inferInstance, ⟨inferInstance⟩, inferInstance, ⟨e⟩, hP⟩
