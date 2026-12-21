import OMAStatements.S_mo_268135

namespace OMA.P268135

open CategoryTheory TopologicalSpace TopCat AlgebraicGeometry Opposite
open OMA.S_mo_268135

theorem pushforward_stalk_nat {Z W : TopCat} (f : Z ⟶ W) {F G : Z.Presheaf CommRingCat}
    (g : F ⟶ G) (x : Z) :
    (Presheaf.stalkFunctor CommRingCat (f x)).map ((Presheaf.pushforward CommRingCat f).map g) ≫
      G.stalkPushforward CommRingCat f x =
    F.stalkPushforward CommRingCat f x ≫ (Presheaf.stalkFunctor CommRingCat x).map g := by
  refine Presheaf.stalk_hom_ext _ fun U hU => ?_
  first
  | (simp only [Presheaf.stalkFunctor_map_germ_assoc, Presheaf.stalkPushforward_germ,
      Presheaf.stalkPushforward_germ_assoc, Presheaf.stalkFunctor_map_germ]; done)
  | (simp only [Presheaf.stalkFunctor_map_germ_assoc, Presheaf.stalkPushforward_germ,
      Presheaf.stalkPushforward_germ_assoc, Presheaf.stalkFunctor_map_germ]; rfl)
  | (erw [Presheaf.stalkFunctor_map_germ_assoc, Presheaf.stalkPushforward_germ,
      Presheaf.stalkPushforward_germ_assoc, Presheaf.stalkFunctor_map_germ]; done)
  | (erw [Presheaf.stalkFunctor_map_germ_assoc, Presheaf.stalkPushforward_germ,
      Presheaf.stalkPushforward_germ_assoc, Presheaf.stalkFunctor_map_germ]; rfl)

theorem stalkMap_eq (X : Scheme) (S : Set X) (x : TopCat.of S) :
    (inclusionData X S).stalkMap x =
      Presheaf.stalkPullbackHom CommRingCat (subsetToHull X S) (hull X S).presheaf x ≫
      (Presheaf.stalkFunctor CommRingCat x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of S))
          (subspacePresheaf X S)) := by
  first
  | (refine Presheaf.stalk_hom_ext _ fun U hU => ?_
     erw [PresheafedSpace.stalkMap_germ, Presheaf.germ_stalkPullbackHom_assoc,
       Presheaf.stalkFunctor_map_germ]
     rfl)
  | (show (Presheaf.stalkFunctor CommRingCat _).map (inclusionData X S).c ≫
       Presheaf.stalkPushforward _ _ _ x = _
     simp only [inclusionData, Functor.map_comp, Category.assoc, Presheaf.stalkPullbackHom]
     erw [pushforward_stalk_nat]
     done)
  | (show (Presheaf.stalkFunctor CommRingCat _).map (inclusionData X S).c ≫
       Presheaf.stalkPushforward _ _ _ x = _
     simp only [inclusionData, Functor.map_comp, Category.assoc, Presheaf.stalkPullbackHom]
     erw [pushforward_stalk_nat]
     rfl)

instance stalkMap_isIso (X : Scheme) (S : Set X) (x : TopCat.of S) :
    IsIso ((inclusionData X S).stalkMap x) := by
  have h1 := (Presheaf.stalkPullbackIso CommRingCat (subsetToHull X S) (hull X S).presheaf x).isIso_hom
  have h2 := Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat (subspacePresheaf X S)
  rw [stalkMap_eq]
  exact IsIso.comp_isIso' h1 h2

theorem locality (X : Scheme) (S : Set X) : Locality X S where
  localRing x := by
    haveI : IsLocalRing ((hull X S).presheaf.stalk ((inclusionData X S).base x)) :=
      (hull X S).toLocallyRingedSpace.isLocalRing _
    exact (asIso ((inclusionData X S).stalkMap x)).commRingCatIsoToRingEquiv.isLocalRing
  localInclusion x := isLocalHom_of_isIso _

theorem subsetToHull_emb (X : Scheme) (S : Set X) : Topology.IsEmbedding (subsetToHull X S) := by
  refine Topology.IsEmbedding.of_comp (subsetToHull X S).hom.continuous
    (hullIdeal X S).subschemeι.continuous ?_
  exact Topology.IsEmbedding.subtypeVal

theorem subsetToHull_surj (X : Scheme) (S : Set X) (hS : IsClosed S) :
    Function.Surjective (subsetToHull X S) := by
  intro y
  have h2 : y.1 ∈ ((hullIdeal X S).support : Set X) := y.2
  unfold hullIdeal at h2
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  have hy : y.1 ∈ S := by
    have h3 : y.1 ∈ closure S := h2
    rwa [hS.closure_eq] at h3
  exact ⟨⟨y.1, hy⟩, rfl⟩

theorem incl_iso (X : Scheme) (S : Set X) (hS : IsClosed S) :
    IsIso (locality X S).inclusion := by
  have hsurj := subsetToHull_surj X S hS
  have hopen : Topology.IsOpenEmbedding (locality X S).inclusion.base :=
    (subsetToHull_emb X S).isOpenEmbedding_of_surjective hsurj
  haveI : ∀ x, IsIso ((locality X S).inclusion.stalkMap x) := fun x => stalkMap_isIso X S x
  haveI := LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ hopen
  haveI : Epi (locality X S).inclusion.base := ConcreteCategory.epi_of_surjective _ hsurj
  exact LocallyRingedSpace.IsOpenImmersion.to_iso _

end OMA.P268135

open OMA.P268135 in
theorem OMA.solution : type_of% @OMA.S_mo_268135.main := by
  refine ⟨locality, fun X S hS => incl_iso X S hS, fun B X Y p q S T hS hT => ?_⟩
  haveI := incl_iso X S hS
  haveI := incl_iso Y T hT
  let eS : (locality X S).over p ≅
      (CategoryTheory.Over.post AlgebraicGeometry.Scheme.forgetToLocallyRingedSpace).obj
        (OMA.S_mo_268135.hullOver p S) :=
    CategoryTheory.Over.isoMk (@CategoryTheory.asIso _ _ _ _ (locality X S).inclusion (incl_iso X S hS)) (by rfl)
  let eT : (locality Y T).over q ≅
      (CategoryTheory.Over.post AlgebraicGeometry.Scheme.forgetToLocallyRingedSpace).obj
        (OMA.S_mo_268135.hullOver q T) :=
    CategoryTheory.Over.isoMk (@CategoryTheory.asIso _ _ _ _ (locality Y T).inclusion (incl_iso Y T hT)) (by rfl)
  exact ⟨(eS.homCongr eT).trans
    (CategoryTheory.Functor.FullyFaithful.over (X := B)
      (F := AlgebraicGeometry.Scheme.forgetToLocallyRingedSpace)
      AlgebraicGeometry.Scheme.fullyFaithfulForgetToLocallyRingedSpace).homEquiv.symm⟩
