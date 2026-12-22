import OMAStatements.S_mo_36450

/-! Own proof of mo-36450 (lane D244). -/
namespace OMA.S_mo_36450
namespace P244

open CategoryTheory MonoidalCategory Representation
open scoped MonoidAlgebra

noncomputable section

/-! ## The coinvariant relation for induced modules -/

theorem mk_rel {k G H : Type} [CommRing k] [Group G] [Group H] (φ : G →* H)
    {A : Type} [AddCommGroup A] [Module k A] (ρ : Representation k G A)
    (h : H) (g : G) (x : A) :
    IndV.mk φ ρ (φ g * h) (ρ g x) = IndV.mk φ ρ h x := by
  have := Coinvariants.mk_self_apply (tprod ((leftRegular k H).comp φ) ρ) g
    (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] x)
  simpa [tprod_apply, ofMulAction_single] using this

/-! ## The projection-formula isomorphism -/

variable {k G H : Type} [CommRing k] [Group G] [Group H] (φ : G →* H) (U : Rep k H)
  (W : Rep k G)

def fwdE : TensorProduct k k[H] W →ₗ[k] (U →ₗ[k] IndV φ (Rep.res φ U ⊗ W).ρ) :=
  TensorProduct.lift ((Finsupp.lift (W →ₗ[k] U →ₗ[k] IndV φ (Rep.res φ U ⊗ W).ρ) k H
    (fun h => (((TensorProduct.mk k U W).compr₂
      (IndV.mk φ (Rep.res φ U ⊗ W).ρ h)) ∘ₗ U.ρ h).flip)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

theorem fwdE_single (h : H) (w : W) (u : U) :
    fwdE φ U W (MonoidAlgebra.single h 1 ⊗ₜ[k] w) u =
      IndV.mk φ (Rep.res φ U ⊗ W).ρ h (U.ρ h u ⊗ₜ[k] w) := by
  simp [fwdE]

def fwdF : IndV φ W.ρ →ₗ[k] (U →ₗ[k] IndV φ (Rep.res φ U ⊗ W).ρ) :=
  Coinvariants.lift _ (fwdE φ U W) (fun g => by
    ext h w u
    simp only [LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.curry_apply,
      TensorProduct.curry_apply, LinearMap.coe_restrictScalars, MonoidAlgebra.lsingle_apply]
    rw [tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply]
    rw [show (leftRegular k H) (φ g) (MonoidAlgebra.single h 1) =
      MonoidAlgebra.single (φ g * h) 1 by simp [ofMulAction_single]]
    rw [fwdE_single, fwdE_single]
    have h1 : U.ρ (φ g * h) u = (Rep.res φ U).ρ g (U.ρ h u) := by
      simp [map_mul]
    rw [h1]
    have := mk_rel φ (Rep.res φ U ⊗ W).ρ h g (U.ρ h u ⊗ₜ[k] w)
    simpa [Rep.tensor_ρ, tprod_apply] using this)

def fwd : TensorProduct k U (IndV φ W.ρ) →ₗ[k] IndV φ (Rep.res φ U ⊗ W).ρ :=
  TensorProduct.lift (fwdF φ U W).flip

theorem fwd_tmul (u : U) (h : H) (w : W) :
    fwd φ U W (u ⊗ₜ[k] IndV.mk φ W.ρ h w) = IndV.mk φ (Rep.res φ U ⊗ W).ρ h (U.ρ h u ⊗ₜ[k] w) := by
  rw [fwd, TensorProduct.lift.tmul, LinearMap.flip_apply]
  exact fwdE_single φ U W h w u

def bwdE : TensorProduct k k[H] (TensorProduct k U W) →ₗ[k] TensorProduct k U (IndV φ W.ρ) :=
  TensorProduct.lift ((Finsupp.lift (TensorProduct k U W →ₗ[k] TensorProduct k U (IndV φ W.ρ))
    k H (fun h => TensorProduct.map (U.ρ h⁻¹) (IndV.mk φ W.ρ h))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

theorem bwdE_single (h : H) (u : U) (w : W) :
    bwdE φ U W (MonoidAlgebra.single h 1 ⊗ₜ[k] (u ⊗ₜ[k] w)) =
      U.ρ h⁻¹ u ⊗ₜ[k] IndV.mk φ W.ρ h w := by
  simp [bwdE]

def bwd : IndV φ (Rep.res φ U ⊗ W).ρ →ₗ[k] TensorProduct k U (IndV φ W.ρ) :=
  Coinvariants.lift _ (bwdE φ U W) (fun g => by
    apply TensorProduct.ext'
    intro a x
    induction x using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | tmul u w =>
      induction a using MonoidAlgebra.induction_on with
      | of h =>
        rw [LinearMap.comp_apply, tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply,
          MonoidAlgebra.of_apply]
        rw [show (leftRegular k H) (φ g) (MonoidAlgebra.single h 1) =
          MonoidAlgebra.single (φ g * h) 1 by simp [ofMulAction_single]]
        rw [Rep.tensor_ρ, tprod_apply, TensorProduct.map_tmul, bwdE_single, bwdE_single]
        have h1 : U.ρ (φ g * h)⁻¹ ((Rep.res φ U).ρ g u) = U.ρ h⁻¹ u := by
          simp [mul_inv_rev, map_mul]
        rw [h1, mk_rel]
      | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]
      | smul c a ha => rw [← TensorProduct.smul_tmul', map_smul, map_smul, ha])

theorem bwd_mk (h : H) (u : U) (w : W) :
    bwd φ U W (IndV.mk φ (Rep.res φ U ⊗ W).ρ h (u ⊗ₜ[k] w)) =
      U.ρ h⁻¹ u ⊗ₜ[k] IndV.mk φ W.ρ h w :=
  bwdE_single φ U W h u w

theorem indV_ext {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {ρ : Representation k G A} {f g : IndV φ ρ →ₗ[k] B}
    (hfg : ∀ (h : H) (a : A), f (IndV.mk φ ρ h a) = g (IndV.mk φ ρ h a)) : f = g :=
  IndV.hom_ext φ ρ (fun h => LinearMap.ext (hfg h))

theorem tens_ext {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {ρ : Representation k G A} {f g : TensorProduct k U (IndV φ ρ) →ₗ[k] B}
    (hfg : ∀ (u : U) (h : H) (a : A), f (u ⊗ₜ[k] IndV.mk φ ρ h a) = g (u ⊗ₜ[k] IndV.mk φ ρ h a)) :
    f = g := by
  apply TensorProduct.ext'
  intro u y
  have := indV_ext φ (f := f ∘ₗ TensorProduct.mk k _ _ u) (g := g ∘ₗ TensorProduct.mk k _ _ u)
    (fun h a => hfg u h a)
  exact LinearMap.congr_fun this y

theorem indV2_ext {B : Type} [AddCommGroup B] [Module k B]
    {f g : IndV φ (Rep.res φ U ⊗ W).ρ →ₗ[k] B}
    (hfg : ∀ (h : H) (u : U) (w : W),
      f (IndV.mk φ (Rep.res φ U ⊗ W).ρ h (u ⊗ₜ[k] w)) =
        g (IndV.mk φ (Rep.res φ U ⊗ W).ρ h (u ⊗ₜ[k] w))) : f = g := by
  apply indV_ext φ
  intro h a
  have this : f ∘ₗ IndV.mk φ (Rep.res φ U ⊗ W).ρ h = g ∘ₗ IndV.mk φ (Rep.res φ U ⊗ W).ρ h :=
    TensorProduct.ext' (fun u w => hfg h u w)
  exact LinearMap.congr_fun this a

theorem rho_inv_left (h : H) (u : U) : U.ρ h (U.ρ h⁻¹ u) = u := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem rho_inv_right (h : H) (u : U) : U.ρ h⁻¹ (U.ρ h u) = u := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem fwd_bwd : fwd φ U W ∘ₗ bwd φ U W = LinearMap.id := by
  apply indV2_ext φ U W
  intro h u w
  rw [LinearMap.comp_apply, bwd_mk, fwd_tmul, rho_inv_left, LinearMap.id_apply]

theorem bwd_fwd : bwd φ U W ∘ₗ fwd φ U W = LinearMap.id := by
  apply tens_ext φ U
  intro u h w
  rw [LinearMap.comp_apply, fwd_tmul, bwd_mk, rho_inv_right, LinearMap.id_apply]

def projIso : (U ⊗ Rep.ind φ W) ≅ Rep.ind φ (Rep.res φ U ⊗ W) :=
  Rep.mkIso (Representation.Equiv.mk
    (LinearEquiv.ofLinear (fwd φ U W) (bwd φ U W) (fwd_bwd φ U W) (bwd_fwd φ U W))
    (fun g => by
      apply tens_ext φ U
      intro u h w
      have e1 : (U ⊗ Rep.ind φ W).ρ g (u ⊗ₜ[k] IndV.mk φ W.ρ h w) =
          U.ρ g u ⊗ₜ[k] IndV.mk φ W.ρ (h * g⁻¹) w := by
        rw [Rep.tensor_ρ, tprod_apply, TensorProduct.map_tmul]
        congr 1
        exact ind_mk φ W.ρ g h w
      have e2 : (Rep.ind φ (Rep.res φ U ⊗ W)).ρ g
          (IndV.mk φ (Rep.res φ U ⊗ W).ρ h (U.ρ h u ⊗ₜ[k] w)) =
          IndV.mk φ (Rep.res φ U ⊗ W).ρ (h * g⁻¹) (U.ρ h u ⊗ₜ[k] w) :=
        ind_mk φ _ g h _
      have e3 : U.ρ (h * g⁻¹) (U.ρ g u) = U.ρ h u := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofLinear_apply]
      refine (congrArg (fwd φ U W) e1).trans ?_
      rw [fwd_tmul, e3]
      exact e2.symm.trans (congrArg ((Rep.ind φ (Rep.res φ U ⊗ W)).ρ g)
        (fwd_tmul φ U W u h w).symm)))

theorem projIso_apply (u : U) (h : H) (w : W) :
    (projIso φ U W).hom.hom (u ⊗ₜ[k] IndV.mk φ W.ρ h w) =
      IndV.mk φ (Rep.res φ U ⊗ W).ρ h (U.ρ h u ⊗ₜ[k] w) :=
  fwd_tmul φ U W u h w

/-! ## Part 3 -/

theorem part3 {k H : Type} [CommRing k] [Group H] (S : Subgroup H) [Fintype (H ⧸ S)]
    (s : H ⧸ S → H) (hs : ∀ q : H ⧸ S, QuotientGroup.mk (s q) = q)
    (U W : Rep k H) (u : W) (hu : u ∈ (Rep.res S.subtype W).ρ.invariants)
    (v : U) (hv : v ∈ U.ρ.invariants) :
    (TensorProduct.tmul k (∑ q : H ⧸ S, W.ρ (s q) u) v =
      ∑ q : H ⧸ S, (W ⊗ U).ρ (s q) (TensorProduct.tmul k u v)) ∧
    (∑ q : H ⧸ S, (W ⊗ U).ρ (s q) (TensorProduct.tmul k u v)) ∈ (W ⊗ U).ρ.invariants := by
  have hv' : ∀ g : H, U.ρ g v = v := fun g => hv g
  have hu' : ∀ t : S, W.ρ t u = u := fun t => hu t
  have e1 : ∀ q : H ⧸ S, (W ⊗ U).ρ (s q) (TensorProduct.tmul k u v) =
      TensorProduct.tmul k (W.ρ (s q) u) v := by
    intro q
    rw [Rep.tensor_ρ, tprod_apply, TensorProduct.map_tmul, hv']
  refine ⟨?_, ?_⟩
  · rw [TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl (fun q _ => (e1 q).symm)
  · intro g
    rw [map_sum]
    have key : ∀ q : H ⧸ S, W.ρ g (W.ρ (s q) u) = W.ρ (s (g • q)) u := by
      intro q
      have hq : (QuotientGroup.mk (g * s q) : H ⧸ S) = QuotientGroup.mk (s (g • q)) := by
        calc (QuotientGroup.mk (g * s q) : H ⧸ S) = g • (QuotientGroup.mk (s q) : H ⧸ S) :=
              (MulAction.Quotient.smul_mk S g (s q)).symm
          _ = g • q := by rw [hs]
          _ = QuotientGroup.mk (s (g • q)) := (hs _).symm
      obtain ⟨t, ht⟩ : ∃ t : S, s (g • q) * t = g * s q := by
        rw [QuotientGroup.eq] at hq
        exact ⟨⟨(s (g • q))⁻¹ * (g * s q), by simpa [mul_inv_rev] using S.inv_mem hq⟩,
          by simp⟩
      rw [← Module.End.mul_apply, ← map_mul, ← ht, map_mul, Module.End.mul_apply]
      congr 1
      exact hu' t
    have e2 : ∀ q : H ⧸ S, (W ⊗ U).ρ g ((W ⊗ U).ρ (s q) (TensorProduct.tmul k u v)) =
        (W ⊗ U).ρ (s (g • q)) (TensorProduct.tmul k u v) := by
      intro q
      rw [e1, e1, Rep.tensor_ρ, tprod_apply, TensorProduct.map_tmul, hv', key]
    simp only [e2]
    exact Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun q => rfl)

/-! ## Part 2 -/

theorem counit_mk {k G H : Type} [CommRing k] [Group G] [Group H] (φ : G →* H) (M : Rep k H)
    (h : H) (m : M) :
    ((Rep.indResAdjunction k φ).counit.app M).hom (IndV.mk φ (Rep.res φ M).ρ h m) =
      M.ρ h⁻¹ m := by
  simp [Rep.indResAdjunction, Rep.indResHomEquiv]

theorem tr_eq {k H : Type} [CommRing k] [Group H] (S : Subgroup H) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)] (M : Rep k H) :
    (Rep.indCoindIso (Rep.res S.subtype M)).hom ≫ (Rep.coindResAdjunction k S).counit.app M =
      (Rep.indResAdjunction k S.subtype).counit.app M := by
  change (Rep.indCoindIso _).hom ≫ ((Rep.indCoindIso _).inv ≫ _) = _
  rw [Iso.hom_inv_id_assoc]

theorem tr_mk {k H : Type} [CommRing k] [Group H] (S : Subgroup H) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)] (M : Rep k H) (h : H) (m : M) :
    ((Rep.indCoindIso (Rep.res S.subtype M)).hom ≫
      (Rep.coindResAdjunction k S).counit.app M).hom
        (IndV.mk S.subtype (Rep.res S.subtype M).ρ h m) = M.ρ h⁻¹ m := by
  rw [tr_eq]
  exact counit_mk S.subtype M h m

theorem part2 {k H : Type} [CommRing k] [Group H] (S : Subgroup H) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)] (U W : Rep k H) :
    U ◁ ((Rep.indCoindIso (Rep.res S.subtype W)).hom ≫ (Rep.coindResAdjunction k S).counit.app W) =
      (projIso S.subtype U (Rep.res S.subtype W)).hom ≫
        ((Rep.indCoindIso (Rep.res S.subtype (U ⊗ W))).hom ≫
          (Rep.coindResAdjunction k S).counit.app (U ⊗ W)) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply tens_ext S.subtype U
  intro u h w
  have l1 : ((U ◁ ((Rep.indCoindIso (Rep.res S.subtype W)).hom ≫
      (Rep.coindResAdjunction k S).counit.app W)).hom.toLinearMap)
        (u ⊗ₜ[k] IndV.mk S.subtype (Rep.res S.subtype W).ρ h w) =
      u ⊗ₜ[k] W.ρ h⁻¹ w := by
    rw [Rep.hom_whiskerLeft]
    exact congrArg (fun y => u ⊗ₜ[k] y) (tr_mk S W h w)
  have l3 := projIso_apply S.subtype U (Rep.res S.subtype W) u h w
  have l4 := tr_mk S (U ⊗ W) h (U.ρ h u ⊗ₜ[k] w)
  have l5 : (U ⊗ W).ρ h⁻¹ (U.ρ h u ⊗ₜ[k] w) = u ⊗ₜ[k] W.ρ h⁻¹ w := by
    rw [Rep.tensor_ρ, tprod_apply, TensorProduct.map_tmul, rho_inv_right]
  rw [l1]
  change _ = ((Rep.indCoindIso (Rep.res S.subtype (U ⊗ W))).hom ≫
    (Rep.coindResAdjunction k S).counit.app (U ⊗ W)).hom
      ((projIso S.subtype U (Rep.res S.subtype W)).hom.hom
        (u ⊗ₜ[k] IndV.mk S.subtype (Rep.res S.subtype W).ρ h w))
  rw [l3]
  exact (l4.trans l5).symm

theorem mainP : type_of% @OMA.S_mo_36450.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k G H _ _ _ φ U W
    exact ⟨projIso φ U W, fun u h w => projIso_apply φ U W u h w⟩
  · intro k H _ _ S _ _ U W
    dsimp only
    exact ⟨projIso S.subtype U (Rep.res S.subtype W), part2 S U W, fun n =>
      (congrArg (groupCohomology.functor k H n).map (part2 S U W)).trans
        (Functor.map_comp _ _ _)⟩
  · intro k H _ _ S _ s hs U W u hu v hv
    exact part3 S s hs U W u hu v hv

end

end P244
end OMA.S_mo_36450

theorem OMA.solution : type_of% @OMA.S_mo_36450.main := OMA.S_mo_36450.P244.mainP
