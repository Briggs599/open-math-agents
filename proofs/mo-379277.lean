import OMAStatements.S_mo_379277

/-! Own proof of mo-379277 (lane D188).
(1) Fully faithful + essentially surjective is equivalent to bijections on `π₀` and on each
automorphism group: `π₀`-injectivity gives a morphism `h : X ⟶ Y`, and any `g : F X ⟶ F Y` is
`F (a ≫ h)` for the automorphism `a` lifting `g ≫ (F h)⁻¹`.
(2) A bundle isomorphism `φ : f* EG ≅ f′* EG` is left multiplication by `η x = φ_x(1)`, which is
a natural transformation mapping to `φ`; every bundle is isomorphic to the pullback of the
classifying functor obtained from chosen points of its fibers.
(3) For connected `M`, `φ ↦ φ_{x₀}(1)` is injective (conjugate along paths from `x₀`) and every
centralizing element `c` is hit by `η y = f(p_y) c f(p_y)⁻¹`. -/

namespace OMA.S_mo_379277.Proof
open OMA.S_mo_379277

/-! ## Groupoid and group lemmas -/

theorem gpd_inv_unique (C : Groupoid) {X Y : C.Obj} (a : C.Hom X Y) (b : C.Hom Y X)
    (h : C.comp a b = C.id X) : b = C.inv a := by
  have e1 : C.comp (C.inv a) (C.comp a b) = C.comp (C.inv a) (C.id X) := by rw [h]
  rw [← C.comp_assoc, C.inv_comp, C.id_comp, C.comp_id] at e1
  exact e1

theorem functor_inv {C : Groupoid} {D : Groupoid} (F : GrpoidFunctor C D) {X Y : C.Obj}
    (f : C.Hom X Y) : F.map (C.inv f) = D.inv (F.map f) := by
  apply gpd_inv_unique
  rw [← F.map_comp, C.comp_inv, F.map_id]

theorem gpd_cancel_right (C : Groupoid) {X Y Z : C.Obj} (a b : C.Hom X Y) (h : C.Hom Y Z)
    (e : C.comp a h = C.comp b h) : a = b := by
  have e1 : C.comp (C.comp a h) (C.inv h) = C.comp (C.comp b h) (C.inv h) := by rw [e]
  rw [C.comp_assoc, C.comp_inv, C.comp_id, C.comp_assoc, C.comp_inv, C.comp_id] at e1
  exact e1

/-- Transport of a proposition along the quotient `π₀`. -/
theorem pi0_rel {C : Groupoid} {X Y : C.Obj}
    (h : Quot.mk (IsoRel C) X = Quot.mk (IsoRel C) Y) : Nonempty (C.Hom X Y) := by
  let P : Pi0 C → Prop := Quot.lift (fun Z => Nonempty (C.Hom X Z)) (by
    intro a b ⟨g⟩
    apply propext
    constructor
    · intro ⟨k⟩; exact ⟨C.comp k g⟩
    · intro ⟨k⟩; exact ⟨C.comp k (C.inv g)⟩)
  have hX : P (Quot.mk (IsoRel C) X) := ⟨C.id X⟩
  rw [h] at hX
  exact hX

theorem part1 (C : Groupoid.{u}) (D : Groupoid.{v}) (F : GrpoidFunctor C D) :
    IsEquivFunctor F ↔
      (Bijective (pi0Map F) ∧ ∀ X : C.Obj, Bijective (fun (α : C.Hom X X) => F.map α)) := by
  constructor
  · intro ⟨hff, hes⟩
    refine ⟨⟨?_, ?_⟩, fun X => ⟨?_, ?_⟩⟩
    · intro q1 q2
      induction q1 using Quot.ind with
      | mk X =>
      induction q2 using Quot.ind with
      | mk Y =>
      intro h
      obtain ⟨g⟩ := pi0_rel (C := D) h
      obtain ⟨f, _, _⟩ := hff X Y g
      exact Quot.sound ⟨f⟩
    · intro q
      induction q using Quot.ind with
      | mk Y =>
      obtain ⟨X, ⟨g⟩⟩ := hes Y
      exact ⟨Quot.mk _ X, Quot.sound ⟨g⟩⟩
    · intro a b h
      obtain ⟨f, _, hu⟩ := hff X X (F.map a)
      exact (hu a rfl).trans (hu b h.symm).symm
    · intro g
      obtain ⟨f, hf, _⟩ := hff X X g
      exact ⟨f, hf⟩
  · intro ⟨⟨hinj, hsurj⟩, haut⟩
    refine ⟨fun X Y g => ?_, fun Y => ?_⟩
    · have hq : pi0Map F (Quot.mk _ X) = pi0Map F (Quot.mk _ Y) := Quot.sound ⟨g⟩
      obtain ⟨h⟩ := pi0_rel (hinj _ _ hq)
      obtain ⟨a, ha⟩ := (haut X).2 (D.comp g (D.inv (F.map h)))
      refine ⟨C.comp a h, ?_, ?_⟩
      · show F.map (C.comp a h) = g
        rw [F.map_comp]
        have ha' : F.map a = D.comp g (D.inv (F.map h)) := ha
        rw [ha', D.comp_assoc, D.inv_comp, D.comp_id]
      · intro f' hf'
        have key : F.map (C.comp f' (C.inv h)) = F.map a := by
          have ha' : F.map a = D.comp g (D.inv (F.map h)) := ha
          rw [F.map_comp, functor_inv, hf', ha']
        have := (haut X).1 _ _ key
        have e2 : C.comp (C.comp f' (C.inv h)) h = C.comp a h := by rw [this]
        rw [C.comp_assoc, C.inv_comp, C.comp_id] at e2
        exact e2
    · obtain ⟨q, hq⟩ := hsurj (Quot.mk _ Y)
      obtain ⟨X, rfl⟩ := Quot.exists_rep q
      exact ⟨X, pi0_rel hq⟩

end OMA.S_mo_379277.Proof

namespace OMA.S_mo_379277.Proof
open OMA.S_mo_379277

theorem g_left_cancel (G : Grp) {a b c : G.Carrier} (h : G.mul a b = G.mul a c) : b = c := by
  have e : G.mul (G.inv a) (G.mul a b) = G.mul (G.inv a) (G.mul a c) := by rw [h]
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at e
  exact e

theorem g_right_cancel (G : Grp) {a b c : G.Carrier} (h : G.mul b a = G.mul c a) : b = c := by
  have e : G.mul (G.mul b a) (G.inv a) = G.mul (G.mul c a) (G.inv a) := by rw [h]
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv_cancel, G.mul_one, G.mul_one] at e
  exact e

theorem g_inv_right (G : Grp) {a b : G.Carrier} (h : G.mul a b = G.one) : b = G.inv a :=
  g_left_cancel G (h.trans (G.mul_inv_cancel a).symm)

theorem g_inv_left (G : Grp) {a b : G.Carrier} (h : G.mul b a = G.one) : b = G.inv a :=
  g_right_cancel G (h.trans (G.inv_mul_cancel a).symm)

/-- Bundle isomorphisms are determined by their two underlying maps. -/
theorem pbunIso_ext {G : Grp} {M : Groupoid} {P Q : PBun G M} (a b : PBunIso P Q)
    (h1 : a.toFun.map = b.toFun.map) (h2 : a.invFun.map = b.invFun.map) : a = b := by
  obtain ⟨⟨m1, e1, c1⟩, ⟨n1, f1, d1⟩, l1, r1⟩ := a
  obtain ⟨⟨m2, e2, c2⟩, ⟨n2, f2, d2⟩, l2, r2⟩ := b
  simp only at h1 h2
  subst h1
  subst h2
  rfl

theorem classHom_ext {G : Grp} {M : Groupoid} {f f' : ClassifyingFun G M}
    (a b : ClassifyingHom f f') (h : a.atObj = b.atObj) : a = b := by
  obtain ⟨a1, n1⟩ := a
  obtain ⟨a2, n2⟩ := b
  simp only at h
  subst h
  rfl

/-- An equivariant self-map of the trivial torsor is left multiplication by the image of `1`. -/
theorem selfMap_eq {G : Grp} {M : Groupoid} {f f' : ClassifyingFun G M}
    (φ : PBunHom (pullbackPBun f) (pullbackPBun f')) (x : M.Obj) (g : G.Carrier) :
    φ.map x g = G.mul (φ.map x G.one) g := by
  have h := φ.equivar x G.one g
  have e : (selfTorsor G).act G.one g = g := G.one_mul g
  simp only [pullbackPBun] at h
  exact (congrArg (φ.map x) e).symm.trans h

theorem selfMap_nat {G : Grp} {M : Groupoid} {f f' : ClassifyingFun G M}
    (φ : PBunHom (pullbackPBun f) (pullbackPBun f')) {x y : M.Obj} (γ : M.Hom x y) :
    G.mul (φ.map y G.one) (f.map γ) = G.mul (f'.map γ) (φ.map x G.one) := by
  have h := φ.comm_trans γ G.one
  have e1 : (pullbackPBun f).trans γ G.one = f.map γ := G.mul_one (f.map γ)
  rw [e1] at h
  rw [← selfMap_eq φ y (f.map γ)]
  exact h

end OMA.S_mo_379277.Proof

namespace OMA.S_mo_379277.Proof
open OMA.S_mo_379277

/-! ## Part 2: the pullback functor is an equivalence -/

/-- The natural transformation read off from a bundle isomorphism. -/
def etaOf {G : Grp} {M : Groupoid} {f f' : ClassifyingFun G M}
    (φ : PBunIso (pullbackPBun f) (pullbackPBun f')) : ClassifyingHom f f' where
  atObj x := φ.toFun.map x G.one
  nat γ := selfMap_nat φ.toFun γ

theorem map_etaOf {G : Grp} {M : Groupoid} {f f' : ClassifyingFun G M}
    (φ : PBunIso (pullbackPBun f) (pullbackPBun f')) :
    (pullbackFunctor G M).map (etaOf φ) = ULift.up φ := by
  apply congrArg ULift.up
  apply pbunIso_ext
  · funext x g
    exact (selfMap_eq φ.toFun x g).symm
  · funext x g
    show G.mul (G.inv (φ.toFun.map x G.one)) g = φ.invFun.map x g
    rw [selfMap_eq φ.invFun x g]
    have h : G.mul (φ.toFun.map x G.one) (φ.invFun.map x G.one) = G.one :=
      (selfMap_eq φ.toFun x _).symm.trans (φ.right_inv x G.one)
    rw [g_inv_right G h]

theorem pf_full (G : Grp) (M : Groupoid) (f f' : ClassifyingFun G M)
    (φ : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f')) :
    ∃ η : ClassifyingHom f f', (pullbackFunctor G M).map η = φ ∧
      ∀ η' : ClassifyingHom f f', (pullbackFunctor G M).map η' = φ → η' = η := by
  obtain ⟨φ0⟩ := φ
  refine ⟨etaOf φ0, map_etaOf φ0, fun η' h => ?_⟩
  apply classHom_ext
  funext x
  have e := congrArg (fun ψ : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f') =>
    ψ.down.toFun.map x G.one) h
  simp only at e
  show η'.atObj x = φ0.toFun.map x G.one
  rw [← e]
  exact (G.mul_one _).symm

/-- A chosen point in each fiber. -/
noncomputable def sect {G : Grp} {M : Groupoid} (P : PBun G M) (x : M.Obj) :
    (P.fiber x).Carrier :=
  Classical.choice (P.fiber x).nonempty

/-- Coordinate of a point of the fiber relative to the chosen point. -/
noncomputable def coord {G : Grp} {M : Groupoid} (P : PBun G M) (x : M.Obj)
    (q : (P.fiber x).Carrier) : G.Carrier :=
  Classical.choose ((P.fiber x).free_trans (sect P x) q)

theorem coord_spec {G : Grp} {M : Groupoid} (P : PBun G M) (x : M.Obj)
    (q : (P.fiber x).Carrier) : (P.fiber x).act (sect P x) (coord P x q) = q :=
  (Classical.choose_spec ((P.fiber x).free_trans (sect P x) q)).1

theorem coord_unique {G : Grp} {M : Groupoid} (P : PBun G M) (x : M.Obj)
    (q : (P.fiber x).Carrier) (g : G.Carrier) (h : (P.fiber x).act (sect P x) g = q) :
    g = coord P x q :=
  (Classical.choose_spec ((P.fiber x).free_trans (sect P x) q)).2 g h

/-- The classifying functor of a bundle. -/
noncomputable def classOf {G : Grp} {M : Groupoid} (P : PBun G M) : ClassifyingFun G M where
  map {x y} γ := coord P y (P.trans γ (sect P x))
  map_id x := by
    rw [P.trans_id]
    exact (coord_unique P x _ G.one ((P.fiber x).act_one _)).symm
  map_comp {x y z} γ₁ γ₂ := by
    symm
    apply coord_unique
    rw [← (P.fiber z).act_mul, coord_spec, ← P.trans_act, coord_spec, P.trans_comp]

theorem classOf_spec {G : Grp} {M : Groupoid} (P : PBun G M) {x y : M.Obj} (γ : M.Hom x y) :
    (P.fiber y).act (sect P y) ((classOf P).map γ) = P.trans γ (sect P x) :=
  coord_spec P y _

/-- Every bundle is isomorphic to the pullback of its classifying functor. -/
noncomputable def isoOf {G : Grp} {M : Groupoid} (P : PBun G M) :
    PBunIso (pullbackPBun (classOf P)) P where
  toFun :=
    { map := fun x g => (P.fiber x).act (sect P x) g
      equivar := fun x p g => ((P.fiber x).act_mul _ _ _).symm
      comm_trans := fun {x y} γ (p : G.Carrier) =>
        (((P.fiber y).act_mul (sect P y) ((classOf P).map γ) p).symm.trans
          (congrArg (fun z => (P.fiber y).act z p) (classOf_spec P γ))).trans
          (P.trans_act γ (sect P x) p).symm }
  invFun :=
    { map := fun x q => coord P x q
      equivar := fun x q g => by
        symm
        apply coord_unique
        show (P.fiber x).act (sect P x) (G.mul (coord P x q) g) = _
        rw [← (P.fiber x).act_mul, coord_spec]
      comm_trans := fun {x y} γ q => by
        symm
        apply coord_unique
        show (P.fiber y).act (sect P y) (G.mul ((classOf P).map γ) (coord P x q)) = _
        rw [← (P.fiber y).act_mul, classOf_spec, ← P.trans_act, coord_spec] }
  left_inv := fun x p => (coord_unique P x _ p rfl).symm
  right_inv := fun x q => coord_spec P x q

theorem part2 (G : Grp.{u}) (M : Groupoid.{u}) : IsEquivFunctor (pullbackFunctor G M) :=
  ⟨fun f f' φ => pf_full G M f f' φ, fun P => ⟨classOf P, ⟨ULift.up (isoOf P)⟩⟩⟩

end OMA.S_mo_379277.Proof

namespace OMA.S_mo_379277.Proof
open OMA.S_mo_379277

/-! ## Part 3: automorphisms of `f* EG` and the monodromy centralizer -/

theorem class_inv {G : Grp} {M : Groupoid} (f : ClassifyingFun G M) {x y : M.Obj}
    (γ : M.Hom x y) : f.map (M.inv γ) = G.inv (f.map γ) := by
  apply g_inv_left
  rw [← f.map_comp, M.comp_inv, f.map_id]

theorem part3 (G : Grp.{u}) (M : Groupoid.{u}) (x₀ : M.Obj)
    (hconn : ∀ x y : M.Obj, Nonempty (M.Hom x y)) (f : ClassifyingFun G M) :
    ∃ e : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f) →
        MonodromyCentralizer f x₀,
      Bijective e := by
  refine ⟨fun φ => ⟨φ.down.toFun.map x₀ G.one, fun γ => selfMap_nat φ.down.toFun γ⟩, ?_, ?_⟩
  · intro φ ψ h
    have hv : φ.down.toFun.map x₀ G.one = ψ.down.toFun.map x₀ G.one := congrArg Subtype.val h
    obtain ⟨φ0⟩ := φ
    obtain ⟨ψ0⟩ := ψ
    have key : etaOf φ0 = etaOf ψ0 := by
      apply classHom_ext
      funext y
      obtain ⟨γ⟩ := hconn x₀ y
      apply g_right_cancel G (a := f.map γ)
      show G.mul (φ0.toFun.map y G.one) (f.map γ) = G.mul (ψ0.toFun.map y G.one) (f.map γ)
      rw [selfMap_nat φ0.toFun γ, selfMap_nat ψ0.toFun γ]
      exact congrArg (G.mul (f.map γ)) hv
    rw [← map_etaOf φ0, ← map_etaOf ψ0, key]
  · intro ⟨c, hc⟩
    let path : (y : M.Obj) → M.Hom x₀ y := fun y => Classical.choice (hconn x₀ y)
    let η : ClassifyingHom f f :=
      { atObj := fun y => G.mul (f.map (path y)) (G.mul c (G.inv (f.map (path y))))
        nat := fun {x y} δ => by
          show G.mul (G.mul (f.map (path y)) (G.mul c (G.inv (f.map (path y))))) (f.map δ) =
            G.mul (f.map δ) (G.mul (f.map (path x)) (G.mul c (G.inv (f.map (path x)))))
          have hc' := hc (M.comp (M.comp (path x) δ) (M.inv (path y)))
          rw [f.map_comp, f.map_comp, class_inv] at hc'
          simp only [G.mul_assoc] at hc'
          apply g_right_cancel G (a := f.map (path x))
          calc G.mul (G.mul (G.mul (f.map (path y)) (G.mul c (G.inv (f.map (path y)))))
                (f.map δ)) (f.map (path x))
              = G.mul (f.map (path y)) (G.mul c (G.mul (G.inv (f.map (path y)))
                  (G.mul (f.map δ) (f.map (path x))))) := by simp only [G.mul_assoc]
            _ = G.mul (f.map (path y)) (G.mul (G.inv (f.map (path y)))
                  (G.mul (f.map δ) (G.mul (f.map (path x)) c))) := by rw [hc']
            _ = G.mul (f.map δ) (G.mul (f.map (path x)) c) := by
                  rw [← G.mul_assoc (f.map (path y)) (G.inv (f.map (path y))),
                    G.mul_inv_cancel, G.one_mul]
            _ = G.mul (G.mul (f.map δ) (G.mul (f.map (path x))
                  (G.mul c (G.inv (f.map (path x)))))) (f.map (path x)) := by
                  simp only [G.mul_assoc, G.inv_mul_cancel, G.mul_one] }
    refine ⟨(pullbackFunctor G M).map η, ?_⟩
    apply Subtype.ext
    show G.mul (G.mul (f.map (path x₀)) (G.mul c (G.inv (f.map (path x₀))))) G.one = c
    have h0 := hc (path x₀)
    rw [G.mul_one, ← G.mul_assoc, ← h0, G.mul_assoc, G.mul_inv_cancel, G.mul_one]

end OMA.S_mo_379277.Proof

open OMA.S_mo_379277.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_379277.main :=
  ⟨fun C D F => part1 C D F, fun G M => part2 G M,
    fun G M x₀ hconn f => part3 G M x₀ hconn f⟩
