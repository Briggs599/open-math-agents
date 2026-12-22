import OMAStatements.S_mo_288418

/-!
# Proof of mo-288418

Hom-equivalences and unit/counit adjunctions correspond bijectively (unit = image of the
identity, counit = preimage of the identity; both round trips are checked by naturality and
injectivity). Evaluation at the unit element identifies equivariant maps out of the free
`G`-set, giving `L(G) ≅ B`; maps out of the one-point `G`-set are the fixed points. Left
adjoints preserve colimits (transpose cocones), left adjoints of the same functor are
naturally isomorphic (Yoneda), and the tensors `Y ⊗_G B` assemble into a left adjoint. For
`Z/2` the identity functor is left adjoint, while the constant functor would need a fixed
point of the translation action on the two equivariant self-maps of `Z/2`.
-/

namespace OMA.mo_288418_proof

open OMA.S_mo_288418

/-! ### Extensionality helpers -/

theorem gh_ext {G : GroupData} {X Y : GSet G} (f g : GSetHom X Y)
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have e : f.toFun = g.toFun := funext h
  cases f; cases g
  simp only at e
  subst e
  rfl

theorem bij_ext {α β : Type _} (b1 b2 : Bij α β) (h1 : b1.toFun = b2.toFun)
    (h2 : b1.invFun = b2.invFun) : b1 = b2 := by
  cases b1; cases b2; cases h1; cases h2; rfl

theorem nt_ext {C : Cat.{1}} {D : Cat.{1}} {F G : Functor C D} (a b : NatTrans F G)
    (h : ∀ X, a.app X = b.app X) : a = b := by
  have e : a.app = b.app := funext h
  cases a; cases b
  simp only at e
  subst e
  rfl

theorem adj_ext {C : Cat.{1}} {D : Cat.{1}} {L : Functor C D} {R : Functor D C}
    (a b : Adjunction L R) (hu : a.unit = b.unit) (hc : a.counit = b.counit) : a = b := by
  cases a; cases b
  simp only at hu hc
  subst hu; subst hc
  rfl

section Main

variable {G : GroupData} {D : Cat.{1}} (B : RightGObj G D)

/-- right functor abbreviation -/
abbrev RB := cobordismRightFunctor B

variable {B} {L : Functor (gSetCat G) D}

/-! ### From hom-equivalences to adjunctions -/

theorem he_inj (E : CobordismHomEquiv B L) {Y : GSet G} {C : D.Obj} {a b : D.Hom (L.obj Y) C}
    (h : (E.equiv Y C).toFun a = (E.equiv Y C).toFun b) : a = b := by
  rw [← (E.equiv Y C).left_inv a, h, (E.equiv Y C).left_inv]

def hEta (E : CobordismHomEquiv B L) (Y : GSet G) : GSetHom Y ((RB B).obj (L.obj Y)) :=
  (E.equiv Y (L.obj Y)).toFun (D.id (L.obj Y))

def hEps (E : CobordismHomEquiv B L) (C : D.Obj) : D.Hom (L.obj ((RB B).obj C)) C :=
  (E.equiv ((RB B).obj C) C).invFun ((gSetCat G).id _)

theorem he_toFun (E : CobordismHomEquiv B L) {Y : GSet G} {C : D.Obj} (f : D.Hom (L.obj Y) C) :
    (E.equiv Y C).toFun f = (gSetCat G).comp ((RB B).map f) (hEta E Y) := by
  have := E.nat_right Y f (D.id (L.obj Y))
  rw [D.comp_id] at this
  exact this

theorem he_invFun (E : CobordismHomEquiv B L) {Y : GSet G} {C : D.Obj}
    (φ : GSetHom Y ((RB B).obj C)) :
    (E.equiv Y C).invFun φ = D.comp (hEps E C) (L.map φ) := by
  apply he_inj E
  rw [(E.equiv Y C).right_inv, E.nat_left]
  show φ = (gSetCat G).comp ((E.equiv _ C).toFun ((E.equiv _ C).invFun ((gSetCat G).id _))) φ
  rw [(E.equiv _ C).right_inv]
  try exact ((gSetCat G).id_comp φ).symm

def toAdj (E : CobordismHomEquiv B L) : Adjunction L (RB B) where
  unit := { app := fun Y => hEta E Y
            naturality := fun {Y₁ Y₂} u => by
              show (gSetCat G).comp ((RB B).map (L.map u)) (hEta E Y₁) =
                (gSetCat G).comp (hEta E Y₂) u
              rw [← he_toFun, hEta, ← E.nat_left, D.id_comp] }
  counit := { app := fun C => hEps E C
              naturality := fun {C₁ C₂} v => by
                show D.comp v (hEps E C₁) = D.comp (hEps E C₂) (L.map ((RB B).map v))
                rw [← he_invFun]
                apply he_inj E
                rw [(E.equiv _ _).right_inv, E.nat_right, hEps, (E.equiv _ _).right_inv]
                try exact (gSetCat G).comp_id _ }
  left_triangle := fun Y => by
    show D.comp (hEps E (L.obj Y)) (L.map (hEta E Y)) = D.id (L.obj Y)
    rw [← he_invFun, hEta, (E.equiv _ _).left_inv]
  right_triangle := fun C => by
    show (gSetCat G).comp ((RB B).map (hEps E C)) (hEta E ((RB B).obj C)) = (gSetCat G).id _
    rw [← he_toFun, hEps, (E.equiv _ _).right_inv]

/-! ### From adjunctions to hom-equivalences -/

def aEta (A : Adjunction L (RB B)) (Y : GSet G) : GSetHom Y ((RB B).obj (L.obj Y)) := A.unit.app Y
def aEps (A : Adjunction L (RB B)) (C : D.Obj) : D.Hom (L.obj ((RB B).obj C)) C := A.counit.app C

theorem a_unit_nat (A : Adjunction L (RB B)) {Y₁ Y₂ : GSet G} (u : GSetHom Y₁ Y₂) :
    (gSetCat G).comp ((RB B).map (L.map u)) (aEta A Y₁) = (gSetCat G).comp (aEta A Y₂) u :=
  A.unit.naturality u

theorem a_counit_nat (A : Adjunction L (RB B)) {C₁ C₂ : D.Obj} (v : D.Hom C₁ C₂) :
    D.comp v (aEps A C₁) = D.comp (aEps A C₂) (L.map ((RB B).map v)) :=
  A.counit.naturality v

theorem a_left (A : Adjunction L (RB B)) (Y : GSet G) :
    D.comp (aEps A (L.obj Y)) (L.map (aEta A Y)) = D.id (L.obj Y) := A.left_triangle Y

theorem a_right (A : Adjunction L (RB B)) (C : D.Obj) :
    (gSetCat G).comp ((RB B).map (aEps A C)) (aEta A ((RB B).obj C)) = (gSetCat G).id _ :=
  A.right_triangle C

def toHE (A : Adjunction L (RB B)) : CobordismHomEquiv B L where
  equiv Y C :=
    { toFun := fun f => (gSetCat G).comp ((RB B).map f) (aEta A Y)
      invFun := fun φ => D.comp (aEps A C) (L.map φ)
      left_inv := fun f => by
        show D.comp (aEps A C) (L.map ((gSetCat G).comp ((RB B).map f) (aEta A Y))) = f
        rw [L.map_comp, ← D.assoc, ← a_counit_nat, D.assoc, a_left, D.comp_id]
      right_inv := fun φ => by
        show (gSetCat G).comp ((RB B).map (D.comp (aEps A C) (L.map φ))) (aEta A Y) = φ
        rw [(RB B).map_comp, (gSetCat G).assoc, a_unit_nat, ← (gSetCat G).assoc, a_right,
          (gSetCat G).id_comp] }
  nat_left := fun {Y₁ Y₂} u C f => by
    show (gSetCat G).comp ((RB B).map (D.comp f (L.map u))) (aEta A Y₁) =
      (gSetCat G).comp ((gSetCat G).comp ((RB B).map f) (aEta A Y₂)) u
    rw [(RB B).map_comp, (gSetCat G).assoc, a_unit_nat, (gSetCat G).assoc]
  nat_right := fun Y {C₁ C₂} v f => by
    show (gSetCat G).comp ((RB B).map (D.comp v f)) (aEta A Y) =
      (gSetCat G).comp ((RB B).map v) ((gSetCat G).comp ((RB B).map f) (aEta A Y))
    rw [(RB B).map_comp, (gSetCat G).assoc]

theorem he_round (E : CobordismHomEquiv B L) : toHE (toAdj E) = E := by
  cases E with
  | mk equiv nl nr =>
    have : (fun Y C => (toHE (toAdj ⟨equiv, nl, nr⟩)).equiv Y C) = equiv := by
      funext Y C
      apply bij_ext
      · funext f
        exact (he_toFun ⟨equiv, nl, nr⟩ f).symm
      · funext φ
        exact (he_invFun ⟨equiv, nl, nr⟩ φ).symm
    show CobordismHomEquiv.mk _ _ _ = _
    congr

theorem adj_round (A : Adjunction L (RB B)) : toAdj (toHE A) = A := by
  have hu : (toAdj (toHE A)).unit = A.unit := by
    apply nt_ext
    intro Y
    show (gSetCat G).comp ((RB B).map (D.id (L.obj Y))) (aEta A Y) = aEta A Y
    rw [(RB B).map_id, (gSetCat G).id_comp]
  have hc : (toAdj (toHE A)).counit = A.counit := by
    apply nt_ext
    intro C
    show D.comp (aEps A C) (L.map ((gSetCat G).id _)) = aEps A C
    rw [L.map_id, D.comp_id]
  exact adj_ext _ _ hu hc

/-! ### Representability facts -/

theorem free_ext {Z : GSet G} (φ ψ : GSetHom (freeGSet G) Z) (h : φ.toFun G.one = ψ.toFun G.one) :
    φ = ψ := by
  apply gh_ext
  intro g
  have e1 := φ.equivariant g G.one
  have e2 := ψ.equivariant g G.one
  have hg : (freeGSet G).act g G.one = g := G.mul_one g
  rw [hg] at e1 e2
  rw [e1, e2, h]

def actHom (C : D.Obj) (f : D.Hom B.obj C) : GSetHom (freeGSet G) ((RB B).obj C) where
  toFun := fun g => D.comp f (B.act g)
  equivariant := fun h g =>
    (congrArg (D.comp f) (B.act_mul h g)).trans (D.assoc f (B.act g) (B.act h)).symm

theorem part1b (E : CobordismHomEquiv B L) :
    Nonempty (Iso D (L.obj (freeGSet G)) B.obj) := by
  let hom : D.Hom (L.obj (freeGSet G)) B.obj := (E.equiv _ _).invFun (actHom B.obj (D.id B.obj))
  let inv : D.Hom B.obj (L.obj (freeGSet G)) :=
    ((E.equiv (freeGSet G) _).toFun (D.id _)).toFun G.one
  refine ⟨⟨hom, inv, ?_, ?_⟩⟩
  · -- inv ∘ hom = id on L(free)
    apply he_inj E
    apply free_ext
    have e := E.nat_right (freeGSet G) inv hom
    have e1 := congrArg (fun φ : GSetHom _ _ => φ.toFun G.one) e
    simp only at e1
    rw [e1]
    show D.comp inv (((E.equiv _ _).toFun hom).toFun G.one) = _
    rw [(E.equiv _ _).right_inv]
    show D.comp inv (D.comp (D.id B.obj) (B.act G.one)) = _
    rw [B.act_one, D.comp_id, D.comp_id]
  · -- hom ∘ inv = id on B
    have e := E.nat_right (freeGSet G) hom (D.id _)
    have e1 := congrArg (fun φ : GSetHom _ _ => φ.toFun G.one) e
    simp only at e1
    rw [D.comp_id, (E.equiv _ _).right_inv] at e1
    show D.comp hom inv = D.id B.obj
    have : D.comp hom inv = (actHom B.obj (D.id B.obj)).toFun G.one := e1.symm
    rw [this]
    show D.comp (D.id B.obj) (B.act G.one) = _
    rw [B.act_one, D.comp_id]

theorem part1c (E : CobordismHomEquiv B L) (C : D.Obj) :
    Nonempty (Bij (D.Hom (L.obj (trivialGSet G)) C)
      { f : D.Hom B.obj C // ∀ g : G.Carrier, D.comp f (B.act g) = f }) := by
  refine ⟨⟨fun h => ⟨((E.equiv _ C).toFun h).toFun (), fun g => ?_⟩,
    fun f => (E.equiv _ C).invFun ⟨fun _ => f.1, fun g _ => (f.2 g).symm⟩, ?_, ?_⟩⟩
  · exact (((E.equiv _ C).toFun h).equivariant g ()).symm
  · intro h
    show (E.equiv (trivialGSet G) C).invFun _ = h
    have : (⟨fun _ => ((E.equiv _ C).toFun h).toFun (), _⟩ : GSetHom (trivialGSet G) _) =
        (E.equiv _ C).toFun h := gh_ext _ _ (fun x => rfl)
    rw [this, (E.equiv _ C).left_inv]
  · intro f
    apply Subtype.ext
    show ((E.equiv (trivialGSet G) C).toFun ((E.equiv (trivialGSet G) C).invFun _)).toFun () = f.1
    rw [(E.equiv _ C).right_inv]

/-! ### Colimits and uniqueness -/

theorem colim_core (E : CobordismHomEquiv B L) {J : Cat.{0}} (F : Functor J (gSetCat G))
    (c : Cocone F) (hc : IsColimit c) (P : D.Obj) (dl : ∀ j, D.Hom (L.obj (F.obj j)) P)
    (dcomm : ∀ {j₁ j₂ : J.Obj} (u : J.Hom j₁ j₂), D.comp (dl j₂) (L.map (F.map u)) = dl j₁) :
    ∃ m : D.Hom (L.obj c.pt) P, (∀ j, D.comp m (L.map (c.leg j)) = dl j) ∧
      ∀ m' : D.Hom (L.obj c.pt) P, (∀ j, D.comp m' (L.map (c.leg j)) = dl j) → m' = m := by
  let d' : Cocone F :=
    { pt := (RB B).obj P
      leg := fun j => (E.equiv (F.obj j) P).toFun (dl j)
      comm := fun {j₁ j₂} u => by
        show (gSetCat G).comp ((E.equiv (F.obj j₂) P).toFun (dl j₂)) (F.map u) =
          (E.equiv (F.obj j₁) P).toFun (dl j₁)
        rw [← E.nat_left, dcomm u] }
  obtain ⟨m, hm, huniq⟩ := hc d'
  refine ⟨(E.equiv c.pt P).invFun m, fun j => ?_, fun m' hm' => ?_⟩
  · apply he_inj E
    rw [E.nat_left, (E.equiv _ _).right_inv]
    exact hm j
  · have : (E.equiv c.pt P).toFun m' = m := by
      apply huniq
      intro j
      show (gSetCat G).comp ((E.equiv c.pt P).toFun m') (c.leg j) =
        (E.equiv (F.obj j) P).toFun (dl j)
      rw [← E.nat_left, hm' j]
    rw [← this, (E.equiv _ _).left_inv]

theorem he_colim (E : CobordismHomEquiv B L) : PreservesColimits L := by
  intro J F c hc d
  exact colim_core E F c hc d.pt d.leg d.comm

def isoMap (E₁ : CobordismHomEquiv B L) {L₂ : Functor (gSetCat G) D}
    (E₂ : CobordismHomEquiv B L₂) (Y : GSet G) : D.Hom (L.obj Y) (L₂.obj Y) :=
  (E₁.equiv Y (L₂.obj Y)).invFun ((E₂.equiv Y (L₂.obj Y)).toFun (D.id _))

theorem isoMap_spec (E₁ : CobordismHomEquiv B L) {L₂ : Functor (gSetCat G) D}
    (E₂ : CobordismHomEquiv B L₂) (Y : GSet G) {C : D.Obj} (v : D.Hom (L₂.obj Y) C) :
    (E₁.equiv Y C).toFun (D.comp v (isoMap E₁ E₂ Y)) = (E₂.equiv Y C).toFun v := by
  rw [E₁.nat_right, isoMap, (E₁.equiv _ _).right_inv, ← E₂.nat_right, D.comp_id]

theorem isoMap_spec0 (E₁ : CobordismHomEquiv B L) {L₂ : Functor (gSetCat G) D}
    (E₂ : CobordismHomEquiv B L₂) (Y : GSet G) :
    (E₁.equiv Y (L₂.obj Y)).toFun (isoMap E₁ E₂ Y) = (E₂.equiv Y (L₂.obj Y)).toFun (D.id _) := by
  unfold isoMap
  rw [(E₁.equiv _ _).right_inv]

def isoNat (E₁ : CobordismHomEquiv B L) {L₂ : Functor (gSetCat G) D}
    (E₂ : CobordismHomEquiv B L₂) : NatTrans L L₂ where
  app := isoMap E₁ E₂
  naturality := fun {Y₁ Y₂} u => by
    apply he_inj E₁
    rw [isoMap_spec, E₁.nat_left, isoMap_spec0, ← E₂.nat_left, D.id_comp]

theorem part2b (E₁ : CobordismHomEquiv B L) {L₂ : Functor (gSetCat G) D}
    (E₂ : CobordismHomEquiv B L₂) : Nonempty (NatIso L L₂) := by
  refine ⟨⟨isoNat E₁ E₂, isoNat E₂ E₁, fun Y => ?_, fun Y => ?_⟩⟩
  · apply he_inj E₁
    show (E₁.equiv _ _).toFun (D.comp (isoMap E₂ E₁ Y) (isoMap E₁ E₂ Y)) = _
    rw [isoMap_spec, isoMap, (E₂.equiv _ _).right_inv]
  · apply he_inj E₂
    show (E₂.equiv _ _).toFun (D.comp (isoMap E₁ E₂ Y) (isoMap E₂ E₁ Y)) = _
    rw [isoMap_spec, isoMap, (E₁.equiv _ _).right_inv]

end Main

/-! ### Part 3: tensor construction -/

section Tensor

variable {G : GroupData} {D : Cat.{1}} (B : RightGObj G D) (T : ∀ Y : GSet G, GTensor B Y)

def tmapHom {Y₁ Y₂ : GSet G} (u : GSetHom Y₁ Y₂) :
    GSetHom Y₁ ((cobordismRightFunctor B).obj (T Y₂).obj) where
  toFun := fun y => (T Y₂).incl (u.toFun y)
  equivariant := fun g y => by
    show (T Y₂).incl (u.toFun (Y₁.act g y)) = D.comp ((T Y₂).incl (u.toFun y)) (B.act g)
    rw [u.equivariant, (T Y₂).equivariant]

def tensF : Functor (gSetCat G) D where
  obj := fun Y => (T Y).obj
  map := fun {Y₁ Y₂} u => (T Y₁).desc (tmapHom B T u)
  map_id := fun Y => ((T Y).desc_uniq _ (D.id _) (fun y => D.id_comp _)).symm
  map_comp := fun {Y₁ Y₂ Y₃} g f => by
    symm
    apply (T Y₁).desc_uniq
    intro y
    rw [D.assoc, (T Y₁).desc_comp]
    show D.comp ((T Y₂).desc (tmapHom B T g)) ((T Y₂).incl (f.toFun y)) = _
    rw [(T Y₂).desc_comp]
    rfl

def tensHE : CobordismHomEquiv B (tensF B T) where
  equiv Y C :=
    { toFun := fun m => ⟨fun y => D.comp m ((T Y).incl y), fun g y => by
        have e := (T Y).equivariant g y
        exact (congrArg (D.comp m) e).symm.trans (D.assoc m _ _).symm⟩
      invFun := fun φ => (T Y).desc φ
      left_inv := fun m => ((T Y).desc_uniq _ m (fun y => rfl)).symm
      right_inv := fun φ => gh_ext _ _ (fun y => (T Y).desc_comp φ y) }
  nat_left := fun {Y₁ Y₂} u C f => by
    apply gh_ext
    intro y
    exact (D.assoc f _ _).trans (congrArg (D.comp f) ((T Y₁).desc_comp (tmapHom B T u) y))
  nat_right := fun Y {C₁ C₂} v f => by
    apply gh_ext
    intro y
    exact D.assoc v f ((T Y).incl y)

end Tensor

/-! ### Part 4: the `Z/2` model -/

def z2Unit (Y : GSet z2Group) : GSetHom Y ((cobordismRightFunctor z2FramedObj).obj Y) where
  toFun := fun y => ⟨fun x => Y.act x y, fun h x => Y.act_mul h x y⟩
  equivariant := fun g y => by
    apply gh_ext
    intro x
    show Y.act x (Y.act g y) = Y.act (xor x g) y
    exact (Y.act_mul x g y).symm

def z2Counit (C : GSet z2Group) : GSetHom ((cobordismRightFunctor z2FramedObj).obj C) C where
  toFun := fun f => f.toFun false
  equivariant := fun g f => by
    have e : f.toFun (z2FramedObj.obj.act g false) = C.act g (f.toFun false) :=
      f.equivariant g false
    have hg : z2FramedObj.obj.act g false = xor false g := by cases g <;> rfl
    rw [hg] at e
    exact e

def z2Adj : Adjunction (OMA.S_mo_288418.Functor.id (gSetCat z2Group)) (cobordismRightFunctor z2FramedObj) where
  unit := ⟨z2Unit, fun {Y₁ Y₂} u => by
    apply gh_ext
    intro y
    apply gh_ext
    intro x
    exact u.equivariant x y⟩
  counit := ⟨z2Counit, fun {C₁ C₂} v => gh_ext _ _ (fun f => rfl)⟩
  left_triangle := fun Y => gh_ext _ _ (fun y => Y.act_one y)
  right_triangle := fun C => by
    apply gh_ext
    intro f
    apply gh_ext
    intro x
    show f.toFun (xor false x) = f.toFun x
    cases x <;> rfl

theorem not_iso_triv_free :
    ¬ Nonempty (Iso (gSetCat z2Group) (trivialGSet z2Group) (freeGSet z2Group)) := by
  intro ⟨i⟩
  have h := i.left_inv
  have e1 := congrArg (fun φ : GSetHom _ _ => φ.toFun true) i.right_inv
  have e2 := congrArg (fun φ : GSetHom _ _ => φ.toFun false) i.right_inv
  simp only at e1 e2
  have : i.hom.toFun (i.inv.toFun true) = i.hom.toFun (i.inv.toFun false) := rfl
  have e1' : i.hom.toFun (i.inv.toFun true) = true := e1
  have e2' : i.hom.toFun (i.inv.toFun false) = false := e2
  rw [e1', e2'] at this
  exact Bool.noConfusion this

theorem const_not_he : ¬ Nonempty (CobordismHomEquiv z2FramedObj constFramedFunctor) := by
  intro ⟨E⟩
  let φ := (E.equiv (trivialGSet z2Group) (freeGSet z2Group)).toFun ((gSetCat z2Group).id _)
  let f : GSetHom (freeGSet z2Group) (freeGSet z2Group) := φ.toFun ()
  have e := φ.equivariant true ()
  have e1 : f.toFun false = f.toFun true :=
    congrFun (congrArg (@GSetHom.toFun z2Group (freeGSet z2Group) (freeGSet z2Group)) e) false
  have e2 : f.toFun true = xor true (f.toFun false) := f.equivariant true false
  rw [e2] at e1
  revert e1
  cases f.toFun false <;> intro h <;> cases h

end OMA.mo_288418_proof

open OMA.S_mo_288418 OMA.mo_288418_proof

theorem OMA.solution : type_of% @OMA.S_mo_288418.main := by
  refine ⟨fun G D B L => ⟨⟨⟨toAdj, toHE, he_round, adj_round⟩⟩,
      fun ⟨E⟩ => ⟨part1b E, fun C => part1c E C⟩⟩,
    fun G D B L₁ L₂ => ⟨fun ⟨E⟩ => he_colim E, fun ⟨E₁⟩ ⟨E₂⟩ => part2b E₁ E₂⟩,
    fun G D B T => ⟨tensF B T, ⟨toAdj (tensHE B T)⟩, he_colim (tensHE B T)⟩,
    ⟨⟨OMA.S_mo_288418.Functor.id _, ⟨z2Adj⟩, he_colim (toHE z2Adj), not_iso_triv_free⟩, const_not_he⟩⟩
