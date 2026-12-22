import OMAStatements.S_mo_41508

/-! Own proof of mo-41508 (lane D142). Cartesian comonoids are forced by `pair_uniq` and
`term_uniq`; comodules are exactly the sections `pair a id`. In the total categories the
counit laws force `comul` to be the diagonal and `coact` to be the graph of a map, after which
the remaining data are exactly a family of rings (resp. modules), so the round trips hold by
structure eta. `VarMod R_pt` has objects with empty and nonempty base spaces, so it has
empty hom-sets, no preadditive structure and no zero object; fixed-base fibers are pointwise
preadditive with the zero module as zero object; fibers over `pt` are classical rings and
bimodules; fiber products have the universal property (boxes form a basis). -/

namespace OMA.D142_41508
open OMA.S_mo_41508

/-! ### Cartesian categories -/

theorem pair_comp (B : CartCat) {W Z X Y : B.Obj} (f : B.Hom Z X) (g : B.Hom Z Y)
    (h : B.Hom W Z) : B.comp (B.pair f g) h = B.pair (B.comp f h) (B.comp g h) := by
  apply B.pair_uniq
  · rw [B.comp_assoc, B.fst_pair]
  · rw [B.comp_assoc, B.snd_pair]

theorem pair_eta (B : CartCat) {Z X Y : B.Obj} (h : B.Hom Z (B.prodObj X Y)) :
    h = B.pair (B.comp (B.fst X Y) h) (B.comp (B.snd X Y) h) :=
  B.pair_uniq _ _ h rfl rfl

theorem comonoid_forced (B : CartCat) (X : B.Obj) (C : CartComonoid B X) :
    C.comul = B.diag X ∧ C.counit = B.termMap X := by
  refine ⟨?_, B.term_uniq _⟩
  rw [pair_eta B C.comul, C.left_counit, C.right_counit]
  rfl

def comodOfMap (B : CartCat) (X Y : B.Obj) (a : B.Hom Y X) : CartLeftComod B X Y where
  coact := B.pair a (B.id Y)
  counit_act := B.snd_pair _ _
  coassoc_act := by
    simp only [CartCat.diag, pair_comp, ← B.comp_assoc, B.fst_pair, B.snd_pair, B.comp_id,
      B.id_comp]

theorem comod_bij (B : CartCat) (X Y : B.Obj) :
    ∃ (toBase : CartLeftComod B X Y → B.Hom Y X)
      (fromBase : B.Hom Y X → CartLeftComod B X Y),
      (∀ M, fromBase (toBase M) = M) ∧ (∀ a, toBase (fromBase a) = a) := by
  refine ⟨fun M => B.comp (B.fst X Y) M.coact, comodOfMap B X Y, fun M => ?_,
    fun a => B.fst_pair _ _⟩
  cases M with
  | mk coact h1 h2 =>
    have e : B.pair (B.comp (B.fst X Y) coact) (B.id Y) = coact := by
      rw [← h1]; exact (pair_eta B coact).symm
    simp only [comodOfMap, e]

/-! ### Topology helpers -/

theorem contMap_ext {X Y : TopSp} {f g : ContMap X Y} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f with
  | mk ffn fc =>
    cases g with
    | mk gfn gc =>
      have e : ffn = gfn := funext h
      subst e
      rfl

theorem isOpen_congr (X : TopSp) {U V : X.Carrier → Prop} (h : ∀ x, U x ↔ V x)
    (hU : X.IsOpen U) : X.IsOpen V := by
  have e : U = V := funext fun x => propext (h x)
  rw [← e]; exact hU

theorem isOpen_empty (X : TopSp) : X.IsOpen (fun _ => False) :=
  isOpen_congr X (fun _ => ⟨fun ⟨_, h, _⟩ => h, fun h => h.elim⟩)
    (X.isOpen_sUnion (fun _ => False) (fun _ h => h.elim))

theorem isOpen_const (X : TopSp) (p : Prop) : X.IsOpen (fun _ => p) := by
  by_cases hp : p
  · exact isOpen_congr X (fun _ => ⟨fun _ => hp, fun _ => trivial⟩) X.isOpen_univ
  · exact isOpen_congr X (fun _ => ⟨fun h => h.elim, fun h => absurd h hp⟩) (isOpen_empty X)

/-- Preimages of open sets of a product under a pairing of continuous maps are open. -/
theorem isOpen_pair_preimage {T W Z : TopSp} (g1 : ContMap T W) (g2 : ContMap T Z)
    (V : W.Carrier × Z.Carrier → Prop) (hV : (prodTop W Z).IsOpen V) :
    T.IsOpen (fun t => V (g1.fn t, g2.fn t)) := by
  let S : (T.Carrier → Prop) → Prop := fun O => ∃ U U', W.IsOpen U ∧ Z.IsOpen U' ∧
    (∀ q : W.Carrier × Z.Carrier, U q.1 → U' q.2 → V q) ∧ O = fun t => U (g1.fn t) ∧ U' (g2.fn t)
  have hS : ∀ O, S O → T.IsOpen O := by
    rintro O ⟨U, U', hU, hU', _, rfl⟩
    exact T.isOpen_inter _ _ (g1.continuous U hU) (g2.continuous U' hU')
  refine isOpen_congr T (fun t => ?_) (T.isOpen_sUnion S hS)
  constructor
  · rintro ⟨O, ⟨U, U', _, _, hsub, rfl⟩, h1, h2⟩
    exact hsub _ h1 h2
  · intro ht
    obtain ⟨U, U', hU, hU', h1, h2, hsub⟩ := hV _ ht
    exact ⟨_, ⟨U, U', hU, hU', hsub, rfl⟩, h1, h2⟩

def fpLift {W Z X T : TopSp} (a : ContMap W X) (pX : ContMap Z X)
    (g1 : ContMap T W) (g2 : ContMap T Z) (h : compCont a g1 = compCont pX g2) :
    ContMap T (fiberProdTop a pX) where
  fn := fun t => ⟨(g1.fn t, g2.fn t), congrArg (fun k : ContMap T X => k.fn t) h⟩
  continuous := by
    intro U ⟨V, hV, hUV⟩
    exact isOpen_congr T (fun t => (hUV _).symm) (isOpen_pair_preimage g1 g2 V hV)

theorem fiberProd_ump {W Z X T : TopSp} (a : ContMap W X) (pX : ContMap Z X)
    (g1 : ContMap T W) (g2 : ContMap T Z) (hc : compCont a g1 = compCont pX g2) :
    ∃ h : ContMap T (fiberProdTop a pX),
      compCont (fiberProdFst a pX) h = g1 ∧
      compCont (fiberProdSnd a pX) h = g2 ∧
      ∀ h' : ContMap T (fiberProdTop a pX),
        compCont (fiberProdFst a pX) h' = g1 →
        compCont (fiberProdSnd a pX) h' = g2 → h' = h := by
  refine ⟨fpLift a pX g1 g2 hc, contMap_ext fun _ => rfl, contMap_ext fun _ => rfl,
    fun h' e1 e2 => contMap_ext fun t => ?_⟩
  have k1 := congrArg (fun k : ContMap T W => k.fn t) e1
  have k2 := congrArg (fun k : ContMap T Z => k.fn t) e2
  apply Subtype.ext
  show (h'.fn t).1 = (g1.fn t, g2.fn t)
  rw [← k1, ← k2]
  rfl

def ptToPt : ContMap (fiberProdTop (idCont ptTop) (idCont ptTop)) ptTop where
  fn := fun _ => PUnit.unit
  continuous := fun U _ => ⟨fun _ => U PUnit.unit, fun _ hp =>
    ⟨fun _ => True, fun _ => True, ptTop.isOpen_univ, ptTop.isOpen_univ, trivial, trivial,
      fun _ _ _ => hp⟩, fun _ => Iff.rfl⟩

def ptFromPt : ContMap ptTop (fiberProdTop (idCont ptTop) (idCont ptTop)) where
  fn := fun _ => ⟨(PUnit.unit, PUnit.unit), rfl⟩
  continuous := fun _ _ => trivial

theorem pt_fiberProd :
    ∃ (toPt : ContMap (fiberProdTop (idCont ptTop) (idCont ptTop)) ptTop)
      (fromPt : ContMap ptTop (fiberProdTop (idCont ptTop) (idCont ptTop))),
      compCont fromPt toPt = idCont (fiberProdTop (idCont ptTop) (idCont ptTop)) ∧
      compCont toPt fromPt = idCont ptTop :=
  ⟨ptToPt, ptFromPt, contMap_ext fun _ => Subtype.ext rfl, contMap_ext fun _ => rfl⟩

/-! ### Rings and bimodules over the point -/

def toRingPt : { R : RingedTopSp // R.space = ptTop } → AssocRing
  | ⟨⟨sp, ring⟩, h⟩ => by subst h; exact ring PUnit.unit

def fromRingPt (A : AssocRing) : { R : RingedTopSp // R.space = ptTop } :=
  ⟨⟨ptTop, fun _ => A⟩, rfl⟩

theorem ring_pt_bij :
    ∃ (toRing : { R : RingedTopSp // R.space = ptTop } → AssocRing)
      (fromRing : AssocRing → { R : RingedTopSp // R.space = ptTop }),
      (∀ R, fromRing (toRing R) = R) ∧ (∀ A, toRing (fromRing A) = A) := by
  refine ⟨toRingPt, fromRingPt, fun R => ?_, fun _ => rfl⟩
  cases R with
  | mk R h =>
    cases R with
    | mk sp ring =>
      change sp = ptTop at h
      subst h
      rfl

theorem pt_cont_eq_id (f : ContMap ptTop ptTop) : f = idCont ptTop := contMap_ext fun _ => rfl

def toBimodPt (A B : AssocRing) :
    { M : SpaceBimodule ⟨ptTop, fun _ => A⟩ ⟨ptTop, fun _ => B⟩ // M.space = ptTop } →
      ClassicalBimodule A B
  | ⟨⟨sp, tl, tr, bm⟩, h⟩ => by subst h; exact bm PUnit.unit

def fromBimodPt (A B : AssocRing) (N : ClassicalBimodule A B) :
    { M : SpaceBimodule ⟨ptTop, fun _ => A⟩ ⟨ptTop, fun _ => B⟩ // M.space = ptTop } :=
  ⟨⟨ptTop, idCont ptTop, idCont ptTop, fun _ => N⟩, rfl⟩

theorem bimod_pt_bij (A B : AssocRing) :
    let RA : RingedTopSp := ⟨ptTop, fun _ => A⟩
    let RB : RingedTopSp := ⟨ptTop, fun _ => B⟩
    ∃ (toBimod : { M : SpaceBimodule RA RB // M.space = ptTop } → ClassicalBimodule A B)
      (fromBimod : ClassicalBimodule A B → { M : SpaceBimodule RA RB // M.space = ptTop }),
      (∀ M, fromBimod (toBimod M) = M) ∧ (∀ N, toBimod (fromBimod N) = N) := by
  intro RA RB
  refine ⟨toBimodPt A B, fromBimodPt A B, fun M => ?_, fun _ => rfl⟩
  cases M with
  | mk M h =>
    cases M with
    | mk sp tl tr bm =>
      change sp = ptTop at h
      subst h
      have e1 := pt_cont_eq_id tl
      have e2 := pt_cont_eq_id tr
      subst e1
      subst e2
      rfl

/-! ### Abelian group and module algebra -/

section grp
variable (G : AbGrp)

theorem g_add_zero (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm]; exact G.zero_add a

theorem g_cancel (a : G.Carrier) (h : G.add a a = a) : a = G.zero := by
  have e : G.add (G.add a a) (G.neg a) = G.add a (G.neg a) := by rw [h]
  rw [G.add_assoc, G.add_neg, g_add_zero] at e
  exact e

theorem g_neg_unique (a b : G.Carrier) (h : G.add a b = G.zero) : b = G.neg a := by
  have e : G.add (G.neg a) (G.add a b) = G.add (G.neg a) G.zero := by rw [h]
  rw [← G.add_assoc, G.add_comm (G.neg a) a, G.add_neg, G.zero_add, g_add_zero] at e
  exact e

theorem g_add4 (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d, ← G.add_assoc]

theorem g_neg_add (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  refine (g_neg_unique G _ _ ?_).symm
  rw [g_add4, G.add_neg, G.add_neg, G.zero_add]

end grp

theorem lm_smul_zero {R : AssocRing} (M : LeftMod R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  apply g_cancel M.toAbGrp
  show M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero
  rw [← M.smul_add, M.zero_add]

theorem lm_smul_neg {R : AssocRing} (M : LeftMod R) (r : R.Carrier) (m : M.Carrier) :
    M.smul r (M.neg m) = M.neg (M.smul r m) := by
  apply g_neg_unique M.toAbGrp
  show M.add (M.smul r m) (M.smul r (M.neg m)) = M.zero
  rw [← M.smul_add, M.add_neg, lm_smul_zero]

theorem lmh_zero {R : AssocRing} {M N : LeftMod R} (f : LeftModHom M N) : f.fn M.zero = N.zero := by
  apply g_cancel N.toAbGrp
  show N.add (f.fn M.zero) (f.fn M.zero) = f.fn M.zero
  rw [← f.map_add, M.zero_add]

theorem lmh_ext {R : AssocRing} {M N : LeftMod R} {f g : LeftModHom M N}
    (h : ∀ m, f.fn m = g.fn m) : f = g := by
  cases f with
  | mk ffn fa fs =>
    cases g with
    | mk gfn ga gs =>
      have e : ffn = gfn := funext h
      subst e
      rfl

/-! ### Fixed-base fiber categories -/

section fiber
variable {R : RingedTopSp} {Y : TopSp} {a : ContMap Y R.space}

theorem fmh_ext {M N : FiberModObj R a} {f g : FiberModHom M N}
    (h : ∀ y m, (f.fiberHom y).fn m = (g.fiberHom y).fn m) : f = g := by
  cases f with
  | mk ff =>
    cases g with
    | mk gg =>
      have e : ff = gg := funext fun y => lmh_ext (h y)
      subst e
      rfl

def lmhId {S : AssocRing} (M : LeftMod S) : LeftModHom M M :=
  ⟨fun m => m, fun _ _ => rfl, fun _ _ => rfl⟩

def lmhComp {S : AssocRing} {M N P : LeftMod S} (g : LeftModHom N P) (f : LeftModHom M N) :
    LeftModHom M P :=
  ⟨fun m => g.fn (f.fn m), fun m1 m2 => by rw [f.map_add, g.map_add],
    fun r m => by rw [f.map_smul, g.map_smul]⟩

def lmhZero {S : AssocRing} (M N : LeftMod S) : LeftModHom M N :=
  ⟨fun _ => N.zero, fun _ _ => (N.zero_add N.zero).symm, fun r _ => (lm_smul_zero N r).symm⟩

def lmhAdd {S : AssocRing} {M N : LeftMod S} (f g : LeftModHom M N) : LeftModHom M N :=
  ⟨fun m => N.add (f.fn m) (g.fn m), fun m1 m2 => by
      rw [f.map_add, g.map_add]; exact g_add4 N.toAbGrp _ _ _ _,
    fun r m => by rw [f.map_smul, g.map_smul, N.smul_add]⟩

def lmhNeg {S : AssocRing} {M N : LeftMod S} (f : LeftModHom M N) : LeftModHom M N :=
  ⟨fun m => N.neg (f.fn m), fun m1 m2 => by rw [f.map_add]; exact g_neg_add N.toAbGrp _ _,
    fun r m => by rw [f.map_smul, lm_smul_neg]⟩

def fiberCat : CatOn (FiberModObj R a) FiberModHom where
  id := fun X => ⟨fun y => lmhId (X.mod y)⟩
  comp := fun g f => ⟨fun y => lmhComp (g.fiberHom y) (f.fiberHom y)⟩
  id_comp := fun _ => fmh_ext fun _ _ => rfl
  comp_id := fun _ => fmh_ext fun _ _ => rfl
  comp_assoc := fun _ _ _ => fmh_ext fun _ _ => rfl

def fiberPre : PreadditiveCat (fiberCat (R := R) (a := a)) where
  zero := fun X Y => ⟨fun y => lmhZero (X.mod y) (Y.mod y)⟩
  add := fun f g => ⟨fun y => lmhAdd (f.fiberHom y) (g.fiberHom y)⟩
  neg := fun f => ⟨fun y => lmhNeg (f.fiberHom y)⟩
  add_assoc := fun _ _ _ => fmh_ext fun _ _ => AbGrp.add_assoc _ _ _ _
  add_comm := fun _ _ => fmh_ext fun _ _ => AbGrp.add_comm _ _ _
  zero_add := fun _ => fmh_ext fun _ _ => AbGrp.zero_add _ _
  add_neg := fun _ => fmh_ext fun _ _ => AbGrp.add_neg _ _
  comp_zero := fun g => fmh_ext fun y _ => lmh_zero (g.fiberHom y)
  zero_comp := fun _ => fmh_ext fun _ _ => rfl
  comp_add := fun g _ _ => fmh_ext fun y _ => (g.fiberHom y).map_add _ _
  add_comp := fun _ _ _ => fmh_ext fun _ _ => rfl

def zeroMod (S : AssocRing) : LeftMod S where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_neg := fun _ => rfl
  smul := fun _ _ => PUnit.unit
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

def zeroFiber : FiberModObj R a := ⟨fun y => zeroMod (R.ring (a.fn y))⟩

theorem zeroFiber_isZero : IsZeroObj (fiberCat (R := R) (a := a)) zeroFiber := by
  refine ⟨fun X => ⟨⟨fun y => lmhZero _ (X.mod y)⟩, fun g => fmh_ext fun y m => ?_⟩,
    fun X => ⟨⟨fun y => lmhZero (X.mod y) _⟩, fun _ => fmh_ext fun _ _ => rfl⟩⟩
  exact lmh_zero (g.fiberHom y)

theorem fiber_pillar (Y : TopSp) (a : ContMap Y R.space) :
    ∃ (C : CatOn (FiberModObj R a) FiberModHom),
      Nonempty (PreadditiveCat C) ∧ ∃ Z : FiberModObj R a, IsZeroObj C Z :=
  ⟨fiberCat, ⟨fiberPre⟩, zeroFiber, zeroFiber_isZero⟩

end fiber

/-! ### Total-category monoids are ringed spaces -/

def diagCont (X : TopSp) : ContMap X (prodTop X X) :=
  ⟨fun x => (x, x), fun W hW => isOpen_pair_preimage (idCont X) (idCont X) W hW⟩

def constPt (X : TopSp) : ContMap X ptTop :=
  ⟨fun _ => PUnit.unit, fun U _ => isOpen_const X (U PUnit.unit)⟩

def graphCont {X Y : TopSp} (a : ContMap Y X) : ContMap Y (prodTop X Y) :=
  ⟨fun y => (a.fn y, y), fun W hW => isOpen_pair_preimage a (idCont Y) W hW⟩

theorem cont_pt_eq (X : TopSp) (f : ContMap X ptTop) : f = constPt X := contMap_ext fun _ => rfl

theorem comul_diag {X : TopSp} (fn : X.Carrier → X.Carrier × X.Carrier)
    (cont : ∀ U, (prodTop X X).IsOpen U → X.IsOpen (fun x => U (fn x)))
    (lc : compCont (sndTop X X) ⟨fn, cont⟩ = idCont X)
    (rc : compCont (fstTop X X) ⟨fn, cont⟩ = idCont X) : fn = fun x => (x, x) := by
  funext x
  have e1 := congrArg (fun k : ContMap X X => k.fn x) rc
  have e2 := congrArg (fun k : ContMap X X => k.fn x) lc
  exact Prod.ext e1 e2

def toRingedSp : TotMonoid → RingedTopSp
  | ⟨space, fiber, ⟨fn, cont⟩, _, lc, rc, mul, one, mul_assoc, one_mul, mul_one, mul_add,
      add_mul⟩ => by
    have hfn := comul_diag fn cont lc rc
    subst hfn
    exact ⟨space, fun x =>
      { toAbGrp := fiber x
        one := one x
        mul := mul x
        mul_assoc := fun a b c => mul_assoc x a b c rfl rfl
        one_mul := fun a => one_mul x a rfl rfl
        mul_one := fun a => mul_one x a rfl rfl
        mul_add := mul_add x
        add_mul := add_mul x }⟩

def fromRingedSp (R : RingedTopSp) : TotMonoid where
  space := R.space
  fiber := fun x => (R.ring x).toAbGrp
  comul := diagCont R.space
  counit := constPt R.space
  left_counit := contMap_ext fun _ => rfl
  right_counit := contMap_ext fun _ => rfl
  mul := fun x => (R.ring x).mul
  one := fun x => (R.ring x).one
  mul_assoc := fun x a b c _ _ => (R.ring x).mul_assoc a b c
  one_mul := fun x a _ _ => (R.ring x).one_mul a
  mul_one := fun x a _ _ => (R.ring x).mul_one a
  mul_add := fun x => (R.ring x).mul_add
  add_mul := fun x => (R.ring x).add_mul

theorem totMonoid_bij :
    ∃ (toRinged : TotMonoid → RingedTopSp) (fromRinged : RingedTopSp → TotMonoid),
      (∀ T, fromRinged (toRinged T) = T) ∧ (∀ R, toRinged (fromRinged R) = R) := by
  refine ⟨toRingedSp, fromRingedSp, fun T => ?_, fun R => ?_⟩
  · cases T with
    | mk space fiber comul counit lc rc mul one mul_assoc one_mul mul_one mul_add add_mul =>
      cases comul with
      | mk fn cont =>
        have hfn := comul_diag fn cont lc rc
        subst hfn
        have hc := cont_pt_eq space counit
        subst hc
        rfl
  · cases R with
    | mk space ring => rfl

/-! ### Total-category modules are varying-base modules -/

theorem tr_add {α : Type} (F : α → AbGrp) {x y : α} (h : x = y) (m n : (F x).Carrier) :
    (h ▸ (F x).add m n : (F y).Carrier) = (F y).add (h ▸ m) (h ▸ n) := by
  subst h; rfl

theorem coact_snd {R : RingedTopSp} (T : TotLeftMod R) (y : T.space.Carrier) :
    y = (T.coact.fn y).2 :=
  (congrArg (fun k : ContMap T.space T.space => k.fn y) T.counit_act).symm

def toVarMod {R : RingedTopSp} (T : TotLeftMod R) : VarMod R where
  space := T.space
  baseMap := compCont (fstTop R.space T.space) T.coact
  mod := fun y =>
    { toAbGrp := T.fiber y
      smul := fun r m => T.act y r (coact_snd T y ▸ m)
      one_smul := fun m => T.one_act y m (coact_snd T y)
      mul_smul := fun r s m => T.mul_act y r s m (coact_snd T y)
      smul_add := fun r m n => by
        show T.act y r (coact_snd T y ▸ (T.fiber y).add m n) = _
        rw [tr_add T.fiber (coact_snd T y)]
        exact T.act_add y r _ _
      add_smul := fun r s m => T.add_act y r s _ }

def fromVarMod {R : RingedTopSp} (M : VarMod R) : TotLeftMod R where
  space := M.space
  fiber := fun y => (M.mod y).toAbGrp
  coact := graphCont M.baseMap
  counit_act := contMap_ext fun _ => rfl
  act := fun y => (M.mod y).smul
  one_act := fun y m _ => (M.mod y).one_smul m
  mul_act := fun y r s m _ => (M.mod y).mul_smul r s m
  act_add := fun y => (M.mod y).smul_add
  add_act := fun y => (M.mod y).add_smul

theorem coact_graph {R : RingedTopSp} {Y : TopSp}
    (fn : Y.Carrier → R.space.Carrier × Y.Carrier)
    (cont : ∀ U, (prodTop R.space Y).IsOpen U → Y.IsOpen (fun x => U (fn x)))
    (cu : compCont (sndTop R.space Y) ⟨fn, cont⟩ = idCont Y) :
    ∃ g : Y.Carrier → R.space.Carrier, fn = fun y => (g y, y) :=
  ⟨fun y => (fn y).1, funext fun y =>
    Prod.ext rfl (congrArg (fun k : ContMap Y Y => k.fn y) cu)⟩

theorem totLeftMod_bij (R : RingedTopSp) :
    ∃ (toVar : TotLeftMod R → VarMod R) (fromVar : VarMod R → TotLeftMod R),
      (∀ T, fromVar (toVar T) = T) ∧ (∀ M, toVar (fromVar M) = M) := by
  refine ⟨toVarMod, fromVarMod, fun T => ?_, fun M => ?_⟩
  · cases T with
    | mk space fiber coact cu act one_act mul_act act_add add_act =>
      cases coact with
      | mk fn cont =>
        obtain ⟨g, hg⟩ := coact_graph fn cont cu
        subst hg
        rfl
  · cases M with
    | mk space baseMap mod => rfl

/-! ### Varying-base modules over the point -/

theorem varMod_obstruction (R : RingedTopSp) (C : CatOn (VarMod R) VarModHom) (M N : VarMod R)
    (h : ¬ ∃ f : ContMap M.space N.space, compCont N.baseMap f = M.baseMap) :
    (VarModHom M N → False) ∧ (PreadditiveCat C → False) :=
  ⟨fun φ => h ⟨φ.map, φ.overBase⟩, fun P => h ⟨(P.zero M N).map, (P.zero M N).overBase⟩⟩

abbrev VP : Type 1 := VarMod ptIntRingedSp

theorem vmh_mk_ext {M N : VP} {map : ContMap M.space N.space}
    {o1 o2 : compCont N.baseMap map = M.baseMap}
    {ff gf : ∀ y : M.space.Carrier, LeftModHom (M.mod y)
      ((congrArg (fun h => ptIntRingedSp.ring (h.fn y)) o1) ▸ N.mod (map.fn y))}
    (h : ∀ y m, (ff y).fn m = (gf y).fn m) :
    (VarModHom.mk map o1 ff : VarModHom M N) = VarModHom.mk map o2 gf := by
  have e : ff = gf := funext fun y => lmh_ext (h y)
  subst e
  rfl

def vpId (M : VP) : VarModHom M M where
  map := idCont M.space
  overBase := contMap_ext fun _ => rfl
  fiberHom := fun y => lmhId (M.mod y)

def vpComp {M N P : VP} (g : VarModHom N P) (f : VarModHom M N) : VarModHom M P where
  map := compCont g.map f.map
  overBase := contMap_ext fun _ => rfl
  fiberHom := fun y => lmhComp (g.fiberHom (f.map.fn y)) (f.fiberHom y)

def vpCat : CatOn VP VarModHom where
  id := vpId
  comp := vpComp
  id_comp := fun f => by cases f; exact vmh_mk_ext fun _ _ => rfl
  comp_id := fun f => by cases f; exact vmh_mk_ext fun _ _ => rfl
  comp_assoc := fun h g f => by cases h; cases g; cases f; exact vmh_mk_ext fun _ _ => rfl

def emptyTop : TopSp where
  Carrier := Empty
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

def vpPt : VP := ⟨ptTop, idCont ptTop, fun _ => zeroMod intRing⟩

def vpEmpty : VP := ⟨emptyTop, ⟨fun e => (nomatch e), fun _ _ => trivial⟩, fun e => (nomatch e)⟩

theorem no_hom_pt_empty (f : VarModHom vpPt vpEmpty) : False :=
  nomatch (f.map.fn PUnit.unit : Empty)

theorem varMod_pt :
    ∃ (C : CatOn (VarMod ptIntRingedSp) VarModHom),
      (∃ M N : VarMod ptIntRingedSp, (VarModHom M N → False)) ∧
      (PreadditiveCat C → False) ∧
      (¬ ∃ Z : VarMod ptIntRingedSp, IsZeroObj C Z) := by
  refine ⟨vpCat, ⟨vpPt, vpEmpty, no_hom_pt_empty⟩, fun P => no_hom_pt_empty (P.zero _ _), ?_⟩
  intro ⟨Z, h1, h2⟩
  by_cases hz : Nonempty Z.space.Carrier
  · obtain ⟨z⟩ := hz
    obtain ⟨f, _⟩ := h1 vpEmpty
    exact nomatch (f.map.fn z : Empty)
  · obtain ⟨f, _⟩ := h2 vpPt
    exact hz ⟨f.map.fn PUnit.unit⟩

/-! ### Assembly -/

end OMA.D142_41508

theorem OMA.solution : type_of% @OMA.S_mo_41508.main :=
  ⟨⟨fun B X C => OMA.D142_41508.comonoid_forced B X C, OMA.D142_41508.comod_bij,
      OMA.D142_41508.totMonoid_bij, OMA.D142_41508.totLeftMod_bij⟩,
    ⟨OMA.D142_41508.varMod_obstruction, OMA.D142_41508.varMod_pt⟩,
    fun _ Y a => OMA.D142_41508.fiber_pillar Y a,
    ⟨OMA.D142_41508.ring_pt_bij, OMA.D142_41508.bimod_pt_bij,
      fun a pX g1 g2 h => OMA.D142_41508.fiberProd_ump a pX g1 g2 h,
      OMA.D142_41508.pt_fiberProd⟩⟩
