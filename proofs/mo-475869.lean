import OMAStatements.S_mo_475869

/-!
# Proof of mo-475869

Right adjoints preserve terminal objects and pullbacks (transpose along unit and counit), so
every shape monad is left exact. For a left-exact monad the free-algebra functor is left exact
(limits of algebras are computed underneath, and the comparison map is an algebra map by
uniqueness), giving a geometric morphism whose shape monad is the monad itself. The
comparison functor sends `Y` to `t_* Y` with structure map `t_*(counit)`; when the unit is
invertible every algebra structure map is its inverse, so the forgetful functor is an
equivalence. Examples: the diagonal/product geometric morphism on `Set × Set` (the unit
`x ↦ (x, x)` is not surjective) and the `Option` monad (not terminal preserving).
-/

namespace OMA.mo_475869_proof

open OMA.S_mo_475869

universe u u1 u2

/-! ### Right adjoints preserve terminal objects and pullbacks -/

section Adj

variable {C : Cat.{u1}} {D : Cat.{u2}} {L : CatFunctor D C} {R : CatFunctor C D}

def eps (A : CatAdjunction L R) (Y : C.Obj) : C.Hom (L.obj (R.obj Y)) Y := A.counit.app Y
def eta (A : CatAdjunction L R) (X : D.Obj) : D.Hom X (R.obj (L.obj X)) := A.unit.app X

theorem eta_nat (A : CatAdjunction L R) {X X' : D.Obj} (f : D.Hom X X') :
    D.comp f (eta A X') = D.comp (eta A X) (R.map (L.map f)) := A.unit.naturality f

theorem eps_nat (A : CatAdjunction L R) {Y Y' : C.Obj} (f : C.Hom Y Y') :
    C.comp (L.map (R.map f)) (eps A Y') = C.comp (eps A Y) f := A.counit.naturality f

theorem tri_r (A : CatAdjunction L R) (Y : C.Obj) :
    D.comp (eta A (R.obj Y)) (R.map (eps A Y)) = D.id (R.obj Y) := A.right_triangle Y

theorem adj_eq_left (A : CatAdjunction L R) {X : D.Obj} {Y : C.Obj} (f : D.Hom X (R.obj Y)) :
    f = D.comp (eta A X) (R.map (C.comp (L.map f) (eps A Y))) := by
  rw [R.map_comp, ← D.assoc, ← eta_nat A f, D.assoc, tri_r A Y, D.comp_id]

theorem radj_terminal (A : CatAdjunction L R) : PreservesTerminal R := by
  intro T hT X
  refine ⟨⟨D.comp (eta A X) (R.map (Classical.choice (hT (L.obj X)).1))⟩, fun f g => ?_⟩
  rw [adj_eq_left A f, adj_eq_left A g, (hT (L.obj X)).2 (C.comp (L.map f) (eps A T))
    (C.comp (L.map g) (eps A T))]

theorem tr_comm (A : CatAdjunction L R) {W' : D.Obj} {Q : C.Obj} (w : D.Hom W' (R.obj Q))
    {Q' : C.Obj} (q : C.Hom Q Q') :
    C.comp (C.comp (L.map w) (eps A Q)) q = C.comp (L.map (D.comp w (R.map q))) (eps A Q') := by
  rw [C.assoc, ← eps_nat A q, ← C.assoc, L.map_comp]

theorem radj_pullback (A : CatAdjunction L R) : PreservesPullbacks R := by
  intro P X Y Z p1 p2 f g ⟨hc, hu⟩
  refine ⟨by rw [← R.map_comp, hc, R.map_comp], fun W u v huv => ?_⟩
  have hcomm : C.comp (C.comp (L.map u) (eps A X)) f =
      C.comp (C.comp (L.map v) (eps A Y)) g := by
    rw [tr_comm, tr_comm, huv]
  obtain ⟨⟨h', h1, h2⟩, huniq⟩ := hu (L.obj W) _ _ hcomm
  refine ⟨⟨D.comp (eta A W) (R.map h'), ?_, ?_⟩, ?_⟩
  · rw [D.assoc, ← R.map_comp, h1, ← adj_eq_left A u]
  · rw [D.assoc, ← R.map_comp, h2, ← adj_eq_left A v]
  · intro k1 k2 e1 e2 e3 e4
    have t1 : ∀ k : D.Hom W (R.obj P), D.comp k (R.map p1) = u → D.comp k (R.map p2) = v →
        C.comp (C.comp (L.map k) (eps A P)) p1 = C.comp (L.map u) (eps A X) ∧
        C.comp (C.comp (L.map k) (eps A P)) p2 = C.comp (L.map v) (eps A Y) := by
      intro k ek1 ek2
      exact ⟨by rw [tr_comm, ek1], by rw [tr_comm, ek2]⟩
    have q1 := t1 k1 e1 e2
    have q2 := t1 k2 e3 e4
    have := huniq _ _ q1.1 q1.2 q2.1 q2.2
    rw [adj_eq_left A k1, adj_eq_left A k2, this]

end Adj

theorem comp_terminal {C : Cat.{u}} {D : Cat.{u1}} {E : Cat.{u2}} (G : CatFunctor D E)
    (F : CatFunctor C D) (hG : PreservesTerminal G) (hF : PreservesTerminal F) :
    PreservesTerminal (compFunctor G F) := fun T hT => hG _ (hF T hT)

theorem comp_pullback {C : Cat.{u}} {D : Cat.{u1}} {E : Cat.{u2}} (G : CatFunctor D E)
    (F : CatFunctor C D) (hG : PreservesPullbacks G) (hF : PreservesPullbacks F) :
    PreservesPullbacks (compFunctor G F) := fun p1 p2 f g h => hG _ _ _ _ (hF p1 p2 f g h)

theorem part1 {E : Cat.{u1}} {S : Cat.{u2}} (t : GeomMorphism E S) :
    PreservesTerminal (shapeCatMonad t).endofunctor ∧
    PreservesPullbacks (shapeCatMonad t).endofunctor :=
  ⟨comp_terminal t.dirImg t.invImg (radj_terminal t.adj) t.invImg_preserves_terminal,
   comp_pullback t.dirImg t.invImg (radj_pullback t.adj) t.invImg_preserves_pullbacks⟩

/-! ### Eilenberg–Moore facts -/

theorem emhom_ext {S : Cat.{u}} {M : CatMonad S} {A B : EMObj M} (f g : EMHom M A B)
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

def emAdj {S : Cat.{u}} (M : CatMonad S) : CatAdjunction (emFree M) (emForget M) where
  unit := ⟨M.unit.app, fun f => M.unit.naturality f⟩
  counit := ⟨fun A => ⟨A.act, A.act_mult.symm⟩, fun f =>
    emhom_ext _ _ (f.comm.symm)⟩
  left_triangle := fun X => emhom_ext _ _ (M.right_unit X)
  right_triangle := fun A => A.act_unit

theorem free_terminal {S : Cat.{u}} (T : LexMonad S) : PreservesTerminal (emFree T.monad) := by
  intro X hX
  have hT := T.preserves_terminal X hX
  intro A
  refine ⟨⟨⟨Classical.choice (hT A.carrier).1, (hT _).2 _ _⟩⟩, fun f g => ?_⟩
  exact emhom_ext _ _ ((hT A.carrier).2 _ _)

def tmu {S : Cat.{u}} (M : CatMonad S) (A : S.Obj) :
    S.Hom (M.endofunctor.obj (M.endofunctor.obj A)) (M.endofunctor.obj A) := M.mult.app A

theorem tmu_nat {S : Cat.{u}} (M : CatMonad S) {A B : S.Obj} (q : S.Hom A B) :
    S.comp (M.endofunctor.map (M.endofunctor.map q)) (tmu M B) =
      S.comp (tmu M A) (M.endofunctor.map q) := M.mult.naturality q

theorem alg_pb {S : Cat.{u}} (M : CatMonad S) {P X Y Z : S.Obj}
    {p1 : S.Hom P X} {p2 : S.Hom P Y} {f : S.Hom X Z} {g : S.Hom Y Z}
    (hpb : IsPullback S (M.endofunctor.map p1) (M.endofunctor.map p2)
      (M.endofunctor.map f) (M.endofunctor.map g))
    (Wc : S.Obj) (Wact : S.Hom (M.endofunctor.obj Wc) Wc)
    (uh : S.Hom Wc (M.endofunctor.obj X)) (vh : S.Hom Wc (M.endofunctor.obj Y))
    (uc : S.comp Wact uh = S.comp (M.endofunctor.map uh) (tmu M X))
    (vc : S.comp Wact vh = S.comp (M.endofunctor.map vh) (tmu M Y))
    (huv : S.comp uh (M.endofunctor.map f) = S.comp vh (M.endofunctor.map g))
    (h : S.Hom Wc (M.endofunctor.obj P))
    (h1 : S.comp h (M.endofunctor.map p1) = uh) (h2 : S.comp h (M.endofunctor.map p2) = vh) :
    S.comp Wact h = S.comp (M.endofunctor.map h) (tmu M P) := by
  have hu' := hpb.2 (M.endofunctor.obj Wc) (S.comp Wact uh) (S.comp Wact vh)
    (by rw [S.assoc, S.assoc, huv])
  have r1 : S.comp (S.comp (M.endofunctor.map h) (tmu M P)) (M.endofunctor.map p1) =
      S.comp Wact uh := by
    rw [S.assoc, ← tmu_nat M p1, ← S.assoc, ← M.endofunctor.map_comp, h1]
    exact uc.symm
  have r2 : S.comp (S.comp (M.endofunctor.map h) (tmu M P)) (M.endofunctor.map p2) =
      S.comp Wact vh := by
    rw [S.assoc, ← tmu_nat M p2, ← S.assoc, ← M.endofunctor.map_comp, h2]
    exact vc.symm
  exact hu'.2 _ _ (by rw [S.assoc, h1]) (by rw [S.assoc, h2]) r1 r2

theorem free_pullback {S : Cat.{u}} (T : LexMonad S) : PreservesPullbacks (emFree T.monad) := by
  intro P X Y Z p1 p2 f g hpb
  have hT := T.preserves_pullbacks p1 p2 f g hpb
  refine ⟨emhom_ext _ _ hT.1, fun W u v huv => ?_⟩
  have huv' : S.comp u.hom (T.monad.endofunctor.map f) =
      S.comp v.hom (T.monad.endofunctor.map g) := congrArg EMHom.hom huv
  obtain ⟨⟨h, h1, h2⟩, huniq⟩ := hT.2 W.carrier u.hom v.hom huv'
  have hcomm := alg_pb T.monad hT W.carrier W.act u.hom v.hom u.comm v.comm huv' h h1 h2
  refine ⟨⟨⟨h, hcomm⟩, emhom_ext _ _ h1, emhom_ext _ _ h2⟩, fun k1 k2 e1 e2 e3 e4 => ?_⟩
  exact emhom_ext _ _ (huniq k1.hom k2.hom (congrArg EMHom.hom e1) (congrArg EMHom.hom e2)
    (congrArg EMHom.hom e3) (congrArg EMHom.hom e4))

def emGeom {S : Cat.{u}} (T : LexMonad S) : GeomMorphism (EMCat T.monad) S where
  invImg := emFree T.monad
  dirImg := emForget T.monad
  adj := emAdj T.monad
  invImg_preserves_terminal := free_terminal T
  invImg_preserves_pullbacks := free_pullback T

theorem part2 {S : Cat.{u}} (T : LexMonad S) :
    ∃ g : GeomMorphism (EMCat T.monad) S,
      g.invImg = emFree T.monad ∧ g.dirImg = emForget T.monad ∧ shapeCatMonad g = T.monad :=
  ⟨emGeom T, rfl, rfl, rfl⟩

/-! ### Comparison functor -/

section Comparison

variable {E : Cat.{u1}} {S : Cat.{u2}} (t : GeomMorphism E S)

def cmpObj (Y : E.Obj) : EMObj (shapeCatMonad t) where
  carrier := t.dirImg.obj Y
  act := t.dirImg.map (eps t.adj Y)
  act_unit := t.adj.right_triangle Y
  act_mult := by
    show S.comp (t.dirImg.map (t.invImg.map (t.dirImg.map (eps t.adj Y))))
        (t.dirImg.map (eps t.adj Y)) =
      S.comp (t.dirImg.map (eps t.adj (t.invImg.obj (t.dirImg.obj Y))))
        (t.dirImg.map (eps t.adj Y))
    rw [← t.dirImg.map_comp, ← t.dirImg.map_comp, eps_nat]

def cmp : CatFunctor E (EMCat (shapeCatMonad t)) where
  obj := cmpObj t
  map := fun {A B} f => ⟨t.dirImg.map f, by
    show S.comp (t.dirImg.map (eps t.adj A)) (t.dirImg.map f) =
      S.comp (t.dirImg.map (t.invImg.map (t.dirImg.map f))) (t.dirImg.map (eps t.adj B))
    rw [← t.dirImg.map_comp, ← t.dirImg.map_comp, eps_nat]⟩
  map_id := fun X => emhom_ext _ _ (t.dirImg.map_id X)
  map_comp := fun f g => emhom_ext _ _ (t.dirImg.map_comp f g)

theorem linv {X Y : S.Obj} (e : S.Hom X Y) (r1 r2 : S.Hom Y X) (h1 : S.comp e r1 = S.id X)
    (h2 : S.comp r2 e = S.id Y) : r1 = r2 := by
  rw [← S.id_comp r1, ← h2, S.assoc, h1, S.comp_id]

theorem part3_conn (hc : IsConnected t) : IsCatEquivalence (emForget (shapeCatMonad t)) := by
  obtain ⟨ηI, hη1, hη2⟩ := hc
  let M := shapeCatMonad t
  have actEq : ∀ A : EMObj M, A.act = ηI.app A.carrier := by
    intro A
    exact linv (M.unit.app A.carrier) A.act (ηI.app A.carrier) A.act_unit (hη2 A.carrier)
  have actUnit : ∀ A : EMObj M, S.comp A.act (M.unit.app A.carrier) = S.id _ := by
    intro A; rw [actEq A]; exact hη2 A.carrier
  refine ⟨emFree M,
    ⟨fun A => ⟨M.unit.app A.carrier, by
        show S.comp A.act (M.unit.app A.carrier) =
          S.comp (M.endofunctor.map (M.unit.app A.carrier)) (M.mult.app A.carrier)
        rw [actUnit A, M.right_unit]⟩,
      fun {A B} f => emhom_ext _ _ (M.unit.naturality f.hom)⟩,
    ⟨fun A => ⟨A.act, A.act_mult.symm⟩, fun {A B} f => emhom_ext _ _ f.comm.symm⟩,
    ⟨ηI.app, fun f => ηI.naturality f⟩,
    ⟨t.adj.unit.app, fun f => t.adj.unit.naturality f⟩,
    fun A => emhom_ext _ _ A.act_unit, fun A => emhom_ext _ _ (actUnit A),
    fun Y => hη2 Y, fun Y => hη1 Y⟩

theorem part3 :
    (∃ K : CatFunctor E (EMCat (shapeCatMonad t)),
        compFunctor (emForget (shapeCatMonad t)) K = t.dirImg ∧
        compFunctor K t.invImg = emFree (shapeCatMonad t)) ∧
      (IsConnected t → IsCatEquivalence (emForget (shapeCatMonad t))) :=
  ⟨⟨cmp t, rfl, rfl⟩, part3_conn t⟩

end Comparison

/-! ### Part 4: concrete examples on sets -/

def diagF : CatFunctor SetCat SetProdCat where
  obj := fun X => (X, X)
  map := fun f => (f, f)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def prodF : CatFunctor SetProdCat SetCat where
  obj := fun X => X.1 × X.2
  map := fun f p => (f.1 p.1, f.2 p.2)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def diagAdj : CatAdjunction diagF prodF where
  unit := ⟨fun _ x => (x, x), fun _ => rfl⟩
  counit := ⟨fun _ => (fun p => p.1, fun p => p.2), fun _ => rfl⟩
  left_triangle := fun _ => rfl
  right_triangle := fun _ => rfl

theorem diag_terminal : PreservesTerminal diagF := by
  intro T hT X
  refine ⟨⟨(Classical.choice (hT X.1).1, Classical.choice (hT X.2).1)⟩, fun f g => ?_⟩
  have e1 := (hT X.1).2 f.1 g.1
  have e2 := (hT X.2).2 f.2 g.2
  cases f; cases g
  simp only at e1 e2
  rw [e1, e2]

theorem diag_pullback : PreservesPullbacks diagF := by
  intro P X Y Z p1 p2 f g ⟨hc, hu⟩
  refine ⟨by show (SetCat.comp p1 f, SetCat.comp p1 f) = (SetCat.comp p2 g, SetCat.comp p2 g); rw [hc], fun W u v huv => ?_⟩
  have h1 : SetCat.comp u.1 f = SetCat.comp v.1 g := congrArg Prod.fst huv
  have h2 : SetCat.comp u.2 f = SetCat.comp v.2 g := congrArg Prod.snd huv
  obtain ⟨⟨k1, a1, b1⟩, uq1⟩ := hu W.1 u.1 v.1 h1
  obtain ⟨⟨k2, a2, b2⟩, uq2⟩ := hu W.2 u.2 v.2 h2
  refine ⟨⟨(k1, k2), ?_, ?_⟩, fun m n e1 e2 e3 e4 => ?_⟩
  · show (SetCat.comp k1 p1, SetCat.comp k2 p1) = u
    exact Prod.ext a1 a2
  · show (SetCat.comp k1 p2, SetCat.comp k2 p2) = v
    exact Prod.ext b1 b2
  · have x1 := uq1 m.1 n.1 (congrArg Prod.fst e1) (congrArg Prod.fst e2)
      (congrArg Prod.fst e3) (congrArg Prod.fst e4)
    have x2 := uq2 m.2 n.2 (congrArg Prod.snd e1) (congrArg Prod.snd e2)
      (congrArg Prod.snd e3) (congrArg Prod.snd e4)
    cases m; cases n
    simp only at x1 x2
    rw [x1, x2]

def diagGeom : GeomMorphism SetProdCat SetCat where
  invImg := diagF
  dirImg := prodF
  adj := diagAdj
  invImg_preserves_terminal := diag_terminal
  invImg_preserves_pullbacks := diag_pullback

theorem diag_not_conn : ¬ IsConnected diagGeom := by
  intro ⟨ηI, _, h2⟩
  have := congrFun (h2 Bool) (true, false)
  change (ηI.app Bool (true, false), ηI.app Bool (true, false)) = (true, false) at this
  have e1 := congrArg Prod.fst this
  have e2 := congrArg Prod.snd this
  simp only at e1 e2
  rw [e1] at e2
  exact Bool.noConfusion e2

def optF : CatFunctor SetCat SetCat where
  obj := fun X => Option X
  map := fun f o => o.map f
  map_id := fun X => by funext o; cases o <;> rfl
  map_comp := fun f g => by funext o; cases o <;> rfl

def optMonad : CatMonad SetCat where
  endofunctor := optF
  unit := ⟨fun _ x => some x, fun _ => rfl⟩
  mult := ⟨fun _ o => o.bind id, fun f => by funext o; cases o <;> rfl⟩
  assoc := fun X => by funext o; cases o <;> rfl
  left_unit := fun X => by funext o; rfl
  right_unit := fun X => by funext o; cases o <;> rfl

theorem unit_terminal : IsTerminal SetCat PUnit := by
  intro X
  exact ⟨⟨fun _ => PUnit.unit⟩, fun f g => by funext x; rfl⟩

theorem opt_not_terminal : ¬ PreservesTerminal optMonad.endofunctor := by
  intro h
  have := (h PUnit unit_terminal PUnit).2 (fun _ => none) (fun _ => some PUnit.unit)
  have h2 : (none : Option PUnit) = some PUnit.unit := congrFun this PUnit.unit
  cases h2

end OMA.mo_475869_proof

open OMA.S_mo_475869 OMA.mo_475869_proof

theorem OMA.solution : type_of% @OMA.S_mo_475869.main := by
  refine ⟨fun t => part1 t, fun T => part2 T, fun t => part3 t, ⟨diagGeom, diag_not_conn⟩,
    ⟨optMonad, opt_not_terminal, fun t h => ?_⟩⟩
  apply opt_not_terminal
  rw [← h]
  exact (part1 t).1
