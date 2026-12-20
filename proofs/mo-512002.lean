import OMAStatements.S_mo_512002

namespace P512002
open OMA.S_mo_512002

lemma phx {C : SmallCat} {X Y : Presheaf C} {f g : PShHom X Y}
    (h : ∀ A x, f.app A x = g.app A x) : f = g := by
  cases f; cases g; congr; funext A x; exact h A x

def fac {J C : SmallCat} (D : Functor J C) {Y : Presheaf C} (d : PShCocone D Y) :
    PShHom (yonedaColim D) Y where
  app A := Quotient.lift (fun p => (d.leg p.1).app A p.2) (fun p q h => by
    induction h with
    | step u f => exact (congrArg (fun φ => PShHom.app φ A f) (d.comm u)).symm
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2)
  naturality u x := by
    induction x using Quotient.ind with
    | _ p => exact (d.leg p.1).naturality u p.2

theorem p1 {J C : SmallCat} (D : Functor J C) : Nonempty (IsPShColimit (yonedaColimCocone D)) :=
  ⟨{ factor := fun d => fac D d
     factor_comm := fun _ _ => phx fun _ _ => rfl
     uniq := fun _ f h => phx fun A x => by
       induction x using Quotient.ind with
       | _ p => exact congrArg (fun φ => PShHom.app φ A p.2) (h p.1) }⟩

def p2 {K : SmallCat → Type} {C : SmallCat} (hP : YonedaColimPreservesFiltered K C)
    {J : SmallCat} (hJ : IsFilteredBy K J) (D : Functor J C) :
    IsFilteredBy K (ElemCat (yonedaColim D)) := fun {I} hI D' => by
  obtain ⟨j, legs, h1, h2⟩ := hP hJ D hI D'
  refine ⟨⟨D.obj j, Quotient.mk _ ⟨j, C.id (D.obj j)⟩⟩,
    { leg := fun i => ⟨legs i, ?_⟩, comm := fun u => Subtype.ext (h2 u) }⟩
  show Quotient.mk (yonedaColimSetoid D _) ⟨j, C.comp (legs i) (C.id _)⟩ = _
  rw [C.comp_id]; exact h1 i

section P3
variable {J C : SmallCat} (D : Functor J C)

def ev {B : C.Obj} (d : Cocone D B) (A : C.Obj) : (yonedaColim D).obj A → C.Hom A B :=
  Quotient.lift (fun p => C.comp p.2 (d.leg p.1)) (fun p q h => by
    induction h with
    | step u f => rw [C.comp_assoc, d.comm u]
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2)

lemma ev_map {B : C.Obj} (d : Cocone D B) {A A' : C.Obj} (h : C.Hom A A')
    (y : (yonedaColim D).obj A') : ev D d A ((yonedaColim D).map h y) = C.comp h (ev D d A' y) := by
  induction y using Quotient.ind with
  | _ p => exact C.comp_assoc _ _ _

theorem p3 (hs : HasSplitIdempotents C) (sc : HasSelfCocone (ElemCat (yonedaColim D))) :
    Nonempty (IsRepresentable (yonedaColim D)) ∧ Nonempty (ColimitCocone D) := by
  obtain ⟨⟨A, x⟩, l⟩ := sc
  let L : {B : C.Obj} → (yonedaColim D).obj B → C.Hom B A := fun {B} y => (l.leg ⟨B, y⟩).1
  have F1 : ∀ {B : C.Obj} (y : (yonedaColim D).obj B), (yonedaColim D).map (L y) x = y := fun {B} y => (l.leg ⟨B, y⟩).2
  have F2 : ∀ {B B' : C.Obj} (y : (yonedaColim D).obj B) (y' : (yonedaColim D).obj B') (g : C.Hom B B'),
      (yonedaColim D).map g y' = y → C.comp g (L y') = L y := fun {B B'} y y' g hg =>
    congrArg Subtype.val (l.comm (j := ⟨B, y⟩) (k := ⟨B', y'⟩) ⟨g, hg⟩)
  have he : C.comp (L x) (L x) = L x := F2 x x (L x) (F1 x)
  obtain ⟨R, r, s, hsr, hrs⟩ := hs (L x) he
  have F3 : (yonedaColim D).map (L x) x = x := F1 x
  constructor
  · refine ⟨⟨R, ⟨⟨fun B f => (yonedaColim D).map (C.comp f s) x, fun u f => ?_⟩,
      ⟨fun B y => C.comp (L y) r, fun u y => ?_⟩, ?_, ?_⟩⟩⟩
    · exact (congrArg (fun g => (yonedaColim D).map g x) (C.comp_assoc u f s)).trans
        ((yonedaColim D).map_comp u (C.comp f s) x)
    · show C.comp (L ((yonedaColim D).map u y)) r = C.comp u (C.comp (L y) r)
      rw [← C.comp_assoc, F2 _ y u rfl]
    · refine phx fun B f => ?_
      show C.comp (L ((yonedaColim D).map (C.comp f s) x)) r = f
      refine (congrArg (fun g => C.comp g r) (F2 _ x (C.comp f s) rfl)).symm.trans ?_
      rw [← hrs, C.comp_assoc (C.comp f s), C.comp_assoc r s r, hsr, C.comp_id, C.comp_assoc f s r,
        hsr]
      exact C.comp_id f
    · refine phx fun B y => ?_
      exact (congrArg (fun g => (yonedaColim D).map g x) (C.comp_assoc (L y) r s)).trans
        ((congrArg (fun g => (yonedaColim D).map (C.comp (L y) g) x) hrs).trans
        (((yonedaColim D).map_comp (L y) (L x) x).trans
        ((congrArg ((yonedaColim D).map (L y)) F3).trans (F1 y))))
  · let y0 : (j : J.Obj) → (yonedaColim D).obj (D.obj j) := fun j => Quotient.mk _ ⟨j, C.id (D.obj j)⟩
    have hy0 : ∀ {j k : J.Obj} (u : J.Hom j k), (yonedaColim D).map (D.map u) (y0 k) = y0 j := by
      intro j k u
      show Quotient.mk (yonedaColimSetoid D _) ⟨k, C.comp (D.map u) (C.id _)⟩ =
        Quotient.mk (yonedaColimSetoid D _) ⟨j, C.id _⟩
      apply Quotient.sound
      have := YonedaColimRel.step (D := D) (A := D.obj j) u (C.id _)
      rw [C.id_comp] at this
      rw [C.comp_id]
      exact YonedaColimRel.symm this
    obtain ⟨⟨j0, g0⟩, hx⟩ := Quotient.exists_rep x
    refine ⟨⟨R, ⟨fun j => C.comp (L (y0 j)) r, fun u => ?_⟩,
      ⟨fun d => C.comp s (ev D d A x), fun d j => ?_, fun d f h => ?_⟩⟩⟩
    · rw [← C.comp_assoc, F2 _ _ _ (hy0 u)]
    · show C.comp (C.comp (L (y0 j)) r) (C.comp s (ev D d A x)) = d.leg j
      rw [C.comp_assoc, ← C.comp_assoc r, hrs, ← ev_map, F3, ← ev_map, F1]
      exact C.id_comp _
    · have key : ev D d A x = C.comp r f := by
        have hg : (yonedaColim D).map g0 (y0 j0) = x := by
          rw [← hx]
          show Quotient.mk (yonedaColimSetoid D _) ⟨j0, C.comp g0 (C.id _)⟩ = _
          rw [C.comp_id]
        rw [← hx]
        show C.comp g0 (d.leg j0) = _
        rw [← h j0]
        show C.comp g0 (C.comp (C.comp (L (y0 j0)) r) f) = C.comp r f
        rw [← C.comp_assoc, ← C.comp_assoc, F2 _ _ _ hg, ← hrs]
        rw [C.comp_assoc r s r, hsr, C.comp_id]
      rw [key, ← C.comp_assoc, hsr, C.id_comp]

end P3

def GL {J C : SmallCat} (hs : HasSplitIdempotents C) (t : J.Obj) (l : Cocone (idFunctor J) t)
    (D : Functor J C) : ColimitCocone D := by
  let lj : ∀ j, J.Hom j t := fun j => l.leg j
  have hl : ∀ {j k : J.Obj} (u : J.Hom j k), J.comp u (lj k) = lj j := fun u => l.comm u
  have he : C.comp (D.map (lj t)) (D.map (lj t)) = D.map (lj t) := by rw [← D.map_comp, hl]
  obtain ⟨R, r, s, hsr, hrs⟩ := hs _ he
  refine ⟨R, ⟨fun j => C.comp (D.map (lj j)) r, fun {j k} u => ?_⟩,
    ⟨fun d => C.comp s (d.leg t), fun d j => ?_, fun d f h => ?_⟩⟩
  · rw [← C.comp_assoc, ← D.map_comp, hl]
  · show C.comp (C.comp (D.map (lj j)) r) (C.comp s (d.leg t)) = d.leg j
    rw [C.comp_assoc, ← C.comp_assoc r, hrs, ← C.comp_assoc, ← D.map_comp, hl]
    exact d.comm (lj j)
  · rw [← h t]
    show f = C.comp s (C.comp (C.comp (D.map (lj t)) r) f)
    rw [← hrs, C.comp_assoc r s r, hsr, C.comp_id, ← C.comp_assoc s r f, hsr, C.id_comp]

lemma bfalse (j : Nat) : Nat.beq j (j + 1) = false := by
  cases h : Nat.beq j (j + 1)
  · rfl
  · exact (Nat.succ_ne_self j (Nat.eq_of_beq_eq_true h).symm).elim

lemma idemL (z : Mon2) : mon2Mul Mon2.idem z = Mon2.idem := by cases z <;> rfl

lemma legN (c : Cocone nonSplitChain ()) (j : Nat) : c.leg j = Mon2.idem := by
  have := c.comm (j := j) (k := j + 1) ⟨Nat.le_succ j⟩
  rw [← this]
  exact (congrArg (fun b => mon2Mul (if b = true then Mon2.one else Mon2.idem) (c.leg (j + 1)))
    (bfalse j)).trans (idemL _)

lemma legS (c : Cocone splitChain SplitObj.unitObj) (j : Nat) : c.leg j = Mon2.idem := by
  have := c.comm (j := j) (k := j + 1) ⟨Nat.le_succ j⟩
  rw [← this]
  exact (congrArg (fun b => mon2Mul (if b = true then Mon2.one else Mon2.idem) (c.leg (j + 1)))
    (bfalse j)).trans (idemL _)

def splitHS : HasSplitIdempotents splitIdemCat := fun {A} e _ => by
  cases A
  · cases e
    · exact ⟨SplitObj.unitObj, Mon2.one, Mon2.one, rfl, rfl⟩
    · exact ⟨SplitObj.idemObj, (), (), rfl, rfl⟩
  · exact ⟨SplitObj.idemObj, (), (), rfl, rfl⟩

theorem p5a : HasSplitIdempotents nonSplitCat → False := fun hs => by
  obtain ⟨t, r, s, h1, h2⟩ := hs (A := ()) Mon2.idem rfl
  cases r <;> cases s <;> cases h1 <;> cases h2

theorem p5b : ColimitCocone nonSplitChain → False := fun ⟨a, c, hc⟩ => by
  have h1 := hc.uniq c Mon2.one fun j =>
    (congrArg (fun z => mon2Mul z Mon2.one) (legN c j)).trans (legN c j).symm
  have h2 := hc.uniq c Mon2.idem fun j =>
    (congrArg (fun z => mon2Mul z Mon2.idem) (legN c j)).trans (legN c j).symm
  exact Mon2.noConfusion (h1.trans h2.symm : Mon2.one = Mon2.idem)

def splitCol : ColimitCocone splitChain where
  apex := SplitObj.idemObj
  cocone := ⟨fun _ => (), fun _ => rfl⟩
  isColimit :=
    { factor := fun {B} _ => by cases B <;> exact ()
      factor_comm := fun {B} d j => by
        cases B
        · exact (legS d j).symm
        · rfl
      uniq := fun {B} _ f _ => by cases B <;> rfl }

end P512002

theorem OMA.solution : type_of% @OMA.S_mo_512002.main :=
  ⟨fun D => P512002.p1 D, fun {K C} ⟨hP⟩ {J} ⟨hJ⟩ D => ⟨P512002.p2 hP hJ D⟩,
    fun {J C} D ⟨hs⟩ ⟨sc⟩ => P512002.p3 D hs sc,
    fun {K C} ⟨hs⟩ ⟨hP⟩ ⟨hB⟩ ⟨hpres⟩ => ⟨⟨fun hJ D =>
      Classical.choice (P512002.p3 D hs (hB hJ D (P512002.p2 hP hJ D))).2, hpres⟩⟩,
    P512002.p5a, P512002.p5b, ⟨P512002.splitHS⟩, ⟨P512002.splitCol⟩,
    fun {J} ⟨hF⟩ ⟨hJ⟩ D => match hJ hF (OMA.S_mo_512002.idFunctor _) with
      | ⟨t, l⟩ => ⟨P512002.GL P512002.splitHS t l D⟩⟩
