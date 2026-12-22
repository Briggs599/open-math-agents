import OMAStatements.S_mo_83507

namespace OMA.S_mo_83507.Proof
open OMA.S_mo_83507

def unitGlob : GlobSet where
  cell := fun _ => Unit
  src := fun _ => ()
  tgt := fun _ => ()
  src_src := fun _ => rfl
  tgt_src := fun _ => rfl

def unitGH : GlobHom unitGlob unitGlob where
  onCell := fun _ _ => ()
  map_src := fun _ => rfl
  map_tgt := fun _ => rfl

theorem unitGH_eq (h : GlobHom unitGlob unitGlob) : h = unitGH := by
  cases h with
  | mk f hs ht =>
    have e : f = fun _ _ => () := funext fun _ => funext fun _ => rfl
    subst e
    rfl

def unitEnv : CellularExtensionEnv where
  Obj := PUnit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  glob := fun _ => unitGlob
  globHom := fun _ => unitGH
  globHom_id := fun _ => (unitGH_eq _).symm
  globHom_comp := fun _ _ => (unitGH_eq _).symm
  ext0Obj := fun X _ => X
  ext0Data := fun _ _ =>
    { incl := ()
      genMap := fun _ => ()
      extend := fun _ _ _ => ()
      extend_incl := fun _ _ _ => rfl
      extend_gen := fun _ _ _ _ => rfl
      extend_uniq := fun _ _ _ _ _ _ => rfl }
  extSuccObj := fun Z _ _ _ _ _ => Z
  extSuccInc := fun _ _ _ _ _ _ => ()
  extSuccData := fun _ _ _ _ _ _ =>
    { genMap := fun _ => ()
      genMap_src := fun _ => rfl
      genMap_tgt := fun _ => rfl
      extend := fun _ _ _ _ _ => ()
      extend_inc := fun _ _ _ _ _ => rfl
      extend_gen := fun _ _ _ _ _ _ => rfl
      extend_uniq := fun _ _ _ _ _ _ _ _ => rfl }
  seqColim := fun _ _ =>
    { colimObj := PUnit.unit
      colimIn := fun _ => ()
      colimComm := fun _ => rfl
      desc := fun _ _ _ => ()
      desc_comp := fun _ _ _ _ => rfl
      desc_uniq := fun _ _ _ _ _ => rfl }
  colim_cell_surj := fun _ _ _ _ _ _ _ _ _ _ y => ⟨(), rfl⟩
  colim_cell_inj := fun _ _ _ _ _ _ _ _ _ _ x₁ x₂ _ => rfl

theorem part2 : ∃ E : CellularExtensionEnv, ∃ X : E.Obj, ∀ n : Nat, Nonempty ((E.glob X).cell n) :=
  ⟨unitEnv, PUnit.unit, fun _ => ⟨()⟩⟩

end OMA.S_mo_83507.Proof

namespace OMA.S_mo_83507.Proof
open OMA.S_mo_83507

section Res
variable (E : CellularExtensionEnv) {X Y : E.Obj} (f : E.Hom X Y)

structure Stg (E : CellularExtensionEnv) (Y : E.Obj) where
  Z : E.Obj
  p : E.Hom Z Y

structure Gen (E : CellularExtensionEnv) (Y : E.Obj) (Z : E.Obj) (p : E.Hom Z Y) (n : Nat) where
  u : (E.glob Z).cell n
  v : (E.glob Z).cell n
  par : Parallel (E.glob Z) u v
  y : (E.glob Y).cell (n + 1)
  hs : (E.glob Y).src y = (E.globHom p).onCell n u
  ht : (E.glob Y).tgt y = (E.globHom p).onCell n v

def stage : Nat → Stg E Y
  | 0 => ⟨E.ext0Obj X ((E.glob Y).cell 0),
      (E.ext0Data X ((E.glob Y).cell 0)).extend Y f (fun s => s)⟩
  | n + 1 =>
    let S := stage n
    ⟨E.extSuccObj S.Z n (Gen E Y S.Z S.p n) (fun a => a.u) (fun a => a.v) (fun a => a.par),
      (E.extSuccData S.Z n (Gen E Y S.Z S.p n) (fun a => a.u) (fun a => a.v) (fun a => a.par)).extend
        Y S.p (fun a => a.y) (fun a => a.hs) (fun a => a.ht)⟩

def resPoly : RelPolygraph E X where
  gen0 := (E.glob Y).cell 0
  obj := fun n => (stage E f n).Z
  inc := fun n => E.extSuccInc (stage E f n).Z n (Gen E Y (stage E f n).Z (stage E f n).p n)
    (fun a => a.u) (fun a => a.v) (fun a => a.par)
  gen := fun n => Gen E Y (stage E f n).Z (stage E f n).p n
  srcGen := fun _ a => a.u
  tgtGen := fun _ a => a.v
  parGen := fun _ a => a.par
  ext0 := E.ext0Data X ((E.glob Y).cell 0)
  extSucc := fun n => E.extSuccData (stage E f n).Z n (Gen E Y (stage E f n).Z (stage E f n).p n)
    (fun a => a.u) (fun a => a.v) (fun a => a.par)

theorem stage_compat (n : Nat) :
    E.comp ((resPoly E f).inc n) (stage E f (n + 1)).p = (stage E f n).p :=
  (E.extSuccData (stage E f n).Z n (Gen E Y (stage E f n).Z (stage E f n).p n)
    (fun a => a.u) (fun a => a.v) (fun a => a.par)).extend_inc Y (stage E f n).p (fun a => a.y)
    (fun a => a.hs) (fun a => a.ht)

def resProj : E.Hom (resPoly E f).realize Y :=
  (E.seqColim (resPoly E f).obj (resPoly E f).inc).desc Y (fun n => (stage E f n).p)
    (stage_compat E f)

theorem res_factors : E.comp (resPoly E f).cobaseIncl (resProj E f) = f :=
  (E.comp_assoc _ _ _).trans
    ((congrArg (fun z => E.comp (resPoly E f).ext0.incl z)
      ((E.seqColim (resPoly E f).obj (resPoly E f).inc).desc_comp Y (fun n => (stage E f n).p)
        (stage_compat E f) 0)).trans
      ((E.ext0Data X ((E.glob Y).cell 0)).extend_incl Y f (fun s => s)))

def resFact : RelPolyFactorization f := ⟨resPoly E f, resProj E f, res_factors E f⟩

end Res

end OMA.S_mo_83507.Proof

namespace OMA.S_mo_83507.Proof
open OMA.S_mo_83507

section Triv
variable (E : CellularExtensionEnv) {X Y : E.Obj} (f : E.Hom X Y)

theorem comp_cell {A B C : E.Obj} (a : E.Hom A B) (b : E.Hom B C) (m : Nat) (x : (E.glob A).cell m) :
    (E.globHom (E.comp a b)).onCell m x = (E.globHom b).onCell m ((E.globHom a).onCell m x) :=
  congrArg (fun g => g.onCell m x) (E.globHom_comp a b)

theorem projCell (n m : Nat) (x : (E.glob ((resPoly E f).obj n)).cell m) :
    (E.globHom (resProj E f)).onCell m
      ((E.globHom ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimIn n)).onCell m x) =
    (E.globHom (stage E f n).p).onCell m x :=
  (comp_cell E _ _ m x).symm.trans (congrArg (fun h => (E.globHom h).onCell m x)
    ((E.seqColim (resPoly E f).obj (resPoly E f).inc).desc_comp Y (fun n => (stage E f n).p)
      (stage_compat E f) n))

theorem colimCell (n m : Nat) (x : (E.glob ((resPoly E f).obj n)).cell m) :
    (E.globHom ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimIn (n + 1))).onCell m
      ((E.globHom ((resPoly E f).inc n)).onCell m x) =
    (E.globHom ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimIn n)).onCell m x :=
  (comp_cell E _ _ m x).symm.trans (congrArg (fun h => (E.globHom h).onCell m x)
    ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimComm n))

theorem res_triv : IsTrivialFibration (E.globHom (resProj E f)) := by
  constructor
  · intro y
    exact ⟨(E.globHom ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimIn 0)).onCell 0
      ((E.ext0Data X ((E.glob Y).cell 0)).genMap y),
      (projCell E f 0 0 _).trans ((E.ext0Data X ((E.glob Y).cell 0)).extend_gen Y f (fun s => s) y)⟩
  · intro n u v hpar y hs ht
    obtain ⟨u', hu'⟩ := E.colim_cell_surj (resPoly E f).obj (resPoly E f).inc (resPoly E f).gen
      (resPoly E f).srcGen (resPoly E f).tgtGen (resPoly E f).parGen (resPoly E f).extSucc n n
      (Nat.le_refl n) u
    obtain ⟨v', hv'⟩ := E.colim_cell_surj (resPoly E f).obj (resPoly E f).inc (resPoly E f).gen
      (resPoly E f).srcGen (resPoly E f).tgtGen (resPoly E f).parGen (resPoly E f).extSucc n n
      (Nat.le_refl n) v
    have par' : Parallel (E.glob ((resPoly E f).obj n)) u' v' := by
      cases n with
      | zero => trivial
      | succ m =>
        obtain ⟨h1, h2⟩ := hpar
        have inj := E.colim_cell_inj (resPoly E f).obj (resPoly E f).inc (resPoly E f).gen
          (resPoly E f).srcGen (resPoly E f).tgtGen (resPoly E f).parGen (resPoly E f).extSucc m (m + 1)
          (Nat.le_succ m)
        constructor
        · apply inj
          rw [← (E.globHom ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimIn (m + 1))).map_src,
            ← (E.globHom ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimIn (m + 1))).map_src, hu', hv']
          exact h1
        · apply inj
          rw [← (E.globHom ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimIn (m + 1))).map_tgt,
            ← (E.globHom ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimIn (m + 1))).map_tgt, hu', hv']
          exact h2
    let a : (resPoly E f).gen n :=
      ⟨u', v', par', y, hs.trans ((congrArg _ hu'.symm).trans (projCell E f n n u')),
        ht.trans ((congrArg _ hv'.symm).trans (projCell E f n n v'))⟩
    refine ⟨(E.globHom ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimIn (n + 1))).onCell (n + 1)
      (((resPoly E f).extSucc n).genMap a), ?_, ?_, ?_⟩
    · exact ((E.globHom ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimIn (n + 1))).map_src _).trans
        ((congrArg _ (((resPoly E f).extSucc n).genMap_src a)).trans ((colimCell E f n n u').trans hu'))
    · exact ((E.globHom ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimIn (n + 1))).map_tgt _).trans
        ((congrArg _ (((resPoly E f).extSucc n).genMap_tgt a)).trans ((colimCell E f n n v').trans hv'))
    · exact (projCell E f (n + 1) (n + 1) _).trans
        (((resPoly E f).extSucc n).extend_gen Y (stage E f n).p (fun a => a.y) (fun a => a.hs)
          (fun a => a.ht) a)

end Triv

end OMA.S_mo_83507.Proof

namespace OMA.S_mo_83507.Proof
open OMA.S_mo_83507

section Univ
variable (E : CellularExtensionEnv) {X Y : E.Obj} (f : E.Hom X Y) (F : RelPolyFactorization f)

def qn (n : Nat) : E.Hom (F.poly.obj n) Y :=
  E.comp ((E.seqColim F.poly.obj F.poly.inc).colimIn n) F.proj

theorem qn_comm (n : Nat) : E.comp (F.poly.inc n) (qn E f F (n + 1)) = qn E f F n :=
  (E.comp_assoc _ _ _).symm.trans
    (congrArg (fun z => E.comp z F.proj) ((E.seqColim F.poly.obj F.poly.inc).colimComm n))

theorem qn0_incl : E.comp F.poly.ext0.incl (qn E f F 0) = f :=
  (E.comp_assoc _ _ _).symm.trans F.factors

theorem glob_par {A B : E.Obj} (h : E.Hom A B) : ∀ (n : Nat) (u v : (E.glob A).cell n),
    Parallel (E.glob A) u v → Parallel (E.glob B) ((E.globHom h).onCell n u) ((E.globHom h).onCell n v)
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨h1, h2⟩ => ⟨by rw [(E.globHom h).map_src, (E.globHom h).map_src, h1],
      by rw [(E.globHom h).map_tgt, (E.globHom h).map_tgt, h2]⟩

def mg0 (a : F.poly.gen0) : (resPoly E f).gen0 :=
  (E.globHom (qn E f F 0)).onCell 0 (F.poly.ext0.genMap a)

theorem src_qgen (n : Nat) (a : F.poly.gen n) :
    (E.glob Y).src ((E.globHom (qn E f F (n + 1))).onCell (n + 1) ((F.poly.extSucc n).genMap a)) =
      (E.globHom (qn E f F n)).onCell n (F.poly.srcGen n a) := by
  rw [(E.globHom _).map_src, (F.poly.extSucc n).genMap_src]
  exact (comp_cell E _ _ n _).symm.trans (congrArg (fun z => (E.globHom z).onCell n (F.poly.srcGen n a)) (qn_comm E f F n))

theorem tgt_qgen (n : Nat) (a : F.poly.gen n) :
    (E.glob Y).tgt ((E.globHom (qn E f F (n + 1))).onCell (n + 1) ((F.poly.extSucc n).genMap a)) =
      (E.globHom (qn E f F n)).onCell n (F.poly.tgtGen n a) := by
  rw [(E.globHom _).map_tgt, (F.poly.extSucc n).genMap_tgt]
  exact (comp_cell E _ _ n _).symm.trans (congrArg (fun z => (E.globHom z).onCell n (F.poly.tgtGen n a)) (qn_comm E f F n))

def mgS (n : Nat) (h : E.Hom (F.poly.obj n) ((resPoly E f).obj n))
    (hinv : E.comp h (stage E f n).p = qn E f F n) (a : F.poly.gen n) : (resPoly E f).gen n :=
  ⟨(E.globHom h).onCell n (F.poly.srcGen n a), (E.globHom h).onCell n (F.poly.tgtGen n a),
    glob_par E h n _ _ (F.poly.parGen n a),
    (E.globHom (qn E f F (n + 1))).onCell (n + 1) ((F.poly.extSucc n).genMap a),
    by rw [src_qgen, ← hinv]; exact comp_cell E h _ n _,
    by rw [tgt_qgen, ← hinv]; exact comp_cell E h _ n _⟩

end Univ

end OMA.S_mo_83507.Proof

namespace OMA.S_mo_83507.Proof
open OMA.S_mo_83507

section Univ2
variable (E : CellularExtensionEnv) {X Y : E.Obj} (f : E.Hom X Y) (F : RelPolyFactorization f)

theorem uniq0 (x1 x2 : E.Hom (F.poly.obj 0) Y)
    (h1 : E.comp F.poly.ext0.incl x1 = f) (h2 : E.comp F.poly.ext0.incl x2 = f)
    (g1 : ∀ a, (E.globHom x1).onCell 0 (F.poly.ext0.genMap a) = mg0 E f F a)
    (g2 : ∀ a, (E.globHom x2).onCell 0 (F.poly.ext0.genMap a) = mg0 E f F a) : x1 = x2 :=
  (F.poly.ext0.extend_uniq Y f (mg0 E f F) x1 h1 g1).trans
    (F.poly.ext0.extend_uniq Y f (mg0 E f F) x2 h2 g2).symm

theorem uniqS (n : Nat) (x1 x2 : E.Hom (F.poly.obj (n + 1)) Y)
    (h1 : E.comp (F.poly.inc n) x1 = qn E f F n) (h2 : E.comp (F.poly.inc n) x2 = qn E f F n)
    (g1 : ∀ a, (E.globHom x1).onCell (n + 1) ((F.poly.extSucc n).genMap a) =
      (E.globHom (qn E f F (n + 1))).onCell (n + 1) ((F.poly.extSucc n).genMap a))
    (g2 : ∀ a, (E.globHom x2).onCell (n + 1) ((F.poly.extSucc n).genMap a) =
      (E.globHom (qn E f F (n + 1))).onCell (n + 1) ((F.poly.extSucc n).genMap a)) : x1 = x2 :=
  ((F.poly.extSucc n).extend_uniq Y (qn E f F n) _ (src_qgen E f F n) (tgt_qgen E f F n) x1 h1 g1).trans
    ((F.poly.extSucc n).extend_uniq Y (qn E f F n) _ (src_qgen E f F n) (tgt_qgen E f F n) x2 h2 g2).symm

def alphaStage : (n : Nat) →
    {h : E.Hom (F.poly.obj n) ((resPoly E f).obj n) // E.comp h (stage E f n).p = qn E f F n}
  | 0 =>
    ⟨F.poly.ext0.extend ((resPoly E f).obj 0) (resPoly E f).ext0.incl
        (fun a => (resPoly E f).ext0.genMap (mg0 E f F a)), by
      apply uniq0 E f F
      · exact (E.comp_assoc _ _ _).symm.trans
          ((congrArg (fun z => E.comp z (stage E f 0).p) (F.poly.ext0.extend_incl _ _ _)).trans
            ((E.ext0Data X ((E.glob Y).cell 0)).extend_incl Y f (fun s => s)))
      · exact qn0_incl E f F
      · intro a
        exact (comp_cell E _ (stage E f 0).p 0 _).trans
          ((congrArg (fun z => (E.globHom (stage E f 0).p).onCell 0 z) (F.poly.ext0.extend_gen _ _ _ a)).trans
            ((E.ext0Data X ((E.glob Y).cell 0)).extend_gen Y f (fun s => s) (mg0 E f F a)))
      · intro a; rfl⟩
  | n + 1 =>
    let A := alphaStage n
    ⟨(F.poly.extSucc n).extend ((resPoly E f).obj (n + 1)) (E.comp A.1 ((resPoly E f).inc n))
        (fun a => ((resPoly E f).extSucc n).genMap (mgS E f F n A.1 A.2 a))
        (fun a => (((resPoly E f).extSucc n).genMap_src (mgS E f F n A.1 A.2 a)).trans
          (comp_cell E A.1 ((resPoly E f).inc n) n (F.poly.srcGen n a)).symm)
        (fun a => (((resPoly E f).extSucc n).genMap_tgt (mgS E f F n A.1 A.2 a)).trans
          (comp_cell E A.1 ((resPoly E f).inc n) n (F.poly.tgtGen n a)).symm), by
      apply uniqS E f F n
      · exact (E.comp_assoc _ _ _).symm.trans
          ((congrArg (fun z => E.comp z (stage E f (n + 1)).p) ((F.poly.extSucc n).extend_inc _ _ _ _ _)).trans
            ((E.comp_assoc _ _ _).trans ((congrArg (fun z => E.comp A.1 z) (stage_compat E f n)).trans A.2)))
      · exact qn_comm E f F n
      · intro a
        exact (comp_cell E _ (stage E f (n + 1)).p (n + 1) _).trans
          ((congrArg (fun z => (E.globHom (stage E f (n + 1)).p).onCell (n + 1) z)
            ((F.poly.extSucc n).extend_gen _ _ _ _ _ a)).trans
            (((resPoly E f).extSucc n).extend_gen Y (stage E f n).p (fun a => a.y) (fun a => a.hs)
              (fun a => a.ht) (mgS E f F n A.1 A.2 a)))
      · intro a; rfl⟩

end Univ2

end OMA.S_mo_83507.Proof

namespace OMA.S_mo_83507.Proof
open OMA.S_mo_83507

section Univ3
variable (E : CellularExtensionEnv) {X Y : E.Obj} (f : E.Hom X Y) (F : RelPolyFactorization f)

def alphaHom : RelPolyHom F.poly (resPoly E f) where
  mapGen0 := mg0 E f F
  mapGen := fun n a => mgS E f F n (alphaStage E f F n).1 (alphaStage E f F n).2 a
  stageHom := fun n => (alphaStage E f F n).1
  stage0_incl := F.poly.ext0.extend_incl _ _ _
  stage0_gen := fun a => F.poly.ext0.extend_gen _ _ _ a
  stage_comm := fun n => (F.poly.extSucc n).extend_inc _ _ _ _ _
  stage_src := fun _ _ => rfl
  stage_tgt := fun _ _ => rfl
  stage_gen := fun n a => (F.poly.extSucc n).extend_gen _ _ _ _ _ a

theorem realize_comp {P Q : RelPolygraph E X} (β : RelPolyHom P Q) (n : Nat) :
    E.comp ((E.seqColim P.obj P.inc).colimIn n) β.realizeHom =
      E.comp (β.stageHom n) ((E.seqColim Q.obj Q.inc).colimIn n) :=
  (E.seqColim P.obj P.inc).desc_comp _ _ _ n

theorem resProj_comp (n : Nat) :
    E.comp ((E.seqColim (resPoly E f).obj (resPoly E f).inc).colimIn n) (resProj E f) = (stage E f n).p :=
  (E.seqColim (resPoly E f).obj (resPoly E f).inc).desc_comp Y (fun n => (stage E f n).p) (stage_compat E f) n

theorem stage_inv (β : RelPolyHom F.poly (resPoly E f))
    (hβ : E.comp β.realizeHom (resProj E f) = F.proj) (n : Nat) :
    E.comp (β.stageHom n) (stage E f n).p = qn E f F n :=
  (congrArg (fun z => E.comp (β.stageHom n) z) (resProj_comp E f n)).symm.trans
    ((E.comp_assoc _ _ _).symm.trans
      ((congrArg (fun z => E.comp z (resProj E f)) (realize_comp E β n).symm).trans
        ((E.comp_assoc _ _ _).trans
          (congrArg (fun z => E.comp ((E.seqColim F.poly.obj F.poly.inc).colimIn n) z) hβ))))

theorem alpha_eq : E.comp (alphaHom E f F).realizeHom (resProj E f) = F.proj := by
  have hc : ∀ n, E.comp (F.poly.inc n) (qn E f F (n + 1)) = qn E f F n := qn_comm E f F
  refine ((E.seqColim F.poly.obj F.poly.inc).desc_uniq Y (qn E f F) hc _ ?_).trans
    ((E.seqColim F.poly.obj F.poly.inc).desc_uniq Y (qn E f F) hc F.proj (fun _ => rfl)).symm
  intro n
  exact (E.comp_assoc _ _ _).symm.trans
    ((congrArg (fun z => E.comp z (resProj E f)) (realize_comp E (alphaHom E f F) n)).trans
      ((E.comp_assoc _ _ _).trans
        ((congrArg (fun z => E.comp ((alphaHom E f F).stageHom n) z) (resProj_comp E f n)).trans
          (alphaStage E f F n).2)))

theorem gen_ext {Z : E.Obj} {p : E.Hom Z Y} {n : Nat} (a b : Gen E Y Z p n)
    (hu : a.u = b.u) (hv : a.v = b.v) (hy : a.y = b.y) : a = b := by
  cases a; cases b
  simp only at hu hv hy
  subst hu hv hy
  rfl

theorem rph_ext {P Q : RelPolygraph E X} (α β : RelPolyHom P Q) (h0 : α.mapGen0 = β.mapGen0)
    (h1 : α.mapGen = β.mapGen) (h2 : α.stageHom = β.stageHom) : α = β := by
  cases α; cases β
  simp only at h0 h1 h2
  subst h0 h1 h2
  rfl

end Univ3

end OMA.S_mo_83507.Proof

namespace OMA.S_mo_83507.Proof
open OMA.S_mo_83507

section Univ4
variable (E : CellularExtensionEnv) {X Y : E.Obj} (f : E.Hom X Y) (F : RelPolyFactorization f)

theorem alpha_uniq (β : RelPolyHom F.poly (resPoly E f))
    (hβ : E.comp β.realizeHom (resProj E f) = F.proj) : β = alphaHom E f F := by
  have hinv := stage_inv E f F β hβ
  have p0gen : ∀ b : (resPoly E f).gen0,
      (E.globHom (stage E f 0).p).onCell 0 ((resPoly E f).ext0.genMap b) = b :=
    (E.ext0Data X ((E.glob Y).cell 0)).extend_gen Y f (fun s => s)
  have h0 : β.mapGen0 = mg0 E f F := funext fun a =>
    (p0gen _).symm.trans
      ((congrArg (fun z => (E.globHom (stage E f 0).p).onCell 0 z) (β.stage0_gen a).symm).trans
        ((comp_cell E _ _ 0 _).symm.trans
          (congrArg (fun z => (E.globHom z).onCell 0 (F.poly.ext0.genMap a)) (hinv 0))))
  have hmg : ∀ n, β.stageHom n = (alphaStage E f F n).1 → ∀ a,
      β.mapGen n a = mgS E f F n (alphaStage E f F n).1 (alphaStage E f F n).2 a := by
    intro n hn a
    apply gen_ext
    · exact (β.stage_src n a).trans (congrArg (fun z => (E.globHom z).onCell n (F.poly.srcGen n a)) hn)
    · exact (β.stage_tgt n a).trans (congrArg (fun z => (E.globHom z).onCell n (F.poly.tgtGen n a)) hn)
    · exact (((resPoly E f).extSucc n).extend_gen Y (stage E f n).p (fun a => a.y) (fun a => a.hs)
          (fun a => a.ht) (β.mapGen n a)).symm.trans
        ((congrArg (fun z => (E.globHom (stage E f (n + 1)).p).onCell (n + 1) z) (β.stage_gen n a).symm).trans
          ((comp_cell E _ _ (n + 1) _).symm.trans
            (congrArg (fun z => (E.globHom z).onCell (n + 1) ((F.poly.extSucc n).genMap a)) (hinv (n + 1)))))
  have hst : ∀ n, β.stageHom n = (alphaStage E f F n).1 := by
    intro n
    induction n with
    | zero =>
      exact F.poly.ext0.extend_uniq _ _ _ _ β.stage0_incl
        (fun a => (β.stage0_gen a).trans (congrArg _ (congrFun h0 a)))
    | succ n ih =>
      exact (F.poly.extSucc n).extend_uniq _ _ _ _ _ _
        ((β.stage_comm n).trans (congrArg (fun z => E.comp z ((resPoly E f).inc n)) ih))
        (fun a => (β.stage_gen n a).trans (congrArg _ (hmg n ih a)))
  exact rph_ext E β (alphaHom E f F) h0 (funext fun n => funext fun a => hmg n (hst n) a) (funext hst)

end Univ4

end OMA.S_mo_83507.Proof

namespace OMA.S_mo_83507.Proof
open OMA.S_mo_83507

section Funct
variable (E : CellularExtensionEnv) {X : E.Obj}

def factG {Y Y' : E.Obj} {f : E.Hom X Y} {f' : E.Hom X Y'} (g : E.Hom Y Y') (hg : E.comp f g = f') :
    RelPolyFactorization f' :=
  ⟨resPoly E f, E.comp (resProj E f) g,
    (E.comp_assoc _ _ _).symm.trans ((congrArg (fun z => E.comp z g) (res_factors E f)).trans hg)⟩

def mapRes {Y Y' : E.Obj} {f : E.Hom X Y} {f' : E.Hom X Y'} (g : E.Hom Y Y') (hg : E.comp f g = f') :
    RelPolyHom (resPoly E f) (resPoly E f') :=
  alphaHom E f' (factG E g hg)

theorem realize_id (P : RelPolygraph E X) : (relPolyId P).realizeHom = E.id P.realize :=
  ((E.seqColim P.obj P.inc).desc_uniq _ (fun n => E.comp (E.id (P.obj n)) ((E.seqColim P.obj P.inc).colimIn n))
    (fun n => by rw [E.id_comp, E.id_comp]; exact (E.seqColim P.obj P.inc).colimComm n)
    (E.id P.realize) (fun n => (E.comp_id _).trans (E.id_comp _).symm)).symm

theorem realize_comp2 {P Q R : RelPolygraph E X} (a : RelPolyHom P Q) (b : RelPolyHom Q R) :
    (relPolyComp a b).realizeHom = E.comp a.realizeHom b.realizeHom :=
  ((E.seqColim P.obj P.inc).desc_uniq _ _ _ (E.comp a.realizeHom b.realizeHom) (fun n =>
    (E.comp_assoc _ _ _).symm.trans
      ((congrArg (fun z => E.comp z b.realizeHom) (realize_comp E a n)).trans
        ((E.comp_assoc _ _ _).trans
          ((congrArg (fun z => E.comp (a.stageHom n) z) (realize_comp E b n)).trans
            (E.comp_assoc _ _ _).symm))))).symm

theorem map_id {Y : E.Obj} (f : E.Hom X Y) :
    mapRes E (E.id Y) (E.comp_id f) = relPolyId (resPoly E f) :=
  (alpha_uniq E f (factG E (E.id Y) (E.comp_id f)) (relPolyId (resPoly E f))
    ((congrArg (fun z => E.comp z (resProj E f)) (realize_id E (resPoly E f))).trans
      ((E.id_comp _).trans (E.comp_id _).symm))).symm

theorem map_comp {Y₁ Y₂ Y₃ : E.Obj} {f₁ : E.Hom X Y₁} {f₂ : E.Hom X Y₂} {f₃ : E.Hom X Y₃}
    (g₁ : E.Hom Y₁ Y₂) (g₂ : E.Hom Y₂ Y₃) (h₁ : E.comp f₁ g₁ = f₂) (h₂ : E.comp f₂ g₂ = f₃)
    (h : E.comp f₁ (E.comp g₁ g₂) = f₃) :
    mapRes E (E.comp g₁ g₂) h = relPolyComp (mapRes E g₁ h₁) (mapRes E g₂ h₂) := by
  refine (alpha_uniq E f₃ (factG E (E.comp g₁ g₂) h) _ ?_).symm
  have e1 := alpha_eq E f₂ (factG E g₁ h₁)
  have e2 := alpha_eq E f₃ (factG E g₂ h₂)
  exact (congrArg (fun z => E.comp z (resProj E f₃)) (realize_comp2 E _ _)).trans
    ((E.comp_assoc _ _ _).trans
      ((congrArg (fun z => E.comp (mapRes E g₁ h₁).realizeHom z) e2).trans
        ((E.comp_assoc _ _ _).symm.trans
          ((congrArg (fun z => E.comp z g₂) e1).trans (E.comp_assoc _ _ _)))))

theorem part1 : ∀ (X : E.Obj),
      ∃ (res : ∀ {Y : E.Obj} (f : E.Hom X Y), RelPolyFactorization f),
        (∀ {Y : E.Obj} (f : E.Hom X Y),
          IsTrivialFibration (E.globHom (res f).proj)) ∧
        (∀ {Y : E.Obj} (f : E.Hom X Y) (F : RelPolyFactorization f),
          ∃ α : RelPolyHom F.poly (res f).poly,
            E.comp α.realizeHom (res f).proj = F.proj ∧
            ∀ β : RelPolyHom F.poly (res f).poly,
              E.comp β.realizeHom (res f).proj = F.proj → β = α) ∧
        (∃ (map : ∀ {Y Y' : E.Obj} {f : E.Hom X Y} {f' : E.Hom X Y'} (g : E.Hom Y Y'),
              E.comp f g = f' → RelPolyHom (res f).poly (res f').poly),
          (∀ {Y Y' : E.Obj} {f : E.Hom X Y} {f' : E.Hom X Y'}
            (g : E.Hom Y Y') (hg : E.comp f g = f'),
            E.comp (map g hg).realizeHom (res f').proj = E.comp (res f).proj g) ∧
          (∀ {Y : E.Obj} (f : E.Hom X Y),
            map (E.id Y) (E.comp_id f) = relPolyId (res f).poly) ∧
          (∀ {Y₁ Y₂ Y₃ : E.Obj} {f₁ : E.Hom X Y₁} {f₂ : E.Hom X Y₂} {f₃ : E.Hom X Y₃}
            (g₁ : E.Hom Y₁ Y₂) (g₂ : E.Hom Y₂ Y₃)
            (h₁ : E.comp f₁ g₁ = f₂) (h₂ : E.comp f₂ g₂ = f₃),
            map (E.comp g₁ g₂) (by rw [← E.comp_assoc, h₁, h₂]) =
              relPolyComp (map g₁ h₁) (map g₂ h₂))) := by
  intro X
  refine ⟨fun f => resFact E f, fun f => res_triv E f,
    fun f F => ⟨alphaHom E f F, alpha_eq E f F, fun β hβ => alpha_uniq E f F β hβ⟩,
    ⟨fun g hg => mapRes E g hg, fun g hg => alpha_eq E _ (factG E g hg), fun f => map_id E f,
      fun g₁ g₂ h₁ h₂ => map_comp E g₁ g₂ h₁ h₂ _⟩⟩

end Funct

end OMA.S_mo_83507.Proof

open OMA.S_mo_83507 OMA.S_mo_83507.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_83507.main :=
  ⟨fun E X => part1 E X, part2⟩
