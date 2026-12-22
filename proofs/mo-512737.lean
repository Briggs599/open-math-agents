import OMAStatements.S_mo_512737

namespace OMA.S_mo_512737

section G1
variable {C : SmallCat}

theorem u_assoc {A B D E : C.Obj} (t : ZigZag C D E) (s : ZigZag C B D) (r : ZigZag C A B) :
    zzComp (zzComp t s) r = zzComp t (zzComp s r) := by
  induction t with
  | nil => rfl
  | fwd f t0 ih => exact congrArg (ZigZag.fwd f) ih
  | bwd f t0 ih => exact congrArg (ZigZag.bwd f) ih

theorem u_nil {A B : C.Obj} (r : ZigZag C A B) : zzComp r (ZigZag.nil A) = r := by
  induction r with
  | nil => rfl
  | fwd f r0 ih => exact congrArg (ZigZag.fwd f) ih
  | bwd f r0 ih => exact congrArg (ZigZag.bwd f) ih

theorem u_right {A B D : C.Obj} (t : ZigZag C B D) {r1 r2 : ZigZag C A B}
    (h : Pi1Rel C r1 r2) : Pi1Rel C (zzComp t r1) (zzComp t r2) := by
  induction t with
  | nil => exact h
  | fwd k t0 ih => exact Pi1Rel.congrFwd k ih
  | bwd k t0 ih => exact Pi1Rel.congrBwd k ih

theorem u_left {A B D : C.Obj} {r1 r2 : ZigZag C B D} (s : ZigZag C A B)
    (h : Pi1Rel C r1 r2) : Pi1Rel C (zzComp r1 s) (zzComp r2 s) := by
  induction h with
  | refl _ => exact Pi1Rel.refl _
  | symm _ ih => exact Pi1Rel.symm ih
  | trans _ _ ih1 ih2 => exact Pi1Rel.trans ih1 ih2
  | congrFwd f _ ih => exact Pi1Rel.congrFwd f ih
  | congrBwd f _ ih => exact Pi1Rel.congrBwd f ih
  | id_elim r => exact Pi1Rel.id_elim (zzComp r s)
  | comp_law g f r => exact Pi1Rel.comp_law g f (zzComp r s)
  | invL f r => exact Pi1Rel.invL f (zzComp r s)
  | invR f r => exact Pi1Rel.invR f (zzComp r s)

theorem u_invl {A B : C.Obj} (p : ZigZag C A B) : Pi1Rel C (zzComp (zzInv p) p) (ZigZag.nil A) := by
  induction p with
  | nil => exact Pi1Rel.refl _
  | fwd f p0 ih =>
    show Pi1Rel C (zzComp (zzComp (zzInv p0) (ZigZag.bwd f (ZigZag.nil _))) (ZigZag.fwd f p0)) _
    rw [u_assoc]
    exact Pi1Rel.trans (u_right (zzInv p0) (Pi1Rel.invL f p0)) ih
  | bwd f p0 ih =>
    show Pi1Rel C (zzComp (zzComp (zzInv p0) (ZigZag.fwd f (ZigZag.nil _))) (ZigZag.bwd f p0)) _
    rw [u_assoc]
    exact Pi1Rel.trans (u_right (zzInv p0) (Pi1Rel.invR f p0)) ih

theorem u_invr {A B : C.Obj} (p : ZigZag C A B) : Pi1Rel C (zzComp p (zzInv p)) (ZigZag.nil B) := by
  induction p with
  | nil => exact Pi1Rel.refl _
  | fwd f p0 ih =>
    show Pi1Rel C (ZigZag.fwd f (zzComp p0 (zzComp (zzInv p0) (ZigZag.bwd f (ZigZag.nil _))))) _
    rw [← u_assoc]
    have h1 := u_left (ZigZag.bwd f (ZigZag.nil _)) ih
    exact Pi1Rel.trans (Pi1Rel.congrFwd f h1) (Pi1Rel.invR f _)
  | bwd f p0 ih =>
    show Pi1Rel C (ZigZag.bwd f (zzComp p0 (zzComp (zzInv p0) (ZigZag.fwd f (ZigZag.nil _))))) _
    rw [← u_assoc]
    have h1 := u_left (ZigZag.fwd f (ZigZag.nil _)) ih
    exact Pi1Rel.trans (Pi1Rel.congrBwd f h1) (Pi1Rel.invL f _)

theorem u_pc_assoc {A B D E : C.Obj} (x : Pi1 C D E) (y : Pi1 C B D) (z : Pi1 C A B) :
    pi1Comp (pi1Comp x y) z = pi1Comp x (pi1Comp y z) := by
  induction x using Quot.ind with
  | _ t => induction y using Quot.ind with
    | _ s => induction z using Quot.ind with
      | _ r => exact congrArg (Quot.mk _) (u_assoc t s r)

theorem u_pc_idl {A B : C.Obj} (x : Pi1 C A B) : pi1Comp (pi1Id C B) x = x := by
  induction x using Quot.ind with
  | _ t => rfl

theorem u_pc_idr {A B : C.Obj} (x : Pi1 C A B) : pi1Comp x (pi1Id C A) = x := by
  induction x using Quot.ind with
  | _ t => exact congrArg (Quot.mk _) (u_nil t)

theorem u_pc_invl {A B : C.Obj} (x : Pi1 C A B) : pi1Comp (pi1Inv x) x = pi1Id C A := by
  induction x using Quot.ind with
  | _ t => exact Quot.sound (u_invl t)

theorem u_pc_invr {A B : C.Obj} (x : Pi1 C A B) : pi1Comp x (pi1Inv x) = pi1Id C B := by
  induction x using Quot.ind with
  | _ t => exact Quot.sound (u_invr t)

theorem u_ofHom_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    pi1OfHom (C.comp g f) = pi1Comp (pi1OfHom g) (pi1OfHom f) :=
  Quot.sound (Pi1Rel.comp_law g f (ZigZag.nil X))

theorem u_ofHom_id (X : C.Obj) : pi1OfHom (C.id X) = pi1Id C X :=
  Quot.sound (Pi1Rel.id_elim (ZigZag.nil X))

end G1

section T1
variable (C : StrictMonCat)

def u_wR (X : C.Obj) {A B : C.Obj} (p : ZigZag C.toSmallCat A B) :
    ZigZag C.toSmallCat (C.tensorObj A X) (C.tensorObj B X) :=
  match p with
  | ZigZag.nil _ => ZigZag.nil _
  | ZigZag.fwd f p0 => ZigZag.fwd (C.tensorHom f (C.id X)) (u_wR X p0)
  | ZigZag.bwd f p0 => ZigZag.bwd (C.tensorHom f (C.id X)) (u_wR X p0)

def u_wL (X : C.Obj) {A B : C.Obj} (p : ZigZag C.toSmallCat A B) :
    ZigZag C.toSmallCat (C.tensorObj X A) (C.tensorObj X B) :=
  match p with
  | ZigZag.nil _ => ZigZag.nil _
  | ZigZag.fwd f p0 => ZigZag.fwd (C.tensorHom (C.id X) f) (u_wL X p0)
  | ZigZag.bwd f p0 => ZigZag.bwd (C.tensorHom (C.id X) f) (u_wL X p0)

theorem u_idid (A : C.Obj) : C.comp (C.id A) (C.id A) = C.id A := C.id_comp _

theorem u_tR_comp {A B D : C.Obj} (X : C.Obj) (g : C.Hom B D) (f : C.Hom A B) :
    C.tensorHom (C.comp g f) (C.id X) = C.comp (C.tensorHom g (C.id X)) (C.tensorHom f (C.id X)) := by
  rw [← C.tensor_comp, u_idid]

theorem u_tL_comp {A B D : C.Obj} (X : C.Obj) (g : C.Hom B D) (f : C.Hom A B) :
    C.tensorHom (C.id X) (C.comp g f) = C.comp (C.tensorHom (C.id X) g) (C.tensorHom (C.id X) f) := by
  rw [← C.tensor_comp, u_idid]

theorem u_wR_rel (X : C.Obj) {A B : C.Obj} {p q : ZigZag C.toSmallCat A B}
    (h : Pi1Rel C.toSmallCat p q) : Pi1Rel C.toSmallCat (u_wR C X p) (u_wR C X q) := by
  induction h with
  | refl _ => exact Pi1Rel.refl _
  | symm _ ih => exact Pi1Rel.symm ih
  | trans _ _ ih1 ih2 => exact Pi1Rel.trans ih1 ih2
  | congrFwd f _ ih => exact Pi1Rel.congrFwd _ ih
  | congrBwd f _ ih => exact Pi1Rel.congrBwd _ ih
  | id_elim r =>
    show Pi1Rel _ (ZigZag.fwd (C.tensorHom (C.id _) (C.id X)) (u_wR C X r)) _
    rw [C.tensor_id]
    exact Pi1Rel.id_elim _
  | comp_law g f r =>
    show Pi1Rel _ (ZigZag.fwd (C.tensorHom (C.comp g f) (C.id X)) (u_wR C X r)) _
    rw [u_tR_comp]
    exact Pi1Rel.comp_law _ _ _
  | invL f r => exact Pi1Rel.invL _ _
  | invR f r => exact Pi1Rel.invR _ _

theorem u_wL_rel (X : C.Obj) {A B : C.Obj} {p q : ZigZag C.toSmallCat A B}
    (h : Pi1Rel C.toSmallCat p q) : Pi1Rel C.toSmallCat (u_wL C X p) (u_wL C X q) := by
  induction h with
  | refl _ => exact Pi1Rel.refl _
  | symm _ ih => exact Pi1Rel.symm ih
  | trans _ _ ih1 ih2 => exact Pi1Rel.trans ih1 ih2
  | congrFwd f _ ih => exact Pi1Rel.congrFwd _ ih
  | congrBwd f _ ih => exact Pi1Rel.congrBwd _ ih
  | id_elim r =>
    show Pi1Rel _ (ZigZag.fwd (C.tensorHom (C.id X) (C.id _)) (u_wL C X r)) _
    rw [C.tensor_id]
    exact Pi1Rel.id_elim _
  | comp_law g f r =>
    show Pi1Rel _ (ZigZag.fwd (C.tensorHom (C.id X) (C.comp g f)) (u_wL C X r)) _
    rw [u_tL_comp]
    exact Pi1Rel.comp_law _ _ _
  | invL f r => exact Pi1Rel.invL _ _
  | invR f r => exact Pi1Rel.invR _ _

theorem u_wR_comp (X : C.Obj) {A B D : C.Obj} (q : ZigZag C.toSmallCat B D)
    (p : ZigZag C.toSmallCat A B) : u_wR C X (zzComp q p) = zzComp (u_wR C X q) (u_wR C X p) := by
  induction q with
  | nil => rfl
  | fwd f q0 ih => exact congrArg (ZigZag.fwd _) ih
  | bwd f q0 ih => exact congrArg (ZigZag.bwd _) ih

theorem u_wL_comp (X : C.Obj) {A B D : C.Obj} (q : ZigZag C.toSmallCat B D)
    (p : ZigZag C.toSmallCat A B) : u_wL C X (zzComp q p) = zzComp (u_wL C X q) (u_wL C X p) := by
  induction q with
  | nil => rfl
  | fwd f q0 ih => exact congrArg (ZigZag.fwd _) ih
  | bwd f q0 ih => exact congrArg (ZigZag.bwd _) ih

end T1

section T2
variable (C : StrictMonCat)

theorem u_sq {A B A' B' : C.Obj} (f : C.Hom A B) (g : C.Hom A' B') :
    pi1Comp (pi1OfHom (C.tensorHom f (C.id B'))) (pi1OfHom (C.tensorHom (C.id A) g)) =
      pi1Comp (pi1OfHom (C.tensorHom (C.id B) g)) (pi1OfHom (C.tensorHom f (C.id A'))) := by
  rw [← u_ofHom_comp, ← u_ofHom_comp, ← C.tensor_comp, ← C.tensor_comp, C.comp_id, C.id_comp,
    C.id_comp, C.comp_id]

def u_PR (X : C.Obj) {A B : C.Obj} (x : Pi1 C.toSmallCat A B) :
    Pi1 C.toSmallCat (C.tensorObj A X) (C.tensorObj B X) :=
  Quot.lift (fun p => Quot.mk _ (u_wR C X p)) (fun _ _ h => Quot.sound (u_wR_rel C X h)) x

def u_PL (X : C.Obj) {A B : C.Obj} (x : Pi1 C.toSmallCat A B) :
    Pi1 C.toSmallCat (C.tensorObj X A) (C.tensorObj X B) :=
  Quot.lift (fun p => Quot.mk _ (u_wL C X p)) (fun _ _ h => Quot.sound (u_wL_rel C X h)) x

theorem u_PR_comp (X : C.Obj) {A B D : C.Obj} (y : Pi1 C.toSmallCat B D) (x : Pi1 C.toSmallCat A B) :
    u_PR C X (pi1Comp y x) = pi1Comp (u_PR C X y) (u_PR C X x) := by
  induction y using Quot.ind with
  | _ q => induction x using Quot.ind with
    | _ p => exact congrArg (Quot.mk _) (u_wR_comp C X q p)

theorem u_PL_comp (X : C.Obj) {A B D : C.Obj} (y : Pi1 C.toSmallCat B D) (x : Pi1 C.toSmallCat A B) :
    u_PL C X (pi1Comp y x) = pi1Comp (u_PL C X y) (u_PL C X x) := by
  induction y using Quot.ind with
  | _ q => induction x using Quot.ind with
    | _ p => exact congrArg (Quot.mk _) (u_wL_comp C X q p)

theorem u_sq_inv {P Q R S : C.Obj} (a : Pi1 C.toSmallCat Q S) (b : Pi1 C.toSmallCat P Q)
    (c : Pi1 C.toSmallCat R S) (d : Pi1 C.toSmallCat P R)
    (h : pi1Comp a b = pi1Comp c d) : pi1Comp (pi1Inv c) a = pi1Comp d (pi1Inv b) := by
  have h2 := congrArg (fun z => pi1Comp (pi1Inv c) (pi1Comp z (pi1Inv b))) h

  rw [u_pc_assoc, u_pc_invr, u_pc_idr, ← u_pc_assoc, ← u_pc_assoc, u_pc_invl,
    u_pc_idl] at h2
  exact h2

end T2

section T3
variable (C : StrictMonCat)

theorem u_sq_inv2 {P Q R S : C.Obj} (a : Pi1 C.toSmallCat Q S) (b : Pi1 C.toSmallCat P Q)
    (c : Pi1 C.toSmallCat R S) (d : Pi1 C.toSmallCat P R)
    (h : pi1Comp a b = pi1Comp c d) : pi1Comp (pi1Inv a) c = pi1Comp b (pi1Inv d) := by
  have h2 := congrArg (fun z => pi1Comp (pi1Inv a) (pi1Comp z (pi1Inv d))) h
  have e1 : pi1Comp (pi1Inv a) (pi1Comp (pi1Comp a b) (pi1Inv d)) = pi1Comp b (pi1Inv d) := by
    rw [u_pc_assoc a b, ← u_pc_assoc (pi1Inv a) a, u_pc_invl, u_pc_idl]
  have e2 : pi1Comp (pi1Inv a) (pi1Comp (pi1Comp c d) (pi1Inv d)) = pi1Comp (pi1Inv a) c := by
    rw [u_pc_assoc c d, u_pc_invr, u_pc_idr]
  exact e2.symm.trans (h2.symm.trans e1)

def u_cl {A B : C.Obj} (p : ZigZag C.toSmallCat A B) : Pi1 C.toSmallCat A B := Quot.mk _ p

theorem u_mk_fwd {A Y B : C.Obj} (f : C.Hom Y B) (p : ZigZag C.toSmallCat A Y) :
    u_cl C (ZigZag.fwd f p) = pi1Comp (pi1OfHom f) (u_cl C p) := rfl

theorem u_mk_bwd {A Y B : C.Obj} (f : C.Hom B Y) (p : ZigZag C.toSmallCat A Y) :
    u_cl C (ZigZag.bwd f p) = pi1Comp (pi1Inv (pi1OfHom f)) (u_cl C p) := rfl

theorem u_ich_f {A' B' : C.Obj} (g : C.Hom A' B') {A B : C.Obj} (p : ZigZag C.toSmallCat A B) :
    pi1Comp (u_cl C (u_wR C B' p)) (pi1OfHom (C.tensorHom (C.id A) g)) =
      pi1Comp (pi1OfHom (C.tensorHom (C.id B) g)) (u_cl C (u_wR C A' p)) := by
  induction p with
  | nil =>
    show pi1Comp (pi1Id _ _) _ = pi1Comp _ (pi1Id _ _)
    rw [u_pc_idl, u_pc_idr]
  | fwd f p0 ih =>
    show pi1Comp (u_cl C (ZigZag.fwd _ (u_wR C B' p0))) _ =
      pi1Comp _ (u_cl C (ZigZag.fwd _ (u_wR C A' p0)))
    rw [u_mk_fwd, u_mk_fwd, u_pc_assoc, ih]
    rw [← u_pc_assoc, u_sq, u_pc_assoc]
  | bwd f p0 ih =>
    show pi1Comp (u_cl C (ZigZag.bwd _ (u_wR C B' p0))) _ =
      pi1Comp _ (u_cl C (ZigZag.bwd _ (u_wR C A' p0)))
    rw [u_mk_bwd, u_mk_bwd, u_pc_assoc, ih]
    rw [← u_pc_assoc, u_sq_inv2 C _ _ _ _ (u_sq C f g), u_pc_assoc]

end T3

section T4
variable (C : StrictMonCat)

theorem u_ich_b {A' B' : C.Obj} (g : C.Hom B' A') {A B : C.Obj} (p : ZigZag C.toSmallCat A B) :
    pi1Comp (u_cl C (u_wR C B' p)) (pi1Inv (pi1OfHom (C.tensorHom (C.id A) g))) =
      pi1Comp (pi1Inv (pi1OfHom (C.tensorHom (C.id B) g))) (u_cl C (u_wR C A' p)) :=
  (u_sq_inv C _ _ _ _ (u_ich_f C g p)).symm

theorem u_ich {A B : C.Obj} (p : ZigZag C.toSmallCat A B) {A' B' : C.Obj}
    (q : ZigZag C.toSmallCat A' B') :
    pi1Comp (u_cl C (u_wR C B' p)) (u_cl C (u_wL C A q)) =
      pi1Comp (u_cl C (u_wL C B q)) (u_cl C (u_wR C A' p)) := by
  induction q with
  | nil =>
    show pi1Comp _ (pi1Id _ _) = pi1Comp (pi1Id _ _) _
    rw [u_pc_idl, u_pc_idr]
  | fwd g q0 ih =>
    show pi1Comp _ (u_cl C (ZigZag.fwd _ (u_wL C A q0))) =
      pi1Comp (u_cl C (ZigZag.fwd _ (u_wL C B q0))) _
    rw [u_mk_fwd, u_mk_fwd, ← u_pc_assoc, u_ich_f, u_pc_assoc, ih, u_pc_assoc]
  | bwd g q0 ih =>
    show pi1Comp _ (u_cl C (ZigZag.bwd _ (u_wL C A q0))) =
      pi1Comp (u_cl C (ZigZag.bwd _ (u_wL C B q0))) _
    rw [u_mk_bwd, u_mk_bwd, ← u_pc_assoc, u_ich_b, u_pc_assoc, ih, u_pc_assoc]

end T4

theorem u_hc_heq (C : SmallCat) {A B A' B' : C.Obj} (hA : A = A') (hB : B = B') (f : C.Hom A B) :
    HEq (C.homCast hA hB f) f := by
  subst hA; subst hB; rfl

theorem u_nil_heq {C : SmallCat} {X X' : C.Obj} (h : X = X') :
    HEq (ZigZag.nil (C := C) X) (ZigZag.nil (C := C) X') := by
  subst h; rfl

theorem u_fwd_heq {C : SmallCat} {X Y Z X' Y' Z' : C.Obj} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f : C.Hom Y Z} {f' : C.Hom Y' Z'} (hf : HEq f f') {p : ZigZag C X Y} {p' : ZigZag C X' Y'}
    (hp : HEq p p') : HEq (ZigZag.fwd f p) (ZigZag.fwd f' p') := by
  subst hX; subst hY; subst hZ; cases hf; cases hp; rfl

theorem u_bwd_heq {C : SmallCat} {X Y Z X' Y' Z' : C.Obj} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f : C.Hom Z Y} {f' : C.Hom Z' Y'} (hf : HEq f f') {p : ZigZag C X Y} {p' : ZigZag C X' Y'}
    (hp : HEq p p') : HEq (ZigZag.bwd f p) (ZigZag.bwd f' p') := by
  subst hX; subst hY; subst hZ; cases hf; cases hp; rfl

section T5
variable (C : StrictMonCat)

theorem u_tR_heq {A B : C.Obj} (f : C.Hom A B) : HEq (C.tensorHom f (C.id C.unit)) f :=
  (u_hc_heq _ _ _ _).symm.trans (heq_of_eq (C.tensor_unit_hom f))

theorem u_tL_heq {A B : C.Obj} (f : C.Hom A B) : HEq (C.tensorHom (C.id C.unit) f) f :=
  (u_hc_heq _ _ _ _).symm.trans (heq_of_eq (C.unit_tensor_hom f))

theorem u_wR_heq {A B : C.Obj} (p : ZigZag C.toSmallCat A B) : HEq (u_wR C C.unit p) p := by
  induction p with
  | nil => exact u_nil_heq (C.tensor_unit _)
  | fwd f p0 ih =>
    exact u_fwd_heq (C.tensor_unit _) (C.tensor_unit _) (C.tensor_unit _) (u_tR_heq C f) ih
  | bwd f p0 ih =>
    exact u_bwd_heq (C.tensor_unit _) (C.tensor_unit _) (C.tensor_unit _) (u_tR_heq C f) ih

theorem u_wL_heq {A B : C.Obj} (p : ZigZag C.toSmallCat A B) : HEq (u_wL C C.unit p) p := by
  induction p with
  | nil => exact u_nil_heq (C.unit_tensor _)
  | fwd f p0 ih =>
    exact u_fwd_heq (C.unit_tensor _) (C.unit_tensor _) (C.unit_tensor _) (u_tL_heq C f) ih
  | bwd f p0 ih =>
    exact u_bwd_heq (C.unit_tensor _) (C.unit_tensor _) (C.unit_tensor _) (u_tL_heq C f) ih

theorem u_cl_heq {X X' : C.Obj} (h : X = X') {p : ZigZag C.toSmallCat X X}
    {p' : ZigZag C.toSmallCat X' X'} (hp : HEq p p') : HEq (u_cl C p) (u_cl C p') := by
  subst h; cases hp; rfl

theorem u_transport {X : C.Obj} (hX : X = C.unit) (x y : Pi1 C.toSmallCat X X)
    (x' y' : Pi1 C.toSmallCat C.unit C.unit) (hx : HEq x x') (hy : HEq y y')
    (h : pi1Comp x y = pi1Comp y x) : pi1Comp x' y' = pi1Comp y' x' := by
  subst hX; cases hx; cases hy; exact h

theorem u_comm (α β : Pi1 C.toSmallCat C.unit C.unit) : pi1Comp α β = pi1Comp β α := by
  induction α using Quot.ind with
  | _ a => induction β using Quot.ind with
    | _ b =>
      exact u_transport C (C.tensor_unit C.unit) _ _ (u_cl C a) (u_cl C b)
        (u_cl_heq C (C.tensor_unit C.unit) (u_wR_heq C a))
        (u_cl_heq C (C.tensor_unit C.unit) (u_wL_heq C b)) (u_ich C a b)

end T5

section T6
variable (C : StrictMonCat)

theorem u_transport2 {X : C.Obj} (hX : X = C.unit) (F : C.Hom X X) (x y : Pi1 C.toSmallCat X X)
    (x' y' : Pi1 C.toSmallCat C.unit C.unit) (hx : HEq x x') (hy : HEq y y')
    (h : pi1OfHom F = pi1Comp x y) : pi1OfHom (C.homCast hX hX F) = pi1Comp x' y' := by
  subst hX; cases hx; cases hy; exact h

theorem u_tens (W1 W2 : C.Hom C.unit C.unit) :
    pi1OfHom (C.comp W1 W2) =
      pi1OfHom (C.toSmallCat.homCast (C.unit_tensor C.unit) (C.unit_tensor C.unit) (C.tensorHom W1 W2)) := by
  have h : pi1OfHom (C.tensorHom W1 W2) =
      pi1Comp (u_cl C (u_wR C C.unit (zzOfHom W1))) (u_cl C (u_wL C C.unit (zzOfHom W2))) := by
    show _ = pi1Comp (pi1OfHom (C.tensorHom W1 (C.id C.unit))) (pi1OfHom (C.tensorHom (C.id C.unit) W2))
    rw [← u_ofHom_comp, ← C.tensor_comp, C.comp_id, C.id_comp]
  rw [u_transport2 C (C.unit_tensor C.unit) _ _ _ (u_cl C (zzOfHom W1)) (u_cl C (zzOfHom W2))
    (u_cl_heq C (C.unit_tensor C.unit) (u_wR_heq C _))
    (u_cl_heq C (C.unit_tensor C.unit) (u_wL_heq C _)) h]
  exact u_ofHom_comp W1 W2

theorem u_part1 : ∀ (C : StrictMonCat),
      (∀ (α β : Pi1 C.toSmallCat C.unit C.unit), pi1Comp α β = pi1Comp β α) ∧
      (∀ (W1 W2 : C.Hom C.unit C.unit),
        pi1OfHom (C.comp W1 W2) =
          pi1OfHom (C.toSmallCat.homCast (C.unit_tensor C.unit) (C.unit_tensor C.unit)
            (C.tensorHom W1 W2))) :=
  fun C => ⟨u_comm C, u_tens C⟩

end T6

theorem u_zinv_comp {C : SmallCat} {A B D : C.Obj} (q : ZigZag C B D) (p : ZigZag C A B) :
    zzInv (zzComp q p) = zzComp (zzInv p) (zzInv q) := by
  induction q with
  | nil => exact (u_nil _).symm
  | fwd f q0 ih =>
    show zzComp (zzInv (zzComp q0 p)) _ = zzComp (zzInv p) (zzComp (zzInv q0) _)
    rw [ih, u_assoc]
  | bwd f q0 ih =>
    show zzComp (zzInv (zzComp q0 p)) _ = zzComp (zzInv p) (zzComp (zzInv q0) _)
    rw [ih, u_assoc]

theorem u_pinv_comp {C : SmallCat} {A B D : C.Obj} (y : Pi1 C B D) (x : Pi1 C A B) :
    pi1Inv (pi1Comp y x) = pi1Comp (pi1Inv x) (pi1Inv y) := by
  induction y using Quot.ind with
  | _ q => induction x using Quot.ind with
    | _ p => exact congrArg (Quot.mk _) (u_zinv_comp q p)

section T7
variable (C : StrictMonCat)

abbrev u_P := Pi1 C.toSmallCat C.unit C.unit

theorem u_shift {X : C.Obj} (a b : C.Hom X C.unit) (s : C.Hom C.unit X) :
    pi1Comp (pi1OfHom a) (pi1Inv (pi1OfHom b)) =
      pi1Comp (pi1OfHom (C.comp a s)) (pi1Inv (pi1OfHom (C.comp b s))) := by
  rw [u_ofHom_comp, u_ofHom_comp, u_pinv_comp, u_pc_assoc, ← u_pc_assoc (pi1OfHom s),
    u_pc_invr, u_pc_idl]

theorem u_comb (x y z w : u_P C) :
    pi1Comp (pi1Comp x (pi1Inv y)) (pi1Comp z (pi1Inv w)) =
      pi1Comp (pi1Comp x z) (pi1Inv (pi1Comp w y)) := by
  rw [u_pinv_comp, u_pc_assoc, u_pc_assoc, ← u_pc_assoc (pi1Inv y) z,
    u_comm C (pi1Inv y) z, u_pc_assoc z, u_comm C (pi1Inv y) (pi1Inv w)]

end T7

section T8
variable (C : StrictMonCat)

theorem u_inv_id (X : C.Obj) : pi1Inv (pi1Id C.toSmallCat X) = pi1Id C.toSmallCat X := rfl

theorem u_main2 (dg : ∀ {A B : C.Obj}, C.Hom A B → C.Hom B A) {X : C.Obj}
    (p : ZigZag C.toSmallCat C.unit X) : ∀ t : C.Hom X C.unit,
    ∃ Wp Wm : C.Hom C.unit C.unit,
      pi1Comp (pi1OfHom t) (u_cl C p) = pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm)) := by
  induction p with
  | nil =>
    intro t
    refine ⟨t, C.id _, ?_⟩
    rw [u_ofHom_id, u_inv_id]
    rfl
  | fwd f p0 ih =>
    intro t
    obtain ⟨Wp, Wm, h⟩ := ih (C.comp t f)
    refine ⟨Wp, Wm, ?_⟩
    rw [u_mk_fwd, ← u_pc_assoc, ← u_ofHom_comp]
    exact h
  | bwd f p0 ih =>
    intro t
    obtain ⟨Wp, Wm, h⟩ := ih (C.comp t (dg f))
    let a := C.comp t (dg t)
    let b := C.comp (C.comp (C.comp t (dg f)) f) (dg t)
    refine ⟨C.comp a Wp, C.comp Wm b, ?_⟩
    have key : pi1Comp (pi1OfHom t) (pi1Inv (pi1OfHom f)) =
        pi1Comp (pi1Comp (pi1OfHom a) (pi1Inv (pi1OfHom b))) (pi1OfHom (C.comp t (dg f))) := by
      have hs := u_shift C t (C.comp (C.comp t (dg f)) f) (dg t)
      rw [← hs, u_ofHom_comp (C.comp t (dg f)) f, u_pinv_comp, u_pc_assoc,
        u_pc_assoc, u_pc_invl, u_pc_idr]
    rw [u_mk_bwd, ← u_pc_assoc, key, u_pc_assoc, h, u_comb, ← u_ofHom_comp,
      ← u_ofHom_comp]

theorem u_part2 : ∀ (C : StrictMonCat) (_dagger : ∀ {A B : C.Obj}, C.Hom A B → C.Hom B A),
      (∀ γ : Pi1 C.toSmallCat C.unit C.unit,
        ∃ Wp Wm : C.Hom C.unit C.unit,
          γ = pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm))) ∧
      ((∀ W : C.Hom C.unit C.unit,
          ∃ W' : C.Hom C.unit C.unit,
            pi1Comp (pi1OfHom W) (pi1OfHom W') = pi1Id C.toSmallCat C.unit) →
        ∀ γ : Pi1 C.toSmallCat C.unit C.unit,
          ∃ W : C.Hom C.unit C.unit, γ = pi1OfHom W) := by
  intro C dg
  have h1 : ∀ γ : Pi1 C.toSmallCat C.unit C.unit, ∃ Wp Wm : C.Hom C.unit C.unit,
      γ = pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm)) := by
    intro γ
    induction γ using Quot.ind with
    | _ p =>
      obtain ⟨Wp, Wm, h⟩ := u_main2 C dg p (C.id _)
      refine ⟨Wp, Wm, ?_⟩
      rw [u_ofHom_id, u_pc_idl] at h
      exact h
  refine ⟨h1, ?_⟩
  intro hinv γ
  obtain ⟨Wp, Wm, h⟩ := h1 γ
  obtain ⟨W', hW⟩ := hinv Wm
  refine ⟨C.comp Wp W', ?_⟩
  have e : pi1Inv (pi1OfHom Wm) = pi1OfHom W' := by
    have := congrArg (pi1Comp (pi1Inv (pi1OfHom Wm))) hW
    rw [← u_pc_assoc, u_pc_invl, u_pc_idl, u_pc_idr] at this
    exact this.symm
  rw [h, e, u_ofHom_comp]

end T8

section D212A

abbrev v_D : SmallCat :=
  { Obj := Nat, Hom := Cob2Hom, id := cob2Cat.id, comp := cob2Cat.comp,
    id_comp := cob2Cat.id_comp, comp_id := cob2Cat.comp_id, comp_assoc := cob2Cat.comp_assoc }

def v_cl {a b : Nat} (e : Cob2Expr a b) : Cob2Hom a b := Quot.mk _ e

def v_h {a b : Nat} (e : Cob2Expr a b) : Pi1 v_D a b := pi1OfHom (v_cl e)

theorem v_h_eq {a b : Nat} {e e' : Cob2Expr a b} (h : Cob2Rel e e') : v_h e = v_h e' :=
  congrArg pi1OfHom (Quot.sound h)

theorem v_hc {a b c : Nat} (g : Cob2Expr b c) (f : Cob2Expr a b) :
    v_h (Cob2Expr.comp g f) = pi1Comp (v_h g) (v_h f) :=
  u_ofHom_comp (C := v_D) (v_cl g) (v_cl f)

theorem v_hid (n : Nat) : v_h (Cob2Expr.id n) = pi1Id v_D n :=
  u_ofHom_id (C := v_D) n

theorem v_cast {a b : Nat} (ha : a = a) (hb : b = b) (e : Cob2Expr a b) :
    Cob2Expr.cast ha hb e = e := rfl

def v_sg : (n : Nat) → Cob2Expr n 0
  | 0 => Cob2Expr.id 0
  | n + 1 => @Cob2Expr.tensor n 0 1 0 (v_sg n) Cob2Expr.cap

def v_tu : (n : Nat) → Cob2Expr 0 n
  | 0 => Cob2Expr.id 0
  | n + 1 => @Cob2Expr.tensor 0 n 0 1 (v_tu n) Cob2Expr.cup

theorem v_sg_add (b : Nat) : ∀ d : Nat,
    Cob2Rel (@Cob2Expr.tensor b 0 d 0 (v_sg b) (v_sg d)) (v_sg (b + d))
  | 0 => Cob2Rel.tensor_unit_hom (v_sg b)
  | d + 1 => Cob2Rel.trans (Cob2Rel.symm (Cob2Rel.tensor_assoc (v_sg b) (v_sg d) Cob2Expr.cap))
      (Cob2Rel.congrTensor (v_sg_add b d) (Cob2Rel.refl Cob2Expr.cap))

theorem v_tu_add (a : Nat) : ∀ c : Nat,
    Cob2Rel (@Cob2Expr.tensor 0 a 0 c (v_tu a) (v_tu c)) (v_tu (a + c))
  | 0 => Cob2Rel.tensor_unit_hom (v_tu a)
  | c + 1 => Cob2Rel.trans (Cob2Rel.symm (Cob2Rel.tensor_assoc (v_tu a) (v_tu c) Cob2Expr.cup))
      (Cob2Rel.congrTensor (v_tu_add a c) (Cob2Rel.refl Cob2Expr.cup))

end D212A

section D212B
variable {C : SmallCat}

theorem v_can1 {A B D : C.Obj} (x : Pi1 C A B) (y : Pi1 C D B) :
    pi1Comp x (pi1Comp (pi1Inv x) y) = y := by
  rw [← u_pc_assoc, u_pc_invr, u_pc_idl]

theorem v_can2 {A B D : C.Obj} (x : Pi1 C A B) (y : Pi1 C D A) :
    pi1Comp (pi1Inv x) (pi1Comp x y) = y := by
  rw [← u_pc_assoc, u_pc_invl, u_pc_idl]

theorem v_invinv {A B : C.Obj} (x : Pi1 C A B) : pi1Inv (pi1Inv x) = x := by
  have h := v_can2 (pi1Inv x) x
  rw [u_pc_invl, u_pc_idr] at h
  exact h

theorem v_grp {O a b c : C.Obj} (sc : Pi1 C c O) (g : Pi1 C b c) (f : Pi1 C a b)
    (ta : Pi1 C O a) (sb : Pi1 C b O) (tb : Pi1 C O b) :
    pi1Comp sc (pi1Comp (pi1Comp g f) ta) =
      pi1Comp (pi1Comp (pi1Comp sc (pi1Comp g tb)) (pi1Inv (pi1Comp sb tb)))
        (pi1Comp sb (pi1Comp f ta)) := by
  simp only [u_pinv_comp, u_pc_assoc, v_can1, v_can2]

end D212B

section D212C

abbrev v_P := Pi1 v_D 0 0

theorem v_comm (x y : v_P) : pi1Comp x y = pi1Comp y x := u_comm cob2Cat x y

theorem v_comb (x y z w : v_P) :
    pi1Comp (pi1Comp x (pi1Inv y)) (pi1Comp z (pi1Inv w)) =
      pi1Comp (pi1Comp x z) (pi1Inv (pi1Comp w y)) := u_comb cob2Cat x y z w

def v_s : v_P := v_h (Cob2Expr.comp Cob2Expr.cap Cob2Expr.cup)

def v_sp : Nat → v_P
  | 0 => pi1Id v_D 0
  | n + 1 => pi1Comp v_s (v_sp n)

def v_rep (n m : Nat) : v_P := pi1Comp (v_sp n) (pi1Inv (v_sp m))

theorem v_sp_add (n m : Nat) : v_sp (n + m) = pi1Comp (v_sp n) (v_sp m) := by
  induction n with
  | zero => rw [Nat.zero_add]; exact (u_pc_idl _).symm
  | succ k ih =>
    rw [Nat.succ_add]
    show pi1Comp v_s (v_sp (k + m)) = pi1Comp (pi1Comp v_s (v_sp k)) (v_sp m)
    rw [ih, u_pc_assoc]

theorem v_rep_mul (a b c d : Nat) :
    pi1Comp (v_rep a b) (v_rep c d) = v_rep (a + c) (b + d) := by
  unfold v_rep
  rw [v_comb, ← v_sp_add, ← v_sp_add, Nat.add_comm d b]

theorem v_rep_inv (a b : Nat) : pi1Inv (v_rep a b) = v_rep b a := by
  unfold v_rep
  rw [u_pinv_comp, v_invinv]

theorem v_rep_shift (n m k : Nat) : v_rep (n + k) (m + k) = v_rep n m := by
  unfold v_rep
  rw [v_sp_add, v_sp_add, u_pinv_comp, u_pc_assoc,
    v_can1]

theorem v_rep_eq {n m n' m' : Nat} (h : n + m' = n' + m) : v_rep n m = v_rep n' m' := by
  rw [← v_rep_shift n m m', ← v_rep_shift n' m' m, h, Nat.add_comm m m']

theorem v_s_rep : v_s = v_rep 1 0 := by
  unfold v_rep
  show v_s = pi1Comp (pi1Comp v_s (pi1Id v_D 0)) (pi1Inv (pi1Id v_D 0))
  rw [u_pc_idr]
  exact (u_pc_idr _).symm

theorem v_id_rep : pi1Id v_D 0 = v_rep 0 0 := (u_pc_idr _).symm

end D212C

section D212D

theorem v_tens (W1 W2 : Cob2Expr 0 0) :
    v_h (@Cob2Expr.tensor 0 0 0 0 W1 W2) = pi1Comp (v_h W1) (v_h W2) :=
  (u_tens cob2Cat (v_cl W1) (v_cl W2)).symm.trans (v_hc W1 W2)

theorem v_st : ∀ n : Nat, ∃ k : Nat,
    v_h (Cob2Expr.comp (v_sg n) (v_tu n)) = v_rep k 0
  | 0 => ⟨0, by
      show v_h (Cob2Expr.comp (Cob2Expr.id 0) (Cob2Expr.id 0)) = _
      rw [v_h_eq (Cob2Rel.id_comp (Cob2Expr.id 0)), v_hid]
      exact v_id_rep⟩
  | n + 1 => by
      obtain ⟨k, hk⟩ := v_st n
      refine ⟨k + 1, ?_⟩
      have e : Cob2Rel (Cob2Expr.comp (v_sg (n + 1)) (v_tu (n + 1)))
          (@Cob2Expr.tensor 0 0 0 0 (Cob2Expr.comp (v_sg n) (v_tu n))
            (Cob2Expr.comp Cob2Expr.cap Cob2Expr.cup)) :=
        Cob2Rel.symm (Cob2Rel.tensor_comp _ _ _ _)
      rw [v_h_eq e, v_tens, hk]
      show pi1Comp (v_rep k 0) v_s = _
      rw [v_s_rep, v_rep_mul]

theorem v_key : ∀ {a b : Nat} (e : Cob2Expr a b), ∃ n m : Nat,
    v_h (Cob2Expr.comp (v_sg b) (Cob2Expr.comp e (v_tu a))) = v_rep n m
  | _, _, Cob2Expr.id n => by
      obtain ⟨k, hk⟩ := v_st n
      refine ⟨k, 0, ?_⟩
      rw [v_h_eq (Cob2Rel.congrComp (Cob2Rel.refl _) (Cob2Rel.id_comp _))]
      exact hk
  | _, _, @Cob2Expr.comp a b c g f => by
      obtain ⟨n1, m1, h1⟩ := v_key g
      obtain ⟨n2, m2, h2⟩ := v_key f
      obtain ⟨k, hk⟩ := v_st b
      refine ⟨n1 + 0 + n2, m1 + k + m2, ?_⟩
      have hg := h1
      have hf := h2
      rw [v_hc] at hk
      rw [v_hc, v_hc] at hg hf
      rw [v_hc, v_hc, v_hc]
      rw [v_grp _ _ _ _ (v_h (v_sg b)) (v_h (v_tu b)), hg, hk, hf, v_rep_inv,
        v_rep_mul, v_rep_mul]
  | _, _, @Cob2Expr.tensor a b c d f g => by
      obtain ⟨n1, m1, h1⟩ := v_key f
      obtain ⟨n2, m2, h2⟩ := v_key g
      refine ⟨n1 + n2, m1 + m2, ?_⟩
      have e : Cob2Rel (Cob2Expr.comp (v_sg (b + d)) (Cob2Expr.comp (Cob2Expr.tensor f g) (v_tu (a + c))))
          (@Cob2Expr.tensor 0 0 0 0 (Cob2Expr.comp (v_sg b) (Cob2Expr.comp f (v_tu a)))
            (Cob2Expr.comp (v_sg d) (Cob2Expr.comp g (v_tu c)))) :=
        Cob2Rel.trans
          (Cob2Rel.congrComp (Cob2Rel.symm (v_sg_add b d))
            (Cob2Rel.congrComp (Cob2Rel.refl _) (Cob2Rel.symm (v_tu_add a c))))
          (Cob2Rel.trans
            (Cob2Rel.congrComp (Cob2Rel.refl _) (Cob2Rel.symm (Cob2Rel.tensor_comp _ _ _ _)))
            (Cob2Rel.symm (Cob2Rel.tensor_comp _ _ _ _)))
      rw [v_h_eq e, v_tens, h1, h2, v_rep_mul]
  | _, _, Cob2Expr.cup => ⟨1, 0, by
      rw [← v_s_rep]
      exact v_h_eq (Cob2Rel.congrComp (Cob2Rel.unit_tensor_hom Cob2Expr.cap)
        (Cob2Rel.comp_id Cob2Expr.cup))⟩
  | _, _, Cob2Expr.cap => ⟨1, 0, by
      rw [← v_s_rep]
      exact v_h_eq (Cob2Rel.trans (Cob2Rel.id_comp _)
        (Cob2Rel.congrComp (Cob2Rel.refl Cob2Expr.cap) (Cob2Rel.unit_tensor_hom Cob2Expr.cup)))⟩
  | _, _, Cob2Expr.pair => ⟨1, 0, by
      rw [← v_s_rep]
      have hx : Cob2Rel (@Cob2Expr.tensor 0 0 0 1 (Cob2Expr.id 0) Cob2Expr.cup) Cob2Expr.cup :=
        Cob2Rel.unit_tensor_hom Cob2Expr.cup
      have h2 : Cob2Rel (v_tu 2)
          (Cob2Expr.comp (@Cob2Expr.tensor 0 1 1 1 Cob2Expr.cup (Cob2Expr.id 1))
            (@Cob2Expr.tensor 0 0 0 1 (Cob2Expr.id 0) Cob2Expr.cup)) :=
        Cob2Rel.trans (Cob2Rel.congrTensor hx (Cob2Rel.refl Cob2Expr.cup))
          (Cob2Rel.trans
            (Cob2Rel.congrTensor (Cob2Rel.symm (Cob2Rel.comp_id Cob2Expr.cup))
              (Cob2Rel.symm (Cob2Rel.id_comp Cob2Expr.cup)))
            (Cob2Rel.tensor_comp _ _ _ _))
      have h3 : Cob2Rel (Cob2Expr.comp Cob2Expr.pair (v_tu 2)) Cob2Expr.cup :=
        Cob2Rel.trans (Cob2Rel.congrComp (Cob2Rel.refl _) h2)
          (Cob2Rel.trans (Cob2Rel.symm (Cob2Rel.comp_assoc _ _ _))
            (Cob2Rel.trans (Cob2Rel.congrComp Cob2Rel.unit_law (Cob2Rel.refl _))
              (Cob2Rel.trans (Cob2Rel.id_comp _) hx)))
      exact v_h_eq (Cob2Rel.congrComp (Cob2Rel.unit_tensor_hom Cob2Expr.cap) h3)⟩
  | _, _, Cob2Expr.copair => ⟨1, 0, by
      rw [← v_s_rep]
      have hx : Cob2Rel (@Cob2Expr.tensor 0 0 1 0 (Cob2Expr.id 0) Cob2Expr.cap) Cob2Expr.cap :=
        Cob2Rel.unit_tensor_hom Cob2Expr.cap
      have h2 : Cob2Rel (v_sg 2)
          (Cob2Expr.comp (@Cob2Expr.tensor 0 0 1 0 (Cob2Expr.id 0) Cob2Expr.cap)
            (@Cob2Expr.tensor 1 0 1 1 Cob2Expr.cap (Cob2Expr.id 1))) :=
        Cob2Rel.trans (Cob2Rel.congrTensor hx (Cob2Rel.refl Cob2Expr.cap))
          (Cob2Rel.trans
            (Cob2Rel.congrTensor (Cob2Rel.symm (Cob2Rel.id_comp Cob2Expr.cap))
              (Cob2Rel.symm (Cob2Rel.comp_id Cob2Expr.cap)))
            (Cob2Rel.tensor_comp _ _ _ _))
      have h3 : Cob2Rel (Cob2Expr.comp (v_sg 2) Cob2Expr.copair) Cob2Expr.cap :=
        Cob2Rel.trans (Cob2Rel.congrComp h2 (Cob2Rel.refl _))
          (Cob2Rel.trans (Cob2Rel.comp_assoc _ _ _)
            (Cob2Rel.trans (Cob2Rel.congrComp (Cob2Rel.refl _) Cob2Rel.counit_law)
              (Cob2Rel.trans (Cob2Rel.comp_id _) hx)))
      exact v_h_eq (Cob2Rel.trans (Cob2Rel.symm (Cob2Rel.comp_assoc _ _ _))
        (Cob2Rel.congrComp h3 (Cob2Rel.unit_tensor_hom Cob2Expr.cup)))⟩

end D212D

section D212E

def v_psi : {a b : Nat} → Cob2Expr a b → Int
  | _, _, Cob2Expr.id _ => 0
  | _, _, Cob2Expr.comp g f => v_psi g + v_psi f
  | _, _, Cob2Expr.tensor f g => v_psi f + v_psi g
  | _, _, Cob2Expr.cup => 1
  | _, _, Cob2Expr.cap => 0
  | _, _, Cob2Expr.pair => -1
  | _, _, Cob2Expr.copair => 0

theorem v_psi_cast {a b a' b' : Nat} (ha : a = a') (hb : b = b') (e : Cob2Expr a b) :
    v_psi (Cob2Expr.cast ha hb e) = v_psi e := by
  subst ha; subst hb; rfl

theorem v_psi_rel {a b : Nat} {e1 e2 : Cob2Expr a b} (h : Cob2Rel e1 e2) :
    v_psi e1 = v_psi e2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congrComp _ _ ih1 ih2 => simp only [v_psi, ih1, ih2]
  | congrTensor _ _ ih1 ih2 => simp only [v_psi, ih1, ih2]
  | id_comp f => simp only [v_psi]; omega
  | comp_id f => simp only [v_psi]; omega
  | comp_assoc h g f => simp only [v_psi]; omega
  | tensor_id a b => simp only [v_psi]; omega
  | tensor_comp g1 f1 g2 f2 => simp only [v_psi]; omega
  | unit_tensor_hom f => rw [v_psi_cast]; simp only [v_psi]; omega
  | tensor_unit_hom f => rw [v_psi_cast]; simp only [v_psi]; omega
  | tensor_assoc x y z => rw [v_psi_cast]; simp only [v_psi]; omega
  | unit_law => simp only [v_psi, v_psi_cast]; omega
  | counit_law => simp only [v_psi, v_psi_cast]; omega

theorem v_psi_chi {a b : Nat} (e : Cob2Expr a b) :
    2 * v_psi e = chiExpr e + (b : Int) - (a : Int) := by
  induction e with
  | id n => simp only [v_psi, chiExpr]; omega
  | comp g f ihg ihf => simp only [v_psi, chiExpr]; omega
  | tensor f g ihf ihg => simp only [v_psi, chiExpr]; omega
  | cup => simp only [v_psi, chiExpr]; omega
  | cap => simp only [v_psi, chiExpr]; omega
  | pair => simp only [v_psi, chiExpr]; omega
  | copair => simp only [v_psi, chiExpr]; omega

def v_psiH {a b : Nat} (f : Cob2Hom a b) : Int :=
  Quot.lift v_psi (fun _ _ h => v_psi_rel h) f

def v_Phi {X Y : v_D.Obj} : ZigZag v_D X Y → Int
  | ZigZag.nil _ => 0
  | ZigZag.fwd f p => v_psiH f + v_Phi p
  | ZigZag.bwd f p => v_Phi p - v_psiH f

theorem v_psiH_comp {a b c : Nat} (g : Cob2Hom b c) (f : Cob2Hom a b) :
    v_psiH (v_D.comp g f) = v_psiH g + v_psiH f := by
  induction g using Quot.ind with
  | _ g' => induction f using Quot.ind with
    | _ f' => rfl

theorem v_psiH_id (Y : Nat) : v_psiH (v_D.id Y) = 0 := rfl

theorem v_Phi_rel {X Y : v_D.Obj} {p q : ZigZag v_D X Y} (h : Pi1Rel v_D p q) :
    v_Phi p = v_Phi q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congrFwd f _ ih => simp only [v_Phi, ih]
  | congrBwd f _ ih => simp only [v_Phi, ih]
  | @id_elim Y0 r =>
    show v_psiH (v_D.id Y0) + v_Phi r = v_Phi r
    rw [v_psiH_id]; omega
  | comp_law g f r =>
    show v_psiH (v_D.comp g f) + v_Phi r = v_psiH g + (v_psiH f + v_Phi r)
    rw [v_psiH_comp]; omega
  | invL f r => simp only [v_Phi]; omega
  | invR f r => simp only [v_Phi]; omega

theorem v_Phi_comp {X Y Z : v_D.Obj} (q : ZigZag v_D Y Z) (p : ZigZag v_D X Y) :
    v_Phi (zzComp q p) = v_Phi q + v_Phi p := by
  induction q with
  | nil => simp only [zzComp, v_Phi]; omega
  | fwd f q0 ih => simp only [zzComp, v_Phi, ih]; omega
  | bwd f q0 ih => simp only [zzComp, v_Phi, ih]; omega

def v_phi {X Y : v_D.Obj} (x : Pi1 v_D X Y) : Int :=
  Quot.lift v_Phi (fun _ _ h => v_Phi_rel h) x

theorem v_phi_comp {X Y Z : v_D.Obj} (y : Pi1 v_D Y Z) (x : Pi1 v_D X Y) :
    v_phi (pi1Comp y x) = v_phi y + v_phi x := by
  induction y using Quot.ind with
  | _ q => induction x using Quot.ind with
    | _ p => exact v_Phi_comp q p

theorem v_phi_id (X : Nat) : v_phi (pi1Id v_D X) = 0 := rfl

theorem v_phi_inv {X Y : v_D.Obj} (x : Pi1 v_D X Y) : v_phi (pi1Inv x) = - v_phi x := by
  have h := congrArg v_phi (u_pc_invl x)
  rw [v_phi_comp, v_phi_id] at h
  omega

theorem v_phi_h {a b : Nat} (e : Cob2Expr a b) : v_phi (v_h e) = v_psi e := by
  show v_psi e + 0 = v_psi e
  omega

theorem v_phi_sp (n : Nat) : v_phi (v_sp n) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show v_phi (pi1Comp v_s (v_sp k)) = _
    rw [v_phi_comp, ih, v_s, v_phi_h]
    simp only [v_psi]
    omega

theorem v_phi_rep (n m : Nat) : v_phi (v_rep n m) = (n : Int) - (m : Int) := by
  unfold v_rep
  rw [v_phi_comp, v_phi_inv, v_phi_sp, v_phi_sp]
  omega

theorem v_rep_inj {n m n' m' : Nat} (h : v_phi (v_rep n m) = v_phi (v_rep n' m')) :
    v_rep n m = v_rep n' m' := by
  rw [v_phi_rep, v_phi_rep] at h
  exact v_rep_eq (by omega)

theorem v_closed (e : Cob2Expr 0 0) : ∃ n m : Nat, v_h e = v_rep n m := by
  obtain ⟨n, m, h⟩ := v_key e
  refine ⟨n, m, ?_⟩
  rw [← h]
  exact v_h_eq (Cob2Rel.symm (Cob2Rel.trans (Cob2Rel.id_comp _) (Cob2Rel.comp_id _)))

end D212E

section D212F

def v_dg {A B : cob2Cat.Obj} (_f : cob2Cat.Hom A B) : cob2Cat.Hom B A :=
  v_cl (Cob2Expr.comp (v_tu A) (v_sg B))

theorem v_all_rep (γ : Pi1 v_D 0 0) : ∃ n m : Nat, γ = v_rep n m := by
  obtain ⟨Wp, Wm, h⟩ := (u_part2 cob2Cat (fun {A B} f => v_dg (A := A) (B := B) f)).1 γ
  obtain ⟨ep, hp⟩ := Quot.exists_rep (r := @Cob2Rel 0 0) Wp
  obtain ⟨em, hm⟩ := Quot.exists_rep (r := @Cob2Rel 0 0) Wm
  subst hp; subst hm
  have h' : γ = pi1Comp (v_h ep) (pi1Inv (v_h em)) := h
  obtain ⟨n1, m1, h1⟩ := v_closed ep
  obtain ⟨n2, m2, h2⟩ := v_closed em
  refine ⟨n1 + m2, m1 + n2, ?_⟩
  rw [h', h1, h2, v_rep_inv, v_rep_mul]

theorem v_injD (α β : Pi1 v_D 0 0) (h : v_phi α = v_phi β) : α = β := by
  obtain ⟨n, m, hα⟩ := v_all_rep α
  obtain ⟨n', m', hβ⟩ := v_all_rep β
  subst hα; subst hβ
  exact v_rep_inj h

def v_spE : Nat → Cob2Expr 0 0
  | 0 => Cob2Expr.id 0
  | n + 1 => Cob2Expr.comp (Cob2Expr.comp Cob2Expr.cap Cob2Expr.cup) (v_spE n)

theorem v_psi_spE (n : Nat) : v_psi (v_spE n) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [v_spE, v_psi, ih]; omega

theorem v_psi_handle (g : Nat) : v_psi (handlePow g) = - (g : Int) := by
  induction g with
  | zero => rfl
  | succ k ih => simp only [handlePow, v_psi, ih]; omega

def v_genE (g : Nat) : Cob2Expr 0 0 :=
  Cob2Expr.comp Cob2Expr.cap (Cob2Expr.comp (handlePow g) Cob2Expr.cup)

theorem v_psi_gen (g : Nat) : v_psi (v_genE g) = 1 - (g : Int) := by
  simp only [v_genE, v_psi, v_psi_handle]; omega

theorem v_surjW (γ : Pi1 v_D 0 0) : ∃ W : Cob2Hom 0 0, γ = pi1OfHom (C := v_D) W := by
  obtain ⟨n, m, h⟩ := v_all_rep γ
  refine ⟨v_cl (Cob2Expr.comp (v_spE n) (v_genE (m + 1))), ?_⟩
  apply v_injD
  show v_phi γ = v_phi (v_h (Cob2Expr.comp (v_spE n) (v_genE (m + 1))))
  rw [h, v_phi_rep, v_phi_h]
  simp only [v_psi, v_psi_spE, v_psi_gen]
  omega

theorem v_part3 :
    (pi1OfHom (genusSurf 1) = pi1Id cob2Cat.toSmallCat cob2Cat.unit ∧
     pi1Comp (pi1OfHom (genusSurf 2)) (pi1OfHom s2Cob) = pi1Id cob2Cat.toSmallCat cob2Cat.unit ∧
     (∀ γ : Pi1 cob2Cat.toSmallCat cob2Cat.unit cob2Cat.unit,
       ∃ W : cob2Cat.Hom cob2Cat.unit cob2Cat.unit, γ = pi1OfHom W) ∧
     ∃ φ : Pi1 cob2Cat.toSmallCat cob2Cat.unit cob2Cat.unit → Int,
       (∀ α β, φ (pi1Comp α β) = φ α + φ β) ∧
       (∀ α β, φ α = φ β → α = β) ∧
       (∀ k : Int, ∃ α, φ α = k) ∧
       φ (pi1OfHom s2Cob) = 1 ∧
       φ (pi1OfHom (genusSurf 1)) = 0 ∧
       (∀ g : Nat, φ (pi1OfHom (genusSurf g)) = 1 - Int.ofNat g) ∧
       (∀ e : Cob2Expr 0 0, 2 * φ (pi1OfHom (Quot.mk (@Cob2Rel 0 0) e)) = chiExpr e)) := by
  have g1 : v_h (v_genE 1) = pi1Id v_D 0 := by
    apply v_injD
    rw [v_phi_h, v_phi_id, v_psi_gen]
    rfl
  have g2 : pi1Comp (v_h (v_genE 2)) (v_h (Cob2Expr.comp Cob2Expr.cap Cob2Expr.cup)) =
      pi1Id v_D 0 := by
    apply v_injD
    rw [v_phi_comp, v_phi_h, v_phi_h, v_phi_id, v_psi_gen]
    rfl
  refine ⟨g1, g2, v_surjW, fun x => v_phi (X := 0) (Y := 0) x, ?_, v_injD, ?_, ?_, ?_, ?_, ?_⟩
  · intro α β
    exact v_phi_comp (X := 0) (Y := 0) (Z := 0) α β
  · intro k
    refine ⟨v_rep k.toNat (-k).toNat, ?_⟩
    show v_phi (v_rep k.toNat (-k).toNat) = k
    rw [v_phi_rep]
    omega
  · exact v_phi_h (Cob2Expr.comp Cob2Expr.cap Cob2Expr.cup)
  · show v_phi (v_h (v_genE 1)) = 0
    rw [g1]
    rfl
  · intro g
    show v_phi (v_h (v_genE g)) = _
    rw [v_phi_h, v_psi_gen]
    rfl
  · intro e
    show 2 * v_phi (v_h e) = _
    rw [v_phi_h, v_psi_chi]
    omega

theorem v_all : type_of% @main :=
  ⟨u_part1, u_part2, v_part3⟩

end D212F

end OMA.S_mo_512737

theorem OMA.solution : type_of% @OMA.S_mo_512737.main := OMA.S_mo_512737.v_all
