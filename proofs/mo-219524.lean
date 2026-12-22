import OMAStatements.S_mo_219524

namespace OMA.S_mo_219524

section D212G
variable (K : ClosedSymMonCat)

theorem vre {W X Y Z : K.Obj} {p : K.Hom Y Z} {q : K.Hom X Y} {r : K.Hom X Z}
    (h : K.comp p q = r) (s : K.Hom W X) : K.comp p (K.comp q s) = K.comp r s := by
  rw [← K.comp_assoc, h]

theorem vtl {X Y Z : K.Obj} (W : K.Obj) (g : K.Hom Y Z) (f : K.Hom X Y) :
    K.tensorMap (K.comp g f) (K.id W) = K.comp (K.tensorMap g (K.id W)) (K.tensorMap f (K.id W)) := by
  rw [← K.tensor_comp, K.id_comp]

theorem vtr {X Y Z : K.Obj} (W : K.Obj) (g : K.Hom Y Z) (f : K.Hom X Y) :
    K.tensorMap (K.id W) (K.comp g f) = K.comp (K.tensorMap (K.id W) g) (K.tensorMap (K.id W) f) := by
  rw [← K.tensor_comp, K.id_comp]

theorem vtx {X1 Y1 X2 Y2 : K.Obj} (f : K.Hom X1 Y1) (g : K.Hom X2 Y2) :
    K.tensorMap f g = K.comp (K.tensorMap f (K.id Y2)) (K.tensorMap (K.id X1) g) := by
  rw [← K.tensor_comp, K.comp_id, K.id_comp]

theorem vtx' {X1 Y1 X2 Y2 : K.Obj} (f : K.Hom X1 Y1) (g : K.Hom X2 Y2) :
    K.tensorMap f g = K.comp (K.tensorMap (K.id Y1) g) (K.tensorMap f (K.id X2)) := by
  rw [← K.tensor_comp, K.comp_id, K.id_comp]

theorem vinv_nat {A B A' B' : K.Obj} (i : CatIso K.Hom K.id K.comp A B)
    (j : CatIso K.Hom K.id K.comp A' B') (u : K.Hom A A') (v : K.Hom B B')
    (h : K.comp j.hom u = K.comp v i.hom) : K.comp u i.inv = K.comp j.inv v := by
  have e : K.comp j.inv (K.comp (K.comp j.hom u) i.inv) = K.comp u i.inv := by
    rw [← K.comp_assoc, ← K.comp_assoc, j.inv_hom, K.id_comp]
  rw [← e, h, K.comp_assoc, i.hom_inv, K.comp_id]

theorem van1 {X1 Y1 : K.Obj} (X2 X3 : K.Obj) (f : K.Hom X1 Y1) :
    K.comp (K.assoc Y1 X2 X3).hom (K.tensorMap (K.tensorMap f (K.id X2)) (K.id X3)) =
      K.comp (K.tensorMap f (K.id (K.tensorObj X2 X3))) (K.assoc X1 X2 X3).hom := by
  have h := K.assoc_nat f (K.id X2) (K.id X3)
  rw [K.tensor_id] at h
  exact h

theorem van2 {X2 Y2 : K.Obj} (X1 X3 : K.Obj) (f : K.Hom X2 Y2) :
    K.comp (K.assoc X1 Y2 X3).hom (K.tensorMap (K.tensorMap (K.id X1) f) (K.id X3)) =
      K.comp (K.tensorMap (K.id X1) (K.tensorMap f (K.id X3))) (K.assoc X1 X2 X3).hom :=
  K.assoc_nat (K.id X1) f (K.id X3)

theorem van3 {X3 Y3 : K.Obj} (X1 X2 : K.Obj) (f : K.Hom X3 Y3) :
    K.comp (K.assoc X1 X2 Y3).hom (K.tensorMap (K.id (K.tensorObj X1 X2)) f) =
      K.comp (K.tensorMap (K.id X1) (K.tensorMap (K.id X2) f)) (K.assoc X1 X2 X3).hom := by
  have h := K.assoc_nat (K.id X1) (K.id X2) f
  rw [K.tensor_id] at h
  exact h

theorem vtid_iso {A B : K.Obj} (W : K.Obj) (i : CatIso K.Hom K.id K.comp A B) :
    K.comp (K.tensorMap i.hom (K.id W)) (K.tensorMap i.inv (K.id W)) = K.id (K.tensorObj B W) := by
  rw [← K.tensor_comp, i.hom_inv, K.id_comp, K.tensor_id]

theorem vfaith {A B : K.Obj} (f g : K.Hom A B)
    (h : K.tensorMap f (K.id K.unit) = K.tensorMap g (K.id K.unit)) : f = g := by
  have e : ∀ u : K.Hom A B, u = K.comp (K.rightUnitor B).hom
      (K.comp (K.tensorMap u (K.id K.unit)) (K.rightUnitor A).inv) := by
    intro u
    rw [← K.comp_assoc, K.rightUnitor_nat, K.comp_assoc, (K.rightUnitor A).hom_inv, K.comp_id]
  rw [e f, e g, h]

theorem vkelly (X Y : K.Obj) :
    (K.rightUnitor (K.tensorObj X Y)).hom =
      K.comp (K.tensorMap (K.id X) (K.rightUnitor Y).hom) (K.assoc X Y K.unit).hom := by
  apply vfaith
  have P := K.pentagon X Y K.unit K.unit
  have hL : K.comp (K.tensorMap (K.id X) (K.tensorMap (K.id Y) (K.leftUnitor K.unit).hom))
      (K.comp (K.assoc X Y (K.tensorObj K.unit K.unit)).hom (K.assoc (K.tensorObj X Y) K.unit K.unit).hom) =
      K.comp (K.assoc X Y K.unit).hom
        (K.tensorMap (K.rightUnitor (K.tensorObj X Y)).hom (K.id K.unit)) := by
    rw [← K.comp_assoc, ← van3, K.comp_assoc, K.triangle]
  have hR : K.comp (K.tensorMap (K.id X) (K.tensorMap (K.id Y) (K.leftUnitor K.unit).hom))
      (K.comp (K.tensorMap (K.id X) (K.assoc Y K.unit K.unit).hom)
        (K.comp (K.assoc X (K.tensorObj Y K.unit) K.unit).hom
          (K.tensorMap (K.assoc X Y K.unit).hom (K.id K.unit)))) =
      K.comp (K.assoc X Y K.unit).hom
        (K.tensorMap (K.comp (K.tensorMap (K.id X) (K.rightUnitor Y).hom) (K.assoc X Y K.unit).hom)
          (K.id K.unit)) := by
    rw [← K.comp_assoc, ← vtr, K.triangle, ← K.comp_assoc, ← van2, K.comp_assoc, vtl]
  rw [P] at hL
  have h2 := hL.symm.trans hR
  have h3 := congrArg (K.comp (K.assoc X Y K.unit).inv) h2
  rw [← K.comp_assoc, ← K.comp_assoc, (K.assoc X Y K.unit).inv_hom, K.id_comp, K.id_comp] at h3
  exact h3

end D212G

section D212H
variable (K : ClosedSymMonCat)

theorem vre3 {V W X Y Z : K.Obj} {p : K.Hom Y Z} {q : K.Hom X Y} {r : K.Hom W X}
    {x : K.Hom V Z} {y : K.Hom W V}
    (h : K.comp p (K.comp q r) = K.comp x y) {U : K.Obj} (s : K.Hom U W) :
    K.comp p (K.comp q (K.comp r s)) = K.comp x (K.comp y s) := by
  rw [← K.comp_assoc q, ← K.comp_assoc, h, K.comp_assoc]

theorem vleft_inv {A B : K.Obj} (u : K.Hom B A) (v : K.Hom A B) (w : K.Hom B A)
    (huv : K.comp u v = K.id A) (hvw : K.comp v w = K.id B) : u = w := by
  rw [← K.comp_id u, ← hvw, ← K.comp_assoc, huv, K.id_comp]

def veta {Y Ys : K.Obj} (coev : K.Hom K.unit (K.tensorObj Y Ys)) (Z : K.Obj) :
    K.Hom Z (K.tensorObj (K.tensorObj Z Y) Ys) :=
  K.comp (K.assoc Z Y Ys).inv (K.comp (K.tensorMap (K.id Z) coev) (K.rightUnitor Z).inv)

def veps {Y Ys : K.Obj} (eval : K.Hom (K.tensorObj Ys Y) K.unit) (W : K.Obj) :
    K.Hom (K.tensorObj (K.tensorObj W Ys) Y) W :=
  K.comp (K.rightUnitor W).hom (K.comp (K.tensorMap (K.id W) eval) (K.assoc W Ys Y).hom)

theorem vrinv_tensor (Z Y : K.Obj) :
    K.tensorMap (K.rightUnitor Z).inv (K.id Y) =
      K.comp (K.assoc Z K.unit Y).inv (K.tensorMap (K.id Z) (K.leftUnitor Y).inv) := by
  apply vleft_inv K _ (K.comp (K.tensorMap (K.id Z) (K.leftUnitor Y).hom) (K.assoc Z K.unit Y).hom)
  · rw [K.triangle, ← vtl, (K.rightUnitor Z).inv_hom, K.tensor_id]
  · rw [K.comp_assoc, vre K (K.assoc Z K.unit Y).hom_inv, K.id_comp, ← vtr,
      (K.leftUnitor Y).hom_inv, K.tensor_id]

theorem vkelly_inv (X Y : K.Obj) :
    K.comp (K.rightUnitor (K.tensorObj X Y)).hom (K.assoc X Y K.unit).inv =
      K.tensorMap (K.id X) (K.rightUnitor Y).hom := by
  rw [vkelly, K.comp_assoc, (K.assoc X Y K.unit).hom_inv, K.comp_id]

theorem vtriId {Y Ys : K.Obj} (coev : K.Hom K.unit (K.tensorObj Y Ys))
    (eval : K.Hom (K.tensorObj Ys Y) K.unit)
    (zig : K.comp (K.rightUnitor Y).hom
      (K.comp (K.tensorMap (K.id Y) eval)
        (K.comp (K.assoc Y Ys Y).hom
          (K.comp (K.tensorMap coev (K.id Y)) (K.leftUnitor Y).inv))) = K.id Y)
    (Z : K.Obj) :
    K.comp (veps K eval (K.tensorObj Z Y)) (K.tensorMap (veta K coev Z) (K.id Y)) =
      K.id (K.tensorObj Z Y) := by
  have h2 := vinv_nat K (K.assoc Z K.unit Y) (K.assoc Z (K.tensorObj Y Ys) Y) _ _
    (van2 K Z Y coev)
  have P := K.pentagon Z Y Ys Y
  have h3 : K.comp (K.assoc (K.tensorObj Z Y) Ys Y).hom
      (K.comp (K.tensorMap (K.assoc Z Y Ys).inv (K.id Y)) (K.assoc Z (K.tensorObj Y Ys) Y).inv) =
      K.comp (K.assoc Z Y (K.tensorObj Ys Y)).inv (K.tensorMap (K.id Z) (K.assoc Y Ys Y).hom) := by
    have e : ∀ u : K.Hom (K.tensorObj Z (K.tensorObj (K.tensorObj Y Ys) Y))
        (K.tensorObj (K.tensorObj Z Y) (K.tensorObj Ys Y)),
        u = K.comp (K.assoc Z Y (K.tensorObj Ys Y)).inv (K.comp (K.assoc Z Y (K.tensorObj Ys Y)).hom u) := by
      intro u
      rw [← K.comp_assoc, (K.assoc Z Y (K.tensorObj Ys Y)).inv_hom, K.id_comp]
    rw [e (K.comp (K.assoc (K.tensorObj Z Y) Ys Y).hom _), ← K.comp_assoc _ (K.assoc _ Ys Y).hom, P]
    rw [K.comp_assoc, K.comp_assoc, vre K (vtid_iso K Y (K.assoc Z Y Ys)), K.id_comp,
      (K.assoc Z (K.tensorObj Y Ys) Y).hom_inv, K.comp_id]
  have h4 := vinv_nat K (K.assoc Z Y (K.tensorObj Ys Y)) (K.assoc Z Y K.unit) _ _
    (van3 K Z Y eval)
  unfold veps veta
  rw [vtl, vtl, vrinv_tensor]
  simp only [K.comp_assoc]
  rw [vre K h2]
  simp only [K.comp_assoc]
  rw [vre3 K h3]
  rw [vre K h4]
  simp only [K.comp_assoc]
  rw [vre K (vkelly_inv K Z Y)]
  rw [← vtr, ← vtr, ← vtr, ← vtr, zig, K.tensor_id]

theorem veta_nat {Y Ys : K.Obj} (coev : K.Hom K.unit (K.tensorObj Y Ys)) {Z Z' : K.Obj}
    (h : K.Hom Z Z') :
    K.comp (veta K coev Z') h =
      K.comp (K.tensorMap (K.tensorMap h (K.id Y)) (K.id Ys)) (veta K coev Z) := by
  have e1 := vinv_nat K (K.rightUnitor Z) (K.rightUnitor Z') _ _ (K.rightUnitor_nat h)
  have e2 : K.comp (K.tensorMap (K.id Z') coev) (K.tensorMap h (K.id K.unit)) =
      K.comp (K.tensorMap h (K.id (K.tensorObj Y Ys))) (K.tensorMap (K.id Z) coev) := by
    rw [← vtx', ← vtx]
  have e3 := vinv_nat K (K.assoc Z Y Ys) (K.assoc Z' Y Ys) _ _ (van1 K Y Ys h)
  unfold veta
  simp only [K.comp_assoc]
  rw [← e1, vre K e2]
  simp only [K.comp_assoc]
  rw [← K.comp_assoc (K.assoc Z' Y Ys).inv, ← e3, K.comp_assoc]

theorem veps_nat {Y Ys : K.Obj} (eval : K.Hom (K.tensorObj Ys Y) K.unit) {W W' : K.Obj}
    (f : K.Hom W W') :
    K.comp (veps K eval W') (K.tensorMap (K.tensorMap f (K.id Ys)) (K.id Y)) =
      K.comp f (veps K eval W) := by
  unfold veps
  simp only [K.comp_assoc]
  rw [van1 K Ys Y f, ← K.comp_assoc (K.tensorMap (K.id W') eval), ← vtx', vtx,
    K.comp_assoc, ← K.comp_assoc (K.rightUnitor W').hom, K.rightUnitor_nat, K.comp_assoc]

end D212H

section D212N
variable {C D : ClosedSymMonCat} (N : StrongSymMonFunctor C D)

theorem vmnl {A A' : C.Obj} (Y : C.Obj) (f : C.Hom A A') :
    D.comp (N.mu A' Y).hom (D.tensorMap (N.map f) (D.id (N.obj Y))) =
      D.comp (N.map (C.tensorMap f (C.id Y))) (N.mu A Y).hom := by
  rw [← N.map_id]
  exact N.mu_nat f (C.id Y)

theorem vmnr {A A' : C.Obj} (Y : C.Obj) (f : C.Hom A A') :
    D.comp (N.mu Y A').hom (D.tensorMap (D.id (N.obj Y)) (N.map f)) =
      D.comp (N.map (C.tensorMap (C.id Y) f)) (N.mu Y A).hom := by
  rw [← N.map_id]
  exact N.mu_nat (C.id Y) f

theorem vmapinv {A B : C.Obj} (i : CatIso C.Hom C.id C.comp A B) :
    D.comp (N.map i.inv) (N.map i.hom) = D.id (N.obj A) := by
  rw [← N.map_comp, i.inv_hom, N.map_id]

theorem vmapinv' {A B : C.Obj} (i : CatIso C.Hom C.id C.comp A B) :
    D.comp (N.map i.hom) (N.map i.inv) = D.id (N.obj B) := by
  rw [← N.map_comp, i.hom_inv, N.map_id]

theorem vmru (A : C.Obj) :
    D.comp (N.map (C.rightUnitor A).hom) (N.mu A C.unit).hom =
      D.comp (D.rightUnitor (N.obj A)).hom (D.tensorMap (D.id (N.obj A)) N.eps.inv) := by
  rw [← N.mu_rightUnitor A]
  try simp only [D.comp_assoc]
  rw [← vtr, N.eps.hom_inv, D.tensor_id, D.comp_id]

theorem vmlu (A : C.Obj) :
    D.comp (N.mu C.unit A).hom (D.tensorMap N.eps.hom (D.id (N.obj A))) =
      D.comp (N.map (C.leftUnitor A).inv) (D.leftUnitor (N.obj A)).hom := by
  rw [← N.mu_leftUnitor A, ← D.comp_assoc, vmapinv, D.id_comp]

theorem vmru' (A : C.Obj) :
    D.comp (D.tensorMap (D.id (N.obj A)) N.eps.hom) (D.rightUnitor (N.obj A)).inv =
      D.comp (N.mu A C.unit).inv (N.map (C.rightUnitor A).inv) := by
  symm
  apply vleft_inv D _ (D.comp (N.map (C.rightUnitor A).hom) (N.mu A C.unit).hom)
  · simp only [D.comp_assoc]
    rw [vre D (vmapinv N (C.rightUnitor A)), D.id_comp, (N.mu A C.unit).inv_hom]
  · simp only [D.comp_assoc]
    rw [← D.comp_assoc (N.mu A C.unit).hom, ← D.comp_assoc (N.map (C.rightUnitor A).hom),
      N.mu_rightUnitor A, (D.rightUnitor (N.obj A)).hom_inv]

def vcoev' {X Xs : C.Obj} (coev : C.Hom C.unit (C.tensorObj X Xs)) :
    D.Hom D.unit (D.tensorObj (N.obj X) (N.obj Xs)) :=
  D.comp (N.mu X Xs).inv (D.comp (N.map coev) N.eps.hom)

def veval' {X Xs : C.Obj} (eval : C.Hom (C.tensorObj Xs X) C.unit) :
    D.Hom (D.tensorObj (N.obj Xs) (N.obj X)) D.unit :=
  D.comp N.eps.inv (D.comp (N.map eval) (N.mu Xs X).hom)

theorem vzig' {X : C.Obj} (dX : IsDualizable C X) :
    D.comp (D.rightUnitor (N.obj X)).hom
      (D.comp (D.tensorMap (D.id (N.obj X)) (veval' N dX.eval))
        (D.comp (D.assoc (N.obj X) (N.obj dX.dual) (N.obj X)).hom
          (D.comp (D.tensorMap (vcoev' N dX.coev) (D.id (N.obj X)))
            (D.leftUnitor (N.obj X)).inv))) = D.id (N.obj X) := by
  have hz := congrArg N.map dX.zig
  rw [N.map_id] at hz
  simp only [N.map_comp] at hz
  refine Eq.trans ?_ hz
  unfold veval' vcoev'
  rw [vtr, vtr, vtl, vtl]
  try simp only [D.comp_assoc]
  rw [vre D (vmru N X).symm]
  try simp only [D.comp_assoc]
  rw [vre D (vmnr N X dX.eval)]
  try simp only [D.comp_assoc]
  have ma := N.mu_assoc X dX.dual X
  rw [vre3 D ma.symm]
  try simp only [D.comp_assoc]
  rw [vre D (vtid_iso D (N.obj X) (N.mu X dX.dual)), D.id_comp]
  try simp only [D.comp_assoc]
  rw [vre D (vmnl N X dX.coev)]
  try simp only [D.comp_assoc]
  rw [vre D (vmlu N X), D.comp_assoc, (D.leftUnitor (N.obj X)).hom_inv, D.comp_id]

end D212N

section D212M
variable {C D : ClosedSymMonCat} (N : StrongSymMonFunctor C D)

theorem vre3' (K : ClosedSymMonCat) {V W X Y Z : K.Obj} {p : K.Hom Y Z} {q : K.Hom X Y}
    {r : K.Hom W X} {x : K.Hom W Z} (h : K.comp p (K.comp q r) = x) (s : K.Hom V W) :
    K.comp p (K.comp q (K.comp r s)) = K.comp x s := by
  rw [← h, K.comp_assoc, K.comp_assoc]

theorem vmai (A Y Z : C.Obj) :
    D.comp (D.assoc (N.obj A) (N.obj Y) (N.obj Z)).inv
      (D.comp (D.tensorMap (D.id (N.obj A)) (N.mu Y Z).inv) (N.mu A (C.tensorObj Y Z)).inv) =
    D.comp (D.tensorMap (N.mu A Y).inv (D.id (N.obj Z)))
      (D.comp (N.mu (C.tensorObj A Y) Z).inv (N.map (C.assoc A Y Z).inv)) := by
  apply vleft_inv D _ (D.comp (N.map (C.assoc A Y Z).hom)
    (D.comp (N.mu (C.tensorObj A Y) Z).hom (D.tensorMap (N.mu A Y).hom (D.id (N.obj Z)))))
  · rw [N.mu_assoc]
    simp only [D.comp_assoc]
    rw [vre D (N.mu A (C.tensorObj Y Z)).inv_hom, D.id_comp, ← D.comp_assoc (D.tensorMap _ _),
      ← vtr, (N.mu Y Z).inv_hom, D.tensor_id, D.id_comp, (D.assoc _ _ _).inv_hom]
  · simp only [D.comp_assoc]
    rw [vre D (vtid_iso D (N.obj Z) (N.mu A Y)), D.id_comp,
      vre D (N.mu (C.tensorObj A Y) Z).hom_inv, D.id_comp, vmapinv']

variable (X E : C.Obj) (dX : IsDualizable C X)

def valpha : C.Hom (C.tensorObj E dX.dual) (C.ihom X E) := C.curry (veps C dX.eval E)

def vt : C.Hom (C.ihom X E) (C.tensorObj E dX.dual) :=
  C.comp (C.tensorMap (C.ev X E) (C.id dX.dual)) (veta C dX.coev (C.ihom X E))

theorem vat : C.comp (valpha X E dX) (vt X E dX) = C.id (C.ihom X E) := by
  have h : C.comp (C.ev X E) (C.tensorMap (C.comp (valpha X E dX) (vt X E dX)) (C.id X)) =
      C.comp (C.ev X E) (C.tensorMap (C.id (C.ihom X E)) (C.id X)) := by
    rw [C.tensor_id, C.comp_id, vtl, ← C.comp_assoc, valpha, C.ev_curry, vt, vtl,
      ← C.comp_assoc, veps_nat, C.comp_assoc, vtriId C dX.coev dX.eval dX.zig, C.comp_id]
  have h2 := congrArg C.curry h
  rw [C.curry_ev, C.curry_ev] at h2
  exact h2

def vTh {Z : D.Obj} (h : D.Hom Z (N.obj (C.ihom X E))) :
    D.Hom (D.tensorObj Z (N.obj X)) (N.obj E) :=
  D.comp (N.map (C.ev X E)) (D.comp (N.mu (C.ihom X E) X).hom (D.tensorMap h (D.id (N.obj X))))

def vLam {Z : D.Obj} (k : D.Hom (D.tensorObj Z (N.obj X)) (N.obj E)) :
    D.Hom Z (N.obj (C.ihom X E)) :=
  D.comp (N.map (valpha X E dX))
    (D.comp (N.mu E dX.dual).hom
      (D.comp (D.tensorMap k (D.id (N.obj dX.dual))) (veta D (vcoev' N dX.coev) Z)))

theorem vU :
    D.comp (N.map (C.ev X E))
      (D.comp (N.mu (C.ihom X E) X).hom
        (D.tensorMap (D.comp (N.map (valpha X E dX)) (N.mu E dX.dual).hom) (D.id (N.obj X)))) =
    veps D (veval' N dX.eval) (N.obj E) := by
  rw [vtl, vre D (vmnl N X (valpha X E dX))]
  simp only [D.comp_assoc]
  rw [← D.comp_assoc (N.map (C.ev X E)), ← N.map_comp, valpha, C.ev_curry]
  unfold veps veval'
  simp only [N.map_comp, D.comp_assoc]
  rw [N.mu_assoc]
  try simp only [D.comp_assoc]
  rw [vre D (vmnr N E dX.eval).symm]
  try simp only [D.comp_assoc]
  rw [vre D (vmru N E), vtr, vtr]
  simp only [D.comp_assoc]

theorem vThLam {Z : D.Obj} (k : D.Hom (D.tensorObj Z (N.obj X)) (N.obj E)) :
    vTh N X E (vLam N X E dX k) = k := by
  have hL : vLam N X E dX k = D.comp (D.comp (N.map (valpha X E dX)) (N.mu E dX.dual).hom)
      (D.comp (D.tensorMap k (D.id (N.obj dX.dual))) (veta D (vcoev' N dX.coev) Z)) := by
    unfold vLam
    simp only [D.comp_assoc]
  unfold vTh
  rw [hL, vtl, vtl D (N.obj X) (D.tensorMap k (D.id (N.obj dX.dual))),
    vre3' D (vU N X E dX), ← D.comp_assoc, veps_nat, D.comp_assoc,
    vtriId D _ _ (vzig' N dX), D.comp_id]

theorem vV :
    vLam N X E dX (D.comp (N.map (C.ev X E)) (N.mu (C.ihom X E) X).hom) =
      D.id (N.obj (C.ihom X E)) := by
  have e1 := vinv_nat D (N.mu (C.ihom X E) C.unit) (N.mu (C.ihom X E) (C.tensorObj X dX.dual))
    _ _ (vmnr N (C.ihom X E) dX.coev)
  unfold vLam veta vcoev'
  rw [vtr, vtr]
  simp only [D.comp_assoc]
  rw [vmru' N (C.ihom X E), vre D e1]
  try simp only [D.comp_assoc]
  rw [vre3 D (vmai N (C.ihom X E) X dX.dual)]
  try simp only [D.comp_assoc]
  rw [vtl, D.comp_assoc, vre D (vtid_iso D (N.obj dX.dual) (N.mu (C.ihom X E) X)),
    D.id_comp, vre D (vmnl N dX.dual (C.ev X E))]
  try simp only [D.comp_assoc]
  rw [vre D (N.mu (C.tensorObj (C.ihom X E) X) dX.dual).hom_inv, D.id_comp]
  simp only [← N.map_comp]
  have hat := vat X E dX
  unfold vt veta at hat
  try simp only [C.comp_assoc] at hat
  exact (congrArg N.map hat).trans (N.map_id _)

theorem vLamTh {Z : D.Obj} (h : D.Hom Z (N.obj (C.ihom X E))) :
    vLam N X E dX (vTh N X E h) =
      D.comp (vLam N X E dX (D.comp (N.map (C.ev X E)) (N.mu (C.ihom X E) X).hom)) h := by
  unfold vTh vLam
  rw [← D.comp_assoc (N.map (C.ev X E)), vtl]
  simp only [D.comp_assoc]
  rw [← veta_nat]

theorem vpart1 (C D : ClosedSymMonCat) (N : StrongSymMonFunctor C D) (X E : C.Obj)
    (dX : IsDualizable C X) : IsIso D (hhrPhi C D N X E) := by
  let ψ := vLam N X E dX (D.ev (N.obj X) (N.obj E))
  have hTψ : vTh N X E ψ = D.ev (N.obj X) (N.obj E) := vThLam N X E dX _
  have hev : D.comp (D.ev (N.obj X) (N.obj E)) (D.tensorMap (hhrPhi C D N X E) (D.id (N.obj X))) =
      D.comp (N.map (C.ev X E)) (N.mu (C.ihom X E) X).hom := D.ev_curry _
  refine ⟨ψ, ?_, ?_⟩
  · have h1 : vTh N X E (D.comp ψ (hhrPhi C D N X E)) =
        vTh N X E (D.id (N.obj (C.ihom X E))) := by
      unfold vTh
      rw [D.tensor_id, D.comp_id, vtl, ← D.comp_assoc (N.mu _ _).hom, ← D.comp_assoc (N.map _)]
      show D.comp (vTh N X E ψ) _ = _
      rw [hTψ, hev]
    have h2 := congrArg (vLam N X E dX) h1
    rw [vLamTh, vLamTh, vV, D.id_comp, D.id_comp] at h2
    exact h2
  · have h1 : D.comp (D.ev (N.obj X) (N.obj E))
        (D.tensorMap (D.comp (hhrPhi C D N X E) ψ) (D.id (N.obj X))) =
        D.comp (D.ev (N.obj X) (N.obj E)) (D.tensorMap (D.id _) (D.id (N.obj X))) := by
      rw [D.tensor_id, D.comp_id, vtl, ← D.comp_assoc, hev, D.comp_assoc]
      exact hTψ
    have h2 := congrArg D.curry h1
    rw [D.curry_ev, D.curry_ev] at h2
    exact h2

end D212M

section D212P0

theorem vx0 (f : Bool) : xor false f = f := by cases f <;> rfl
theorem vx0' (f : Bool) : xor f false = f := by cases f <;> rfl

def vBc : ClosedSymMonCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun g f => xor g f
  id_comp := fun f => vx0 f
  comp_id := fun f => vx0' f
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl
  tensorObj := fun _ _ => ()
  tensorMap := fun f g => xor f g
  tensor_id := fun _ _ => rfl
  tensor_comp := fun g1 f1 g2 f2 => by cases g1 <;> cases f1 <;> cases g2 <;> cases f2 <;> rfl
  unit := ()
  assoc := fun _ _ _ => ⟨false, false, rfl, rfl⟩
  assoc_nat := fun f1 f2 f3 => by cases f1 <;> cases f2 <;> cases f3 <;> rfl
  leftUnitor := fun _ => ⟨false, false, rfl, rfl⟩
  leftUnitor_nat := fun f => by cases f <;> rfl
  rightUnitor := fun _ => ⟨false, false, rfl, rfl⟩
  rightUnitor_nat := fun f => by cases f <;> rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl
  braiding := fun _ _ => ⟨false, false, rfl, rfl⟩
  braiding_nat := fun f1 f2 => by cases f1 <;> cases f2 <;> rfl
  braiding_symm := fun _ _ => rfl
  ihom := fun _ _ => ()
  ev := fun _ _ => false
  curry := fun f => f
  ev_curry := fun f => by cases f <;> rfl
  curry_ev := fun g => by cases g <;> rfl

def vNid : StrongSymMonFunctor vBc vBc where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  eps := ⟨false, false, rfl, rfl⟩
  mu := fun _ _ => ⟨false, false, rfl, rfl⟩
  mu_nat := fun f1 f2 => by cases f1 <;> cases f2 <;> rfl
  mu_assoc := fun _ _ _ => rfl
  mu_leftUnitor := fun _ => rfl
  mu_rightUnitor := fun _ => rfl
  mu_braiding := fun _ _ => rfl

def vdual : IsDualizable vBc () where
  dual := ()
  coev := false
  eval := false
  zig := rfl
  zag := rfl

theorem vpart0 : ∃ (C D : ClosedSymMonCat) (N : StrongSymMonFunctor C D) (X : C.Obj),
      Nonempty (IsDualizable C X) ∧ ∃ (f g : D.Hom (N.obj X) (N.obj X)), f ≠ g :=
  ⟨vBc, vBc, vNid, (), ⟨vdual⟩, true, false, Bool.noConfusion⟩

end D212P0

section D212Q

def vev2 : F2Tensor f2Ground f2Ground → Bool :=
  liftBilinear (Z := f2Ground) (fun a b => a && b)
    (fun a1 a2 b => by cases a1 <;> cases a2 <;> cases b <;> rfl)
    (fun a b1 b2 => by cases a <;> cases b1 <;> cases b2 <;> rfl)
    (fun b => by cases b <;> rfl)
    (fun a => by cases a <;> rfl)

theorem vev2_add (x y : F2Tensor f2Ground f2Ground) :
    vev2 (f2TensorAdd x y) = xor (vev2 x) (vev2 y) := by
  induction x using Quot.ind with
  | _ l1 => induction y using Quot.ind with
    | _ l2 =>
      show evalList (Z := f2Ground) (fun a b => a && b) (l1 ++ l2) =
        xor (evalList (Z := f2Ground) (fun a b => a && b) l1)
          (evalList (Z := f2Ground) (fun a b => a && b) l2)
      induction l1 with
      | nil => exact (vx0 _).symm
      | cons p rest ih =>
        show xor (p.1 && p.2) (evalList (Z := f2Ground) (fun a b => a && b) (rest ++ l2)) =
          xor (xor (p.1 && p.2) (evalList (Z := f2Ground) (fun a b => a && b) rest)) _
        rw [ih]
        cases (p.1 && p.2) <;> cases evalList (Z := f2Ground) (fun a b => a && b) rest <;>
          cases evalList (Z := f2Ground) (fun a b => a && b) l2 <;> rfl

theorem vev2_pure (a b : Bool) : vev2 (pureTensor a b) = (a && b) := by
  show xor (a && b) false = (a && b)
  exact vx0' _

theorem vev2_zero : vev2 (Quot.mk (TensorRel f2Ground f2Ground) []) = false := rfl

def vM : List ((Nat → Bool) × (Nat → Bool)) → Nat → Nat → Bool
  | [] => fun _ _ => false
  | p :: rest => fun i j => xor (p.1 i && p.2 j) (vM rest i j)

theorem vev2_norm (l : List ((Nat → Bool) × (Nat → Bool))) (i j : Nat) :
    vev2 (normPhi Nat f2Ground (Quot.mk _ l) (i, j)) = vM l i j := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    show vev2 (f2TensorAdd (pureTensor (p.1 i) (p.2 j)) (normPhi Nat f2Ground (Quot.mk _ rest) (i, j))) = _
    rw [vev2_add, vev2_pure, ih]
    rfl

theorem vev2_delta (i j : Nat) : vev2 (kroneckerDelta (i, j)) = decide (i = j) := by
  unfold kroneckerDelta
  by_cases h : i = j
  · rw [if_pos h, vev2_pure, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

def vT (g : Nat → Bool) (b0 : Nat) (l : List ((Nat → Bool) × (Nat → Bool))) :
    List ((Nat → Bool) × (Nat → Bool)) :=
  l.map (fun p => (p.1, fun j => xor (p.2 j) (p.2 b0 && g j)))

def vX (b0 : Nat) : List ((Nat → Bool) × (Nat → Bool)) → Nat → Bool
  | [] => fun _ => false
  | p :: rest => fun i => xor (p.2 b0 && p.1 i) (vX b0 rest i)

theorem velim (g : Nat → Bool) (b0 : Nat) (l : List ((Nat → Bool) × (Nat → Bool))) :
    ∀ (f : Nat → Bool) (i j : Nat),
      xor (f i && g j) (vM l i j) =
        xor ((xor (f i) (vX b0 l i)) && g j) (vM (vT g b0 l) i j) := by
  induction l with
  | nil =>
    intro f i j
    show xor (f i && g j) false = xor ((xor (f i) false) && g j) false
    cases f i <;> cases g j <;> rfl
  | cons p rest ih =>
    intro f i j
    have h := ih (fun i' => xor (f i') (p.2 b0 && p.1 i')) i j
    show xor (f i && g j) (xor (p.1 i && p.2 j) (vM rest i j)) =
      xor ((xor (f i) (xor (p.2 b0 && p.1 i) (vX b0 rest i))) && g j)
        (xor (p.1 i && xor (p.2 j) (p.2 b0 && g j)) (vM (vT g b0 rest) i j))
    have e1 : (xor (f i) (xor (p.2 b0 && p.1 i) (vX b0 rest i))) =
        xor (xor (f i) (p.2 b0 && p.1 i)) (vX b0 rest i) := by
      cases f i <;> cases (p.2 b0 && p.1 i) <;> cases vX b0 rest i <;> rfl
    rw [e1]
    revert h
    cases f i <;> cases g j <;> cases p.1 i <;> cases p.2 j <;> cases p.2 b0 <;>
      cases vX b0 rest i <;> cases vM rest i j <;>
      cases vM (vT g b0 rest) i j <;> decide

theorem vT_col (g : Nat → Bool) (b0 : Nat) (hg : g b0 = true)
    (l : List ((Nat → Bool) × (Nat → Bool))) (i : Nat) : vM (vT g b0 l) i b0 = false := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    show xor (p.1 i && xor (p.2 b0) (p.2 b0 && g b0)) (vM (vT g b0 rest) i b0) = false
    rw [ih, hg]
    cases p.1 i <;> cases p.2 b0 <;> rfl

def vS (s : Nat → Nat) (l : List ((Nat → Bool) × (Nat → Bool))) :
    List ((Nat → Bool) × (Nat → Bool)) :=
  l.map (fun p => (fun i => p.1 (s i), fun j => p.2 (s j)))

theorem vS_M (s : Nat → Nat) (l : List ((Nat → Bool) × (Nat → Bool))) (a b : Nat) :
    vM (vS s l) a b = vM l (s a) (s b) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    show xor (p.1 (s a) && p.2 (s b)) (vM (vS s rest) a b) = _
    rw [ih]
    rfl

theorem vrank : ∀ (r : Nat) (l : List ((Nat → Bool) × (Nat → Bool))), l.length ≤ r →
    ¬ ∀ a b, a ≤ r → b ≤ r → vM l a b = decide (a = b) := by
  intro r
  induction r with
  | zero =>
    intro l hl H
    cases l with
    | nil => exact Bool.noConfusion (H 0 0 (Nat.le_refl 0) (Nat.le_refl 0))
    | cons p rest => exact absurd hl (by simp)
  | succ r ih =>
    intro l hl H
    cases l with
    | nil => exact Bool.noConfusion (H 0 0 (Nat.zero_le _) (Nat.zero_le _))
    | cons p rest =>
      have hlen : rest.length ≤ r := by simp at hl; omega
      by_cases hA : ∀ b, b ≤ r + 1 → p.2 b = false
      · apply ih rest hlen
        intro a b ha hb
        have h1 := H a b (by omega) (by omega)
        have h2 := hA b (by omega)
        show vM rest a b = _
        rw [← h1]
        show _ = xor (p.1 a && p.2 b) (vM rest a b)
        rw [h2]
        cases p.1 a <;> exact (vx0 _).symm
      · have hB : ∃ b0, b0 ≤ r + 1 ∧ p.2 b0 = true := by
          apply Classical.byContradiction
          intro hn
          apply hA
          intro b hb
          cases hpb : p.2 b with
          | false => rfl
          | true => exact absurd ⟨b, hb, hpb⟩ hn
        obtain ⟨b0, hb0, hg⟩ := hB
        let f' := fun i => xor (p.1 i) (vX b0 rest i)
        have hE : ∀ i j, vM (p :: rest) i j =
            xor (f' i && p.2 j) (vM (vT p.2 b0 rest) i j) :=
          fun i j => velim p.2 b0 rest p.1 i j
        have hf : ∀ i, i ≤ r + 1 → f' i = decide (i = b0) := by
          intro i hi
          have h1 := H i b0 hi hb0
          rw [hE, vT_col p.2 b0 hg, hg] at h1
          rw [← h1]
          cases f' i <;> rfl
        let s := fun a => if a < b0 then a else a + 1
        apply ih (vS s (vT p.2 b0 rest)) (by simp [vS, vT]; omega)
        intro a b ha hb
        rw [vS_M]
        have hsa : s a ≤ r + 1 := by simp only [s]; split <;> omega
        have hsb : s b ≤ r + 1 := by simp only [s]; split <;> omega
        have hne : s a ≠ b0 := by simp only [s]; split <;> omega
        have h1 := H (s a) (s b) hsa hsb
        rw [hE, hf (s a) hsa, decide_eq_false hne] at h1
        rw [show (false && p.2 (s b)) = false from rfl, vx0] at h1
        rw [h1]
        have hiff : (s a = s b) ↔ (a = b) := by simp only [s]; split <;> split <;> omega
        by_cases hab : a = b
        · rw [decide_eq_true hab, decide_eq_true (hiff.mpr hab)]
        · rw [decide_eq_false hab, decide_eq_false (fun h => hab (hiff.mp h))]

theorem vkron :
    swapProd Nat f2Ground kroneckerDelta = kroneckerDelta ∧
      ¬ ∃ t, normPhi Nat f2Ground t = kroneckerDelta := by
  refine ⟨?_, ?_⟩
  · funext p
    show swapTensor (kroneckerDelta (p.2, p.1)) = kroneckerDelta p
    unfold kroneckerDelta
    by_cases h : p.1 = p.2
    · rw [if_pos h.symm, if_pos h]; rfl
    · rw [if_neg (fun h' => h h'.symm), if_neg h]; rfl
  · intro ⟨t, ht⟩
    induction t using Quot.ind with
    | _ l =>
      apply vrank l.length l (Nat.le_refl _)
      intro a b _ _
      exact (vev2_norm l a b).symm.trans
        ((congrArg (fun F => vev2 (F (a, b))) ht).trans (vev2_delta a b))

end D212Q

section D212R

theorem vswap_add {A : F2Vec} (x y : F2Tensor A A) :
    swapTensor (f2TensorAdd x y) = f2TensorAdd (swapTensor x) (swapTensor y) := by
  induction x using Quot.ind with
  | _ l1 => induction y using Quot.ind with
    | _ l2 =>
      show Quot.mk _ (swapTensorList (l1 ++ l2)) = Quot.mk _ (swapTensorList l1 ++ swapTensorList l2)
      congr 1
      induction l1 with
      | nil => rfl
      | cons p rest ih =>
        obtain ⟨a, b⟩ := p
        show (b, a) :: swapTensorList (rest ++ l2) = (b, a) :: (swapTensorList rest ++ swapTensorList l2)
        rw [ih]

theorem vequiv (I : Type) (V : F2Vec) (t : F2Tensor (f2Prod I V) (f2Prod I V)) :
    normPhi I V (swapTensor t) = swapProd I V (normPhi I V t) := by
  induction t using Quot.ind with
  | _ l =>
    induction l with
    | nil => rfl
    | cons q rest ih =>
      obtain ⟨a, b⟩ := q
      funext p
      have ih' := congrFun ih p
      show f2TensorAdd (pureTensor (b p.1) (a p.2))
          (normPhi I V (swapTensor (Quot.mk _ rest)) p) =
        swapTensor (f2TensorAdd (pureTensor (a p.2) (b p.1)) (normPhi I V (Quot.mk _ rest) (p.2, p.1)))
      rw [ih', vswap_add]
      rfl

def vvsum (Z : F2Vec) : Nat → (Nat → Z.Carrier) → Z.Carrier
  | 0, _ => Z.zero
  | m + 1, F => Z.add (vvsum Z m F) (F m)

def vsel (Z : F2Vec) : Bool → Z.Carrier → Z.Carrier
  | true, x => x
  | false, _ => Z.zero

theorem vadd_zero (Z : F2Vec) (x : Z.Carrier) : Z.add x Z.zero = x := by
  rw [Z.add_comm, Z.zero_add]

theorem vadd4 (Z : F2Vec) (a b c d : Z.Carrier) :
    Z.add (Z.add a b) (Z.add c d) = Z.add (Z.add a c) (Z.add b d) := by
  rw [Z.add_assoc, ← Z.add_assoc b, Z.add_comm b c, Z.add_assoc c, ← Z.add_assoc a]

theorem vvsum_add (Z : F2Vec) (F G : Nat → Z.Carrier) : ∀ m,
    vvsum Z m (fun k => Z.add (F k) (G k)) = Z.add (vvsum Z m F) (vvsum Z m G)
  | 0 => (Z.zero_add Z.zero).symm
  | m + 1 => by
    show Z.add (vvsum Z m (fun k => Z.add (F k) (G k))) (Z.add (F m) (G m)) =
      Z.add (Z.add (vvsum Z m F) (F m)) (Z.add (vvsum Z m G) (G m))
    rw [vvsum_add Z F G m, vadd4]

theorem vvsum_congr (Z : F2Vec) (F G : Nat → Z.Carrier) : ∀ m, (∀ k, k < m → F k = G k) →
    vvsum Z m F = vvsum Z m G
  | 0, _ => rfl
  | m + 1, h => by
    show Z.add (vvsum Z m F) (F m) = Z.add (vvsum Z m G) (G m)
    rw [vvsum_congr Z F G m (fun k hk => h k (by omega)), h m (by omega)]

theorem vsel_xor (Z : F2Vec) (b c : Bool) (x : Z.Carrier) :
    vsel Z (xor b c) x = Z.add (vsel Z b x) (vsel Z c x) := by
  cases b <;> cases c
  · exact (Z.zero_add Z.zero).symm
  · exact (Z.zero_add x).symm
  · exact (vadd_zero Z x).symm
  · exact (Z.add_self x).symm

theorem vvsum_sel_zero (Z : F2Vec) : ∀ m, vvsum Z m (fun _ => Z.zero) = Z.zero
  | 0 => rfl
  | m + 1 => by
    show Z.add (vvsum Z m (fun _ => Z.zero)) Z.zero = Z.zero
    rw [vvsum_sel_zero Z m, Z.zero_add]

theorem vsel_vsum (Z : F2Vec) (c : Bool) (F : Nat → Z.Carrier) (m : Nat) :
    vsel Z c (vvsum Z m F) = vvsum Z m (fun k => vsel Z c (F k)) := by
  cases c
  · exact (vvsum_sel_zero Z m).symm
  · rfl

theorem vlin_vsum (Z W : F2Vec) (L : Z.Carrier → W.Carrier) (h0 : L Z.zero = W.zero)
    (hadd : ∀ x y, L (Z.add x y) = W.add (L x) (L y)) (F : Nat → Z.Carrier) : ∀ m,
    L (vvsum Z m F) = vvsum W m (fun k => L (F k))
  | 0 => h0
  | m + 1 => by
    show L (Z.add (vvsum Z m F) (F m)) = W.add (vvsum W m (fun k => L (F k))) (L (F m))
    rw [hadd, vlin_vsum Z W L h0 hadd F m]

theorem vlin_sel (Z W : F2Vec) (L : Z.Carrier → W.Carrier) (h0 : L Z.zero = W.zero)
    (c : Bool) (x : Z.Carrier) : L (vsel Z c x) = vsel W c (L x) := by
  cases c
  · exact h0
  · rfl

theorem vbsum_delta (b : Nat → Bool) (i : Nat) : ∀ m,
    vvsum f2Ground m (fun k => b k && decide (i = k)) = (decide (i < m) && b i)
  | 0 => by cases b i <;> rfl
  | m + 1 => by
    show xor (vvsum f2Ground m (fun k => b k && decide (i = k))) (b m && decide (i = m)) = _
    rw [vbsum_delta b i m]
    by_cases h : i = m
    · subst h
      rw [decide_eq_false (Nat.lt_irrefl i), decide_eq_true (Nat.lt_succ_self i), decide_eq_true rfl]
      cases b i <;> rfl
    · have h1 : decide (i < m + 1) = decide (i < m) := by
        by_cases h2 : i < m
        · rw [decide_eq_true h2, decide_eq_true (by omega)]
        · rw [decide_eq_false h2, decide_eq_false (by omega)]
      rw [decide_eq_false h, h1]
      cases b m <;> cases (decide (i < m) && b i) <;> rfl

end D212R

section D212S

theorem vevalList_app {A B Z : F2Vec} (phi : A.Carrier → B.Carrier → Z.Carrier)
    (l1 l2 : List (A.Carrier × B.Carrier)) :
    evalList phi (l1 ++ l2) = Z.add (evalList phi l1) (evalList phi l2) := by
  induction l1 with
  | nil => exact (Z.zero_add _).symm
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    show Z.add (phi a b) (evalList phi (rest ++ l2)) = Z.add (Z.add (phi a b) (evalList phi rest)) _
    rw [ih, Z.add_assoc]

theorem vnorm_add (I : Type) (V : F2Vec) (x y : F2Tensor (f2Prod I V) (f2Prod I V)) :
    normPhi I V (f2TensorAdd x y) = (f2Prod (I × I) (f2TensorVec V V)).add (normPhi I V x) (normPhi I V y) := by
  induction x using Quot.ind with
  | _ l1 => induction y using Quot.ind with
    | _ l2 => exact vevalList_app _ l1 l2

abbrev vA (n : Nat) : F2Vec := f2Prod (Fin n) f2Ground

def ve (n k : Nat) : (vA n).Carrier := fun x => decide (x.val = k)

def vfv {n : Nat} (f : (vA n).Carrier) (k : Nat) : Bool := if h : k < n then f ⟨k, h⟩ else false

theorem vfv_pos {n : Nat} (f : (vA n).Carrier) (k : Nat) (h : k < n) :
    vfv f k = f ⟨k, h⟩ := dif_pos h

theorem vfv_neg {n : Nat} (f : (vA n).Carrier) (k : Nat) (h : ¬ k < n) :
    vfv f k = false := dif_neg h

theorem vsel_bool (c : Bool) (x : Bool) : vsel f2Ground c x = (c && x) := by
  cases c <;> rfl

theorem vexpand (n : Nat) (f : (vA n).Carrier) :
    vvsum (vA n) n (fun k => vsel _ (vfv f k) (ve n k)) = f := by
  funext x
  have h := vlin_vsum (vA n) f2Ground (fun g => g x) rfl (fun _ _ => rfl)
    (fun k => vsel _ (vfv f k) (ve n k)) n
  refine h.trans ?_
  have h2 : vvsum f2Ground n (fun k => vsel (vA n) (vfv f k) (ve n k) x) =
      vvsum f2Ground n (fun k => vfv f k && decide (x.val = k)) := by
    apply vvsum_congr
    intro k _
    cases vfv f k <;> rfl
  rw [h2, vbsum_delta, decide_eq_true x.isLt]
  exact dif_pos x.isLt

abbrev vTV (n : Nat) : F2Vec := f2TensorVec (vA n) (vA n)

theorem vpureL (n : Nat) (b : (vA n).Carrier) (F : Nat → (vA n).Carrier) (m : Nat) :
    pureTensor (vvsum (vA n) m F) b = vvsum (vTV n) m (fun k => pureTensor (F k) b) :=
  vlin_vsum (vA n) (vTV n) (fun a => pureTensor a b) (Quot.sound (TensorRel.zero_left b))
    (fun a1 a2 => Quot.sound (TensorRel.add_left a1 a2 b)) F m

theorem vpureR (n : Nat) (a : (vA n).Carrier) (F : Nat → (vA n).Carrier) (m : Nat) :
    pureTensor a (vvsum (vA n) m F) = vvsum (vTV n) m (fun k => pureTensor a (F k)) :=
  vlin_vsum (vA n) (vTV n) (fun b => pureTensor a b) (Quot.sound (TensorRel.zero_right a))
    (fun b1 b2 => Quot.sound (TensorRel.add_right a b1 b2)) F m

theorem vpure_selL (n : Nat) (c : Bool) (a b : (vA n).Carrier) :
    pureTensor (vsel _ c a) b = vsel (vTV n) c (pureTensor a b) :=
  vlin_sel (vA n) (vTV n) (fun a => pureTensor a b) (Quot.sound (TensorRel.zero_left b)) c a

theorem vpure_selR (n : Nat) (c : Bool) (a b : (vA n).Carrier) :
    pureTensor a (vsel _ c b) = vsel (vTV n) c (pureTensor a b) :=
  vlin_sel (vA n) (vTV n) (fun b => pureTensor a b) (Quot.sound (TensorRel.zero_right a)) c b

abbrev vZ (n : Nat) : F2Vec := f2Prod (Fin n × Fin n) (f2TensorVec f2Ground f2Ground)

def vMb {n : Nat} (M : (vZ n).Carrier) (k l : Nat) : Bool :=
  if hk : k < n then (if hl : l < n then vev2 (M (⟨k, hk⟩, ⟨l, hl⟩)) else false) else false

theorem vMb_pos {n : Nat} (M : (vZ n).Carrier) (k l : Nat) (hk : k < n) (hl : l < n) :
    vMb M k l = vev2 (M (⟨k, hk⟩, ⟨l, hl⟩)) := by
  unfold vMb
  rw [dif_pos hk, dif_pos hl]

theorem vMb_negl {n : Nat} (M : (vZ n).Carrier) (k l : Nat) (hl : ¬ l < n) :
    vMb M k l = false := by
  unfold vMb
  by_cases hk : k < n
  · rw [dif_pos hk, dif_neg hl]
  · rw [dif_neg hk]

theorem vMb_negk {n : Nat} (M : (vZ n).Carrier) (k l : Nat) (hk : ¬ k < n) :
    vMb M k l = false := by
  unfold vMb
  rw [dif_neg hk]

def vpsi {n : Nat} (M : (vZ n).Carrier) : F2Tensor (vA n) (vA n) :=
  vvsum (vTV n) n (fun k => vvsum (vTV n) n
    (fun l => vsel (vTV n) (vMb M k l) (pureTensor (ve n k) (ve n l))))

theorem vsel_and (Z : F2Vec) (b c : Bool) (x : Z.Carrier) :
    vsel Z (b && c) x = vsel Z b (vsel Z c x) := by
  cases b <;> rfl

def vph {n : Nat} (f g : (vA n).Carrier) : (vZ n).Carrier :=
  fun p => pureTensor (f p.1) (g p.2)

theorem vpsi_pure (n : Nat) (f g : (vA n).Carrier) :
    vpsi (vph f g) = pureTensor f g := by
  have hMb : ∀ k l, vMb (vph f g) k l = (vfv f k && vfv g l) := by
    intro k l
    by_cases hk : k < n
    · by_cases hl : l < n
      · rw [vMb_pos (vph f g) k l hk hl, vfv_pos f k hk, vfv_pos g l hl]
        exact vev2_pure _ _
      · rw [vMb_negl (vph f g) k l hl, vfv_neg g l hl]; cases vfv f k <;> rfl
    · rw [vMb_negk (vph f g) k l hk, vfv_neg f k hk]; rfl
  have h1 : ∀ k, k < n → vvsum (vTV n) n (fun l => vsel (vTV n)
      (vMb (vph f g) k l) (pureTensor (ve n k) (ve n l))) =
      pureTensor (vsel (vA n) (vfv f k) (ve n k)) g := by
    intro k _
    have h2 : vvsum (vTV n) n (fun l => vsel (vTV n)
        (vMb (vph f g) k l) (pureTensor (ve n k) (ve n l))) =
        vvsum (vTV n) n (fun l => vsel (vTV n) (vfv f k)
          (pureTensor (ve n k) (vsel (vA n) (vfv g l) (ve n l)))) := by
      apply vvsum_congr
      intro l _
      rw [hMb k l]
      exact (vsel_and (vTV n) _ _ _).trans
        (congrArg (vsel (vTV n) (vfv f k)) (vpure_selR n _ _ _).symm)
    refine h2.trans ?_
    refine (vsel_vsum (vTV n) (vfv f k) _ n).symm.trans ?_
    refine (congrArg (vsel (vTV n) (vfv f k)) (vpureR n (ve n k) _ n).symm).trans ?_
    refine (congrArg (fun z => vsel (vTV n) (vfv f k) (pureTensor (ve n k) z))
      (vexpand n g)).trans ?_
    exact (vpure_selL n (vfv f k) (ve n k) g).symm
  unfold vpsi
  refine (vvsum_congr _ _ _ n h1).trans ?_
  refine (vpureL n g _ n).symm.trans ?_
  exact congrArg (fun z => pureTensor z g) (vexpand n f)

theorem vpsi_add (n : Nat) (M M' : (vZ n).Carrier) :
    vpsi ((vZ n).add M M') = f2TensorAdd (vpsi M) (vpsi M') := by
  have hMb : ∀ k l, vMb ((vZ n).add M M') k l = xor (vMb M k l) (vMb M' k l) := by
    intro k l
    by_cases hk : k < n
    · by_cases hl : l < n
      · rw [vMb_pos _ k l hk hl, vMb_pos _ k l hk hl, vMb_pos _ k l hk hl]
        exact vev2_add _ _
      · rw [vMb_negl _ k l hl, vMb_negl _ k l hl, vMb_negl _ k l hl]; rfl
    · rw [vMb_negk _ k l hk, vMb_negk _ k l hk, vMb_negk _ k l hk]; rfl
  unfold vpsi
  refine Eq.trans ?_ (vvsum_add (vTV n) _ _ n)
  apply vvsum_congr
  intro k _
  refine Eq.trans ?_ (vvsum_add (vTV n) _ _ n)
  apply vvsum_congr
  intro l _
  rw [hMb]
  exact vsel_xor (vTV n) _ _ _

theorem vpsi_zero (n : Nat) : vpsi (vZ n).zero = Quot.mk _ [] := by
  unfold vpsi
  have h : ∀ k, k < n → vvsum (vTV n) n (fun l => vsel (vTV n)
      (vMb (vZ n).zero k l) (pureTensor (ve n k) (ve n l))) = (vTV n).zero := by
    intro k _
    rw [← vvsum_sel_zero (vTV n) n]
    apply vvsum_congr
    intro l _
    have : vMb (vZ n).zero k l = false := by
      by_cases hk : k < n
      · by_cases hl : l < n
        · rw [vMb_pos _ k l hk hl]; rfl
        · exact vMb_negl _ k l hl
      · exact vMb_negk _ k l hk
    rw [this]
    rfl
  rw [vvsum_congr _ _ _ n h, vvsum_sel_zero]
  rfl

theorem vpsi_norm (n : Nat) (t : F2Tensor (vA n) (vA n)) :
    vpsi (normPhi (Fin n) f2Ground t) = t := by
  induction t using Quot.ind with
  | _ l =>
    induction l with
    | nil => exact vpsi_zero n
    | cons q rest ih =>
      obtain ⟨f, g⟩ := q
      show vpsi ((vZ n).add (vph f g)
        (normPhi (Fin n) f2Ground (Quot.mk _ rest))) = _
      refine (vpsi_add n _ _).trans ?_
      rw [vpsi_pure]
      exact congrArg (f2TensorAdd (pureTensor f g)) ih

theorem vbb (w : F2Tensor f2Ground f2Ground) :
    w = vsel (f2TensorVec f2Ground f2Ground) (vev2 w) (pureTensor true true) := by
  induction w using Quot.ind with
  | _ l =>
    induction l with
    | nil => rfl
    | cons q rest ih =>
      obtain ⟨a, b⟩ := q
      have e1 : (Quot.mk (TensorRel f2Ground f2Ground) ((a, b) :: rest)) =
          f2TensorAdd (pureTensor a b) (Quot.mk _ rest) := rfl
      have e2 : pureTensor a b =
          vsel (f2TensorVec f2Ground f2Ground) (a && b) (pureTensor true true) := by
        cases a <;> cases b
        · exact Quot.sound (TensorRel.zero_left (A := f2Ground) (B := f2Ground) false)
        · exact Quot.sound (TensorRel.zero_left (A := f2Ground) (B := f2Ground) true)
        · exact Quot.sound (TensorRel.zero_right (A := f2Ground) (B := f2Ground) true)
        · rfl
      rw [e1]
      refine ((congrArg (fun z => f2TensorAdd z (Quot.mk _ rest)) e2).trans
        (congrArg (f2TensorAdd _) ih)).trans ?_
      rw [vev2_add, vev2_pure a b]
      exact (vsel_xor (f2TensorVec f2Ground f2Ground) _ _ _).symm

theorem vnorm_psi (n : Nat) (M : (vZ n).Carrier) :
    normPhi (Fin n) f2Ground (vpsi M) = M := by
  funext p
  obtain ⟨x, y⟩ := p
  refine (vbb _).trans (Eq.trans ?_ (vbb (M (x, y))).symm)
  congr 1
  unfold vpsi
  let L : F2Tensor (vA n) (vA n) → Bool := fun t => vev2 (normPhi (Fin n) f2Ground t (x, y))
  have L0 : L (vTV n).zero = f2Ground.zero := rfl
  have Ladd : ∀ s t, L ((vTV n).add s t) = f2Ground.add (L s) (L t) := by
    intro s t
    exact (congrArg (fun F => vev2 (F (x, y))) (vnorm_add (Fin n) f2Ground s t)).trans
      (vev2_add _ _)
  show L _ = _
  refine (vlin_vsum (vTV n) f2Ground L L0 Ladd _ n).trans ?_
  have h1 : ∀ k, k < n → L (vvsum (vTV n) n (fun l => vsel (vTV n) (vMb M k l)
      (pureTensor (ve n k) (ve n l)))) = (vMb M k y.val && decide (x.val = k)) := by
    intro k _
    refine (vlin_vsum (vTV n) f2Ground L L0 Ladd _ n).trans ?_
    have h2 : vvsum f2Ground n (fun l => L (vsel (vTV n) (vMb M k l)
        (pureTensor (ve n k) (ve n l)))) =
        vvsum f2Ground n (fun l => (vMb M k l && decide (x.val = k)) && decide (y.val = l)) := by
      apply vvsum_congr
      intro l _
      refine (vlin_sel (vTV n) f2Ground L L0 _ _).trans ?_
      refine (vsel_bool _ _).trans ?_
      show (vMb M k l && vev2 (f2TensorAdd (pureTensor (decide (x.val = k)) (decide (y.val = l)))
        (Quot.mk _ []))) = _
      rw [vev2_add, vev2_pure]
      cases vMb M k l <;> cases decide (x.val = k) <;> cases decide (y.val = l) <;> rfl
    rw [h2, vbsum_delta, decide_eq_true y.isLt]
    rfl
  refine (vvsum_congr _ _ _ n h1).trans ?_
  rw [vbsum_delta, decide_eq_true x.isLt]
  show vMb M x.val y.val = _
  rw [vMb_pos M x.val y.val x.isLt y.isLt]

theorem vfin (n : Nat) :
    (∀ t₁ t₂, normPhi (Fin n) f2Ground t₁ = normPhi (Fin n) f2Ground t₂ → t₁ = t₂) ∧
    (∀ M, ∃ t, normPhi (Fin n) f2Ground t = M) := by
  refine ⟨fun t1 t2 h => ?_, fun M => ⟨vpsi M, vnorm_psi n M⟩⟩
  rw [← vpsi_norm n t1, ← vpsi_norm n t2, h]

end D212S

theorem vall : type_of% @main :=
  ⟨vpart0, fun C D N X E dX => vpart1 C D N X E dX,
    ⟨vequiv, fun n => vfin n, vkron⟩⟩

end OMA.S_mo_219524

theorem OMA.solution : type_of% @OMA.S_mo_219524.main := OMA.S_mo_219524.vall
