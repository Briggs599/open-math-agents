import OMAStatements.S_mo_498509

/-! Own proof of mo-498509 (lane D141, building on D122's Pillar 2 draft). Clean accessors eta/eps/nt
restate unit/counit/base-change naturality with explicit objects. Pillar 1: naturality of the
Kashiwara-Schapira composite from unit, counit and gamma naturality; its f'-transpose via counit
naturality and the left triangle; uniqueness by the right triangle (any map is the transpose of
its transpose). Pillar 2: Sierpinski closed immersion, i_! -| i^! explicit, mu_F(x) = x.1, and on
Z_S a retraction would send 1 to an element of ker(id) = 0. Pillar 3: composite adjunctions
(unit, counit, triangles), generic mate calculus (naturality, transpose, mate of an inverse is
inverse); KS(Beck-Chevalley(alpha)) equals the canonical mate by functoriality, and the canonical
mate is the mate of alpha along the composite adjunctions, hence an iso with inverse the mate of
alpha^-1. Pillar 4: composite adjunctions f_! h_! -| h^! f^!, pasted gamma natural; equality by
three naturality moves (unit of f', gamma_f, unit of f'). -/

namespace OMA.S_mo_498509.Proof
open OMA.S_mo_498509

theorem rs {C : Cat} {W X Y Y' Z : C.Obj} {a : C.Hom Y Z} {b : C.Hom X Y} {c : C.Hom Y' Z}
    {d : C.Hom X Y'} (h : C.comp a b = C.comp c d) (r : C.Hom W X) :
    C.comp a (C.comp b r) = C.comp c (C.comp d r) := by
  rw [← C.comp_assoc, h, C.comp_assoc]

section Acc
variable {C D : Cat} {L : Functor C D} {R : Functor D C}

def eta (a : Adjunction L R) (A : C.Obj) : C.Hom A (R.obj (L.obj A)) := a.unit.app A

def eps (a : Adjunction L R) (B : D.Obj) : D.Hom (L.obj (R.obj B)) B := a.counit.app B

theorem eta_nat (a : Adjunction L R) {A A' : C.Obj} (k : C.Hom A A') :
    C.comp (R.map (L.map k)) (eta a A) = C.comp (eta a A') k := a.unit.naturality k

theorem eps_nat (a : Adjunction L R) {B B' : D.Obj} (k : D.Hom B B') :
    D.comp k (eps a B) = D.comp (eps a B') (L.map (R.map k)) := a.counit.naturality k

theorem tri_l (a : Adjunction L R) (A : C.Obj) :
    D.comp (eps a (L.obj A)) (L.map (eta a A)) = D.id (L.obj A) := a.left_triangle A

theorem tri_r (a : Adjunction L R) (B : D.Obj) :
    C.comp (R.map (eps a B)) (eta a (R.obj B)) = C.id (R.obj B) := a.right_triangle B

end Acc

section NT
variable {C0 C1 C2 C3 : Cat} {F : Functor C1 C2} {G : Functor C0 C1} {H : Functor C3 C2}
  {K : Functor C0 C3}

def nt (γ : NatTrans (compFunctor F G) (compFunctor H K)) (A : C0.Obj) :
    C2.Hom (F.obj (G.obj A)) (H.obj (K.obj A)) := γ.app A

theorem nt_nat (γ : NatTrans (compFunctor F G) (compFunctor H K)) {A A' : C0.Obj}
    (k : C0.Hom A A') :
    C2.comp (H.map (K.map k)) (nt γ A) = C2.comp (nt γ A') (F.map (G.map k)) := γ.naturality k

end NT

/-! ## Pillar 1 -/
section P1
variable {CX CY CX' CY' : Cat}
  {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
  (adj_f : Adjunction f_shriek f_upper)
  {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
  (adj_f' : Adjunction f'_shriek f'_upper)
  {g_inv : Functor CX CX'} {g'_inv : Functor CY CY'}
  (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))

theorem ks_def (X : CX.Obj) : ksMorphismApp adj_f adj_f' γ X =
    CY'.comp (f'_upper.map (g_inv.map (eps adj_f X)))
      (CY'.comp (f'_upper.map (nt γ (f_upper.obj X)))
        (eta adj_f' (g'_inv.obj (f_upper.obj X)))) := rfl

theorem ks_nat {X Y : CX.Obj} (h : CX.Hom X Y) :
    CY'.comp (f'_upper.map (g_inv.map h)) (ksMorphismApp adj_f adj_f' γ X) =
      CY'.comp (ksMorphismApp adj_f adj_f' γ Y) (g'_inv.map (f_upper.map h)) := by
  have e1 := congrArg f'_upper.map (nt_nat γ (f_upper.map h))
  rw [f'_upper.map_comp, f'_upper.map_comp] at e1
  rw [ks_def, ks_def, ← CY'.comp_assoc, ← f'_upper.map_comp, ← g_inv.map_comp,
    eps_nat adj_f h, g_inv.map_comp, f'_upper.map_comp, CY'.comp_assoc, rs e1,
    eta_nat adj_f' (g'_inv.map (f_upper.map h))]
  simp only [CY'.comp_assoc]

def ksNat : NatTrans (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv) where
  app X := ksMorphismApp adj_f adj_f' γ X
  naturality h := ks_nat adj_f adj_f' γ h

theorem ks_counit (X : CX.Obj) :
    CX'.comp (eps adj_f' (g_inv.obj X)) (f'_shriek.map (ksMorphismApp adj_f adj_f' γ X)) =
      CX'.comp (g_inv.map (eps adj_f X)) (nt γ (f_upper.obj X)) := by
  rw [ks_def, f'_shriek.map_comp, f'_shriek.map_comp, ← CX'.comp_assoc,
    ← eps_nat adj_f' (g_inv.map (eps adj_f X)), CX'.comp_assoc,
    rs (eps_nat adj_f' (nt γ (f_upper.obj X))).symm, tri_l, CX'.comp_id]

theorem ks_unique (n : ∀ X : CX.Obj, CY'.Hom (g'_inv.obj (f_upper.obj X)) (f'_upper.obj (g_inv.obj X)))
    (hn : ∀ X, CX'.comp (eps adj_f' (g_inv.obj X)) (f'_shriek.map (n X)) =
      CX'.comp (g_inv.map (eps adj_f X)) (nt γ (f_upper.obj X))) (X : CX.Obj) :
    n X = ksMorphismApp adj_f adj_f' γ X := by
  rw [← CY'.id_comp (n X), ← tri_r adj_f' (g_inv.obj X), CY'.comp_assoc,
    ← eta_nat adj_f' (n X), ← CY'.comp_assoc, ← f'_upper.map_comp, hn X, f'_upper.map_comp,
    CY'.comp_assoc, ks_def]

end P1

/-! ## Generic mates -/
section Mate
variable {C D : Cat} {L1 L2 : Functor C D} {R1 R2 : Functor D C}

def mate (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2) (σ : ∀ A, D.Hom (L1.obj A) (L2.obj A))
    (X : D.Obj) : C.Hom (R2.obj X) (R1.obj X) :=
  C.comp (R1.map (eps a2 X)) (C.comp (R1.map (σ (R2.obj X))) (eta a1 (R2.obj X)))

theorem mate_tr (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2)
    (σ : ∀ A, D.Hom (L1.obj A) (L2.obj A)) (X : D.Obj) :
    D.comp (eps a1 X) (L1.map (mate a1 a2 σ X)) = D.comp (eps a2 X) (σ (R2.obj X)) := by
  unfold mate
  rw [L1.map_comp, L1.map_comp, ← D.comp_assoc, ← eps_nat a1 (eps a2 X), D.comp_assoc,
    rs (eps_nat a1 (σ (R2.obj X))).symm, tri_l, D.comp_id]

theorem mate_nat (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2)
    (σ : ∀ A, D.Hom (L1.obj A) (L2.obj A))
    (hσ : ∀ {A A' : C.Obj} (k : C.Hom A A'), D.comp (L2.map k) (σ A) = D.comp (σ A') (L1.map k))
    {X X' : D.Obj} (k : D.Hom X X') :
    C.comp (R1.map k) (mate a1 a2 σ X) = C.comp (mate a1 a2 σ X') (R2.map k) := by
  have e1 := congrArg R1.map (hσ (R2.map k))
  rw [R1.map_comp, R1.map_comp] at e1
  unfold mate
  rw [← C.comp_assoc, ← R1.map_comp, eps_nat a2 k, R1.map_comp, C.comp_assoc, rs e1,
    eta_nat a1 (R2.map k)]
  simp only [C.comp_assoc]

theorem mate_inv (a1 : Adjunction L1 R1) (a2 : Adjunction L2 R2)
    (σ : ∀ A, D.Hom (L1.obj A) (L2.obj A)) (τ : ∀ A, D.Hom (L2.obj A) (L1.obj A))
    (hσ : ∀ {A A' : C.Obj} (k : C.Hom A A'), D.comp (L2.map k) (σ A) = D.comp (σ A') (L1.map k))
    (hτσ : ∀ A, D.comp (τ A) (σ A) = D.id (L1.obj A)) (X : D.Obj) :
    C.comp (mate a1 a2 σ X) (mate a2 a1 τ X) = C.id (R1.obj X) := by
  have t2 := mate_tr a2 a1 τ X
  have e1 := hσ (mate a2 a1 τ X)
  have key : D.comp (eps a2 X) (D.comp (σ (R2.obj X)) (L1.map (mate a2 a1 τ X))) =
      eps a1 X := by
    rw [← e1, ← D.comp_assoc, t2, D.comp_assoc, hτσ, D.comp_id]
  have md : mate a1 a2 σ X = C.comp (R1.map (eps a2 X))
      (C.comp (R1.map (σ (R2.obj X))) (eta a1 (R2.obj X))) := rfl
  rw [md, C.comp_assoc, C.comp_assoc, ← eta_nat a1 (mate a2 a1 τ X), ← C.comp_assoc,
    ← C.comp_assoc, ← R1.map_comp, ← R1.map_comp, D.comp_assoc, key, tri_r]

end Mate

/-! ## Composite adjunctions -/
section Comp
variable {C D E : Cat} {LA : Functor C D} {RA : Functor D C} {LB : Functor D E}
  {RB : Functor E D}

def cu (aA : Adjunction LA RA) (aB : Adjunction LB RB) (c : C.Obj) :
    C.Hom c (RA.obj (RB.obj (LB.obj (LA.obj c)))) :=
  C.comp (RA.map (eta aB (LA.obj c))) (eta aA c)

def cc (aA : Adjunction LA RA) (aB : Adjunction LB RB) (e : E.Obj) :
    E.Hom (LB.obj (LA.obj (RA.obj (RB.obj e)))) e :=
  E.comp (eps aB e) (LB.map (eps aA (RB.obj e)))

theorem cu_nat (aA : Adjunction LA RA) (aB : Adjunction LB RB) {c c' : C.Obj} (k : C.Hom c c') :
    C.comp (RA.map (RB.map (LB.map (LA.map k)))) (cu aA aB c) = C.comp (cu aA aB c') k := by
  unfold cu
  rw [← C.comp_assoc, ← RA.map_comp, eta_nat aB (LA.map k), RA.map_comp, C.comp_assoc,
    eta_nat aA k, ← C.comp_assoc]

theorem cc_nat (aA : Adjunction LA RA) (aB : Adjunction LB RB) {e e' : E.Obj} (k : E.Hom e e') :
    E.comp k (cc aA aB e) = E.comp (cc aA aB e') (LB.map (LA.map (RA.map (RB.map k)))) := by
  unfold cc
  rw [← E.comp_assoc, eps_nat aB k, E.comp_assoc, ← LB.map_comp, eps_nat aA (RB.map k),
    LB.map_comp, ← E.comp_assoc]

theorem c_tl (aA : Adjunction LA RA) (aB : Adjunction LB RB) (c : C.Obj) :
    E.comp (cc aA aB (LB.obj (LA.obj c))) (LB.map (LA.map (cu aA aB c))) =
      E.id (LB.obj (LA.obj c)) := by
  have e := congrArg LB.map (eps_nat aA (eta aB (LA.obj c)))
  rw [LB.map_comp, LB.map_comp] at e
  unfold cc cu
  rw [LA.map_comp, LB.map_comp, E.comp_assoc, rs e.symm, ← E.comp_assoc, tri_l, E.id_comp,
    ← LB.map_comp, tri_l, LB.map_id]

theorem c_tr (aA : Adjunction LA RA) (aB : Adjunction LB RB) (e : E.Obj) :
    C.comp (RA.map (RB.map (cc aA aB e))) (cu aA aB (RA.obj (RB.obj e))) =
      C.id (RA.obj (RB.obj e)) := by
  have e := congrArg RA.map (eta_nat aB (eps aA (RB.obj e)))
  rw [RA.map_comp, RA.map_comp] at e
  unfold cc cu
  rw [RB.map_comp, RA.map_comp, C.comp_assoc, rs e, ← C.comp_assoc, ← RA.map_comp, tri_r,
    RA.map_id, C.id_comp, tri_r]

def compAdj (aA : Adjunction LA RA) (aB : Adjunction LB RB) :
    Adjunction (compFunctor LB LA) (compFunctor RA RB) where
  unit := ⟨fun c => cu aA aB c, fun k => cu_nat aA aB k⟩
  counit := ⟨fun e => cc aA aB e, fun k => cc_nat aA aB k⟩
  left_triangle c := c_tl aA aB c
  right_triangle e := c_tr aA aB e

end Comp

/-! ## Pillar 3 -/
section P3
variable {CX CY CX' CY' : Cat}
  {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
  (adj_f : Adjunction f_shriek f_upper)
  {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
  (adj_f' : Adjunction f'_shriek f'_upper)
  {g_shriek : Functor CX' CX} {g_inv : Functor CX CX'}
  (adj_g : Adjunction g_shriek g_inv)
  {g'_shriek : Functor CY' CY} {g'_inv : Functor CY CY'}
  (adj_g' : Adjunction g'_shriek g'_inv)
  (α : NatTrans (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek))

theorem bc_def (Y : CY.Obj) : bcBaseChangeApp adj_g adj_g' α Y =
    CX'.comp (g_inv.map (f_shriek.map (eps adj_g' Y)))
      (CX'.comp (g_inv.map (nt α (g'_inv.obj Y)))
        (eta adj_g (f'_shriek.obj (g'_inv.obj Y)))) := rfl

theorem bc_nat {Y Y' : CY.Obj} (k : CY.Hom Y Y') :
    CX'.comp (g_inv.map (f_shriek.map k)) (bcBaseChangeApp adj_g adj_g' α Y) =
      CX'.comp (bcBaseChangeApp adj_g adj_g' α Y') (f'_shriek.map (g'_inv.map k)) := by
  have e1 := congrArg g_inv.map (nt_nat α (g'_inv.map k))
  rw [g_inv.map_comp, g_inv.map_comp] at e1
  rw [bc_def, bc_def, ← CX'.comp_assoc, ← g_inv.map_comp, ← f_shriek.map_comp,
    eps_nat adj_g' k, f_shriek.map_comp, g_inv.map_comp, CX'.comp_assoc, rs e1,
    eta_nat adj_g (f'_shriek.map (g'_inv.map k))]
  simp only [CX'.comp_assoc]

def bcNat : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek) where
  app Y := bcBaseChangeApp adj_g adj_g' α Y
  naturality k := bc_nat adj_g adj_g' α k

theorem can_def (X : CX.Obj) : canonicalRightMateApp adj_f adj_f' adj_g adj_g' α X =
    CY'.comp (f'_upper.map (g_inv.map (CX.comp (eps adj_f X)
      (f_shriek.map (eps adj_g' (f_upper.obj X))))))
    (CY'.comp (f'_upper.map (g_inv.map (nt α (g'_inv.obj (f_upper.obj X)))))
      (CY'.comp (f'_upper.map (eta adj_g (f'_shriek.obj (g'_inv.obj (f_upper.obj X)))))
        (eta adj_f' (g'_inv.obj (f_upper.obj X))))) := rfl

theorem ks_can (X : CX.Obj) :
    ksMorphismApp adj_f adj_f' (bcNat adj_g adj_g' α) X =
      canonicalRightMateApp adj_f adj_f' adj_g adj_g' α X := by
  have hb : nt (bcNat adj_g adj_g' α) (f_upper.obj X) =
      bcBaseChangeApp adj_g adj_g' α (f_upper.obj X) := rfl
  rw [ks_def, can_def, hb, bc_def]
  simp only [f'_upper.map_comp, g_inv.map_comp, CY'.comp_assoc]

theorem can_mate (X : CX.Obj) : canonicalRightMateApp adj_f adj_f' adj_g adj_g' α X =
    mate (compAdj adj_f' adj_g) (compAdj adj_g' adj_f) (fun A => α.app A) X := rfl

end P3

def isoNat {CX CY CX' CY' : Cat}
    {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
    (adj_f : Adjunction f_shriek f_upper)
    {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
    (adj_f' : Adjunction f'_shriek f'_upper)
    {g_shriek : Functor CX' CX} {g_inv : Functor CX CX'}
    (adj_g : Adjunction g_shriek g_inv)
    {g'_shriek : Functor CY' CY} {g'_inv : Functor CY CY'}
    (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) :
    NatIso (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv) where
  hom := ⟨fun X => mate (compAdj adj_f' adj_g) (compAdj adj_g' adj_f) (fun A => α.hom.app A) X,
    fun k => mate_nat (compAdj adj_f' adj_g) (compAdj adj_g' adj_f) (fun A => α.hom.app A)
      (fun k => α.hom.naturality k) k⟩
  inv := ⟨fun X => mate (compAdj adj_g' adj_f) (compAdj adj_f' adj_g) (fun A => α.inv.app A) X,
    fun k => mate_nat (compAdj adj_g' adj_f) (compAdj adj_f' adj_g) (fun A => α.inv.app A)
      (fun k => α.inv.naturality k) k⟩
  inv_hom X := mate_inv (compAdj adj_g' adj_f) (compAdj adj_f' adj_g) (fun A => α.inv.app A)
    (fun A => α.hom.app A) (fun k => α.inv.naturality k) (fun A => α.hom_inv A) X
  hom_inv X := mate_inv (compAdj adj_f' adj_g) (compAdj adj_g' adj_f) (fun A => α.hom.app A)
    (fun A => α.inv.app A) (fun k => α.hom.naturality k) (fun A => α.inv_hom A) X

/-! ## Pillar 4 -/
section P4
variable {CX CY CZ CX' CY' CZ' : Cat}
  {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
  (adj_f : Adjunction f_shriek f_upper)
  {h_shriek : Functor CZ CY} {h_upper : Functor CY CZ}
  (adj_h : Adjunction h_shriek h_upper)
  {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
  (adj_f' : Adjunction f'_shriek f'_upper)
  {h'_shriek : Functor CZ' CY'} {h'_upper : Functor CY' CZ'}
  (adj_h' : Adjunction h'_shriek h'_upper)
  {g_inv : Functor CX CX'} {g'_inv : Functor CY CY'} {g''_inv : Functor CZ CZ'}
  (γ_f : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
  (γ_h : NatTrans (compFunctor h'_shriek g''_inv) (compFunctor g'_inv h_shriek))

theorem fh_nat {Z Z' : CZ.Obj} (k : CZ.Hom Z Z') :
    CX'.comp (g_inv.map (f_shriek.map (h_shriek.map k)))
      (CX'.comp (nt γ_f (h_shriek.obj Z)) (f'_shriek.map (nt γ_h Z))) =
    CX'.comp (CX'.comp (nt γ_f (h_shriek.obj Z')) (f'_shriek.map (nt γ_h Z')))
      (f'_shriek.map (h'_shriek.map (g''_inv.map k))) := by
  have e1 := congrArg f'_shriek.map (nt_nat γ_h k)
  rw [f'_shriek.map_comp, f'_shriek.map_comp] at e1
  rw [← CX'.comp_assoc, nt_nat γ_f (h_shriek.map k), CX'.comp_assoc, e1, CX'.comp_assoc]

def fhNat : NatTrans (compFunctor (compFunctor f'_shriek h'_shriek) g''_inv)
    (compFunctor g_inv (compFunctor f_shriek h_shriek)) where
  app Z := CX'.comp (γ_f.app (h_shriek.obj Z)) (f'_shriek.map (γ_h.app Z))
  naturality k := fh_nat γ_f γ_h k

theorem p4 (X : CX.Obj) :
    CZ'.comp (h'_upper.map (f'_upper.map (g_inv.map (CX.comp (eps adj_f X)
      (f_shriek.map (eps adj_h (f_upper.obj X)))))))
    (CZ'.comp (h'_upper.map (f'_upper.map (CX'.comp (nt γ_f (h_shriek.obj (h_upper.obj (f_upper.obj X))))
      (f'_shriek.map (nt γ_h (h_upper.obj (f_upper.obj X)))))))
      (CZ'.comp (h'_upper.map (eta adj_f' (h'_shriek.obj (g''_inv.obj (h_upper.obj (f_upper.obj X))))))
        (eta adj_h' (g''_inv.obj (h_upper.obj (f_upper.obj X)))))) =
    CZ'.comp (h'_upper.map (ksMorphismApp adj_f adj_f' γ_f X))
      (ksMorphismApp adj_h adj_h' γ_h (f_upper.obj X)) := by
  have e1 := congrArg h'_upper.map (eta_nat adj_f' (nt γ_h (h_upper.obj (f_upper.obj X))))
  rw [h'_upper.map_comp, h'_upper.map_comp] at e1
  have e2 := congrArg h'_upper.map (congrArg f'_upper.map
    (nt_nat γ_f (eps adj_h (f_upper.obj X))))
  rw [f'_upper.map_comp, f'_upper.map_comp, h'_upper.map_comp, h'_upper.map_comp] at e2
  have e3 := congrArg h'_upper.map (eta_nat adj_f' (g'_inv.map (eps adj_h (f_upper.obj X))))
  rw [h'_upper.map_comp, h'_upper.map_comp] at e3
  rw [ks_def, ks_def]
  simp only [h'_upper.map_comp, f'_upper.map_comp, g_inv.map_comp, CZ'.comp_assoc]
  rw [rs e1, rs e2, rs e3]

end P4
/-! ## Part 2: the Sierpinski space -/

theorem ab_ext {A B : AbGrp} {f g : AbHom A B} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f with | mk f fa fz => cases g with | mk g ga gz =>
  have : f = g := funext h
  subst this; rfl

theorem sh_ext {F G : SierpSheaf} {φ ψ : SierpHom F G} (hC : φ.mapC = ψ.mapC) (hO : φ.mapO = ψ.mapO) :
    φ = ψ := by
  cases φ; cases ψ; simp only at hC hO; subst hC; subst hO; rfl

def iUnit : NatTrans (idFunctor AbCat) (compFunctor iUpper iShriek) where
  app _ := ⟨fun a => ⟨a, rfl⟩, fun _ _ => rfl, rfl⟩
  naturality _ := ab_ext fun _ => rfl

def iCounitApp (F : SierpSheaf) : SierpHom (iShriek.obj (iUpper.obj F)) F :=
  ⟨⟨fun x => x.1, fun _ _ => rfl, rfl⟩,
   ⟨fun _ => F.stalkO.zero, fun _ _ => (F.stalkO.zero_add _).symm, rfl⟩,
   fun x => x.2⟩

def iCounit : NatTrans (compFunctor iShriek iUpper) (idFunctor SierpCat) where
  app F := iCounitApp F
  naturality φ := sh_ext (ab_ext fun _ => rfl) (ab_ext fun _ => φ.mapO.map_zero)

def adjI : Adjunction iShriek iUpper where
  unit := iUnit
  counit := iCounit
  left_triangle _ := sh_ext (ab_ext fun _ => rfl) (ab_ext fun _ => rfl)
  right_triangle _ := ab_ext fun _ => rfl

def idNT (F : Functor AbCat AbCat) : NatTrans F F :=
  ⟨fun X => AbCat.id (F.obj X), fun _ => rfl⟩

def adjId : Adjunction (idFunctor AbCat) (idFunctor AbCat) where
  unit := ⟨fun X => AbCat.id X, fun _ => rfl⟩
  counit := ⟨fun X => AbCat.id X, fun _ => rfl⟩
  left_triangle _ := rfl
  right_triangle _ := rfl

def betaI : NatIso (compFunctor iInv iShriek) (compFunctor (idFunctor AbCat) (idFunctor AbCat)) where
  hom := ⟨fun X => AbCat.id X, fun _ => rfl⟩
  inv := ⟨fun X => AbCat.id X, fun _ => rfl⟩
  inv_hom _ := rfl
  hom_inv _ := rfl

theorem part2 : ∃ (adj_i : Adjunction iShriek iUpper)
      (adj_id : Adjunction (idFunctor AbCat) (idFunctor AbCat))
      (β : NatIso (compFunctor iInv iShriek) (compFunctor (idFunctor AbCat) (idFunctor AbCat))),
      (∀ (F : SierpSheaf) (x : (kerAbGrp F.res).Carrier),
        (ksMorphismApp adj_i adj_id β.inv F).toFun x = x.1) ∧
      (¬ ∃ ψ : AbHom (iInv.obj constZSheaf) (iUpper.obj constZSheaf),
        AbCat.comp (ksMorphismApp adj_i adj_id β.inv constZSheaf) ψ =
          AbCat.id (iInv.obj constZSheaf)) := by
  refine ⟨adjI, adjId, betaI, fun F x => rfl, fun ⟨ψ, hψ⟩ => ?_⟩
  have h1 := congrArg (fun φ : AbHom intAbGrp intAbGrp => φ.toFun (1 : Int)) hψ
  have h2 : (ψ.toFun (1 : Int)).1 = (0 : Int) := (ψ.toFun (1 : Int)).2
  have h3 : (ψ.toFun (1 : Int)).1 = (1 : Int) := h1
  rw [h2] at h3
  exact (by decide : ¬ ((0 : Int) = 1)) h3

end OMA.S_mo_498509.Proof

open OMA.S_mo_498509 OMA.S_mo_498509.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_498509.main :=
  ⟨@fun _ _ _ _ _ _ adj_f _ _ adj_f' _ _ γ => ⟨ksNat adj_f adj_f' γ, fun _ => rfl, fun X => ks_counit adj_f adj_f' γ X,
      fun ν hν X => ks_unique adj_f adj_f' γ (fun X => ν.app X) hν X⟩,
    part2,
    @fun _ _ _ _ _ _ adj_f _ _ adj_f' _ _ adj_g _ _ adj_g' α => ⟨bcNat adj_g adj_g' α.hom,
      isoNat adj_f adj_f' adj_g adj_g' α, fun _ => rfl,
      fun X => ((ks_can adj_f adj_f' adj_g adj_g' α.hom X).trans
        (can_mate adj_f adj_f' adj_g adj_g' α.hom X)).symm,
      fun X => ks_can adj_f adj_f' adj_g adj_g' α.hom X⟩,
    @fun _ _ _ _ _ _ _ _ adj_f _ _ adj_h _ _ adj_f' _ _ adj_h' _ _ _ γ_f γ_h => ⟨compAdj adj_h adj_f, compAdj adj_h' adj_f',
      fhNat γ_f γ_h, fun _ => rfl, fun X => p4 adj_f adj_h adj_f' adj_h' γ_f γ_h X⟩⟩
