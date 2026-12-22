import OMAStatements.S_mo_509906
/-! Own proof of mo-509906 (lane D220). -/
namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

/-! Generic sub-objects of 2-truncated simplicial sets and 2-tuple simplicial sets (lane D220) -/

theorem SimpMap.ext' {A B : SimpSet} {f g : SimpMap A B} (h0 : ∀ x, f.f0 x = g.f0 x)
    (h1 : ∀ x, f.f1 x = g.f1 x) (h2 : ∀ x, f.f2 x = g.f2 x) : f = g := by
  cases f; cases g
  have e0 := funext h0; have e1 := funext h1; have e2 := funext h2
  simp only at e0 e1 e2
  subst e0; subst e1; subst e2; rfl

theorem Tuple2Map.ext' {X Y : Tuple2Simp} {f g : Tuple2Map X Y} (h0 : f.m0 = g.m0)
    (h1 : f.m1 = g.m1) (h2 : f.m2 = g.m2) : f = g := by
  cases f; cases g
  simp only at h0 h1 h2
  subst h0; subst h1; subst h2; rfl

structure SubS (A : SimpSet) where
  P0 : A.S0 → Prop
  P1 : A.S1 → Prop
  P2 : A.S2 → Prop
  c_d0 : ∀ e, P1 e → P0 (A.d0 e)
  c_d1 : ∀ e, P1 e → P0 (A.d1 e)
  c_s0 : ∀ x, P0 x → P1 (A.s0 x)
  c_d20 : ∀ t, P2 t → P1 (A.d20 t)
  c_d21 : ∀ t, P2 t → P1 (A.d21 t)
  c_d22 : ∀ t, P2 t → P1 (A.d22 t)
  c_s10 : ∀ e, P1 e → P2 (A.s10 e)
  c_s11 : ∀ e, P1 e → P2 (A.s11 e)

def SubS.toSimp {A : SimpSet} (P : SubS A) : SimpSet where
  S0 := { x // P.P0 x }
  S1 := { x // P.P1 x }
  S2 := { x // P.P2 x }
  d0 e := ⟨A.d0 e.1, P.c_d0 _ e.2⟩
  d1 e := ⟨A.d1 e.1, P.c_d1 _ e.2⟩
  s0 x := ⟨A.s0 x.1, P.c_s0 _ x.2⟩
  d20 t := ⟨A.d20 t.1, P.c_d20 _ t.2⟩
  d21 t := ⟨A.d21 t.1, P.c_d21 _ t.2⟩
  d22 t := ⟨A.d22 t.1, P.c_d22 _ t.2⟩
  s10 e := ⟨A.s10 e.1, P.c_s10 _ e.2⟩
  s11 e := ⟨A.s11 e.1, P.c_s11 _ e.2⟩
  d0_s0 x := Subtype.ext (A.d0_s0 x.1)
  d1_s0 x := Subtype.ext (A.d1_s0 x.1)
  d0_d22_eq_d1_d20 x := Subtype.ext (A.d0_d22_eq_d1_d20 x.1)
  d1_d21_eq_d1_d22 x := Subtype.ext (A.d1_d21_eq_d1_d22 x.1)
  d0_d21_eq_d0_d20 x := Subtype.ext (A.d0_d21_eq_d0_d20 x.1)
  d20_s10 x := Subtype.ext (A.d20_s10 x.1)
  d21_s10 x := Subtype.ext (A.d21_s10 x.1)
  d22_s10 x := Subtype.ext (A.d22_s10 x.1)
  d20_s11 x := Subtype.ext (A.d20_s11 x.1)
  d21_s11 x := Subtype.ext (A.d21_s11 x.1)
  d22_s11 x := Subtype.ext (A.d22_s11 x.1)

def SubS.incl {A : SimpSet} (P : SubS A) : SimpMap P.toSimp A where
  f0 x := x.1
  f1 x := x.1
  f2 x := x.1
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 _ := rfl
  comm_d22 _ := rfl
  comm_s10 _ := rfl
  comm_s11 _ := rfl

/-- a simplicial map preserving sub-objects -/
structure Pres {A B : SimpSet} (f : SimpMap A B) (P : SubS A) (Q : SubS B) : Prop where
  p0 : ∀ x, P.P0 x → Q.P0 (f.f0 x)
  p1 : ∀ x, P.P1 x → Q.P1 (f.f1 x)
  p2 : ∀ x, P.P2 x → Q.P2 (f.f2 x)

def SubS.restrict {A B : SimpSet} {P : SubS A} {Q : SubS B} (f : SimpMap A B) (h : Pres f P Q) :
    SimpMap P.toSimp Q.toSimp where
  f0 x := ⟨f.f0 x.1, h.p0 _ x.2⟩
  f1 x := ⟨f.f1 x.1, h.p1 _ x.2⟩
  f2 x := ⟨f.f2 x.1, h.p2 _ x.2⟩
  comm_d0 x := Subtype.ext (f.comm_d0 x.1)
  comm_d1 x := Subtype.ext (f.comm_d1 x.1)
  comm_s0 x := Subtype.ext (f.comm_s0 x.1)
  comm_d20 x := Subtype.ext (f.comm_d20 x.1)
  comm_d21 x := Subtype.ext (f.comm_d21 x.1)
  comm_d22 x := Subtype.ext (f.comm_d22 x.1)
  comm_s10 x := Subtype.ext (f.comm_s10 x.1)
  comm_s11 x := Subtype.ext (f.comm_s11 x.1)

def SubS.lift {A B : SimpSet} (Q : SubS B) (f : SimpMap A B) (h0 : ∀ x, Q.P0 (f.f0 x))
    (h1 : ∀ x, Q.P1 (f.f1 x)) (h2 : ∀ x, Q.P2 (f.f2 x)) : SimpMap A Q.toSimp where
  f0 x := ⟨f.f0 x, h0 x⟩
  f1 x := ⟨f.f1 x, h1 x⟩
  f2 x := ⟨f.f2 x, h2 x⟩
  comm_d0 x := Subtype.ext (f.comm_d0 x)
  comm_d1 x := Subtype.ext (f.comm_d1 x)
  comm_s0 x := Subtype.ext (f.comm_s0 x)
  comm_d20 x := Subtype.ext (f.comm_d20 x)
  comm_d21 x := Subtype.ext (f.comm_d21 x)
  comm_d22 x := Subtype.ext (f.comm_d22 x)
  comm_s10 x := Subtype.ext (f.comm_s10 x)
  comm_s11 x := Subtype.ext (f.comm_s11 x)

structure SubT (X : Tuple2Simp) where
  Q0 : SubS X.X0
  Q1 : SubS X.X1
  Q2 : SubS X.X2
  r_hd0 : Pres X.hd0 Q1 Q0
  r_hd1 : Pres X.hd1 Q1 Q0
  r_hs0 : Pres X.hs0 Q0 Q1
  r_hd20 : Pres X.hd20 Q2 Q1
  r_hd21 : Pres X.hd21 Q2 Q1
  r_hd22 : Pres X.hd22 Q2 Q1
  r_hs10 : Pres X.hs10 Q1 Q2
  r_hs11 : Pres X.hs11 Q1 Q2

def SubT.toT {X : Tuple2Simp} (Q : SubT X) : Tuple2Simp where
  X0 := Q.Q0.toSimp
  X1 := Q.Q1.toSimp
  X2 := Q.Q2.toSimp
  hd0 := SubS.restrict X.hd0 Q.r_hd0
  hd1 := SubS.restrict X.hd1 Q.r_hd1
  hs0 := SubS.restrict X.hs0 Q.r_hs0
  hd20 := SubS.restrict X.hd20 Q.r_hd20
  hd21 := SubS.restrict X.hd21 Q.r_hd21
  hd22 := SubS.restrict X.hd22 Q.r_hd22
  hs10 := SubS.restrict X.hs10 Q.r_hs10
  hs11 := SubS.restrict X.hs11 Q.r_hs11
  hd0_hs0_0 x := Subtype.ext (X.hd0_hs0_0 x.1)
  hd0_hs0_1 x := Subtype.ext (X.hd0_hs0_1 x.1)
  hd0_hs0_2 x := Subtype.ext (X.hd0_hs0_2 x.1)
  hd1_hs0_0 x := Subtype.ext (X.hd1_hs0_0 x.1)
  hd1_hs0_1 x := Subtype.ext (X.hd1_hs0_1 x.1)
  hd1_hs0_2 x := Subtype.ext (X.hd1_hs0_2 x.1)
  hd0_hd22_0 x := Subtype.ext (X.hd0_hd22_0 x.1)
  hd0_hd22_1 x := Subtype.ext (X.hd0_hd22_1 x.1)
  hd0_hd22_2 x := Subtype.ext (X.hd0_hd22_2 x.1)
  hd1_hd21_0 x := Subtype.ext (X.hd1_hd21_0 x.1)
  hd1_hd21_1 x := Subtype.ext (X.hd1_hd21_1 x.1)
  hd1_hd21_2 x := Subtype.ext (X.hd1_hd21_2 x.1)
  hd0_hd21_0 x := Subtype.ext (X.hd0_hd21_0 x.1)
  hd0_hd21_1 x := Subtype.ext (X.hd0_hd21_1 x.1)
  hd0_hd21_2 x := Subtype.ext (X.hd0_hd21_2 x.1)
  hd20_hs10_0 x := Subtype.ext (X.hd20_hs10_0 x.1)
  hd20_hs10_1 x := Subtype.ext (X.hd20_hs10_1 x.1)
  hd20_hs10_2 x := Subtype.ext (X.hd20_hs10_2 x.1)
  hd21_hs10_0 x := Subtype.ext (X.hd21_hs10_0 x.1)
  hd21_hs10_1 x := Subtype.ext (X.hd21_hs10_1 x.1)
  hd21_hs10_2 x := Subtype.ext (X.hd21_hs10_2 x.1)
  hd22_hs10_0 x := Subtype.ext (X.hd22_hs10_0 x.1)
  hd22_hs10_1 x := Subtype.ext (X.hd22_hs10_1 x.1)
  hd22_hs10_2 x := Subtype.ext (X.hd22_hs10_2 x.1)
  hd20_hs11_0 x := Subtype.ext (X.hd20_hs11_0 x.1)
  hd20_hs11_1 x := Subtype.ext (X.hd20_hs11_1 x.1)
  hd20_hs11_2 x := Subtype.ext (X.hd20_hs11_2 x.1)
  hd21_hs11_0 x := Subtype.ext (X.hd21_hs11_0 x.1)
  hd21_hs11_1 x := Subtype.ext (X.hd21_hs11_1 x.1)
  hd21_hs11_2 x := Subtype.ext (X.hd21_hs11_2 x.1)
  hd22_hs11_0 x := Subtype.ext (X.hd22_hs11_0 x.1)
  hd22_hs11_1 x := Subtype.ext (X.hd22_hs11_1 x.1)
  hd22_hs11_2 x := Subtype.ext (X.hd22_hs11_2 x.1)

def SubT.incl {X : Tuple2Simp} (Q : SubT X) : Tuple2Map Q.toT X where
  m0 := Q.Q0.incl
  m1 := Q.Q1.incl
  m2 := Q.Q2.incl
  comm_hd0_0 _ := rfl
  comm_hd0_1 _ := rfl
  comm_hd0_2 _ := rfl
  comm_hd1_0 _ := rfl
  comm_hd1_1 _ := rfl
  comm_hd1_2 _ := rfl
  comm_hs0_0 _ := rfl
  comm_hs0_1 _ := rfl
  comm_hs0_2 _ := rfl
  comm_hd20_0 _ := rfl
  comm_hd20_1 _ := rfl
  comm_hd20_2 _ := rfl
  comm_hd21_0 _ := rfl
  comm_hd21_1 _ := rfl
  comm_hd21_2 _ := rfl
  comm_hd22_0 _ := rfl
  comm_hd22_1 _ := rfl
  comm_hd22_2 _ := rfl
  comm_hs10_0 _ := rfl
  comm_hs10_1 _ := rfl
  comm_hs10_2 _ := rfl
  comm_hs11_0 _ := rfl
  comm_hs11_1 _ := rfl
  comm_hs11_2 _ := rfl

def SubT.lift {X Y : Tuple2Simp} (Q : SubT X) (f : Tuple2Map Y X)
    (h00 : ∀ x, Q.Q0.P0 (f.m0.f0 x)) (h01 : ∀ x, Q.Q0.P1 (f.m0.f1 x)) (h02 : ∀ x, Q.Q0.P2 (f.m0.f2 x))
    (h10 : ∀ x, Q.Q1.P0 (f.m1.f0 x)) (h11 : ∀ x, Q.Q1.P1 (f.m1.f1 x)) (h12 : ∀ x, Q.Q1.P2 (f.m1.f2 x))
    (h20 : ∀ x, Q.Q2.P0 (f.m2.f0 x)) (h21 : ∀ x, Q.Q2.P1 (f.m2.f1 x)) (h22 : ∀ x, Q.Q2.P2 (f.m2.f2 x)) :
    Tuple2Map Y Q.toT where
  m0 := SubS.lift Q.Q0 f.m0 h00 h01 h02
  m1 := SubS.lift Q.Q1 f.m1 h10 h11 h12
  m2 := SubS.lift Q.Q2 f.m2 h20 h21 h22
  comm_hd0_0 x := Subtype.ext (f.comm_hd0_0 x)
  comm_hd0_1 x := Subtype.ext (f.comm_hd0_1 x)
  comm_hd0_2 x := Subtype.ext (f.comm_hd0_2 x)
  comm_hd1_0 x := Subtype.ext (f.comm_hd1_0 x)
  comm_hd1_1 x := Subtype.ext (f.comm_hd1_1 x)
  comm_hd1_2 x := Subtype.ext (f.comm_hd1_2 x)
  comm_hs0_0 x := Subtype.ext (f.comm_hs0_0 x)
  comm_hs0_1 x := Subtype.ext (f.comm_hs0_1 x)
  comm_hs0_2 x := Subtype.ext (f.comm_hs0_2 x)
  comm_hd20_0 x := Subtype.ext (f.comm_hd20_0 x)
  comm_hd20_1 x := Subtype.ext (f.comm_hd20_1 x)
  comm_hd20_2 x := Subtype.ext (f.comm_hd20_2 x)
  comm_hd21_0 x := Subtype.ext (f.comm_hd21_0 x)
  comm_hd21_1 x := Subtype.ext (f.comm_hd21_1 x)
  comm_hd21_2 x := Subtype.ext (f.comm_hd21_2 x)
  comm_hd22_0 x := Subtype.ext (f.comm_hd22_0 x)
  comm_hd22_1 x := Subtype.ext (f.comm_hd22_1 x)
  comm_hd22_2 x := Subtype.ext (f.comm_hd22_2 x)
  comm_hs10_0 x := Subtype.ext (f.comm_hs10_0 x)
  comm_hs10_1 x := Subtype.ext (f.comm_hs10_1 x)
  comm_hs10_2 x := Subtype.ext (f.comm_hs10_2 x)
  comm_hs11_0 x := Subtype.ext (f.comm_hs11_0 x)
  comm_hs11_1 x := Subtype.ext (f.comm_hs11_1 x)
  comm_hs11_2 x := Subtype.ext (f.comm_hs11_2 x)

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

/-- preimage of a sub-object -/
def SubS.pre {A B : SimpSet} (f : SimpMap A B) (Q : SubS B) : SubS A where
  P0 x := Q.P0 (f.f0 x)
  P1 x := Q.P1 (f.f1 x)
  P2 x := Q.P2 (f.f2 x)
  c_d0 e h := by show Q.P0 (f.f0 (A.d0 e)); rw [← f.comm_d0]; exact Q.c_d0 _ h
  c_d1 e h := by show Q.P0 (f.f0 (A.d1 e)); rw [← f.comm_d1]; exact Q.c_d1 _ h
  c_s0 x h := by show Q.P1 (f.f1 (A.s0 x)); rw [← f.comm_s0]; exact Q.c_s0 _ h
  c_d20 t h := by show Q.P1 (f.f1 (A.d20 t)); rw [← f.comm_d20]; exact Q.c_d20 _ h
  c_d21 t h := by show Q.P1 (f.f1 (A.d21 t)); rw [← f.comm_d21]; exact Q.c_d21 _ h
  c_d22 t h := by show Q.P1 (f.f1 (A.d22 t)); rw [← f.comm_d22]; exact Q.c_d22 _ h
  c_s10 e h := by show Q.P2 (f.f2 (A.s10 e)); rw [← f.comm_s10]; exact Q.c_s10 _ h
  c_s11 e h := by show Q.P2 (f.f2 (A.s11 e)); rw [← f.comm_s11]; exact Q.c_s11 _ h

def SubS.inter {A : SimpSet} (P Q : SubS A) : SubS A where
  P0 x := P.P0 x ∧ Q.P0 x
  P1 x := P.P1 x ∧ Q.P1 x
  P2 x := P.P2 x ∧ Q.P2 x
  c_d0 e h := ⟨P.c_d0 e h.1, Q.c_d0 e h.2⟩
  c_d1 e h := ⟨P.c_d1 e h.1, Q.c_d1 e h.2⟩
  c_s0 e h := ⟨P.c_s0 e h.1, Q.c_s0 e h.2⟩
  c_d20 e h := ⟨P.c_d20 e h.1, Q.c_d20 e h.2⟩
  c_d21 e h := ⟨P.c_d21 e h.1, Q.c_d21 e h.2⟩
  c_d22 e h := ⟨P.c_d22 e h.1, Q.c_d22 e h.2⟩
  c_s10 e h := ⟨P.c_s10 e h.1, Q.c_s10 e h.2⟩
  c_s11 e h := ⟨P.c_s11 e h.1, Q.c_s11 e h.2⟩

/-- Segal property passes to a sub-object closed under Segal fillers -/
theorem sub_segal {A : SimpSet} (P : SubS A) (hA : IsSegalSimp A)
    (hfill : ∀ t : A.S2, P.P1 (A.d22 t) → P.P1 (A.d20 t) → P.P2 t) : IsSegalSimp P.toSimp := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply hA.1
    have h1 := congrArg (fun p => p.1.1.1) hxy
    have h2 := congrArg (fun p => p.1.2.1) hxy
    exact Subtype.ext (Prod.ext h1 h2)
  · intro ⟨⟨a, b⟩, hab⟩
    obtain ⟨t, ht⟩ := hA.2 ⟨(a.1, b.1), congrArg Subtype.val hab⟩
    have e1 : A.d22 t = a.1 := congrArg (fun p => p.1.1) ht
    have e2 : A.d20 t = b.1 := congrArg (fun p => p.1.2) ht
    refine ⟨⟨t, hfill t (by rw [e1]; exact a.2) (by rw [e2]; exact b.2)⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

/-! Pillar 1: the right adjoint R (maximal 2-fold sub-object) -/

/-- the `constant part` of a 2-truncated simplicial set -/
def constPart (A : SimpSet) : SubS A where
  P0 x := A.s11 (A.s0 x) = A.s10 (A.s0 x)
  P1 e := A.s11 (A.s0 (A.d0 e)) = A.s10 (A.s0 (A.d0 e)) ∧ A.s0 (A.d0 e) = e
  P2 t := A.s11 (A.s0 (A.d0 (A.d20 t))) = A.s10 (A.s0 (A.d0 (A.d20 t))) ∧ A.s10 (A.s0 (A.d0 (A.d20 t))) = t
  c_d0 e h := h.1
  c_d1 e h := by
    have : A.d1 e = A.d0 e := by rw [← h.2, A.d1_s0, A.d0_s0]
    rw [this]; exact h.1
  c_s0 x h := by rw [A.d0_s0]; exact ⟨h, rfl⟩
  c_d20 t h := by
    refine ⟨h.1, ?_⟩
    conv => rhs; rw [← h.2]
    rw [A.d20_s10]
  c_d21 t h := by
    have : A.d21 t = A.s0 (A.d0 (A.d20 t)) := by
      conv => lhs; rw [← h.2]
      rw [A.d21_s10]
    rw [this, A.d0_s0]; exact ⟨h.1, rfl⟩
  c_d22 t h := by
    have : A.d22 t = A.s0 (A.d0 (A.d20 t)) := by
      conv => lhs; rw [← h.2]
      rw [A.d22_s10, A.d1_s0]
    rw [this, A.d0_s0]; exact ⟨h.1, rfl⟩
  c_s10 e h := by
    rw [A.d20_s10]; exact ⟨h.1, by rw [h.2]⟩
  c_s11 e h := by
    rw [A.d20_s11, A.d0_s0]
    refine ⟨h.1, ?_⟩
    rw [← h.1, h.2]

theorem constPart_const (A : SimpSet) : IsConstSimp (constPart A).toSimp :=
  ⟨fun e => Subtype.ext e.2.2, fun t => Subtype.ext t.2.2⟩

/-- in a constant simplicial set the constant part is everything -/
theorem const_s11_s0 (A : SimpSet) (hA : IsConstSimp A) (x : A.S0) : A.s11 (A.s0 x) = A.s10 (A.s0 x) := by
  have h := hA.2 (A.s11 (A.s0 x))
  rw [A.d20_s11, A.d0_s0, A.d0_s0] at h
  exact h.symm

theorem constPart_all (A : SimpSet) (hA : IsConstSimp A) :
    (∀ x, (constPart A).P0 x) ∧ (∀ e, (constPart A).P1 e) ∧ (∀ t, (constPart A).P2 t) :=
  ⟨fun x => const_s11_s0 A hA x, fun e => ⟨const_s11_s0 A hA _, hA.1 e⟩,
    fun t => ⟨const_s11_s0 A hA _, hA.2 t⟩⟩

/-- a map out of a constant simplicial set lands in the constant part -/
theorem lands_constPart {B A : SimpSet} (hB : IsConstSimp B) (f : SimpMap B A) :
    (∀ x, (constPart A).P0 (f.f0 x)) ∧ (∀ e, (constPart A).P1 (f.f1 e)) ∧ (∀ t, (constPart A).P2 (f.f2 t)) := by
  have h0 : ∀ x, (constPart A).P0 (f.f0 x) := by
    intro x
    show A.s11 (A.s0 (f.f0 x)) = A.s10 (A.s0 (f.f0 x))
    rw [f.comm_s0, f.comm_s11, f.comm_s10, const_s11_s0 B hB x]
  refine ⟨h0, fun e => ?_, fun t => ?_⟩
  · have := (constPart A).c_s0 _ (h0 (B.d0 e))
    rw [f.comm_s0, hB.1 e] at this
    exact this
  · have := (constPart A).c_s10 _ ((constPart A).c_s0 _ (h0 (B.d0 (B.d20 t))))
    rw [f.comm_s0, f.comm_s10, hB.2 t] at this
    exact this

def q1 (X : Tuple2Simp) : SubS X.X1 :=
  SubS.inter (SubS.pre X.hd0 (constPart X.X0)) (SubS.pre X.hd1 (constPart X.X0))

def q2 (X : Tuple2Simp) : SubS X.X2 :=
  SubS.inter (SubS.pre X.hd20 (q1 X)) (SubS.inter (SubS.pre X.hd21 (q1 X)) (SubS.pre X.hd22 (q1 X)))

theorem pres_hd0 (X : Tuple2Simp) : Pres X.hd0 (q1 X) (constPart X.X0) := ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
theorem pres_hd1 (X : Tuple2Simp) : Pres X.hd1 (q1 X) (constPart X.X0) := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩
theorem pres_hd20 (X : Tuple2Simp) : Pres X.hd20 (q2 X) (q1 X) := ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
theorem pres_hd21 (X : Tuple2Simp) : Pres X.hd21 (q2 X) (q1 X) := ⟨fun _ h => h.2.1, fun _ h => h.2.1, fun _ h => h.2.1⟩
theorem pres_hd22 (X : Tuple2Simp) : Pres X.hd22 (q2 X) (q1 X) := ⟨fun _ h => h.2.2, fun _ h => h.2.2, fun _ h => h.2.2⟩

theorem pres_hs0 (X : Tuple2Simp) : Pres X.hs0 (constPart X.X0) (q1 X) :=
  ⟨fun x h => ⟨by show (constPart X.X0).P0 (X.hd0.f0 (X.hs0.f0 x)); rw [X.hd0_hs0_0]; exact h,
      by show (constPart X.X0).P0 (X.hd1.f0 (X.hs0.f0 x)); rw [X.hd1_hs0_0]; exact h⟩,
   fun x h => ⟨by show (constPart X.X0).P1 (X.hd0.f1 (X.hs0.f1 x)); rw [X.hd0_hs0_1]; exact h,
      by show (constPart X.X0).P1 (X.hd1.f1 (X.hs0.f1 x)); rw [X.hd1_hs0_1]; exact h⟩,
   fun x h => ⟨by show (constPart X.X0).P2 (X.hd0.f2 (X.hs0.f2 x)); rw [X.hd0_hs0_2]; exact h,
      by show (constPart X.X0).P2 (X.hd1.f2 (X.hs0.f2 x)); rw [X.hd1_hs0_2]; exact h⟩⟩

theorem pres_hs10 (X : Tuple2Simp) : Pres X.hs10 (q1 X) (q2 X) :=
  ⟨fun x h => ⟨by show (q1 X).P0 (X.hd20.f0 (X.hs10.f0 x)); rw [X.hd20_hs10_0]; exact h,
      by show (q1 X).P0 (X.hd21.f0 (X.hs10.f0 x)); rw [X.hd21_hs10_0]; exact h,
      by show (q1 X).P0 (X.hd22.f0 (X.hs10.f0 x)); rw [X.hd22_hs10_0]; exact (pres_hs0 X).p0 _ ((pres_hd1 X).p0 _ h)⟩,
   fun x h => ⟨by show (q1 X).P1 (X.hd20.f1 (X.hs10.f1 x)); rw [X.hd20_hs10_1]; exact h,
      by show (q1 X).P1 (X.hd21.f1 (X.hs10.f1 x)); rw [X.hd21_hs10_1]; exact h,
      by show (q1 X).P1 (X.hd22.f1 (X.hs10.f1 x)); rw [X.hd22_hs10_1]; exact (pres_hs0 X).p1 _ ((pres_hd1 X).p1 _ h)⟩,
   fun x h => ⟨by show (q1 X).P2 (X.hd20.f2 (X.hs10.f2 x)); rw [X.hd20_hs10_2]; exact h,
      by show (q1 X).P2 (X.hd21.f2 (X.hs10.f2 x)); rw [X.hd21_hs10_2]; exact h,
      by show (q1 X).P2 (X.hd22.f2 (X.hs10.f2 x)); rw [X.hd22_hs10_2]; exact (pres_hs0 X).p2 _ ((pres_hd1 X).p2 _ h)⟩⟩

theorem pres_hs11 (X : Tuple2Simp) : Pres X.hs11 (q1 X) (q2 X) :=
  ⟨fun x h => ⟨by show (q1 X).P0 (X.hd20.f0 (X.hs11.f0 x)); rw [X.hd20_hs11_0]; exact (pres_hs0 X).p0 _ ((pres_hd0 X).p0 _ h),
      by show (q1 X).P0 (X.hd21.f0 (X.hs11.f0 x)); rw [X.hd21_hs11_0]; exact h,
      by show (q1 X).P0 (X.hd22.f0 (X.hs11.f0 x)); rw [X.hd22_hs11_0]; exact h⟩,
   fun x h => ⟨by show (q1 X).P1 (X.hd20.f1 (X.hs11.f1 x)); rw [X.hd20_hs11_1]; exact (pres_hs0 X).p1 _ ((pres_hd0 X).p1 _ h),
      by show (q1 X).P1 (X.hd21.f1 (X.hs11.f1 x)); rw [X.hd21_hs11_1]; exact h,
      by show (q1 X).P1 (X.hd22.f1 (X.hs11.f1 x)); rw [X.hd22_hs11_1]; exact h⟩,
   fun x h => ⟨by show (q1 X).P2 (X.hd20.f2 (X.hs11.f2 x)); rw [X.hd20_hs11_2]; exact (pres_hs0 X).p2 _ ((pres_hd0 X).p2 _ h),
      by show (q1 X).P2 (X.hd21.f2 (X.hs11.f2 x)); rw [X.hd21_hs11_2]; exact h,
      by show (q1 X).P2 (X.hd22.f2 (X.hs11.f2 x)); rw [X.hd22_hs11_2]; exact h⟩⟩

def rSub (X : Tuple2Simp) : SubT X where
  Q0 := constPart X.X0
  Q1 := q1 X
  Q2 := q2 X
  r_hd0 := pres_hd0 X
  r_hd1 := pres_hd1 X
  r_hs0 := pres_hs0 X
  r_hd20 := pres_hd20 X
  r_hd21 := pres_hd21 X
  r_hd22 := pres_hd22 X
  r_hs10 := pres_hs10 X
  r_hs11 := pres_hs11 X

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

def Fill {A : SimpSet} (P : SubS A) : Prop := ∀ t, P.P1 (A.d22 t) → P.P1 (A.d20 t) → P.P2 t

theorem fill_pre {A B : SimpSet} (f : SimpMap A B) (Q : SubS B) (h : Fill Q) : Fill (SubS.pre f Q) := by
  intro t h1 h2
  show Q.P2 (f.f2 t)
  apply h
  · show Q.P1 (B.d22 (f.f2 t)); rw [f.comm_d22]; exact h1
  · show Q.P1 (B.d20 (f.f2 t)); rw [f.comm_d20]; exact h2

theorem fill_inter {A : SimpSet} (P Q : SubS A) (hP : Fill P) (hQ : Fill Q) : Fill (SubS.inter P Q) :=
  fun t h1 h2 => ⟨hP t h1.1 h2.1, hQ t h1.2 h2.2⟩

theorem fill_cp (A : SimpSet) (hA : IsSegalSimp A) : Fill (constPart A) := by
  intro t h1 h2
  refine ⟨h2.1, ?_⟩
  apply hA.1
  have e20 : A.d20 t = A.s0 (A.d0 (A.d20 t)) := h2.2.symm
  have e22 : A.d22 t = A.s0 (A.d0 (A.d20 t)) := by
    rw [← h1.2, A.d0_d22_eq_d1_d20]
    conv => lhs; rw [e20]
    rw [A.d1_s0]
  apply Subtype.ext
  apply Prod.ext
  · show A.d22 (A.s10 (A.s0 (A.d0 (A.d20 t)))) = A.d22 t
    rw [A.d22_s10, A.d1_s0, e22]
  · show A.d20 (A.s10 (A.s0 (A.d0 (A.d20 t)))) = A.d20 t
    rw [A.d20_s10, ← e20]

theorem fill_q1 (X : Tuple2Simp) (h : IsSegalSimp X.X0) : Fill (q1 X) :=
  fill_inter _ _ (fill_pre _ _ (fill_cp _ h)) (fill_pre _ _ (fill_cp _ h))

theorem fill_q2 (X : Tuple2Simp) (h : IsSegalSimp X.X0) : Fill (q2 X) :=
  fill_inter _ _ (fill_pre _ _ (fill_q1 X h)) (fill_inter _ _ (fill_pre _ _ (fill_q1 X h)) (fill_pre _ _ (fill_q1 X h)))

theorem hseg0 (X : Tuple2Simp) (hX : IsBijective (hSegalMap0 X)) : IsBijective (hSegalMap0 (rSub X).toT) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply hX.1
    have h1 := congrArg (fun p => p.1.1.1) hxy
    have h2 := congrArg (fun p => p.1.2.1) hxy
    exact Subtype.ext (Prod.ext h1 h2)
  · intro ⟨⟨a, b⟩, hab⟩
    obtain ⟨t, ht⟩ := hX.2 ⟨(a.1, b.1), congrArg Subtype.val hab⟩
    have e1 : X.hd22.f0 t = a.1 := congrArg (fun p => p.1.1) ht
    have e2 : X.hd20.f0 t = b.1 := congrArg (fun p => p.1.2) ht
    have ha : (q1 X).P0 (X.hd22.f0 t) := by rw [e1]; exact a.2
    have hb : (q1 X).P0 (X.hd20.f0 t) := by rw [e2]; exact b.2
    have hc : (q1 X).P0 (X.hd21.f0 t) := by
      refine ⟨?_, ?_⟩
      · show (constPart X.X0).P0 (X.hd0.f0 (X.hd21.f0 t)); rw [X.hd0_hd21_0]; exact hb.1
      · show (constPart X.X0).P0 (X.hd1.f0 (X.hd21.f0 t)); rw [X.hd1_hd21_0]; exact ha.2
    refine ⟨⟨t, ⟨hb, hc, ha⟩⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)

theorem hseg1 (X : Tuple2Simp) (hX : IsBijective (hSegalMap1 X)) : IsBijective (hSegalMap1 (rSub X).toT) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply hX.1
    have h1 := congrArg (fun p => p.1.1.1) hxy
    have h2 := congrArg (fun p => p.1.2.1) hxy
    exact Subtype.ext (Prod.ext h1 h2)
  · intro ⟨⟨a, b⟩, hab⟩
    obtain ⟨t, ht⟩ := hX.2 ⟨(a.1, b.1), congrArg Subtype.val hab⟩
    have e1 : X.hd22.f1 t = a.1 := congrArg (fun p => p.1.1) ht
    have e2 : X.hd20.f1 t = b.1 := congrArg (fun p => p.1.2) ht
    have ha : (q1 X).P1 (X.hd22.f1 t) := by rw [e1]; exact a.2
    have hb : (q1 X).P1 (X.hd20.f1 t) := by rw [e2]; exact b.2
    have hc : (q1 X).P1 (X.hd21.f1 t) := by
      refine ⟨?_, ?_⟩
      · show (constPart X.X0).P1 (X.hd0.f1 (X.hd21.f1 t)); rw [X.hd0_hd21_1]; exact hb.1
      · show (constPart X.X0).P1 (X.hd1.f1 (X.hd21.f1 t)); rw [X.hd1_hd21_1]; exact ha.2
    refine ⟨⟨t, ⟨hb, hc, ha⟩⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)

theorem hseg2 (X : Tuple2Simp) (hX : IsBijective (hSegalMap2 X)) : IsBijective (hSegalMap2 (rSub X).toT) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply hX.1
    have h1 := congrArg (fun p => p.1.1.1) hxy
    have h2 := congrArg (fun p => p.1.2.1) hxy
    exact Subtype.ext (Prod.ext h1 h2)
  · intro ⟨⟨a, b⟩, hab⟩
    obtain ⟨t, ht⟩ := hX.2 ⟨(a.1, b.1), congrArg Subtype.val hab⟩
    have e1 : X.hd22.f2 t = a.1 := congrArg (fun p => p.1.1) ht
    have e2 : X.hd20.f2 t = b.1 := congrArg (fun p => p.1.2) ht
    have ha : (q1 X).P2 (X.hd22.f2 t) := by rw [e1]; exact a.2
    have hb : (q1 X).P2 (X.hd20.f2 t) := by rw [e2]; exact b.2
    have hc : (q1 X).P2 (X.hd21.f2 t) := by
      refine ⟨?_, ?_⟩
      · show (constPart X.X0).P2 (X.hd0.f2 (X.hd21.f2 t)); rw [X.hd0_hd21_2]; exact hb.1
      · show (constPart X.X0).P2 (X.hd1.f2 (X.hd21.f2 t)); rw [X.hd1_hd21_2]; exact ha.2
    refine ⟨⟨t, ⟨hb, hc, ha⟩⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)

theorem rSub_segal (X : Tuple2Simp) (hX : IsTuple2Segal X) : IsTuple2Segal (rSub X).toT :=
  ⟨sub_segal _ hX.1 (fill_cp _ hX.1), sub_segal _ hX.2.1 (fill_q1 X hX.1), sub_segal _ hX.2.2.1 (fill_q2 X hX.1),
    hseg0 X hX.2.2.2.1, hseg1 X hX.2.2.2.2.1, hseg2 X hX.2.2.2.2.2⟩

theorem rSub_lands (X Y : Tuple2Simp) (hY : IsFold2 Y) (f : Tuple2Map Y X) :
    (∀ x, (constPart X.X0).P0 (f.m0.f0 x)) ∧ (∀ x, (constPart X.X0).P1 (f.m0.f1 x)) ∧ (∀ x, (constPart X.X0).P2 (f.m0.f2 x)) ∧
    (∀ x, (q1 X).P0 (f.m1.f0 x)) ∧ (∀ x, (q1 X).P1 (f.m1.f1 x)) ∧ (∀ x, (q1 X).P2 (f.m1.f2 x)) ∧
    (∀ x, (q2 X).P0 (f.m2.f0 x)) ∧ (∀ x, (q2 X).P1 (f.m2.f1 x)) ∧ (∀ x, (q2 X).P2 (f.m2.f2 x)) := by
  obtain ⟨l0, l1, l2⟩ := lands_constPart hY f.m0
  have k0 : ∀ x, (q1 X).P0 (f.m1.f0 x) := fun x =>
    ⟨by show (constPart X.X0).P0 (X.hd0.f0 (f.m1.f0 x)); rw [f.comm_hd0_0]; exact l0 _,
     by show (constPart X.X0).P0 (X.hd1.f0 (f.m1.f0 x)); rw [f.comm_hd1_0]; exact l0 _⟩
  have k1 : ∀ x, (q1 X).P1 (f.m1.f1 x) := fun x =>
    ⟨by show (constPart X.X0).P1 (X.hd0.f1 (f.m1.f1 x)); rw [f.comm_hd0_1]; exact l1 _,
     by show (constPart X.X0).P1 (X.hd1.f1 (f.m1.f1 x)); rw [f.comm_hd1_1]; exact l1 _⟩
  have k2 : ∀ x, (q1 X).P2 (f.m1.f2 x) := fun x =>
    ⟨by show (constPart X.X0).P2 (X.hd0.f2 (f.m1.f2 x)); rw [f.comm_hd0_2]; exact l2 _,
     by show (constPart X.X0).P2 (X.hd1.f2 (f.m1.f2 x)); rw [f.comm_hd1_2]; exact l2 _⟩
  refine ⟨l0, l1, l2, k0, k1, k2, fun x => ⟨?_, ?_, ?_⟩, fun x => ⟨?_, ?_, ?_⟩, fun x => ⟨?_, ?_, ?_⟩⟩
  · show (q1 X).P0 (X.hd20.f0 (f.m2.f0 x)); rw [f.comm_hd20_0]; exact k0 _
  · show (q1 X).P0 (X.hd21.f0 (f.m2.f0 x)); rw [f.comm_hd21_0]; exact k0 _
  · show (q1 X).P0 (X.hd22.f0 (f.m2.f0 x)); rw [f.comm_hd22_0]; exact k0 _
  · show (q1 X).P1 (X.hd20.f1 (f.m2.f1 x)); rw [f.comm_hd20_1]; exact k1 _
  · show (q1 X).P1 (X.hd21.f1 (f.m2.f1 x)); rw [f.comm_hd21_1]; exact k1 _
  · show (q1 X).P1 (X.hd22.f1 (f.m2.f1 x)); rw [f.comm_hd22_1]; exact k1 _
  · show (q1 X).P2 (X.hd20.f2 (f.m2.f2 x)); rw [f.comm_hd20_2]; exact k2 _
  · show (q1 X).P2 (X.hd21.f2 (f.m2.f2 x)); rw [f.comm_hd21_2]; exact k2 _
  · show (q1 X).P2 (X.hd22.f2 (f.m2.f2 x)); rw [f.comm_hd22_2]; exact k2 _

theorem pillar1 : ∃ (R : Tuple2Simp → Tuple2Simp) (ε : ∀ X, Tuple2Map (R X) X),
      (∀ X, IsFold2 (R X)) ∧
      (∀ X, IsTuple2Segal X → IsTuple2Segal (R X)) ∧
      (∀ (Y X : Tuple2Simp), IsFold2 Y → ∀ f : Tuple2Map Y X,
        ∃ g : Tuple2Map Y (R X),
          Tuple2Map.comp (ε X) g = f ∧
          ∀ g' : Tuple2Map Y (R X), Tuple2Map.comp (ε X) g' = f → g' = g) := by
  refine ⟨fun X => (rSub X).toT, fun X => (rSub X).incl, fun X => constPart_const X.X0, rSub_segal, ?_⟩
  intro Y X hY f
  obtain ⟨l00, l01, l02, l10, l11, l12, l20, l21, l22⟩ := rSub_lands X Y hY f
  refine ⟨SubT.lift (rSub X) f l00 l01 l02 l10 l11 l12 l20 l21 l22, ?_, ?_⟩
  · exact Tuple2Map.ext' (SimpMap.ext' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
      (SimpMap.ext' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (SimpMap.ext' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  · intro g' hg'
    subst hg'
    exact Tuple2Map.ext' (SimpMap.ext' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
      (SimpMap.ext' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (SimpMap.ext' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

/-! Generic coproducts and pushouts of 2-truncated simplicial sets (lane D220) -/

def sumS (A B : SimpSet) : SimpSet where
  S0 := A.S0 ⊕ B.S0
  S1 := A.S1 ⊕ B.S1
  S2 := A.S2 ⊕ B.S2
  d0 := Sum.map A.d0 B.d0
  d1 := Sum.map A.d1 B.d1
  s0 := Sum.map A.s0 B.s0
  d20 := Sum.map A.d20 B.d20
  d21 := Sum.map A.d21 B.d21
  d22 := Sum.map A.d22 B.d22
  s10 := Sum.map A.s10 B.s10
  s11 := Sum.map A.s11 B.s11
  d0_s0 x := by cases x <;> simp only [Sum.map_inl, Sum.map_inr, A.d0_s0, B.d0_s0]
  d1_s0 x := by cases x <;> simp only [Sum.map_inl, Sum.map_inr, A.d1_s0, B.d1_s0]
  d0_d22_eq_d1_d20 x := by cases x <;> simp only [Sum.map_inl, Sum.map_inr, A.d0_d22_eq_d1_d20, B.d0_d22_eq_d1_d20]
  d1_d21_eq_d1_d22 x := by cases x <;> simp only [Sum.map_inl, Sum.map_inr, A.d1_d21_eq_d1_d22, B.d1_d21_eq_d1_d22]
  d0_d21_eq_d0_d20 x := by cases x <;> simp only [Sum.map_inl, Sum.map_inr, A.d0_d21_eq_d0_d20, B.d0_d21_eq_d0_d20]
  d20_s10 x := by cases x <;> simp only [Sum.map_inl, Sum.map_inr, A.d20_s10, B.d20_s10]
  d21_s10 x := by cases x <;> simp only [Sum.map_inl, Sum.map_inr, A.d21_s10, B.d21_s10]
  d22_s10 x := by cases x <;> simp only [Sum.map_inl, Sum.map_inr, A.d22_s10, B.d22_s10]
  d20_s11 x := by cases x <;> simp only [Sum.map_inl, Sum.map_inr, A.d20_s11, B.d20_s11]
  d21_s11 x := by cases x <;> simp only [Sum.map_inl, Sum.map_inr, A.d21_s11, B.d21_s11]
  d22_s11 x := by cases x <;> simp only [Sum.map_inl, Sum.map_inr, A.d22_s11, B.d22_s11]

def copair {A B C : SimpSet} (f : SimpMap A C) (g : SimpMap B C) : SimpMap (sumS A B) C where
  f0 := Sum.elim f.f0 g.f0
  f1 := Sum.elim f.f1 g.f1
  f2 := Sum.elim f.f2 g.f2
  comm_d0 x := by cases x <;> simp only [sumS, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, f.comm_d0, g.comm_d0]
  comm_d1 x := by cases x <;> simp only [sumS, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, f.comm_d1, g.comm_d1]
  comm_s0 x := by cases x <;> simp only [sumS, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, f.comm_s0, g.comm_s0]
  comm_d20 x := by cases x <;> simp only [sumS, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, f.comm_d20, g.comm_d20]
  comm_d21 x := by cases x <;> simp only [sumS, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, f.comm_d21, g.comm_d21]
  comm_d22 x := by cases x <;> simp only [sumS, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, f.comm_d22, g.comm_d22]
  comm_s10 x := by cases x <;> simp only [sumS, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, f.comm_s10, g.comm_s10]
  comm_s11 x := by cases x <;> simp only [sumS, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, f.comm_s11, g.comm_s11]

def sInl (A B : SimpSet) : SimpMap A (sumS A B) where
  f0 := Sum.inl
  f1 := Sum.inl
  f2 := Sum.inl
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 _ := rfl
  comm_d22 _ := rfl
  comm_s10 _ := rfl
  comm_s11 _ := rfl

def sInr (A B : SimpSet) : SimpMap B (sumS A B) where
  f0 := Sum.inr
  f1 := Sum.inr
  f2 := Sum.inr
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 _ := rfl
  comm_d22 _ := rfl
  comm_s10 _ := rfl
  comm_s11 _ := rfl

inductive PRel {α β γ : Type} (f : α → β) (g : α → γ) : β ⊕ γ → β ⊕ γ → Prop
  | glue (a : α) : PRel f g (Sum.inl (f a)) (Sum.inr (g a))

def qmap {α β γ α' β' γ' : Type} {f : α → β} {g : α → γ} {f' : α' → β'} {g' : α' → γ'}
    (u : β → β') (v : γ → γ') (w : α → α') (hu : ∀ a, u (f a) = f' (w a)) (hv : ∀ a, v (g a) = g' (w a)) :
    Quot (PRel f g) → Quot (PRel f' g') :=
  Quot.lift (fun s => Quot.mk _ (Sum.map u v s)) (by
    intro s1 s2 h
    cases h with
    | glue a =>
      show Quot.mk _ (Sum.inl (u (f a))) = Quot.mk _ (Sum.inr (v (g a)))
      rw [hu, hv]; exact Quot.sound (PRel.glue _))

theorem qmap_mk {α β γ α' β' γ' : Type} {f : α → β} {g : α → γ} {f' : α' → β'} {g' : α' → γ'}
    (u : β → β') (v : γ → γ') (w : α → α') (hu : ∀ a, u (f a) = f' (w a)) (hv : ∀ a, v (g a) = g' (w a)) (s : β ⊕ γ) :
    qmap u v w hu hv (Quot.mk _ s) = Quot.mk _ (Sum.map u v s) := rfl

def pushS {A B C : SimpSet} (i : SimpMap A B) (j : SimpMap A C) : SimpSet where
  S0 := Quot (PRel i.f0 j.f0)
  S1 := Quot (PRel i.f1 j.f1)
  S2 := Quot (PRel i.f2 j.f2)
  d0 := qmap B.d0 C.d0 A.d0 (fun x => i.comm_d0 x) (fun x => j.comm_d0 x)
  d1 := qmap B.d1 C.d1 A.d1 (fun x => i.comm_d1 x) (fun x => j.comm_d1 x)
  s0 := qmap B.s0 C.s0 A.s0 (fun x => i.comm_s0 x) (fun x => j.comm_s0 x)
  d20 := qmap B.d20 C.d20 A.d20 (fun x => i.comm_d20 x) (fun x => j.comm_d20 x)
  d21 := qmap B.d21 C.d21 A.d21 (fun x => i.comm_d21 x) (fun x => j.comm_d21 x)
  d22 := qmap B.d22 C.d22 A.d22 (fun x => i.comm_d22 x) (fun x => j.comm_d22 x)
  s10 := qmap B.s10 C.s10 A.s10 (fun x => i.comm_s10 x) (fun x => j.comm_s10 x)
  s11 := qmap B.s11 C.s11 A.s11 (fun x => i.comm_s11 x) (fun x => j.comm_s11 x)
  d0_s0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.d0_s0 b)
    | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.d0_s0 c)
  d1_s0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.d1_s0 b)
    | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.d1_s0 c)
  d0_d22_eq_d1_d20 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.d0_d22_eq_d1_d20 b)
    | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.d0_d22_eq_d1_d20 c)
  d1_d21_eq_d1_d22 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.d1_d21_eq_d1_d22 b)
    | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.d1_d21_eq_d1_d22 c)
  d0_d21_eq_d0_d20 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.d0_d21_eq_d0_d20 b)
    | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.d0_d21_eq_d0_d20 c)
  d20_s10 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.d20_s10 b)
    | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.d20_s10 c)
  d21_s10 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.d21_s10 b)
    | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.d21_s10 c)
  d22_s10 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.d22_s10 b)
    | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.d22_s10 c)
  d20_s11 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.d20_s11 b)
    | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.d20_s11 c)
  d21_s11 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.d21_s11 b)
    | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.d21_s11 c)
  d22_s11 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.d22_s11 b)
    | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.d22_s11 c)

def pInl {A B C : SimpSet} (i : SimpMap A B) (j : SimpMap A C) : SimpMap B (pushS i j) where
  f0 x := Quot.mk _ (Sum.inl x)
  f1 x := Quot.mk _ (Sum.inl x)
  f2 x := Quot.mk _ (Sum.inl x)
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 _ := rfl
  comm_d22 _ := rfl
  comm_s10 _ := rfl
  comm_s11 _ := rfl

def pInr {A B C : SimpSet} (i : SimpMap A B) (j : SimpMap A C) : SimpMap C (pushS i j) where
  f0 x := Quot.mk _ (Sum.inr x)
  f1 x := Quot.mk _ (Sum.inr x)
  f2 x := Quot.mk _ (Sum.inr x)
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 _ := rfl
  comm_d22 _ := rfl
  comm_s10 _ := rfl
  comm_s11 _ := rfl

def qdesc {α β γ δ : Type} {f : α → β} {g : α → γ} (u : β → δ) (v : γ → δ) (h : ∀ a, u (f a) = v (g a)) :
    Quot (PRel f g) → δ :=
  Quot.lift (Sum.elim u v) (by intro s1 s2 r; cases r with | glue a => exact h a)

def pDesc {A B C D : SimpSet} {i : SimpMap A B} {j : SimpMap A C} (u : SimpMap B D) (v : SimpMap C D)
    (h0 : ∀ a, u.f0 (i.f0 a) = v.f0 (j.f0 a)) (h1 : ∀ a, u.f1 (i.f1 a) = v.f1 (j.f1 a))
    (h2 : ∀ a, u.f2 (i.f2 a) = v.f2 (j.f2 a)) : SimpMap (pushS i j) D where
  f0 := qdesc u.f0 v.f0 h0
  f1 := qdesc u.f1 v.f1 h1
  f2 := qdesc u.f2 v.f2 h2
  comm_d0 x := by induction x using Quot.ind with | mk s => cases s <;> first | exact u.comm_d0 _ | exact v.comm_d0 _
  comm_d1 x := by induction x using Quot.ind with | mk s => cases s <;> first | exact u.comm_d1 _ | exact v.comm_d1 _
  comm_s0 x := by induction x using Quot.ind with | mk s => cases s <;> first | exact u.comm_s0 _ | exact v.comm_s0 _
  comm_d20 x := by induction x using Quot.ind with | mk s => cases s <;> first | exact u.comm_d20 _ | exact v.comm_d20 _
  comm_d21 x := by induction x using Quot.ind with | mk s => cases s <;> first | exact u.comm_d21 _ | exact v.comm_d21 _
  comm_d22 x := by induction x using Quot.ind with | mk s => cases s <;> first | exact u.comm_d22 _ | exact v.comm_d22 _
  comm_s10 x := by induction x using Quot.ind with | mk s => cases s <;> first | exact u.comm_s10 _ | exact v.comm_s10 _
  comm_s11 x := by induction x using Quot.ind with | mk s => cases s <;> first | exact u.comm_s11 _ | exact v.comm_s11 _

theorem push_ext {A B C D : SimpSet} {i : SimpMap A B} {j : SimpMap A C} (g g' : SimpMap (pushS i j) D)
    (hl : SimpMap.comp g (pInl i j) = SimpMap.comp g' (pInl i j))
    (hr : SimpMap.comp g (pInr i j) = SimpMap.comp g' (pInr i j)) : g = g' := by
  apply SimpMap.ext'
  · intro x; induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun m => SimpMap.f0 m b) hl
    | inr c => exact congrArg (fun m => SimpMap.f0 m c) hr
  · intro x; induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun m => SimpMap.f1 m b) hl
    | inr c => exact congrArg (fun m => SimpMap.f1 m c) hr
  · intro x; induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun m => SimpMap.f2 m b) hl
    | inr c => exact congrArg (fun m => SimpMap.f2 m c) hr

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

/-! Pillar 2: the pre-Segal left adjoint L^pre via levelwise pushouts (lane D220) -/

def idS (A : SimpSet) : SimpMap A A where
  f0 x := x
  f1 x := x
  f2 x := x
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 _ := rfl
  comm_d22 _ := rfl
  comm_s10 _ := rfl
  comm_s11 _ := rfl

def eta0 (X : Tuple2Simp) : SimpMap X.X0 (constSimp (Pi0 X.X0)) where
  f0 x := Quot.mk _ x
  f1 e := Quot.mk _ (X.X0.d0 e)
  f2 t := Quot.mk _ (X.X0.d0 (X.X0.d20 t))
  comm_d0 _ := rfl
  comm_d1 e := (Quot.sound ⟨e, rfl, rfl⟩).symm
  comm_s0 x := by show Quot.mk _ x = Quot.mk _ (X.X0.d0 (X.X0.s0 x)); rw [X.X0.d0_s0]
  comm_d20 _ := rfl
  comm_d21 t := by show Quot.mk _ (X.X0.d0 (X.X0.d20 t)) = Quot.mk _ (X.X0.d0 (X.X0.d21 t)); rw [X.X0.d0_d21_eq_d0_d20]
  comm_d22 t := by
    show Quot.mk _ (X.X0.d0 (X.X0.d20 t)) = Quot.mk _ (X.X0.d0 (X.X0.d22 t))
    rw [X.X0.d0_d22_eq_d1_d20]
    exact (Quot.sound ⟨X.X0.d20 t, rfl, rfl⟩).symm
  comm_s10 e := by show Quot.mk _ (X.X0.d0 e) = Quot.mk _ (X.X0.d0 (X.X0.d20 (X.X0.s10 e))); rw [X.X0.d20_s10]
  comm_s11 e := by
    show Quot.mk _ (X.X0.d0 e) = Quot.mk _ (X.X0.d0 (X.X0.d20 (X.X0.s11 e)))
    rw [X.X0.d20_s11, X.X0.d0_s0]

abbrev ZZ (X : Tuple2Simp) : SimpSet := constSimp (Pi0 X.X0)

def iota2 (X : Tuple2Simp) : SimpMap (sumS X.X0 X.X0) X.X2 :=
  copair (SimpMap.comp X.hs10 X.hs0) (SimpMap.comp X.hs11 X.hs0)

def jj2 (X : Tuple2Simp) : SimpMap (sumS X.X0 X.X0) (sumS (ZZ X) (ZZ X)) :=
  copair (SimpMap.comp (sInl (ZZ X) (ZZ X)) (eta0 X)) (SimpMap.comp (sInr (ZZ X) (ZZ X)) (eta0 X))

abbrev L1 (X : Tuple2Simp) : SimpSet := pushS X.hs0 (eta0 X)
abbrev L2 (X : Tuple2Simp) : SimpSet := pushS (iota2 X) (jj2 X)

def hd0L (X : Tuple2Simp) : SimpMap (L1 X) (ZZ X) :=
  pDesc (SimpMap.comp (eta0 X) X.hd0) (idS (ZZ X))
    (fun a => by show (eta0 X).f0 (X.hd0.f0 (X.hs0.f0 a)) = (eta0 X).f0 a; rw [X.hd0_hs0_0])
    (fun a => by show (eta0 X).f1 (X.hd0.f1 (X.hs0.f1 a)) = (eta0 X).f1 a; rw [X.hd0_hs0_1])
    (fun a => by show (eta0 X).f2 (X.hd0.f2 (X.hs0.f2 a)) = (eta0 X).f2 a; rw [X.hd0_hs0_2])

def hd1L (X : Tuple2Simp) : SimpMap (L1 X) (ZZ X) :=
  pDesc (SimpMap.comp (eta0 X) X.hd1) (idS (ZZ X))
    (fun a => by show (eta0 X).f0 (X.hd1.f0 (X.hs0.f0 a)) = (eta0 X).f0 a; rw [X.hd1_hs0_0])
    (fun a => by show (eta0 X).f1 (X.hd1.f1 (X.hs0.f1 a)) = (eta0 X).f1 a; rw [X.hd1_hs0_1])
    (fun a => by show (eta0 X).f2 (X.hd1.f2 (X.hs0.f2 a)) = (eta0 X).f2 a; rw [X.hd1_hs0_2])

def hs0L (X : Tuple2Simp) : SimpMap (ZZ X) (L1 X) := pInr X.hs0 (eta0 X)

def hd20L (X : Tuple2Simp) : SimpMap (L2 X) (L1 X) :=
  pDesc (SimpMap.comp (pInl X.hs0 (eta0 X)) X.hd20) (copair (pInr X.hs0 (eta0 X)) (pInr X.hs0 (eta0 X)))
    (fun a => by
      cases a with
      | inl y =>
        show Quot.mk _ (Sum.inl (X.hd20.f0 (X.hs10.f0 (X.hs0.f0 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f0 y))
        rw [X.hd20_hs10_0]; exact Quot.sound (PRel.glue y)
      | inr y =>
        show Quot.mk _ (Sum.inl (X.hd20.f0 (X.hs11.f0 (X.hs0.f0 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f0 y))
        rw [X.hd20_hs11_0, X.hd0_hs0_0]; exact Quot.sound (PRel.glue y))
    (fun a => by
      cases a with
      | inl y =>
        show Quot.mk _ (Sum.inl (X.hd20.f1 (X.hs10.f1 (X.hs0.f1 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f1 y))
        rw [X.hd20_hs10_1]; exact Quot.sound (PRel.glue y)
      | inr y =>
        show Quot.mk _ (Sum.inl (X.hd20.f1 (X.hs11.f1 (X.hs0.f1 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f1 y))
        rw [X.hd20_hs11_1, X.hd0_hs0_1]; exact Quot.sound (PRel.glue y))
    (fun a => by
      cases a with
      | inl y =>
        show Quot.mk _ (Sum.inl (X.hd20.f2 (X.hs10.f2 (X.hs0.f2 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f2 y))
        rw [X.hd20_hs10_2]; exact Quot.sound (PRel.glue y)
      | inr y =>
        show Quot.mk _ (Sum.inl (X.hd20.f2 (X.hs11.f2 (X.hs0.f2 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f2 y))
        rw [X.hd20_hs11_2, X.hd0_hs0_2]; exact Quot.sound (PRel.glue y))

def hd21L (X : Tuple2Simp) : SimpMap (L2 X) (L1 X) :=
  pDesc (SimpMap.comp (pInl X.hs0 (eta0 X)) X.hd21) (copair (pInr X.hs0 (eta0 X)) (pInr X.hs0 (eta0 X)))
    (fun a => by
      cases a with
      | inl y =>
        show Quot.mk _ (Sum.inl (X.hd21.f0 (X.hs10.f0 (X.hs0.f0 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f0 y))
        rw [X.hd21_hs10_0]; exact Quot.sound (PRel.glue y)
      | inr y =>
        show Quot.mk _ (Sum.inl (X.hd21.f0 (X.hs11.f0 (X.hs0.f0 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f0 y))
        rw [X.hd21_hs11_0]; exact Quot.sound (PRel.glue y))
    (fun a => by
      cases a with
      | inl y =>
        show Quot.mk _ (Sum.inl (X.hd21.f1 (X.hs10.f1 (X.hs0.f1 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f1 y))
        rw [X.hd21_hs10_1]; exact Quot.sound (PRel.glue y)
      | inr y =>
        show Quot.mk _ (Sum.inl (X.hd21.f1 (X.hs11.f1 (X.hs0.f1 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f1 y))
        rw [X.hd21_hs11_1]; exact Quot.sound (PRel.glue y))
    (fun a => by
      cases a with
      | inl y =>
        show Quot.mk _ (Sum.inl (X.hd21.f2 (X.hs10.f2 (X.hs0.f2 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f2 y))
        rw [X.hd21_hs10_2]; exact Quot.sound (PRel.glue y)
      | inr y =>
        show Quot.mk _ (Sum.inl (X.hd21.f2 (X.hs11.f2 (X.hs0.f2 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f2 y))
        rw [X.hd21_hs11_2]; exact Quot.sound (PRel.glue y))

def hd22L (X : Tuple2Simp) : SimpMap (L2 X) (L1 X) :=
  pDesc (SimpMap.comp (pInl X.hs0 (eta0 X)) X.hd22) (copair (pInr X.hs0 (eta0 X)) (pInr X.hs0 (eta0 X)))
    (fun a => by
      cases a with
      | inl y =>
        show Quot.mk _ (Sum.inl (X.hd22.f0 (X.hs10.f0 (X.hs0.f0 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f0 y))
        rw [X.hd22_hs10_0, X.hd1_hs0_0]; exact Quot.sound (PRel.glue y)
      | inr y =>
        show Quot.mk _ (Sum.inl (X.hd22.f0 (X.hs11.f0 (X.hs0.f0 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f0 y))
        rw [X.hd22_hs11_0]; exact Quot.sound (PRel.glue y))
    (fun a => by
      cases a with
      | inl y =>
        show Quot.mk _ (Sum.inl (X.hd22.f1 (X.hs10.f1 (X.hs0.f1 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f1 y))
        rw [X.hd22_hs10_1, X.hd1_hs0_1]; exact Quot.sound (PRel.glue y)
      | inr y =>
        show Quot.mk _ (Sum.inl (X.hd22.f1 (X.hs11.f1 (X.hs0.f1 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f1 y))
        rw [X.hd22_hs11_1]; exact Quot.sound (PRel.glue y))
    (fun a => by
      cases a with
      | inl y =>
        show Quot.mk _ (Sum.inl (X.hd22.f2 (X.hs10.f2 (X.hs0.f2 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f2 y))
        rw [X.hd22_hs10_2, X.hd1_hs0_2]; exact Quot.sound (PRel.glue y)
      | inr y =>
        show Quot.mk _ (Sum.inl (X.hd22.f2 (X.hs11.f2 (X.hs0.f2 y)))) = Quot.mk _ (Sum.inr ((eta0 X).f2 y))
        rw [X.hd22_hs11_2]; exact Quot.sound (PRel.glue y))

def hs10L (X : Tuple2Simp) : SimpMap (L1 X) (L2 X) :=
  pDesc (SimpMap.comp (pInl (iota2 X) (jj2 X)) X.hs10) (SimpMap.comp (pInr (iota2 X) (jj2 X)) (sInl (ZZ X) (ZZ X)))
    (fun a => Quot.sound (PRel.glue (Sum.inl a)))
    (fun a => Quot.sound (PRel.glue (Sum.inl a)))
    (fun a => Quot.sound (PRel.glue (Sum.inl a)))

def hs11L (X : Tuple2Simp) : SimpMap (L1 X) (L2 X) :=
  pDesc (SimpMap.comp (pInl (iota2 X) (jj2 X)) X.hs11) (SimpMap.comp (pInr (iota2 X) (jj2 X)) (sInr (ZZ X) (ZZ X)))
    (fun a => Quot.sound (PRel.glue (Sum.inr a)))
    (fun a => Quot.sound (PRel.glue (Sum.inr a)))
    (fun a => Quot.sound (PRel.glue (Sum.inr a)))

def Lpre (X : Tuple2Simp) : Tuple2Simp where
  X0 := ZZ X
  X1 := L1 X
  X2 := L2 X
  hd0 := hd0L X
  hd1 := hd1L X
  hs0 := hs0L X
  hd20 := hd20L X
  hd21 := hd21L X
  hd22 := hd22L X
  hs10 := hs10L X
  hs11 := hs11L X
  hd0_hs0_0 _ := rfl
  hd0_hs0_1 _ := rfl
  hd0_hs0_2 _ := rfl
  hd1_hs0_0 _ := rfl
  hd1_hs0_1 _ := rfl
  hd1_hs0_2 _ := rfl
  hd0_hd22_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (eta0 X).f0 (X.hd0_hd22_0 b)
    | inr c => cases c <;> rfl
  hd0_hd22_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (eta0 X).f1 (X.hd0_hd22_1 b)
    | inr c => cases c <;> rfl
  hd0_hd22_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (eta0 X).f2 (X.hd0_hd22_2 b)
    | inr c => cases c <;> rfl
  hd1_hd21_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (eta0 X).f0 (X.hd1_hd21_0 b)
    | inr c => cases c <;> rfl
  hd1_hd21_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (eta0 X).f1 (X.hd1_hd21_1 b)
    | inr c => cases c <;> rfl
  hd1_hd21_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (eta0 X).f2 (X.hd1_hd21_2 b)
    | inr c => cases c <;> rfl
  hd0_hd21_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (eta0 X).f0 (X.hd0_hd21_0 b)
    | inr c => cases c <;> rfl
  hd0_hd21_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (eta0 X).f1 (X.hd0_hd21_1 b)
    | inr c => cases c <;> rfl
  hd0_hd21_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (eta0 X).f2 (X.hd0_hd21_2 b)
    | inr c => cases c <;> rfl
  hd20_hs10_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (X.hd20_hs10_0 b)
    | inr c => rfl
  hd20_hs10_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (X.hd20_hs10_1 b)
    | inr c => rfl
  hd20_hs10_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (X.hd20_hs10_2 b)
    | inr c => rfl
  hd21_hs10_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (X.hd21_hs10_0 b)
    | inr c => rfl
  hd21_hs10_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (X.hd21_hs10_1 b)
    | inr c => rfl
  hd21_hs10_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (X.hd21_hs10_2 b)
    | inr c => rfl
  hd22_hs10_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b =>
      show Quot.mk _ (Sum.inl (X.hd22.f0 (X.hs10.f0 b))) = Quot.mk _ (Sum.inr ((eta0 X).f0 (X.hd1.f0 b)))
      rw [X.hd22_hs10_0]; exact Quot.sound (PRel.glue _)
    | inr c => rfl
  hd22_hs10_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b =>
      show Quot.mk _ (Sum.inl (X.hd22.f1 (X.hs10.f1 b))) = Quot.mk _ (Sum.inr ((eta0 X).f1 (X.hd1.f1 b)))
      rw [X.hd22_hs10_1]; exact Quot.sound (PRel.glue _)
    | inr c => rfl
  hd22_hs10_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b =>
      show Quot.mk _ (Sum.inl (X.hd22.f2 (X.hs10.f2 b))) = Quot.mk _ (Sum.inr ((eta0 X).f2 (X.hd1.f2 b)))
      rw [X.hd22_hs10_2]; exact Quot.sound (PRel.glue _)
    | inr c => rfl
  hd20_hs11_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b =>
      show Quot.mk _ (Sum.inl (X.hd20.f0 (X.hs11.f0 b))) = Quot.mk _ (Sum.inr ((eta0 X).f0 (X.hd0.f0 b)))
      rw [X.hd20_hs11_0]; exact Quot.sound (PRel.glue _)
    | inr c => rfl
  hd20_hs11_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b =>
      show Quot.mk _ (Sum.inl (X.hd20.f1 (X.hs11.f1 b))) = Quot.mk _ (Sum.inr ((eta0 X).f1 (X.hd0.f1 b)))
      rw [X.hd20_hs11_1]; exact Quot.sound (PRel.glue _)
    | inr c => rfl
  hd20_hs11_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b =>
      show Quot.mk _ (Sum.inl (X.hd20.f2 (X.hs11.f2 b))) = Quot.mk _ (Sum.inr ((eta0 X).f2 (X.hd0.f2 b)))
      rw [X.hd20_hs11_2]; exact Quot.sound (PRel.glue _)
    | inr c => rfl
  hd21_hs11_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (X.hd21_hs11_0 b)
    | inr c => rfl
  hd21_hs11_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (X.hd21_hs11_1 b)
    | inr c => rfl
  hd21_hs11_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (X.hd21_hs11_2 b)
    | inr c => rfl
  hd22_hs11_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (X.hd22_hs11_0 b)
    | inr c => rfl
  hd22_hs11_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (X.hd22_hs11_1 b)
    | inr c => rfl
  hd22_hs11_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (X.hd22_hs11_2 b)
    | inr c => rfl

def etaL (X : Tuple2Simp) : Tuple2Map X (Lpre X) where
  m0 := eta0 X
  m1 := pInl X.hs0 (eta0 X)
  m2 := pInl (iota2 X) (jj2 X)
  comm_hd0_0 _ := rfl
  comm_hd0_1 _ := rfl
  comm_hd0_2 _ := rfl
  comm_hd1_0 _ := rfl
  comm_hd1_1 _ := rfl
  comm_hd1_2 _ := rfl
  comm_hs0_0 x := (Quot.sound (PRel.glue x)).symm
  comm_hs0_1 x := (Quot.sound (PRel.glue x)).symm
  comm_hs0_2 x := (Quot.sound (PRel.glue x)).symm
  comm_hd20_0 _ := rfl
  comm_hd20_1 _ := rfl
  comm_hd20_2 _ := rfl
  comm_hd21_0 _ := rfl
  comm_hd21_1 _ := rfl
  comm_hd21_2 _ := rfl
  comm_hd22_0 _ := rfl
  comm_hd22_1 _ := rfl
  comm_hd22_2 _ := rfl
  comm_hs10_0 _ := rfl
  comm_hs10_1 _ := rfl
  comm_hs10_2 _ := rfl
  comm_hs11_0 _ := rfl
  comm_hs11_1 _ := rfl
  comm_hs11_2 _ := rfl

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

def fromConst (B : SimpSet) (hB : IsConstSimp B) (T : Type) (φ : T → B.S0) : SimpMap (constSimp T) B where
  f0 := φ
  f1 c := B.s0 (φ c)
  f2 c := B.s10 (B.s0 (φ c))
  comm_d0 c := B.d0_s0 _
  comm_d1 c := B.d1_s0 _
  comm_s0 _ := rfl
  comm_d20 c := B.d20_s10 _
  comm_d21 c := B.d21_s10 _
  comm_d22 c := by show B.d22 (B.s10 (B.s0 (φ c))) = B.s0 (φ c); rw [B.d22_s10, B.d1_s0]
  comm_s10 _ := rfl
  comm_s11 c := const_s11_s0 B hB (φ c)

theorem fromConst_unique (B : SimpSet) (T : Type) (g : SimpMap (constSimp T) B) :
    (∀ c : T, g.f1 c = B.s0 (g.f0 c)) ∧ (∀ c : T, g.f2 c = B.s10 (B.s0 (g.f0 c))) := by
  have h1 : ∀ c : T, g.f1 c = B.s0 (g.f0 c) := fun c => (g.comm_s0 c).symm
  refine ⟨h1, fun c => ?_⟩
  have e : g.f2 c = B.s10 (g.f1 c) := (g.comm_s10 c).symm
  rw [e, h1]

section univ
variable (X Y : Tuple2Simp) (hY : IsFold2 Y) (f : Tuple2Map X Y)

def g00 : Pi0 X.X0 → Y.X0.S0 :=
  Quot.lift f.m0.f0 (by
    intro x y ⟨e, h1, h2⟩
    subst h1; subst h2
    rw [← f.m0.comm_d1, ← f.m0.comm_d0, ← hY.1 (f.m0.f1 e), Y.X0.d1_s0, Y.X0.d0_s0])

def gL0 : SimpMap (ZZ X) Y.X0 := fromConst Y.X0 hY _ (g00 X Y hY f)

theorem fac0_0 (a : X.X0.S0) : (gL0 X Y hY f).f0 ((eta0 X).f0 a) = f.m0.f0 a := rfl
theorem fac0_1 (a : X.X0.S1) : (gL0 X Y hY f).f1 ((eta0 X).f1 a) = f.m0.f1 a := by
  show Y.X0.s0 (f.m0.f0 (X.X0.d0 a)) = f.m0.f1 a
  rw [← f.m0.comm_d0]; exact hY.1 _
theorem fac0_2 (a : X.X0.S2) : (gL0 X Y hY f).f2 ((eta0 X).f2 a) = f.m0.f2 a := by
  show Y.X0.s10 (Y.X0.s0 (f.m0.f0 (X.X0.d0 (X.X0.d20 a)))) = f.m0.f2 a
  rw [← f.m0.comm_d0, ← f.m0.comm_d20]; exact hY.2 _

def gL1 : SimpMap (L1 X) Y.X1 :=
  pDesc f.m1 (SimpMap.comp Y.hs0 (gL0 X Y hY f))
    (fun a => by show f.m1.f0 (X.hs0.f0 a) = Y.hs0.f0 ((gL0 X Y hY f).f0 ((eta0 X).f0 a)); rw [fac0_0]; exact (f.comm_hs0_0 a).symm)
    (fun a => by show f.m1.f1 (X.hs0.f1 a) = Y.hs0.f1 ((gL0 X Y hY f).f1 ((eta0 X).f1 a)); rw [fac0_1]; exact (f.comm_hs0_1 a).symm)
    (fun a => by show f.m1.f2 (X.hs0.f2 a) = Y.hs0.f2 ((gL0 X Y hY f).f2 ((eta0 X).f2 a)); rw [fac0_2]; exact (f.comm_hs0_2 a).symm)

def gL2 : SimpMap (L2 X) Y.X2 :=
  pDesc f.m2 (copair (SimpMap.comp Y.hs10 (SimpMap.comp Y.hs0 (gL0 X Y hY f))) (SimpMap.comp Y.hs11 (SimpMap.comp Y.hs0 (gL0 X Y hY f))))
    (fun a => by
      cases a with
      | inl y =>
        show f.m2.f0 (X.hs10.f0 (X.hs0.f0 y)) = Y.hs10.f0 (Y.hs0.f0 ((gL0 X Y hY f).f0 ((eta0 X).f0 y)))
        rw [fac0_0, f.comm_hs0_0, f.comm_hs10_0]
      | inr y =>
        show f.m2.f0 (X.hs11.f0 (X.hs0.f0 y)) = Y.hs11.f0 (Y.hs0.f0 ((gL0 X Y hY f).f0 ((eta0 X).f0 y)))
        rw [fac0_0, f.comm_hs0_0, f.comm_hs11_0])
    (fun a => by
      cases a with
      | inl y =>
        show f.m2.f1 (X.hs10.f1 (X.hs0.f1 y)) = Y.hs10.f1 (Y.hs0.f1 ((gL0 X Y hY f).f1 ((eta0 X).f1 y)))
        rw [fac0_1, f.comm_hs0_1, f.comm_hs10_1]
      | inr y =>
        show f.m2.f1 (X.hs11.f1 (X.hs0.f1 y)) = Y.hs11.f1 (Y.hs0.f1 ((gL0 X Y hY f).f1 ((eta0 X).f1 y)))
        rw [fac0_1, f.comm_hs0_1, f.comm_hs11_1])
    (fun a => by
      cases a with
      | inl y =>
        show f.m2.f2 (X.hs10.f2 (X.hs0.f2 y)) = Y.hs10.f2 (Y.hs0.f2 ((gL0 X Y hY f).f2 ((eta0 X).f2 y)))
        rw [fac0_2, f.comm_hs0_2, f.comm_hs10_2]
      | inr y =>
        show f.m2.f2 (X.hs11.f2 (X.hs0.f2 y)) = Y.hs11.f2 (Y.hs0.f2 ((gL0 X Y hY f).f2 ((eta0 X).f2 y)))
        rw [fac0_2, f.comm_hs0_2, f.comm_hs11_2])

def gL : Tuple2Map (Lpre X) Y where
  m0 := gL0 X Y hY f
  m1 := gL1 X Y hY f
  m2 := gL2 X Y hY f
  comm_hd0_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl e => show Y.hd0.f0 (f.m1.f0 e) = (gL0 X Y hY f).f0 ((eta0 X).f0 (X.hd0.f0 e)); rw [fac0_0]; exact f.comm_hd0_0 e
    | inr z => exact Y.hd0_hs0_0 _
  comm_hd0_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl e => show Y.hd0.f1 (f.m1.f1 e) = (gL0 X Y hY f).f1 ((eta0 X).f1 (X.hd0.f1 e)); rw [fac0_1]; exact f.comm_hd0_1 e
    | inr z => exact Y.hd0_hs0_1 _
  comm_hd0_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl e => show Y.hd0.f2 (f.m1.f2 e) = (gL0 X Y hY f).f2 ((eta0 X).f2 (X.hd0.f2 e)); rw [fac0_2]; exact f.comm_hd0_2 e
    | inr z => exact Y.hd0_hs0_2 _
  comm_hd1_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl e => show Y.hd1.f0 (f.m1.f0 e) = (gL0 X Y hY f).f0 ((eta0 X).f0 (X.hd1.f0 e)); rw [fac0_0]; exact f.comm_hd1_0 e
    | inr z => exact Y.hd1_hs0_0 _
  comm_hd1_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl e => show Y.hd1.f1 (f.m1.f1 e) = (gL0 X Y hY f).f1 ((eta0 X).f1 (X.hd1.f1 e)); rw [fac0_1]; exact f.comm_hd1_1 e
    | inr z => exact Y.hd1_hs0_1 _
  comm_hd1_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl e => show Y.hd1.f2 (f.m1.f2 e) = (gL0 X Y hY f).f2 ((eta0 X).f2 (X.hd1.f2 e)); rw [fac0_2]; exact f.comm_hd1_2 e
    | inr z => exact Y.hd1_hs0_2 _
  comm_hs0_0 _ := rfl
  comm_hs0_1 _ := rfl
  comm_hs0_2 _ := rfl
  comm_hd20_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl t => exact f.comm_hd20_0 t
    | inr c =>
      cases c with
      | inl z => show Y.hd20.f0 (Y.hs10.f0 (Y.hs0.f0 _)) = Y.hs0.f0 _; rw [Y.hd20_hs10_0]
      | inr z => show Y.hd20.f0 (Y.hs11.f0 (Y.hs0.f0 _)) = Y.hs0.f0 _; rw [Y.hd20_hs11_0, Y.hd0_hs0_0]
  comm_hd20_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl t => exact f.comm_hd20_1 t
    | inr c =>
      cases c with
      | inl z => show Y.hd20.f1 (Y.hs10.f1 (Y.hs0.f1 _)) = Y.hs0.f1 _; rw [Y.hd20_hs10_1]
      | inr z => show Y.hd20.f1 (Y.hs11.f1 (Y.hs0.f1 _)) = Y.hs0.f1 _; rw [Y.hd20_hs11_1, Y.hd0_hs0_1]
  comm_hd20_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl t => exact f.comm_hd20_2 t
    | inr c =>
      cases c with
      | inl z => show Y.hd20.f2 (Y.hs10.f2 (Y.hs0.f2 _)) = Y.hs0.f2 _; rw [Y.hd20_hs10_2]
      | inr z => show Y.hd20.f2 (Y.hs11.f2 (Y.hs0.f2 _)) = Y.hs0.f2 _; rw [Y.hd20_hs11_2, Y.hd0_hs0_2]
  comm_hd21_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl t => exact f.comm_hd21_0 t
    | inr c =>
      cases c with
      | inl z => show Y.hd21.f0 (Y.hs10.f0 (Y.hs0.f0 _)) = Y.hs0.f0 _; rw [Y.hd21_hs10_0]
      | inr z => show Y.hd21.f0 (Y.hs11.f0 (Y.hs0.f0 _)) = Y.hs0.f0 _; rw [Y.hd21_hs11_0]
  comm_hd21_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl t => exact f.comm_hd21_1 t
    | inr c =>
      cases c with
      | inl z => show Y.hd21.f1 (Y.hs10.f1 (Y.hs0.f1 _)) = Y.hs0.f1 _; rw [Y.hd21_hs10_1]
      | inr z => show Y.hd21.f1 (Y.hs11.f1 (Y.hs0.f1 _)) = Y.hs0.f1 _; rw [Y.hd21_hs11_1]
  comm_hd21_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl t => exact f.comm_hd21_2 t
    | inr c =>
      cases c with
      | inl z => show Y.hd21.f2 (Y.hs10.f2 (Y.hs0.f2 _)) = Y.hs0.f2 _; rw [Y.hd21_hs10_2]
      | inr z => show Y.hd21.f2 (Y.hs11.f2 (Y.hs0.f2 _)) = Y.hs0.f2 _; rw [Y.hd21_hs11_2]
  comm_hd22_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl t => exact f.comm_hd22_0 t
    | inr c =>
      cases c with
      | inl z => show Y.hd22.f0 (Y.hs10.f0 (Y.hs0.f0 _)) = Y.hs0.f0 _; rw [Y.hd22_hs10_0, Y.hd1_hs0_0]
      | inr z => show Y.hd22.f0 (Y.hs11.f0 (Y.hs0.f0 _)) = Y.hs0.f0 _; rw [Y.hd22_hs11_0]
  comm_hd22_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl t => exact f.comm_hd22_1 t
    | inr c =>
      cases c with
      | inl z => show Y.hd22.f1 (Y.hs10.f1 (Y.hs0.f1 _)) = Y.hs0.f1 _; rw [Y.hd22_hs10_1, Y.hd1_hs0_1]
      | inr z => show Y.hd22.f1 (Y.hs11.f1 (Y.hs0.f1 _)) = Y.hs0.f1 _; rw [Y.hd22_hs11_1]
  comm_hd22_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl t => exact f.comm_hd22_2 t
    | inr c =>
      cases c with
      | inl z => show Y.hd22.f2 (Y.hs10.f2 (Y.hs0.f2 _)) = Y.hs0.f2 _; rw [Y.hd22_hs10_2, Y.hd1_hs0_2]
      | inr z => show Y.hd22.f2 (Y.hs11.f2 (Y.hs0.f2 _)) = Y.hs0.f2 _; rw [Y.hd22_hs11_2]
  comm_hs10_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl e => exact f.comm_hs10_0 e
    | inr z => rfl
  comm_hs10_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl e => exact f.comm_hs10_1 e
    | inr z => rfl
  comm_hs10_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl e => exact f.comm_hs10_2 e
    | inr z => rfl
  comm_hs11_0 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl e => exact f.comm_hs11_0 e
    | inr z => rfl
  comm_hs11_1 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl e => exact f.comm_hs11_1 e
    | inr z => rfl
  comm_hs11_2 x := by
    induction x using Quot.ind with | mk s =>
    cases s with
    | inl e => exact f.comm_hs11_2 e
    | inr z => rfl

theorem gL_fac : Tuple2Map.comp (gL X Y hY f) (etaL X) = f :=
  Tuple2Map.ext' (SimpMap.ext' (fac0_0 X Y hY f) (fac0_1 X Y hY f) (fac0_2 X Y hY f))
    (SimpMap.ext' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (SimpMap.ext' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))

theorem gL_unique (g' : Tuple2Map (Lpre X) Y) (h : Tuple2Map.comp g' (etaL X) = f) : g' = gL X Y hY f := by
  have h00 : ∀ z, g'.m0.f0 z = (gL X Y hY f).m0.f0 z := by
    intro z; induction z using Quot.ind with | mk x =>
    exact congrArg (fun F => F.m0.f0 x) h
  have hm0 : g'.m0 = (gL X Y hY f).m0 := by
    obtain ⟨a1, a2⟩ := fromConst_unique _ _ g'.m0
    obtain ⟨b1, b2⟩ := fromConst_unique _ _ (gL X Y hY f).m0
    exact SimpMap.ext' h00 (fun c => (a1 c).trans ((congrArg Y.X0.s0 (h00 c)).trans (b1 c).symm))
      (fun c => (a2 c).trans ((congrArg (fun z => Y.X0.s10 (Y.X0.s0 z)) (h00 c)).trans (b2 c).symm))
  have hm1 : g'.m1 = (gL X Y hY f).m1 := by
    apply SimpMap.ext'
    · intro x; induction x using Quot.ind with | mk s =>
      cases s with
      | inl e => exact congrArg (fun F => F.m1.f0 e) h
      | inr z =>
        exact (g'.comm_hs0_0 z).symm.trans ((congrArg (fun F => Y.hs0.f0 (SimpMap.f0 F z)) hm0).trans ((gL X Y hY f).comm_hs0_0 z))
    · intro x; induction x using Quot.ind with | mk s =>
      cases s with
      | inl e => exact congrArg (fun F => F.m1.f1 e) h
      | inr z =>
        exact (g'.comm_hs0_1 z).symm.trans ((congrArg (fun F => Y.hs0.f1 (SimpMap.f1 F z)) hm0).trans ((gL X Y hY f).comm_hs0_1 z))
    · intro x; induction x using Quot.ind with | mk s =>
      cases s with
      | inl e => exact congrArg (fun F => F.m1.f2 e) h
      | inr z =>
        exact (g'.comm_hs0_2 z).symm.trans ((congrArg (fun F => Y.hs0.f2 (SimpMap.f2 F z)) hm0).trans ((gL X Y hY f).comm_hs0_2 z))
  have hm2 : g'.m2 = (gL X Y hY f).m2 := by
    apply SimpMap.ext'
    · intro x; induction x using Quot.ind with | mk s =>
      cases s with
      | inl e => exact congrArg (fun F => F.m2.f0 e) h
      | inr c =>
        cases c with
        | inl z =>
          exact (g'.comm_hs10_0 ((Lpre X).hs0.f0 z)).symm.trans ((congrArg (fun F => Y.hs10.f0 (SimpMap.f0 F ((Lpre X).hs0.f0 z))) hm1).trans ((gL X Y hY f).comm_hs10_0 ((Lpre X).hs0.f0 z)))
        | inr z =>
          exact (g'.comm_hs11_0 ((Lpre X).hs0.f0 z)).symm.trans ((congrArg (fun F => Y.hs11.f0 (SimpMap.f0 F ((Lpre X).hs0.f0 z))) hm1).trans ((gL X Y hY f).comm_hs11_0 ((Lpre X).hs0.f0 z)))
    · intro x; induction x using Quot.ind with | mk s =>
      cases s with
      | inl e => exact congrArg (fun F => F.m2.f1 e) h
      | inr c =>
        cases c with
        | inl z =>
          exact (g'.comm_hs10_1 ((Lpre X).hs0.f1 z)).symm.trans ((congrArg (fun F => Y.hs10.f1 (SimpMap.f1 F ((Lpre X).hs0.f1 z))) hm1).trans ((gL X Y hY f).comm_hs10_1 ((Lpre X).hs0.f1 z)))
        | inr z =>
          exact (g'.comm_hs11_1 ((Lpre X).hs0.f1 z)).symm.trans ((congrArg (fun F => Y.hs11.f1 (SimpMap.f1 F ((Lpre X).hs0.f1 z))) hm1).trans ((gL X Y hY f).comm_hs11_1 ((Lpre X).hs0.f1 z)))
    · intro x; induction x using Quot.ind with | mk s =>
      cases s with
      | inl e => exact congrArg (fun F => F.m2.f2 e) h
      | inr c =>
        cases c with
        | inl z =>
          exact (g'.comm_hs10_2 ((Lpre X).hs0.f2 z)).symm.trans ((congrArg (fun F => Y.hs10.f2 (SimpMap.f2 F ((Lpre X).hs0.f2 z))) hm1).trans ((gL X Y hY f).comm_hs10_2 ((Lpre X).hs0.f2 z)))
        | inr z =>
          exact (g'.comm_hs11_2 ((Lpre X).hs0.f2 z)).symm.trans ((congrArg (fun F => Y.hs11.f2 (SimpMap.f2 F ((Lpre X).hs0.f2 z))) hm1).trans ((gL X Y hY f).comm_hs11_2 ((Lpre X).hs0.f2 z)))
  exact Tuple2Map.ext' hm0 hm1 hm2

end univ

theorem Lpre_fold (X : Tuple2Simp) : IsFold2 (Lpre X) := ⟨fun _ => rfl, fun _ => rfl⟩

theorem Lpre_univ (X Y : Tuple2Simp) (hY : IsFold2 Y) (f : Tuple2Map X Y) :
    ∃ g : Tuple2Map (Lpre X) Y,
      Tuple2Map.comp g (etaL X) = f ∧
      ∀ g' : Tuple2Map (Lpre X) Y, Tuple2Map.comp g' (etaL X) = f → g' = g :=
  ⟨gL X Y hY f, gL_fac X Y hY f, gL_unique X Y hY f⟩

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

/-! Pillar 3: facts about counterExX (lane D220) -/

theorem ce_segX0 : IsSegalSimp ceX0 := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)
  · intro ⟨⟨a, b⟩, h⟩
    exact ⟨⟨(a, b), h⟩, rfl⟩

theorem ce_segX1 : IsSegalSimp ceX1 := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)
  · intro ⟨⟨a, b⟩, h⟩
    exact ⟨⟨(a, b), h⟩, rfl⟩

theorem ce_segX2 : IsSegalSimp ceX2 := by
  constructor
  · intro x y h
    have h1 := congrArg (fun p => p.1.1.1) h
    have h2 := congrArg (fun p => p.1.2.1) h
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (congrArg (fun p => p.1) h1) (congrArg (fun p => p.1) h2)
    · apply Subtype.ext
      exact Prod.ext (congrArg (fun p => p.2) h1) (congrArg (fun p => p.2) h2)
  · intro ⟨⟨a, b⟩, h⟩
    have h1 : a.1.1.vtgt = b.1.1.vsrc := congrArg (fun p => p.1.1) h
    have h2 : a.1.2.vtgt = b.1.2.vsrc := congrArg (fun p => p.1.2) h
    refine ⟨⟨(⟨(a.1.1, b.1.1), h1⟩, ⟨(a.1.2, b.1.2), h2⟩), ?_⟩, ?_⟩
    · apply Subtype.ext
      exact Prod.ext a.2 b.2
    · rfl

theorem ce_tuple_segal : IsTuple2Segal counterExX := by
  refine ⟨ce_segX0, ce_segX1, ce_segX2, ?_, ?_, ?_⟩
  · constructor
    · intro x y h
      apply Subtype.ext
      exact Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)
    · intro ⟨⟨a, b⟩, h⟩
      exact ⟨⟨(a, b), h⟩, rfl⟩
  · constructor
    · intro x y h
      apply Subtype.ext
      exact Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)
    · intro ⟨⟨a, b⟩, h⟩
      exact ⟨⟨(a, b), h⟩, rfl⟩
  · constructor
    · intro x y h
      apply Subtype.ext
      exact Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)
    · intro ⟨⟨a, b⟩, h⟩
      exact ⟨⟨(a, b), h⟩, rfl⟩

theorem ce_not_fold : ¬ IsFold2 counterExX := by
  intro h
  have := h.1 CeVEdge.v12
  cases this

/-- component invariant on π0 of ceX0 -/
def ceComp : Fin 4 → Nat := fun i => if i.val = 2 then 1 else i.val

def ceCompQ : Pi0 counterExX.X0 → Nat :=
  Quot.lift ceComp (by
    intro x y ⟨e, h1, h2⟩
    subst h1; subst h2
    cases e with
    | id i => rfl
    | v12 => rfl)

/-- nondegenerate horizontal edges are detected on L1 -/
def ceNd : CeHEdge → Nat
  | .id _ => 0
  | .f01 => 1
  | .g23 => 2

def ceNdQ : (L1 counterExX).S0 → Nat :=
  qdesc ceNd (fun _ => 0) (fun _ => rfl)

theorem ce_L_not_segal : ¬ IsTuple2Segal (Lpre counterExX) := by
  intro h
  have hc : (Lpre counterExX).hd0.f0 (Quot.mk _ (Sum.inl CeHEdge.f01)) =
      (Lpre counterExX).hd1.f0 (Quot.mk _ (Sum.inl CeHEdge.g23)) := by
    show (Quot.mk _ (⟨1, by decide⟩ : Fin 4) : Pi0 ceX0) = Quot.mk _ (⟨2, by decide⟩ : Fin 4)
    exact Quot.sound ⟨CeVEdge.v12, rfl, rfl⟩
  obtain ⟨t, ht⟩ := h.2.2.2.1.2 ⟨(Quot.mk _ (Sum.inl CeHEdge.f01), Quot.mk _ (Sum.inl CeHEdge.g23)), hc⟩
  have e1 := congrArg (fun p => ceNdQ p.1.1) ht
  have e2 := congrArg (fun p => ceNdQ p.1.2) ht
  simp only at e1 e2
  revert e1 e2
  induction t using Quot.ind with | mk s =>
  cases s with
  | inl x =>
    rcases x with ⟨⟨a, b⟩, hab⟩
    intro e1 e2
    have e1' : ceNd a = 1 := e1
    have e2' : ceNd b = 2 := e2
    cases a <;> cases b <;> simp only [ceNd] at e1' e2' <;> first | omega | exact absurd (congrArg Fin.val hab) (by decide)
  | inr c =>
    intro e1 _
    cases c <;> (have e1' : (0 : Nat) = 1 := e1; omega)

theorem ce_no_edge : ¬ ∃ e : (Lpre counterExX).X1.S0,
    (Lpre counterExX).hd1.f0 e = (etaL counterExX).m0.f0 (⟨0, by decide⟩ : Fin 4) ∧
    (Lpre counterExX).hd0.f0 e = (etaL counterExX).m0.f0 (⟨3, by decide⟩ : Fin 4) := by
  intro ⟨e, h1, h2⟩
  have k1 := congrArg ceCompQ h1
  have k2 := congrArg ceCompQ h2
  revert k1 k2
  induction e using Quot.ind with | mk s =>
  cases s with
  | inl x =>
    intro k1 k2
    cases x with
    | id i =>
      have : ceComp i = 0 := k1
      have : ceComp i = 3 := k2
      omega
    | f01 => cases k2
    | g23 => cases k1
  | inr z =>
    intro k1 k2
    have a : ceCompQ z = 0 := k1
    have b : ceCompQ z = 3 := k2
    omega

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

theorem L1_const (X : Tuple2Simp)
    (h1 : ∀ e : X.X1.S1, X.X1.s0 (X.X1.d0 e) = e ∨ ∃ y, e = X.hs0.f1 y)
    (h2 : ∀ t : X.X1.S2, X.X1.s10 (X.X1.s0 (X.X1.d0 (X.X1.d20 t))) = t ∨ ∃ y, t = X.hs0.f2 y) :
    IsConstSimp (L1 X) := by
  constructor
  · intro e
    induction e using Quot.ind with | mk s =>
    cases s with
    | inl e =>
      rcases h1 e with h | ⟨y, rfl⟩
      · exact congrArg (fun z => Quot.mk _ (Sum.inl z)) h
      · show Quot.mk _ (Sum.inl (X.X1.s0 (X.X1.d0 (X.hs0.f1 y)))) = Quot.mk _ (Sum.inl (X.hs0.f1 y))
        rw [X.hs0.comm_d0, X.hs0.comm_s0]
        refine (Quot.sound (PRel.glue _)).trans (Eq.trans ?_ (Quot.sound (PRel.glue y)).symm)
        show Quot.mk _ (Sum.inr (Quot.mk _ (X.X0.d0 (X.X0.s0 (X.X0.d0 y))))) = Quot.mk _ (Sum.inr (Quot.mk _ (X.X0.d0 y)))
        rw [X.X0.d0_s0]
    | inr z => rfl
  · intro t
    induction t using Quot.ind with | mk s =>
    cases s with
    | inl t =>
      rcases h2 t with h | ⟨y, rfl⟩
      · exact congrArg (fun z => Quot.mk _ (Sum.inl z)) h
      · show Quot.mk _ (Sum.inl (X.X1.s10 (X.X1.s0 (X.X1.d0 (X.X1.d20 (X.hs0.f2 y)))))) = Quot.mk _ (Sum.inl (X.hs0.f2 y))
        rw [X.hs0.comm_d20, X.hs0.comm_d0, X.hs0.comm_s0, X.hs0.comm_s10]
        refine (Quot.sound (PRel.glue _)).trans (Eq.trans ?_ (Quot.sound (PRel.glue y)).symm)
        show Quot.mk _ (Sum.inr (Quot.mk _ (X.X0.d0 (X.X0.d20 (X.X0.s10 (X.X0.s0 (X.X0.d0 (X.X0.d20 y)))))))) =
          Quot.mk _ (Sum.inr (Quot.mk _ (X.X0.d0 (X.X0.d20 y))))
        rw [X.X0.d20_s10, X.X0.d0_s0]
    | inr z => rfl

theorem L2_const (X : Tuple2Simp)
    (h1 : ∀ e : X.X2.S1, X.X2.s0 (X.X2.d0 e) = e ∨ (∃ y, e = X.hs10.f1 (X.hs0.f1 y)) ∨ (∃ y, e = X.hs11.f1 (X.hs0.f1 y)))
    (h2 : ∀ t : X.X2.S2, X.X2.s10 (X.X2.s0 (X.X2.d0 (X.X2.d20 t))) = t ∨ (∃ y, t = X.hs10.f2 (X.hs0.f2 y)) ∨
      (∃ y, t = X.hs11.f2 (X.hs0.f2 y))) :
    IsConstSimp (L2 X) := by
  constructor
  · intro e
    induction e using Quot.ind with | mk s =>
    cases s with
    | inl e =>
      rcases h1 e with h | ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact congrArg (fun z => Quot.mk _ (Sum.inl z)) h
      · show Quot.mk _ (Sum.inl (X.X2.s0 (X.X2.d0 (X.hs10.f1 (X.hs0.f1 y))))) = Quot.mk _ (Sum.inl (X.hs10.f1 (X.hs0.f1 y)))
        rw [X.hs10.comm_d0, X.hs0.comm_d0, X.hs10.comm_s0, X.hs0.comm_s0]
        refine (Quot.sound (PRel.glue (Sum.inl _))).trans (Eq.trans ?_ (Quot.sound (PRel.glue (Sum.inl y))).symm)
        show Quot.mk _ (Sum.inr (Sum.inl (Quot.mk _ (X.X0.d0 (X.X0.s0 (X.X0.d0 y)))))) =
          Quot.mk _ (Sum.inr (Sum.inl (Quot.mk _ (X.X0.d0 y))))
        rw [X.X0.d0_s0]
      · show Quot.mk _ (Sum.inl (X.X2.s0 (X.X2.d0 (X.hs11.f1 (X.hs0.f1 y))))) = Quot.mk _ (Sum.inl (X.hs11.f1 (X.hs0.f1 y)))
        rw [X.hs11.comm_d0, X.hs0.comm_d0, X.hs11.comm_s0, X.hs0.comm_s0]
        refine (Quot.sound (PRel.glue (Sum.inr _))).trans (Eq.trans ?_ (Quot.sound (PRel.glue (Sum.inr y))).symm)
        show Quot.mk _ (Sum.inr (Sum.inr (Quot.mk _ (X.X0.d0 (X.X0.s0 (X.X0.d0 y)))))) =
          Quot.mk _ (Sum.inr (Sum.inr (Quot.mk _ (X.X0.d0 y))))
        rw [X.X0.d0_s0]
    | inr z => cases z <;> rfl
  · intro t
    induction t using Quot.ind with | mk s =>
    cases s with
    | inl t =>
      rcases h2 t with h | ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact congrArg (fun z => Quot.mk _ (Sum.inl z)) h
      · show Quot.mk _ (Sum.inl (X.X2.s10 (X.X2.s0 (X.X2.d0 (X.X2.d20 (X.hs10.f2 (X.hs0.f2 y))))))) =
          Quot.mk _ (Sum.inl (X.hs10.f2 (X.hs0.f2 y)))
        rw [X.hs10.comm_d20, X.hs0.comm_d20, X.hs10.comm_d0, X.hs0.comm_d0, X.hs10.comm_s0, X.hs0.comm_s0,
          X.hs10.comm_s10, X.hs0.comm_s10]
        refine (Quot.sound (PRel.glue (Sum.inl _))).trans (Eq.trans ?_ (Quot.sound (PRel.glue (Sum.inl y))).symm)
        show Quot.mk _ (Sum.inr (Sum.inl (Quot.mk _ (X.X0.d0 (X.X0.d20 (X.X0.s10 (X.X0.s0 (X.X0.d0 (X.X0.d20 y))))))))) =
          Quot.mk _ (Sum.inr (Sum.inl (Quot.mk _ (X.X0.d0 (X.X0.d20 y)))))
        rw [X.X0.d20_s10, X.X0.d0_s0]
      · show Quot.mk _ (Sum.inl (X.X2.s10 (X.X2.s0 (X.X2.d0 (X.X2.d20 (X.hs11.f2 (X.hs0.f2 y))))))) =
          Quot.mk _ (Sum.inl (X.hs11.f2 (X.hs0.f2 y)))
        rw [X.hs11.comm_d20, X.hs0.comm_d20, X.hs11.comm_d0, X.hs0.comm_d0, X.hs11.comm_s0, X.hs0.comm_s0,
          X.hs11.comm_s10, X.hs0.comm_s10]
        refine (Quot.sound (PRel.glue (Sum.inr _))).trans (Eq.trans ?_ (Quot.sound (PRel.glue (Sum.inr y))).symm)
        show Quot.mk _ (Sum.inr (Sum.inr (Quot.mk _ (X.X0.d0 (X.X0.d20 (X.X0.s10 (X.X0.s0 (X.X0.d0 (X.X0.d20 y))))))))) =
          Quot.mk _ (Sum.inr (Sum.inr (Quot.mk _ (X.X0.d0 (X.X0.d20 y)))))
        rw [X.X0.d20_s10, X.X0.d0_s0]
    | inr z => cases z <;> rfl

theorem ce_h11 : ∀ e : counterExX.X1.S1, counterExX.X1.s0 (counterExX.X1.d0 e) = e ∨ ∃ y, e = counterExX.hs0.f1 y := by
  intro e
  cases e with
  | hdeg e => exact Or.inr ⟨e, rfl⟩
  | f01 => exact Or.inl rfl
  | g23 => exact Or.inl rfl

theorem ce_h12 : ∀ t : counterExX.X1.S2,
    counterExX.X1.s10 (counterExX.X1.s0 (counterExX.X1.d0 (counterExX.X1.d20 t))) = t ∨ ∃ y, t = counterExX.hs0.f2 y := by
  intro ⟨⟨a, b⟩, h⟩
  cases a with
  | hdeg e1 =>
    cases b with
    | hdeg e2 => exact Or.inr ⟨⟨(e1, e2), by injection h⟩, rfl⟩
    | f01 => cases h
    | g23 => cases h
  | f01 => cases b <;> first | exact Or.inl rfl | cases h
  | g23 => cases b <;> first | exact Or.inl rfl | cases h

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

theorem ce_h21 : ∀ e : counterExX.X2.S1, counterExX.X2.s0 (counterExX.X2.d0 e) = e ∨
    (∃ y, e = counterExX.hs10.f1 (counterExX.hs0.f1 y)) ∨ (∃ y, e = counterExX.hs11.f1 (counterExX.hs0.f1 y)) := by
  intro ⟨⟨a, b⟩, h⟩
  have h' : ceHd0S1 a = ceHd1S1 b := h
  cases a with
  | hdeg e1 =>
    cases b with
    | hdeg e2 =>
      have : e1 = e2 := h'
      subst this
      exact Or.inr (Or.inl ⟨e1, rfl⟩)
    | f01 =>
      have : e1 = .id ⟨0, by decide⟩ := h'
      subst this; exact Or.inl rfl
    | g23 =>
      have : e1 = .id ⟨2, by decide⟩ := h'
      subst this; exact Or.inl rfl
  | f01 =>
    cases b with
    | hdeg e2 =>
      have : CeVEdge.id ⟨1, by decide⟩ = e2 := h'
      subst this; exact Or.inl rfl
    | f01 => cases h'
    | g23 => cases h'
  | g23 =>
    cases b with
    | hdeg e2 =>
      have : CeVEdge.id ⟨3, by decide⟩ = e2 := h'
      subst this; exact Or.inl rfl
    | f01 => cases h'
    | g23 => cases h'


theorem ce_h22 : ∀ t : counterExX.X2.S2, counterExX.X2.s10 (counterExX.X2.s0 (counterExX.X2.d0 (counterExX.X2.d20 t))) = t ∨
    (∃ y, t = counterExX.hs10.f2 (counterExX.hs0.f2 y)) ∨ (∃ y, t = counterExX.hs11.f2 (counterExX.hs0.f2 y)) := by
  intro ⟨⟨⟨⟨a1, a2⟩, ha⟩, ⟨⟨b1, b2⟩, hb⟩⟩, h⟩
  have h1 : ceHd0S1 a1 = ceHd1S1 b1 := congrArg (fun p => p.1.1) h
  have h2 : ceHd0S1 a2 = ceHd1S1 b2 := congrArg (fun p => p.1.2) h
  cases a1 <;> cases a2 <;> (first | (cases ha; done) | skip) <;>
    cases b1 <;> cases b2 <;> (first | (cases hb; done) | skip) <;>
    simp only [ceHd0S1, ceHd1S1] at h1 h2 <;> (first | (cases h1; done) | (cases h2; done) | skip) <;> subst_vars <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl ⟨⟨(_, _), by injection ha⟩, rfl⟩)

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

theorem t2comp_assoc {W X Y Z : Tuple2Simp} (h : Tuple2Map Y Z) (g : Tuple2Map X Y) (f : Tuple2Map W X) :
    Tuple2Map.comp h (Tuple2Map.comp g f) = Tuple2Map.comp (Tuple2Map.comp h g) f :=
  Tuple2Map.ext' (SimpMap.ext' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (SimpMap.ext' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (SimpMap.ext' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))

theorem pillar4a (Seg : Fold2Segalification) (X : Tuple2Simp) :
    IsFold2Segal (Seg.S (Lpre X)) ∧
        ∀ (Y : Tuple2Simp), IsFold2Segal Y → ∀ f : Tuple2Map X Y,
          ∃ g : Tuple2Map (Seg.S (Lpre X)) Y,
            Tuple2Map.comp g (Tuple2Map.comp (Seg.eta (Lpre X)) (etaL X)) = f ∧
            ∀ g' : Tuple2Map (Seg.S (Lpre X)) Y,
              Tuple2Map.comp g' (Tuple2Map.comp (Seg.eta (Lpre X)) (etaL X)) = f → g' = g := by
  refine ⟨Seg.S_foldSegal _ (Lpre_fold X), fun Y hY f => ?_⟩
  obtain ⟨g1, hg1, hu1⟩ := Lpre_univ X Y hY.2 f
  obtain ⟨g, hg, hu⟩ := Seg.univ (Lpre X) Y (Lpre_fold X) hY g1
  refine ⟨g, ?_, fun g' hg' => ?_⟩
  · rw [t2comp_assoc, hg, hg1]
  · rw [t2comp_assoc] at hg'
    exact hu g' (hu1 _ hg')

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

/-! Pillar 4B: free unital-magmoid Segalification of a vertically discrete bisimplicial set (lane D220) -/

def cmapS {T T' : Type} (φ : T → T') : SimpMap (constSimp T) (constSimp T') where
  f0 := φ
  f1 := φ
  f2 := φ
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 _ := rfl
  comm_d22 _ := rfl
  comm_s10 _ := rfl
  comm_s11 _ := rfl

theorem const_d1_eq (A : SimpSet) (hA : IsConstSimp A) (e : A.S1) : A.d1 e = A.d0 e := by
  rw [← hA.1 e, A.d1_s0, A.d0_s0]

def toConst (A : SimpSet) (hA : IsConstSimp A) (T : Type) (φ : A.S0 → T) : SimpMap A (constSimp T) where
  f0 := φ
  f1 e := φ (A.d0 e)
  f2 t := φ (A.d0 (A.d20 t))
  comm_d0 _ := rfl
  comm_d1 e := by show φ (A.d0 e) = φ (A.d1 e); rw [const_d1_eq A hA]
  comm_s0 x := by show φ x = φ (A.d0 (A.s0 x)); rw [A.d0_s0]
  comm_d20 _ := rfl
  comm_d21 t := by show φ (A.d0 (A.d20 t)) = φ (A.d0 (A.d21 t)); rw [A.d0_d21_eq_d0_d20]
  comm_d22 t := by
    show φ (A.d0 (A.d20 t)) = φ (A.d0 (A.d22 t))
    rw [A.d0_d22_eq_d1_d20, const_d1_eq A hA]
  comm_s10 e := by show φ (A.d0 e) = φ (A.d0 (A.d20 (A.s10 e))); rw [A.d20_s10]
  comm_s11 e := by show φ (A.d0 e) = φ (A.d0 (A.d20 (A.s11 e))); rw [A.d20_s11, A.d0_s0]

theorem const_segal (T : Type) : IsSegalSimp (constSimp T) := by
  constructor
  · intro x y h; exact congrArg (fun p => p.1.1) h
  · intro ⟨⟨a, b⟩, h⟩
    refine ⟨a, ?_⟩
    apply Subtype.ext
    exact Prod.ext rfl h

section free
variable (Z : Tuple2Simp)

inductive UT where
  | leaf (a : Z.X1.S0) : UT
  | unit (x : Z.X0.S0) : UT
  | node (t1 t2 : UT) : UT

variable {Z}

def UT.src : UT Z → Z.X0.S0
  | .leaf a => Z.hd1.f0 a
  | .unit x => x
  | .node t1 _ => t1.src

def UT.tgt : UT Z → Z.X0.S0
  | .leaf a => Z.hd0.f0 a
  | .unit x => x
  | .node _ t2 => t2.tgt

def UT.WF : UT Z → Prop
  | .leaf _ => True
  | .unit _ => True
  | .node t1 t2 => t1.WF ∧ t2.WF ∧ t1.tgt = t2.src

inductive UR : UT Z → UT Z → Prop
  | lu (t : UT Z) : UR (.node (.unit t.src) t) t
  | ru (t : UT Z) : UR (.node t (.unit t.tgt)) t
  | tri (σ : Z.X2.S0) : UR (.leaf (Z.hd21.f0 σ)) (.node (.leaf (Z.hd22.f0 σ)) (.leaf (Z.hd20.f0 σ)))
  | deg (x : Z.X0.S0) : UR (.leaf (Z.hs0.f0 x)) (.unit x)
  | cl {t1 t1' : UT Z} (t2 : UT Z) : UR t1 t1' → UR (.node t1 t2) (.node t1' t2)
  | cr (t1 : UT Z) {t2 t2' : UT Z} : UR t2 t2' → UR (.node t1 t2) (.node t1 t2')

theorem UR.src_eq {a b : UT Z} (h : UR a b) : a.src = b.src := by
  induction h with
  | lu t => rfl
  | ru t => rfl
  | tri σ => exact Z.hd1_hd21_0 σ
  | deg x => exact Z.hd1_hs0_0 x
  | cl t2 _ ih => exact ih
  | cr t1 _ _ => rfl

theorem UR.tgt_eq {a b : UT Z} (h : UR a b) : a.tgt = b.tgt := by
  induction h with
  | lu t => rfl
  | ru t => rfl
  | tri σ => exact Z.hd0_hd21_0 σ
  | deg x => exact Z.hd0_hs0_0 x
  | cl t2 _ _ => rfl
  | cr t1 _ ih => exact ih

theorem UR.wf_iff {a b : UT Z} (h : UR a b) : a.WF ↔ b.WF := by
  induction h with
  | lu t => exact ⟨fun h => h.2.1, fun h => ⟨trivial, h, rfl⟩⟩
  | ru t => exact ⟨fun h => h.1, fun h => ⟨h, trivial, rfl⟩⟩
  | tri σ => exact ⟨fun _ => ⟨trivial, trivial, Z.hd0_hd22_0 σ⟩, fun _ => trivial⟩
  | deg x => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | cl t2 hr ih =>
    exact ⟨fun h => ⟨ih.1 h.1, h.2.1, (hr.tgt_eq).symm.trans h.2.2⟩,
      fun h => ⟨ih.2 h.1, h.2.1, (hr.tgt_eq).trans h.2.2⟩⟩
  | cr t1 hr ih =>
    exact ⟨fun h => ⟨h.1, ih.1 h.2.1, h.2.2.trans hr.src_eq⟩,
      fun h => ⟨h.1, ih.2 h.2.1, h.2.2.trans hr.src_eq.symm⟩⟩

variable (Z)
abbrev WT := { t : UT Z // t.WF }
abbrev Mor := Quot (fun a b : WT Z => UR a.1 b.1)
variable {Z}

def srcM : Mor Z → Z.X0.S0 := Quot.lift (fun a => a.1.src) (fun _ _ h => h.src_eq)
def tgtM : Mor Z → Z.X0.S0 := Quot.lift (fun a => a.1.tgt) (fun _ _ h => h.tgt_eq)

def genM (a : Z.X1.S0) : Mor Z := Quot.mk _ ⟨.leaf a, trivial⟩
def idM (x : Z.X0.S0) : Mor Z := Quot.mk _ ⟨.unit x, trivial⟩

variable (Z)
abbrev Prs := { p : Mor Z × Mor Z // tgtM p.1 = srcM p.2 }
variable {Z}

open Classical in
noncomputable def comp' (a b : WT Z) : Mor Z :=
  if h : a.1.tgt = b.1.src then Quot.mk _ ⟨.node a.1 b.1, ⟨a.2, b.2, h⟩⟩ else Quot.mk _ a

theorem comp'_pos (a b : WT Z) (h : a.1.tgt = b.1.src) : comp' a b = Quot.mk _ ⟨.node a.1 b.1, ⟨a.2, b.2, h⟩⟩ := by
  unfold comp'; rw [dif_pos h]

noncomputable def compQ : Mor Z → Mor Z → Mor Z :=
  fun m n => Quot.lift (fun a => Quot.lift (fun b => comp' a b) (by
      intro b b' hb
      by_cases h : a.1.tgt = b.1.src
      · rw [comp'_pos a b h, comp'_pos a b' (h.trans hb.src_eq)]
        exact Quot.sound (UR.cr _ hb)
      · unfold comp'
        rw [dif_neg h, dif_neg (fun h' => h (h'.trans hb.src_eq.symm))]) n) (by
      intro a a' ha
      induction n using Quot.ind with | mk b =>
      show comp' a b = comp' a' b
      by_cases h : a.1.tgt = b.1.src
      · rw [comp'_pos a b h, comp'_pos a' b (ha.tgt_eq.symm.trans h)]
        exact Quot.sound (UR.cl _ ha)
      · unfold comp'
        rw [dif_neg h, dif_neg (fun h' => h (ha.tgt_eq.trans h'))]
        exact Quot.sound ha) m

noncomputable def compM (p : Prs Z) : Mor Z := compQ p.1.1 p.1.2

theorem compM_mk (a b : WT Z) (h : a.1.tgt = b.1.src) :
    compQ (Quot.mk _ a) (Quot.mk _ b) = Quot.mk _ ⟨.node a.1 b.1, ⟨a.2, b.2, h⟩⟩ := comp'_pos a b h

theorem src_compM (p : Prs Z) : srcM (compM p) = srcM p.1.1 := by
  obtain ⟨⟨m, n⟩, h⟩ := p
  induction m using Quot.ind with | mk a =>
  induction n using Quot.ind with | mk b =>
  show srcM (compQ (Quot.mk _ a) (Quot.mk _ b)) = a.1.src
  rw [compM_mk a b h]; rfl

theorem tgt_compM (p : Prs Z) : tgtM (compM p) = tgtM p.1.2 := by
  obtain ⟨⟨m, n⟩, h⟩ := p
  induction m using Quot.ind with | mk a =>
  induction n using Quot.ind with | mk b =>
  show tgtM (compQ (Quot.mk _ a) (Quot.mk _ b)) = b.1.tgt
  rw [compM_mk a b h]; rfl

theorem comp_lu (m : Mor Z) : compM ⟨(idM (srcM m), m), rfl⟩ = m := by
  induction m using Quot.ind with | mk a =>
  show compQ (Quot.mk _ ⟨.unit a.1.src, trivial⟩) (Quot.mk _ a) = Quot.mk _ a
  rw [compM_mk _ a rfl]
  exact Quot.sound (UR.lu a.1)

theorem comp_ru (m : Mor Z) : compM ⟨(m, idM (tgtM m)), rfl⟩ = m := by
  induction m using Quot.ind with | mk a =>
  show compQ (Quot.mk _ a) (Quot.mk _ ⟨.unit a.1.tgt, trivial⟩) = Quot.mk _ a
  rw [compM_mk a _ rfl]
  exact Quot.sound (UR.ru a.1)

variable (Z)
noncomputable def Free : Tuple2Simp where
  X0 := constSimp Z.X0.S0
  X1 := constSimp (Mor Z)
  X2 := constSimp (Prs Z)
  hd0 := cmapS tgtM
  hd1 := cmapS srcM
  hs0 := cmapS idM
  hd20 := cmapS (fun p => p.1.2)
  hd21 := cmapS compM
  hd22 := cmapS (fun p => p.1.1)
  hs10 := cmapS (fun m => (⟨(idM (srcM m), m), rfl⟩ : Prs Z))
  hs11 := cmapS (fun m => (⟨(m, idM (tgtM m)), rfl⟩ : Prs Z))
  hd0_hs0_0 := fun _ => rfl
  hd0_hs0_1 := fun _ => rfl
  hd0_hs0_2 := fun _ => rfl
  hd1_hs0_0 := fun _ => rfl
  hd1_hs0_1 := fun _ => rfl
  hd1_hs0_2 := fun _ => rfl
  hd0_hd22_0 := fun p => p.2
  hd0_hd22_1 := fun p => p.2
  hd0_hd22_2 := fun p => p.2
  hd1_hd21_0 := fun p => src_compM p
  hd1_hd21_1 := fun p => src_compM p
  hd1_hd21_2 := fun p => src_compM p
  hd0_hd21_0 := fun p => tgt_compM p
  hd0_hd21_1 := fun p => tgt_compM p
  hd0_hd21_2 := fun p => tgt_compM p
  hd20_hs10_0 := fun _ => rfl
  hd20_hs10_1 := fun _ => rfl
  hd20_hs10_2 := fun _ => rfl
  hd21_hs10_0 := fun m => comp_lu m
  hd21_hs10_1 := fun m => comp_lu m
  hd21_hs10_2 := fun m => comp_lu m
  hd22_hs10_0 := fun _ => rfl
  hd22_hs10_1 := fun _ => rfl
  hd22_hs10_2 := fun _ => rfl
  hd20_hs11_0 := fun _ => rfl
  hd20_hs11_1 := fun _ => rfl
  hd20_hs11_2 := fun _ => rfl
  hd21_hs11_0 := fun m => comp_ru m
  hd21_hs11_1 := fun m => comp_ru m
  hd21_hs11_2 := fun m => comp_ru m
  hd22_hs11_0 := fun _ => rfl
  hd22_hs11_1 := fun _ => rfl
  hd22_hs11_2 := fun _ => rfl

theorem Free_foldSegal : IsFold2Segal (Free Z) ∧ IsVertDiscrete (Free Z) := by
  have hb : ∀ T : Type, IsConstSimp (constSimp T) := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
  have hs : IsBijective (fun p : Prs Z => (⟨(p.1.1, p.1.2), p.2⟩ : { q : Mor Z × Mor Z // tgtM q.1 = srcM q.2 })) := by
    constructor
    · intro x y h; exact Subtype.ext (Prod.ext (congrArg (fun q => q.1.1) h) (congrArg (fun q => q.1.2) h))
    · intro y; exact ⟨y, rfl⟩
  exact ⟨⟨⟨const_segal _, const_segal _, const_segal _, hs, hs, hs⟩, hb _⟩, hb _, hb _, hb _⟩

end free

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

theorem lift12 {A B : SimpSet} {TA TB : Type} (φZ : SimpMap A B) (pa : A.S0 → TA) (pb : B.S0 → TB) (ψ : TA → TB)
    (h0 : ∀ a, ψ (pa a) = pb (φZ.f0 a)) :
    (∀ e, ψ (pa (A.d0 e)) = pb (B.d0 (φZ.f1 e))) ∧ (∀ t, ψ (pa (A.d0 (A.d20 t))) = pb (B.d0 (B.d20 (φZ.f2 t)))) :=
  ⟨fun e => by rw [φZ.comm_d0]; exact h0 _, fun t => by rw [φZ.comm_d20, φZ.comm_d0]; exact h0 _⟩

section ufree
variable (Z : Tuple2Simp) (hZ : IsVertDiscrete Z)

def m2fun (σ : Z.X2.S0) : Prs Z := ⟨(genM (Z.hd22.f0 σ), genM (Z.hd20.f0 σ)), Z.hd0_hd22_0 σ⟩

theorem u_hd0 (a : Z.X1.S0) : tgtM (genM a) = Z.hd0.f0 a := rfl
theorem u_hd1 (a : Z.X1.S0) : srcM (genM a) = Z.hd1.f0 a := rfl
theorem msound {a b : WT Z} (h : UR a.1 b.1) : (Quot.mk _ a : Mor Z) = Quot.mk _ b := Quot.sound h

theorem u_hs0 (x : Z.X0.S0) : idM x = genM (Z.hs0.f0 x) :=
  (msound Z (a := ⟨.leaf (Z.hs0.f0 x), trivial⟩) (b := ⟨.unit x, trivial⟩) (UR.deg x)).symm
theorem u_hd20 (σ : Z.X2.S0) : (m2fun Z σ).1.2 = genM (Z.hd20.f0 σ) := rfl
theorem u_hd22 (σ : Z.X2.S0) : (m2fun Z σ).1.1 = genM (Z.hd22.f0 σ) := rfl
theorem u_hd21 (σ : Z.X2.S0) : compM (m2fun Z σ) = genM (Z.hd21.f0 σ) := by
  show compQ (Quot.mk _ ⟨.leaf (Z.hd22.f0 σ), trivial⟩) (Quot.mk _ ⟨.leaf (Z.hd20.f0 σ), trivial⟩) = _
  rw [compM_mk ⟨.leaf (Z.hd22.f0 σ), trivial⟩ ⟨.leaf (Z.hd20.f0 σ), trivial⟩ (Z.hd0_hd22_0 σ)]
  exact (msound Z (a := ⟨.leaf (Z.hd21.f0 σ), trivial⟩) (b := ⟨.node (.leaf (Z.hd22.f0 σ)) (.leaf (Z.hd20.f0 σ)), ⟨trivial, trivial, Z.hd0_hd22_0 σ⟩⟩) (UR.tri σ)).symm
theorem u_hs10 (a : Z.X1.S0) :
    (⟨(idM (srcM (genM a)), genM a), rfl⟩ : Prs Z) = m2fun Z (Z.hs10.f0 a) := by
  apply Subtype.ext
  apply Prod.ext
  · show idM (Z.hd1.f0 a) = genM (Z.hd22.f0 (Z.hs10.f0 a))
    rw [Z.hd22_hs10_0]; exact u_hs0 Z _
  · show genM a = genM (Z.hd20.f0 (Z.hs10.f0 a))
    rw [Z.hd20_hs10_0]
theorem u_hs11 (a : Z.X1.S0) :
    (⟨(genM a, idM (tgtM (genM a))), rfl⟩ : Prs Z) = m2fun Z (Z.hs11.f0 a) := by
  apply Subtype.ext
  apply Prod.ext
  · show genM a = genM (Z.hd22.f0 (Z.hs11.f0 a))
    rw [Z.hd22_hs11_0]
  · show idM (Z.hd0.f0 a) = genM (Z.hd20.f0 (Z.hs11.f0 a))
    rw [Z.hd20_hs11_0]; exact u_hs0 Z _

def uFree : Tuple2Map Z (Free Z) where
  m0 := toConst Z.X0 hZ.1 _ id
  m1 := toConst Z.X1 hZ.2.1 _ genM
  m2 := toConst Z.X2 hZ.2.2 _ (m2fun Z)
  comm_hd0_0 := u_hd0 Z
  comm_hd0_1 := (lift12 Z.hd0 genM id tgtM (u_hd0 Z)).1
  comm_hd0_2 := (lift12 Z.hd0 genM id tgtM (u_hd0 Z)).2
  comm_hd1_0 := u_hd1 Z
  comm_hd1_1 := (lift12 Z.hd1 genM id srcM (u_hd1 Z)).1
  comm_hd1_2 := (lift12 Z.hd1 genM id srcM (u_hd1 Z)).2
  comm_hs0_0 := u_hs0 Z
  comm_hs0_1 := (lift12 Z.hs0 id genM idM (u_hs0 Z)).1
  comm_hs0_2 := (lift12 Z.hs0 id genM idM (u_hs0 Z)).2
  comm_hd20_0 := u_hd20 Z
  comm_hd20_1 := (lift12 Z.hd20 (m2fun Z) genM (fun p : Prs Z => p.1.2) (u_hd20 Z)).1
  comm_hd20_2 := (lift12 Z.hd20 (m2fun Z) genM (fun p : Prs Z => p.1.2) (u_hd20 Z)).2
  comm_hd21_0 := u_hd21 Z
  comm_hd21_1 := (lift12 Z.hd21 (m2fun Z) genM compM (u_hd21 Z)).1
  comm_hd21_2 := (lift12 Z.hd21 (m2fun Z) genM compM (u_hd21 Z)).2
  comm_hd22_0 := u_hd22 Z
  comm_hd22_1 := (lift12 Z.hd22 (m2fun Z) genM (fun p : Prs Z => p.1.1) (u_hd22 Z)).1
  comm_hd22_2 := (lift12 Z.hd22 (m2fun Z) genM (fun p : Prs Z => p.1.1) (u_hd22 Z)).2
  comm_hs10_0 := u_hs10 Z
  comm_hs10_1 := (lift12 Z.hs10 genM (m2fun Z) (fun m : Mor Z => (⟨(idM (srcM m), m), rfl⟩ : Prs Z)) (u_hs10 Z)).1
  comm_hs10_2 := (lift12 Z.hs10 genM (m2fun Z) (fun m : Mor Z => (⟨(idM (srcM m), m), rfl⟩ : Prs Z)) (u_hs10 Z)).2
  comm_hs11_0 := u_hs11 Z
  comm_hs11_1 := (lift12 Z.hs11 genM (m2fun Z) (fun m : Mor Z => (⟨(m, idM (tgtM m)), rfl⟩ : Prs Z)) (u_hs11 Z)).1
  comm_hs11_2 := (lift12 Z.hs11 genM (m2fun Z) (fun m : Mor Z => (⟨(m, idM (tgtM m)), rfl⟩ : Prs Z)) (u_hs11 Z)).2

end ufree

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

/-- maps into a constant simplicial set are determined by their vertex component -/
theorem into_const_ext {A B : SimpSet} (hB : IsConstSimp B) (F G : SimpMap A B) (h0 : ∀ x, F.f0 x = G.f0 x) : F = G := by
  apply SimpMap.ext' h0
  · intro e
    rw [← hB.1 (F.f1 e), ← hB.1 (G.f1 e), F.comm_d0, G.comm_d0, h0]
  · intro t
    rw [← hB.2 (F.f2 t), ← hB.2 (G.f2 t), F.comm_d20, G.comm_d20, F.comm_d0, G.comm_d0, h0]

theorem lift12' {B B' : SimpSet} {T T' : Type} (φ : SimpMap B B') (pa : T → B.S0) (pb : T' → B'.S0) (ψ : T → T')
    (h0 : ∀ c, φ.f0 (pa c) = pb (ψ c)) :
    (∀ c, φ.f1 (B.s0 (pa c)) = B'.s0 (pb (ψ c))) ∧ (∀ c, φ.f2 (B.s10 (B.s0 (pa c))) = B'.s10 (B'.s0 (pb (ψ c)))) :=
  ⟨fun c => by rw [← φ.comm_s0, h0], fun c => by rw [← φ.comm_s10, ← φ.comm_s0, h0]⟩

section univ4
variable {Z : Tuple2Simp} {Y : Tuple2Simp} (hYs : IsFold2Segal Y) (f : Tuple2Map Z Y)

noncomputable def compY (a b : Y.X1.S0) (h : Y.hd0.f0 a = Y.hd1.f0 b) : Y.X1.S0 :=
  Y.hd21.f0 (Classical.choose (hYs.1.2.2.2.1.2 ⟨(a, b), h⟩))

theorem compY_spec (a b : Y.X1.S0) (h : Y.hd0.f0 a = Y.hd1.f0 b) :
    Y.hd22.f0 (Classical.choose (hYs.1.2.2.2.1.2 ⟨(a, b), h⟩)) = a ∧
    Y.hd20.f0 (Classical.choose (hYs.1.2.2.2.1.2 ⟨(a, b), h⟩)) = b := by
  have := Classical.choose_spec (hYs.1.2.2.2.1.2 ⟨(a, b), h⟩)
  exact ⟨congrArg (fun p => p.1.1) this, congrArg (fun p => p.1.2) this⟩

theorem segY_eq (hYs : IsFold2Segal Y) (c c' : Y.X2.S0) (h1 : Y.hd22.f0 c = Y.hd22.f0 c') (h2 : Y.hd20.f0 c = Y.hd20.f0 c') : c = c' :=
  hYs.1.2.2.2.1.1 c c' (Subtype.ext (Prod.ext h1 h2))

theorem compY_of (a b : Y.X1.S0) (h : Y.hd0.f0 a = Y.hd1.f0 b) (c : Y.X2.S0)
    (h1 : Y.hd22.f0 c = a) (h2 : Y.hd20.f0 c = b) : compY hYs a b h = Y.hd21.f0 c := by
  unfold compY
  congr 1
  apply segY_eq hYs
  · rw [(compY_spec hYs a b h).1, h1]
  · rw [(compY_spec hYs a b h).2, h2]

open Classical in
noncomputable def gT : UT Z → Y.X1.S0
  | .leaf a => f.m1.f0 a
  | .unit x => Y.hs0.f0 (f.m0.f0 x)
  | .node t1 t2 => if h : Y.hd0.f0 (gT t1) = Y.hd1.f0 (gT t2) then compY hYs (gT t1) (gT t2) h else gT t1

open Classical in
theorem gT_node (t1 t2 : UT Z) (h : Y.hd0.f0 (gT hYs f t1) = Y.hd1.f0 (gT hYs f t2)) :
    gT hYs f (.node t1 t2) = compY hYs (gT hYs f t1) (gT hYs f t2) h := by
  show (if h : Y.hd0.f0 (gT hYs f t1) = Y.hd1.f0 (gT hYs f t2) then compY hYs (gT hYs f t1) (gT hYs f t2) h else gT hYs f t1) = _
  rw [dif_pos h]

theorem gT_inv (t : UT Z) (hw : t.WF) :
    Y.hd1.f0 (gT hYs f t) = f.m0.f0 t.src ∧ Y.hd0.f0 (gT hYs f t) = f.m0.f0 t.tgt := by
  induction t with
  | leaf a => exact ⟨f.comm_hd1_0 a, f.comm_hd0_0 a⟩
  | unit x => exact ⟨Y.hd1_hs0_0 _, Y.hd0_hs0_0 _⟩
  | node t1 t2 ih1 ih2 =>
    obtain ⟨w1, w2, w3⟩ := hw
    have hc : Y.hd0.f0 (gT hYs f t1) = Y.hd1.f0 (gT hYs f t2) := by
      rw [(ih1 w1).2, (ih2 w2).1, w3]
    rw [gT_node hYs f t1 t2 hc]
    unfold compY
    constructor
    · rw [Y.hd1_hd21_0, (compY_spec hYs _ _ hc).1]; exact (ih1 w1).1
    · rw [Y.hd0_hd21_0, (compY_spec hYs _ _ hc).2]; exact (ih2 w2).2

theorem gT_resp {a b : UT Z} (h : UR a b) (hw : a.WF) : gT hYs f a = gT hYs f b := by
  induction h with
  | lu t =>
    have hc : Y.hd0.f0 (gT hYs f (.unit t.src)) = Y.hd1.f0 (gT hYs f t) := by
      show Y.hd0.f0 (Y.hs0.f0 (f.m0.f0 t.src)) = _
      rw [Y.hd0_hs0_0, (gT_inv hYs f t hw.2.1).1]
    rw [gT_node hYs f _ t hc]
    apply (compY_of hYs _ _ hc (Y.hs10.f0 (gT hYs f t)) ?_ (Y.hd20_hs10_0 _)).trans (Y.hd21_hs10_0 _)
    show Y.hd22.f0 (Y.hs10.f0 (gT hYs f t)) = Y.hs0.f0 (f.m0.f0 t.src)
    rw [Y.hd22_hs10_0, (gT_inv hYs f t hw.2.1).1]
  | ru t =>
    have hc : Y.hd0.f0 (gT hYs f t) = Y.hd1.f0 (gT hYs f (.unit t.tgt)) := by
      show _ = Y.hd1.f0 (Y.hs0.f0 (f.m0.f0 t.tgt))
      rw [Y.hd1_hs0_0, (gT_inv hYs f t hw.1).2]
    rw [gT_node hYs f t _ hc]
    apply (compY_of hYs _ _ hc (Y.hs11.f0 (gT hYs f t)) (Y.hd22_hs11_0 _) ?_).trans (Y.hd21_hs11_0 _)
    show Y.hd20.f0 (Y.hs11.f0 (gT hYs f t)) = Y.hs0.f0 (f.m0.f0 t.tgt)
    rw [Y.hd20_hs11_0, (gT_inv hYs f t hw.1).2]
  | tri σ =>
    have hc : Y.hd0.f0 (gT hYs f (.leaf (Z.hd22.f0 σ))) = Y.hd1.f0 (gT hYs f (.leaf (Z.hd20.f0 σ))) := by
      show Y.hd0.f0 (f.m1.f0 (Z.hd22.f0 σ)) = Y.hd1.f0 (f.m1.f0 (Z.hd20.f0 σ))
      rw [f.comm_hd0_0, f.comm_hd1_0, Z.hd0_hd22_0]
    rw [gT_node hYs f _ _ hc]
    symm
    apply (compY_of hYs _ _ hc (f.m2.f0 σ) (f.comm_hd22_0 σ) (f.comm_hd20_0 σ)).trans
    exact f.comm_hd21_0 σ
  | deg x => exact f.comm_hs0_0 x |>.symm
  | cl t2 hr ih =>
    show gT hYs f (.node _ t2) = gT hYs f (.node _ t2)
    have e := ih hw.1
    simp only [gT]
    rw [e]
  | cr t1 hr ih =>
    show gT hYs f (.node t1 _) = gT hYs f (.node t1 _)
    have e := ih hw.2.1
    simp only [gT]
    rw [e]

end univ4

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

section univ5
variable {Z : Tuple2Simp} (hZ : IsVertDiscrete Z) {Y : Tuple2Simp} (hYs : IsFold2Segal Y) (hYv : IsVertDiscrete Y)
  (f : Tuple2Map Z Y)

noncomputable def gM : Mor Z → Y.X1.S0 := Quot.lift (fun a => gT hYs f a.1) (fun a _ h => gT_resp hYs f h a.2)

theorem gM_inv (m : Mor Z) : Y.hd1.f0 (gM hYs f m) = f.m0.f0 (srcM m) ∧ Y.hd0.f0 (gM hYs f m) = f.m0.f0 (tgtM m) := by
  induction m using Quot.ind with | mk a => exact gT_inv hYs f a.1 a.2

theorem gM_comp (p : Prs Z) : Y.hd0.f0 (gM hYs f p.1.1) = Y.hd1.f0 (gM hYs f p.1.2) := by
  rw [(gM_inv hYs f _).2, (gM_inv hYs f _).1, p.2]

noncomputable def gP (p : Prs Z) : Y.X2.S0 := Classical.choose (hYs.1.2.2.2.1.2 ⟨(gM hYs f p.1.1, gM hYs f p.1.2), gM_comp hYs f p⟩)

theorem gP_spec (p : Prs Z) : Y.hd22.f0 (gP hYs f p) = gM hYs f p.1.1 ∧ Y.hd20.f0 (gP hYs f p) = gM hYs f p.1.2 :=
  compY_spec hYs _ _ (gM_comp hYs f p)

theorem g_hd21 (p : Prs Z) : Y.hd21.f0 (gP hYs f p) = gM hYs f (compM p) := by
  obtain ⟨⟨m, n⟩, h⟩ := p
  induction m using Quot.ind with | mk a =>
  induction n using Quot.ind with | mk b =>
  show _ = gM hYs f (compQ (Quot.mk _ a) (Quot.mk _ b))
  rw [compM_mk a b h]
  show _ = gT hYs f (.node a.1 b.1)
  rw [gT_node hYs f a.1 b.1 (gM_comp hYs f ⟨(Quot.mk _ a, Quot.mk _ b), h⟩)]
  rfl

theorem g_hs10 (m : Mor Z) : Y.hs10.f0 (gM hYs f m) = gP hYs f ⟨(idM (srcM m), m), rfl⟩ := by
  apply segY_eq hYs
  · rw [Y.hd22_hs10_0, (gP_spec hYs f _).1, (gM_inv hYs f m).1]; rfl
  · rw [Y.hd20_hs10_0, (gP_spec hYs f _).2]

theorem g_hs11 (m : Mor Z) : Y.hs11.f0 (gM hYs f m) = gP hYs f ⟨(m, idM (tgtM m)), rfl⟩ := by
  apply segY_eq hYs
  · rw [Y.hd22_hs11_0, (gP_spec hYs f _).1]
  · rw [Y.hd20_hs11_0, (gP_spec hYs f _).2, (gM_inv hYs f m).2]; rfl

noncomputable def gF : Tuple2Map (Free Z) Y where
  m0 := fromConst Y.X0 hYv.1 _ f.m0.f0
  m1 := fromConst Y.X1 hYv.2.1 _ (gM hYs f)
  m2 := fromConst Y.X2 hYv.2.2 _ (gP hYs f)
  comm_hd0_0 := (fun m => (gM_inv hYs f m).2)
  comm_hd0_1 := (lift12' Y.hd0 (gM hYs f) f.m0.f0 tgtM (fun m => (gM_inv hYs f m).2)).1
  comm_hd0_2 := (lift12' Y.hd0 (gM hYs f) f.m0.f0 tgtM (fun m => (gM_inv hYs f m).2)).2
  comm_hd1_0 := (fun m => (gM_inv hYs f m).1)
  comm_hd1_1 := (lift12' Y.hd1 (gM hYs f) f.m0.f0 srcM (fun m => (gM_inv hYs f m).1)).1
  comm_hd1_2 := (lift12' Y.hd1 (gM hYs f) f.m0.f0 srcM (fun m => (gM_inv hYs f m).1)).2
  comm_hs0_0 := (fun _ => rfl)
  comm_hs0_1 := (lift12' Y.hs0 f.m0.f0 (gM hYs f) idM (fun _ => rfl)).1
  comm_hs0_2 := (lift12' Y.hs0 f.m0.f0 (gM hYs f) idM (fun _ => rfl)).2
  comm_hd20_0 := (fun p => (gP_spec hYs f p).2)
  comm_hd20_1 := (lift12' Y.hd20 (gP hYs f) (gM hYs f) (fun p : Prs Z => p.1.2) (fun p => (gP_spec hYs f p).2)).1
  comm_hd20_2 := (lift12' Y.hd20 (gP hYs f) (gM hYs f) (fun p : Prs Z => p.1.2) (fun p => (gP_spec hYs f p).2)).2
  comm_hd21_0 := (g_hd21 hYs f)
  comm_hd21_1 := (lift12' Y.hd21 (gP hYs f) (gM hYs f) compM (g_hd21 hYs f)).1
  comm_hd21_2 := (lift12' Y.hd21 (gP hYs f) (gM hYs f) compM (g_hd21 hYs f)).2
  comm_hd22_0 := (fun p => (gP_spec hYs f p).1)
  comm_hd22_1 := (lift12' Y.hd22 (gP hYs f) (gM hYs f) (fun p : Prs Z => p.1.1) (fun p => (gP_spec hYs f p).1)).1
  comm_hd22_2 := (lift12' Y.hd22 (gP hYs f) (gM hYs f) (fun p : Prs Z => p.1.1) (fun p => (gP_spec hYs f p).1)).2
  comm_hs10_0 := (g_hs10 hYs f)
  comm_hs10_1 := (lift12' Y.hs10 (gM hYs f) (gP hYs f) (fun m : Mor Z => (⟨(idM (srcM m), m), rfl⟩ : Prs Z)) (g_hs10 hYs f)).1
  comm_hs10_2 := (lift12' Y.hs10 (gM hYs f) (gP hYs f) (fun m : Mor Z => (⟨(idM (srcM m), m), rfl⟩ : Prs Z)) (g_hs10 hYs f)).2
  comm_hs11_0 := (g_hs11 hYs f)
  comm_hs11_1 := (lift12' Y.hs11 (gM hYs f) (gP hYs f) (fun m : Mor Z => (⟨(m, idM (tgtM m)), rfl⟩ : Prs Z)) (g_hs11 hYs f)).1
  comm_hs11_2 := (lift12' Y.hs11 (gM hYs f) (gP hYs f) (fun m : Mor Z => (⟨(m, idM (tgtM m)), rfl⟩ : Prs Z)) (g_hs11 hYs f)).2

theorem gF_fac : Tuple2Map.comp (gF hYs hYv f) (uFree Z hZ) = f := by
  apply Tuple2Map.ext'
  · exact into_const_ext hYv.1 _ _ (fun _ => rfl)
  · exact into_const_ext hYv.2.1 _ _ (fun _ => rfl)
  · apply into_const_ext hYv.2.2 _ _
    intro σ
    show gP hYs f (m2fun Z σ) = f.m2.f0 σ
    apply segY_eq hYs
    · rw [(gP_spec hYs f _).1]; exact (f.comm_hd22_0 σ).symm
    · rw [(gP_spec hYs f _).2]; exact (f.comm_hd20_0 σ).symm

theorem gF_unique (g' : Tuple2Map (Free Z) Y) (h : Tuple2Map.comp g' (uFree Z hZ) = f) : g' = gF hYs hYv f := by
  have k0 : ∀ x, g'.m0.f0 x = f.m0.f0 x := fun x => congrArg (fun F => F.m0.f0 x) h
  have kt : ∀ (t : UT Z) (hw : t.WF), g'.m1.f0 (Quot.mk _ ⟨t, hw⟩) = gT hYs f t := by
    intro t
    induction t with
    | leaf a => intro hw; exact congrArg (fun F => F.m1.f0 a) h
    | unit x =>
      intro hw
      exact (g'.comm_hs0_0 x).symm.trans (congrArg Y.hs0.f0 (k0 x))
    | node t1 t2 ih1 ih2 =>
      intro hw
      have hc : Y.hd0.f0 (gT hYs f t1) = Y.hd1.f0 (gT hYs f t2) := by
        rw [(gT_inv hYs f t1 hw.1).2, (gT_inv hYs f t2 hw.2.1).1, hw.2.2]
      rw [gT_node hYs f t1 t2 hc]
      let p : Prs Z := ⟨(Quot.mk _ ⟨t1, hw.1⟩, Quot.mk _ ⟨t2, hw.2.1⟩), hw.2.2⟩
      have e1 : (Quot.mk _ ⟨.node t1 t2, hw⟩ : Mor Z) = (Free Z).hd21.f0 p :=
        (compM_mk ⟨t1, hw.1⟩ ⟨t2, hw.2.1⟩ hw.2.2).symm
      have e2 : g'.m1.f0 (Quot.mk _ ⟨.node t1 t2, hw⟩) = Y.hd21.f0 (g'.m2.f0 p) :=
        (congrArg g'.m1.f0 e1).trans (g'.comm_hd21_0 p).symm
      rw [e2]
      exact (compY_of hYs _ _ hc (g'.m2.f0 p) ((g'.comm_hd22_0 p).trans (ih1 hw.1))
        ((g'.comm_hd20_0 p).trans (ih2 hw.2.1))).symm
  have k1 : ∀ m, g'.m1.f0 m = gM hYs f m := by
    intro m; induction m using Quot.ind with | mk a => exact kt a.1 a.2
  have k2 : ∀ p, g'.m2.f0 p = gP hYs f p := by
    intro p
    apply segY_eq hYs
    · rw [g'.comm_hd22_0, (gP_spec hYs f p).1]; exact k1 _
    · rw [g'.comm_hd20_0, (gP_spec hYs f p).2]; exact k1 _
  exact Tuple2Map.ext' (into_const_ext hYv.1 _ _ k0) (into_const_ext hYv.2.1 _ _ k1) (into_const_ext hYv.2.2 _ _ k2)

end univ5

end OMA.S_mo_509906.P220

namespace OMA.S_mo_509906.P220
open OMA.S_mo_509906

def idT (X : Tuple2Simp) : Tuple2Map X X where
  m0 := idS X.X0
  m1 := idS X.X1
  m2 := idS X.X2
  comm_hd0_0 _ := rfl
  comm_hd0_1 _ := rfl
  comm_hd0_2 _ := rfl
  comm_hd1_0 _ := rfl
  comm_hd1_1 _ := rfl
  comm_hd1_2 _ := rfl
  comm_hs0_0 _ := rfl
  comm_hs0_1 _ := rfl
  comm_hs0_2 _ := rfl
  comm_hd20_0 _ := rfl
  comm_hd20_1 _ := rfl
  comm_hd20_2 _ := rfl
  comm_hd21_0 _ := rfl
  comm_hd21_1 _ := rfl
  comm_hd21_2 _ := rfl
  comm_hd22_0 _ := rfl
  comm_hd22_1 _ := rfl
  comm_hd22_2 _ := rfl
  comm_hs10_0 _ := rfl
  comm_hs10_1 _ := rfl
  comm_hs10_2 _ := rfl
  comm_hs11_0 _ := rfl
  comm_hs11_1 _ := rfl
  comm_hs11_2 _ := rfl

open Classical in
noncomputable def FU (Z : Tuple2Simp) : (W : Tuple2Simp) × Tuple2Map Z W :=
  if h : IsVertDiscrete Z then ⟨Free Z, uFree Z h⟩ else ⟨Z, idT Z⟩

theorem FU_pos (Z : Tuple2Simp) (h : IsVertDiscrete Z) : FU Z = ⟨Free Z, uFree Z h⟩ := by
  unfold FU; rw [dif_pos h]

theorem ce_vd : IsVertDiscrete (Lpre counterExX) :=
  ⟨⟨fun _ => rfl, fun _ => rfl⟩, L1_const _ ce_h11 ce_h12, L2_const _ ce_h21 ce_h22⟩

theorem pillar4b : ∃ (F : Tuple2Simp → Tuple2Simp) (u : ∀ Z, Tuple2Map Z (F Z)),
        (∀ Z, IsVertDiscrete Z → IsFold2Segal (F Z) ∧ IsVertDiscrete (F Z)) ∧
        (∀ (Z Y : Tuple2Simp), IsVertDiscrete Z → IsFold2Segal Y → IsVertDiscrete Y →
          ∀ f : Tuple2Map Z Y,
            ∃ g : Tuple2Map (F Z) Y,
              Tuple2Map.comp g (u Z) = f ∧
              ∀ g' : Tuple2Map (F Z) Y, Tuple2Map.comp g' (u Z) = f → g' = g) ∧
        (∃ e : (F (Lpre counterExX)).X1.S0,
          (F (Lpre counterExX)).hd1.f0 e =
            (u (Lpre counterExX)).m0.f0 ((etaL counterExX).m0.f0 (⟨0, by decide⟩ : Fin 4)) ∧
          (F (Lpre counterExX)).hd0.f0 e =
            (u (Lpre counterExX)).m0.f0 ((etaL counterExX).m0.f0 (⟨3, by decide⟩ : Fin 4))) := by
  refine ⟨fun Z => (FU Z).1, fun Z => (FU Z).2, ?_, ?_, ?_⟩
  · intro Z hZ
    show IsFold2Segal (FU Z).1 ∧ IsVertDiscrete (FU Z).1
    rw [FU_pos Z hZ]
    exact Free_foldSegal Z
  · intro Z Y hZ hYs hYv f
    show ∃ g : Tuple2Map (FU Z).1 Y, Tuple2Map.comp g (FU Z).2 = f ∧
      ∀ g' : Tuple2Map (FU Z).1 Y, Tuple2Map.comp g' (FU Z).2 = f → g' = g
    rw [FU_pos Z hZ]
    exact ⟨gF hYs hYv f, gF_fac hZ hYs hYv f, gF_unique hZ hYs hYv f⟩
  · show ∃ e : (FU (Lpre counterExX)).1.X1.S0,
        (FU (Lpre counterExX)).1.hd1.f0 e =
          (FU (Lpre counterExX)).2.m0.f0 ((etaL counterExX).m0.f0 (⟨0, by decide⟩ : Fin 4)) ∧
        (FU (Lpre counterExX)).1.hd0.f0 e =
          (FU (Lpre counterExX)).2.m0.f0 ((etaL counterExX).m0.f0 (⟨3, by decide⟩ : Fin 4))
    rw [FU_pos _ ce_vd]
    have hc : (UT.leaf (Z := Lpre counterExX) (Quot.mk _ (Sum.inl CeHEdge.f01))).tgt =
        (UT.leaf (Z := Lpre counterExX) (Quot.mk _ (Sum.inl CeHEdge.g23))).src := by
      show (Quot.mk _ (⟨1, by decide⟩ : Fin 4) : Pi0 ceX0) = Quot.mk _ (⟨2, by decide⟩ : Fin 4)
      exact Quot.sound ⟨CeVEdge.v12, rfl, rfl⟩
    exact ⟨Quot.mk _ ⟨.node (.leaf (Quot.mk _ (Sum.inl CeHEdge.f01))) (.leaf (Quot.mk _ (Sum.inl CeHEdge.g23))),
      ⟨trivial, trivial, hc⟩⟩, rfl, rfl⟩

end OMA.S_mo_509906.P220

open OMA.S_mo_509906 in
theorem OMA.solution : type_of% @OMA.S_mo_509906.main :=
  ⟨P220.pillar1, ⟨P220.Lpre, P220.etaL, fun _ => rfl, P220.Lpre_fold, P220.Lpre_univ,
    ⟨P220.ce_tuple_segal, P220.ce_not_fold, P220.ce_L_not_segal, P220.ce_vd, P220.ce_no_edge⟩,
    P220.pillar4a, P220.pillar4b⟩⟩

