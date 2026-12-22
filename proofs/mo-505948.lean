import OMAStatements.S_mo_505948

namespace OMA.S_mo_505948

/-! ### group algebra -/

theorem d193_add_zero (G : AbGroup) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem d193_add_neg (G : AbGroup) (a : G.carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

theorem d193_map_zero {G H : AbGroup} (f : AbHom G H) : f.toFun G.zero = H.zero := by
  have h1 : f.toFun G.zero = H.add (f.toFun G.zero) (f.toFun G.zero) := by
    rw [← f.map_add, G.zero_add]
  have h2 := congrArg (H.add (H.neg (f.toFun G.zero))) h1
  rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at h2
  exact h2.symm

theorem d193_map_neg {G H : AbGroup} (f : AbHom G H) (a : G.carrier) :
    f.toFun (G.neg a) = H.neg (f.toFun a) := by
  have h1 : H.add (f.toFun (G.neg a)) (f.toFun a) = H.zero := by
    rw [← f.map_add, G.add_left_neg, d193_map_zero]
  have h2 : H.add (H.add (f.toFun (G.neg a)) (f.toFun a)) (H.neg (f.toFun a)) =
      H.add H.zero (H.neg (f.toFun a)) := by rw [h1]
  rw [H.add_assoc, d193_add_neg, d193_add_zero, H.zero_add] at h2
  exact h2

theorem d193_affine (G : AbGroup) (x b v e : G.carrier) :
    G.add (G.add x (G.neg b)) (G.add (G.add b v) (G.neg e)) = G.add (G.add x v) (G.neg e) := by
  rw [G.add_assoc, ← G.add_assoc (G.neg b), ← G.add_assoc (G.neg b), G.add_left_neg, G.zero_add,
    ← G.add_assoc]

theorem d193_cancel_r (G : AbGroup) (a b : G.carrier) : G.add (G.add a b) (G.neg b) = a := by
  rw [G.add_assoc, d193_add_neg, d193_add_zero]

theorem d193_cancel_l (G : AbGroup) (a b : G.carrier) : G.add (G.add a (G.neg b)) b = a := by
  rw [G.add_assoc, G.add_left_neg, d193_add_zero]

/-! ### cocycle extensionality -/

theorem d193_fib_ext {A B : Chain2} {j : ChainMap2 A B} {c1 c2 : FibCocycle j}
    (h1 : c1.alpha = c2.alpha) (h2 : c1.h = c2.h) : c1 = c2 := by
  cases c1
  cases c2
  subst h1
  subst h2
  rfl

theorem d193_lift_ext {A B : Chain2} {j : ChainMap2 A B} {ν : B.deg0.carrier}
    {c1 c2 : LiftCocycle j ν} (h1 : c1.xi = c2.xi) (h2 : c1.h = c2.h) : c1 = c2 := by
  cases c1
  cases c2
  subst h1
  subst h2
  rfl

/-! ### Part 1 -/

theorem d193_part1 {A B : Chain2} (j : ChainMap2 A B) (ν : B.deg0.carrier) (β : LiftCocycle j ν) :
    (∀ η : HoLift j ν, normalPsi j ν β (normalPhi j ν β η) = η) ∧
    (∀ y : HoFib j, normalPhi j ν β (normalPsi j ν β y) = y) := by
  constructor
  · intro η
    induction η using Quot.ind with
    | _ x =>
      show Quot.mk (LiftRel j ν) (shiftCocycle β (diffCocycle β x)) = Quot.mk (LiftRel j ν) x
      apply congrArg
      apply d193_lift_ext
      · exact d193_cancel_l A.deg0 x.xi β.xi
      · exact d193_cancel_l B.deg1 x.h β.h
  · intro y
    induction y using Quot.ind with
    | _ c =>
      show Quot.mk (FibRel j) (diffCocycle β (shiftCocycle β c)) = Quot.mk (FibRel j) c
      apply congrArg
      apply d193_fib_ext
      · exact d193_cancel_r A.deg0 c.alpha β.xi
      · exact d193_cancel_r B.deg1 c.h β.h

/-! ### Part 2 -/

section P2

variable {AM BM AE BE : Chain2} {jM : ChainMap2 AM BM} {jE : ChainMap2 AE BE}
  (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
  (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
  (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE)

theorem d193_affine_law (η : HoLift jM νM) :
    normalPhi jE νE βE (pullbackLift f νM νE v η) =
      fibAdd jE (pullbackFib f (normalPhi jM νM βM η)) (defect f νM νE v βM βE) := by
  induction η using Quot.ind with
  | _ x =>
    show Quot.mk (FibRel jE) (diffCocycle βE (pullbackLiftCocycle f νM νE v x)) =
      Quot.mk (FibRel jE) (fibAddCocycle (pullbackFibCocycle f (diffCocycle βM x))
        (diffCocycle βE (pullbackLiftCocycle f νM νE v βM)))
    apply congrArg
    apply d193_fib_ext
    · show AE.deg0.add (AE.deg0.add (f.fA.f0.toFun x.xi) v.xi) (AE.deg0.neg βE.xi) =
        AE.deg0.add (f.fA.f0.toFun (AM.deg0.add x.xi (AM.deg0.neg βM.xi)))
          (AE.deg0.add (AE.deg0.add (f.fA.f0.toFun βM.xi) v.xi) (AE.deg0.neg βE.xi))
      rw [f.fA.f0.map_add, d193_map_neg, d193_affine]
    · show BE.deg1.add (BE.deg1.add (f.fB.f1.toFun x.h) v.h) (BE.deg1.neg βE.h) =
        BE.deg1.add (f.fB.f1.toFun (BM.deg1.add x.h (BM.deg1.neg βM.h)))
          (BE.deg1.add (BE.deg1.add (f.fB.f1.toFun βM.h) v.h) (BE.deg1.neg βE.h))
      rw [f.fB.f1.map_add, d193_map_neg, d193_affine]

theorem d193_add_fibZero {A B : Chain2} (j : ChainMap2 A B) (y : HoFib j) :
    fibAdd j y (fibZero j) = y := by
  induction y using Quot.ind with
  | _ c =>
    show Quot.mk (FibRel j) (fibAddCocycle c (fibZeroCocycle j)) = Quot.mk (FibRel j) c
    apply congrArg
    apply d193_fib_ext
    · exact d193_add_zero A.deg0 c.alpha
    · exact d193_add_zero B.deg1 c.h

theorem d193_phi_self {A B : Chain2} (j : ChainMap2 A B) (ν : B.deg0.carrier)
    (β : LiftCocycle j ν) : normalPhi j ν β (Quot.mk (LiftRel j ν) β) = fibZero j := by
  show Quot.mk (FibRel j) (diffCocycle β β) = Quot.mk (FibRel j) (fibZeroCocycle j)
  apply congrArg
  apply d193_fib_ext
  · exact d193_add_neg A.deg0 β.xi
  · exact d193_add_neg B.deg1 β.h

theorem d193_pull_zero : pullbackFib f (fibZero jM) = fibZero jE := by
  show Quot.mk (FibRel jE) (pullbackFibCocycle f (fibZeroCocycle jM)) =
    Quot.mk (FibRel jE) (fibZeroCocycle jE)
  apply congrArg
  apply d193_fib_ext
  · exact d193_map_zero f.fA.f0
  · exact d193_map_zero f.fB.f1

theorem d193_part2_iff :
    (∀ η : HoLift jM νM,
        normalPhi jE νE βE (pullbackLift f νM νE v η) =
          pullbackFib f (normalPhi jM νM βM η)) ↔
      defect f νM νE v βM βE = fibZero jE := by
  constructor
  · intro h
    have h1 := h (Quot.mk (LiftRel jM νM) βM)
    rw [d193_phi_self, d193_pull_zero] at h1
    exact h1
  · intro hd η
    rw [d193_affine_law f νM νE v βM βE η, hd, d193_add_fibZero]

theorem d193_part3 (η : HoLift jM νM) :
    normalPhi jE νE (pullbackLiftCocycle f νM νE v βM) (pullbackLift f νM νE v η) =
      pullbackFib f (normalPhi jM νM βM η) := by
  have hd : defect f νM νE v βM (pullbackLiftCocycle f νM νE v βM) = fibZero jE :=
    d193_phi_self jE νE (pullbackLiftCocycle f νM νE v βM)
  exact (d193_part2_iff f νM νE v βM _).mpr hd η

end P2

end OMA.S_mo_505948
namespace OMA.S_mo_505948

/-! ### Part 4: concrete complexes -/

abbrev d193_IntG : AbGroup where
  carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

abbrev d193_UnitG : AbGroup where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl

def d193_zeroHom (G H : AbGroup) : AbHom G H := ⟨fun _ => H.zero, fun _ _ => (H.zero_add H.zero).symm⟩

def d193_idHom (G : AbGroup) : AbHom G G := ⟨fun x => x, fun _ _ => rfl⟩

abbrev d193_CA : Chain2 := ⟨d193_IntG, d193_UnitG, d193_zeroHom _ _⟩

abbrev d193_CU : Chain2 := ⟨d193_UnitG, d193_UnitG, d193_zeroHom _ _⟩

def d193_j : ChainMap2 d193_CA d193_CU := ⟨d193_zeroHom _ _, d193_zeroHom _ _, fun _ => rfl⟩

def d193_jZ : ChainMap2 d193_CA d193_CA := ⟨d193_zeroHom _ _, d193_zeroHom _ _, fun _ => rfl⟩

def d193_idCA : ChainMap2 d193_CA d193_CA := ⟨d193_idHom _, d193_idHom _, fun _ => rfl⟩

def d193_idCU : ChainMap2 d193_CU d193_CU := ⟨d193_idHom _, d193_idHom _, fun _ => rfl⟩

def d193_pf : PullbackMap d193_j d193_j := ⟨d193_idCA, d193_idCU, fun _ => rfl, fun _ => rfl⟩

def d193_lc (n : Int) : LiftCocycle d193_j () := ⟨n, (), rfl⟩

def d193_vc (n : Int) :
    LiftCocycle d193_j (d193_CU.deg0.add () (d193_CU.deg0.neg (d193_pf.fB.f0.toFun ()))) :=
  ⟨n, (), rfl⟩

/-- the integer invariant of normal invariants. -/
def d193_xiInv : HoLift d193_j () → Int :=
  Quot.lift (fun x => (x.xi : Int)) (by
    intro x1 x2 h
    obtain ⟨u, hu, _⟩ := h
    exact Int.eq_of_sub_eq_zero (by rw [Int.sub_eq_add_neg]; exact hu.symm))

/-- the integer invariant of the homotopy fibre (same for `d193_j` and `d193_jZ`). -/
def d193_alInv : HoFib d193_j → Int :=
  Quot.lift (fun c => (c.alpha : Int)) (by
    intro c1 c2 h
    obtain ⟨u, hu, _⟩ := h
    exact Int.eq_of_sub_eq_zero (by rw [Int.sub_eq_add_neg]; exact hu.symm))

def d193_alInvZ : HoFib d193_jZ → Int :=
  Quot.lift (fun c => (c.alpha : Int)) (by
    intro c1 c2 h
    obtain ⟨u, hu, _⟩ := h
    exact Int.eq_of_sub_eq_zero (by rw [Int.sub_eq_add_neg]; exact hu.symm))

theorem d193_alInv_add (a b : HoFib d193_j) :
    d193_alInv (fibAdd d193_j a b) = d193_alInv a + d193_alInv b := by
  induction a using Quot.ind with
  | _ c1 =>
    induction b using Quot.ind with
    | _ c2 => rfl

theorem d193_xi_pull (n m : Int) (η : HoLift d193_j ()) :
    d193_xiInv (pullbackLift d193_pf () () (d193_vc n) η) = d193_xiInv η + n := by
  induction η using Quot.ind with
  | _ x => rfl

theorem d193_part4 :
    ((∃ (AM BM AE BE : Chain2) (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
        (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
        (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
        (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE)
        (η1 η2 : HoLift jM νM),
        η1 ≠ η2 ∧
        pullbackLift f νM νE v η1 ≠ pullbackLift f νM νE v η2 ∧
        (∀ η : HoLift jM νM,
          normalPhi jE νE βE (pullbackLift f νM νE v η) =
            pullbackFib f (normalPhi jM νM βM η))) ∧
     (∃ (AM BM AE BE : Chain2) (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
        (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
        (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
        (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE),
        defect f νM νE v βM βE ≠ fibZero jE ∧
        (∀ η : HoLift jM νM,
          normalPhi jE νE βE (pullbackLift f νM νE v η) ≠
            pullbackFib f (normalPhi jM νM βM η))) ∧
     (∃ (AE BE : Chain2) (jE : ChainMap2 AE BE) (νE : BE.deg0.carrier)
        (y1 y2 : HoFib jE),
        y1 ≠ y2 ∧ (HoLift jE νE → False))) := by
  refine ⟨⟨d193_CA, d193_CU, d193_CA, d193_CU, d193_j, d193_j, d193_pf, (), (), d193_vc 0,
      d193_lc 0, pullbackLiftCocycle d193_pf () () (d193_vc 0) (d193_lc 0),
      Quot.mk _ (d193_lc 0), Quot.mk _ (d193_lc 1), ?_, ?_, ?_⟩,
    ⟨d193_CA, d193_CU, d193_CA, d193_CU, d193_j, d193_j, d193_pf, (), (), d193_vc 1,
      d193_lc 0, d193_lc 0, ?_, ?_⟩,
    ⟨d193_CA, d193_CA, d193_jZ, (1 : Int), Quot.mk _ ⟨(0 : Int), (), rfl⟩,
      Quot.mk _ ⟨(1 : Int), (), rfl⟩, ?_, ?_⟩⟩
  · intro h
    have := congrArg d193_xiInv h
    exact absurd this (by decide)
  · intro h
    have := congrArg d193_xiInv h
    have e0 : d193_xiInv (pullbackLift d193_pf () () (d193_vc 0)
        (Quot.mk (LiftRel d193_j ()) (d193_lc 0))) = 0 := rfl
    have e1 : d193_xiInv (pullbackLift d193_pf () () (d193_vc 0)
        (Quot.mk (LiftRel d193_j ()) (d193_lc 1))) = 1 := rfl
    rw [e0, e1] at this
    exact absurd this (by decide)
  · exact d193_part3 d193_pf () () (d193_vc 0) (d193_lc 0)
  · intro h
    have := congrArg d193_alInv h
    exact absurd this (by decide)
  · intro η h
    have h1 := d193_affine_law d193_pf () () (d193_vc 1) (d193_lc 0) (d193_lc 0) η
    rw [h] at h1
    have h2 := congrArg d193_alInv h1
    rw [d193_alInv_add] at h2
    have h3 : d193_alInv (defect d193_pf () () (d193_vc 1) (d193_lc 0) (d193_lc 0)) = 1 := rfl
    rw [h3] at h2
    omega
  · intro h
    have := congrArg d193_alInvZ h
    exact absurd this (by decide)
  · intro η
    induction η using Quot.ind with
    | _ x =>
      have e : (0 : Int) = (0 : Int) + -1 := x.cond
      omega

theorem d193_all : type_of% @main :=
  ⟨fun j ν β => d193_part1 j ν β,
    fun _ _ f νM νE v βM βE => ⟨fun η => d193_affine_law f νM νE v βM βE η, d193_part2_iff f νM νE v βM βE⟩,
    fun _ _ f νM νE v βM η => d193_part3 f νM νE v βM η,
    d193_part4⟩

end OMA.S_mo_505948

theorem OMA.solution : type_of% @OMA.S_mo_505948.main := OMA.S_mo_505948.d193_all
