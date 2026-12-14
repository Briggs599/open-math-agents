import OMAStatements.S_mo_202177

namespace OMA.S_mo_202177.C3pf
open OMA.S_mo_202177

section kit
variable (r : CommRingData)

theorem add_zero' (a : r.R) : r.add a r.zero = a := by rw [r.add_comm, r.zero_add]
theorem mul_one' (a : r.R) : r.mul a r.one = a := by rw [r.mul_comm, r.one_mul]

theorem add_cancel_left {a b c : r.R} (h : r.add a b = r.add a c) : b = c := by
  have h2 : r.add (r.neg a) (r.add a b) = r.add (r.neg a) (r.add a c) := by rw [h]
  rw [← r.add_assoc, ← r.add_assoc, r.add_left_neg, r.zero_add, r.zero_add] at h2
  exact h2

theorem mul_zero' (a : r.R) : r.mul a r.zero = r.zero := by
  apply add_cancel_left r (a := r.mul a r.zero)
  rw [← r.left_distrib, add_zero', add_zero']

theorem zero_mul' (a : r.R) : r.mul r.zero a = r.zero := by
  rw [r.mul_comm]; exact mul_zero' r a

theorem add_right_neg (a : r.R) : r.add a (r.neg a) = r.zero := by
  rw [r.add_comm]; exact r.add_left_neg a

theorem neg_neg' (a : r.R) : r.neg (r.neg a) = a := by
  apply add_cancel_left r (a := r.neg a)
  rw [add_right_neg, r.add_left_neg]

theorem mul_neg' (a b : r.R) : r.mul a (r.neg b) = r.neg (r.mul a b) := by
  apply add_cancel_left r (a := r.mul a b)
  rw [← r.left_distrib, add_right_neg, mul_zero', add_right_neg]

theorem neg_mul' (a b : r.R) : r.mul (r.neg a) b = r.neg (r.mul a b) := by
  rw [r.mul_comm, mul_neg', r.mul_comm]

theorem neg_zero' : r.neg r.zero = r.zero := by
  have := r.add_left_neg r.zero
  rw [add_zero'] at this; exact this

def nc : Nat → r.R
  | 0 => r.zero
  | 1 => r.one
  | n + 2 => r.add (nc (n + 1)) r.one

def ic : Int → r.R
  | Int.ofNat n => nc r n
  | Int.negSucc n => r.neg (nc r (n + 1))

def npw (a : r.R) : Nat → r.R
  | 0 => r.one
  | n + 1 => r.mul (npw a n) a

theorem ic_neg (i : Int) : ic r (-i) = r.neg (ic r i) := by
  match i with
  | Int.ofNat 0 => show nc r 0 = r.neg (nc r 0); exact (neg_zero' r).symm
  | Int.ofNat (n + 1) => rfl
  | Int.negSucc n => show nc r (n+1) = r.neg (r.neg (nc r (n + 1))); rw [neg_neg']

abbrev inst : Lean.Grind.CommRing r.R :=
  { add := r.add, mul := r.mul, neg := r.neg, sub := fun a b => r.add a (r.neg b),
    natCast := ⟨nc r⟩, ofNat := fun n => ⟨nc r n⟩,
    nsmul := ⟨fun n a => r.mul (nc r n) a⟩, npow := ⟨fun a n => npw r a n⟩,
    intCast := ⟨ic r⟩, zsmul := ⟨fun i a => r.mul (ic r i) a⟩,
    add_zero := add_zero' r, add_comm := r.add_comm, add_assoc := r.add_assoc,
    mul_assoc := r.mul_assoc, mul_one := mul_one' r, one_mul := r.one_mul,
    left_distrib := r.left_distrib,
    right_distrib := fun a b c => by
      show r.mul (r.add a b) c = r.add (r.mul a c) (r.mul b c)
      rw [r.mul_comm, r.left_distrib, r.mul_comm c, r.mul_comm c],
    zero_mul := zero_mul' r, mul_zero := mul_zero' r,
    pow_zero := fun _ => by intros; rfl, pow_succ := fun _ _ => by intros; rfl,
    ofNat_succ := fun a => by
      show nc r (a+1) = r.add (nc r a) r.one
      cases a with
      | zero => exact (r.zero_add _).symm
      | succ n => rfl,
    neg_add_cancel := r.add_left_neg,
    sub_eq_add_neg := fun _ _ => by intros; rfl,
    neg_zsmul := fun i a => by
      show r.mul (ic r (-i)) a = r.neg (r.mul (ic r i) a)
      rw [ic_neg, neg_mul'],
    intCast_neg := ic_neg r,
    mul_comm := r.mul_comm }

theorem e1 (x y : r.R) : r.add x y = (letI := inst r; x + y) := rfl
theorem e2 (x y : r.R) : r.mul x y = (letI := inst r; x * y) := rfl
theorem e3 (x : r.R) : r.neg x = (letI := inst r; -x) := rfl
theorem e4 : r.zero = (letI := inst r; (0 : r.R)) := rfl
theorem e5 : r.one = (letI := inst r; (1 : r.R)) := rfl

end kit

end OMA.S_mo_202177.C3pf
namespace OMA.S_mo_202177.C3pf
open OMA.S_mo_202177

section
variable (r : CommRingData)

theorem fs_add : ∀ {k : Nat} (u v : Fin k → r.R),
    finSumR r (fun i => r.add (u i) (v i)) = r.add (finSumR r u) (finSumR r v)
  | 0, _, _ => by
    show r.zero = r.add r.zero r.zero
    rw [r.zero_add]
  | k + 1, u, v => by
    show r.add (finSumR r (fun i => r.add (u i.castSucc) (v i.castSucc))) (r.add (u (Fin.last k)) (v (Fin.last k))) =
      r.add (r.add (finSumR r (fun i => u i.castSucc)) (u (Fin.last k)))
        (r.add (finSumR r (fun i => v i.castSucc)) (v (Fin.last k)))
    rw [fs_add (fun i => u i.castSucc) (fun i => v i.castSucc)]
    generalize finSumR r (fun i => u i.castSucc) = A
    generalize finSumR r (fun i => v i.castSucc) = B
    simp only [e1]
    letI := inst r
    grind

theorem fs_mul (c : r.R) : ∀ {k : Nat} (u : Fin k → r.R),
    finSumR r (fun i => r.mul c (u i)) = r.mul c (finSumR r u)
  | 0, _ => by
    show r.zero = r.mul c r.zero
    rw [mul_zero']
  | k + 1, u => by
    show r.add (finSumR r (fun i => r.mul c (u i.castSucc))) (r.mul c (u (Fin.last k))) =
      r.mul c (r.add (finSumR r (fun i => u i.castSucc)) (u (Fin.last k)))
    rw [fs_mul c (fun i => u i.castSucc), r.left_distrib]

theorem fs_congr {k : Nat} (u v : Fin k → r.R) (h : ∀ i, u i = v i) : finSumR r u = finSumR r v := by
  have : u = v := funext h
  rw [this]

theorem fs_delta (x : r.R) : ∀ (k : Nat), 0 < k →
    finSumR r (fun i : Fin k => if i.val = 0 then x else r.zero) = x
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | k + 1, _ => by
    show r.add (finSumR r (fun i : Fin k => if i.castSucc.val = 0 then x else r.zero))
      (if (Fin.last k).val = 0 then x else r.zero) = x
    cases k with
    | zero =>
      show r.add r.zero (if (0 : Nat) = 0 then x else r.zero) = x
      rw [if_pos rfl, r.zero_add]
    | succ k =>
      have h1 : (Fin.last (k + 1)).val ≠ 0 := by simp [Fin.last]
      rw [if_neg h1, add_zero']
      exact fs_delta x (k + 1) (Nat.succ_pos _)

theorem fs_zero : ∀ {k : Nat}, finSumR r (fun _ : Fin k => r.zero) = r.zero
  | 0 => rfl
  | k + 1 => by
    show r.add (finSumR r (fun _ : Fin k => r.zero)) r.zero = r.zero
    rw [fs_zero, add_zero']

theorem part1 (f : r.R) (hf : IsRegular r f) :
      (∀ (φ : r.R → r.R),
        (∀ a x, φ (r.mul a x) = r.mul a (φ x)) →
        (∀ x, φ (r.mul f x) = r.zero) →
        ∀ x, φ x = r.zero) ∧
      (∀ (k : Nat) (hk : 0 < k),
        (∀ φ1 φ2 : Fin k → r.R, elemModDual r f φ1 = elemModDual r f φ2 → φ1 = φ2) ∧
        (∀ u : r.R, ∃ ψ : Fin k → r.R, ψ ⟨0, hk⟩ = u) ∧
        (∀ ψ : Fin k → r.R,
          (∃ φ : Fin k → r.R, elemModDual r f φ = ψ) ↔ Divides r f (ψ ⟨0, hk⟩)) ∧
        (∀ (φ w : Fin k → r.R),
          finSumR r (fun j => r.mul (φ j) (elemModIncl r f w j)) =
          finSumR r (fun j => r.mul (elemModDual r f φ j) (w j)))) := by
  refine ⟨?_, ?_⟩
  · intro φ hlin hker x
    apply hf
    rw [← hlin, hker, mul_zero']
  · intro k hk
    refine ⟨?_, fun u => ⟨fun _ => u, rfl⟩, ?_, ?_⟩
    · intro φ1 φ2 h
      funext j
      have hj := congrFun h j
      unfold elemModDual at hj
      by_cases h0 : j.val = 0
      · rw [if_pos h0, if_pos h0] at hj
        exact hf _ _ hj
      · rw [if_neg h0, if_neg h0] at hj
        exact hj
    · intro ψ
      constructor
      · intro ⟨φ, hφ⟩
        refine ⟨φ ⟨0, hk⟩, ?_⟩
        rw [← hφ]
        unfold elemModDual
        rw [if_pos rfl]
      · intro ⟨q, hq⟩
        refine ⟨fun j => if j.val = 0 then q else ψ j, ?_⟩
        funext j
        unfold elemModDual
        dsimp only
        by_cases h0 : j.val = 0
        · rw [if_pos h0, if_pos h0]
          have : j = ⟨0, hk⟩ := Fin.ext h0
          rw [this, hq]
        · rw [if_neg h0, if_neg h0]
    · intro φ w
      apply fs_congr
      intro j
      unfold elemModIncl elemModDual
      by_cases h0 : j.val = 0
      · rw [if_pos h0, if_pos h0]
        simp only [e2]
        letI := inst r
        grind
      · rw [if_neg h0, if_neg h0]

theorem part2 (fα fβ h hinv a ainv : r.R) (hreg : IsRegular r fβ)
    (hh : r.mul h hinv = r.one) (ha : r.mul a ainv = r.one) (hf : fα = r.mul h fβ) :
      (∀ wα wβ : r.R, r.mul fα wα = r.mul a (r.mul fβ wβ) → wα = r.mul (r.mul hinv a) wβ) ∧
      (∀ ψα ψβ : r.R,
        (∀ wβ : r.R, r.mul ψα (r.mul (r.mul hinv a) wβ) = r.mul ψβ wβ) →
        ψα = r.mul (r.mul h ainv) ψβ) ∧
      (∀ x : r.R, Divides r fα x ↔ Divides r fβ x) ∧
      (∀ x y : r.R, ModEq r fβ x y →
        ModEq r fα (r.mul (r.mul h ainv) x) (r.mul (r.mul h ainv) y)) := by
  subst hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro wα wβ hw
    have k : r.mul fβ (r.mul h wα) = r.mul fβ (r.mul a wβ) := by
      simp only [e2] at *
      letI := inst r
      grind
    have k2 := hreg _ _ k
    simp only [e2, e5] at *
    letI := inst r
    grind
  · intro ψα ψβ hψ
    have k := hψ (r.mul h ainv)
    simp only [e2, e5] at *
    letI := inst r
    grind
  · intro x
    constructor
    · intro ⟨q, hq⟩
      refine ⟨r.mul h q, ?_⟩
      simp only [e2] at *
      letI := inst r
      grind
    · intro ⟨q, hq⟩
      refine ⟨r.mul hinv q, ?_⟩
      simp only [e2, e5] at *
      letI := inst r
      grind
  · intro x y ⟨q, hq⟩
    refine ⟨r.mul ainv q, ?_⟩
    unfold rSub at *
    simp only [e1, e2, e3, e5] at *
    letI := inst r
    grind

end
end OMA.S_mo_202177.C3pf
namespace OMA.S_mo_202177.C3pf
open OMA.S_mo_202177

section
variable (r : CommRingData)

theorem part3 (fα fβ h hinv a ainv q0 : r.R) (k : Nat) (hk : 0 < k)
    (g : Fin k → Fin k → r.R) (topRowQ : Fin k → r.R)
    (hh : r.mul h hinv = r.one) (ha : r.mul a ainv = r.one) (hf : fα = r.mul h fβ)
    (hg0 : g ⟨0, hk⟩ ⟨0, hk⟩ = r.add a (r.mul fα q0))
    (hgj : ∀ j : Fin k, j.val ≠ 0 → g ⟨0, hk⟩ j = r.mul fα (topRowQ j)) :
      let gF := kernelTransMatrix r fβ hinv a q0 g topRowQ
      (∀ (i j : Fin k),
        r.mul (if i.val = 0 then fα else r.one) (gF i j) =
        r.mul (g i j) (if j.val = 0 then fβ else r.one)) ∧
      (∀ (ψα ψβ : Fin k → r.R),
        matTransposeMulVec r gF ψα = ψβ →
        ModEq r fβ (ψα ⟨0, hk⟩) (r.mul (r.mul h ainv) (ψβ ⟨0, hk⟩)) ∧
        ModEq r fα (ψα ⟨0, hk⟩) (r.mul (r.mul h ainv) (ψβ ⟨0, hk⟩))) := by
  intro gF
  refine ⟨?_, ?_⟩
  · intro i j
    show r.mul (if i.val = 0 then fα else r.one) (kernelTransMatrix r fβ hinv a q0 g topRowQ i j) = _
    unfold kernelTransMatrix
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have ei : i = ⟨0, hk⟩ := Fin.ext hi
      have ej : j = ⟨0, hk⟩ := Fin.ext hj
      rw [if_pos hi, if_pos hi, if_pos hj, if_pos hj, ei, ej, hg0, hf]
      simp only [e1, e2, e5] at *
      letI := inst r
      grind
    · have ei : i = ⟨0, hk⟩ := Fin.ext hi
      rw [if_pos hi, if_pos hi, if_neg hj, if_neg hj, ei, hgj j hj]
      simp only [e2, e5]
      letI := inst r
      grind
    · rw [if_neg hi, if_neg hi, if_pos hj, if_pos hj, r.one_mul]
    · rw [if_neg hi, if_neg hi, if_neg hj, if_neg hj, r.one_mul, mul_one']
  · intro ψα ψβ hψ
    have hb : ψβ ⟨0, hk⟩ = r.add (r.mul (r.mul hinv a) (ψα ⟨0, hk⟩))
        (r.mul fβ (finSumR r (fun i : Fin k => if i.val = 0 then r.mul q0 (ψα i) else r.mul (g i ⟨0, hk⟩) (ψα i)))) := by
      rw [← hψ]
      show finSumR r (fun i => r.mul (kernelTransMatrix r fβ hinv a q0 g topRowQ i ⟨0, hk⟩) (ψα i)) = _
      have t1 : ∀ i : Fin k, r.mul (kernelTransMatrix r fβ hinv a q0 g topRowQ i ⟨0, hk⟩) (ψα i) =
          r.add (if i.val = 0 then r.mul (r.mul hinv a) (ψα ⟨0, hk⟩) else r.zero)
            (r.mul fβ (if i.val = 0 then r.mul q0 (ψα i) else r.mul (g i ⟨0, hk⟩) (ψα i))) := by
        intro i
        unfold kernelTransMatrix
        have h0 : (⟨0, hk⟩ : Fin k).val = 0 := rfl
        rw [if_pos h0]
        by_cases hi : i.val = 0
        · have ei : i = ⟨0, hk⟩ := Fin.ext hi
          rw [if_pos hi, if_pos hi, if_pos hi, ei]
          simp only [e1, e2]
          letI := inst r
          grind
        · rw [if_neg hi, if_neg hi, if_neg hi, r.zero_add]
          simp only [e2]
          letI := inst r
          grind
      rw [fs_congr r _ _ t1, fs_add, fs_delta r _ k hk, fs_mul]
    refine ⟨⟨r.neg (r.mul (r.mul h ainv) (finSumR r (fun i : Fin k => if i.val = 0 then r.mul q0 (ψα i) else r.mul (g i ⟨0, hk⟩) (ψα i)))), ?_⟩,
      ⟨r.neg (r.mul ainv (finSumR r (fun i : Fin k => if i.val = 0 then r.mul q0 (ψα i) else r.mul (g i ⟨0, hk⟩) (ψα i)))), ?_⟩⟩
    · rw [hb]
      unfold rSub
      generalize finSumR r _ = S
      simp only [e1, e2, e3, e5] at *
      letI := inst r
      grind
    · rw [hb, hf]
      unfold rSub
      generalize finSumR r _ = S
      simp only [e1, e2, e3, e5] at *
      letI := inst r
      grind

theorem npow_add (t : r.R) (m : Nat) : ∀ n, rNPow r t (m + n) = r.mul (rNPow r t m) (rNPow r t n)
  | 0 => by show rNPow r t m = r.mul (rNPow r t m) r.one; rw [mul_one']
  | n + 1 => by
    show r.mul (rNPow r t (m + n)) t = r.mul (rNPow r t m) (r.mul (rNPow r t n) t)
    rw [npow_add t m n, r.mul_assoc]

theorem L (t tinv : r.R) (ht : r.mul t tinv = r.one) :
    ∀ q p : Nat, r.mul (rNPow r t p) (rNPow r tinv q) = rZPow r t tinv ((p : Int) - (q : Int))
  | 0, p => by
    show r.mul (rNPow r t p) r.one = _
    rw [mul_one']
    have : (p : Int) - ((0 : Nat) : Int) = Int.ofNat p := by show (p : Int) - ((0 : Nat) : Int) = (p : Int); omega
    rw [this]
    rfl
  | q + 1, 0 => by
    show r.mul r.one (rNPow r tinv (q + 1)) = rZPow r t tinv ((0 : Nat) - ((q + 1 : Nat) : Int))
    rw [r.one_mul]
    have : ((0 : Nat) : Int) - ((q + 1 : Nat) : Int) = Int.negSucc q := by omega
    rw [this]
    rfl
  | q + 1, p + 1 => by
    have e : r.mul (rNPow r t (p + 1)) (rNPow r tinv (q + 1)) = r.mul (rNPow r t p) (rNPow r tinv q) := by
      show r.mul (r.mul (rNPow r t p) t) (rNPow r tinv (q + 1)) = _
      rw [show q + 1 = 1 + q from Nat.add_comm q 1, npow_add r tinv 1 q]
      have e1' : rNPow r tinv 1 = tinv := by show r.mul r.one tinv = tinv; rw [r.one_mul]
      rw [e1']
      generalize rNPow r t p = P at *
      generalize rNPow r tinv q = Q at *
      simp only [e2, e5] at *
      letI := inst r
      grind
    rw [e, L t tinv ht q p]
    congr 1
    omega

theorem zpow_split (t tinv : r.R) (ht : r.mul t tinv = r.one) (z : Int) :
    rZPow r t tinv z = r.mul (rNPow r t z.toNat) (rNPow r tinv (-z).toNat) := by
  rw [L r t tinv ht]
  congr 1
  omega

theorem zpow_add (t tinv : r.R) (ht : r.mul t tinv = r.one) (a b : Int) :
    r.mul (rZPow r t tinv a) (rZPow r t tinv b) = rZPow r t tinv (a + b) := by
  rw [zpow_split r t tinv ht a, zpow_split r t tinv ht b]
  have : rZPow r t tinv (a + b) =
      r.mul (rNPow r t (a.toNat + b.toNat)) (rNPow r tinv ((-a).toNat + (-b).toNat)) := by
    rw [L r t tinv ht]
    congr 1
    omega
  rw [this, npow_add, npow_add]
  generalize rNPow r t a.toNat = A1
  generalize rNPow r t b.toNat = A2
  generalize rNPow r tinv (-a).toNat = B1
  generalize rNPow r tinv (-b).toNat = B2
  simp only [e2]
  letI := inst r
  grind

theorem part4 (t tinv : r.R) (ht : r.mul t tinv = r.one) :
      (∀ d m : Int,
        r.mul (rZPow r t tinv d) (rZPow r t tinv (-m)) = rZPow r t tinv (d - m)) ∧
      r.mul (rZPow r t tinv 1) (rZPow r t tinv (-0)) = t := by
  refine ⟨fun d m => by rw [zpow_add r t tinv ht, Int.sub_eq_add_neg], ?_⟩
  show r.mul (r.mul r.one t) r.one = t
  rw [r.one_mul, mul_one']

end

theorem sol : type_of% @OMA.S_mo_202177.main :=
  ⟨fun C f hf => part1 C f hf,
   fun C fα fβ h hinv a ainv hreg hh ha hf => part2 C fα fβ h hinv a ainv hreg hh ha hf,
   fun C fα fβ h hinv a ainv q0 k hk g topRowQ hh ha hf hg0 hgj =>
     part3 C fα fβ h hinv a ainv q0 k hk g topRowQ hh ha hf hg0 hgj,
   fun C t tinv ht => part4 C t tinv ht⟩

end OMA.S_mo_202177.C3pf

theorem OMA.solution : type_of% @OMA.S_mo_202177.main :=
  OMA.S_mo_202177.C3pf.sol
