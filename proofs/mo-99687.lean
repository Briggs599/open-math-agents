import OMAStatements.S_mo_99687

/-!
# Proof of mo-99687 (D124, own work)
-/

namespace OMA.mo_99687_proof

open OMA.S_mo_99687

/-! ## The additive group of a g-DGA as an `IntModule` (for `grind`) -/

section G
variable (A : GDGA)

theorem add_zero' (a : A.Carrier) : A.add a A.zero = a := by rw [A.add_comm, A.zero_add]
theorem neg_add' (a : A.Carrier) : A.add (A.neg a) a = A.zero := by rw [A.add_comm, A.add_neg]

theorem neg_zero' : A.neg A.zero = A.zero := by
  have := A.add_neg A.zero
  rw [A.zero_add] at this
  exact this

/-- Swap the middle terms: `(x + y) + (u + v) = (x + u) + (y + v)`. -/
theorem add4 (x y u v : A.Carrier) :
    A.add (A.add x y) (A.add u v) = A.add (A.add x u) (A.add y v) := by
  rw [A.add_assoc, A.add_assoc, ← A.add_assoc y, A.add_comm y u, A.add_assoc u]

theorem neg_add_distrib (y v : A.Carrier) : A.neg (A.add y v) = A.add (A.neg y) (A.neg v) := by
  have e : A.add (A.add y v) (A.add (A.neg y) (A.neg v)) = A.zero := by
    rw [add4, A.add_neg, A.add_neg, A.zero_add]
  have e2 : A.add (A.neg (A.add y v)) (A.add (A.add y v) (A.add (A.neg y) (A.neg v))) =
      A.add (A.neg (A.add y v)) A.zero := by rw [e]
  rw [← A.add_assoc, neg_add', A.zero_add, add_zero'] at e2
  exact e2.symm

def nsm : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, a => A.add (nsm n a) a

def zsm (z : Int) (a : A.Carrier) : A.Carrier := A.add (nsm A z.toNat a) (A.neg (nsm A (-z).toNat a))

theorem nsm_add (a : A.Carrier) (p : Nat) : ∀ q, nsm A (p + q) a = A.add (nsm A p a) (nsm A q a) := by
  intro q
  induction q with
  | zero => show nsm A p a = A.add (nsm A p a) A.zero; rw [add_zero']
  | succ q ih =>
    show A.add (nsm A (p + q) a) a = A.add (nsm A p a) (A.add (nsm A q a) a)
    rw [ih, A.add_assoc]

/-- `x - y = p - q` whenever `x + q = p + y`. -/
theorem sub_eq_of (x y p q : A.Carrier) (h : A.add x q = A.add p y) :
    A.add x (A.neg y) = A.add p (A.neg q) := by
  have e1 : A.add (A.add x q) (A.add (A.neg y) (A.neg q)) = A.add x (A.neg y) := by
    rw [add4, A.add_neg, add_zero']
  have e2 : A.add (A.add p y) (A.add (A.neg y) (A.neg q)) = A.add p (A.neg q) := by
    rw [A.add_comm (A.neg y), add4, A.add_neg, add_zero']
  rw [← e1, h, e2]

theorem sub_add_sub (x y u v : A.Carrier) :
    A.add (A.add x (A.neg y)) (A.add u (A.neg v)) = A.add (A.add x u) (A.neg (A.add y v)) := by
  rw [add4, neg_add_distrib]

theorem zsm_eq (a : A.Carrier) (z : Int) (P Q : Nat) (h : (P : Int) - Q = z) :
    zsm A z a = A.add (nsm A P a) (A.neg (nsm A Q a)) := by
  unfold zsm
  apply sub_eq_of
  rw [← nsm_add, ← nsm_add]
  congr 1
  omega

instance acg : Lean.Grind.AddCommGroup A.Carrier where
  zero := A.zero
  add := A.add
  add_zero := add_zero' A
  add_comm := A.add_comm
  add_assoc := A.add_assoc
  neg := A.neg
  sub := fun a b => A.add a (A.neg b)
  neg_add_cancel := neg_add' A
  sub_eq_add_neg := fun _ _ => rfl

instance im : Lean.Grind.IntModule A.Carrier where
  nsmul := ⟨fun n a => nsm A n a⟩
  zsmul := ⟨fun z a => zsm A z a⟩
  zero_zsmul a := by
    show zsm A 0 a = A.zero
    unfold zsm
    show A.add A.zero (A.neg A.zero) = A.zero
    rw [neg_zero', add_zero']
  one_zsmul a := by
    show zsm A 1 a = a
    unfold zsm
    show A.add (A.add A.zero a) (A.neg A.zero) = a
    rw [neg_zero', add_zero', A.zero_add]
  add_zsmul n m a := by
    show zsm A (n + m) a = A.add (zsm A n a) (zsm A m a)
    unfold zsm
    rw [sub_add_sub, ← nsm_add, ← nsm_add]
    apply zsm_eq
    omega
  zsmul_natCast_eq_nsmul n a := by
    show zsm A (n : Int) a = nsm A n a
    unfold zsm
    rw [show (-(n : Int)).toNat = 0 by omega, show (n : Int).toNat = n by omega]
    show A.add (nsm A n a) (A.neg A.zero) = _
    rw [neg_zero', add_zero']

theorem ea (x y : A.Carrier) : A.add x y = x + y := rfl
theorem en (x : A.Carrier) : A.neg x = -x := rfl
theorem ez : A.zero = 0 := rfl

end G

end OMA.mo_99687_proof

namespace OMA.mo_99687_proof
open OMA.S_mo_99687

section B
variable {A : GDGA}

theorem hom0 (f : A.Carrier → A.Carrier) (hf : ∀ a b, f (a + b) = f a + f b) : f 0 = 0 := by
  have h := hf 0 0
  have e : (0 : A.Carrier) + 0 = 0 := by grind
  rw [e] at h
  grind

theorem homneg (f : A.Carrier → A.Carrier) (hf : ∀ a b, f (a + b) = f a + f b) (a : A.Carrier) :
    f (-a) = -f a := by
  have h := hf a (-a)
  have e : a + -a = 0 := by grind
  rw [e, hom0 f hf] at h
  grind

theorem d_add' (a b : A.Carrier) : A.d (a + b) = A.d a + A.d b := A.d_add a b
theorem i_add' (a b : A.Carrier) : A.iota (a + b) = A.iota a + A.iota b := A.iota_add a b
theorem e_add' (a b : A.Carrier) : A.eps (a + b) = A.eps a + A.eps b := A.eps_add a b
theorem mul_add' (a b c : A.Carrier) : A.mul a (b + c) = A.mul a b + A.mul a c := A.left_distrib a b c
theorem add_mul' (a b c : A.Carrier) : A.mul (a + b) c = A.mul a c + A.mul b c := A.right_distrib a b c

theorem z' : A.zero = (0 : A.Carrier) := rfl

theorem d_zero : A.d 0 = 0 := hom0 _ d_add'
theorem i_zero : A.iota 0 = 0 := hom0 _ i_add'
theorem e_zero : A.eps 0 = 0 := hom0 _ e_add'
theorem d_neg (a : A.Carrier) : A.d (-a) = -A.d a := homneg _ d_add' a
theorem i_neg (a : A.Carrier) : A.iota (-a) = -A.iota a := homneg _ i_add' a
theorem e_neg (a : A.Carrier) : A.eps (-a) = -A.eps a := homneg _ e_add' a
theorem mul_zero' (a : A.Carrier) : A.mul a 0 = 0 := hom0 _ (mul_add' a)
theorem zero_mul' (a : A.Carrier) : A.mul 0 a = 0 := hom0 (fun x => A.mul x a) (fun x y => add_mul' x y a)
theorem mul_neg' (a b : A.Carrier) : A.mul a (-b) = -A.mul a b := homneg _ (mul_add' a) b
theorem neg_mul' (a b : A.Carrier) : A.mul (-a) b = -A.mul a b :=
  homneg (fun x => A.mul x b) (fun x y => add_mul' x y b) a

theorem d_mul' (a b : A.Carrier) : A.d (A.mul a b) = A.mul (A.d a) b + A.mul (A.eps a) (A.d b) :=
  A.d_leibniz a b
theorem i_mul' (a b : A.Carrier) :
    A.iota (A.mul a b) = A.mul (A.iota a) b + A.mul (A.eps a) (A.iota b) := A.iota_leibniz a b
theorem eps_d' (a : A.Carrier) : A.eps (A.d a) = -A.d (A.eps a) := A.eps_d a
theorem eps_i' (a : A.Carrier) : A.eps (A.iota a) = -A.iota (A.eps a) := A.eps_iota a
theorem gsub' (a b : A.Carrier) : gsub A a b = a + -b := rfl
theorem lie' (a : A.Carrier) : lie A a = A.d (A.iota a) + A.iota (A.d a) := rfl
theorem dd' (a : A.Carrier) : A.d (A.d a) = 0 := A.d_d a
theorem ii' (a : A.Carrier) : A.iota (A.iota a) = 0 := A.iota_iota a

theorem d_one : A.d A.one = 0 := by
  have h := A.d_leibniz A.one A.one
  simp only [A.mul_one, A.eps_one, A.one_mul] at h
  change A.d A.one = A.d A.one + A.d A.one at h
  grind

theorem i_one : A.iota A.one = 0 := by
  have h := A.iota_leibniz A.one A.one
  simp only [A.mul_one, A.eps_one, A.one_mul] at h
  change A.iota A.one = A.iota A.one + A.iota A.one at h
  grind

theorem lie_add (a b : A.Carrier) : lie A (a + b) = lie A a + lie A b := by
  simp only [lie', d_add', i_add']; grind

theorem lie_zero : lie A 0 = 0 := hom0 _ lie_add
theorem lie_neg (a : A.Carrier) : lie A (-a) = -lie A a := homneg _ lie_add a

theorem lie_d (a : A.Carrier) : lie A (A.d a) = A.d (lie A a) := by
  simp only [lie', d_add', dd', d_zero, i_zero]; grind

theorem lie_i (a : A.Carrier) : lie A (A.iota a) = A.iota (lie A a) := by
  simp only [lie', i_add', ii', i_zero, d_zero]; grind

theorem lie_mul (a b : A.Carrier) : lie A (A.mul a b) = A.mul (lie A a) b + A.mul a (lie A b) := by
  simp only [lie', i_mul', d_mul']
  simp only [d_add', i_add', i_mul', d_mul', eps_i', eps_d', A.eps_eps, add_mul', mul_add',
    d_neg, i_neg, neg_mul', mul_neg']
  grind

theorem lie_one : lie A A.one = 0 := by
  rw [lie', i_one, d_one, d_zero, i_zero]; grind

/-- Even elements commute with everything. -/
theorem even_comm' (a b : A.Carrier) (h : A.eps a = a) : A.mul a b = A.mul b a := A.even_comm a b h

end B

end OMA.mo_99687_proof

namespace OMA.mo_99687_proof
open OMA.S_mo_99687

section C
variable {A : GDGA}


theorem cD (p : OMA.S_mo_99687.Poly A) (k : Nat) : (cartanDiff A p).coeff k =
    if k = 0 then A.d (p.coeff 0) else gsub A (A.d (p.coeff k)) (A.iota (p.coeff (k - 1))) := rfl

theorem cD0 (p : OMA.S_mo_99687.Poly A) : (cartanDiff A p).coeff 0 = A.d (p.coeff 0) := by
  rw [cD, if_pos rfl]

theorem cDs (p : OMA.S_mo_99687.Poly A) (k : Nat) :
    (cartanDiff A p).coeff (k + 1) = A.d (p.coeff (k + 1)) + -A.iota (p.coeff k) := by
  rw [cD, if_neg (Nat.succ_ne_zero k)]; rfl

theorem cI (w : A.Carrier) (k : Nat) : (cartanIncl A w).coeff k = if k = 0 then w else 0 := rfl

theorem inv_iff (w : A.Carrier) : IsInv A w ↔ A.d (A.iota w) + A.iota (A.d w) = 0 := Iff.rfl

theorem p1a (w : A.Carrier) (h : IsInv A w) : IsInv A (A.d w) := by
  unfold IsInv at *; rw [lie_d, h, z', d_zero]

theorem p1b (w : A.Carrier) (h : IsBasic A w) : IsBasic A (A.d w) := by
  obtain ⟨h1, h2⟩ := h
  simp only [z'] at *
  refine ⟨?_, ?_⟩
  · have e := h2
    rw [lie', h1, d_zero] at e
    change 0 + A.iota (A.d w) = 0 at e
    ((try simp only [z', d_zero, i_zero] at *) <;> grind)
  · rw [lie_d, h2, d_zero]; rfl

theorem p1c (p : OMA.S_mo_99687.Poly A) (hp : IsInvPoly A p) : IsInvPoly A (cartanDiff A p) := by
  intro k
  cases k with
  | zero => rw [cD0]; exact p1a _ (hp 0)
  | succ k =>
    rw [cDs]
    unfold IsInv at *
    simp only [z'] at *
    rw [lie_add, lie_neg, lie_d, lie_i, hp (k+1), hp k]
    ((try simp only [z', d_zero, i_zero] at *) <;> grind)

theorem p1d (p : OMA.S_mo_99687.Poly A) (hp : IsInvPoly A p) (k : Nat) :
    (cartanDiff A (cartanDiff A p)).coeff k = A.zero := by
  cases k with
  | zero => rw [cD0, cD0, dd']; rfl
  | succ k =>
    rw [cDs]
    cases k with
    | zero =>
      rw [cDs, cD0]
      have h := hp 0
      rw [inv_iff] at h
      simp only [d_add', d_neg, dd']
      change _ = (0 : A.Carrier)
      ((try simp only [z', d_zero, i_zero] at *) <;> grind)
    | succ k =>
      rw [cDs, cDs]
      have h := hp (k + 1)
      rw [inv_iff] at h
      simp only [d_add', d_neg, dd', i_add', i_neg, ii']
      change _ = (0 : A.Carrier)
      ((try simp only [z', d_zero, i_zero] at *) <;> grind)

theorem part1 : ∀ (A : GDGA),
      (∀ w : A.Carrier, IsInv A w → IsInv A (A.d w)) ∧
      (∀ w : A.Carrier, IsBasic A w → IsBasic A (A.d w)) ∧
      (∀ p : OMA.S_mo_99687.Poly A, IsInvPoly A p → IsInvPoly A (cartanDiff A p)) ∧
      (∀ p : OMA.S_mo_99687.Poly A, IsInvPoly A p → ∀ k : Nat, (cartanDiff A (cartanDiff A p)).coeff k = A.zero) :=
  fun _ => ⟨p1a, p1b, p1c, p1d⟩

theorem inv_zero : IsInv A 0 := lie_zero

theorem part2 : ∀ (A : GDGA) (w : A.Carrier),
      IsBasic A w →
        IsInvPoly A (cartanIncl A w) ∧
        ∀ k : Nat, (cartanDiff A (cartanIncl A w)).coeff k = (cartanIncl A (A.d w)).coeff k := by
  intro A w ⟨h1, h2⟩
  simp only [z'] at *
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [cI]
    by_cases hk : k = 0
    · rw [if_pos hk]; exact h2
    · rw [if_neg hk]; exact inv_zero
  · cases k with
    | zero => rw [cD0, cI, cI, if_pos rfl, if_pos rfl]
    | succ k =>
      rw [cDs, cI, cI, cI, if_neg (Nat.succ_ne_zero k), if_neg (Nat.succ_ne_zero k), d_zero]
      cases k with
      | zero => rw [if_pos rfl, h1]; ((try simp only [z', d_zero, i_zero] at *) <;> grind)
      | succ k => rw [if_neg (Nat.succ_ne_zero k), i_zero]; ((try simp only [z', d_zero, i_zero] at *) <;> grind)

theorem uP (k : Nat) : (uPoly A).coeff k = if k = 1 then A.one else 0 := rfl

theorem part4 : (∀ (A : GDGA),
        (∀ a : A.Carrier, A.iota a = A.zero) →
        (∀ a : A.Carrier, A.d a ≠ A.one) →
        (¬ ∃ θ : A.Carrier, IsConnection A θ) ∧
        IsInvPoly A (uPoly A) ∧
        IsCartanCocycle A (uPoly A) ∧
        ∀ (w : A.Carrier) (q : OMA.S_mo_99687.Poly A),
          IsBasic A w → IsInvPoly A q →
          ¬ (∀ m : Nat, (uPoly A).coeff m =
              A.add ((cartanIncl A w).coeff m) ((cartanDiff A q).coeff m))) ∧
      (∃ A : GDGA, (∀ a : A.Carrier, A.iota a = A.zero) ∧ (∀ a : A.Carrier, A.d a ≠ A.one)) := by
  refine ⟨fun A hi hd => ?_, ?_⟩
  · simp only [z'] at *
    have allinv : ∀ x : A.Carrier, IsInv A x := by
      intro x; unfold IsInv; rw [lie', hi, hi, d_zero]; ((try simp only [z', d_zero, i_zero] at *) <;> grind)
    refine ⟨?_, fun k => allinv _, ?_, ?_⟩
    · intro ⟨θ, _, h2, _⟩
      rw [hi] at h2
      apply hd 0
      rw [d_zero]; exact h2
    · intro k
      cases k with
      | zero => rw [cD0, uP, if_neg (by omega), d_zero]; rfl
      | succ k =>
        rw [cDs, hi, uP]
        by_cases h : k + 1 = 1
        · rw [if_pos h, d_one]; ((try simp only [z', d_zero, i_zero] at *) <;> grind)
        · rw [if_neg h, d_zero]; ((try simp only [z', d_zero, i_zero] at *) <;> grind)
    · intro w q _ _ H
      have h := H 1
      rw [uP, if_pos rfl, cI, if_neg (by omega), cDs, hi] at h
      apply hd (q.coeff 1)
      change A.one = 0 + (A.d (q.coeff 1) + -0) at h
      ((try simp only [z', d_zero, i_zero] at *) <;> grind)
  · refine ⟨{
      Carrier := Int, zero := 0, one := 1, add := (· + ·), neg := (- ·), mul := (· * ·),
      eps := fun a => a, d := fun _ => 0, iota := fun _ => 0,
      add_assoc := Int.add_assoc, zero_add := Int.zero_add, add_neg := Int.add_right_neg,
      add_comm := Int.add_comm, mul_assoc := Int.mul_assoc, one_mul := Int.one_mul,
      mul_one := Int.mul_one, left_distrib := Int.mul_add, right_distrib := Int.add_mul,
      eps_add := fun _ _ => rfl, eps_one := rfl, eps_mul := fun _ _ => rfl,
      eps_eps := fun _ => rfl, even_comm := fun a b _ => Int.mul_comm a b,
      d_add := fun _ _ => rfl, d_d := fun _ => rfl,
      d_leibniz := fun a b => by rw [Int.mul_zero, Int.zero_mul]; rfl,
      eps_d := fun _ => rfl,
      iota_add := fun _ _ => rfl, iota_iota := fun _ => rfl,
      iota_leibniz := fun a b => by rw [Int.mul_zero, Int.zero_mul]; rfl,
      eps_iota := fun _ => rfl }, fun _ => rfl, fun _ h => by
      have h' : (0:Int) = 1 := h
      exact absurd h' (by decide)⟩

end C

end OMA.mo_99687_proof

namespace OMA.mo_99687_proof
open OMA.S_mo_99687

section D
variable {A : GDGA}


/-! ### finite sums -/

theorem sN_succ (n : Nat) (f : Nat → A.Carrier) : sumNat A (n+1) f = sumNat A n f + f n := rfl

theorem sN_add : ∀ (n : Nat) (f g : Nat → A.Carrier),
    sumNat A n (fun k => f k + g k) = sumNat A n f + sumNat A n g
  | 0, _, _ => by show (0 : A.Carrier) = 0 + 0; grind
  | n+1, f, g => by rw [sN_succ, sN_succ, sN_succ, sN_add n f g]; grind

theorem sN_congr : ∀ (n : Nat) (f g : Nat → A.Carrier), (∀ k, k < n → f k = g k) →
    sumNat A n f = sumNat A n g
  | 0, _, _, _ => rfl
  | n+1, f, g, H => by
    rw [sN_succ, sN_succ, sN_congr n f g (fun k hk => H k (by omega)), H n (by omega)]

theorem sN_zero : ∀ (n : Nat) (f : Nat → A.Carrier), (∀ k, k < n → f k = 0) → sumNat A n f = 0
  | 0, _, _ => rfl
  | n+1, f, H => by rw [sN_succ, sN_zero n f (fun k hk => H k (by omega)), H n (by omega)]; grind

theorem sN_front : ∀ (n : Nat) (f : Nat → A.Carrier),
    sumNat A (n+1) f = f 0 + sumNat A n (fun k => f (k+1))
  | 0, f => by show (0 : A.Carrier) + f 0 = f 0 + 0; grind
  | n+1, f => by rw [sN_succ, sN_front n f, sN_succ (n := n) (f := fun k => f (k+1))]; grind

theorem sN_hom (φ : A.Carrier → A.Carrier) (hφ : ∀ a b, φ (a + b) = φ a + φ b) :
    ∀ (n : Nat) (f : Nat → A.Carrier), φ (sumNat A n f) = sumNat A n (fun k => φ (f k))
  | 0, _ => hom0 φ hφ
  | n+1, f => by rw [sN_succ, hφ, sN_hom φ hφ n f, sN_succ]

theorem sN_neg (n : Nat) (f : Nat → A.Carrier) :
    sumNat A n (fun k => -f k) = -sumNat A n f := by
  have h := sN_add n f (fun k => -f k)
  rw [sN_zero n (fun k => f k + -f k) (fun k _ => by grind)] at h
  grind

theorem sN_tele : ∀ (n : Nat) (g : Nat → A.Carrier),
    sumNat A n (fun j => g (j+1) + -g j) = g n + -g 0
  | 0, g => by show (0 : A.Carrier) = g 0 + -g 0; grind
  | n+1, g => by rw [sN_succ, sN_tele n g]; grind

/-- extension by vanishing terms -/
theorem sN_ext (n : Nat) (f : Nat → A.Carrier) (h : f n = 0) : sumNat A (n+1) f = sumNat A n f := by
  rw [sN_succ, h]; grind

/-! ### connection lemmas -/

theorem en' (a : A.Carrier) : A.neg a = -a := rfl

theorem pw0 (a : A.Carrier) : powA A a 0 = A.one := rfl
theorem pwS (a : A.Carrier) (k : Nat) : powA A a (k+1) = A.mul (powA A a k) a := rfl

theorem basic_add (a b : A.Carrier) (ha : IsBasic A a) (hb : IsBasic A b) : IsBasic A (a + b) := by
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  refine ⟨?_, ?_⟩
  · rw [i_add', a1, b1]; ((try simp only [z', d_zero, i_zero] at *) <;> grind)
  · rw [lie_add, a2, b2]; ((try simp only [z', d_zero, i_zero] at *) <;> grind)

theorem basic_zero : IsBasic A 0 := ⟨i_zero, lie_zero⟩

theorem basic_mul (a b : A.Carrier) (ha : IsBasic A a) (hb : IsBasic A b) :
    IsBasic A (A.mul a b) := by
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  simp only [z'] at *
  refine ⟨?_, ?_⟩
  · rw [i_mul', a1, b1, zero_mul', mul_zero']; ((try simp only [z', d_zero, i_zero] at *) <;> grind)
  · rw [lie_mul, a2, b2, zero_mul', mul_zero']; ((try simp only [z', d_zero, i_zero] at *) <;> grind)

theorem basic_sum : ∀ (n : Nat) (f : Nat → A.Carrier), (∀ k, k < n → IsBasic A (f k)) →
    IsBasic A (sumNat A n f)
  | 0, _, _ => basic_zero
  | n+1, f, H => by
    rw [sN_succ]
    exact basic_add _ _ (basic_sum n f (fun k hk => H k (by omega))) (H n (by omega))

theorem basic_one : IsBasic A A.one := ⟨i_one, lie_one⟩

variable {θ : A.Carrier}

theorem F_even (hc : IsConnection A θ) : A.eps (A.d θ) = A.d θ := by
  rw [eps_d', hc.1, en', d_neg]; grind

theorem F_comm (hc : IsConnection A θ) (x : A.Carrier) : A.mul (A.d θ) x = A.mul x (A.d θ) :=
  even_comm' _ _ (F_even hc)

theorem F_basic (hc : IsConnection A θ) : IsBasic A (A.d θ) := by
  obtain ⟨_, h2, h3⟩ := hc
  have e := h3
  rw [lie', h2, d_one] at e
  simp only [z'] at *
  refine ⟨by ((try simp only [z', d_zero, i_zero] at *) <;> grind), ?_⟩
  rw [lie_d, h3, d_zero]; rfl

theorem pow_basic (hc : IsConnection A θ) : ∀ k, IsBasic A (powA A (A.d θ) k)
  | 0 => basic_one
  | k+1 => basic_mul _ _ (pow_basic hc k) (F_basic hc)

theorem d_pow (hc : IsConnection A θ) : ∀ k, A.d (powA A (A.d θ) k) = 0
  | 0 => d_one
  | k+1 => by rw [pwS, d_mul', d_pow hc k, dd', zero_mul', mul_zero']; grind

theorem shift (hc : IsConnection A θ) (x : A.Carrier) (j : Nat) :
    A.mul (A.mul (A.d θ) x) (powA A (A.d θ) j) = A.mul x (powA A (A.d θ) (j+1)) := by
  rw [F_comm hc x, A.mul_assoc, F_comm hc, pwS]

theorem T1 (hc : IsConnection A θ) (x : A.Carrier) (j : Nat) :
    A.d (A.mul (A.mul θ x) (powA A (A.d θ) j)) =
      A.mul x (powA A (A.d θ) (j+1)) + -A.mul (A.mul θ (A.d x)) (powA A (A.d θ) j) := by
  rw [d_mul', d_pow hc, mul_zero', d_mul', hc.1, en', add_mul', shift hc, neg_mul', neg_mul']
  grind

theorem T2 (hc : IsConnection A θ) (x : A.Carrier) (j : Nat) :
    A.iota (A.mul (A.mul θ x) (powA A (A.d θ) j)) =
      A.mul x (powA A (A.d θ) j) + -A.mul (A.mul θ (A.iota x)) (powA A (A.d θ) j) := by
  rw [i_mul', (pow_basic hc j).1, z', mul_zero', i_mul', hc.1, en', hc.2.1, A.one_mul, add_mul', neg_mul',
    neg_mul']
  ((try simp only [z', d_zero, i_zero] at *) <;> grind)

theorem T3 (a b : A.Carrier) (y : A.Carrier) :
    A.mul (A.mul θ (a + -b)) y = A.mul (A.mul θ a) y + -A.mul (A.mul θ b) y := by
  rw [mul_add', add_mul', mul_neg', neg_mul']

theorem horiz' (w : A.Carrier) : horiz A θ w = w + -A.mul θ (A.iota w) := rfl

theorem horiz_basic (hc : IsConnection A θ) (w : A.Carrier) (hw : IsInv A w) :
    IsBasic A (horiz A θ w) := by
  obtain ⟨h1, h2, h3⟩ := hc
  unfold IsInv at hw
  simp only [z'] at *
  refine ⟨?_, ?_⟩
  · rw [horiz', i_add', i_neg, i_mul', h2, ii', mul_zero', A.one_mul]; ((try simp only [z', d_zero, i_zero] at *) <;> grind)
  · rw [horiz', lie_add, lie_neg, lie_mul, h3, lie_i, hw, i_zero, zero_mul', mul_zero']; ((try simp only [z', d_zero, i_zero] at *) <;> grind)

theorem horiz_add (a b : A.Carrier) : horiz A θ (a + b) = horiz A θ a + horiz A θ b := by
  rw [horiz', horiz', horiz', i_add', mul_add']; grind

theorem d_horiz (hc : IsConnection A θ) (w : A.Carrier) (hw : IsInv A w) :
    A.d (horiz A θ w) = horiz A θ (A.d w) + -A.mul (A.d θ) (A.iota w) := by
  unfold IsInv at hw
  rw [lie'] at hw
  simp only [z'] at hw
  have e : A.d (A.iota w) = -A.iota (A.d w) := by grind
  rw [horiz', horiz', d_add', d_neg, d_mul', hc.1, en', e, neg_mul', mul_neg']
  grind

theorem horiz_iota (w : A.Carrier) : horiz A θ (A.iota w) = A.iota w := by
  rw [horiz', ii', mul_zero']; grind

end D

end OMA.mo_99687_proof

namespace OMA.mo_99687_proof
open OMA.S_mo_99687

section E
variable {A : GDGA} {θ : A.Carrier}

theorem pv (p : OMA.S_mo_99687.Poly A) (k : Nat) (h : k ≥ p.deg) : p.coeff k = 0 := p.vanish k h

theorem Kc (p : OMA.S_mo_99687.Poly A) (m : Nat) : (cartanHomotopy A θ p).coeff m =
    sumNat A p.deg (fun j => A.mul (A.mul θ (p.coeff (m + 1 + j))) (powA A (A.d θ) j)) := by
  show (if m < p.deg then _ else A.zero) = _
  by_cases h : m < p.deg
  · rw [if_pos h]
  · rw [if_neg h]
    symm
    apply sN_zero
    intro j _
    rw [pv p _ (by omega), mul_zero', zero_mul']

theorem Psi (p : OMA.S_mo_99687.Poly A) : cartanRetract A θ p =
    sumNat A p.deg (fun k => A.mul (horiz A θ (p.coeff k)) (powA A (A.d θ) k)) := rfl

theorem horiz_neg (a : A.Carrier) : horiz A θ (-a) = -horiz A θ a := homneg _ horiz_add a
theorem horiz_zero : horiz A θ 0 = 0 := hom0 _ horiz_add

theorem lie_term (hc : IsConnection A θ) (x : A.Carrier) (hx : IsInv A x) (j : Nat) :
    lie A (A.mul (A.mul θ x) (powA A (A.d θ) j)) = 0 := by
  unfold IsInv at hx
  rw [lie_mul, lie_mul, hc.2.2, hx, (pow_basic hc j).2]
  have e : (0 : A.Carrier) + 0 = 0 := by grind
  simp only [z', zero_mul', mul_zero', e]

theorem p3e (hc : IsConnection A θ) (p : OMA.S_mo_99687.Poly A) (hp : IsInvPoly A p) :
    A.d (cartanRetract A θ p) = cartanRetract A θ (cartanDiff A p) := by
  let P := fun k => powA A (A.d θ) k
  let G := fun k => A.mul (horiz A θ (A.d (p.coeff k))) (P k)
  let H := fun k => A.mul (A.iota (p.coeff k)) (P (k+1))
  have L : A.d (cartanRetract A θ p) = sumNat A p.deg G + -sumNat A p.deg H := by
    rw [Psi, sN_hom A.d d_add', ← sN_neg, ← sN_add]
    apply sN_congr
    intro k _
    rw [d_mul', d_pow hc, mul_zero', d_horiz hc _ (hp k), add_mul', neg_mul', shift hc]
    show _ = G k + -H k
    grind
  have R : cartanRetract A θ (cartanDiff A p) =
      G 0 + (sumNat A p.deg (fun k => G (k+1)) + -sumNat A p.deg H) := by
    rw [Psi]
    show sumNat A (p.deg + 1) _ = _
    rw [sN_front, cD0, ← sN_neg, ← sN_add]
    congr 1
    apply sN_congr
    intro k _
    rw [cDs, horiz_add, horiz_neg, horiz_iota, add_mul', neg_mul']
  have e1 : sumNat A (p.deg + 1) G = sumNat A p.deg G := by
    apply sN_ext
    show A.mul (horiz A θ (A.d (p.coeff p.deg))) (P p.deg) = 0
    rw [pv p _ (Nat.le_refl _), d_zero, horiz_zero, zero_mul']
  have e2 := sN_front p.deg G
  rw [L, R]
  grind

theorem p3f (w : A.Carrier) (hw : IsBasic A w) :
    cartanRetract A θ (cartanIncl A w) = w := by
  show A.add A.zero (A.mul (horiz A θ ((cartanIncl A w).coeff 0)) (powA A (A.d θ) 0)) = w
  rw [cI, if_pos rfl, pw0, A.mul_one, horiz', hw.1, z', mul_zero']
  exact (by grind : (0 : A.Carrier) + (w + -0) = w)

theorem p3g (hc : IsConnection A θ) (p : OMA.S_mo_99687.Poly A) (hp : IsInvPoly A p) :
    IsInvPoly A (cartanHomotopy A θ p) := by
  intro m
  rw [Kc]
  unfold IsInv
  rw [sN_hom (lie A) lie_add]
  rw [sN_zero]
  · rfl
  · intro j _
    exact lie_term hc _ (hp _) j

theorem p3h (hc : IsConnection A θ) (p : OMA.S_mo_99687.Poly A) (hp : IsInvPoly A p) (m : Nat) :
    A.add ((cartanDiff A (cartanHomotopy A θ p)).coeff m)
          ((cartanHomotopy A θ (cartanDiff A p)).coeff m) =
      gsub A ((cartanIncl A (cartanRetract A θ p)).coeff m) (p.coeff m) := by
  let P := fun k => powA A (A.d θ) k
  have Y : ∀ m, (cartanHomotopy A θ (cartanDiff A p)).coeff m =
      sumNat A (p.deg + 1) (fun j => A.mul (A.mul θ (A.d (p.coeff (m + 1 + j)))) (P j)) +
        -sumNat A (p.deg + 1) (fun j => A.mul (A.mul θ (A.iota (p.coeff (m + j)))) (P j)) := by
    intro m
    rw [Kc, ← sN_neg, ← sN_add]
    apply sN_congr
    intro j _
    rw [show m + 1 + j = (m + j) + 1 by omega, cDs, T3]
  have extb : ∀ q : Nat, sumNat A (p.deg + 1)
      (fun j => A.mul (A.mul θ (A.d (p.coeff (q + 1 + j)))) (P j)) =
      sumNat A p.deg (fun j => A.mul (A.mul θ (A.d (p.coeff (q + 1 + j)))) (P j)) := by
    intro q
    apply sN_ext
    show A.mul (A.mul θ (A.d (p.coeff (q + 1 + p.deg)))) (P p.deg) = 0
    rw [pv p _ (by omega), d_zero, mul_zero', zero_mul']
  have extc : ∀ q : Nat, sumNat A (p.deg + 1)
      (fun j => A.mul (A.mul θ (A.iota (p.coeff (q + j)))) (P j)) =
      sumNat A p.deg (fun j => A.mul (A.mul θ (A.iota (p.coeff (q + j)))) (P j)) := by
    intro q
    apply sN_ext
    show A.mul (A.mul θ (A.iota (p.coeff (q + p.deg)))) (P p.deg) = 0
    rw [pv p _ (by omega), i_zero, mul_zero', zero_mul']
  have dK : ∀ q : Nat, A.d ((cartanHomotopy A θ p).coeff q) =
      sumNat A p.deg (fun j => A.mul (p.coeff (q + 1 + j)) (P (j + 1))) +
        -sumNat A p.deg (fun j => A.mul (A.mul θ (A.d (p.coeff (q + 1 + j)))) (P j)) := by
    intro q
    rw [Kc, sN_hom A.d d_add', ← sN_neg, ← sN_add]
    apply sN_congr
    intro j _
    rw [T1 hc]
  cases m with
  | zero =>
    rw [cD0, dK, Y, extb, extc, cI, if_pos rfl, Psi]
    let e := fun k => A.mul (p.coeff k) (P k)
    let c := fun k => A.mul (A.mul θ (A.iota (p.coeff k))) (P k)
    have hPsi : sumNat A p.deg (fun k => A.mul (horiz A θ (p.coeff k)) (powA A (A.d θ) k)) =
        sumNat A p.deg e + -sumNat A p.deg c := by
      rw [← sN_neg, ← sN_add]
      apply sN_congr
      intro k _
      rw [horiz', add_mul', neg_mul']
    have ha : sumNat A p.deg (fun j => A.mul (p.coeff (0 + 1 + j)) (P (j + 1))) =
        sumNat A p.deg (fun j => e (j + 1)) := by
      apply sN_congr; intro j _; rw [show 0 + 1 + j = j + 1 by omega]
    have hc0 : sumNat A p.deg (fun j => A.mul (A.mul θ (A.iota (p.coeff (0 + j)))) (P j)) =
        sumNat A p.deg c := by
      apply sN_congr; intro j _; rw [Nat.zero_add]
    have f1 := sN_front p.deg e
    have f2 : sumNat A (p.deg + 1) e = sumNat A p.deg e := by
      apply sN_ext
      show A.mul (p.coeff p.deg) (P p.deg) = 0
      rw [pv p _ (Nat.le_refl _), zero_mul']
    have e0 : e 0 = p.coeff 0 := A.mul_one _
    rw [hPsi, ha, hc0, gsub', ea A]
    grind
  | succ m =>
    rw [cDs, dK, Y, extb, extc, cI, if_neg (Nat.succ_ne_zero m), gsub']
    let g := fun j => A.mul (p.coeff (m + 1 + j)) (P j)
    have hiK : A.iota ((cartanHomotopy A θ p).coeff m) =
        sumNat A p.deg g +
          -sumNat A p.deg (fun j => A.mul (A.mul θ (A.iota (p.coeff (m + 1 + j)))) (P j)) := by
      rw [Kc, sN_hom A.iota i_add', ← sN_neg, ← sN_add]
      apply sN_congr
      intro j _
      rw [T2 hc]
    have ha : sumNat A p.deg (fun j => A.mul (p.coeff (m + 1 + 1 + j)) (P (j + 1))) =
        sumNat A p.deg (fun j => g (j + 1)) := by
      apply sN_congr; intro j _
      show _ = A.mul (p.coeff (m + 1 + (j + 1))) (P (j + 1))
      rw [show m + 1 + 1 + j = m + 1 + (j + 1) by omega]
    have tel := sN_tele p.deg g
    have tel2 := sN_add p.deg (fun j => g (j + 1)) (fun j => -g j)
    have tel3 := sN_neg p.deg g
    have gD : g p.deg = 0 := by
      show A.mul (p.coeff (m + 1 + p.deg)) (P p.deg) = 0
      rw [pv p _ (by omega), zero_mul']
    have g0 : g 0 = p.coeff (m + 1) := A.mul_one _
    rw [ha, hiK, ea A]
    grind

theorem part3 : ∀ (A : GDGA) (θ : A.Carrier),
      IsConnection A θ →
        IsBasic A (A.d θ) ∧
        A.d (A.d θ) = A.zero ∧
        (∀ w : A.Carrier, IsInv A w → IsBasic A (horiz A θ w)) ∧
        (∀ p : OMA.S_mo_99687.Poly A, IsInvPoly A p → IsBasic A (cartanRetract A θ p)) ∧
        (∀ p : OMA.S_mo_99687.Poly A, IsInvPoly A p → A.d (cartanRetract A θ p) = cartanRetract A θ (cartanDiff A p)) ∧
        (∀ w : A.Carrier, IsBasic A w → cartanRetract A θ (cartanIncl A w) = w) ∧
        (∀ p : OMA.S_mo_99687.Poly A, IsInvPoly A p → IsInvPoly A (cartanHomotopy A θ p)) ∧
        (∀ p : OMA.S_mo_99687.Poly A, IsInvPoly A p → ∀ m : Nat,
          A.add ((cartanDiff A (cartanHomotopy A θ p)).coeff m)
                ((cartanHomotopy A θ (cartanDiff A p)).coeff m) =
          gsub A ((cartanIncl A (cartanRetract A θ p)).coeff m) (p.coeff m)) := by
  intro A θ hc
  refine ⟨F_basic hc, A.d_d θ, horiz_basic hc, fun p hp => ?_, p3e hc, p3f, p3g hc, p3h hc⟩
  rw [Psi]
  exact basic_sum _ _ (fun k _ => basic_mul _ _ (horiz_basic hc _ (hp k)) (pow_basic hc k))

end E

end OMA.mo_99687_proof

theorem OMA.solution : type_of% @OMA.S_mo_99687.main :=
  ⟨OMA.mo_99687_proof.part1, OMA.mo_99687_proof.part2, OMA.mo_99687_proof.part3,
    OMA.mo_99687_proof.part4⟩

