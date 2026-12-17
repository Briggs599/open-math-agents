import OMAStatements.S_mo_101104

/-! Own proof of mo-101104 (lane D130). The lattice is made a `grind` integer module (integer
multiples built from natural multiples) and the coefficient ring a `grind` commutative ring.
Part 1: the twisted product laws reduce, after expanding the action, to the cocycle identity
(for the inverse: `ρ(g) ω(g⁻¹, g) = ω(g, g⁻¹)`). Part 2: characters turn sums into products;
stabilized cocycle identity. Part 3: in `π(γ₁) π(γ₂)` only the index `h₂ g₃` survives (list
without duplicates containing every element); the surviving value matches `π(γ₁ γ₂)` by the
cocycle identity; the Fourier statements follow by bilinearity and interchange of finite sums;
the diagonal of `π(v, h)` vanishes unless `h = 1`. Part 4: a section would force
`2x + 1 = 0` in `ℤ`; the character only sees the first coordinate. -/

namespace OMA.D130_101104
open OMA.S_mo_101104

section Ring
variable (R : CommRing1)

theorem add_zero' (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem mul_one' (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem add_left_cancel' {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  have e : ∀ t, R.add (R.neg a) (R.add a t) = t := by
    intro t
    rw [← R.add_assoc, R.add_comm (R.neg a) a, R.add_neg, R.zero_add]
  rw [← e b, h, e c]

theorem mul_zero' (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply add_left_cancel' R (a := R.mul a R.zero)
  rw [← R.left_distrib, add_zero', add_zero']

theorem zero_mul' (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm]; exact mul_zero' R a

theorem right_distrib' (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem neg_neg' (a : R.Carrier) : R.neg (R.neg a) = a := by
  apply add_left_cancel' R (a := R.neg a)
  rw [R.add_neg, R.add_comm, R.add_neg]

theorem neg_zero' : R.neg R.zero = R.zero := by
  apply add_left_cancel' R (a := R.zero)
  rw [R.add_neg, add_zero']

theorem neg_mul' (a b : R.Carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply add_left_cancel' R (a := R.mul a b)
  rw [R.add_neg, ← right_distrib', R.add_neg, zero_mul']

/-- Natural number casts. -/
def natC : Nat → R.Carrier
  | 0 => R.zero
  | 1 => R.one
  | n + 2 => R.add (natC (n + 1)) R.one

theorem natC_succ (n : Nat) : natC R (n + 1) = R.add (natC R n) R.one := by
  cases n with
  | zero => show R.one = R.add R.zero R.one; rw [R.zero_add]
  | succ n => rfl

/-- Integer casts. -/
def intC : Int → R.Carrier
  | Int.ofNat n => natC R n
  | Int.negSucc n => R.neg (natC R (n + 1))

/-- Powers. -/
def rpowC (a : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | n + 1 => R.mul (rpowC a n) a

instance grindRing : Lean.Grind.CommRing R.Carrier where
  add := R.add
  mul := R.mul
  neg := R.neg
  sub := fun a b => R.add a (R.neg b)
  natCast := ⟨natC R⟩
  ofNat := fun n => ⟨natC R n⟩
  nsmul := ⟨fun n a => R.mul (natC R n) a⟩
  npow := ⟨fun a n => rpowC R a n⟩
  intCast := ⟨intC R⟩
  zsmul := ⟨fun z a => R.mul (intC R z) a⟩
  add_zero := add_zero' R
  add_comm := R.add_comm
  add_assoc := R.add_assoc
  mul_assoc := R.mul_assoc
  mul_one := mul_one' R
  one_mul := R.one_mul
  left_distrib := R.left_distrib
  right_distrib := right_distrib' R
  zero_mul := zero_mul' R
  mul_zero := mul_zero' R
  pow_zero := fun a => rfl
  pow_succ := fun a n => rfl
  ofNat_succ := fun n => natC_succ R n
  neg_add_cancel := fun a => by
    show R.add (R.neg a) a = R.zero
    rw [R.add_comm]; exact R.add_neg a
  sub_eq_add_neg := fun a b => rfl
  neg_zsmul := fun i a => by
    show R.mul (intC R (-i)) a = R.neg (R.mul (intC R i) a)
    rw [← neg_mul' R]
    congr 1
    rcases i with n | n
    · cases n with
      | zero => show R.zero = R.neg R.zero; rw [neg_zero']
      | succ n => rfl
    · show natC R (n + 1) = R.neg (R.neg (natC R (n + 1)))
      rw [neg_neg']
  intCast_neg := fun i => by
    show intC R (-i) = R.neg (intC R i)
    rcases i with n | n
    · cases n with
      | zero => show R.zero = R.neg R.zero; rw [neg_zero']
      | succ n => rfl
    · show natC R (n + 1) = R.neg (R.neg (natC R (n + 1)))
      rw [neg_neg']
  mul_comm := R.mul_comm

theorem add_eq (a b : R.Carrier) : R.add a b = a + b := rfl
theorem mul_eq (a b : R.Carrier) : R.mul a b = a * b := rfl
theorem one_eq : R.one = (1 : R.Carrier) := rfl
theorem zero_eq' : R.zero = (0 : R.Carrier) := rfl

end Ring

section Lat
variable (L : OMA.S_mo_101104.Lattice)

instance latZero : Zero L.Carrier := ⟨L.zero⟩
instance latAdd : Add L.Carrier := ⟨L.add⟩
instance latNeg : Neg L.Carrier := ⟨L.neg⟩
instance latSub : Sub L.Carrier := ⟨fun a b => L.add a (L.neg b)⟩

theorem l_add_zero (a : L.Carrier) : L.add a L.zero = a := by
  rw [L.add_comm, L.zero_add]

instance latACG : Lean.Grind.AddCommGroup L.Carrier where
  add_zero := l_add_zero L
  add_comm := L.add_comm
  add_assoc := L.add_assoc
  neg_add_cancel := fun a => by
    show L.add (L.neg a) a = L.zero
    rw [L.add_comm, L.add_neg]
  sub_eq_add_neg := fun _ _ => rfl

theorem ladd (a b : L.Carrier) : L.add a b = a + b := rfl
theorem lneg (a : L.Carrier) : L.neg a = -a := rfl
theorem lzero : L.zero = (0 : L.Carrier) := rfl

/-- Natural multiples. -/
def ns : Nat → L.Carrier → L.Carrier
  | 0, _ => 0
  | n + 1, a => ns n a + a

theorem ns_add (a : L.Carrier) : ∀ p q : Nat, ns L (p + q) a = ns L p a + ns L q a
  | p, 0 => by
    show ns L p a = ns L p a + 0
    rw [Lean.Grind.AddCommMonoid.add_zero]
  | p, q + 1 => by
    show ns L (p + q) a + a = ns L p a + (ns L q a + a)
    rw [ns_add a p q, Lean.Grind.AddCommMonoid.add_assoc]

theorem g_cancel {x y z : L.Carrier} (h : x + y = x + z) : y = z := by
  have e : ∀ t : L.Carrier, -x + (x + t) = t := by
    intro t
    rw [← Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommGroup.neg_add_cancel,
      Lean.Grind.AddCommMonoid.add_comm, Lean.Grind.AddCommMonoid.add_zero]
  rw [← e y, h, e z]

theorem g_neg_add (x y : L.Carrier) : -(x + y) = -x + -y := by
  apply g_cancel L (x := x + y)
  have e1 : (x + y) + -(x + y) = 0 := by
    rw [Lean.Grind.AddCommMonoid.add_comm, Lean.Grind.AddCommGroup.neg_add_cancel]
  have hyy : y + -y = 0 := by
    rw [Lean.Grind.AddCommMonoid.add_comm, Lean.Grind.AddCommGroup.neg_add_cancel]
  have hxx : x + -x = 0 := by
    rw [Lean.Grind.AddCommMonoid.add_comm, Lean.Grind.AddCommGroup.neg_add_cancel]
  have e2 : (x + y) + (-x + -y) = 0 :=
    calc (x + y) + (-x + -y) = x + (y + (-y + -x)) := by
          rw [Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm (-x) (-y)]
      _ = x + ((y + -y) + -x) := by rw [← Lean.Grind.AddCommMonoid.add_assoc y]
      _ = 0 := by
          rw [hyy, Lean.Grind.AddCommMonoid.add_comm 0, Lean.Grind.AddCommMonoid.add_zero, hxx]
  rw [e1, e2]

theorem g_neg_zero : -(0 : L.Carrier) = 0 := by
  have := Lean.Grind.AddCommGroup.neg_add_cancel (0 : L.Carrier)
  rw [Lean.Grind.AddCommMonoid.add_zero] at this
  exact this

/-- The difference `x - y` is determined by `x + y'` for a balancing pair. -/
theorem g_diff {x y x' y' : L.Carrier} (h : x + y' = x' + y) : x + -y = x' + -y' := by
  apply g_cancel L (x := y + y')
  have e1 : (y + y') + (x + -y) = x + y' := by
    rw [Lean.Grind.AddCommMonoid.add_comm, Lean.Grind.AddCommMonoid.add_assoc,
      ← Lean.Grind.AddCommMonoid.add_assoc (-y), Lean.Grind.AddCommGroup.neg_add_cancel,
      Lean.Grind.AddCommMonoid.add_comm 0, Lean.Grind.AddCommMonoid.add_zero]
  have e2 : (y + y') + (x' + -y') = x' + y := by
    rw [Lean.Grind.AddCommMonoid.add_comm, Lean.Grind.AddCommMonoid.add_comm y y',
      Lean.Grind.AddCommMonoid.add_assoc, ← Lean.Grind.AddCommMonoid.add_assoc (-y'),
      Lean.Grind.AddCommGroup.neg_add_cancel, Lean.Grind.AddCommMonoid.add_comm 0,
      Lean.Grind.AddCommMonoid.add_zero]
  rw [e1, e2, h]

/-- Integer multiples. -/
def zs (z : Int) (a : L.Carrier) : L.Carrier := ns L z.toNat a + -(ns L (-z).toNat a)

instance latNS : SMul Nat L.Carrier := ⟨fun n a => ns L n a⟩
instance latZS : SMul Int L.Carrier := ⟨fun z a => zs L z a⟩

instance latIM : Lean.Grind.IntModule L.Carrier where
  zero_zsmul := fun a => by
    show ns L 0 a + -(ns L 0 a) = 0
    show (0 : L.Carrier) + -0 = 0
    rw [g_neg_zero, Lean.Grind.AddCommMonoid.add_zero]
  one_zsmul := fun a => by
    show ns L 1 a + -(ns L 0 a) = a
    show ((0 : L.Carrier) + a) + -0 = a
    rw [g_neg_zero, Lean.Grind.AddCommMonoid.add_zero, Lean.Grind.AddCommMonoid.add_comm,
      Lean.Grind.AddCommMonoid.add_zero]
  add_zsmul := fun n m a => by
    show zs L (n + m) a = zs L n a + zs L m a
    unfold zs
    have e : zs L n a + zs L m a =
        ns L (n.toNat + m.toNat) a + -(ns L ((-n).toNat + (-m).toNat) a) := by
      unfold zs
      rw [ns_add, ns_add, g_neg_add]
      rw [Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_assoc]
      congr 1
      rw [← Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm _ (ns L _ a),
        Lean.Grind.AddCommMonoid.add_assoc]
    unfold zs at e
    rw [e]
    apply g_diff
    rw [← ns_add, ← ns_add]
    congr 1
    omega
  zsmul_natCast_eq_nsmul := fun n a => by
    show ns L (n : Int).toNat a + -(ns L (-(n : Int)).toNat a) = ns L n a
    have h1 : (n : Int).toNat = n := Int.toNat_natCast n
    have h2 : (-(n : Int)).toNat = 0 := by omega
    rw [h1, h2]
    show ns L n a + -0 = ns L n a
    rw [g_neg_zero, Lean.Grind.AddCommMonoid.add_zero]

end Lat

section Grp
variable (G : FinGroup)

theorem inv_unique {a b : G.Carrier} (h : G.mul a b = G.one) : a = G.inv b := by
  rw [← G.mul_one a, ← G.mul_inv b, ← G.mul_assoc, h, G.one_mul]

theorem inv_inv' (a : G.Carrier) : G.inv (G.inv a) = a :=
  (inv_unique G (G.mul_inv a)).symm

theorem mul_left_cancel' {a b c : G.Carrier} (h : G.mul a b = G.mul a c) : b = c := by
  rw [← G.one_mul b, ← G.inv_mul a, G.mul_assoc, h, ← G.mul_assoc, G.inv_mul, G.one_mul]

end Grp

theorem act_neg (D : CrystData) (g : D.G.Carrier) (u : D.L.Carrier) :
    D.act g (D.L.neg u) = D.L.neg (D.act g u) := by
  have h : D.L.add (D.act g u) (D.act g (D.L.neg u)) = D.L.zero := by
    rw [← D.act_add, D.L.add_neg, D.act_zero]
  simp only [ladd, lneg, lzero] at h ⊢
  grind

theorem part1 : ∀ (D : CrystData),
      (∀ x y z : CrystElem D, crystMul D (crystMul D x y) z = crystMul D x (crystMul D y z)) ∧
      (∀ x : CrystElem D, crystMul D (crystOne D) x = x ∧ crystMul D x (crystOne D) = x) ∧
      (∀ x : CrystElem D, crystMul D (crystInv D x) x = crystOne D ∧
        crystMul D x (crystInv D x) = crystOne D) ∧
      (∀ u v, crystEmbed D (D.L.add u v) = crystMul D (crystEmbed D u) (crystEmbed D v)) ∧
      (∀ (x : CrystElem D) (u : D.L.Carrier),
        crystMul D (crystMul D x (crystEmbed D u)) (crystInv D x) =
          crystEmbed D (D.act x.2 u)) ∧
      (∀ x : CrystElem D, crystProj D x = D.G.one ↔ ∃ u, x = crystEmbed D u) := by
  intro D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨v1, g1⟩ ⟨v2, g2⟩ ⟨v3, g3⟩
    simp only [crystMul]
    rw [D.G.mul_assoc]
    congr 1
    have c := D.cocycle_id g1 g2 g3
    rw [D.act_add, D.act_add, D.act_mul]
    simp only [ladd] at c ⊢
    grind
  · rintro ⟨v, g⟩
    constructor
    · simp only [crystMul, crystOne]
      rw [D.G.one_mul, D.act_one, D.cocycle_one_left]
      simp only [ladd, lzero]
      congr 1
      grind
    · simp only [crystMul, crystOne]
      rw [D.G.mul_one, D.act_zero, D.cocycle_one_right]
      simp only [ladd, lzero]
      congr 1
      grind
  · rintro ⟨v, g⟩
    constructor
    · simp only [crystMul, crystInv, crystOne]
      rw [D.G.inv_mul]
      simp only [ladd, lneg, lzero]
      congr 1
      grind
    · simp only [crystMul, crystInv, crystOne]
      rw [D.G.mul_inv]
      congr 1
      have c := D.cocycle_id g (D.G.inv g) g
      rw [D.G.inv_mul, D.G.mul_inv, D.cocycle_one_right, D.cocycle_one_left] at c
      rw [D.act_add, act_neg, act_neg, ← D.act_mul, D.G.mul_inv, D.act_one]
      simp only [ladd, lneg, lzero] at c ⊢
      grind
  · intro u v
    simp only [crystMul, crystEmbed]
    rw [D.G.one_mul, D.act_one, D.cocycle_one_left]
    simp only [ladd, lzero]
    congr 1
    grind
  · rintro ⟨v, g⟩ u
    simp only [crystMul, crystEmbed, crystInv]
    rw [D.G.mul_one, D.cocycle_one_right, D.G.mul_inv]
    congr 1
    have c := D.cocycle_id g (D.G.inv g) g
    rw [D.G.inv_mul, D.G.mul_inv, D.cocycle_one_right, D.cocycle_one_left] at c
    rw [D.act_add, act_neg, act_neg, ← D.act_mul, D.G.mul_inv, D.act_one]
    simp only [ladd, lneg, lzero] at c ⊢
    grind
  · rintro ⟨v, g⟩
    constructor
    · intro h
      exact ⟨v, by simp only [crystProj] at h; rw [h]; rfl⟩
    · rintro ⟨u, hu⟩
      rw [hu]
      rfl

theorem part2 : ∀ (D : CrystData) (R : CommRing1) (χ : LatChar D.L R),
      (∀ g u v, charActVal D R g χ (D.L.add u v) =
        R.mul (charActVal D R g χ u) (charActVal D R g χ v)) ∧
      (∀ g₁ g₂ v, charActVal D R (D.G.mul g₁ g₂) χ v =
        charActVal D R g₂ χ (D.act (D.G.inv g₁) v)) ∧
      (∀ v, charActVal D R D.G.one χ v = χ.val v) ∧
      (∀ g, mackeyCocycle D R χ D.G.one g = R.one ∧ mackeyCocycle D R χ g D.G.one = R.one) ∧
      (∀ g₁ g₂ g₃,
        (∀ v, charActVal D R (D.G.inv g₁) χ v = χ.val v) →
        R.mul (mackeyCocycle D R χ g₂ g₃) (mackeyCocycle D R χ g₁ (D.G.mul g₂ g₃)) =
        R.mul (mackeyCocycle D R χ (D.G.mul g₁ g₂) g₃) (mackeyCocycle D R χ g₁ g₂)) := by
  intro D R χ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g u v
    simp only [charActVal]
    rw [D.act_add, χ.val_add]
  · intro g₁ g₂ v
    simp only [charActVal]
    rw [← D.act_mul]
    congr 2
    symm
    apply inv_unique D.G
    rw [D.G.mul_assoc, ← D.G.mul_assoc (D.G.inv g₁), D.G.inv_mul, D.G.one_mul, D.G.inv_mul]
  · intro v
    simp only [charActVal]
    have : D.G.inv D.G.one = D.G.one := (inv_unique D.G (D.G.mul_one D.G.one)).symm
    rw [this, D.act_one]
  · intro g
    simp only [mackeyCocycle]
    rw [D.cocycle_one_left, D.cocycle_one_right, χ.val_zero]
    exact ⟨rfl, rfl⟩
  · intro g₁ g₂ g₃ hst
    simp only [mackeyCocycle]
    rw [← χ.val_add, ← χ.val_add, ← D.cocycle_id]
    rw [χ.val_add, χ.val_add]
    have := hst (D.cocycle g₂ g₃)
    simp only [charActVal] at this
    rw [inv_inv'] at this
    rw [this]

section Sums
variable (R : CommRing1)

theorem foldl_acc {α : Type} (f : α → R.Carrier) : ∀ (l : List α) (a : R.Carrier),
    l.foldl (fun acc x => R.add acc (f x)) a = R.add a (sumList R l f)
  | [], a => (add_zero' R a).symm
  | x :: l, a => by
    show l.foldl _ (R.add a (f x)) = R.add a (l.foldl _ (R.add R.zero (f x)))
    rw [foldl_acc f l, foldl_acc f l (R.add R.zero (f x))]
    simp only [add_eq, zero_eq']; grind

theorem sl_cons {α : Type} (f : α → R.Carrier) (x : α) (l : List α) :
    sumList R (x :: l) f = R.add (f x) (sumList R l f) := by
  show l.foldl _ (R.add R.zero (f x)) = _
  rw [foldl_acc, R.zero_add]

theorem sl_nil {α : Type} (f : α → R.Carrier) : sumList R [] f = R.zero := rfl

theorem sl_append {α : Type} (f : α → R.Carrier) (l₁ l₂ : List α) :
    sumList R (l₁ ++ l₂) f = R.add (sumList R l₁ f) (sumList R l₂ f) := by
  induction l₁ with
  | nil => rw [List.nil_append, sl_nil, R.zero_add]
  | cons x l ih => rw [List.cons_append, sl_cons, sl_cons, ih, R.add_assoc]

theorem sl_add {α : Type} (f g : α → R.Carrier) (l : List α) :
    sumList R l (fun x => R.add (f x) (g x)) = R.add (sumList R l f) (sumList R l g) := by
  induction l with
  | nil => rw [sl_nil, sl_nil, sl_nil, R.zero_add]
  | cons x l ih =>
    rw [sl_cons, sl_cons, sl_cons, ih]
    simp only [add_eq]; grind

theorem sl_zero {α : Type} (l : List α) : sumList R l (fun _ => R.zero) = R.zero := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [sl_cons, ih, R.zero_add]

theorem sl_mul_left {α : Type} (f : α → R.Carrier) (r : R.Carrier) (l : List α) :
    R.mul r (sumList R l f) = sumList R l (fun x => R.mul r (f x)) := by
  induction l with
  | nil => rw [sl_nil, sl_nil, mul_zero']
  | cons x l ih => rw [sl_cons, sl_cons, R.left_distrib, ih]

theorem sl_mul_right {α : Type} (f : α → R.Carrier) (r : R.Carrier) (l : List α) :
    R.mul (sumList R l f) r = sumList R l (fun x => R.mul (f x) r) := by
  rw [R.mul_comm, sl_mul_left]
  simp only [R.mul_comm r]

theorem sl_swap {α β : Type} (F : α → β → R.Carrier) (l₁ : List α) (l₂ : List β) :
    sumList R l₁ (fun a => sumList R l₂ (fun b => F a b)) =
      sumList R l₂ (fun b => sumList R l₁ (fun a => F a b)) := by
  induction l₁ with
  | nil => rw [sl_nil]; exact (sl_zero R l₂).symm
  | cons x l ih =>
    rw [sl_cons, ih]
    simp only [sl_cons]
    rw [sl_add]

theorem sl_flatMap {α β : Type} (f : β → R.Carrier) (g : α → List β) (l : List α) :
    sumList R (l.flatMap g) f = sumList R l (fun a => sumList R (g a) f) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, sl_append, ih, sl_cons]

theorem sl_map {α β : Type} (f : β → R.Carrier) (h : α → β) (l : List α) :
    sumList R (l.map h) f = sumList R l (fun a => f (h a)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, sl_cons, sl_cons, ih]

theorem sl_congr {α : Type} (f g : α → R.Carrier) :
    ∀ (l : List α), (∀ y, y ∈ l → f y = g y) → sumList R l f = sumList R l g
  | [], _ => rfl
  | x :: l, h => by
    rw [sl_cons, sl_cons, h x (List.Mem.head _),
      sl_congr f g l (fun y hy => h y (List.Mem.tail _ hy))]

theorem sl_single {α : Type} [DecidableEq α] (F : α → R.Carrier) (c : α) :
    ∀ (l : List α), l.Nodup → c ∈ l → sumList R l (fun x => if x = c then F x else R.zero) = F c
  | [], _, hc => absurd hc (List.not_mem_nil)
  | x :: l, hnd, hc => by
    rw [List.nodup_cons] at hnd
    rw [sl_cons]
    by_cases hx : x = c
    · subst hx
      rw [if_pos rfl, sl_congr R _ (fun _ => R.zero) l (fun y hy => if_neg (fun e => by
        subst e; exact hnd.1 hy)), sl_zero, add_zero']
    · rw [if_neg hx, R.zero_add]
      have hc' : c ∈ l := by
        cases hc with
        | head => exact absurd rfl hx
        | tail _ h => exact h
      exact sl_single F c l hnd.2 hc'

end Sums

section P3
variable (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)

theorem ind_one (g₁ g₂ : D.G.Carrier) :
    inducedMat D R χ (crystOne D) g₁ g₂ = matId D R g₁ g₂ := by
  letI : DecidableEq D.G.Carrier := D.G.decEq
  show (if g₁ = D.G.mul D.G.one g₂ then
      χ.val (D.act (D.G.inv g₁) (D.L.add D.L.zero (D.cocycle D.G.one g₂))) else R.zero) =
    (if g₁ = g₂ then R.one else R.zero)
  by_cases h : g₁ = g₂
  · rw [if_pos (by rw [D.G.one_mul]; exact h), if_pos h, D.cocycle_one_left, D.L.zero_add,
      D.act_zero, χ.val_zero]
  · rw [if_neg (by rw [D.G.one_mul]; exact h), if_neg h]

theorem ind_hom (γ₁ γ₂ : CrystElem D) (g₁ g₃ : D.G.Carrier) :
    inducedMat D R χ (crystMul D γ₁ γ₂) g₁ g₃ =
      matMul D R (inducedMat D R χ γ₁) (inducedMat D R χ γ₂) g₁ g₃ := by
  obtain ⟨v₁, h₁⟩ := γ₁
  obtain ⟨v₂, h₂⟩ := γ₂
  letI : DecidableEq D.G.Carrier := D.G.decEq
  simp only [matMul]
  have hterm : (fun g₂ => R.mul (inducedMat D R χ (v₁, h₁) g₁ g₂)
      (inducedMat D R χ (v₂, h₂) g₂ g₃)) = fun g₂ => if g₂ = D.G.mul h₂ g₃ then
        R.mul (inducedMat D R χ (v₁, h₁) g₁ g₂)
          (χ.val (D.act (D.G.inv g₂) (D.L.add v₂ (D.cocycle h₂ g₃)))) else R.zero := by
    funext g₂
    rw [show inducedMat D R χ (v₂, h₂) g₂ g₃ = if g₂ = D.G.mul h₂ g₃ then
      χ.val (D.act (D.G.inv g₂) (D.L.add v₂ (D.cocycle h₂ g₃))) else R.zero from rfl]
    by_cases hg : g₂ = D.G.mul h₂ g₃
    · rw [if_pos hg, if_pos hg]
    · rw [if_neg hg, if_neg hg, mul_zero']
  rw [hterm, sl_single R _ _ D.G.elems D.G.nodup (D.G.complete _)]
  show (if g₁ = D.G.mul (D.G.mul h₁ h₂) g₃ then χ.val (D.act (D.G.inv g₁)
      (D.L.add (D.L.add (D.L.add v₁ (D.act h₁ v₂)) (D.cocycle h₁ h₂))
        (D.cocycle (D.G.mul h₁ h₂) g₃))) else R.zero) =
    R.mul (if g₁ = D.G.mul h₁ (D.G.mul h₂ g₃) then χ.val (D.act (D.G.inv g₁)
      (D.L.add v₁ (D.cocycle h₁ (D.G.mul h₂ g₃)))) else R.zero)
      (χ.val (D.act (D.G.inv (D.G.mul h₂ g₃)) (D.L.add v₂ (D.cocycle h₂ g₃))))
  by_cases hc : g₁ = D.G.mul h₁ (D.G.mul h₂ g₃)
  · have hc' : g₁ = D.G.mul (D.G.mul h₁ h₂) g₃ := hc.trans (D.G.mul_assoc _ _ _).symm
    rw [if_pos hc', if_pos hc, ← χ.val_add]
    congr 1
    have hinv : D.G.inv (D.G.mul h₂ g₃) = D.G.mul (D.G.inv g₁) h₁ := by
      symm
      apply inv_unique D.G
      rw [D.G.mul_assoc, ← hc, D.G.inv_mul]
    rw [hinv, D.act_mul, ← D.act_add]
    congr 1
    have c := D.cocycle_id h₁ h₂ g₃
    rw [D.act_add]
    simp only [ladd] at c ⊢
    grind
  · have hc' : ¬ g₁ = D.G.mul (D.G.mul h₁ h₂) g₃ := fun e =>
      hc (e.trans (D.G.mul_assoc _ _ _))
    rw [if_neg hc', if_neg hc, zero_mul']

theorem ft_conv (f₁ f₂ : GroupAlg D R) (g₁ g₃ : D.G.Carrier) :
    fourierTransform D R χ (convAlg D R f₁ f₂) g₁ g₃ =
      matMul D R (fourierTransform D R χ f₁) (fourierTransform D R χ f₂) g₁ g₃ := by
  simp only [fourierTransform, convAlg]
  rw [sl_flatMap]
  simp only [sl_map, ind_hom]
  simp only [matMul, fourierTransform, sl_mul_left, sl_mul_right]
  symm
  rw [sl_swap R _ D.G.elems f₂]
  simp only [sl_swap R _ D.G.elems f₁]
  rw [sl_swap R _ f₂ f₁]
  congr 1
  funext t₁
  congr 1
  funext t₂
  congr 1
  funext g₂
  simp only [mul_eq]
  grind

theorem ft_trace (f : GroupAlg D R) :
    matTrace D R (fourierTransform D R χ f) =
      sumList R D.G.elems (fun g =>
        sumList R f (fun t =>
          letI : DecidableEq D.G.Carrier := D.G.decEq
          if t.2.2 = D.G.one then R.mul t.1 (charActVal D R g χ t.2.1) else R.zero)) := by
  simp only [matTrace, fourierTransform]
  congr 1
  funext g
  congr 1
  funext t
  obtain ⟨c, v, h⟩ := t
  letI : DecidableEq D.G.Carrier := D.G.decEq
  show R.mul c (if g = D.G.mul h g then χ.val (D.act (D.G.inv g) (D.L.add v (D.cocycle h g)))
      else R.zero) = (if h = D.G.one then R.mul c (charActVal D R g χ v) else R.zero)
  by_cases hh : h = D.G.one
  · subst hh
    rw [if_pos (D.G.one_mul g).symm, if_pos rfl, D.cocycle_one_left, l_add_zero]
    rfl
  · have hne : ¬ g = D.G.mul h g := fun e => hh (by
      have e2 := congrArg (fun x => D.G.mul x (D.G.inv g)) e
      rw [D.G.mul_assoc, D.G.mul_inv, D.G.mul_one] at e2
      exact e2.symm)
    rw [if_neg hne, if_neg hh, mul_zero']

end P3

theorem part4 :
    ((¬ ∃ s : Bool → CrystElem crystPG,
        (∀ g, crystProj crystPG (s g) = g) ∧
        (∀ g₁ g₂, s (grpZ2.mul g₁ g₂) = crystMul crystPG (s g₁) (s g₂))) ∧
      (∀ g v, charActVal crystPG ringInt g charPG v = charPG.val v) ∧
      (mackeyCocycle crystPG ringInt charPG true true = (-1 : Int))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs1, hs2⟩
    have ht := hs1 true
    have hf := hs1 false
    have e1 : s false = crystMul crystPG (s true) (s true) := hs2 true true
    have e2 : s false = crystMul crystPG (s false) (s false) := hs2 false false
    generalize s true = T at e1 ht
    generalize s false = F at e1 e2 hf
    obtain ⟨⟨a, b⟩, gt⟩ := T
    obtain ⟨⟨c, d⟩, gf⟩ := F
    simp only [crystProj] at ht hf
    subst ht
    subst hf
    have k1 := congrArg (fun p => p.1.1) e1
    have k2 := congrArg (fun p => p.1.1) e2
    change c = a + a + 1 at k1
    change c = c + c + 0 at k2
    omega
  · intro g v
    cases g <;> rfl
  · decide

end OMA.D130_101104

theorem OMA.solution : type_of% @OMA.S_mo_101104.main :=
  ⟨OMA.D130_101104.part1, OMA.D130_101104.part2,
    fun D R χ => ⟨OMA.D130_101104.ind_one D R χ, OMA.D130_101104.ind_hom D R χ,
      OMA.D130_101104.ft_conv D R χ, OMA.D130_101104.ft_trace D R χ⟩,
    OMA.D130_101104.part4⟩
