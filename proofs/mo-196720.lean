import OMAStatements.S_mo_196720

namespace OMA.S_mo_196720

/-! ## integer polynomial facts -/

theorem lt_pow_two_le (b : Nat) (hb : 2 ≤ b) : ∀ n : Nat, n < b ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have : b ^ n * 2 ≤ b ^ n * b := Nat.mul_le_mul_left _ hb
    omega

theorem vanish (b : Nat) (hb : 2 ≤ b) : ∀ P : IntPoly,
    (∀ r : Nat, 1 ≤ r → polyEval P (Int.ofNat (b ^ r)) = 0) → ∀ i, polyCoeff P i = 0 := by
  intro P
  induction P with
  | nil => intro _ i; cases i <;> rfl
  | cons c cs ih =>
    intro h
    have hc : c = 0 := by
      have hr := h (c.natAbs + 1) (by omega)
      have hdvd : (Int.ofNat (b ^ (c.natAbs + 1))) ∣ c := by
        refine ⟨-polyEval cs (Int.ofNat (b ^ (c.natAbs + 1))), ?_⟩
        show c = Int.ofNat (b ^ (c.natAbs + 1)) * -polyEval cs (Int.ofNat (b ^ (c.natAbs + 1)))
        have e : c + Int.ofNat (b ^ (c.natAbs + 1)) * polyEval cs (Int.ofNat (b ^ (c.natAbs + 1))) = 0 := hr
        rw [Int.mul_neg]
        omega
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
      show c.natAbs < b ^ (c.natAbs + 1)
      have := lt_pow_two_le b hb (c.natAbs + 1)
      omega
    have hcs : ∀ r : Nat, 1 ≤ r → polyEval cs (Int.ofNat (b ^ r)) = 0 := by
      intro r hr
      have e : c + Int.ofNat (b ^ r) * polyEval cs (Int.ofNat (b ^ r)) = 0 := h r hr
      rw [hc, Int.zero_add] at e
      rcases Int.mul_eq_zero.mp e with h1 | h1
      · exfalso
        have : 0 < b ^ r := Nat.pow_pos (by omega)
        have h2 : (b ^ r : Nat) = 0 := Int.ofNat.inj h1
        omega
      · exact h1
    intro i
    cases i with
    | zero => exact hc
    | succ i => exact ih hcs i

theorem eval_zero_of_coeff : ∀ P : IntPoly, (∀ i, polyCoeff P i = 0) → ∀ x, polyEval P x = 0 := by
  intro P
  induction P with
  | nil => intro _ x; rfl
  | cons c cs ih =>
    intro h x
    show c + x * polyEval cs x = 0
    have hc : c = 0 := h 0
    rw [hc, ih (fun i => h (i + 1)) x]
    simp

def polyDiff : IntPoly → IntPoly → IntPoly
  | [], Q => Q.map (fun d => -d)
  | c :: cs, Q => (c - Q.headD 0) :: polyDiff cs Q.tail

theorem negMap_eval : ∀ Q : IntPoly, ∀ x, polyEval (Q.map (fun d => -d)) x = -polyEval Q x
  | [], x => rfl
  | d :: ds, x => by
    show -d + x * polyEval (ds.map (fun d => -d)) x = -(d + x * polyEval ds x)
    rw [negMap_eval ds x, Int.mul_neg]
    omega

theorem negMap_coeff : ∀ Q : IntPoly, ∀ i, polyCoeff (Q.map (fun d => -d)) i = -polyCoeff Q i
  | [], i => by cases i <;> rfl
  | d :: ds, i => by
    cases i with
    | zero => rfl
    | succ i => exact negMap_coeff ds i

theorem polyDiff_eval : ∀ P Q : IntPoly, ∀ x, polyEval (polyDiff P Q) x = polyEval P x - polyEval Q x
  | [], Q, x => by
    show polyEval (Q.map (fun d => -d)) x = 0 - polyEval Q x
    rw [negMap_eval]; omega
  | c :: cs, [], x => by
    show (c - 0) + x * polyEval (polyDiff cs []) x = (c + x * polyEval cs x) - 0
    rw [polyDiff_eval cs [] x]
    show (c - 0) + x * (polyEval cs x - 0) = c + x * polyEval cs x - 0
    simp
  | c :: cs, d :: ds, x => by
    show (c - d) + x * polyEval (polyDiff cs ds) x = (c + x * polyEval cs x) - (d + x * polyEval ds x)
    rw [polyDiff_eval cs ds x, Int.mul_sub]
    omega

theorem polyDiff_coeff : ∀ P Q : IntPoly, ∀ i, polyCoeff (polyDiff P Q) i = polyCoeff P i - polyCoeff Q i
  | [], Q, i => by
    show polyCoeff (Q.map (fun d => -d)) i = polyCoeff [] i - polyCoeff Q i
    rw [negMap_coeff]
    cases i <;> (show _ = 0 - _; omega)
  | c :: cs, [], i => by
    cases i with
    | zero => show c - 0 = c - 0; rfl
    | succ i =>
      show polyCoeff (polyDiff cs []) i = polyCoeff cs i - polyCoeff [] (i + 1)
      rw [polyDiff_coeff cs [] i]
      cases i <;> rfl
  | c :: cs, d :: ds, i => by
    cases i with
    | zero => rfl
    | succ i => exact polyDiff_coeff cs ds i

def pp2 (r : Nat) (hr : 1 ≤ r) : PrimePower :=
  ⟨2, r, ⟨by omega, fun d h1 h2 => by omega⟩, hr⟩

theorem prime5 : IsPrimeNat 5 := by
  refine ⟨by omega, fun d h1 h2 => ?_⟩
  have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem prime3 : IsPrimeNat 3 := by
  refine ⟨by omega, fun d h1 h2 => ?_⟩
  have : d = 2 := by omega
  subst this; decide

theorem polyEq_of_eval (P Q : IntPoly)
    (h : ∀ q : PrimePower, polyEval P (Int.ofNat q.val) = polyEval Q (Int.ofNat q.val)) : PolyEq P Q := by
  have hv := vanish 2 (by omega) (polyDiff P Q) (fun r hr => by
    rw [polyDiff_eval]
    have this : polyEval P (Int.ofNat (2 ^ r)) = polyEval Q (Int.ofNat (2 ^ r)) := h (pp2 r hr)
    rw [this]
    simp)
  intro i
  have := hv i
  rw [polyDiff_coeff] at this
  omega

theorem pillar2a : ∀ P : IntPoly, (∀ q : PrimePower, polyEval P (Int.ofNat q.val) = 0) → PolyEq P [] := by
  intro P h
  exact polyEq_of_eval P [] (fun q => by rw [h q]; rfl)

theorem pillar2c : ¬ ∃ P : IntPoly, ∀ q : PrimePower, polyEval P (Int.ofNat q.val) = gaussPtCount q := by
  rintro ⟨P, hP⟩
  have h5 : ∀ r : Nat, 1 ≤ r → polyEval P (Int.ofNat (5 ^ r)) = 2 := by
    intro r hr
    have this : polyEval P (Int.ofNat (5 ^ r)) = gaussPtCount ⟨5, r, prime5, hr⟩ := hP ⟨5, r, prime5, hr⟩
    rw [this]
    show gaussPtCount ⟨5, r, prime5, hr⟩ = 2
    unfold gaussPtCount PrimePower.val
    have m2 : 5 ^ r % 2 = 1 := by rw [Nat.pow_mod]; simp
    have m4 : 5 ^ r % 4 = 1 := by rw [Nat.pow_mod]; simp
    simp [m2, m4]
  cases P with
  | nil =>
    have := h5 1 (by omega)
    simp [polyEval] at this
  | cons c cs =>
    have hv := vanish 5 (by omega) ((c - 2) :: cs) (fun r hr => by
      have e : c + Int.ofNat (5 ^ r) * polyEval cs (Int.ofNat (5 ^ r)) = 2 := h5 r hr
      show (c - 2) + Int.ofNat (5 ^ r) * polyEval cs (Int.ofNat (5 ^ r)) = 0
      omega)
    have hc : c - 2 = 0 := hv 0
    have hcs : ∀ x, polyEval cs x = 0 := eval_zero_of_coeff cs (fun i => hv (i + 1))
    have h3 := hP ⟨3, 1, prime3, by omega⟩
    have e : c + Int.ofNat (3 ^ 1) * polyEval cs (Int.ofNat (3 ^ 1)) = gaussPtCount ⟨3, 1, prime3, by omega⟩ := h3
    rw [hcs] at e
    unfold gaussPtCount PrimePower.val at e
    simp at e
    omega

theorem cr_mul_zero {R : Type} (CR : CommRingData R) (a : R) : CR.mul a CR.zero = CR.zero := by
  have h1 : CR.mul a (CR.add CR.zero CR.zero) = CR.add (CR.mul a CR.zero) (CR.mul a CR.zero) :=
    CR.left_distrib a CR.zero CR.zero
  rw [CR.zero_add] at h1
  have h2 := congrArg (CR.add (CR.neg (CR.mul a CR.zero))) h1
  rw [CR.add_left_neg, ← CR.add_assoc, CR.add_left_neg, CR.zero_add] at h2
  exact h2.symm

theorem evalRing_zero {R : Type} (CR : CommRingData R) (L : R) : ∀ P : IntPoly,
    (∀ i, polyCoeff P i = 0) → polyEvalRing CR P L = CR.zero := by
  intro P
  induction P with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro h
    have hc : c = 0 := h 0
    subst hc
    show CR.add (ringZMul CR 0 CR.one) (CR.mul L (polyEvalRing CR cs L)) = CR.zero
    rw [ih (fun i => h (i + 1)), cr_mul_zero]
    show CR.add CR.zero CR.zero = CR.zero
    exact CR.zero_add CR.zero

theorem polyEq_evalRing {R : Type} (CR : CommRingData R) (L : R) : ∀ P Q : IntPoly,
    PolyEq P Q → polyEvalRing CR P L = polyEvalRing CR Q L := by
  intro P
  induction P with
  | nil =>
    intro Q h
    rw [evalRing_zero CR L Q (fun i => by rw [← h i]; cases i <;> rfl)]
    rfl
  | cons c cs ih =>
    intro Q h
    cases Q with
    | nil =>
      rw [evalRing_zero CR L (c :: cs) (fun i => by rw [h i]; cases i <;> rfl)]
      rfl
    | cons d ds =>
      have hcd : c = d := h 0
      have hrest : PolyEq cs ds := fun i => h (i + 1)
      show CR.add (ringZMul CR c CR.one) (CR.mul L (polyEvalRing CR cs L)) =
        CR.add (ringZMul CR d CR.one) (CR.mul L (polyEvalRing CR ds L))
      rw [hcd, ih ds hrest]

section chi
variable {R : Type} {CR : CommRingData R} (χ : RingHom CR pcfRing)

theorem chi_add (a b : R) (q : PrimePower) : χ.toFun (CR.add a b) q = χ.toFun a q + χ.toFun b q := by
  rw [χ.map_add]; rfl

theorem chi_mul (a b : R) (q : PrimePower) : χ.toFun (CR.mul a b) q = χ.toFun a q * χ.toFun b q := by
  rw [χ.map_mul]; rfl

theorem chi_zero (q : PrimePower) : χ.toFun CR.zero q = 0 := by rw [χ.map_zero]; rfl

theorem chi_one (q : PrimePower) : χ.toFun CR.one q = 1 := by rw [χ.map_one]; rfl

theorem chi_neg (a : R) (q : PrimePower) : χ.toFun (CR.neg a) q = -χ.toFun a q := by
  have h := chi_add χ (CR.neg a) a q
  rw [CR.add_left_neg, chi_zero] at h
  omega

theorem chi_nmul (x : R) (q : PrimePower) : ∀ n : Nat, χ.toFun (ringNMul CR n x) q = (n : Int) * χ.toFun x q := by
  intro n
  induction n with
  | zero => show χ.toFun CR.zero q = _; rw [chi_zero]; simp
  | succ n ih =>
    show χ.toFun (CR.add (ringNMul CR n x) x) q = _
    rw [chi_add, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem chi_zmul (x : R) (q : PrimePower) (c : Int) : χ.toFun (ringZMul CR c x) q = c * χ.toFun x q := by
  cases c with
  | ofNat n => exact chi_nmul χ x q n
  | negSucc k =>
    show χ.toFun (CR.neg (ringNMul CR (k + 1) x)) q = _
    rw [chi_neg, chi_nmul, Int.negSucc_eq, Int.neg_mul]
    rfl

theorem chi_eval (L : R) (q : PrimePower) : ∀ P : IntPoly,
    χ.toFun (polyEvalRing CR P L) q = polyEval P (χ.toFun L q) := by
  intro P
  induction P with
  | nil => exact chi_zero χ q
  | cons c cs ih =>
    show χ.toFun (CR.add (ringZMul CR c CR.one) (CR.mul L (polyEvalRing CR cs L))) q =
      c + χ.toFun L q * polyEval cs (χ.toFun L q)
    rw [chi_add, chi_zmul, chi_one, chi_mul, ih, Int.mul_one]

theorem chi_pow (x : R) (q : PrimePower) : ∀ n : Nat, χ.toFun (ringPow CR x n) q = (χ.toFun x q) ^ n := by
  intro n
  induction n with
  | zero => rw [show ringPow CR x 0 = CR.one from rfl, chi_one, Int.pow_zero]
  | succ n ih =>
    show χ.toFun (CR.mul x (ringPow CR x n)) q = _
    rw [chi_mul, ih, Int.pow_succ, Int.mul_comm]

end chi

theorem int_pow_pos (x : Int) (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_pos ih hx

theorem int_pow_eq_zero (x : Int) : ∀ n : Nat, x ^ (n + 1) = 0 → x = 0 := by
  intro n
  induction n with
  | zero => intro h; rw [Int.pow_succ, Int.pow_zero, Int.one_mul] at h; exact h
  | succ n ih =>
    intro h
    rw [Int.pow_succ] at h
    rcases Int.mul_eq_zero.mp h with h1 | h1
    · exact ih h1
    · exact h1

theorem val_pos (q : PrimePower) : 0 < Int.ofNat q.val := by
  have h1 : 0 < q.val := Nat.pow_pos (by have := q.p_prime.1; omega)
  exact Int.ofNat_lt.mpr h1

theorem eval_nonneg : ∀ P : IntPoly, (∀ i, 0 ≤ polyCoeff P i) → ∀ x : Int, 0 ≤ x → 0 ≤ polyEval P x := by
  intro P
  induction P with
  | nil => intro _ x _; exact Int.le_refl 0
  | cons c cs ih =>
    intro h x hx
    show 0 ≤ c + x * polyEval cs x
    have h1 : 0 ≤ c := h 0
    have h2 : 0 ≤ x * polyEval cs x := Int.mul_nonneg hx (ih (fun i => h (i + 1)) x hx)
    omega

theorem eval_pos : ∀ P : IntPoly, (∀ i, 0 ≤ polyCoeff P i) → (∃ i, 0 < polyCoeff P i) →
    ∀ x : Int, 0 < x → 0 < polyEval P x := by
  intro P
  induction P with
  | nil => intro _ ⟨i, hi⟩; cases i <;> exact absurd hi (Int.lt_irrefl 0)
  | cons c cs ih =>
    intro h ⟨i, hi⟩ x hx
    show 0 < c + x * polyEval cs x
    have h1 : 0 ≤ c := h 0
    cases i with
    | zero =>
      have h2 : 0 ≤ x * polyEval cs x :=
        Int.mul_nonneg (Int.le_of_lt hx) (eval_nonneg cs (fun i => h (i + 1)) x (Int.le_of_lt hx))
      have hc : 0 < c := hi
      omega
    | succ i =>
      have h2 : 0 < x * polyEval cs x := Int.mul_pos hx (ih (fun i => h (i + 1)) ⟨i, hi⟩ x hx)
      omega

theorem proj_pos {R : Type} {CR : CommRingData R} (χ : RingHom CR pcfRing) (L : R) (q : PrimePower)
    (hx : 0 < χ.toFun L q) : ∀ n, 0 < χ.toFun (projClass CR L n) q := by
  intro n
  induction n with
  | zero => rw [show projClass CR L 0 = CR.one from rfl, chi_one]; omega
  | succ n ih =>
    show 0 < χ.toFun (CR.add (projClass CR L n) (ringPow CR L (n + 1))) q
    rw [chi_add, chi_pow]
    have := int_pow_pos _ hx (n + 1)
    omega

theorem kill {R : Type} {CR : CommRingData R} (χ : RingHom CR pcfRing) (β α : R)
    (hβ : ∀ q, 0 < χ.toFun β q) (h : CR.mul β α = CR.zero) : χ.toFun α = pcfRing.zero := by
  funext q
  have e : χ.toFun (CR.mul β α) q = χ.toFun CR.zero q := by rw [h]
  rw [chi_mul, chi_zero] at e
  rcases Int.mul_eq_zero.mp e with h1 | h1
  · have := hβ q; omega
  · exact h1

theorem pillar2b : ∀ {R : Type} (CR : CommRingData R) (χ : RingHom CR pcfRing) (L : R),
    (∀ q : PrimePower, χ.toFun L q = Int.ofNat q.val) →
    ∀ P Q : IntPoly,
      (χ.toFun (polyEvalRing CR P L) = χ.toFun (polyEvalRing CR Q L) ↔ PolyEq P Q) ∧
      (polyEvalRing CR P L = polyEvalRing CR Q L ↔ PolyEq P Q) := by
  intro R CR χ L hL P Q
  have hev : ∀ (P : IntPoly) (q : PrimePower),
      χ.toFun (polyEvalRing CR P L) q = polyEval P (Int.ofNat q.val) := by
    intro P q; rw [chi_eval, hL]
  refine ⟨⟨fun h => polyEq_of_eval P Q (fun q => by rw [← hev, ← hev, h]),
    fun h => by rw [polyEq_evalRing CR L P Q h]⟩,
    ⟨fun h => polyEq_of_eval P Q (fun q => by rw [← hev, ← hev, h]), polyEq_evalRing CR L P Q⟩⟩

theorem pillar3 : Pillar3KernelNilradicalAndLefschetzTorsion := by
  intro R CR χ L hL
  have hLq : ∀ q, 0 < χ.toFun L q := fun q => by rw [hL]; exact val_pos q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α n h
    funext q
    have e : χ.toFun (ringPow CR α n) q = χ.toFun CR.zero q := by rw [h]
    rw [chi_pow, chi_zero] at e
    show χ.toFun α q = 0
    cases n with
    | zero => simp at e
    | succ n => exact int_pow_eq_zero _ n e
  · intro α n h
    exact kill χ _ α (fun q => by rw [chi_pow]; exact int_pow_pos _ (hLq q) n) h
  · intro α n h
    exact kill χ _ α (fun q => proj_pos χ L q (hLq q) n) h
  · intro P α hP h
    exact kill χ _ α (fun q => by rw [chi_eval]; exact eval_pos P hP.1 hP.2 _ (hLq q)) h

theorem pillar2 : Pillar2TatePolynomialInjectivityAndArtinBoundary :=
  ⟨pillar2a, pillar2b, pillar2c⟩

section crlemmas
variable {R : Type} (CR : CommRingData R)

theorem cr_add_zero (a : R) : CR.add a CR.zero = a := by rw [CR.add_comm, CR.zero_add]
theorem cr_add_neg (a : R) : CR.add a (CR.neg a) = CR.zero := by rw [CR.add_comm, CR.add_left_neg]
theorem cr_mul_one (a : R) : CR.mul a CR.one = a := by rw [CR.mul_comm, CR.one_mul]
theorem cr_right_distrib (a b c : R) : CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]
theorem cr_zero_mul (a : R) : CR.mul CR.zero a = CR.zero := by rw [CR.mul_comm, cr_mul_zero]
theorem cr_neg_unique {a b : R} (h : CR.add a b = CR.zero) : CR.neg a = b := by
  have := congrArg (CR.add (CR.neg a)) h
  rw [← CR.add_assoc, CR.add_left_neg, CR.zero_add, cr_add_zero] at this
  exact this.symm
theorem cr_neg_neg (a : R) : CR.neg (CR.neg a) = a := cr_neg_unique CR (CR.add_left_neg a)
theorem cr_neg_mul (a b : R) : CR.mul (CR.neg a) b = CR.neg (CR.mul a b) := by
  apply Eq.symm; apply cr_neg_unique
  rw [← cr_right_distrib, cr_add_neg, cr_zero_mul]
theorem cr_neg_zero : CR.neg CR.zero = CR.zero := cr_neg_unique CR (CR.zero_add CR.zero)

end crlemmas

class HasCR (R : Type) where
  cr : CommRingData R

section inst
variable {R : Type} [h : HasCR R]

def gnat : Nat → R
  | 0 => h.cr.zero
  | 1 => h.cr.one
  | n + 2 => h.cr.add (gnat (n + 1)) h.cr.one

def gint : Int → R
  | Int.ofNat n => gnat n
  | Int.negSucc n => h.cr.neg (gnat (n + 1))

def gpow (a : R) : Nat → R
  | 0 => h.cr.one
  | n + 1 => h.cr.mul (gpow a n) a

instance gAdd : Add R := ⟨h.cr.add⟩
instance gMul : Mul R := ⟨h.cr.mul⟩
instance gNeg : Neg R := ⟨h.cr.neg⟩
instance gSub : Sub R := ⟨fun a b => h.cr.add a (h.cr.neg b)⟩
instance gNatCast : NatCast R := ⟨gnat⟩
instance gIntCast : IntCast R := ⟨gint⟩
instance gOfNat (n : Nat) : OfNat R n := ⟨gnat n⟩
instance gNSmul : SMul Nat R := ⟨fun n a => h.cr.mul (gnat n) a⟩
instance gZSmul : SMul Int R := ⟨fun i a => h.cr.mul (gint i) a⟩
instance gPow : HPow R Nat R := ⟨gpow⟩

theorem zcast_neg (i : Int) : gint (R := R) (-i) = h.cr.neg (gint i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => show h.cr.zero = h.cr.neg h.cr.zero; rw [cr_neg_zero]
    | succ n => rfl
  | negSucc n => exact (cr_neg_neg h.cr _).symm

instance gRing : Lean.Grind.CommRing R where
  add_zero := cr_add_zero h.cr
  add_comm := h.cr.add_comm
  add_assoc := h.cr.add_assoc
  mul_assoc := h.cr.mul_assoc
  mul_one := cr_mul_one h.cr
  one_mul := h.cr.one_mul
  left_distrib := h.cr.left_distrib
  right_distrib := cr_right_distrib h.cr
  zero_mul := cr_zero_mul h.cr
  mul_zero := cr_mul_zero h.cr
  pow_zero := fun a => rfl
  pow_succ := fun a n => rfl
  ofNat_succ := fun n => by
    cases n with
    | zero => exact (h.cr.zero_add h.cr.one).symm
    | succ n => rfl
  ofNat_eq_natCast := fun n => rfl
  nsmul_eq_natCast_mul := fun n a => rfl
  neg_add_cancel := h.cr.add_left_neg
  sub_eq_add_neg := fun a b => rfl
  neg_zsmul := fun i a => by
    show h.cr.mul (gint (-i)) a = h.cr.neg (h.cr.mul (gint i) a)
    rw [zcast_neg, cr_neg_mul]
  zsmul_natCast_eq_nsmul := fun n a => rfl
  intCast_ofNat := fun n => rfl
  intCast_neg := fun i => zcast_neg i
  mul_comm := h.cr.mul_comm

theorem g_add (a b : R) : h.cr.add a b = a + b := rfl
theorem g_mul (a b : R) : h.cr.mul a b = a * b := rfl
theorem g_neg (a : R) : h.cr.neg a = -a := rfl
theorem g_zero : h.cr.zero = (0 : R) := rfl
theorem g_one : h.cr.one = (1 : R) := rfl

theorem nmul_one (n : Nat) : ringNMul h.cr n h.cr.one = (n : R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show h.cr.add (ringNMul h.cr n h.cr.one) h.cr.one = gnat (n + 1)
    rw [ih]
    cases n with
    | zero => exact h.cr.zero_add h.cr.one
    | succ n => rfl

theorem g_nmul (n : Nat) (x : R) : ringNMul h.cr n x = (n : R) * x := by
  induction n with
  | zero => show h.cr.zero = h.cr.mul h.cr.zero x; rw [cr_zero_mul]
  | succ n ih =>
    rw [← nmul_one]
    show h.cr.add (ringNMul h.cr n x) x = h.cr.mul (h.cr.add (ringNMul h.cr n h.cr.one) h.cr.one) x
    rw [cr_right_distrib, h.cr.one_mul, ih, nmul_one]
    rfl

theorem g_zmul (c : Int) (x : R) : ringZMul h.cr c x = (c : R) * x := by
  cases c with
  | ofNat n => exact g_nmul n x
  | negSucc k =>
    show h.cr.neg (ringNMul h.cr (k + 1) x) = h.cr.mul (h.cr.neg (gnat (k + 1))) x
    rw [cr_neg_mul, g_nmul]
    rfl


end inst

section K1
variable (C : CutPasteCategory)

abbrev KL := List (Int × C.Obj)

theorem rel_cons (a : Int × C.Obj) {l l' : KL C} (h : K0Rel C l l') : K0Rel C (a :: l) (a :: l') :=
  K0Rel.append_cong (l₁ := [a]) (l₂ := [a]) (K0Rel.refl _) h

theorem rel_of_perm {l l' : KL C} (h : l.Perm l') : K0Rel C l l' := by
  induction h with
  | nil => exact K0Rel.refl _
  | cons x _ ih => exact rel_cons C x ih
  | swap x y l => exact K0Rel.swap y x l
  | trans _ _ ih1 ih2 => exact K0Rel.trans ih1 ih2

theorem rel_perm_right {l m m' : KL C} (h : K0Rel C l m) (hp : m.Perm m') : K0Rel C l m' :=
  K0Rel.trans h (rel_of_perm C hp)

def negL (l : KL C) : KL C := l.map (fun e => (-e.1, e.2))

def mulL (l r : KL C) : KL C := l.flatMap (fun e => r.map (fun f => (e.1 * f.1, C.prod e.2 f.2)))

theorem negL_append (l r : KL C) : negL C (l ++ r) = negL C l ++ negL C r := by
  simp [negL]

theorem neg_rel {l l' : KL C} (h : K0Rel C l l') : K0Rel C (negL C l) (negL C l') := by
  induction h with
  | refl l => exact K0Rel.refl _
  | symm _ ih => exact K0Rel.symm ih
  | trans _ _ ih1 ih2 => exact K0Rel.trans ih1 ih2
  | append_cong _ _ ih1 ih2 => rw [negL_append, negL_append]; exact K0Rel.append_cong ih1 ih2
  | swap a b l => exact K0Rel.swap _ _ _
  | coeff_add c₁ c₂ X l =>
    show K0Rel C ((-c₁, X) :: (-c₂, X) :: negL C l) ((-(c₁ + c₂), X) :: negL C l)
    rw [Int.neg_add]
    exact K0Rel.coeff_add _ _ _ _
  | coeff_zero X l =>
    show K0Rel C ((-0, X) :: negL C l) (negL C l)
    exact K0Rel.coeff_zero _ _
  | empty_zero c l => exact K0Rel.empty_zero _ _
  | scissor c h l => exact K0Rel.scissor _ h _

theorem negL_add (l : KL C) : K0Rel C (negL C l ++ l) [] := by
  induction l with
  | nil => exact K0Rel.refl _
  | cons a l ih =>
    have hp : (negL C (a :: l) ++ a :: l).Perm ((-a.1, a.2) :: a :: (negL C l ++ l)) := by
      show ((-a.1, a.2) :: (negL C l ++ a :: l)).Perm _
      exact List.Perm.cons _ List.perm_middle
    refine K0Rel.trans (rel_of_perm C hp) ?_
    have e : ((-a.1, a.2) :: a :: (negL C l ++ l) : KL C) = (-a.1, a.2) :: (a.1, a.2) :: (negL C l ++ l) := rfl
    rw [e]
    refine K0Rel.trans (K0Rel.coeff_add _ _ _ _) ?_
    rw [Int.add_left_neg]
    exact K0Rel.trans (K0Rel.coeff_zero _ _) ih

theorem mulL_cons (a : Int × C.Obj) (l r : KL C) :
    mulL C (a :: l) r = r.map (fun f => (a.1 * f.1, C.prod a.2 f.2)) ++ mulL C l r := by
  simp [mulL]

theorem mulL_append (l l' r : KL C) : mulL C (l ++ l') r = mulL C l r ++ mulL C l' r := by
  simp [mulL]

theorem rel_merge (c₁ c₂ : Int) (X : C.Obj) : ∀ (r M : KL C),
    K0Rel C (r.map (fun f => (c₁ * f.1, C.prod X f.2)) ++ (r.map (fun f => (c₂ * f.1, C.prod X f.2)) ++ M))
      (r.map (fun f => ((c₁ + c₂) * f.1, C.prod X f.2)) ++ M) := by
  intro r
  induction r with
  | nil => intro M; exact K0Rel.refl _
  | cons f r ih =>
    intro M
    simp only [List.map_cons, List.cons_append]
    have hp : ((c₁ * f.1, C.prod X f.2) :: (List.map (fun f => (c₁ * f.1, C.prod X f.2)) r ++
        (c₂ * f.1, C.prod X f.2) :: (List.map (fun f => (c₂ * f.1, C.prod X f.2)) r ++ M))).Perm
        ((c₁ * f.1, C.prod X f.2) :: (c₂ * f.1, C.prod X f.2) :: (List.map (fun f => (c₁ * f.1, C.prod X f.2)) r ++
        (List.map (fun f => (c₂ * f.1, C.prod X f.2)) r ++ M))) :=
      List.Perm.cons _ List.perm_middle
    refine K0Rel.trans (rel_of_perm C hp) ?_
    refine K0Rel.trans (K0Rel.coeff_add _ _ _ _) ?_
    rw [← Int.add_mul]
    exact rel_cons C _ (ih M)

theorem rel_drop_zero (X : C.Obj) : ∀ (r M : KL C),
    K0Rel C (r.map (fun f => (0 * f.1, C.prod X f.2)) ++ M) M := by
  intro r
  induction r with
  | nil => intro M; exact K0Rel.refl _
  | cons f r ih =>
    intro M
    simp only [List.map_cons, List.cons_append]
    rw [Int.zero_mul]
    exact K0Rel.trans (K0Rel.coeff_zero _ _) (ih M)

theorem rel_drop_empty (c : Int) : ∀ (r M : KL C),
    K0Rel C (r.map (fun f => (c * f.1, C.prod C.empty f.2)) ++ M) M := by
  intro r
  induction r with
  | nil => intro M; exact K0Rel.refl _
  | cons f r ih =>
    intro M
    simp only [List.map_cons, List.cons_append]
    rw [C.empty_prod]
    exact K0Rel.trans (K0Rel.empty_zero _ _) (ih M)

theorem rel_scissor (c : Int) {X Z U : C.Obj} (h : C.CutRel X Z U) : ∀ (r M : KL C),
    K0Rel C (r.map (fun f => (c * f.1, C.prod X f.2)) ++ M)
      (r.map (fun f => (c * f.1, C.prod Z f.2)) ++ (r.map (fun f => (c * f.1, C.prod U f.2)) ++ M)) := by
  intro r
  induction r with
  | nil => intro M; exact K0Rel.refl _
  | cons f r ih =>
    intro M
    simp only [List.map_cons, List.cons_append]
    refine K0Rel.trans (K0Rel.scissor _ (C.cut_prod_left X Z U f.2 h) _) ?_
    refine K0Rel.trans (rel_cons C _ (rel_cons C _ (ih M))) ?_
    apply rel_of_perm
    exact List.Perm.cons _ (List.perm_middle).symm

theorem mul_rel_left (r : KL C) {l l' : KL C} (h : K0Rel C l l') : K0Rel C (mulL C l r) (mulL C l' r) := by
  induction h with
  | refl l => exact K0Rel.refl _
  | symm _ ih => exact K0Rel.symm ih
  | trans _ _ ih1 ih2 => exact K0Rel.trans ih1 ih2
  | append_cong _ _ ih1 ih2 => rw [mulL_append, mulL_append]; exact K0Rel.append_cong ih1 ih2
  | swap a b l =>
    rw [mulL_cons, mulL_cons, mulL_cons, mulL_cons, ← List.append_assoc, ← List.append_assoc]
    exact rel_of_perm C (List.perm_append_comm.append_right _)
  | coeff_add c₁ c₂ X l =>
    rw [mulL_cons, mulL_cons, mulL_cons]
    exact rel_merge C c₁ c₂ X r _
  | coeff_zero X l =>
    rw [mulL_cons]
    exact rel_drop_zero C X r _
  | empty_zero c l =>
    rw [mulL_cons]
    exact rel_drop_empty C c r _
  | scissor c h l =>
    rw [mulL_cons, mulL_cons, mulL_cons]
    exact rel_scissor C c h r _

theorem flatMap_split {α β : Type} (g : α → β → Int × C.Obj) (a : α) (l : List α) : ∀ r : List β,
    (r.flatMap (fun b => g a b :: l.map (fun a' => g a' b))).Perm
      (r.map (g a) ++ r.flatMap (fun b => l.map (fun a' => g a' b))) := by
  intro r
  induction r with
  | nil => simp
  | cons b r ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    refine List.Perm.cons _ ?_
    refine (ih.append_left _).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem flatMap_comm {α β : Type} (g : α → β → Int × C.Obj) : ∀ (l : List α) (r : List β),
    (l.flatMap (fun a => r.map (g a))).Perm (r.flatMap (fun b => l.map (fun a => g a b))) := by
  intro l
  induction l with
  | nil => intro r; simp
  | cons a l ih =>
    intro r
    simp only [List.flatMap_cons, List.map_cons]
    exact ((ih r).append_left _).trans (flatMap_split C g a l r).symm

theorem mulL_comm (l r : KL C) : K0Rel C (mulL C l r) (mulL C r l) := by
  apply rel_of_perm
  have h := flatMap_comm C (fun (e f : Int × C.Obj) => (e.1 * f.1, C.prod e.2 f.2)) l r
  refine h.trans ?_
  have e : (r.flatMap (fun f => l.map (fun e => (e.1 * f.1, C.prod e.2 f.2)))) = mulL C r l := by
    unfold mulL
    congr 1
    funext f
    congr 1
    funext e
    rw [Int.mul_comm, C.prod_comm]
  rw [e]

theorem mul_rel_right (l : KL C) {r r' : KL C} (h : K0Rel C r r') : K0Rel C (mulL C l r) (mulL C l r') :=
  K0Rel.trans (mulL_comm C l r) (K0Rel.trans (mul_rel_left C l h) (mulL_comm C r' l))

end K1

section K2
variable (C : CutPasteCategory)

def k0add (x y : K0 C) : K0 C :=
  Quot.lift (fun l => Quot.lift (fun r => (Quot.mk (K0Rel C) (l ++ r) : K0 C))
      (fun r r' h => Quot.sound (K0Rel.append_cong (K0Rel.refl l) h)) y)
    (fun l l' h => by
      induction y using Quot.ind with
      | mk r => exact Quot.sound (K0Rel.append_cong h (K0Rel.refl r))) x

def k0neg (x : K0 C) : K0 C :=
  Quot.lift (fun l => (Quot.mk (K0Rel C) (negL C l) : K0 C)) (fun l l' h => Quot.sound (neg_rel C h)) x

def k0mul (x y : K0 C) : K0 C :=
  Quot.lift (fun l => Quot.lift (fun r => (Quot.mk (K0Rel C) (mulL C l r) : K0 C))
      (fun r r' h => Quot.sound (mul_rel_right C l h)) y)
    (fun l l' h => by
      induction y using Quot.ind with
      | mk r => exact Quot.sound (mul_rel_left C r h)) x

theorem mulL_map (a : Int × C.Obj) : ∀ (r s : KL C),
    mulL C (r.map (fun f => (a.1 * f.1, C.prod a.2 f.2))) s =
      (mulL C r s).map (fun g => (a.1 * g.1, C.prod a.2 g.2)) := by
  intro r
  induction r with
  | nil => intro s; rfl
  | cons f r ih =>
    intro s
    rw [List.map_cons, mulL_cons, mulL_cons, ih, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro g _
    simp only [Function.comp, Int.mul_assoc, C.prod_assoc]

theorem mulL_assoc : ∀ (l r s : KL C), mulL C (mulL C l r) s = mulL C l (mulL C r s) := by
  intro l
  induction l with
  | nil => intro r s; rfl
  | cons a l ih =>
    intro r s
    rw [mulL_cons, mulL_append, ih, mulL_cons, mulL_map]

theorem one_mulL (l : KL C) : mulL C [(1, C.pt)] l = l := by
  rw [mulL_cons]
  show List.map _ l ++ [] = l
  rw [List.append_nil]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro g _
  simp only [Int.one_mul, C.pt_prod, id]

def k0Ring : CommRingData (K0 C) where
  zero := Quot.mk _ []
  one := Quot.mk _ [(1, C.pt)]
  add := k0add C
  neg := k0neg C
  mul := k0mul C
  add_assoc := by
    intro a b c
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact congrArg (Quot.mk _) (List.append_assoc _ _ _)
  add_comm := by
    intro a b
    induction a using Quot.ind; induction b using Quot.ind
    exact Quot.sound (rel_of_perm C List.perm_append_comm)
  zero_add := by
    intro a
    induction a using Quot.ind
    rfl
  add_left_neg := by
    intro a
    induction a using Quot.ind with
    | mk l => exact Quot.sound (negL_add C l)
  mul_assoc := by
    intro a b c
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact congrArg (Quot.mk _) (mulL_assoc C _ _ _)
  mul_comm := by
    intro a b
    induction a using Quot.ind; induction b using Quot.ind
    exact Quot.sound (mulL_comm C _ _)
  one_mul := by
    intro a
    induction a using Quot.ind with
    | mk l => exact congrArg (Quot.mk _) (one_mulL C l)
  left_distrib := by
    intro a b c
    induction a using Quot.ind with
    | mk l =>
    induction b using Quot.ind with
    | mk r₁ =>
    induction c using Quot.ind with
    | mk r₂ =>
    apply Quot.sound
    show K0Rel C (mulL C l (r₁ ++ r₂)) (mulL C l r₁ ++ mulL C l r₂)
    refine K0Rel.trans (mulL_comm C _ _) ?_
    rw [mulL_append]
    exact K0Rel.append_cong (mulL_comm C _ _) (mulL_comm C _ _)

/-! ## evaluation into an arbitrary commutative ring -/

section eval
variable {R : Type} (CRR : CommRingData R) (inv : C.Obj → R)

def evalL : KL C → R
  | [] => CRR.zero
  | e :: l => CRR.add (ringZMul CRR e.1 (inv e.2)) (evalL l)

theorem evalL_append (l r : KL C) : evalL C CRR inv (l ++ r) = CRR.add (evalL C CRR inv l) (evalL C CRR inv r) := by
  induction l with
  | nil => exact (CRR.zero_add _).symm
  | cons e l ih =>
    show CRR.add _ (evalL C CRR inv (l ++ r)) = CRR.add (CRR.add _ (evalL C CRR inv l)) _
    rw [ih, CRR.add_assoc]

theorem evalL_rel (h0 : inv C.empty = CRR.zero)
    (hcut : ∀ X Z U : C.Obj, C.CutRel X Z U → inv X = CRR.add (inv Z) (inv U))
    {l l' : KL C} (h : K0Rel C l l') : evalL C CRR inv l = evalL C CRR inv l' := by
  letI : HasCR R := ⟨CRR⟩
  have ga : ∀ a b : R, CRR.add a b = a + b := fun _ _ => rfl
  have gm : ∀ a b : R, CRR.mul a b = a * b := fun _ _ => rfl
  have g0 : CRR.zero = (0 : R) := rfl
  have g1 : CRR.one = (1 : R) := rfl
  have gzm : ∀ (c : Int) (x : R), ringZMul CRR c x = (c : R) * x := fun c x => g_zmul c x
  induction h with
  | refl l => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append_cong _ _ ih1 ih2 => rw [evalL_append, evalL_append, ih1, ih2]
  | swap a b l =>
    show CRR.add _ (CRR.add _ _) = CRR.add _ (CRR.add _ _)
    simp only [ga]
    grind
  | coeff_add c₁ c₂ X l =>
    show CRR.add _ (CRR.add _ _) = CRR.add _ _
    simp only [ga, gzm]
    grind
  | coeff_zero X l =>
    show CRR.add _ _ = _
    simp only [ga, gzm]
    grind
  | empty_zero c l =>
    show CRR.add _ _ = _
    rw [h0]
    simp only [ga, gzm, g0]
    grind
  | scissor c h l =>
    show CRR.add _ _ = CRR.add _ (CRR.add _ _)
    rw [hcut _ _ _ h]
    simp only [ga, gzm]
    grind

theorem evalL_map (hprod : ∀ X Y : C.Obj, inv (C.prod X Y) = CRR.mul (inv X) (inv Y))
    (a : Int × C.Obj) : ∀ r : KL C,
    evalL C CRR inv (r.map (fun f => (a.1 * f.1, C.prod a.2 f.2))) =
      CRR.mul (ringZMul CRR a.1 (inv a.2)) (evalL C CRR inv r) := by
  letI : HasCR R := ⟨CRR⟩
  have ga : ∀ a b : R, CRR.add a b = a + b := fun _ _ => rfl
  have gm : ∀ a b : R, CRR.mul a b = a * b := fun _ _ => rfl
  have g0 : CRR.zero = (0 : R) := rfl
  have g1 : CRR.one = (1 : R) := rfl
  have gzm : ∀ (c : Int) (x : R), ringZMul CRR c x = (c : R) * x := fun c x => g_zmul c x
  intro r
  induction r with
  | nil => exact (cr_mul_zero CRR _).symm
  | cons f r ih =>
    show CRR.add _ (evalL C CRR inv (r.map _)) = CRR.mul _ (CRR.add _ _)
    rw [ih, hprod]
    simp only [ga, gzm, gm]
    grind

theorem evalL_mul (hprod : ∀ X Y : C.Obj, inv (C.prod X Y) = CRR.mul (inv X) (inv Y)) :
    ∀ l r : KL C, evalL C CRR inv (mulL C l r) = CRR.mul (evalL C CRR inv l) (evalL C CRR inv r) := by
  letI : HasCR R := ⟨CRR⟩
  have ga : ∀ a b : R, CRR.add a b = a + b := fun _ _ => rfl
  have gm : ∀ a b : R, CRR.mul a b = a * b := fun _ _ => rfl
  have g0 : CRR.zero = (0 : R) := rfl
  have g1 : CRR.one = (1 : R) := rfl
  have gzm : ∀ (c : Int) (x : R), ringZMul CRR c x = (c : R) * x := fun c x => g_zmul c x
  intro l
  induction l with
  | nil => intro r; exact (cr_zero_mul CRR _).symm
  | cons a l ih =>
    intro r
    rw [mulL_cons, evalL_append, evalL_map C CRR inv hprod, ih]
    show _ = CRR.mul (CRR.add _ _) _
    simp only [ga, gm]
    grind

end eval

theorem rh_neg {R₁ R₂ : Type} {CR₁ : CommRingData R₁} {CR₂ : CommRingData R₂} (φ : RingHom CR₁ CR₂)
    (x : R₁) : φ.toFun (CR₁.neg x) = CR₂.neg (φ.toFun x) := by
  have h := φ.map_add (CR₁.neg x) x
  rw [CR₁.add_left_neg, φ.map_zero] at h
  have := cr_neg_unique CR₂ h.symm
  rw [← this, cr_neg_neg]

theorem rh_nmul {R₁ R₂ : Type} {CR₁ : CommRingData R₁} {CR₂ : CommRingData R₂} (φ : RingHom CR₁ CR₂)
    (x : R₁) : ∀ n : Nat, φ.toFun (ringNMul CR₁ n x) = ringNMul CR₂ n (φ.toFun x) := by
  intro n
  induction n with
  | zero => exact φ.map_zero
  | succ n ih => show φ.toFun (CR₁.add _ x) = CR₂.add _ _; rw [φ.map_add, ih]

theorem rh_zmul {R₁ R₂ : Type} {CR₁ : CommRingData R₁} {CR₂ : CommRingData R₂} (φ : RingHom CR₁ CR₂)
    (x : R₁) (c : Int) : φ.toFun (ringZMul CR₁ c x) = ringZMul CR₂ c (φ.toFun x) := by
  cases c with
  | ofNat n => exact rh_nmul φ x n
  | negSucc k => show φ.toFun (CR₁.neg _) = CR₂.neg _; rw [rh_neg, rh_nmul]

theorem k0_nmul (X : C.Obj) : ∀ n : Nat,
    ringNMul (k0Ring C) n (k0Class X) = (Quot.mk (K0Rel C) [((n : Int), X)] : K0 C) := by
  intro n
  induction n with
  | zero => exact (Quot.sound (K0Rel.coeff_zero X [])).symm
  | succ n ih =>
    show k0add C (ringNMul (k0Ring C) n (k0Class X)) (k0Class X) = _
    rw [ih]
    apply Quot.sound
    show K0Rel C [((n : Int), X), (1, X)] [(((n + 1 : Nat) : Int), X)]
    rw [Int.natCast_succ]
    exact K0Rel.coeff_add _ _ _ _

theorem k0_zmul (X : C.Obj) (c : Int) :
    ringZMul (k0Ring C) c (k0Class X) = (Quot.mk (K0Rel C) [(c, X)] : K0 C) := by
  cases c with
  | ofNat n => exact k0_nmul C X n
  | negSucc k =>
    show k0neg C (ringNMul (k0Ring C) (k + 1) (k0Class X)) = _
    rw [k0_nmul]
    show (Quot.mk _ [(-(((k + 1 : Nat) : Int)), X)] : K0 C) = Quot.mk _ [(Int.negSucc k, X)]
    rw [Int.negSucc_eq, Int.natCast_succ]

theorem pillar1 : Pillar1GrothendieckRingAndPointCounting := by
  intro C
  refine ⟨k0Ring C, Quot.sound (K0Rel.symm (K0Rel.empty_zero 1 [])), rfl, ?_, ?_, ?_, ?_⟩
  · intro X Y
    show (Quot.mk _ (mulL C [(1, X)] [(1, Y)]) : K0 C) = Quot.mk _ [(1, C.prod X Y)]
    rfl
  · intro X Z U h
    exact Quot.sound (K0Rel.scissor 1 h [])
  · intro R CRR inv h0 h1 hprod hcut
    let φ : RingHom (k0Ring C) CRR :=
      { toFun := Quot.lift (evalL C CRR inv) (fun l l' h => evalL_rel C CRR inv h0 hcut h)
        map_zero := rfl
        map_one := by
          show CRR.add (ringZMul CRR 1 (inv C.pt)) CRR.zero = CRR.one
          letI : HasCR R := ⟨CRR⟩
          have ga : ∀ a b : R, CRR.add a b = a + b := fun _ _ => rfl
          have gm : ∀ a b : R, CRR.mul a b = a * b := fun _ _ => rfl
          have g0 : CRR.zero = (0 : R) := rfl
          have g1 : CRR.one = (1 : R) := rfl
          have gzm : ∀ (c : Int) (x : R), ringZMul CRR c x = (c : R) * x := fun c x => g_zmul c x
          rw [h1, gzm]
          simp only [ga, g0, g1]
          grind
        map_add := by
          intro a b
          induction a using Quot.ind; induction b using Quot.ind
          exact evalL_append C CRR inv _ _
        map_mul := by
          intro a b
          induction a using Quot.ind; induction b using Quot.ind
          exact evalL_mul C CRR inv hprod _ _ }
    refine ⟨⟨φ, fun X => ?_⟩, ?_⟩
    · show CRR.add (ringZMul CRR 1 (inv X)) CRR.zero = inv X
      letI : HasCR R := ⟨CRR⟩
      have ga : ∀ a b : R, CRR.add a b = a + b := fun _ _ => rfl
      have gm : ∀ a b : R, CRR.mul a b = a * b := fun _ _ => rfl
      have g0 : CRR.zero = (0 : R) := rfl
      have g1 : CRR.one = (1 : R) := rfl
      have gzm : ∀ (c : Int) (x : R), ringZMul CRR c x = (c : R) * x := fun c x => g_zmul c x
      simp only [ga, gzm, g0]
      grind
    · intro φ₁ φ₂ h₁ h₂ α
      induction α using Quot.ind with
      | mk l =>
        induction l with
        | nil => rw [show (Quot.mk (K0Rel C) [] : K0 C) = (k0Ring C).zero from rfl, φ₁.map_zero, φ₂.map_zero]
        | cons e l ih =>
          have hsplit : (Quot.mk (K0Rel C) (e :: l) : K0 C) =
              (k0Ring C).add (ringZMul (k0Ring C) e.1 (k0Class e.2)) (Quot.mk (K0Rel C) l) := by
            rw [k0_zmul]
            rfl
          have e1 := φ₁.map_add (ringZMul (k0Ring C) e.1 (k0Class e.2)) (Quot.mk (K0Rel C) l)
          have e2 := φ₂.map_add (ringZMul (k0Ring C) e.1 (k0Class e.2)) (Quot.mk (K0Rel C) l)
          rw [rh_zmul, h₁] at e1
          rw [rh_zmul, h₂] at e2
          rw [hsplit]
          exact e1.trans ((congrArg (CRR.add (ringZMul CRR e.1 (inv e.2))) ih).trans e2.symm)
  · have := fun (h : True) => h
    obtain ⟨⟨χ, hχ⟩, _⟩ : (∃ φ : RingHom (k0Ring C) pcfRing, ∀ X : C.Obj, φ.toFun (k0Class X) = C.ptCount X) ∧ True := by
      refine ⟨?_, trivial⟩
      exact ⟨{ toFun := Quot.lift (evalL C pcfRing C.ptCount)
                (fun l l' h => evalL_rel C pcfRing C.ptCount C.ptCount_empty C.ptCount_cut h)
               map_zero := rfl
               map_one := by
                 show pcfRing.add (ringZMul pcfRing 1 (C.ptCount C.pt)) pcfRing.zero = pcfRing.one
                 letI : HasCR PCF := ⟨pcfRing⟩
                 have ga : ∀ a b : PCF, pcfRing.add a b = a + b := fun _ _ => rfl
                 have gm : ∀ a b : PCF, pcfRing.mul a b = a * b := fun _ _ => rfl
                 have g0 : pcfRing.zero = (0 : PCF) := rfl
                 have g1 : pcfRing.one = (1 : PCF) := rfl
                 have gzm : ∀ (c : Int) (x : PCF), ringZMul pcfRing c x = (c : PCF) * x := fun c x => g_zmul c x
                 rw [C.ptCount_pt, gzm]
                 simp only [ga, g0, g1]
                 grind
               map_add := by
                 intro a b
                 induction a using Quot.ind; induction b using Quot.ind
                 exact evalL_append C pcfRing C.ptCount _ _
               map_mul := by
                 intro a b
                 induction a using Quot.ind; induction b using Quot.ind
                 exact evalL_mul C pcfRing C.ptCount C.ptCount_prod _ _ },
             fun X => by
               show pcfRing.add (ringZMul pcfRing 1 (C.ptCount X)) pcfRing.zero = C.ptCount X
               letI : HasCR PCF := ⟨pcfRing⟩
               have ga : ∀ a b : PCF, pcfRing.add a b = a + b := fun _ _ => rfl
               have gm : ∀ a b : PCF, pcfRing.mul a b = a * b := fun _ _ => rfl
               have g0 : pcfRing.zero = (0 : PCF) := rfl
               have g1 : pcfRing.one = (1 : PCF) := rfl
               have gzm : ∀ (c : Int) (x : PCF), ringZMul pcfRing c x = (c : PCF) * x := fun c x => g_zmul c x
               simp only [ga, gzm, g0]
               grind⟩
    exact ⟨χ, hχ⟩

end K2

end OMA.S_mo_196720

theorem OMA.solution : type_of% @OMA.S_mo_196720.main :=
  ⟨OMA.S_mo_196720.pillar1, OMA.S_mo_196720.pillar2, OMA.S_mo_196720.pillar3⟩
