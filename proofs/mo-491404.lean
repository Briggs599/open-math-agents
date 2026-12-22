import OMAStatements.S_mo_491404

namespace OMA.S_mo_491404

theorem p1 : ∀ (lam : Partition3) (t x0 x1 x2 : Int),
      let (a, b, c) := part3Tuple lam
      hlAlternant a b c t x0 x1 x2 = vLam3 lam t * vdm3 x0 x1 x2 * hlP3 lam t x0 x1 x2 ∧
      hlP3 lam 0 x0 x1 x2 = schur3 lam x0 x1 x2 ∧
      hlP3 lam 1 x0 x1 x2 = monSym3 lam x0 x1 x2 ∧
      schur3 lam x0 x1 x2 =
        kfHomog lam .p3 1 t * hlP3 .p3 t x0 x1 x2 +
        kfHomog lam .p21 1 t * hlP3 .p21 t x0 x1 x2 +
        kfHomog lam .p111 1 t * hlP3 .p111 t x0 x1 x2 := by
  intro lam t x0 x1 x2
  cases lam <;>
  · simp only [part3Tuple, hlAlternant, hlTerm, vLam3, vdm3, hlP3, monSym3, schur3, kfHomog]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem p2 : ∀ (lam μ : Partition3) (q : Nat),
      kfHomog lam μ (q : Int) 1 = (kfTilde lam μ q : Int) ∧
      ∀ (s : Int), kfHomog lam μ (s * (q : Int)) s = s ^ nPart3 μ * (kfTilde lam μ q : Int) := by
  intro lam μ q
  cases lam <;> cases μ <;>
  · simp only [kfHomog, kfTilde, nPart3]
    refine ⟨?_, ?_⟩
    · push_cast <;> grind
    · intro s; push_cast <;> grind

theorem p3 : ∀ (t x0 x1 x2 : Int),
      hlAlternant 2 0 0 t x0 x1 x2 = (1 + t) * vdm3 x0 x1 x2 * hlP2 t x0 x1 x2 ∧
      hlAlternant 1 1 0 t x0 x1 x2 = (1 + t) * vdm3 x0 x1 x2 * hlP11 x0 x1 x2 ∧
      hlAlternant 1 0 0 t x0 x1 x2 = (1 + t) * vdm3 x0 x1 x2 * hlP1 x0 x1 x2 ∧
      hlP2 t x0 x1 x2 * hlP1 x0 x1 x2 =
        hlP3 .p3 t x0 x1 x2 + hlP3 .p21 t x0 x1 x2 ∧
      hlP11 x0 x1 x2 * hlP1 x0 x1 x2 =
        hlP3 .p21 t x0 x1 x2 + (1 + t + t ^ 2) * hlP3 .p111 t x0 x1 x2 := by
  intro t x0 x1 x2
  simp only [hlAlternant, hlTerm, vdm3, hlP2, hlP11, hlP1, hlP3, monSym3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem p7 : finFieldF2.q = 2 ∧ finFieldF3.q = 3 := ⟨rfl, rfl⟩

end OMA.S_mo_491404

namespace OMA.S_mo_491404

theorem qInt_add (q a b : Nat) : qInt q (a + b) = qInt q b + q ^ b * qInt q a := by
  induction b with
  | zero => show qInt q a = 0 + 1 * qInt q a; rw [Nat.zero_add, Nat.one_mul]
  | succ b ih =>
    show 1 + q * qInt q (a + b) = 1 + q * qInt q b + q ^ (b + 1) * qInt q a
    rw [ih, Nat.pow_succ]
    grind

theorem qBinom_gt (q : Nat) : ∀ n k, n < k → qBinom q n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      show q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k = 0
      rw [ih (k + 1) (by omega), ih k (by omega)]
      grind

theorem qBinom_fact (q : Nat) : ∀ n k, k ≤ n → qBinom q n k * qFact q k * qFact q (n - k) = qFact q n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => show 1 * 1 * qFact q (n + 1) = qFact q (n + 1); grind
    | succ k =>
      show (q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k) * (qInt q (k + 1) * qFact q k) *
        qFact q (n + 1 - (k + 1)) = qInt q (n + 1) * qFact q n
      by_cases hkn : k = n
      · subst hkn
        rw [qBinom_gt q k (k + 1) (by omega), Nat.sub_self]
        have h1 := ih k (Nat.le_refl k)
        rw [Nat.sub_self] at h1
        show (q ^ (k + 1) * 0 + qBinom q k k) * (qInt q (k + 1) * qFact q k) * 1 = qInt q (k + 1) * qFact q k
        have h0 : qFact q 0 = 1 := rfl
        rw [h0] at h1
        grind
      · have h1 := ih (k + 1) (by omega)
        have h2 := ih k (by omega)
        have e1 : n + 1 - (k + 1) = n - k := by omega
        have e2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [e1]
        rw [e2] at h2 ⊢
        have hf : qFact q (n - (k + 1) + 1) = qInt q (n - (k + 1) + 1) * qFact q (n - (k + 1)) := rfl
        rw [hf] at h2 ⊢
        have hq : qInt q (n + 1) = qInt q (k + 1) + q ^ (k + 1) * qInt q (n - (k + 1) + 1) := by
          have e3 : n + 1 = (n - (k + 1) + 1) + (k + 1) := by omega
          rw [e3, qInt_add]
        have h1' : qBinom q n (k + 1) * (qInt q (k + 1) * qFact q k) * qFact q (n - (k + 1)) = qFact q n := h1
        rw [hq]
        grind

theorem qpow (q j : Nat) (hq : 1 ≤ q) : q ^ j = (q - 1) * qInt q j + 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction j with
  | zero => rfl
  | succ j ih =>
    show (p + 1) ^ (j + 1) = p * (1 + (p + 1) * qInt (p + 1) j) + 1
    rw [Nat.pow_succ, ih]
    grind

theorem tri_succ (k : Nat) : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
  have e : (k + 1) * (k + 1 - 1) = k * (k - 1) + k * 2 := by
    cases k with
    | zero => rfl
    | succ k =>
      show (k + 1 + 1) * (k + 1) = (k + 1) * k + (k + 1) * 2
      grind
  rw [e, Nat.add_mul_div_right _ _ (by decide)]

theorem glAux (q m : Nat) (hq : 1 ≤ q) : ∀ k, k ≤ m →
    glOrderAux q m k * qFact q (m - k) = (q - 1) ^ k * q ^ (k * (k - 1) / 2) * qFact q m := by
  intro k
  induction k with
  | zero => intro _; show 1 * qFact q m = 1 * q ^ 0 * qFact q m; grind
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have e2 : m - k = (m - (k + 1)) + 1 := by omega
    rw [e2] at h1
    have hf : qFact q (m - (k + 1) + 1) = qInt q (m - (k + 1) + 1) * qFact q (m - (k + 1)) := rfl
    rw [hf] at h1
    have hsub : q ^ m - q ^ k = q ^ k * ((q - 1) * qInt q (m - (k + 1) + 1)) := by
      have hm : q ^ m = q ^ k * q ^ (m - (k + 1) + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hp := qpow q (m - (k + 1) + 1) hq
      rw [hm, hp, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    show (q ^ m - q ^ k) * glOrderAux q m k * qFact q (m - (k + 1)) =
      (q - 1) ^ (k + 1) * q ^ ((k + 1) * (k + 1 - 1) / 2) * qFact q m
    rw [hsub, tri_succ, Nat.pow_add q (k * (k - 1) / 2) k, Nat.pow_succ (q - 1) k]
    grind

theorem p6 : ∀ (q n k : Nat),
      (k ≤ n → qBinom q n k * qFact q k * qFact q (n - k) = qFact q n) ∧
      (1 ≤ q → glOrder q n = (q - 1) ^ n * q ^ (n * (n - 1) / 2) * qFact q n) := by
  intro q n k
  refine ⟨qBinom_fact q n k, fun hq => ?_⟩
  have h := glAux q n hq n (Nat.le_refl n)
  rw [Nat.sub_self] at h
  have h0 : qFact q 0 = 1 := rfl
  rw [h0, Nat.mul_one] at h
  exact h

end OMA.S_mo_491404

namespace OMA.S_mo_491404

theorem ef_of {α β : Type} {N : Nat} (f : α → β) (g : β → α) (h1 : ∀ a, g (f a) = a)
    (h2 : ∀ b, f (g b) = b) (hb : EquivFin β N) : EquivFin α N := by
  obtain ⟨t, i, l, r⟩ := hb
  exact ⟨fun a => t (f a), fun n => g (i n), fun a => by show g (i (t (f a))) = a; rw [l, h1],
    fun n => by show t (f (g (i n))) = n; rw [h2, r]⟩

theorem ef_cast {α : Type} {N M : Nat} (h : N = M) (hb : EquivFin α N) : EquivFin α M := h ▸ hb

theorem ef_fin (n : Nat) : EquivFin (Fin n) n := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

theorem ef_unit : EquivFin Unit 1 :=
  ⟨fun _ => ⟨0, by decide⟩, fun _ => (), fun _ => rfl, fun i => Fin.ext (by have := i.2; omega)⟩

theorem ef_sum {α β : Type} {a b : Nat} (ha : EquivFin α a) (hb : EquivFin β b) :
    EquivFin (α ⊕ β) (a + b) := by
  obtain ⟨ta, ia, la, ra⟩ := ha
  obtain ⟨tb, ib, lb, rb⟩ := hb
  refine ⟨fun x => match x with
      | Sum.inl x => ⟨(ta x).1, by have := (ta x).2; omega⟩
      | Sum.inr y => ⟨a + (tb y).1, by have := (tb y).2; omega⟩,
    fun n => if h : n.1 < a then Sum.inl (ia ⟨n.1, h⟩) else Sum.inr (ib ⟨n.1 - a, by have := n.2; omega⟩),
    ?_, ?_⟩
  · intro x
    cases x with
    | inl x =>
      show (if h : (ta x).1 < a then Sum.inl (ia ⟨(ta x).1, h⟩) else _) = _
      rw [dif_pos (ta x).2]
      exact congrArg Sum.inl (la x)
    | inr y =>
      show (if h : a + (tb y).1 < a then _ else Sum.inr (ib ⟨a + (tb y).1 - a, _⟩)) = _
      rw [dif_neg (by omega)]
      have : (⟨a + (tb y).1 - a, by have := (tb y).2; omega⟩ : Fin b) = tb y := Fin.ext (by simp)
      rw [this, lb]
  · intro n
    dsimp only
    by_cases h : n.1 < a
    · rw [dif_pos h]
      apply Fin.ext
      show (ta (ia ⟨n.1, h⟩)).1 = n.1
      rw [ra]
    · rw [dif_neg h]
      apply Fin.ext
      show a + (tb (ib ⟨n.1 - a, _⟩)).1 = n.1
      rw [rb]
      show a + (n.1 - a) = n.1
      omega

theorem ef_prod {α β : Type} {a b : Nat} (ha : EquivFin α a) (hb : EquivFin β b) :
    EquivFin (α × β) (a * b) := by
  obtain ⟨ta, ia, la, ra⟩ := ha
  obtain ⟨tb, ib, lb, rb⟩ := hb
  have bound : ∀ (i : Fin a) (j : Fin b), i.1 * b + j.1 < a * b := by
    intro i j
    have h1 : i.1 * b + j.1 < i.1 * b + b := by have := j.2; omega
    have h2 : i.1 * b + b = (i.1 + 1) * b := by rw [Nat.succ_mul]
    have h3 : (i.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.2
    omega
  have bpos : ∀ n : Fin (a * b), 0 < b := by
    intro n
    cases b with
    | zero => have h := n.2; have h0 : a * 0 = 0 := Nat.mul_zero a; omega
    | succ b => omega
  refine ⟨fun x => ⟨(ta x.1).1 * b + (tb x.2).1, bound _ _⟩,
    fun n => (ia ⟨n.1 / b, (Nat.div_lt_iff_lt_mul (bpos n)).2 n.2⟩, ib ⟨n.1 % b, Nat.mod_lt _ (bpos n)⟩),
    ?_, ?_⟩
  · intro x
    obtain ⟨x1, x2⟩ := x
    have hb0 : 0 < b := by have := (tb x2).2; omega
    have e1 : ((ta x1).1 * b + (tb x2).1) / b = (ta x1).1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb0, Nat.div_eq_of_lt (tb x2).2, Nat.zero_add]
    have e2 : ((ta x1).1 * b + (tb x2).1) % b = (tb x2).1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (tb x2).2]
    refine Prod.ext ?_ ?_
    · show ia ⟨((ta x1).1 * b + (tb x2).1) / b, _⟩ = x1
      have : (⟨((ta x1).1 * b + (tb x2).1) / b, (Nat.div_lt_iff_lt_mul hb0).2 (bound _ _)⟩ : Fin a) = ta x1 :=
        Fin.ext e1
      rw [this, la]
    · show ib ⟨((ta x1).1 * b + (tb x2).1) % b, _⟩ = x2
      have : (⟨((ta x1).1 * b + (tb x2).1) % b, Nat.mod_lt _ hb0⟩ : Fin b) = tb x2 := Fin.ext e2
      rw [this, lb]
  · intro n
    apply Fin.ext
    show (ta (ia _)).1 * b + (tb (ib _)).1 = n.1
    rw [ra, rb]
    show n.1 / b * b + n.1 % b = n.1
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n.1 b

theorem ef_ne (n : Nat) (z : Fin n) : EquivFin { x : Fin n // x ≠ z } (n - 1) := by
  refine ⟨fun x => if h : x.1.1 < z.1 then ⟨x.1.1, by omega⟩ else ⟨x.1.1 - 1, by have := x.1.2; omega⟩,
    fun i => if h : i.1 < z.1 then ⟨⟨i.1, by omega⟩, fun e => by rw [← e] at h; exact Nat.lt_irrefl _ h⟩
      else ⟨⟨i.1 + 1, by have := i.2; omega⟩, fun e => by
        have := congrArg Fin.val e; simp at this; omega⟩, ?_, ?_⟩
  · intro x
    obtain ⟨⟨xv, xl⟩, xne⟩ := x
    have hne : xv ≠ z.1 := fun e => xne (Fin.ext e)
    by_cases h : xv < z.1
    · simp only [dif_pos h]
    · simp only [dif_neg h]
      have h2 : ¬ (xv - 1 < z.1) := by omega
      simp only [dif_neg h2]
      apply Subtype.ext; apply Fin.ext; show xv - 1 + 1 = xv; omega
  · intro i
    by_cases h : i.1 < z.1
    · simp only [dif_pos h]
    · simp only [dif_neg h]
      have h2 : ¬ (i.1 + 1 < z.1) := by omega
      simp only [dif_neg h2]
      apply Fin.ext; show i.1 + 1 - 1 = i.1; omega

end OMA.S_mo_491404

namespace OMA.S_mo_491404

def FF (K : FinField) : Type := Fin K.q

section ringF
variable (K : FinField)

theorem f_add_left_neg (a : Fin K.q) : K.add (K.neg a) a = K.zero := by rw [K.add_comm, K.add_neg]
theorem f_add_zero (a : Fin K.q) : K.add a K.zero = a := by rw [K.add_comm, K.zero_add]
theorem f_mul_one (a : Fin K.q) : K.mul a K.one = a := by rw [K.mul_comm, K.one_mul]
theorem f_right_distrib (a b c : Fin K.q) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
theorem f_mul_zero (a : Fin K.q) : K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h1
  rw [← K.add_assoc, f_add_left_neg, K.zero_add] at h2
  exact h2
theorem f_zero_mul (a : Fin K.q) : K.mul K.zero a = K.zero := by rw [K.mul_comm, f_mul_zero]
theorem f_neg_unique {a b : Fin K.q} (h : K.add a b = K.zero) : K.neg a = b := by
  have := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, f_add_left_neg, K.zero_add, f_add_zero] at this
  exact this.symm
theorem f_neg_neg (a : Fin K.q) : K.neg (K.neg a) = a := by
  apply f_neg_unique; exact f_add_left_neg K a
theorem f_neg_mul (a b : Fin K.q) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  apply Eq.symm; apply f_neg_unique
  rw [← f_right_distrib, K.add_neg, f_zero_mul]
theorem f_neg_zero : K.neg K.zero = (K.zero : Fin K.q) := by
  apply f_neg_unique; exact K.zero_add K.zero

def fnat : Nat → FF K
  | 0 => K.zero
  | 1 => K.one
  | n + 2 => K.add (fnat (n + 1)) K.one

def fint : Int → FF K
  | Int.ofNat n => fnat K n
  | Int.negSucc n => K.neg (fnat K (n + 1))

def fpow (a : FF K) : Nat → FF K
  | 0 => fnat K 1
  | n + 1 => K.mul (fpow a n) a

instance instAddF : Add (FF K) := ⟨K.add⟩
instance instMulF : Mul (FF K) := ⟨K.mul⟩
instance instNegF : Neg (FF K) := ⟨K.neg⟩
instance instSubF : Sub (FF K) := ⟨fun a b => K.add a (K.neg b)⟩
instance instNatCastF : NatCast (FF K) := ⟨fnat K⟩
instance instIntCastF : IntCast (FF K) := ⟨fint K⟩
instance instOfNatF (n : Nat) : OfNat (FF K) n := ⟨fnat K n⟩
instance instNSmulF : SMul Nat (FF K) := ⟨fun n a => K.mul (fnat K n) a⟩
instance instZSmulF : SMul Int (FF K) := ⟨fun i a => K.mul (fint K i) a⟩
instance instPowF : HPow (FF K) Nat (FF K) := ⟨fpow K⟩

theorem fint_neg (i : Int) : (fint K (-i) : Fin K.q) = K.neg (fint K i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => show fint K 0 = K.neg K.zero; rw [f_neg_zero]; rfl
    | succ n => rfl
  | negSucc n => exact (f_neg_neg K _).symm

instance instCommRingF : Lean.Grind.CommRing (FF K) where
  add_zero := fun a => f_add_zero K a
  add_comm := K.add_comm
  add_assoc := K.add_assoc
  mul_assoc := K.mul_assoc
  mul_one := fun a => by
    exact f_mul_one K a
  one_mul := fun a => by
    exact K.one_mul a
  left_distrib := K.left_distrib
  right_distrib := f_right_distrib K
  zero_mul := f_zero_mul K
  mul_zero := f_mul_zero K
  pow_zero := fun a => rfl
  pow_succ := fun a n => rfl
  ofNat_succ := fun n => by
    cases n with
    | zero => exact (K.zero_add K.one).symm
    | succ n => rfl
  ofNat_eq_natCast := fun n => rfl
  nsmul_eq_natCast_mul := fun n a => rfl
  neg_add_cancel := f_add_left_neg K
  sub_eq_add_neg := fun a b => rfl
  neg_zsmul := fun i a => by
    show K.mul (fint K (-i)) a = K.neg (K.mul (fint K i) a)
    exact (congrArg (fun t => K.mul t a) (fint_neg K i)).trans (f_neg_mul K _ _)
  zsmul_natCast_eq_nsmul := fun n a => rfl
  intCast_ofNat := fun n => rfl
  intCast_neg := fun i => fint_neg K i
  mul_comm := K.mul_comm

theorem one_def : @Eq (FF K) K.one 1 := rfl

theorem f_inv (a : FF K) (ha : a ≠ K.zero) : ∃ ai : FF K, a * ai = 1 := by
  refine ⟨K.inv a, ?_⟩
  exact (K.mul_inv a ha).trans (one_def K)

theorem f_sq (a : FF K) (h : K.mul a a = K.zero) : a = K.zero := by
  by_cases ha : a = K.zero
  · exact ha
  · obtain ⟨ai, hi⟩ := f_inv K a ha
    change a * a = 0 at h
    change a = 0
    have : a = a * (a * ai) := by rw [hi]; grind
    grind

theorem f_prod (a b : FF K) (h : K.mul a b = K.zero) : a = K.zero ∨ b = K.zero := by
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    obtain ⟨ai, hi⟩ := f_inv K a ha
    change a * b = 0 at h
    change b = 0
    have : b = (a * ai) * b := by rw [hi]; grind
    grind

end ringF
end OMA.S_mo_491404

namespace OMA.S_mo_491404

section L
variable (K : FinField)

theorem line_ext (v w : Line3 K) (h1 : v.1.1 = w.1.1) (h2 : v.1.2.1 = w.1.2.1) (h3 : v.1.2.2 = w.1.2.2) :
    v = w := by
  obtain ⟨⟨v1, v2, v3⟩, hv⟩ := v
  obtain ⟨⟨w1, w2, w3⟩, hw⟩ := w
  change v1 = w1 at h1; change v2 = w2 at h2; change v3 = w3 at h3
  subst h1; subst h2; subst h3; rfl

theorem line_cases (v : Line3 K) : v.1.1 = K.one ∨ (v.1.1 = K.zero ∧ v.1.2.1 = K.one) ∨
    (v.1.1 = K.zero ∧ v.1.2.1 = K.zero ∧ v.1.2.2 = K.one) := v.2

theorem zne : K.zero ≠ K.one := fun h => K.one_ne_zero h.symm

def mkL (a b c : Fin K.q) (h : IsNormVec3 K ((a, b, c) : Vec3 K)) : Line3 K := ⟨(a, b, c), h⟩

def lnF (v : Line3 K) : (Fin K.q × Fin K.q) ⊕ (Fin K.q ⊕ Unit) :=
  if v.1.1 = K.one then Sum.inl (v.1.2.1, v.1.2.2)
  else if v.1.2.1 = K.one then Sum.inr (Sum.inl v.1.2.2) else Sum.inr (Sum.inr ())

def lnG : (Fin K.q × Fin K.q) ⊕ (Fin K.q ⊕ Unit) → Line3 K
  | Sum.inl (a, b) => mkL K K.one a b (Or.inl rfl)
  | Sum.inr (Sum.inl b) => mkL K K.zero K.one b (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | Sum.inr (Sum.inr _) => mkL K K.zero K.zero K.one (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

theorem lnGF (v : Line3 K) : lnG K (lnF K v) = v := by
  unfold lnF
  rcases line_cases K v with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [if_pos h]
    exact line_ext K _ _ h.symm rfl rfl
  · rw [if_neg (by rw [h1]; exact zne K), if_pos h2]
    exact line_ext K _ _ h1.symm h2.symm rfl
  · rw [if_neg (by rw [h1]; exact zne K), if_neg (by rw [h2]; exact zne K)]
    exact line_ext K _ _ h1.symm h2.symm h3.symm

theorem lnFG (t : (Fin K.q × Fin K.q) ⊕ (Fin K.q ⊕ Unit)) : lnF K (lnG K t) = t := by
  rcases t with ⟨a, b⟩ | b | u
  · show (if K.one = K.one then _ else _) = _
    rw [if_pos rfl]; rfl
  · show (if K.zero = K.one then _ else if K.one = K.one then _ else _) = _
    rw [if_neg (zne K), if_pos rfl]; rfl
  · show (if K.zero = K.one then _ else if K.zero = K.one then _ else _) = _
    rw [if_neg (zne K), if_neg (zne K)]

theorem ef_line : EquivFin (Line3 K) (K.q * K.q + (K.q + 1)) :=
  ef_of (lnF K) (lnG K) (lnGF K) (lnFG K)
    (ef_sum (ef_prod (ef_fin K.q) (ef_fin K.q)) (ef_sum (ef_fin K.q) ef_unit))

theorem inv111 (v : Vec3 K) : LineInv K .p111 v :=
  ⟨K.zero, by
    show ((K.zero, K.zero, K.zero) : Vec3 K) = (K.mul K.zero v.1, K.mul K.zero v.2.1, K.mul K.zero v.2.2)
    rw [f_zero_mul, f_zero_mul, f_zero_mul]⟩

theorem ef_inv111 : EquivFin (InvLine3 K .p111) (spalt12Count .p111 K.q) := by
  refine ef_cast (by show K.q * K.q + (K.q + 1) = 1 + (K.q * K.q + K.q); omega) ?_
  refine ef_of (fun l => l.1) (fun v => ⟨v, inv111 K v.1⟩) (fun l => rfl) (fun v => rfl) (ef_line K)

-- components of an invariance equation
theorem comp3 {a b : Vec3 K} (h : a = b) : a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 := by
  subst h; exact ⟨rfl, rfl, rfl⟩

theorem inv21_cases (v : Line3 K) (h : LineInv K .p21 v.1) :
    (v.1.1 = K.one ∧ v.1.2.1 = K.zero) ∨ (v.1.1 = K.zero ∧ v.1.2.1 = K.zero ∧ v.1.2.2 = K.one) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨e1, e2, e3⟩ := comp3 K hc
  change v.1.2.1 = K.mul c v.1.1 at e1
  change K.zero = K.mul c v.1.2.1 at e2
  rcases line_cases K v with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨h, ?_⟩
    rw [h, f_mul_one] at e1
    rw [e1] at e2
    rw [e1]
    exact f_sq K c e2.symm
  · exfalso
    rw [h1, f_mul_zero, h2] at e1
    exact K.one_ne_zero e1
  · right; exact ⟨h1, h2, h3⟩

theorem inv3_eq (v : Line3 K) (h : LineInv K .p3 v.1) :
    v.1.1 = K.one ∧ v.1.2.1 = K.zero ∧ v.1.2.2 = K.zero := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨e1, e2, e3⟩ := comp3 K hc
  change v.1.2.1 = K.mul c v.1.1 at e1
  change v.1.2.2 = K.mul c v.1.2.1 at e2
  change K.zero = K.mul c v.1.2.2 at e3
  rcases line_cases K v with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h, f_mul_one] at e1
    rw [e1] at e2
    rw [e2] at e3
    have hc0 : c = K.zero := by
      rcases f_prod K c (K.mul c c) e3.symm with h0 | h0
      · exact h0
      · exact f_sq K c h0
    refine ⟨h, ?_, ?_⟩
    · rw [e1, hc0]
    · rw [e2, hc0, f_zero_mul]
  · exfalso
    rw [h1, f_mul_zero, h2] at e1
    exact K.one_ne_zero e1
  · exfalso
    rw [h2, f_mul_zero, h3] at e2
    exact K.one_ne_zero e2

end L
end OMA.S_mo_491404

namespace OMA.S_mo_491404

section L4
variable (K : FinField)

theorem zm (a : Fin K.q) : K.mul K.zero a = K.zero := f_zero_mul K a
theorem mz (a : Fin K.q) : K.mul a K.zero = K.zero := f_mul_zero K a
theorem om (a : Fin K.q) : K.mul K.one a = a := K.one_mul a
theorem mo (a : Fin K.q) : K.mul a K.one = a := f_mul_one K a
theorem za (a : Fin K.q) : K.add K.zero a = a := K.zero_add a
theorem az (a : Fin K.q) : K.add a K.zero = a := f_add_zero K a

theorem inv_zero_vec (μ : Partition3) (v : Vec3 K) (h : nilpOp K μ v = ((K.zero, K.zero, K.zero) : Vec3 K)) :
    LineInv K μ v :=
  ⟨K.zero, by
    rw [h]
    show ((K.zero, K.zero, K.zero) : Vec3 K) = (K.mul K.zero v.1, K.mul K.zero v.2.1, K.mul K.zero v.2.2)
    rw [zm, zm, zm]⟩

-- InvLine3 p21 : lines (1,0,b) and (0,0,1)
def il21G : Fin K.q ⊕ Unit → InvLine3 K .p21
  | Sum.inl b => ⟨mkL K K.one K.zero b (Or.inl rfl), inv_zero_vec K .p21 _ rfl⟩
  | Sum.inr _ => ⟨mkL K K.zero K.zero K.one (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), inv_zero_vec K .p21 _ rfl⟩

def il21F (l : InvLine3 K .p21) : Fin K.q ⊕ Unit :=
  if l.1.1.1 = K.one then Sum.inl l.1.1.2.2 else Sum.inr ()

theorem il_ext {μ : Partition3} (l l' : InvLine3 K μ) (h : l.1 = l'.1) : l = l' := Subtype.ext h

theorem il21GF (l : InvLine3 K .p21) : il21G K (il21F K l) = l := by
  apply il_ext
  unfold il21F
  rcases inv21_cases K l.1 l.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [if_pos h1]
    exact line_ext K _ _ h1.symm h2.symm rfl
  · rw [if_neg (by rw [h1]; exact zne K)]
    exact line_ext K _ _ h1.symm h2.symm h3.symm

theorem il21FG (t : Fin K.q ⊕ Unit) : il21F K (il21G K t) = t := by
  rcases t with b | u
  · show (if K.one = K.one then _ else _) = _
    rw [if_pos rfl]; rfl
  · show (if K.zero = K.one then _ else _) = _
    rw [if_neg (zne K)]

theorem ef_inv21 : EquivFin (InvLine3 K .p21) (spalt12Count .p21 K.q) := by
  refine ef_cast (by show K.q + 1 = 1 + K.q; omega) ?_
  exact ef_of (il21F K) (il21G K) (il21GF K) (il21FG K) (ef_sum (ef_fin K.q) ef_unit)

theorem ef_inv3 : EquivFin (InvLine3 K .p3) (spalt12Count .p3 K.q) := by
  refine ef_cast (by show 1 = 1 + 0; rfl) ?_
  refine ef_of (fun _ => ())
    (fun _ => ⟨mkL K K.one K.zero K.zero (Or.inl rfl), inv_zero_vec K .p3 _ rfl⟩) ?_ (fun _ => rfl) ef_unit
  intro l
  apply il_ext
  obtain ⟨h1, h2, h3⟩ := inv3_eq K l.1 l.2
  exact line_ext K _ _ h1.symm h2.symm h3.symm

-- Hall sets
theorem qz100 : QuotZero K .p21 ((K.one, K.zero, K.zero) : Vec3 K) := by
  intro x
  refine ⟨x.2.1, ?_⟩
  show ((x.2.1, K.zero, K.zero) : Vec3 K) = (K.mul x.2.1 K.one, K.mul x.2.1 K.zero, K.mul x.2.1 K.zero)
  rw [mo, mz]

theorem qz_eq (v : Line3 K) (h : LineInv K .p21 v.1) (hq : QuotZero K .p21 v.1) :
    v.1.1 = K.one ∧ v.1.2.1 = K.zero ∧ v.1.2.2 = K.zero := by
  obtain ⟨c, hc⟩ := hq ((K.zero, K.one, K.zero) : Vec3 K)
  obtain ⟨e1, e2, e3⟩ := comp3 K hc
  change K.one = K.mul c v.1.1 at e1
  change K.zero = K.mul c v.1.2.2 at e3
  rcases inv21_cases K v h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine ⟨h1, h2, ?_⟩
    rw [h1, mo] at e1
    rw [← e1, om] at e3
    exact e3.symm
  · exfalso
    rw [h1, mz] at e1
    exact K.one_ne_zero e1

theorem ef_hall11 : EquivFin (HallSub21To11 K) 1 := by
  refine ef_of (fun _ => ())
    (fun _ => ⟨⟨mkL K K.one K.zero K.zero (Or.inl rfl), inv_zero_vec K .p21 _ rfl⟩, qz100 K⟩) ?_ (fun _ => rfl) ef_unit
  intro l
  apply Subtype.ext
  apply il_ext
  obtain ⟨h1, h2, h3⟩ := qz_eq K l.1.1 l.1.2 l.2
  exact line_ext K _ _ h1.symm h2.symm h3.symm

theorem not_qz001 : ¬ QuotZero K .p21 ((K.zero, K.zero, K.one) : Vec3 K) := by
  intro hq
  obtain ⟨c, hc⟩ := hq ((K.zero, K.one, K.zero) : Vec3 K)
  obtain ⟨e1, _, _⟩ := comp3 K hc
  change K.one = K.mul c K.zero at e1
  rw [mz] at e1
  exact K.one_ne_zero e1

def h2G : { b : Fin K.q // b ≠ K.zero } ⊕ Unit → HallSub21To2 K
  | Sum.inl b => ⟨⟨mkL K K.one K.zero b.1 (Or.inl rfl), inv_zero_vec K .p21 _ rfl⟩, fun hq =>
      b.2 (qz_eq K (mkL K K.one K.zero b.1 (Or.inl rfl)) (inv_zero_vec K .p21 _ rfl) hq).2.2⟩
  | Sum.inr _ => ⟨⟨mkL K K.zero K.zero K.one (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), inv_zero_vec K .p21 _ rfl⟩,
      not_qz001 K⟩

def h2F (l : HallSub21To2 K) : { b : Fin K.q // b ≠ K.zero } ⊕ Unit :=
  if h : l.1.1.1.1 = K.one then
    Sum.inl ⟨l.1.1.1.2.2, fun h3 => l.2 (by
      have e : l.1.1.1 = ((K.one, K.zero, K.zero) : Vec3 K) := by
        rcases inv21_cases K l.1.1 l.1.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3'⟩
        · exact Prod.ext h1 (Prod.ext h2 h3)
        · exact absurd (h1.symm.trans h) (zne K)
      rw [e]; exact qz100 K)⟩
  else Sum.inr ()

theorem h2GF (l : HallSub21To2 K) : h2G K (h2F K l) = l := by
  apply Subtype.ext
  apply il_ext
  unfold h2F
  rcases inv21_cases K l.1.1 l.1.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [dif_pos h1]
    exact line_ext K _ _ h1.symm h2.symm rfl
  · rw [dif_neg (by rw [h1]; exact zne K)]
    exact line_ext K _ _ h1.symm h2.symm h3.symm

theorem h2FG (t : { b : Fin K.q // b ≠ K.zero } ⊕ Unit) : h2F K (h2G K t) = t := by
  rcases t with b | u
  · show (if h : K.one = K.one then _ else _) = _
    rw [dif_pos rfl]
    obtain ⟨bv, bp⟩ := b
    rfl
  · show (if h : K.zero = K.one then _ else _) = _
    rw [dif_neg (zne K)]

theorem ef_hall2 : EquivFin (HallSub21To2 K) K.q := by
  have hq := K.hq
  refine ef_cast (by omega : K.q - 1 + 1 = K.q) ?_
  exact ef_of (h2F K) (h2G K) (h2GF K) (h2FG K) (ef_sum (ef_ne K.q K.zero) ef_unit)

end L4
end OMA.S_mo_491404

namespace OMA.S_mo_491404

section L5
variable (K : FinField)

theorem dotv (w1 w2 w3 v1 v2 v3 : Fin K.q) :
    dot3 K ((w1, w2, w3) : Vec3 K) ((v1, v2, v3) : Vec3 K) =
      K.add (K.add (K.mul w1 v1) (K.mul w2 v2)) (K.mul w3 v3) := rfl

theorem pl_split (w : Plane3 K) : w.1 = ((w.1.1, w.1.2.1, w.1.2.2) : Vec3 K) := rfl

theorem pinv21_eq (w : Plane3 K) (h : PlaneInv K .p21 w.1) : w.1.1 = K.zero := by
  rcases line_cases K w with h1 | ⟨h1, _⟩ | ⟨h1, _, _⟩
  · exfalso
    have hx := h ((K.neg w.1.2.1, K.one, K.zero) : Vec3 K) (by
      rw [pl_split K w, dotv, h1, om, mo, mz, f_add_left_neg, az])
    rw [pl_split K w] at hx
    change K.add (K.add (K.mul w.1.1 K.one) (K.mul w.1.2.1 K.zero)) (K.mul w.1.2.2 K.zero) = K.zero at hx
    rw [h1, mo, mz, mz, az, az] at hx
    exact K.one_ne_zero hx
  · exact h1
  · exact h1

theorem pinv21_of (w : Vec3 K) (h0 : w.1 = K.zero) : PlaneInv K .p21 w := by
  intro x _
  show K.add (K.add (K.mul w.1 x.2.1) (K.mul w.2.1 K.zero)) (K.mul w.2.2 K.zero) = K.zero
  rw [h0, zm, mz, mz, az, az]

theorem pinv3_eq (w : Plane3 K) (h : PlaneInv K .p3 w.1) :
    w.1.1 = K.zero ∧ w.1.2.1 = K.zero ∧ w.1.2.2 = K.one := by
  rcases line_cases K w with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exfalso
    have hx := h ((K.neg w.1.2.1, K.one, K.zero) : Vec3 K) (by
      rw [pl_split K w, dotv, h1, om, mo, mz, f_add_left_neg, az])
    rw [pl_split K w] at hx
    change K.add (K.add (K.mul w.1.1 K.one) (K.mul w.1.2.1 K.zero)) (K.mul w.1.2.2 K.zero) = K.zero at hx
    rw [h1, mo, mz, mz, az, az] at hx
    exact K.one_ne_zero hx
  · exfalso
    have hx := h ((K.zero, K.neg w.1.2.2, K.one) : Vec3 K) (by
      rw [pl_split K w, dotv, h1, h2, zm, om, mo, za, K.add_comm, K.add_neg])
    rw [pl_split K w] at hx
    change K.add (K.add (K.mul w.1.1 (K.neg w.1.2.2)) (K.mul w.1.2.1 K.one)) (K.mul w.1.2.2 K.zero) = K.zero at hx
    rw [h1, h2, zm, mo, mz, za, az] at hx
    exact K.one_ne_zero hx
  · exact ⟨h1, h2, h3⟩

theorem pinv3_of : PlaneInv K .p3 ((K.zero, K.zero, K.one) : Vec3 K) := by
  intro x _
  show K.add (K.add (K.mul K.zero x.2.1) (K.mul K.zero x.2.2)) (K.mul K.one K.zero) = K.zero
  rw [zm, zm, om, za, za]

def mkS (μ : Partition3) (v : Line3 K) (w : Plane3 K) (hd : dot3 K w.1 v.1 = K.zero)
    (hl : LineInv K μ v.1) (hp : PlaneInv K μ w.1) : SpringerFiber3 K μ :=
  ⟨⟨(v, w), hd⟩, hl, hp⟩

theorem sf_ext {μ : Partition3} (s s' : SpringerFiber3 K μ) (h1 : s.1.1.1 = s'.1.1.1)
    (h2 : s.1.1.2 = s'.1.1.2) : s = s' := by
  obtain ⟨⟨⟨v, w⟩, hd⟩, hs⟩ := s
  obtain ⟨⟨⟨v', w'⟩, hd'⟩, hs'⟩ := s'
  change v = v' at h1; change w = w' at h2
  subst h1; subst h2; rfl

def mkP (a b c : Fin K.q) (h : IsNormVec3 K ((a, b, c) : Vec3 K)) : Plane3 K := ⟨(a, b, c), h⟩

theorem ef_sp3 : EquivFin (SpringerFiber3 K .p3) (springerCount .p3 K.q) := by
  refine ef_cast (by rfl : 1 = springerCount .p3 K.q) ?_
  refine ef_of (fun _ => ())
    (fun _ => mkS K .p3 (mkL K K.one K.zero K.zero (Or.inl rfl))
      (mkP K K.zero K.zero K.one (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
      (by show dot3 K ((K.zero, K.zero, K.one) : Vec3 K) ((K.one, K.zero, K.zero) : Vec3 K) = K.zero
          rw [dotv, zm, zm, om, za, za])
      (inv_zero_vec K .p3 _ rfl) (pinv3_of K)) ?_ (fun _ => rfl) ef_unit
  intro s
  obtain ⟨h1, h2, h3⟩ := inv3_eq K s.1.1.1 s.2.1
  obtain ⟨g1, g2, g3⟩ := pinv3_eq K s.1.1.2 s.2.2
  exact sf_ext K _ _ (line_ext K _ _ h1.symm h2.symm h3.symm) (line_ext K _ _ g1.symm g2.symm g3.symm)

end L5
end OMA.S_mo_491404

namespace OMA.S_mo_491404

section L6
variable (K : FinField)

abbrev T21 (K : FinField) := Fin K.q ⊕ ({ b : Fin K.q // b ≠ K.zero } ⊕ (Unit ⊕ Unit))

def s21G : T21 K → SpringerFiber3 K .p21
  | Sum.inl d => mkS K .p21 (mkL K K.one K.zero K.zero (Or.inl rfl))
      (mkP K K.zero K.one d (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (by show dot3 K ((K.zero, K.one, d) : Vec3 K) ((K.one, K.zero, K.zero) : Vec3 K) = K.zero
          rw [dotv, zm, om, mz, za, za])
      (inv_zero_vec K .p21 _ rfl) (pinv21_of K _ rfl)
  | Sum.inr (Sum.inl b) => mkS K .p21 (mkL K K.one K.zero b.1 (Or.inl rfl))
      (mkP K K.zero K.one K.zero (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (by show dot3 K ((K.zero, K.one, K.zero) : Vec3 K) ((K.one, K.zero, b.1) : Vec3 K) = K.zero
          rw [dotv, zm, om, zm, za, za])
      (inv_zero_vec K .p21 _ rfl) (pinv21_of K _ rfl)
  | Sum.inr (Sum.inr (Sum.inl _)) => mkS K .p21 (mkL K K.one K.zero K.zero (Or.inl rfl))
      (mkP K K.zero K.zero K.one (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
      (by show dot3 K ((K.zero, K.zero, K.one) : Vec3 K) ((K.one, K.zero, K.zero) : Vec3 K) = K.zero
          rw [dotv, zm, zm, om, za, za])
      (inv_zero_vec K .p21 _ rfl) (pinv21_of K _ rfl)
  | Sum.inr (Sum.inr (Sum.inr _)) => mkS K .p21 (mkL K K.zero K.zero K.one (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
      (mkP K K.zero K.one K.zero (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (by show dot3 K ((K.zero, K.one, K.zero) : Vec3 K) ((K.zero, K.zero, K.one) : Vec3 K) = K.zero
          rw [dotv, zm, mz, mo, za, za])
      (inv_zero_vec K .p21 _ rfl) (pinv21_of K _ rfl)

def s21F (s : SpringerFiber3 K .p21) : T21 K :=
  if s.1.1.1.1.1 = K.one then
    (if s.1.1.2.1.2.1 = K.one then
      (if hb : s.1.1.1.1.2.2 = K.zero then Sum.inl s.1.1.2.1.2.2 else Sum.inr (Sum.inl ⟨s.1.1.1.1.2.2, hb⟩))
     else Sum.inr (Sum.inr (Sum.inl ())))
  else Sum.inr (Sum.inr (Sum.inr ()))

theorem sf_dot {μ : Partition3} (s : SpringerFiber3 K μ) :
    K.add (K.add (K.mul s.1.1.2.1.1 s.1.1.1.1.1) (K.mul s.1.1.2.1.2.1 s.1.1.1.1.2.1))
      (K.mul s.1.1.2.1.2.2 s.1.1.1.1.2.2) = K.zero := s.1.2

theorem s21GF (s : SpringerFiber3 K .p21) : s21G K (s21F K s) = s := by
  have hd := sf_dot K s
  have hw1 := pinv21_eq K s.1.1.2 s.2.2
  unfold s21F
  rcases inv21_cases K s.1.1.1 s.2.1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [if_pos h1]
    rcases line_cases K s.1.1.2 with g1 | ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
    · exact absurd (g1.symm.trans hw1) K.one_ne_zero
    · rw [if_pos g2]
      rw [h1, h2, g1, g2] at hd; simp only [zm, mz, om, mo, za, az] at hd
      by_cases hb : s.1.1.1.1.2.2 = K.zero
      · rw [dif_pos hb]
        exact sf_ext K _ _ (line_ext K _ _ h1.symm h2.symm hb.symm) (line_ext K _ _ g1.symm g2.symm rfl)
      · rw [dif_neg hb]
        have hd0 : s.1.1.2.1.2.2 = K.zero := by
          rcases f_prod K _ _ hd with e | e
          · exact e
          · exact absurd e hb
        exact sf_ext K _ _ (line_ext K _ _ h1.symm h2.symm rfl) (line_ext K _ _ g1.symm g2.symm hd0.symm)
    · rw [if_neg (by rw [g2]; exact zne K)]
      rw [h1, h2, g1, g2, g3] at hd; simp only [zm, mz, om, mo, za, az] at hd
      exact sf_ext K _ _ (line_ext K _ _ h1.symm h2.symm hd.symm) (line_ext K _ _ g1.symm g2.symm g3.symm)
  · rw [if_neg (by rw [h1]; exact zne K)]
    rcases line_cases K s.1.1.2 with g1 | ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
    · exact absurd (g1.symm.trans hw1) K.one_ne_zero
    · rw [h1, h2, h3, g1, g2] at hd; simp only [zm, mz, om, mo, za, az] at hd
      exact sf_ext K _ _ (line_ext K _ _ h1.symm h2.symm h3.symm) (line_ext K _ _ g1.symm g2.symm hd.symm)
    · exfalso
      rw [h1, h2, h3, g1, g2, g3] at hd; simp only [zm, mz, om, mo, za, az] at hd
      exact K.one_ne_zero hd

theorem s21FG (t : T21 K) : s21F K (s21G K t) = t := by
  rcases t with d | ⟨b, hb⟩ | u | u
  · show (if K.one = K.one then (if K.one = K.one then (if hb : K.zero = K.zero then _ else _) else _) else _) = _
    rw [if_pos rfl, if_pos rfl, dif_pos rfl]; rfl
  · show (if K.one = K.one then (if K.one = K.one then (if hb' : b = K.zero then _ else _) else _) else _) = _
    rw [if_pos rfl, if_pos rfl, dif_neg hb]; rfl
  · show (if K.one = K.one then (if K.zero = K.one then _ else _) else _) = _
    rw [if_pos rfl, if_neg (zne K)]
  · show (if K.zero = K.one then _ else _) = _
    rw [if_neg (zne K)]

theorem ef_sp21 : EquivFin (SpringerFiber3 K .p21) (springerCount .p21 K.q) := by
  have hq := K.hq
  refine ef_cast (by show K.q + (K.q - 1 + (1 + 1)) = 1 * 1 + 2 * K.q + 1 * 0; omega) ?_
  exact ef_of (s21F K) (s21G K) (s21GF K) (s21FG K)
    (ef_sum (ef_fin K.q) (ef_sum (ef_ne K.q K.zero) (ef_sum ef_unit ef_unit)))

end L6
end OMA.S_mo_491404

namespace OMA.S_mo_491404

section L7
variable (K : FinField)

theorem f10 : (1 : FF K) ≠ 0 := K.one_ne_zero

theorem fl1a (v1 v2 v3 w1 w2 w3 bi : FF K) (h1 : v1 = 1) (g1 : w1 = 1) (hbi : v3 * bi = 1)
    (hd : w1 * v1 + w2 * v2 + w3 * v3 = 0) : w3 = -((1 + w2 * v2) * bi) := by
  subst h1 g1
  have : w3 = w3 * (v3 * bi) := by rw [hbi]; grind
  grind

theorem fl1b_a (v1 v2 v3 w1 w2 w3 : FF K) (h1 : v1 = 1) (g1 : w1 = 1) (hb : v3 = 0)
    (hd : w1 * v1 + w2 * v2 + w3 * v3 = 0) : v2 ≠ 0 := by
  have h10 := f10 K
  intro h; subst h1 g1 hb h
  have e : (1 : FF K) * 1 + w2 * 0 + w3 * 0 = 1 := by grind
  exact h10 (e.symm.trans hd)

theorem fl1b_c (v1 v2 v3 w1 w2 w3 ai : FF K) (h1 : v1 = 1) (g1 : w1 = 1) (hb : v3 = 0)
    (hai : v2 * ai = 1) (hd : w1 * v1 + w2 * v2 + w3 * v3 = 0) : w2 = -ai := by
  subst h1 g1 hb
  have : w2 = w2 * (v2 * ai) := by rw [hai]; grind
  grind

theorem fl2 (v1 v2 v3 w1 w2 w3 : FF K) (h1 : v1 = 1) (g1 : w1 = 0) (g2 : w2 = 1)
    (hd : w1 * v1 + w2 * v2 + w3 * v3 = 0) : v2 = -(w3 * v3) := by
  subst h1 g1 g2; grind

theorem fl3 (v1 v2 v3 w1 w2 w3 : FF K) (h1 : v1 = 1) (g1 : w1 = 0) (g2 : w2 = 0) (g3 : w3 = 1)
    (hd : w1 * v1 + w2 * v2 + w3 * v3 = 0) : v3 = 0 := by
  subst h1 g1 g2 g3; grind

theorem fl4 (v1 v2 v3 w1 w2 w3 : FF K) (h1 : v1 = 0) (h2 : v2 = 1) (g1 : w1 = 1)
    (hd : w1 * v1 + w2 * v2 + w3 * v3 = 0) : w2 = -(w3 * v3) := by
  subst h1 h2 g1; grind

theorem fl5a (v1 v2 v3 w1 w2 w3 : FF K) (h1 : v1 = 0) (h2 : v2 = 1) (g1 : w1 = 0) (g2 : w2 = 1)
    (hd : w1 * v1 + w2 * v2 + w3 * v3 = 0) : v3 ≠ 0 := by
  have h10 := f10 K
  intro h; subst h1 h2 g1 g2 h
  have e : (0 : FF K) * 0 + 1 * 1 + w3 * 0 = 1 := by grind
  exact h10 (e.symm.trans hd)

theorem fl5b (v1 v2 v3 w1 w2 w3 bi : FF K) (h1 : v1 = 0) (h2 : v2 = 1) (g1 : w1 = 0) (g2 : w2 = 1)
    (hbi : v3 * bi = 1) (hd : w1 * v1 + w2 * v2 + w3 * v3 = 0) : w3 = -bi := by
  subst h1 h2 g1 g2
  have : w3 = w3 * (v3 * bi) := by rw [hbi]; grind
  grind

theorem fl6 (v1 v2 v3 w1 w2 w3 : FF K) (h1 : v1 = 0) (h2 : v2 = 1) (g1 : w1 = 0) (g2 : w2 = 0)
    (g3 : w3 = 1) (hd : w1 * v1 + w2 * v2 + w3 * v3 = 0) : v3 = 0 := by
  subst h1 h2 g1 g2 g3; grind

theorem fl7 (v1 v2 v3 w1 w2 w3 : FF K) (h1 : v1 = 0) (h2 : v2 = 0) (h3 : v3 = 1) (g1 : w1 = 1)
    (hd : w1 * v1 + w2 * v2 + w3 * v3 = 0) : w3 = 0 := by
  subst h1 h2 h3 g1; grind

theorem fl8 (v1 v2 v3 w1 w2 w3 : FF K) (h1 : v1 = 0) (h2 : v2 = 0) (h3 : v3 = 1) (g1 : w1 = 0)
    (g2 : w2 = 1) (hd : w1 * v1 + w2 * v2 + w3 * v3 = 0) : w3 = 0 := by
  subst h1 h2 h3 g1 g2; grind

theorem fl9 (v1 v2 v3 w1 w2 w3 : FF K) (h1 : v1 = 0) (h2 : v2 = 0) (h3 : v3 = 1) (g1 : w1 = 0)
    (g2 : w2 = 0) (g3 : w3 = 1) (hd : w1 * v1 + w2 * v2 + w3 * v3 = 0) : False := by
  have h10 := f10 K
  subst h1 h2 h3 g1 g2 g3
  have e : (0 : FF K) * 0 + 0 * 0 + 1 * 1 = 1 := by grind
  exact h10 (e.symm.trans hd)

theorem gd1a (a c b bi : FF K) (hbi : b * bi = 1) : 1 * 1 + c * a + (-((1 + c * a) * bi)) * b = 0 := by
  have : (-((1 + c * a) * bi)) * b = -(1 + c * a) * (b * bi) := by grind
  rw [this, hbi]; grind
theorem gd1b (a ai d : FF K) (hai : a * ai = 1) : 1 * 1 + (-ai) * a + d * 0 = 0 := by
  have : (-ai) * a = -(a * ai) := by grind
  rw [this, hai]; grind
theorem gd2 (b d : FF K) : 0 * 1 + 1 * (-(d * b)) + d * b = 0 := by grind
theorem gd3 (a : FF K) : 0 * 1 + 0 * a + 1 * 0 = 0 := by grind
theorem gd4 (b d : FF K) : 1 * 0 + (-(d * b)) * 1 + d * b = 0 := by grind
theorem gd5 (b bi : FF K) (hbi : b * bi = 1) : 0 * 0 + 1 * 1 + (-bi) * b = 0 := by
  have : (-bi) * b = -(b * bi) := by grind
  rw [this, hbi]; grind
theorem gd6 : (0 : FF K) * 0 + 0 * 1 + 1 * 0 = 0 := by grind
theorem gd7 (c : FF K) : 1 * 0 + c * 0 + 0 * 1 = 0 := by grind
theorem gd8 : (0 : FF K) * 0 + 1 * 0 + 0 * 1 = 0 := by grind

end L7
end OMA.S_mo_491404

namespace OMA.S_mo_491404

section L8
variable (K : FinField)

theorem ne_one_zero (v : Line3 K) (h : v.1.1 ≠ K.one) : v.1.1 = K.zero := by
  rcases line_cases K v with h1 | ⟨h1, _⟩ | ⟨h1, _, _⟩
  · exact absurd h1 h
  · exact h1
  · exact h1

theorem ne_one_zero2 (v : Line3 K) (h : v.1.1 ≠ K.one) (h' : v.1.2.1 ≠ K.one) :
    v.1.2.1 = K.zero ∧ v.1.2.2 = K.one := by
  rcases line_cases K v with h1 | ⟨_, h2⟩ | ⟨_, h2, h3⟩
  · exact absurd h1 h
  · exact absurd h2 h'
  · exact ⟨h2, h3⟩

theorem pinv111 (w : Vec3 K) : PlaneInv K .p111 w := by
  intro x _
  show K.add (K.add (K.mul w.1 K.zero) (K.mul w.2.1 K.zero)) (K.mul w.2.2 K.zero) = K.zero
  rw [mz, mz, mz, az, az]

abbrev NZ (K : FinField) := { b : Fin K.q // b ≠ K.zero }

abbrev T111 (K : FinField) := (Fin K.q × Fin K.q × NZ K) ⊕ ((NZ K × Fin K.q) ⊕ ((Fin K.q × Fin K.q) ⊕
  (Fin K.q ⊕ ((Fin K.q × Fin K.q) ⊕ (NZ K ⊕ (Unit ⊕ (Fin K.q ⊕ Unit)))))))

def mk111 (a b c d e f : Fin K.q) (hv : IsNormVec3 K ((a, b, c) : Vec3 K))
    (hw : IsNormVec3 K ((d, e, f) : Vec3 K))
    (hd : K.add (K.add (K.mul d a) (K.mul e b)) (K.mul f c) = K.zero) : SpringerFiber3 K .p111 :=
  mkS K .p111 (mkL K a b c hv) (mkP K d e f hw) hd (inv111 K _) (pinv111 K _)

def s111G : T111 K → SpringerFiber3 K .p111
  | Sum.inl (a, c, ⟨b, hb⟩) => mk111 K K.one a b K.one c (K.neg (K.mul (K.add K.one (K.mul c a)) (K.inv b)))
      (Or.inl rfl) (Or.inl rfl) (gd1a K a c b (K.inv b) (K.mul_inv b hb))
  | Sum.inr (Sum.inl (⟨a, ha⟩, d)) => mk111 K K.one a K.zero K.one (K.neg (K.inv a)) d
      (Or.inl rfl) (Or.inl rfl) (gd1b K a (K.inv a) d (K.mul_inv a ha))
  | Sum.inr (Sum.inr (Sum.inl (b, d))) => mk111 K K.one (K.neg (K.mul d b)) b K.zero K.one d
      (Or.inl rfl) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (gd2 K b d)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl a))) => mk111 K K.one a K.zero K.zero K.zero K.one
      (Or.inl rfl) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (gd3 K a)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, d))))) => mk111 K K.zero K.one b K.one (K.neg (K.mul d b)) d
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inl rfl) (gd4 K b d)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨b, hb⟩))))) =>
      mk111 K K.zero K.one b K.zero K.one (K.neg (K.inv b))
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (gd5 K b (K.inv b) (K.mul_inv b hb))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) =>
      mk111 K K.zero K.one K.zero K.zero K.zero K.one
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (gd6 K)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))))) =>
      mk111 K K.zero K.zero K.one K.one c K.zero
      (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (Or.inl rfl) (gd7 K c)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))))) =>
      mk111 K K.zero K.zero K.one K.zero K.one K.zero
      (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (gd8 K)

def s111F (s : SpringerFiber3 K .p111) : T111 K :=
  if h1 : s.1.1.1.1.1 = K.one then
    if g1 : s.1.1.2.1.1 = K.one then
      if hb : s.1.1.1.1.2.2 = K.zero then
        Sum.inr (Sum.inl (⟨s.1.1.1.1.2.1, fl1b_a K _ _ _ _ _ _ h1 g1 hb (sf_dot K s)⟩, s.1.1.2.1.2.2))
      else Sum.inl (s.1.1.1.1.2.1, s.1.1.2.1.2.1, ⟨s.1.1.1.1.2.2, hb⟩)
    else if g2 : s.1.1.2.1.2.1 = K.one then
      Sum.inr (Sum.inr (Sum.inl (s.1.1.1.1.2.2, s.1.1.2.1.2.2)))
    else Sum.inr (Sum.inr (Sum.inr (Sum.inl s.1.1.1.1.2.1)))
  else if h2 : s.1.1.1.1.2.1 = K.one then
    if g1 : s.1.1.2.1.1 = K.one then
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s.1.1.1.1.2.2, s.1.1.2.1.2.2)))))
    else if g2 : s.1.1.2.1.2.1 = K.one then
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨s.1.1.1.1.2.2,
        fl5a K _ _ _ _ _ _ (ne_one_zero K _ h1) h2 (ne_one_zero K s.1.1.2 g1) g2 (sf_dot K s)⟩)))))
    else Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
  else
    if g1 : s.1.1.2.1.1 = K.one then
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s.1.1.2.1.2.1)))))))
    else Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))

end L8
end OMA.S_mo_491404

namespace OMA.S_mo_491404

section L9
variable (K : FinField)

theorem s111GF (s : SpringerFiber3 K .p111) : s111G K (s111F K s) = s := by
  have hd := sf_dot K s
  unfold s111F
  by_cases h1 : s.1.1.1.1.1 = K.one
  · rw [dif_pos h1]
    by_cases g1 : s.1.1.2.1.1 = K.one
    · rw [dif_pos g1]
      by_cases hb : s.1.1.1.1.2.2 = K.zero
      · rw [dif_pos hb]
        have hv2 := fl1b_a K _ _ _ _ _ _ h1 g1 hb hd
        have e := fl1b_c K _ _ _ _ _ _ (K.inv s.1.1.1.1.2.1) h1 g1 hb (K.mul_inv _ hv2) hd
        exact sf_ext K _ _ (line_ext K _ _ h1.symm rfl hb.symm) (line_ext K _ _ g1.symm e.symm rfl)
      · rw [dif_neg hb]
        have e := fl1a K _ _ _ _ _ _ (K.inv s.1.1.1.1.2.2) h1 g1 (K.mul_inv _ hb) hd
        exact sf_ext K _ _ (line_ext K _ _ h1.symm rfl rfl) (line_ext K _ _ g1.symm rfl e.symm)
    · rw [dif_neg g1]
      have g1' := ne_one_zero K s.1.1.2 g1
      by_cases g2 : s.1.1.2.1.2.1 = K.one
      · rw [dif_pos g2]
        have e := fl2 K _ _ _ _ _ _ h1 g1' g2 hd
        exact sf_ext K _ _ (line_ext K _ _ h1.symm e.symm rfl) (line_ext K _ _ g1'.symm g2.symm rfl)
      · rw [dif_neg g2]
        obtain ⟨g2', g3'⟩ := ne_one_zero2 K s.1.1.2 g1 g2
        have e := fl3 K _ _ _ _ _ _ h1 g1' g2' g3' hd
        exact sf_ext K _ _ (line_ext K _ _ h1.symm rfl e.symm) (line_ext K _ _ g1'.symm g2'.symm g3'.symm)
  · rw [dif_neg h1]
    have h1' := ne_one_zero K s.1.1.1 h1
    by_cases h2 : s.1.1.1.1.2.1 = K.one
    · rw [dif_pos h2]
      by_cases g1 : s.1.1.2.1.1 = K.one
      · rw [dif_pos g1]
        have e := fl4 K _ _ _ _ _ _ h1' h2 g1 hd
        exact sf_ext K _ _ (line_ext K _ _ h1'.symm h2.symm rfl) (line_ext K _ _ g1.symm e.symm rfl)
      · rw [dif_neg g1]
        have g1' := ne_one_zero K s.1.1.2 g1
        by_cases g2 : s.1.1.2.1.2.1 = K.one
        · rw [dif_pos g2]
          have hb := fl5a K _ _ _ _ _ _ h1' h2 g1' g2 hd
          have e := fl5b K _ _ _ _ _ _ (K.inv s.1.1.1.1.2.2) h1' h2 g1' g2 (K.mul_inv _ hb) hd
          exact sf_ext K _ _ (line_ext K _ _ h1'.symm h2.symm rfl) (line_ext K _ _ g1'.symm g2.symm e.symm)
        · rw [dif_neg g2]
          obtain ⟨g2', g3'⟩ := ne_one_zero2 K s.1.1.2 g1 g2
          have e := fl6 K _ _ _ _ _ _ h1' h2 g1' g2' g3' hd
          exact sf_ext K _ _ (line_ext K _ _ h1'.symm h2.symm e.symm) (line_ext K _ _ g1'.symm g2'.symm g3'.symm)
    · rw [dif_neg h2]
      obtain ⟨h2', h3'⟩ := ne_one_zero2 K s.1.1.1 h1 h2
      by_cases g1 : s.1.1.2.1.1 = K.one
      · rw [dif_pos g1]
        have e := fl7 K _ _ _ _ _ _ h1' h2' h3' g1 hd
        exact sf_ext K _ _ (line_ext K _ _ h1'.symm h2'.symm h3'.symm) (line_ext K _ _ g1.symm rfl e.symm)
      · rw [dif_neg g1]
        have g1' := ne_one_zero K s.1.1.2 g1
        by_cases g2 : s.1.1.2.1.2.1 = K.one
        · have e := fl8 K _ _ _ _ _ _ h1' h2' h3' g1' g2 hd
          exact sf_ext K _ _ (line_ext K _ _ h1'.symm h2'.symm h3'.symm) (line_ext K _ _ g1'.symm g2.symm e.symm)
        · exfalso
          obtain ⟨g2', g3'⟩ := ne_one_zero2 K s.1.1.2 g1 g2
          exact fl9 K _ _ _ _ _ _ h1' h2' h3' g1' g2' g3' hd

theorem s111FG (t : T111 K) : s111F K (s111G K t) = t := by
  have z1 := zne K
  have z2 : K.one ≠ K.zero := K.one_ne_zero
  rcases t with ⟨a, c, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, d⟩ | ⟨b, d⟩ | a | ⟨b, d⟩ | ⟨b, hb⟩ | ⟨⟩ | c | ⟨⟩ <;>
  · unfold s111F
    dsimp only [s111G, mk111, mkS, mkL, mkP]
    simp [z1, z2]
    try simp_all

theorem cnt111 (n : Nat) (h : 1 ≤ n) :
    n * (n * (n - 1)) + ((n - 1) * n + (n * n + (n + (n * n + ((n - 1) + (1 + (n + 1))))))) =
      1 * 1 + 2 * (n * n + n) + 1 * (n * n * n) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  grind

theorem ef_sp111 : EquivFin (SpringerFiber3 K .p111) (springerCount .p111 K.q) := by
  have hq := K.hq
  refine ef_cast (cnt111 K.q (by omega)) ?_
  exact ef_of (s111F K) (s111G K) (s111GF K) (s111FG K)
    (ef_sum (ef_prod (ef_fin K.q) (ef_prod (ef_fin K.q) (ef_ne K.q K.zero)))
      (ef_sum (ef_prod (ef_ne K.q K.zero) (ef_fin K.q))
        (ef_sum (ef_prod (ef_fin K.q) (ef_fin K.q))
          (ef_sum (ef_fin K.q)
            (ef_sum (ef_prod (ef_fin K.q) (ef_fin K.q))
              (ef_sum (ef_ne K.q K.zero)
                (ef_sum ef_unit (ef_sum (ef_fin K.q) ef_unit))))))))

end L9
end OMA.S_mo_491404

namespace OMA.S_mo_491404

theorem p4 : ∀ (K : FinField) (μ : Partition3),
    EquivFin (SpringerFiber3 K μ) (springerCount μ K.q) ∧
    EquivFin (InvLine3 K μ) (spalt12Count μ K.q) := by
  intro K μ
  cases μ with
  | p3 => exact ⟨ef_sp3 K, ef_inv3 K⟩
  | p21 => exact ⟨ef_sp21 K, ef_inv21 K⟩
  | p111 => exact ⟨ef_sp111 K, ef_inv111 K⟩

theorem p5 : ∀ (K : FinField), EquivFin (HallSub21To11 K) 1 ∧ EquivFin (HallSub21To2 K) K.q :=
  fun K => ⟨ef_hall11 K, ef_hall2 K⟩

end OMA.S_mo_491404

theorem OMA.solution : type_of% @OMA.S_mo_491404.main :=
  ⟨OMA.S_mo_491404.p1, OMA.S_mo_491404.p2, OMA.S_mo_491404.p3, OMA.S_mo_491404.p4,
   OMA.S_mo_491404.p5, OMA.S_mo_491404.p6, OMA.S_mo_491404.p7⟩
