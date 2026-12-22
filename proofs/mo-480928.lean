import OMAStatements.S_mo_480928
import Mathlib.Data.Nat.Basic

open OMA.S_mo_480928

namespace D219M4809

section G
variable {K : TTCat}

theorem tti_ext {I J : ThickTensorIdeal K} (h : I.mem = J.mem) : I = J := by
  cases I; cases J; cases h; rfl

theorem pi_ext {P Q : PrimeIdeal K} (h : P.ideal.mem = Q.ideal.mem) : P = Q := by
  obtain ⟨I, _, _⟩ := P
  obtain ⟨J, _, _⟩ := Q
  cases tti_ext h; rfl

def primeOf {X : Type} (σ : SupportData K X) (x : X) : PrimeIdeal K where
  ideal :=
    { mem := fun a => σ.vanish a x
      mem_zero := σ.vanish_zero x
      mem_shift := fun a h => (σ.vanish_shift a x).mpr h
      mem_unshift := fun a h => (σ.vanish_shift (K.unshift a) x).mp (by rw [K.shift_unshift]; exact h)
      mem_cone := fun a b c hc ha hb => σ.vanish_cone a b c x hc ha hb
      mem_summand_left := fun a b h => ((σ.vanish_biproduct a b x).mp h).1
      mem_summand_right := fun a b h => ((σ.vanish_biproduct a b x).mp h).2
      mem_biproduct := fun a b ha hb => (σ.vanish_biproduct a b x).mpr ⟨ha, hb⟩
      mem_tensor := fun a b h => (σ.vanish_tensor a b x).mpr (Or.inl h) }
  proper := σ.vanish_one x
  prime := fun a b h => (σ.vanish_tensor a b x).mp h

theorem mem_tensor_right (P : PrimeIdeal K) (a b : K.Obj) (h : P.ideal.mem b) : P.ideal.mem (K.tensor a b) := by
  rw [K.tensor_comm]; exact P.ideal.mem_tensor b a h

def univS : SupportData K (PrimeIdeal K) where
  vanish a P := P.ideal.mem a
  vanish_zero P := P.ideal.mem_zero
  vanish_one P := P.proper
  vanish_shift a P := ⟨fun h => by have := P.ideal.mem_unshift _ h; rwa [K.unshift_shift] at this,
    P.ideal.mem_shift a⟩
  vanish_biproduct a b P := ⟨fun h => ⟨P.ideal.mem_summand_left a b h, P.ideal.mem_summand_right a b h⟩,
    fun h => P.ideal.mem_biproduct a b h.1 h.2⟩
  vanish_tensor a b P := ⟨P.prime a b, fun h => h.elim (P.ideal.mem_tensor a b) (mem_tensor_right P a b)⟩
  vanish_cone a b c P hc ha hb := P.ideal.mem_cone a b c hc ha hb

def pullback {K₁ K₂ : TTCat} (F : TTFunctor K₁ K₂) (Q : PrimeIdeal K₂) : PrimeIdeal K₁ where
  ideal :=
    { mem := fun a => Q.ideal.mem (F.map a)
      mem_zero := by show Q.ideal.mem (F.map K₁.zero); rw [F.map_zero]; exact Q.ideal.mem_zero
      mem_shift := fun a h => by show Q.ideal.mem (F.map (K₁.shift a)); rw [F.map_shift]; exact Q.ideal.mem_shift _ h
      mem_unshift := fun a h => by show Q.ideal.mem (F.map (K₁.unshift a)); rw [F.map_unshift]; exact Q.ideal.mem_unshift _ h
      mem_cone := fun a b c hc ha hb => Q.ideal.mem_cone _ _ _ (F.map_cone a b c hc) ha hb
      mem_summand_left := fun a b h => by
        have h' : Q.ideal.mem (F.map (K₁.biproduct a b)) := h
        rw [F.map_biproduct] at h'; exact Q.ideal.mem_summand_left _ _ h'
      mem_summand_right := fun a b h => by
        have h' : Q.ideal.mem (F.map (K₁.biproduct a b)) := h
        rw [F.map_biproduct] at h'; exact Q.ideal.mem_summand_right _ _ h'
      mem_biproduct := fun a b ha hb => by
        show Q.ideal.mem (F.map (K₁.biproduct a b)); rw [F.map_biproduct]; exact Q.ideal.mem_biproduct _ _ ha hb
      mem_tensor := fun a b h => by
        show Q.ideal.mem (F.map (K₁.tensor a b)); rw [F.map_tensor]; exact Q.ideal.mem_tensor _ _ h }
  proper := fun h => by
    have h' : Q.ideal.mem (F.map K₁.one) := h
    rw [F.map_one] at h'; exact Q.proper h'
  prime := fun a b h => by
    have h' : Q.ideal.mem (F.map (K₁.tensor a b)) := h
    rw [F.map_tensor] at h'; exact Q.prime _ _ h'

/-! shifts -/
theorem unshift_tensor (a b : K.Obj) : K.tensor (K.unshift a) b = K.unshift (K.tensor a b) := by
  have h := K.tensor_shift_left (K.unshift a) b
  rw [K.shift_unshift] at h
  rw [h, K.unshift_shift]

theorem sNat_tensor : ∀ (k : Nat) (a b : K.Obj), K.tensor (shiftNat K k a) b = shiftNat K k (K.tensor a b)
  | 0, a, b => rfl
  | k + 1, a, b => by
    show K.tensor (K.shift (shiftNat K k a)) b = K.shift (shiftNat K k (K.tensor a b))
    rw [K.tensor_shift_left, sNat_tensor k]

theorem uNat_tensor : ∀ (k : Nat) (a b : K.Obj), K.tensor (unshiftNat K k a) b = unshiftNat K k (K.tensor a b)
  | 0, a, b => rfl
  | k + 1, a, b => by
    show K.tensor (K.unshift (unshiftNat K k a)) b = K.unshift (unshiftNat K k (K.tensor a b))
    rw [unshift_tensor, uNat_tensor k]

theorem sInt_tensor (n : Int) (a b : K.Obj) : K.tensor (shiftInt K n a) b = shiftInt K n (K.tensor a b) := by
  cases n with
  | ofNat k => exact sNat_tensor k a b
  | negSucc k => exact uNat_tensor (k + 1) a b

theorem sInt_succ (n : Int) (a : K.Obj) : shiftInt K (n + 1) a = K.shift (shiftInt K n a) := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero =>
      show shiftInt K 0 a = K.shift (K.unshift a)
      rw [K.shift_unshift]; rfl
    | succ k =>
      have e : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [e]
      show unshiftNat K (k + 1) a = K.shift (K.unshift (unshiftNat K (k + 1) a))
      rw [K.shift_unshift]

theorem sInt_pred (n : Int) (a : K.Obj) : shiftInt K (n - 1) a = K.unshift (shiftInt K n a) := by
  have h := sInt_succ (n - 1) a
  have e : n - 1 + 1 = n := by omega
  rw [e] at h
  rw [h, K.unshift_shift]

theorem sInt_add_nat : ∀ (k : Nat) (n : Int) (a : K.Obj), shiftInt K ((k : Int) + n) a = shiftInt K (k : Int) (shiftInt K n a)
  | 0, n, a => by rw [show ((0 : Nat) : Int) + n = n by omega]; rfl
  | k + 1, n, a => by
    rw [show ((k + 1 : Nat) : Int) + n = ((k : Int) + n) + 1 by omega, sInt_succ, sInt_add_nat k]
    rfl

theorem sInt_add_neg : ∀ (k : Nat) (n : Int) (a : K.Obj),
    shiftInt K (Int.negSucc k + n) a = shiftInt K (Int.negSucc k) (shiftInt K n a)
  | 0, n, a => by
    rw [show Int.negSucc 0 + n = n - 1 by omega, sInt_pred]; rfl
  | k + 1, n, a => by
    rw [show Int.negSucc (k + 1) + n = (Int.negSucc k + n) - 1 by omega, sInt_pred, sInt_add_neg k]
    rfl

theorem sInt_add (m n : Int) (a : K.Obj) : shiftInt K (m + n) a = shiftInt K m (shiftInt K n a) := by
  cases m with
  | ofNat k => exact sInt_add_nat k n a
  | negSucc k => exact sInt_add_neg k n a

def phi (n : Int) : PicardElem K where
  obj := shiftInt K n K.one
  inv := shiftInt K (-n) K.one
  mul_inv := by
    rw [sInt_tensor, K.tensor_one_left, ← sInt_add, show n + -n = 0 by omega]; rfl

theorem fullSupp (u : PicardElem K) (P : PrimeIdeal K) : balmerSupp K u.obj P := by
  intro h
  apply P.proper
  rw [← u.mul_inv]
  exact P.ideal.mem_tensor _ _ h

end G

/-! concrete two-point model -/
def tm : Option Int → Option Int → Option Int
  | some m, some n => some (m + n)
  | _, _ => none
def cb : Option Int → Option Int → Option Int
  | none, y => y
  | some m, _ => some m
def sh (x : Option Int) : Option Int := x.map (· + 1)
def ush (x : Option Int) : Option Int := x.map (· - 1)

theorem tm_assoc (a b c : Option Int) : tm (tm a b) c = tm a (tm b c) := by
  cases a <;> cases b <;> cases c <;> simp [tm, Int.add_assoc]
theorem tm_comm (a b : Option Int) : tm a b = tm b a := by
  cases a <;> cases b <;> simp [tm, Int.add_comm]
theorem tm_one (a : Option Int) : tm (some 0) a = a := by
  cases a <;> simp [tm]
theorem tm_sh (a b : Option Int) : tm (sh a) b = sh (tm a b) := by
  cases a <;> cases b <;> simp [tm, sh] <;> omega
theorem sh_ush (a : Option Int) : sh (ush a) = a := by cases a <;> simp [sh, ush]
theorem ush_sh (a : Option Int) : ush (sh a) = a := by cases a <;> simp [sh, ush]

def KK : TTCat where
  Obj := Option Int × Option Int
  zero := (none, none)
  one := (some 0, some 0)
  shift a := (sh a.1, sh a.2)
  unshift a := (ush a.1, ush a.2)
  shift_unshift a := by show (sh (ush a.1), sh (ush a.2)) = a; rw [sh_ush, sh_ush]
  unshift_shift a := by show (ush (sh a.1), ush (sh a.2)) = a; rw [ush_sh, ush_sh]
  biproduct a b := (cb a.1 b.1, cb a.2 b.2)
  tensor a b := (tm a.1 b.1, tm a.2 b.2)
  tensor_assoc a b c := by show (tm (tm a.1 b.1) c.1, tm (tm a.2 b.2) c.2) = (tm a.1 (tm b.1 c.1), tm a.2 (tm b.2 c.2)); rw [tm_assoc, tm_assoc]
  tensor_comm a b := by show (tm a.1 b.1, tm a.2 b.2) = (tm b.1 a.1, tm b.2 a.2); rw [tm_comm a.1, tm_comm a.2]
  tensor_one_left a := by show (tm (some 0) a.1, tm (some 0) a.2) = a; rw [tm_one, tm_one]
  tensor_shift_left a b := by show (tm (sh a.1) b.1, tm (sh a.2) b.2) = (sh (tm a.1 b.1), sh (tm a.2 b.2)); rw [tm_sh, tm_sh]
  cone _ _ _ := False

theorem tm_none (a b : Option Int) (h : tm a b = none) : a = none ∨ b = none := by
  cases a <;> cases b <;> simp_all [tm]
theorem cb_none_l (a b : Option Int) (h : cb a b = none) : a = none := by
  cases a <;> simp_all [cb]
theorem cb_none_r (a b : Option Int) (h : cb a b = none) : b = none := by
  cases a <;> cases b <;> simp_all [cb]
theorem sh_none (a : Option Int) : sh a = none ↔ a = none := by cases a <;> simp [sh]
theorem ush_none (a : Option Int) : ush a = none ↔ a = none := by cases a <;> simp [ush]

def coordP (sel : Bool) : PrimeIdeal KK where
  ideal :=
    { mem := fun a => (if sel then a.2 else a.1) = none
      mem_zero := by cases sel <;> rfl
      mem_shift := fun a h => by cases sel <;> simp_all [KK, sh_none]
      mem_unshift := fun a h => by cases sel <;> simp_all [KK, ush_none]
      mem_cone := fun _ _ _ hc _ _ => hc.elim
      mem_summand_left := fun a b h => by
        cases sel
        · exact cb_none_l a.1 b.1 h
        · exact cb_none_l a.2 b.2 h
      mem_summand_right := fun a b h => by
        cases sel
        · exact cb_none_r a.1 b.1 h
        · exact cb_none_r a.2 b.2 h
      mem_biproduct := fun a b ha hb => by
        cases sel
        · show cb a.1 b.1 = none
          have ha' : a.1 = none := ha
          rw [ha']; exact hb
        · show cb a.2 b.2 = none
          have ha' : a.2 = none := ha
          rw [ha']; exact hb
      mem_tensor := fun a b h => by
        cases sel
        · show tm a.1 b.1 = none
          have ha' : a.1 = none := h
          rw [ha']; rfl
        · show tm a.2 b.2 = none
          have ha' : a.2 = none := h
          rw [ha']; rfl }
  proper := by cases sel <;> simp [KK]
  prime := fun a b h => by
    cases sel
    · exact tm_none a.1 b.1 h
    · exact tm_none a.2 b.2 h

theorem unit_not_mem (P : PrimeIdeal KK) (m n : Int) : ¬ P.ideal.mem ((some m, some n) : Option Int × Option Int) := by
  intro h
  apply P.proper
  have h2 := P.ideal.mem_tensor _ ((some (-m), some (-n)) : Option Int × Option Int) h
  have e : KK.tensor ((some m, some n) : Option Int × Option Int) (some (-m), some (-n)) = KK.one := by
    show ((some (m + -m), some (n + -n)) : Option Int × Option Int) = (some 0, some 0)
    rw [Int.add_right_neg, Int.add_right_neg]
  rw [e] at h2; exact h2

theorem mem_first_iff (P : PrimeIdeal KK) (m : Int) :
    P.ideal.mem ((some m, none) : Option Int × Option Int) ↔ P.ideal.mem ((some 0, none) : Option Int × Option Int) := by
  constructor
  · intro h
    have h2 := P.ideal.mem_tensor _ ((some (-m), some 0) : Option Int × Option Int) h
    have e : KK.tensor ((some m, none) : Option Int × Option Int) (some (-m), some 0) = (some 0, none) := by
      show ((some (m + -m), none) : Option Int × Option Int) = (some 0, none)
      rw [Int.add_right_neg]
    rw [e] at h2; exact h2
  · intro h
    have h2 := P.ideal.mem_tensor _ ((some m, some 0) : Option Int × Option Int) h
    have e : KK.tensor ((some 0, none) : Option Int × Option Int) (some m, some 0) = (some m, none) := by
      show ((some (0 + m), none) : Option Int × Option Int) = (some m, none)
      rw [Int.zero_add]
    rw [e] at h2; exact h2

theorem mem_second_iff (P : PrimeIdeal KK) (n : Int) :
    P.ideal.mem ((none, some n) : Option Int × Option Int) ↔ P.ideal.mem ((none, some 0) : Option Int × Option Int) := by
  constructor
  · intro h
    have h2 := P.ideal.mem_tensor _ ((some 0, some (-n)) : Option Int × Option Int) h
    have e : KK.tensor ((none, some n) : Option Int × Option Int) (some 0, some (-n)) = (none, some 0) := by
      show ((none, some (n + -n)) : Option Int × Option Int) = (none, some 0)
      rw [Int.add_right_neg]
    rw [e] at h2; exact h2
  · intro h
    have h2 := P.ideal.mem_tensor _ ((some 0, some n) : Option Int × Option Int) h
    have e : KK.tensor ((none, some 0) : Option Int × Option Int) (some 0, some n) = (none, some n) := by
      show ((none, some (0 + n)) : Option Int × Option Int) = (none, some n)
      rw [Int.zero_add]
    rw [e] at h2; exact h2

theorem classify (P : PrimeIdeal KK) : P = coordP false ∨ P = coordP true := by
  have hz : P.ideal.mem ((none, none) : Option Int × Option Int) := P.ideal.mem_zero
  have hxy : P.ideal.mem ((some 0, none) : Option Int × Option Int) ∨ P.ideal.mem ((none, some 0) : Option Int × Option Int) :=
    P.prime _ _ hz
  have hnot : ¬ (P.ideal.mem ((some 0, none) : Option Int × Option Int) ∧ P.ideal.mem ((none, some 0) : Option Int × Option Int)) := by
    rintro ⟨h1, h2⟩
    exact unit_not_mem P 0 0 (P.ideal.mem_biproduct _ _ h1 h2)
  rcases hxy with hx | hy
  · right
    have hy : ¬ P.ideal.mem ((none, some 0) : Option Int × Option Int) := fun hy => hnot ⟨hx, hy⟩
    apply pi_ext
    funext a
    apply propext
    obtain ⟨a1, a2⟩ := a
    show P.ideal.mem (a1, a2) ↔ a2 = none
    cases a1 <;> cases a2
    · exact ⟨fun _ => rfl, fun _ => hz⟩
    · exact ⟨fun h => absurd ((mem_second_iff P _).mp h) hy, fun h => by cases h⟩
    · exact ⟨fun _ => rfl, fun _ => (mem_first_iff P _).mpr hx⟩
    · exact ⟨fun h => absurd h (unit_not_mem P _ _), fun h => by cases h⟩
  · left
    have hx : ¬ P.ideal.mem ((some 0, none) : Option Int × Option Int) := fun hx => hnot ⟨hx, hy⟩
    apply pi_ext
    funext a
    apply propext
    obtain ⟨a1, a2⟩ := a
    show P.ideal.mem (a1, a2) ↔ a1 = none
    cases a1 <;> cases a2
    · exact ⟨fun _ => rfl, fun _ => hz⟩
    · exact ⟨fun _ => rfl, fun _ => (mem_second_iff P _).mpr hy⟩
    · exact ⟨fun h => absurd ((mem_first_iff P _).mp h) hx, fun h => by cases h⟩
    · exact ⟨fun h => absurd h (unit_not_mem P _ _), fun h => by cases h⟩

def eP (p : Int × Int) : PicardElem KK where
  obj := (some p.1, some p.2)
  inv := (some (-p.1), some (-p.2))
  mul_inv := by
    show ((some (p.1 + -p.1), some (p.2 + -p.2)) : Option Int × Option Int) = (some 0, some 0)
    rw [Int.add_right_neg, Int.add_right_neg]

theorem part4 : ∃ (K : TTCat) (P₀ P₁ : PrimeIdeal K),
      P₀ ≠ P₁ ∧
      (∀ P : PrimeIdeal K, P = P₀ ∨ P = P₁) ∧
      (∃ (e : Int × Int → PicardElem K),
        (∀ p q : Int × Int,
          (e (p.1 + q.1, p.2 + q.2)).obj = (picMul K (e p) (e q)).obj) ∧
        (∀ p q : Int × Int, (e p).obj = (e q).obj → p = q) ∧
        (∀ u : PicardElem K, ∃ p : Int × Int, (e p).obj = u.obj)) := by
  refine ⟨KK, coordP false, coordP true, fun h => ?_, classify, eP, fun p q => rfl, fun p q h => ?_, fun u => ?_⟩
  · have e := congrArg (fun P : PrimeIdeal KK => P.ideal.mem ((some 0, none) : Option Int × Option Int)) h
    have e' : ((some 0 : Option Int) = none) = ((none : Option Int) = none) := e
    have : (none : Option Int) = none := rfl
    rw [← e'] at this
    cases this
  · have h' : ((some p.1, some p.2) : Option Int × Option Int) = (some q.1, some q.2) := h
    injection h' with h1 h2
    injection h1 with h1
    injection h2 with h2
    exact Prod.ext h1 h2
  · obtain ⟨⟨o1, o2⟩, ⟨i1, i2⟩, hu⟩ := u
    have hu' : ((tm o1 i1, tm o2 i2) : Option Int × Option Int) = (some 0, some 0) := hu
    injection hu' with h1 h2
    cases o1 with
    | none => simp [tm] at h1
    | some m =>
      cases o2 with
      | none => simp [tm] at h2
      | some n => exact ⟨(m, n), rfl⟩

end D219M4809

theorem OMA.solution : type_of% @OMA.S_mo_480928.main := by
  refine ⟨fun K => ⟨⟨D219M4809.univS, fun a P => Iff.rfl⟩, fun X σ => ⟨D219M4809.primeOf σ, fun a x => Iff.rfl,
    fun g hg => funext fun x => D219M4809.pi_ext (funext fun a => propext (hg a x).symm)⟩⟩,
    fun K => ⟨fun C a h P hC => (P.prime a a (h P hC)).elim id id,
      fun I C => ⟨fun h a ha P hC => h P hC a ha, fun h P hC a ha => h a ha P hC⟩,
      fun I hI => D219M4809.tti_ext (funext fun a => propext ⟨fun h => hI a h, fun ha P hP => hP a ha⟩)⟩,
    fun K₁ K₂ F => ⟨D219M4809.pullback F, fun a Q => Iff.rfl⟩,
    fun K => ⟨fun u v w => ⟨K.tensor_assoc _ _ _, K.tensor_comm _ _, K.tensor_one_left _, u.mul_inv⟩,
      D219M4809.fullSupp,
      fun u a P => ⟨fun h ha => h (by rw [K.tensor_comm]; exact P.ideal.mem_tensor a u.obj ha),
        fun h hua => (P.prime _ _ hua).elim (fun hu => D219M4809.fullSupp u P hu) h⟩,
      ⟨D219M4809.phi, fun n => rfl, fun m n => by
        show shiftInt K (m + n) K.one = K.tensor (shiftInt K m K.one) (shiftInt K n K.one)
        rw [D219M4809.sInt_tensor, K.tensor_one_left, D219M4809.sInt_add]⟩⟩,
    D219M4809.part4⟩
