import OMAReductions.R_oeis_a002385_R2
import Mathlib

/-!
Leaf oeis-a002385.R2.H1: no palindromic prime p >= 100 with at most 13 digits has a palindromic
prime index pi(p) with the same number of digits.

Own proof:
* even length: 11 divides an even-length palindrome, so p = 11;
* length 3: a kernel check of the 90 three-digit palindromes against a packed-bitset sieve;
* length 5: pi(99999) = 9592 < 10^4 (sieve count);
* lengths 7, 9, 11, 13: a dyadic Chebyshev bound. The primes in (m+1, 2m+1] divide
  choose (2m+1) (m+1) <= 4^m (`primorial_add_le`), so pi(2m+1) <= pi(m+1) + 2m/k when 2^k <= m+2;
  chaining this down to pi(1299709) = 100000 gives pi(10^d - 1) < 10^(d-1).
-/

namespace D8P2385A

def q7P (w : Nat) : (Nat → Nat) → Nat → Nat
  | _, 0 => 0
  | f, m + 1 => f 0 + 2 ^ w * q7P w (fun j => f (j + 1)) m

theorem q7P_zero (w : Nat) (f : Nat → Nat) : q7P w f 0 = 0 := rfl
theorem q7P_succ (w : Nat) (f : Nat → Nat) (m : Nat) :
    q7P w f (m + 1) = f 0 + 2 ^ w * q7P w (fun j => f (j + 1)) m := rfl

theorem q7land_split {n u v c d : Nat} (hu : u < 2 ^ n) (hc : c < 2 ^ n) :
    (u + 2 ^ n * v) &&& (c + 2 ^ n * d) = (u &&& c) + 2 ^ n * (v &&& d) := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have h1 : ((u + 2 ^ n * v) &&& (c + 2 ^ n * d)) % 2 ^ n = u &&& c := by
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hc]
  have h2 : ((u + 2 ^ n * v) &&& (c + 2 ^ n * d)) / 2 ^ n = v &&& d := by
    rw [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hc, Nat.zero_add, Nat.zero_add]
  have h3 := (Nat.mod_add_div ((u + 2 ^ n * v) &&& (c + 2 ^ n * d)) (2 ^ n)).symm
  rw [h1, h2] at h3
  exact h3

theorem q7P_add (w : Nat) : ∀ (m : Nat) (f g : Nat → Nat),
    q7P w f m + q7P w g m = q7P w (fun j => f j + g j) m
  | 0, _, _ => rfl
  | m + 1, f, g => by
    rw [q7P_succ, q7P_succ, q7P_succ, ← q7P_add w m]
    rw [Nat.mul_add]
    omega

theorem q7P_mul (w c : Nat) : ∀ (m : Nat), c * q7P w (fun _ => 1) m = q7P w (fun _ => c) m
  | 0 => rfl
  | m + 1 => by
    rw [q7P_succ, q7P_succ, ← q7P_mul w c m, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]

theorem q7P_geo (w : Nat) : ∀ (m : Nat), q7P w (fun _ => 1) m * (2 ^ w - 1) + 1 = 2 ^ (w * m)
  | 0 => by rw [q7P_zero, Nat.zero_mul, Nat.zero_add, Nat.mul_zero, Nat.pow_zero]
  | m + 1 => by
    have ih := q7P_geo w m
    obtain ⟨e, he⟩ : ∃ e, 2 ^ w = e + 1 := ⟨2 ^ w - 1, by have := Nat.two_pow_pos w; omega⟩
    rw [he, Nat.add_sub_cancel] at ih ⊢
    rw [q7P_succ, Nat.mul_succ, Nat.pow_add, he, ← ih]
    generalize q7P w (fun _ => 1) m = X
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm e X]
    omega

theorem q7geo_eq (w m : Nat) (hw : 1 ≤ w) :
    (2 ^ (w * m) - 1) / (2 ^ w - 1) = q7P w (fun _ => 1) m := by
  have h := q7P_geo w m
  have hpos : 0 < 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ hpos]


theorem q7two_pow_two_mul (w : Nat) : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by
  rw [Nat.two_mul, Nat.pow_add]

theorem q7P_two (w : Nat) (f : Nat → Nat) (m : Nat) :
    q7P w f (2 * (m + 1)) = (f 0 + 2 ^ w * f 1) + 2 ^ (2 * w) * q7P w (fun j => f (j + 2)) (2 * m) := by
  show q7P w f (2 * m + 1 + 1) = _
  rw [q7P_succ, q7P_succ, q7two_pow_two_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem q7low_lt {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : a + 2 ^ w * b < 2 ^ (2 * w) := by
  rw [q7two_pow_two_mul]
  have : 2 ^ w * b + 2 ^ w ≤ 2 ^ w * 2 ^ w := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb
  omega

theorem q7low_mod {w a b : Nat} (ha : a < 2 ^ w) : (a + 2 ^ w * b) &&& (2 ^ w - 1) = a := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem q7mask_lt (w : Nat) : 2 ^ w - 1 < 2 ^ (2 * w) := by
  have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.two_pow_pos w
  omega

theorem q7swarA (w : Nat) : ∀ (m : Nat) (f : Nat → Nat), (∀ j, f j < 2 ^ w) →
    q7P w f (2 * m) &&& q7P (2 * w) (fun _ => 2 ^ w - 1) m = q7P (2 * w) (fun j => f (2 * j)) m
  | 0, _, _ => by rw [Nat.mul_zero, q7P_zero, q7P_zero, q7P_zero, Nat.zero_and]
  | m + 1, f, hf => by
    rw [q7P_two, q7P_succ, q7P_succ, q7land_split (q7low_lt (hf 0) (hf 1)) (q7mask_lt w), q7low_mod (hf 0),
      q7swarA w m (fun j => f (j + 2)) (fun j => hf _)]
    rfl

theorem q7swarB (w : Nat) : ∀ (m : Nat) (f : Nat → Nat), (∀ j, f j < 2 ^ w) →
    (q7P w f (2 * m) >>> w) &&& q7P (2 * w) (fun _ => 2 ^ w - 1) m = q7P (2 * w) (fun j => f (2 * j + 1)) m
  | 0, _, _ => by rw [Nat.mul_zero, q7P_zero, q7P_zero, q7P_zero, Nat.zero_shiftRight, Nat.zero_and]
  | m + 1, f, hf => by
    have hp := Nat.two_pow_pos w
    have hR := Nat.mod_add_div (q7P w (fun j => f (j + 2)) (2 * m)) (2 ^ w)
    have hsh : q7P w f (2 * (m + 1)) >>> w =
        (f 1 + 2 ^ w * (q7P w (fun j => f (j + 2)) (2 * m) % 2 ^ w)) +
          2 ^ (2 * w) * (q7P w (fun j => f (j + 2)) (2 * m) >>> w) := by
      show q7P w f (2 * m + 1 + 1) >>> w = _
      rw [q7P_succ, q7P_succ, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (hf 0), Nat.zero_add, q7two_pow_two_mul,
        Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, hR]
    rw [hsh, q7P_succ, q7P_succ,
      q7land_split (q7low_lt (hf 1) (Nat.mod_lt _ hp)) (q7mask_lt w), q7low_mod (hf 1),
      q7swarB w m (fun j => f (j + 2)) (fun j => hf _)]
    rfl


theorem q7P_one (w : Nat) (f : Nat → Nat) : q7P w f 1 = f 0 := by
  rw [q7P_succ, q7P_zero, Nat.mul_zero, Nat.add_zero]

def q7bitsAt (x a : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => q7bitsAt x a l + (x.testBit (a + l)).toNat

theorem q7bitsAt_succ (x a l : Nat) : q7bitsAt x a (l + 1) = q7bitsAt x a l + (x.testBit (a + l)).toNat := rfl

theorem q7bitsAt_add (x a l1 : Nat) : ∀ l2, q7bitsAt x a (l1 + l2) = q7bitsAt x a l1 + q7bitsAt x (a + l1) l2
  | 0 => rfl
  | l2 + 1 => by
    rw [← Nat.add_assoc, q7bitsAt_succ, q7bitsAt_add x a l1 l2, q7bitsAt_succ, Nat.add_assoc, Nat.add_assoc a]

theorem q7bitsAt_le (x a : Nat) : ∀ l, q7bitsAt x a l ≤ l
  | 0 => Nat.le_refl 0
  | l + 1 => by
    rw [q7bitsAt_succ]
    have := q7bitsAt_le x a l
    have : (x.testBit (a + l)).toNat ≤ 1 := Bool.toNat_le _
    omega

theorem q7P_bits : ∀ (m x : Nat), x < 2 ^ m → q7P 1 (fun j => q7bitsAt x j 1) m = x
  | 0, x, hx => by
    have h0 : x = 0 := by rw [Nat.pow_zero] at hx; omega
    subst h0; rfl
  | m + 1, x, hx => by
    rw [q7P_succ]
    have hfun : (fun j => q7bitsAt x (j + 1) 1) = (fun j => q7bitsAt (x / 2) j 1) := by
      funext j
      show q7bitsAt x (j + 1) 0 + (x.testBit (j + 1 + 0)).toNat =
        q7bitsAt (x / 2) j 0 + ((x / 2).testBit (j + 0)).toNat
      rw [Nat.testBit_div_two]
      rfl
    have hx2 : x / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at hx; omega
    rw [hfun, q7P_bits m (x / 2) hx2]
    have h0 : q7bitsAt x 0 1 = x % 2 := by
      simp only [q7bitsAt, Nat.zero_add, Nat.toNat_testBit, Nat.pow_zero, Nat.div_one]
    rw [h0]
    have := Nat.mod_add_div x 2
    simp only [Nat.pow_one]
    omega

def q7geo (q K : Nat) : Nat := (2 ^ (q * K) - 1) / (2 ^ q - 1)
def q7M (k : Nat) : Nat := (2 ^ (2 ^ k) - 1) * q7geo (2 ^ (k + 1)) (2 ^ (20 - k))
def q7pcl (x : Nat) : Nat → Nat := fun n => Nat.rec x (fun k y => (y &&& q7M k) + ((y >>> 2 ^ k) &&& q7M k)) n
def q7pc (x : Nat) : Nat := q7pcl x 21

theorem q7M_eq (k : Nat) : q7M k = q7P (2 * 2 ^ k) (fun _ => 2 ^ (2 ^ k) - 1) (2 ^ (20 - k)) := by
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.two_pow_pos _
  unfold q7M q7geo
  rw [q7geo_eq _ _ h1, h2, q7P_mul]

theorem q7pcl_succ (x k : Nat) :
    q7pcl x (k + 1) = (q7pcl x k &&& q7M k) + ((q7pcl x k >>> 2 ^ k) &&& q7M k) := rfl

theorem q7pcl_spec (x : Nat) (hx : x < 2 ^ (2 ^ 21)) : ∀ k, k ≤ 21 →
    q7pcl x k = q7P (2 ^ k) (fun j => q7bitsAt x (2 ^ k * j) (2 ^ k)) (2 ^ (21 - k))
  | 0, _ => by
    show x = _
    simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    exact (q7P_bits _ x hx).symm
  | k + 1, hk => by
    rw [q7pcl_succ, q7pcl_spec x hx k (by omega), q7M_eq]
    have h21 : 2 ^ (21 - k) = 2 * 2 ^ (20 - k) := by
      rw [show 21 - k = (20 - k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hf : ∀ j, q7bitsAt x (2 ^ k * j) (2 ^ k) < 2 ^ (2 ^ k) :=
      fun j => Nat.lt_of_le_of_lt (q7bitsAt_le _ _ _) Nat.lt_two_pow_self
    rw [h21, q7swarA _ _ _ hf, q7swarB _ _ _ hf, q7P_add,
      show 21 - (k + 1) = 20 - k by omega, show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ, Nat.mul_comm]]
    congr 1
    funext j
    have e1 : 2 ^ k * (2 * j) = 2 * 2 ^ k * j := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    have e2 : 2 ^ k * (2 * j + 1) = 2 * 2 ^ k * j + 2 ^ k := by rw [Nat.mul_add, Nat.mul_one, e1]
    rw [e1, e2, ← q7bitsAt_add, ← Nat.two_mul]

theorem q7pc_spec (x : Nat) (hx : x < 2 ^ (2 ^ 21)) : q7pc x = q7bitsAt x 0 (2 ^ 21) := by
  unfold q7pc
  rw [q7pcl_spec x hx 21 (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, q7P_one, Nat.mul_zero]


theorem q7bitsAt_high (x n : Nat) (hx : x < 2 ^ n) : ∀ t, q7bitsAt x n t = 0
  | 0 => rfl
  | t + 1 => by
    rw [q7bitsAt_succ, q7bitsAt_high x n hx t,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n t)))]
    rfl

theorem q7bitsAt_seg (q7S a l : Nat) : ∀ l', l' ≤ l → q7bitsAt ((q7S >>> a) % 2 ^ l) 0 l' = q7bitsAt q7S a l'
  | 0, _ => rfl
  | l' + 1, h => by
    rw [q7bitsAt_succ, q7bitsAt_succ, q7bitsAt_seg q7S a l l' (by omega), Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.zero_add]
    have : decide (l' < l) = true := decide_eq_true (by omega)
    rw [this, Bool.true_and]

theorem q7seg_spec (q7S a l : Nat) (hl : l ≤ 2 ^ 21) : q7pc ((q7S >>> a) % 2 ^ l) = q7bitsAt q7S a l := by
  have hx : (q7S >>> a) % 2 ^ l < 2 ^ l := Nat.mod_lt _ (Nat.two_pow_pos l)
  have hx2 : (q7S >>> a) % 2 ^ l < 2 ^ (2 ^ 21) :=
    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hl)
  rw [q7pc_spec _ hx2, show 2 ^ 21 = l + (2 ^ 21 - l) by omega, q7bitsAt_add, Nat.zero_add,
    q7bitsAt_high _ _ hx, Nat.add_zero, q7bitsAt_seg q7S a l l (Nat.le_refl l)]

theorem q7testBit_P1 (w : Nat) (hw : 1 ≤ w) : ∀ K i,
    (q7P w (fun _ => 1) K).testBit i = decide (i % w = 0 ∧ i < w * K)
  | 0, i => by
    rw [q7P_zero, Nat.zero_testBit, Nat.mul_zero]
    exact (decide_eq_false (fun h => Nat.not_lt_zero _ h.2)).symm
  | K + 1, i => by
    have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    rw [q7P_succ, Nat.add_comm, Nat.testBit_two_pow_mul_add _ h1]
    by_cases hi : i < w
    · rw [if_pos hi]
      have hmod : i % w = i := Nat.mod_eq_of_lt hi
      cases i with
      | zero =>
        rw [Nat.testBit_one_zero]
        exact (decide_eq_true ⟨Nat.zero_mod w, Nat.mul_pos (by omega) (Nat.succ_pos K)⟩).symm
      | succ i =>
        have : (1 : Nat).testBit (i + 1) = false := by
          rw [Nat.testBit_succ, show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit]
        rw [this, hmod]
        exact (decide_eq_false (fun h => Nat.succ_ne_zero i h.1)).symm
    · rw [if_neg hi, q7testBit_P1 w hw K (i - w)]
      have hm : i % w = (i - w) % w := Nat.mod_eq_sub_mod (by omega)
      rw [← hm, Nat.mul_succ]
      apply decide_eq_decide.mpr
      constructor
      · intro ⟨a, b⟩; exact ⟨a, by omega⟩
      · intro ⟨a, b⟩; exact ⟨a, by omega⟩

def q7NN : Nat := 1299710
def q7mask (q : Nat) : Nat := q7geo q (q7NN / q + 1) ^^^ 2 ^ q
def q7Cst : Nat → Nat := fun n =>
  Nat.rec (2 ||| q7mask 2 ||| q7mask 3) (fun k c => c ||| q7mask (6 * k + 5) ||| q7mask (6 * k + 7)) n
def q7S : Nat := (2 ^ q7NN - 1) ^^^ (q7Cst 190 &&& (2 ^ q7NN - 1))

theorem q7mask_spec (q i : Nat) (hq : 1 ≤ q) (hi : i < q7NN) :
    (q7mask q).testBit i = true ↔ (i % q = 0 ∧ i ≠ q) := by
  unfold q7mask q7geo
  rw [q7geo_eq _ _ hq, Nat.testBit_xor, q7testBit_P1 q hq, Nat.testBit_two_pow]
  have hlt : i < q * (q7NN / q + 1) := by
    have := Nat.lt_mul_div_succ q7NN (show 0 < q by omega)
    omega
  by_cases h2 : q = i
  · subst h2
    have e1 : decide (q % q = 0 ∧ q < q * (q7NN / q + 1)) = true := decide_eq_true ⟨Nat.mod_self q, hlt⟩
    have e2 : decide (q = q) = true := decide_eq_true rfl
    rw [e1, e2]
    exact ⟨fun h => absurd h (by decide), fun h => absurd rfl h.2⟩
  · have e2 : decide (q = i) = false := decide_eq_false h2
    rw [e2, Bool.xor_false]
    by_cases h1 : i % q = 0
    · rw [decide_eq_true ⟨h1, hlt⟩]
      exact ⟨fun _ => ⟨h1, fun h => h2 h.symm⟩, fun _ => rfl⟩
    · rw [decide_eq_false (fun h => h1 h.1)]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 h1⟩


def q7mk (q i : Nat) : Prop := i % q = 0 ∧ i ≠ q

theorem q7Cst_spec (i : Nat) (hi : i < q7NN) : ∀ n, (q7Cst n).testBit i = true ↔
    (i = 1 ∨ q7mk 2 i ∨ q7mk 3 i ∨ ∃ k, k < n ∧ (q7mk (6 * k + 5) i ∨ q7mk (6 * k + 7) i))
  | 0 => by
    show (2 ||| q7mask 2 ||| q7mask 3).testBit i = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true,
      q7mask_spec 2 i (by decide) hi, q7mask_spec 3 i (by decide) hi]
    have h2 : (2 : Nat).testBit i = true ↔ i = 1 := by
      rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_two_pow, decide_eq_true_iff]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [h2]
    unfold q7mk
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rintro (h | h | h | ⟨k, hk, _⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact absurd hk (Nat.not_lt_zero k)
  | n + 1 => by
    show (q7Cst n ||| q7mask (6 * n + 5) ||| q7mask (6 * n + 7)).testBit i = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, q7Cst_spec i hi n,
      q7mask_spec _ i (by omega) hi, q7mask_spec _ i (by omega) hi]
    unfold q7mk
    constructor
    · rintro ((h | h) | h)
      · rcases h with h | h | h | ⟨k, hk, hk2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨k, by omega, hk2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨n, by omega, Or.inl h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨n, by omega, Or.inr h⟩))
    · rintro (h | h | h | ⟨k, hk, hk2⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h))))
      · by_cases hkn : k = n
        · subst hkn
          rcases hk2 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr ⟨k, by omega, hk2⟩))))

theorem q7mk_of_dvd {q s i : Nat} (hqs : q ∣ s) (hsi : s ∣ i) (hq : q < i) : q7mk q i :=
  ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hqs hsi), by omega⟩

theorem q7S_spec (i : Nat) (hi : i < q7NN) :
    q7S.testBit i = true ↔ (2 ≤ i ∧ ∀ m, m ∣ i → m = 1 ∨ m = i) := by
  have hb : q7S.testBit i = !((q7Cst 190).testBit i) := by
    unfold q7S
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    have : decide (i < q7NN) = true := decide_eq_true hi
    rw [this, Bool.and_true, Bool.true_xor]
  rw [hb, Bool.not_eq_true', ← Bool.not_eq_true, q7Cst_spec i hi 190]
  constructor
  · intro h
    have h0 : i ≠ 0 := by
      intro h0; subst h0; exact h (Or.inr (Or.inl ⟨rfl, by decide⟩))
    have h1 : i ≠ 1 := fun h1 => h (Or.inl h1)
    refine ⟨by omega, fun m hm => ?_⟩
    by_cases hm1 : m = 1
    · exact Or.inl hm1
    by_cases hmi : m = i
    · exact Or.inr hmi
    exfalso
    have hm0 : m ≠ 0 := by rintro rfl; exact h0 (Nat.eq_zero_of_zero_dvd hm)
    have hmle : m ≤ i := Nat.le_of_dvd (by omega) hm
    obtain ⟨e, he⟩ := hm
    have he0 : e ≠ 0 := by rintro rfl; rw [Nat.mul_zero] at he; exact h0 he
    have he1 : e ≠ 1 := by rintro rfl; rw [Nat.mul_one] at he; exact hmi he.symm
    -- a small divisor s
    obtain ⟨s, hs2, hs1140, hsi, hslt⟩ : ∃ s, 2 ≤ s ∧ s ≤ 1140 ∧ s ∣ i ∧ s < i := by
      by_cases hm1140 : m ≤ 1140
      · exact ⟨m, by omega, hm1140, ⟨e, he⟩, by omega⟩
      · refine ⟨e, by omega, ?_, ⟨m, by rw [he, Nat.mul_comm]⟩, ?_⟩
        · refine Nat.le_of_not_gt fun hce => ?_
          have : 1141 * 1141 ≤ m * e := Nat.mul_le_mul (by omega) (by omega)
          have : i < 1301881 := Nat.lt_trans hi (by decide)
          omega
        · have : 2 * e ≤ m * e := Nat.mul_le_mul_right _ (by omega)
          omega
    apply h
    by_cases h2 : s % 2 = 0
    · exact Or.inr (Or.inl (q7mk_of_dvd (Nat.dvd_of_mod_eq_zero h2) hsi (by omega)))
    by_cases h3 : s % 3 = 0
    · exact Or.inr (Or.inr (Or.inl (q7mk_of_dvd (Nat.dvd_of_mod_eq_zero h3) hsi (by omega))))
    refine Or.inr (Or.inr (Or.inr ?_))
    have hmk : q7mk s i := q7mk_of_dvd (Nat.dvd_refl s) hsi hslt
    by_cases h5 : s % 6 = 5
    · exact ⟨(s - 5) / 6, by omega, Or.inl (by rw [show 6 * ((s - 5) / 6) + 5 = s by omega]; exact hmk)⟩
    · have h1 : s % 6 = 1 := by omega
      exact ⟨(s - 7) / 6, by omega, Or.inr (by rw [show 6 * ((s - 7) / 6) + 7 = s by omega]; exact hmk)⟩
  · rintro ⟨h2, hp⟩ h
    have hq : ∀ q, 2 ≤ q → ¬ q7mk q i := by
      rintro q hq ⟨hmod, hne⟩
      rcases hp q (Nat.dvd_of_mod_eq_zero hmod) with h | h
      · omega
      · exact hne h.symm
    rcases h with h | h | h | ⟨k, _, h | h⟩
    · omega
    · exact hq 2 (by decide) h
    · exact hq 3 (by decide) h
    · exact hq _ (by omega) h
    · exact hq _ (by omega) h



/-! ## D8 additions: dyadic bound driver, the d = 3 check, and the sieve facts used. -/

/-- Bound driver: `bnd ks m` bounds `pi (2m+1)` (see `bnd_spec`). Each entry `k` of `ks` is used
for one dyadic step `(m+1, 2m+1]` with `2^k ≤ m+2`; the base is `pi 1299709 = 100000`. -/
def bnd : List Nat → Nat → Nat
  | [], m => 2 * m + 1 + 1
  | k :: ks, m =>
    if Nat.ble (2 * m + 1) 1299709 = true then 100000
    else if (Nat.blt 0 k && Nat.ble (2 ^ k) (m + 2)) = true then 2 * m / k + bnd ks ((m + 1) / 2)
    else 2 * m + 1 + 1

theorem bnd_cons (k : Nat) (ks : List Nat) (m : Nat) : bnd (k :: ks) m =
    (if Nat.ble (2 * m + 1) 1299709 = true then 100000
    else if (Nat.blt 0 k && Nat.ble (2 ^ k) (m + 2)) = true then 2 * m / k + bnd ks ((m + 1) / 2)
    else 2 * m + 1 + 1) := rfl

def d3pal (i : Nat) : Nat := 101 * (i / 10 + 1) + 10 * (i % 10)

def d3bad (c : Nat) : Bool := Nat.ble 100 c && Nat.ble c 999 && c % 10 == c / 100 && q7S.testBit c

def d3good (p : Nat) : Bool := !(q7S.testBit p) || !(d3bad (q7pc ((q7S >>> 0) % 2 ^ (p + 1))))

def bigchk : Bool :=
  q7pc ((q7S >>> 0) % 2 ^ 1299710) == 100000 && q7pc ((q7S >>> 0) % 2 ^ 100000) == 9592 &&
    (List.range 90).all (fun i => d3good (d3pal i))

theorem bigchk_ok : bigchk = true := by
  decide +kernel

theorem bigchk_parts : q7pc ((q7S >>> 0) % 2 ^ 1299710) = 100000 ∧
    q7pc ((q7S >>> 0) % 2 ^ 100000) = 9592 ∧ ∀ i, i < 90 → d3good (d3pal i) = true := by
  have h := bigchk_ok
  unfold bigchk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem top_spec : q7bitsAt q7S 0 1299710 = 100000 := by
  rw [← q7seg_spec q7S 0 1299710 (by decide)]
  exact bigchk_parts.1

theorem c5_spec : q7bitsAt q7S 0 100000 = 9592 := by
  rw [← q7seg_spec q7S 0 100000 (by decide)]
  exact bigchk_parts.2.1

theorem d3_core (a b c : Nat) (ha1 : 1 ≤ a) (ha : a < 10) (hb : b < 10)
    (hpr : q7S.testBit (a + 10 * b + 100 * a) = true)
    (hc : q7bitsAt q7S 0 (a + 10 * b + 100 * a + 1) = c)
    (h100 : 100 ≤ c) (h999 : c ≤ 999) (hcpal : c % 10 = c / 100) (hcpr : q7S.testBit c = true) :
    False := by
  have hi : 10 * (a - 1) + b < 90 := by omega
  have hd : d3pal (10 * (a - 1) + b) = a + 10 * b + 100 * a := by
    unfold d3pal
    have e1 : (10 * (a - 1) + b) / 10 = a - 1 := by omega
    have e2 : (10 * (a - 1) + b) % 10 = b := by omega
    rw [e1, e2]
    omega
  have h := bigchk_parts.2.2 _ hi
  rw [hd] at h
  unfold d3good at h
  rw [hpr, q7seg_spec q7S 0 _ (by omega), hc] at h
  have hbad : d3bad c = true := by
    unfold d3bad
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]
    exact ⟨⟨⟨h100, h999⟩, hcpal⟩, hcpr⟩
  rw [hbad] at h
  exact absurd h (by decide)

end D8P2385A

namespace D8P2385B

open D8P2385A

theorem count_eq (inst : DecidablePred Nat.Prime) : ∀ n, n ≤ q7NN → Nat.count Nat.Prime n = q7bitsAt q7S 0 n
  | 0, _ => by rw [Nat.count_zero]; rfl
  | n + 1, h => by
    rw [Nat.count_succ, count_eq inst n (by omega), q7bitsAt_succ, Nat.zero_add]
    have hn : n < q7NN := by omega
    by_cases hp : Nat.Prime n
    · have h1 : q7S.testBit n = true := (q7S_spec n hn).2 (Nat.prime_def.1 hp)
      rw [if_pos hp, h1]
      rfl
    · have h1 : q7S.testBit n = false := by
        cases h' : q7S.testBit n
        · rfl
        · exact absurd (Nat.prime_def.2 ((q7S_spec n hn).1 h')) hp
      rw [if_neg hp, h1]
      rfl

theorem pc_eq (p : ℕ) (hp : p < q7NN) : Nat.primeCounting p = q7bitsAt q7S 0 (p + 1) := by
  first
    | exact count_eq _ (p + 1) hp
    | (rw [Nat.primeCounting, Nat.primeCounting']; exact count_eq _ (p + 1) hp)

theorem pc_top : Nat.primeCounting 1299709 = 100000 := by
  have hNN : q7NN = 1299710 := rfl
  rw [pc_eq 1299709 (by rw [hNN]; decide)]
  exact top_spec

theorem pc_5 : Nat.primeCounting 99999 = 9592 := by
  have hNN : q7NN = 1299710 := rfl
  rw [pc_eq 99999 (by rw [hNN]; decide)]
  exact c5_spec

/-- The primes in `(m+1, 2m+1]` divide `choose (2m+1) (m+1) ≤ 4^m` (via `primorial_add_le`),
and each of them is at least `m+2`. -/
theorem dyad (m : ℕ) :
    (m + 2) ^ (Nat.primeCounting (2 * m + 1) - Nat.primeCounting (m + 1)) ≤ 4 ^ m := by
  have hsub : Nat.primesLE (m + 1) ⊆ Nat.primesLE (2 * m + 1) := by
    first
      | exact Nat.primesLE_mono (show m + 1 ≤ 2 * m + 1 by omega)
      | (intro x hx
         rw [Nat.mem_primesLE] at hx ⊢
         exact ⟨by omega, hx.2⟩)
  have hprod : Finset.prod (Nat.primesLE (2 * m + 1) \ Nat.primesLE (m + 1)) (fun x => x) *
      Finset.prod (Nat.primesLE (m + 1)) (fun x => x) =
      Finset.prod (Nat.primesLE (2 * m + 1)) (fun x => x) := Finset.prod_sdiff hsub
  have hcard : (Nat.primesLE (2 * m + 1) \ Nat.primesLE (m + 1)).card +
      (Nat.primesLE (m + 1)).card = (Nat.primesLE (2 * m + 1)).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hc1 : (Nat.primesLE (m + 1)).card = Nat.primeCounting (m + 1) :=
    Nat.primesLE_card_eq_primeCounting (m + 1)
  have hc2 : (Nat.primesLE (2 * m + 1)).card = Nat.primeCounting (2 * m + 1) :=
    Nat.primesLE_card_eq_primeCounting (2 * m + 1)
  have hc : Nat.primeCounting (2 * m + 1) - Nat.primeCounting (m + 1) =
      (Nat.primesLE (2 * m + 1) \ Nat.primesLE (m + 1)).card := by
    omega
  have hlow : (m + 2) ^ (Nat.primesLE (2 * m + 1) \ Nat.primesLE (m + 1)).card ≤
      Finset.prod (Nat.primesLE (2 * m + 1) \ Nat.primesLE (m + 1)) (fun x => x) := by
    apply Finset.pow_card_le_prod
    intro x hx
    show m + 2 ≤ x
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hx
    obtain ⟨⟨_, h2⟩, h3⟩ := hx
    rcases Nat.lt_or_ge x (m + 2) with h | h
    · exact absurd ⟨by omega, h2⟩ h3
    · exact h
  have hprim : primorial (2 * m + 1) ≤ primorial (m + 1) * 4 ^ m := by
    have h := primorial_add_le (m := m + 1) (n := m) (by omega)
    rw [show m + 1 + m = 2 * m + 1 by omega, Nat.choose_symm_half] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.choose_middle_le_pow m))
  have e1 : primorial (2 * m + 1) = Finset.prod (Nat.primesLE (2 * m + 1)) (fun x => x) :=
    primorial_eq_prod_primesLE _
  have e2 : primorial (m + 1) = Finset.prod (Nat.primesLE (m + 1)) (fun x => x) :=
    primorial_eq_prod_primesLE _
  rw [e1, e2, ← hprod,
    Nat.mul_comm (Finset.prod (Nat.primesLE (m + 1)) (fun x => x)) (4 ^ m)] at hprim
  have hpos : 0 < Finset.prod (Nat.primesLE (m + 1)) (fun x => x) :=
    Finset.prod_pos (fun x hx => (Nat.prime_of_mem_primesLE hx).pos)
  rw [hc]
  exact Nat.le_trans hlow (Nat.le_of_mul_le_mul_right hprim hpos)

theorem step (m k : ℕ) (hk0 : 0 < k) (hk : 2 ^ k ≤ m + 2) :
    Nat.primeCounting (2 * m + 1) ≤ Nat.primeCounting (m + 1) + 2 * m / k := by
  have h := dyad m
  have h2 : 2 ^ (k * (Nat.primeCounting (2 * m + 1) - Nat.primeCounting (m + 1))) ≤ 2 ^ (2 * m) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    have h4 : (4 : ℕ) ^ m = (2 ^ 2) ^ m := rfl
    rw [← h4]
    exact Nat.le_trans (Nat.pow_le_pow_left hk _) h
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h2
  have h5 : Nat.primeCounting (2 * m + 1) - Nat.primeCounting (m + 1) ≤ 2 * m / k :=
    (Nat.le_div_iff_mul_le hk0).2 (by rw [Nat.mul_comm]; exact h3)
  omega

theorem bnd_spec : ∀ (ks : List ℕ) (m : ℕ), Nat.primeCounting (2 * m + 1) ≤ bnd ks m
  | [], m => by
    show Nat.primeCounting' (2 * m + 1 + 1) ≤ 2 * m + 1 + 1
    first
      | exact Nat.count_le _
      | (unfold Nat.primeCounting'; exact Nat.count_le _)
  | k :: ks, m => by
    rw [bnd_cons]
    split
    · rename_i h
      rw [Nat.ble_eq] at h
      have h1 := Nat.monotone_primeCounting h
      rw [pc_top] at h1
      exact h1
    · split
      · rename_i _ h
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
        have h1 := step m k h.1 h.2
        have h2 : Nat.primeCounting (m + 1) ≤ Nat.primeCounting (2 * ((m + 1) / 2) + 1) :=
          Nat.monotone_primeCounting (by omega)
        have h3 := bnd_spec ks ((m + 1) / 2)
        omega
      · show Nat.primeCounting' (2 * m + 1 + 1) ≤ 2 * m + 1 + 1
        first
          | exact Nat.count_le _
          | (unfold Nat.primeCounting'; exact Nat.count_le _)

theorem list3 {α : Type} : ∀ (L : List α), L.length = 3 → ∃ a b c, L = [a, b, c]
  | [a, b, c], _ => ⟨a, b, c, rfl⟩

theorem pal3 (q : ℕ) (hlen : (Nat.digits 10 q).length = 3) (hpal : (Nat.digits 10 q).Palindrome) :
    ∃ a b, a < 10 ∧ b < 10 ∧ q = a + 10 * b + 100 * a := by
  obtain ⟨a, b, c, hL⟩ := list3 _ hlen
  have hr := hpal.reverse_eq
  rw [hL] at hr
  have hr' : [c, b, a] = [a, b, c] := hr
  simp only [List.cons.injEq] at hr'
  have hv := Nat.ofDigits_digits 10 q
  rw [hL] at hv
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil] at hv
  try simp only [Nat.cast_id] at hv
  have hlt : ∀ x, x ∈ Nat.digits 10 q → x < 10 := fun x hx => Nat.digits_lt_base (by decide) hx
  rw [hL] at hlt
  have ha := hlt a (.head _)
  have hb := hlt b (.tail _ (.head _))
  refine ⟨a, b, ha, hb, ?_⟩
  omega

theorem small_case (p d N : ℕ) (B : ℕ) (hpm : p < 10 ^ d) (hN : 10 ^ d = N + 1)
    (hpi : Nat.primeCounting N = B) (hB : 10 * B < 10 ^ d)
    (hqge : 10 ^ d ≤ 10 * Nat.primeCounting p) : False := by
  have h1 : p ≤ N := by omega
  have h2 := Nat.monotone_primeCounting h1
  rw [hpi] at h2
  omega

theorem big_case (p d m : ℕ) (ks : List ℕ) (hpm : p < 10 ^ d) (hm : 10 ^ d = 2 * m + 1 + 1)
    (hB : 10 * bnd ks m < 10 ^ d) (hqge : 10 ^ d ≤ 10 * Nat.primeCounting p) : False := by
  have h1 : p ≤ 2 * m + 1 := by omega
  have h2 := Nat.le_trans (Nat.monotone_primeCounting h1) (bnd_spec ks m)
  omega

theorem core (p : ℕ) (h100 : 100 ≤ p) (hp : p.Prime) (hpal : (Nat.digits 10 p).Palindrome)
    (hq : (Nat.primeCounting p).Prime) (hqpal : (Nat.digits 10 (Nat.primeCounting p)).Palindrome)
    (hlen : (Nat.digits 10 p).length = (Nat.digits 10 (Nat.primeCounting p)).length)
    (h13 : (Nat.digits 10 p).length ≤ 13) : False := by
  obtain ⟨d, hd⟩ : ∃ d, (Nat.digits 10 p).length = d := ⟨_, rfl⟩
  have hplt : p < 10 ^ d := by
    have h := Nat.lt_base_pow_length_digits (b := 10) (m := p) (by decide)
    rw [hd] at h
    exact h
  have hqlen : (Nat.digits 10 (Nat.primeCounting p)).length = d := by rw [← hlen, hd]
  have hqlt : Nat.primeCounting p < 10 ^ d := by
    have h := Nat.lt_base_pow_length_digits (b := 10) (m := Nat.primeCounting p) (by decide)
    rw [hqlen] at h
    exact h
  have hqge : 10 ^ d ≤ 10 * Nat.primeCounting p := by
    have h := Nat.base_pow_length_digits_le 10 (Nat.primeCounting p) (by decide) hq.ne_zero
    rw [hqlen] at h
    exact h
  have hd13 : d ≤ 13 := by rw [← hd]; exact h13
  have hd3 : 3 ≤ d := by
    rcases Nat.lt_or_ge d 3 with hlt | hge
    · have h1 : 10 ^ d ≤ 10 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : (10 : ℕ) ^ 2 = 100 := by decide
      omega
    · exact hge
  rcases Nat.even_or_odd d with hev | hodd
  · have h11 : 11 ∣ p := Nat.eleven_dvd_of_palindrome hpal (by rw [hd]; exact hev)
    rcases hp.eq_one_or_self_of_dvd 11 h11 with h | h <;> omega
  · obtain ⟨j, hj⟩ := hodd
    have hcases : d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 11 ∨ d = 13 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨a, b, ha, hb, hpe⟩ := pal3 p hd hpal
      obtain ⟨x, y, hx, hy, hqe⟩ := pal3 _ hqlen hqpal
      have hNN : q7NN = 1299710 := rfl
      have h1000 : (10 : ℕ) ^ 3 = 1000 := by decide
      have hp1000 : p < 1000 := by omega
      have hq1000 : Nat.primeCounting p < 1000 := by omega
      have hq100 : 100 ≤ Nat.primeCounting p := by omega
      have hS : q7S.testBit (a + 10 * b + 100 * a) = true := by
        rw [← hpe]
        exact (q7S_spec p (by rw [hNN]; omega)).2 (Nat.prime_def.1 hp)
      have hSq : q7S.testBit (Nat.primeCounting p) = true :=
        (q7S_spec _ (by rw [hNN]; omega)).2 (Nat.prime_def.1 hq)
      have hc : q7bitsAt q7S 0 (a + 10 * b + 100 * a + 1) = Nat.primeCounting p := by
        rw [← hpe, pc_eq p (by rw [hNN]; omega)]
      have hm10 : Nat.primeCounting p % 10 = x := by omega
      have hd100 : Nat.primeCounting p / 100 = x := by omega
      exact d3_core a b _ (by omega) ha hb hS hc hq100 (by omega) (by rw [hm10, hd100]) hSq
    · exact small_case p 5 99999 9592 hplt (by decide) pc_5 (by decide) hqge
    · exact big_case p 7 4999999 [22, 21, 20, 0] hplt (by decide) (by decide +kernel) hqge
    · exact big_case p 9 499999999 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 0] hplt (by decide)
        (by decide +kernel) hqge
    · exact big_case p 11 49999999999
        [35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 0] hplt (by decide)
        (by decide +kernel) hqge
    · exact big_case p 13 4999999999999
        [42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 0]
        hplt (by decide) (by decide +kernel) hqge

end D8P2385B

theorem OMA.solution : OMA.R_oeis_a002385_R2.H1 := by
  intro p h100 hp hq hlen h13
  exact D8P2385B.core p h100 hp.1 hp.2 hq.1 hq.2 hlen h13
