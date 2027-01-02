import OMAStatements.S_oeis_a247937_c2
import Mathlib


/-!
Let `α, β` be the roots of `x^2 = A x + 1`, `D = A^2 + 4`, and let `v` be the sequence `2, A, ...`
with the same recurrence. We take `m = 2a - n` and `b = a - n`, so that `m + n = 2a`. Then
`u(m) + u(n) = u(a) v(b)` for even `b`, and `u(m) + u(n) = v(a) u(b)` for odd `b`.

* `n` even: `a = 2^k` for even `A`, and `a = 12 * 2^k` for odd `A`.
* `n` odd, `A` odd, `3 ∣ n`: `a = 2 * 3^k`.
* `n` odd, `A` odd, `3 ∤ n`: `a = D^k` with `D^k ≡ n` modulo `3`.
* `n` odd, `A` even, `A ≠ 2, -2`: `a = c^k` with an odd divisor `c > 1` of `D`.
* `n` odd, `A = 2` or `A = -2`: `a = 3 * 5^k` if `n ≡ 1` modulo `4`; otherwise `a = 57 * 5^k` or
  `a = 57 * 37^k`, where `5` and `37` divide `u(57)` and `3`, `19` divide `v(b)`.
-/

namespace OMA.P38_a247937
open OMA.S_oeis_a247937_c2

/-- The companion sequence `2, A, ...`. -/
def v (A : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => A
  | n + 2 => A * v A (n + 1) + v A n

theorem roots (A : ℤ) : ∃ x y : ℝ, x * y = -1 ∧ x + y = (A : ℝ) ∧
    (x - y) ^ 2 = (A : ℝ) ^ 2 + 4 := by
  have h : Real.sqrt ((A : ℝ) ^ 2 + 4) ^ 2 = (A : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  refine ⟨((A : ℝ) + Real.sqrt ((A : ℝ) ^ 2 + 4)) / 2,
    ((A : ℝ) - Real.sqrt ((A : ℝ) ^ 2 + 4)) / 2, ?_, ?_, ?_⟩
  · linear_combination (-1 / 4) * h
  · ring
  · linear_combination h

theorem v_real {x y : ℝ} {A : ℤ} (h1 : x * y = -1) (h2 : x + y = (A : ℝ)) :
    ∀ s : ℕ, ((v A s : ℤ) : ℝ) = x ^ s + y ^ s
  | 0 => by
    change ((2 : ℤ) : ℝ) = x ^ 0 + y ^ 0
    norm_num
  | 1 => by
    change ((A : ℤ) : ℝ) = x ^ 1 + y ^ 1
    rw [pow_one, pow_one, h2]
  | s + 2 => by
    change ((A * v A (s + 1) + v A s : ℤ) : ℝ) = x ^ (s + 2) + y ^ (s + 2)
    rw [Int.cast_add, Int.cast_mul, v_real h1 h2 (s + 1), v_real h1 h2 s, ← h2]
    linear_combination (x ^ s + y ^ s) * h1

theorem u_real {x y : ℝ} {A : ℤ} (h1 : x * y = -1) (h2 : x + y = (A : ℝ)) :
    ∀ s : ℕ, (x - y) * ((u A s : ℤ) : ℝ) = x ^ s - y ^ s
  | 0 => by
    change (x - y) * ((0 : ℤ) : ℝ) = x ^ 0 - y ^ 0
    norm_num
  | 1 => by
    change (x - y) * ((1 : ℤ) : ℝ) = x ^ 1 - y ^ 1
    norm_num
  | s + 2 => by
    change (x - y) * ((A * u A (s + 1) + u A s : ℤ) : ℝ) = x ^ (s + 2) - y ^ (s + 2)
    have a := u_real h1 h2 (s + 1)
    have b := u_real h1 h2 s
    rw [Int.cast_add, Int.cast_mul]
    linear_combination (A : ℝ) * a + b - (x ^ (s + 1) - y ^ (s + 1)) * h2
      + (x ^ s - y ^ s) * h1

theorem sub_ne {x y : ℝ} {A : ℤ} (h3 : (x - y) ^ 2 = (A : ℝ) ^ 2 + 4) : x - y ≠ 0 := by
  intro h
  rw [h] at h3
  have h4 : (0 : ℝ) < (A : ℝ) ^ 2 + 4 := by positivity
  rw [← h3] at h4
  norm_num at h4

theorem prod_pow {x y : ℝ} (h1 : x * y = -1) (j : ℕ) : x ^ j * y ^ j = (-1) ^ j := by
  rw [← mul_pow, h1]

theorem sum_even (A : ℤ) (n b : ℕ) (hb : Even b) :
    u A (n + 2 * b) + u A n = u A (n + b) * v A b := by
  obtain ⟨x, y, h1, h2, h3⟩ := roots A
  have h := prod_pow h1 b
  rw [hb.neg_one_pow] at h
  have e1 := u_real h1 h2 (n + 2 * b)
  have e2 := u_real h1 h2 n
  have e3 := u_real h1 h2 (n + b)
  have key : ((u A (n + 2 * b) : ℤ) : ℝ) + ((u A n : ℤ) : ℝ)
      = ((u A (n + b) : ℤ) : ℝ) * ((v A b : ℤ) : ℝ) := by
    refine mul_left_cancel₀ (sub_ne h3) ?_
    rw [v_real h1 h2 b]
    linear_combination e1 + e2 - (x ^ b + y ^ b) * e3 - (x ^ n - y ^ n) * h
  exact_mod_cast key

theorem sum_odd (A : ℤ) (n b : ℕ) (hb : Odd b) :
    u A (n + 2 * b) + u A n = v A (n + b) * u A b := by
  obtain ⟨x, y, h1, h2, h3⟩ := roots A
  have h := prod_pow h1 b
  rw [hb.neg_one_pow] at h
  have e1 := u_real h1 h2 (n + 2 * b)
  have e2 := u_real h1 h2 n
  have e3 := u_real h1 h2 b
  have key : ((u A (n + 2 * b) : ℤ) : ℝ) + ((u A n : ℤ) : ℝ)
      = ((v A (n + b) : ℤ) : ℝ) * ((u A b : ℤ) : ℝ) := by
    refine mul_left_cancel₀ (sub_ne h3) ?_
    rw [v_real h1 h2 (n + b)]
    linear_combination e1 + e2 - (x ^ (n + b) + y ^ (n + b)) * e3 + (x ^ n - y ^ n) * h
  exact_mod_cast key

theorem u_double (A : ℤ) (a : ℕ) : u A (2 * a) = u A a * v A a := by
  obtain ⟨x, y, h1, h2, h3⟩ := roots A
  have e := u_real h1 h2 a
  have e' := u_real h1 h2 (2 * a)
  have key : ((u A (2 * a) : ℤ) : ℝ) = ((u A a : ℤ) : ℝ) * ((v A a : ℤ) : ℝ) := by
    refine mul_left_cancel₀ (sub_ne h3) ?_
    rw [e', v_real h1 h2 a]
    linear_combination (-(x ^ a + y ^ a)) * e
  exact_mod_cast key

theorem v_mult (A : ℤ) (j s : ℕ) :
    v A (j * (s + 2)) = v A j * v A (j * (s + 1)) - (-1) ^ j * v A (j * s) := by
  obtain ⟨x, y, h1, h2, _⟩ := roots A
  have h := prod_pow h1 j
  have key : ((v A (j * (s + 2)) : ℤ) : ℝ) = ((v A j : ℤ) : ℝ) * ((v A (j * (s + 1)) : ℤ) : ℝ)
      - (-1) ^ j * ((v A (j * s) : ℤ) : ℝ) := by
    rw [v_real h1 h2, v_real h1 h2, v_real h1 h2, v_real h1 h2]
    linear_combination (-(x ^ (j * s) + y ^ (j * s))) * h
  exact_mod_cast key

theorem u_mult (A : ℤ) (j s : ℕ) :
    u A (j * (s + 2)) = v A j * u A (j * (s + 1)) - (-1) ^ j * u A (j * s) := by
  obtain ⟨x, y, h1, h2, h3⟩ := roots A
  have h := prod_pow h1 j
  have e0 := u_real h1 h2 (j * s)
  have e1 := u_real h1 h2 (j * (s + 1))
  have e2 := u_real h1 h2 (j * (s + 2))
  have key : ((u A (j * (s + 2)) : ℤ) : ℝ) = ((v A j : ℤ) : ℝ) * ((u A (j * (s + 1)) : ℤ) : ℝ)
      - (-1) ^ j * ((u A (j * s) : ℤ) : ℝ) := by
    refine mul_left_cancel₀ (sub_ne h3) ?_
    rw [e2, v_real h1 h2 j]
    linear_combination (-(x ^ j + y ^ j)) * e1 + (-1) ^ j * e0
      - (x ^ (j * s) - y ^ (j * s)) * h
  exact_mod_cast key

theorem disc_mult (A : ℤ) (a : ℕ) (ha : Odd a) :
    v A a ^ 2 + 4 = (A ^ 2 + 4) * u A a ^ 2 := by
  obtain ⟨x, y, h1, h2, h3⟩ := roots A
  have h := prod_pow h1 a
  rw [ha.neg_one_pow] at h
  have e := u_real h1 h2 a
  have key : ((v A a : ℤ) : ℝ) ^ 2 + 4 = ((A : ℝ) ^ 2 + 4) * ((u A a : ℤ) : ℝ) ^ 2 := by
    rw [v_real h1 h2 a]
    linear_combination 4 * h + ((u A a : ℤ) : ℝ) ^ 2 * h3
      - ((x - y) * ((u A a : ℤ) : ℝ) + (x ^ a - y ^ a)) * e
  exact_mod_cast key

/-! ### Parity -/

theorem v_even (A : ℤ) (hA : 2 ∣ A) : ∀ s : ℕ, 2 ∣ v A s
  | 0 => by
    change (2 : ℤ) ∣ 2
    exact dvd_rfl
  | 1 => hA
  | s + 2 => by
    change (2 : ℤ) ∣ A * v A (s + 1) + v A s
    exact dvd_add (Dvd.dvd.mul_right hA _) (v_even A hA s)

theorem v_three (A : ℤ) (hA : A % 2 = 1) : ∀ s : ℕ, 2 ∣ v A (3 * s)
  | 0 => by
    change (2 : ℤ) ∣ 2
    exact dvd_rfl
  | 1 => by
    change (2 : ℤ) ∣ A * (A * A + 2) + A
    obtain ⟨r, hr⟩ : ∃ r, A = 2 * r + 1 := ⟨A / 2, by omega⟩
    exact ⟨(2 * r + 1) * (2 * r ^ 2 + 2 * r + 2), by rw [hr]; ring⟩
  | s + 2 => by
    rw [v_mult]
    exact dvd_sub (Dvd.dvd.mul_left (v_three A hA (s + 1)) _)
      (Dvd.dvd.mul_left (v_three A hA s) _)

theorem u_three (A : ℤ) (hA : A % 2 = 1) : ∀ s : ℕ, 2 ∣ u A (3 * s)
  | 0 => by
    change (2 : ℤ) ∣ 0
    exact dvd_zero _
  | 1 => by
    change (2 : ℤ) ∣ A * (A * 1 + 0) + 1
    obtain ⟨r, hr⟩ : ∃ r, A = 2 * r + 1 := ⟨A / 2, by omega⟩
    exact ⟨2 * r ^ 2 + 2 * r + 1, by rw [hr]; ring⟩
  | s + 2 => by
    rw [u_mult]
    exact dvd_sub (Dvd.dvd.mul_left (u_three A hA (s + 1)) _)
      (Dvd.dvd.mul_left (u_three A hA s) _)

/-! ### Odd multiples of the index for `v` -/

theorem v_sq (A : ℤ) (j : ℕ) (hj : Even j) (i : ℕ) :
    v A j ^ 2 ∣ v A (j * (2 * i)) - 2 * (-1) ^ i ∧
      v A j ^ 2 ∣ v A (j * (2 * i + 1)) - (-1) ^ i * (2 * (i : ℤ) + 1) * v A j := by
  induction i with
  | zero =>
    constructor
    · have e : j * (2 * 0) = 0 := by ring
      have e' : v A 0 = 2 := rfl
      rw [e, e']
      exact ⟨0, by ring⟩
    · have e : j * (2 * 0 + 1) = j := by ring
      rw [e]
      exact ⟨0, by push_cast; ring⟩
  | succ i ih =>
    obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩⟩ := ih
    have r1 := v_mult A j (2 * i)
    have r2 := v_mult A j (2 * i + 1)
    rw [hj.neg_one_pow] at r1 r2
    have e1 : 2 * (i + 1) = 2 * i + 2 := by ring
    have e2 : 2 * i + 2 + 1 = 2 * i + 1 + 2 := by ring
    have e3 : 2 * i + 1 + 1 = 2 * i + 2 := by ring
    rw [e3] at r2
    rw [e1, e2]
    have h3 : v A (j * (2 * i + 2)) - 2 * (-1) ^ (i + 1)
        = v A j ^ 2 * ((-1) ^ i * (2 * (i : ℤ) + 1) + v A j * c₂ - c₁) := by
      linear_combination r1 + v A j * h2 - h1
    refine ⟨⟨_, h3⟩, v A j * ((-1) ^ i * (2 * (i : ℤ) + 1) + v A j * c₂ - c₁) - c₂, ?_⟩
    push_cast
    linear_combination r2 + v A j * h3 - h2

theorem v_odd_mult (A : ℤ) (j c : ℕ) (hj : Even j) (hc : Odd c) (hd : (c : ℤ) ∣ v A j) :
    (c : ℤ) * v A j ∣ v A (j * c) := by
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨z, hz⟩ := (v_sq A j hj i).2
  obtain ⟨q, hq⟩ := hd
  refine ⟨(-1) ^ i + q * z, ?_⟩
  push_cast at hq ⊢
  linear_combination hz + v A j * z * hq

theorem v_tower (A : ℤ) (c : ℕ) (hc : Odd c) (hd : (c : ℤ) ∣ v A 2) (k : ℕ) :
    (c : ℤ) ^ (k + 1) ∣ v A (2 * c ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, mul_one, zero_add, pow_one]
    exact hd
  | succ k ih =>
    have h1 : (c : ℤ) ∣ v A (2 * c ^ k) :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) ih
    have h2 := v_odd_mult A (2 * c ^ k) c (even_two_mul _) hc h1
    have e : 2 * c ^ (k + 1) = 2 * c ^ k * c := by ring
    rw [e, pow_succ']
    exact dvd_trans (mul_dvd_mul_left _ ih) h2

/-! ### Powers of the discriminant -/

theorem u_mod_disc (t E : ℤ) (hE : E ∣ t ^ 2 + 4) (s : ℕ) :
    E ∣ 2 ^ s * u t (s + 1) - ((s : ℤ) + 1) * t ^ s ∧
      E ∣ 2 ^ (s + 1) * u t (s + 2) - ((s : ℤ) + 2) * t ^ (s + 1) := by
  obtain ⟨q, hq⟩ := hE
  induction s with
  | zero =>
    have e1 : u t (0 + 1) = 1 := rfl
    have e2 : u t (0 + 2) = t * 1 + 0 := rfl
    rw [e1, e2]
    exact ⟨⟨0, by push_cast; ring⟩, ⟨0, by push_cast; ring⟩⟩
  | succ s ih =>
    obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩⟩ := ih
    have e : u t (s + 1 + 2) = t * u t (s + 2) + u t (s + 1) := rfl
    have e' : u t (s + 1 + 1) = u t (s + 2) := rfl
    refine ⟨⟨c₂, ?_⟩, ⟨2 * t * c₂ + 4 * c₁ + ((s : ℤ) + 1) * t ^ s * q, ?_⟩⟩
    · rw [e']
      push_cast
      linear_combination h2
    · rw [e]
      push_cast
      linear_combination 2 * t * h2 + 4 * h1 + ((s : ℤ) + 1) * t ^ s * hq

theorem coprime_two (c : ℕ) (hc : Odd c) : IsCoprime (c : ℤ) 2 := by
  obtain ⟨r, rfl⟩ := hc
  exact ⟨1, -(r : ℤ), by push_cast; ring⟩

theorem disc_dvd (t : ℤ) (E : ℕ) (ho : Odd E) (hE : (E : ℤ) ∣ t ^ 2 + 4) :
    (E : ℤ) ∣ u t E := by
  have hco := coprime_two E ho
  obtain ⟨s, rfl⟩ : ∃ s, E = s + 1 := by
    obtain ⟨r, hr⟩ := ho
    exact ⟨2 * r, hr⟩
  have h1 := (u_mod_disc t _ hE s).1
  have h2 : (((s + 1 : ℕ) : ℤ)) ∣ ((s : ℤ) + 1) * t ^ s :=
    ⟨t ^ s, by rw [Nat.cast_add, Nat.cast_one]⟩
  have h3 : (((s + 1 : ℕ) : ℤ)) ∣ 2 ^ s * u t (s + 1) := by
    have h4 := dvd_add h1 h2
    rw [sub_add_cancel] at h4
    exact h4
  have h5 : IsCoprime (((s + 1 : ℕ) : ℤ)) (2 ^ s) := hco.pow_right
  exact h5.dvd_of_dvd_mul_left h3

theorem u_comp (A : ℤ) (a : ℕ) (ha : Odd a) : ∀ s : ℕ, u A (a * s) = u A a * u (v A a) s
  | 0 => by
    have e : u A (a * 0) = 0 := rfl
    have e' : u (v A a) 0 = 0 := rfl
    rw [e, e', mul_zero]
  | 1 => by
    have e' : u (v A a) 1 = 1 := rfl
    rw [e', mul_one, mul_one]
  | s + 2 => by
    have e' : u (v A a) (s + 2) = v A a * u (v A a) (s + 1) + u (v A a) s := rfl
    rw [u_mult, u_comp A a ha (s + 1), u_comp A a ha s, e', ha.neg_one_pow]
    ring

theorem u_tower (A : ℤ) (D : ℕ) (hD : (D : ℤ) ∣ A ^ 2 + 4) (ho : Odd D) (k : ℕ) :
    (D : ℤ) ^ k ∣ u A (D ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact one_dvd _
  | succ k ih =>
    rw [pow_succ, pow_succ, u_comp A (D ^ k) ho.pow D]
    refine mul_dvd_mul ih (disc_dvd _ D ho ?_)
    rw [disc_mult A (D ^ k) ho.pow]
    exact Dvd.dvd.mul_right hD _

theorem q_tower (A : ℤ) (q g : ℕ) (hq : Odd q) (hg : Odd g) (hd : (q : ℤ) ∣ u A g) (k : ℕ) :
    (q : ℤ) ^ (k + 1) ∣ u A (g * q ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, mul_one, zero_add, pow_one]
    exact hd
  | succ k ih =>
    have ho : Odd (g * q ^ k) := hg.mul hq.pow
    have h1 : (q : ℤ) ∣ u A (g * q ^ k) := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) ih
    have e : g * q ^ (k + 1) = g * q ^ k * q := by ring
    rw [e, pow_succ, u_comp A (g * q ^ k) ho q]
    refine mul_dvd_mul ih (disc_dvd _ q hq ?_)
    rw [disc_mult A (g * q ^ k) ho]
    exact Dvd.dvd.mul_left (dvd_trans h1 (dvd_pow_self _ (by norm_num))) _

theorem v_dvd (A : ℤ) (j i : ℕ) (hj : Even j) : v A j ∣ v A (j * (2 * i + 1)) := by
  obtain ⟨z, hz⟩ := (v_sq A j hj i).2
  exact ⟨v A j * z + (-1) ^ i * (2 * (i : ℤ) + 1), by linear_combination hz⟩

theorem two_tower (A C : ℤ) (g : ℕ) (hv : ∀ k : ℕ, 2 ∣ v A (g * 2 ^ k)) (hg : C ∣ u A g) (k : ℕ) :
    C * 2 ^ k ∣ u A (g * 2 ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, mul_one]
    exact hg
  | succ k ih =>
    have e : g * 2 ^ (k + 1) = 2 * (g * 2 ^ k) := by ring
    have e' : C * 2 ^ (k + 1) = C * 2 ^ k * 2 := by ring
    rw [e, e', u_double]
    exact mul_dvd_mul ih (hv k)

theorem dvd_u12 (A : ℤ) (hA2 : A % 2 = 1) (hA3 : A % 6 ≠ 3) : (24 : ℤ) ∣ u A 12 := by
  have e6 : u A 12 = u A 6 * v A 6 := u_double A 6
  have e3 : u A 6 = u A 3 * v A 3 := u_double A 3
  obtain ⟨p, hp⟩ : (2 : ℤ) ∣ u A 3 := u_three A hA2 1
  obtain ⟨q, hq⟩ : (2 : ℤ) ∣ v A 3 := v_three A hA2 1
  have h62 : (2 : ℤ) ∣ v A 6 := v_three A hA2 2
  have h63 : (3 : ℤ) ∣ v A 6 := by
    have d : v A 6 = (A ^ 2 + 2) * ((A ^ 2 + 2) ^ 2 - 3) := by
      have w2 : v A 2 = A * A + 2 := rfl
      have w3 : v A 3 = A * v A 2 + A := rfl
      have w4 : v A 4 = A * v A 3 + v A 2 := rfl
      have w5 : v A 5 = A * v A 4 + v A 3 := rfl
      have w6 : v A 6 = A * v A 5 + v A 4 := rfl
      rw [w6, w5, w4, w3, w2]
      ring
    rw [d]
    refine Dvd.dvd.mul_right ?_ _
    obtain ⟨r, hr | hr⟩ : ∃ r, A = 3 * r + 1 ∨ A = 3 * r + 2 := ⟨A / 3, by omega⟩
    · exact ⟨3 * r ^ 2 + 2 * r + 1, by rw [hr]; ring⟩
    · exact ⟨3 * r ^ 2 + 4 * r + 2, by rw [hr]; ring⟩
  obtain ⟨r, hr⟩ : (6 : ℤ) ∣ v A 6 := by omega
  refine ⟨p * q * r, ?_⟩
  rw [e6, e3, hp, hq, hr]
  ring

/-! ### Values for `A = 2` and `A = -2` -/

theorem u19_pos : (37 : ℤ) ∣ u 2 19 := by
  have s0 : u 2 0 = 0 := rfl
  have s1 : u 2 1 = 1 := rfl
  have s2 : u 2 2 = 2 := by
    have t : u 2 2 = 2 * u 2 1 + u 2 0 := rfl
    omega
  have s3 : u 2 3 = 5 := by
    have t : u 2 3 = 2 * u 2 2 + u 2 1 := rfl
    omega
  have s4 : u 2 4 = 12 := by
    have t : u 2 4 = 2 * u 2 3 + u 2 2 := rfl
    omega
  have s5 : u 2 5 = 29 := by
    have t : u 2 5 = 2 * u 2 4 + u 2 3 := rfl
    omega
  have s6 : u 2 6 = 70 := by
    have t : u 2 6 = 2 * u 2 5 + u 2 4 := rfl
    omega
  have s7 : u 2 7 = 169 := by
    have t : u 2 7 = 2 * u 2 6 + u 2 5 := rfl
    omega
  have s8 : u 2 8 = 408 := by
    have t : u 2 8 = 2 * u 2 7 + u 2 6 := rfl
    omega
  have s9 : u 2 9 = 985 := by
    have t : u 2 9 = 2 * u 2 8 + u 2 7 := rfl
    omega
  have s10 : u 2 10 = 2378 := by
    have t : u 2 10 = 2 * u 2 9 + u 2 8 := rfl
    omega
  have s11 : u 2 11 = 5741 := by
    have t : u 2 11 = 2 * u 2 10 + u 2 9 := rfl
    omega
  have s12 : u 2 12 = 13860 := by
    have t : u 2 12 = 2 * u 2 11 + u 2 10 := rfl
    omega
  have s13 : u 2 13 = 33461 := by
    have t : u 2 13 = 2 * u 2 12 + u 2 11 := rfl
    omega
  have s14 : u 2 14 = 80782 := by
    have t : u 2 14 = 2 * u 2 13 + u 2 12 := rfl
    omega
  have s15 : u 2 15 = 195025 := by
    have t : u 2 15 = 2 * u 2 14 + u 2 13 := rfl
    omega
  have s16 : u 2 16 = 470832 := by
    have t : u 2 16 = 2 * u 2 15 + u 2 14 := rfl
    omega
  have s17 : u 2 17 = 1136689 := by
    have t : u 2 17 = 2 * u 2 16 + u 2 15 := rfl
    omega
  have s18 : u 2 18 = 2744210 := by
    have t : u 2 18 = 2 * u 2 17 + u 2 16 := rfl
    omega
  have s19 : u 2 19 = 6625109 := by
    have t : u 2 19 = 2 * u 2 18 + u 2 17 := rfl
    omega
  rw [s19]
  norm_num

theorem v10_pos : (19 : ℤ) ∣ v 2 10 := by
  have s0 : v 2 0 = 2 := rfl
  have s1 : v 2 1 = 2 := rfl
  have s2 : v 2 2 = 6 := by
    have t : v 2 2 = 2 * v 2 1 + v 2 0 := rfl
    omega
  have s3 : v 2 3 = 14 := by
    have t : v 2 3 = 2 * v 2 2 + v 2 1 := rfl
    omega
  have s4 : v 2 4 = 34 := by
    have t : v 2 4 = 2 * v 2 3 + v 2 2 := rfl
    omega
  have s5 : v 2 5 = 82 := by
    have t : v 2 5 = 2 * v 2 4 + v 2 3 := rfl
    omega
  have s6 : v 2 6 = 198 := by
    have t : v 2 6 = 2 * v 2 5 + v 2 4 := rfl
    omega
  have s7 : v 2 7 = 478 := by
    have t : v 2 7 = 2 * v 2 6 + v 2 5 := rfl
    omega
  have s8 : v 2 8 = 1154 := by
    have t : v 2 8 = 2 * v 2 7 + v 2 6 := rfl
    omega
  have s9 : v 2 9 = 2786 := by
    have t : v 2 9 = 2 * v 2 8 + v 2 7 := rfl
    omega
  have s10 : v 2 10 = 6726 := by
    have t : v 2 10 = 2 * v 2 9 + v 2 8 := rfl
    omega
  rw [s10]
  norm_num

theorem u19_neg : (37 : ℤ) ∣ u (-2) 19 := by
  have s0 : u (-2) 0 = 0 := rfl
  have s1 : u (-2) 1 = 1 := rfl
  have s2 : u (-2) 2 = (-2) := by
    have t : u (-2) 2 = (-2) * u (-2) 1 + u (-2) 0 := rfl
    omega
  have s3 : u (-2) 3 = 5 := by
    have t : u (-2) 3 = (-2) * u (-2) 2 + u (-2) 1 := rfl
    omega
  have s4 : u (-2) 4 = (-12) := by
    have t : u (-2) 4 = (-2) * u (-2) 3 + u (-2) 2 := rfl
    omega
  have s5 : u (-2) 5 = 29 := by
    have t : u (-2) 5 = (-2) * u (-2) 4 + u (-2) 3 := rfl
    omega
  have s6 : u (-2) 6 = (-70) := by
    have t : u (-2) 6 = (-2) * u (-2) 5 + u (-2) 4 := rfl
    omega
  have s7 : u (-2) 7 = 169 := by
    have t : u (-2) 7 = (-2) * u (-2) 6 + u (-2) 5 := rfl
    omega
  have s8 : u (-2) 8 = (-408) := by
    have t : u (-2) 8 = (-2) * u (-2) 7 + u (-2) 6 := rfl
    omega
  have s9 : u (-2) 9 = 985 := by
    have t : u (-2) 9 = (-2) * u (-2) 8 + u (-2) 7 := rfl
    omega
  have s10 : u (-2) 10 = (-2378) := by
    have t : u (-2) 10 = (-2) * u (-2) 9 + u (-2) 8 := rfl
    omega
  have s11 : u (-2) 11 = 5741 := by
    have t : u (-2) 11 = (-2) * u (-2) 10 + u (-2) 9 := rfl
    omega
  have s12 : u (-2) 12 = (-13860) := by
    have t : u (-2) 12 = (-2) * u (-2) 11 + u (-2) 10 := rfl
    omega
  have s13 : u (-2) 13 = 33461 := by
    have t : u (-2) 13 = (-2) * u (-2) 12 + u (-2) 11 := rfl
    omega
  have s14 : u (-2) 14 = (-80782) := by
    have t : u (-2) 14 = (-2) * u (-2) 13 + u (-2) 12 := rfl
    omega
  have s15 : u (-2) 15 = 195025 := by
    have t : u (-2) 15 = (-2) * u (-2) 14 + u (-2) 13 := rfl
    omega
  have s16 : u (-2) 16 = (-470832) := by
    have t : u (-2) 16 = (-2) * u (-2) 15 + u (-2) 14 := rfl
    omega
  have s17 : u (-2) 17 = 1136689 := by
    have t : u (-2) 17 = (-2) * u (-2) 16 + u (-2) 15 := rfl
    omega
  have s18 : u (-2) 18 = (-2744210) := by
    have t : u (-2) 18 = (-2) * u (-2) 17 + u (-2) 16 := rfl
    omega
  have s19 : u (-2) 19 = 6625109 := by
    have t : u (-2) 19 = (-2) * u (-2) 18 + u (-2) 17 := rfl
    omega
  rw [s19]
  norm_num

theorem v10_neg : (19 : ℤ) ∣ v (-2) 10 := by
  have s0 : v (-2) 0 = 2 := rfl
  have s1 : v (-2) 1 = (-2) := rfl
  have s2 : v (-2) 2 = 6 := by
    have t : v (-2) 2 = (-2) * v (-2) 1 + v (-2) 0 := rfl
    omega
  have s3 : v (-2) 3 = (-14) := by
    have t : v (-2) 3 = (-2) * v (-2) 2 + v (-2) 1 := rfl
    omega
  have s4 : v (-2) 4 = 34 := by
    have t : v (-2) 4 = (-2) * v (-2) 3 + v (-2) 2 := rfl
    omega
  have s5 : v (-2) 5 = (-82) := by
    have t : v (-2) 5 = (-2) * v (-2) 4 + v (-2) 3 := rfl
    omega
  have s6 : v (-2) 6 = 198 := by
    have t : v (-2) 6 = (-2) * v (-2) 5 + v (-2) 4 := rfl
    omega
  have s7 : v (-2) 7 = (-478) := by
    have t : v (-2) 7 = (-2) * v (-2) 6 + v (-2) 5 := rfl
    omega
  have s8 : v (-2) 8 = 1154 := by
    have t : v (-2) 8 = (-2) * v (-2) 7 + v (-2) 6 := rfl
    omega
  have s9 : v (-2) 9 = (-2786) := by
    have t : v (-2) 9 = (-2) * v (-2) 8 + v (-2) 7 := rfl
    omega
  have s10 : v (-2) 10 = 6726 := by
    have t : v (-2) 10 = (-2) * v (-2) 9 + v (-2) 8 := rfl
    omega
  rw [s10]
  norm_num

theorem two_u57 (A : ℤ) (hA : A = 2 ∨ A = -2) :
    (5 : ℤ) ∣ u A 3 ∧ (5 : ℤ) ∣ u A 57 ∧ (37 : ℤ) ∣ u A 57 := by
  have h3 : (5 : ℤ) ∣ u A 3 := by
    change (5 : ℤ) ∣ A * (A * 1 + 0) + 1
    rcases hA with h | h
    · rw [h] <;> norm_num
    · rw [h] <;> norm_num
  have h19 : (37 : ℤ) ∣ u A 19 := by
    rcases hA with h | h
    · rw [h]
      exact u19_pos
    · rw [h]
      exact u19_neg
  have e1 : u A 57 = u A 3 * u (v A 3) 19 := u_comp A 3 (by decide) 19
  have e2 : u A 57 = u A 19 * u (v A 19) 3 := u_comp A 19 (by decide) 3
  refine ⟨h3, ?_, ?_⟩
  · rw [e1]
    exact Dvd.dvd.mul_right h3 _
  · rw [e2]
    exact Dvd.dvd.mul_right h19 _

theorem two_v3 (A : ℤ) (hA : A = 2 ∨ A = -2) (b : ℕ) (hb : b % 4 = 2) : (3 : ℤ) ∣ v A b := by
  obtain ⟨i, hi⟩ : ∃ i, b = 2 * (2 * i + 1) := ⟨b / 4, by omega⟩
  have h : (3 : ℤ) ∣ v A 2 := by
    change (3 : ℤ) ∣ A * A + 2
    rcases hA with h | h
    · rw [h] <;> norm_num
    · rw [h] <;> norm_num
  rw [hi]
  exact dvd_trans h (v_dvd A 2 i (by decide))

theorem two_v19 (A : ℤ) (hA : A = 2 ∨ A = -2) (b : ℕ) (hb : b % 20 = 10) : (19 : ℤ) ∣ v A b := by
  obtain ⟨i, hi⟩ : ∃ i, b = 10 * (2 * i + 1) := ⟨b / 20, by omega⟩
  have h : (19 : ℤ) ∣ v A 10 := by
    rcases hA with h | h
    · rw [h]
      exact v10_pos
    · rw [h]
      exact v10_neg
  rw [hi]
  exact dvd_trans h (v_dvd A 10 i (by decide))

/-! ### The choice of `a` -/

/-- The conclusion for one bound `K`, with `m = n + 2b` and `a = n + b`. -/
def Goal (A : ℤ) (n K : ℕ) : Prop :=
  ∃ b : ℕ, K < b ∧ 2 * ((n + b : ℕ) : ℤ) ∣ u A (n + 2 * b) + u A n

theorem goal_even (A : ℤ) (n K a : ℕ) (hp : n % 2 = a % 2) (hK : K + n < a)
    (h : ∀ b, n + b = a → 2 * (a : ℤ) ∣ u A a * v A b) : Goal A n K := by
  obtain ⟨b, hb⟩ : ∃ b, n + b = a := ⟨a - n, by omega⟩
  have hb2 : Even b := Nat.even_iff.mpr (by omega)
  refine ⟨b, by omega, ?_⟩
  rw [sum_even A n b hb2, hb]
  exact h b hb

theorem goal_odd (A : ℤ) (n K a : ℕ) (hp : n % 2 ≠ a % 2) (hK : K + n < a)
    (h : ∀ b, n + b = a → 2 * (a : ℤ) ∣ v A a * u A b) : Goal A n K := by
  obtain ⟨b, hb⟩ : ∃ b, n + b = a := ⟨a - n, by omega⟩
  have hb2 : Odd b := Nat.odd_iff.mpr (by omega)
  refine ⟨b, by omega, ?_⟩
  rw [sum_odd A n b hb2, hb]
  exact h b hb

theorem key_even (A : ℤ) (hA3 : A % 6 ≠ 3) (n K : ℕ) (hn0 : 0 < n) (hn : n % 2 = 0) :
    Goal A n K := by
  have hlt : K + n < 2 ^ (K + n) := Nat.lt_pow_self (by norm_num)
  have hev : 2 ^ (K + n) % 2 = 0 :=
    Nat.even_iff.mp (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  by_cases hA : A % 2 = 0
  · have hA2 : 2 ∣ A := Int.dvd_of_emod_eq_zero hA
    refine goal_even A n K (1 * 2 ^ (K + n)) (by omega) (by omega) (fun b _ => ?_)
    have h := two_tower A 1 1 (fun k => v_even A hA2 _) (one_dvd _) (K + n)
    have e : 2 * ((1 * 2 ^ (K + n) : ℕ) : ℤ) = 1 * 2 ^ (K + n) * 2 := by
      rw [Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    rw [e]
    exact mul_dvd_mul h (v_even A hA2 b)
  · have hA2 : A % 2 = 1 := by omega
    refine goal_even A n K (12 * 2 ^ (K + n)) (by omega) (by omega) (fun b _ => ?_)
    have hv : ∀ k : ℕ, 2 ∣ v A (12 * 2 ^ k) := by
      intro k
      have e : 12 * 2 ^ k = 3 * (4 * 2 ^ k) := by ring
      rw [e]
      exact v_three A hA2 _
    have h := two_tower A 24 12 hv (dvd_u12 A hA2 hA3) (K + n)
    have e : 2 * ((12 * 2 ^ (K + n) : ℕ) : ℤ) = 24 * 2 ^ (K + n) := by
      push_cast
      ring
    rw [e]
    exact Dvd.dvd.mul_right h _

/-- `n` and `A` odd. -/
theorem key_odd_odd (A : ℤ) (hA2 : A % 2 = 1) (hA3 : A % 6 ≠ 3) (n K : ℕ) (hn : n % 2 = 1) :
    Goal A n K := by
  by_cases hn3 : n % 3 = 0
  · have hd : ((3 : ℕ) : ℤ) ∣ v A 2 := by
      change ((3 : ℕ) : ℤ) ∣ A * A + 2
      obtain ⟨r, hr | hr⟩ : ∃ r, A = 3 * r + 1 ∨ A = 3 * r + 2 := ⟨A / 3, by omega⟩
      · exact ⟨3 * r ^ 2 + 2 * r + 1, by rw [hr]; push_cast; ring⟩
      · exact ⟨3 * r ^ 2 + 4 * r + 2, by rw [hr]; push_cast; ring⟩
    have hlt : K + n < 3 ^ (K + n) := Nat.lt_pow_self (by norm_num)
    have hp : 3 ^ (K + n + 1) = 3 * 3 ^ (K + n) := by ring
    refine goal_odd A n K (2 * 3 ^ (K + n + 1)) (by omega) (by omega) (fun b hb => ?_)
    obtain ⟨i, hi⟩ : ∃ i, b = 3 * i := ⟨b / 3, by omega⟩
    have h1 : (3 : ℤ) ^ (K + n + 1) ∣ v A (2 * 3 ^ (K + n + 1)) := by
      have h := v_tower A 3 (by decide) hd (K + n + 1)
      rw [Nat.cast_ofNat] at h
      exact dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) h
    have h2 : (2 : ℤ) ∣ v A (2 * 3 ^ (K + n + 1)) := by
      have e : 2 * 3 ^ (K + n + 1) = 3 * (2 * 3 ^ (K + n)) := by ring
      rw [e]
      exact v_three A hA2 _
    have h3 : IsCoprime ((3 : ℤ) ^ (K + n + 1)) 2 :=
      IsCoprime.pow_left ⟨1, -1, by norm_num⟩
    have h4 : (3 : ℤ) ^ (K + n + 1) * 2 ∣ v A (2 * 3 ^ (K + n + 1)) := h3.mul_dvd h1 h2
    have h5 : (2 : ℤ) ∣ u A b := by
      rw [hi]
      exact u_three A hA2 i
    have e : 2 * ((2 * 3 ^ (K + n + 1) : ℕ) : ℤ) = 3 ^ (K + n + 1) * 2 * 2 := by
      push_cast
      ring
    rw [e]
    exact mul_dvd_mul h4 h5
  · obtain ⟨z, hz⟩ : ∃ z, A ^ 2 + 4 = 6 * z + 5 := by
      obtain ⟨r, hr | hr⟩ : ∃ r, A = 6 * r + 1 ∨ A = 6 * r + 5 := ⟨A / 6, by omega⟩
      · exact ⟨6 * r ^ 2 + 2 * r, by rw [hr]; ring⟩
      · exact ⟨6 * r ^ 2 + 10 * r + 4, by rw [hr]; ring⟩
    obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ A ^ 2 + 4 by positivity)
    have h5 : 5 ≤ D ∧ D % 6 = 5 := by
      have h6 : 4 ≤ A ^ 2 + 4 := by nlinarith [sq_nonneg A]
      rw [hz] at hD h6
      omega
    have hodd : Odd D := Nat.odd_iff.mpr (by omega)
    have hD3 : D % 3 = 2 := by omega
    have hk : ∃ k, K + n ≤ k ∧ D ^ k % 3 = n % 3 := by
      have h1 : ∀ i : ℕ, D ^ (2 * i) % 3 = 1 := by
        intro i
        rw [pow_mul, Nat.pow_mod, Nat.pow_mod D 2 3, hD3]
        norm_num
      have h2 : ∀ i : ℕ, D ^ (2 * i + 1) % 3 = 2 := by
        intro i
        have e : D ^ (2 * i + 1) % 3 = 1 * 2 % 3 := by
          rw [pow_succ, Nat.mul_mod, h1, hD3]
        exact e.trans (by norm_num)
      have h3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases h3 with h3 | h3
      · exact ⟨2 * (K + n), by omega, by rw [h1, h3]⟩
      · exact ⟨2 * (K + n) + 1, by omega, by rw [h2, h3]⟩
    obtain ⟨k, hk1, hk2⟩ := hk
    have hlt : k < D ^ k := Nat.lt_pow_self (by omega)
    have hpo : D ^ k % 2 = 1 := Nat.odd_iff.mp hodd.pow
    refine goal_even A n K (D ^ k) (by omega) (by omega) (fun b hb => ?_)
    obtain ⟨i, hi⟩ : ∃ i, b = 3 * i := ⟨b / 3, by omega⟩
    have h8 := u_tower A D (Dvd.intro 1 (by rw [mul_one, hD])) hodd k
    have h9 : (2 : ℤ) ∣ v A b := by
      rw [hi]
      exact v_three A hA2 i
    rw [mul_comm (2 : ℤ), Nat.cast_pow]
    exact mul_dvd_mul h8 h9

/-- `n` odd, `A` even, with an odd divisor `c > 1` of `A^2 + 4`. -/
theorem key_div (A : ℤ) (hA2 : 2 ∣ A) (n K c : ℕ) (hn : n % 2 = 1) (hc : Odd c) (hc1 : 1 < c)
    (hd : (c : ℤ) ∣ A ^ 2 + 4) : Goal A n K := by
  have hlt : K + n < c ^ (K + n) := Nat.lt_pow_self hc1
  have hpo : c ^ (K + n) % 2 = 1 := Nat.odd_iff.mp hc.pow
  refine goal_even A n K (c ^ (K + n)) (by omega) hlt (fun b _ => ?_)
  rw [mul_comm (2 : ℤ), Nat.cast_pow]
  exact mul_dvd_mul (u_tower A c hd hc (K + n)) (v_even A hA2 b)

/-- `n` odd, `A = 2` or `A = -2`. -/
theorem key_two (A : ℤ) (hA : A = 2 ∨ A = -2) (n K : ℕ) (hn : n % 2 = 1) : Goal A n K := by
  have hA2 : 2 ∣ A := by omega
  obtain ⟨h3, h5, h37⟩ := two_u57 A hA
  have m4 : ∀ k : ℕ, 5 ^ k % 4 = 1 := by
    intro k
    rw [Nat.pow_mod]
    norm_num
  by_cases hn4 : n % 4 = 1
  · have hlt : K + n < 5 ^ (K + n) := Nat.lt_pow_self (by norm_num)
    have hm := m4 (K + n)
    refine goal_even A n K (3 * 5 ^ (K + n)) (by omega) (by omega) (fun b hb => ?_)
    have hb4 : b % 4 = 2 := by omega
    have h6 : (6 : ℤ) ∣ v A b := by
      have t2 := v_even A hA2 b
      have t3 := two_v3 A hA b hb4
      omega
    have h7 : (5 : ℤ) ^ (K + n) ∣ u A (3 * 5 ^ (K + n)) := by
      have h := q_tower A 5 3 (by decide) (by decide) (by exact_mod_cast h3) (K + n)
      rw [Nat.cast_ofNat] at h
      exact dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) h
    have e : 2 * ((3 * 5 ^ (K + n) : ℕ) : ℤ) = 5 ^ (K + n) * 6 := by
      push_cast
      ring
    rw [e]
    exact mul_dvd_mul h7 h6
  · have h114 : ∀ b : ℕ, b % 4 = 2 → b % 5 = 0 → (114 : ℤ) ∣ v A b := by
      intro b hb4 hb5
      have t2 := v_even A hA2 b
      have t3 := two_v3 A hA b hb4
      have t19 := two_v19 A hA b (by omega)
      omega
    by_cases hn5 : n % 5 = 0
    · have hlt : K + n < 5 ^ (K + n) := Nat.lt_pow_self (by norm_num)
      have hp : 5 ^ (K + n + 1) = 5 * 5 ^ (K + n) := by ring
      have hm := m4 (K + n + 1)
      refine goal_even A n K (57 * 5 ^ (K + n + 1)) (by omega) (by omega) (fun b hb => ?_)
      have h6 := h114 b (by omega) (by omega)
      have h7 : (5 : ℤ) ^ (K + n + 1) ∣ u A (57 * 5 ^ (K + n + 1)) := by
        have h := q_tower A 5 57 (by decide) (by decide) (by exact_mod_cast h5) (K + n + 1)
        rw [Nat.cast_ofNat] at h
        exact dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) h
      have e : 2 * ((57 * 5 ^ (K + n + 1) : ℕ) : ℤ) = 5 ^ (K + n + 1) * 114 := by
        push_cast
        ring
      rw [e]
      exact mul_dvd_mul h7 h6
    · have hk : ∃ k, K + n ≤ k ∧ 57 * 37 ^ k % 5 = n % 5 ∧ 57 * 37 ^ k % 4 = 1 := by
        have h1 : 37 ^ (4 * (K + n)) % 20 = 1 := by
          rw [pow_mul, Nat.pow_mod]
          norm_num
        have p1 : 37 ^ (4 * (K + n) + 1) = 37 ^ (4 * (K + n)) * 37 := by ring
        have p2 : 37 ^ (4 * (K + n) + 2) = 37 ^ (4 * (K + n)) * 1369 := by ring
        have p3 : 37 ^ (4 * (K + n) + 3) = 37 ^ (4 * (K + n)) * 50653 := by ring
        have h2 : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
        generalize 37 ^ (4 * (K + n)) = p at h1 p1 p2 p3
        rcases h2 with h2 | h2 | h2 | h2
        · refine ⟨4 * (K + n) + 3, by omega, ?_, ?_⟩
          · rw [p3]
            omega
          · rw [p3]
            omega
        · refine ⟨4 * (K + n) + 4, by omega, ?_, ?_⟩
          · have p4 : 37 ^ (4 * (K + n) + 4) = 37 ^ (4 * (K + n) + 3) * 37 := by ring
            rw [p4, p3]
            omega
          · have p4 : 37 ^ (4 * (K + n) + 4) = 37 ^ (4 * (K + n) + 3) * 37 := by ring
            rw [p4, p3]
            omega
        · refine ⟨4 * (K + n) + 2, by omega, ?_, ?_⟩
          · rw [p2]
            omega
          · rw [p2]
            omega
        · refine ⟨4 * (K + n) + 1, by omega, ?_, ?_⟩
          · rw [p1]
            omega
          · rw [p1]
            omega
      obtain ⟨k, hk1, hk2, hk3⟩ := hk
      have hlt : k < 37 ^ k := Nat.lt_pow_self (by norm_num)
      refine goal_even A n K (57 * 37 ^ k) (by omega) (by omega) (fun b hb => ?_)
      have h6 := h114 b (by omega) (by omega)
      have h7 : (37 : ℤ) ^ k ∣ u A (57 * 37 ^ k) := by
        have h := q_tower A 37 57 (by decide) (by decide) (by exact_mod_cast h37) k
        rw [Nat.cast_ofNat] at h
        exact dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) h
      have e : 2 * ((57 * 37 ^ k : ℕ) : ℤ) = 37 ^ k * 114 := by
        push_cast
        ring
      rw [e]
      exact mul_dvd_mul h7 h6

theorem key_odd_even (A : ℤ) (hA0 : A ≠ 0) (hA : A % 2 = 0) (n K : ℕ) (hn : n % 2 = 1) :
    Goal A n K := by
  have hA2 : 2 ∣ A := Int.dvd_of_emod_eq_zero hA
  by_cases h2 : A = 2 ∨ A = -2
  · exact key_two A h2 n K hn
  · obtain ⟨f, hf | hf⟩ : ∃ f, A = 4 * f ∨ A = 4 * f + 2 := ⟨A / 4, by omega⟩
    · have h1 : 0 < f ^ 2 := by
        have h0 : f ≠ 0 := by
          intro h
          exact hA0 (by rw [hf, h, mul_zero])
        positivity
      obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 4 * f ^ 2 + 1 by positivity)
      have hd : (c : ℤ) ∣ A ^ 2 + 4 := ⟨4, by rw [← hc, hf]; ring⟩
      generalize f ^ 2 = q at h1 hc
      exact key_div A hA2 n K c hn (Nat.odd_iff.mpr (by omega)) (by omega) hd
    · have h1 : 0 < f ^ 2 + f := by
        have h0 : 1 ≤ f ∨ f ≤ -2 := by omega
        rcases h0 with h0 | h0
        · nlinarith [sq_nonneg f]
        · nlinarith [sq_nonneg (f + 2)]
      obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 2 * (f ^ 2 + f) + 1 by linarith)
      have hd : (c : ℤ) ∣ A ^ 2 + 4 := ⟨8, by rw [← hc, hf]; ring⟩
      generalize f ^ 2 + f = q at h1 hc
      exact key_div A hA2 n K c hn (Nat.odd_iff.mpr (by omega)) (by omega) hd

end OMA.P38_a247937

theorem OMA.solution : type_of% @OMA.S_oeis_a247937_c2.main := by
  intro A hA0 hA3 n hn
  have hA3' : A % 6 ≠ 3 := by
    intro h
    apply hA3
    change A % 6 = 3 % 6
    omega
  refine Set.infinite_of_forall_exists_gt fun K => ?_
  have h : OMA.P38_a247937.Goal A n K := by
    by_cases h1 : n % 2 = 0
    · exact OMA.P38_a247937.key_even A hA3' n K hn h1
    · by_cases h2 : A % 2 = 0
      · exact OMA.P38_a247937.key_odd_even A hA0 h2 n K (by omega)
      · exact OMA.P38_a247937.key_odd_odd A (by omega) hA3' n K (by omega)
  obtain ⟨b, hb, hd⟩ := h
  refine ⟨n + 2 * b, ⟨by omega, ?_⟩, by omega⟩
  have e : ((n + 2 * b + n : ℕ) : ℤ) = 2 * ((n + b : ℕ) : ℤ) := by
    push_cast
    ring
  rw [e]
  exact hd
