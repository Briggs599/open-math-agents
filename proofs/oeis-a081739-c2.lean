import OMAStatements.S_oeis_a081739_c2
import Mathlib

namespace R10A081739

/-- Rational numbers with odd denominator. -/
def I2 (x : ℚ) : Prop := ∃ b : ℕ, Odd b ∧ ∃ a : ℤ, x * b = a

theorem I2.int (a : ℤ) : I2 (a : ℚ) := ⟨1, odd_one, a, by simp⟩

theorem I2.nat (a : ℕ) : I2 (a : ℚ) := ⟨1, odd_one, a, by simp⟩

theorem I2.add {x y : ℚ} (hx : I2 x) (hy : I2 y) : I2 (x + y) := by
  obtain ⟨b, hb, a, ha⟩ := hx
  obtain ⟨b', hb', a', ha'⟩ := hy
  refine ⟨b * b', hb.mul hb', a * b' + a' * b, ?_⟩
  push_cast
  rw [← ha, ← ha']
  ring

theorem I2.mul {x y : ℚ} (hx : I2 x) (hy : I2 y) : I2 (x * y) := by
  obtain ⟨b, hb, a, ha⟩ := hx
  obtain ⟨b', hb', a', ha'⟩ := hy
  refine ⟨b * b', hb.mul hb', a * a', ?_⟩
  push_cast
  rw [← ha, ← ha']
  ring

theorem I2.neg {x : ℚ} (hx : I2 x) : I2 (-x) := by
  obtain ⟨b, hb, a, ha⟩ := hx
  refine ⟨b, hb, -a, ?_⟩
  push_cast
  rw [← ha]
  ring

theorem I2.pow {x : ℚ} (hx : I2 x) (e : ℕ) : I2 (x ^ e) := by
  induction e with
  | zero =>
    rw [pow_zero]
    exact ⟨1, odd_one, 1, by norm_num⟩
  | succ e ih =>
    rw [pow_succ]
    exact ih.mul hx

theorem I2.sum {s : Finset ℕ} {f : ℕ → ℚ} (h : ∀ i ∈ s, I2 (f i)) : I2 (∑ i ∈ s, f i) :=
  Finset.sum_induction f I2 (fun _ _ hx hy => hx.add hy) (by simpa using I2.int 0) h

theorem I2.inv {b : ℕ} (hb : Odd b) : I2 (1 / (b : ℚ)) := by
  have h : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hb.pos.ne'
  exact ⟨b, hb, 1, by rw [div_mul_cancel₀ _ h, Int.cast_one]⟩

theorem lt_two_pow' (v : ℕ) : v < 2 ^ v := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    rw [pow_succ]
    omega

theorem I2.powdiv (d : ℕ) : I2 (2 ^ d / ((d + 1 : ℕ) : ℚ)) := by
  obtain ⟨v, u, hu, h⟩ := Nat.exists_eq_two_pow_mul_odd (n := d + 1) (by omega)
  have h1 : 2 ^ v * 1 ≤ 2 ^ v * u := Nat.mul_le_mul_left _ hu.pos
  have h2 := lt_two_pow' v
  have h3 : v ≤ d := by omega
  have hc : ((d + 1 : ℕ) : ℚ) = 2 ^ v * (u : ℚ) := by
    rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hu.pos.ne'
  have h4 : (2 : ℚ) ^ d = 2 ^ v * 2 ^ (d - v) := by
    rw [← pow_add, Nat.add_sub_cancel' h3]
  refine ⟨u, hu, 2 ^ (d - v), ?_⟩
  rw [hc, h4, Int.cast_pow, Int.cast_ofNat, div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero (pow_ne_zero _ two_ne_zero) hu0)]
  ring

/-- Faulhaber's formula with the last term split off. -/
theorem faul (p n : ℕ) : (∑ k ∈ Finset.range n, (k : ℚ) ^ p) =
    (∑ i ∈ Finset.range p, bernoulli i * ((p + 1).choose i : ℚ) * (n : ℚ) ^ (p + 1 - i) /
      ((p : ℚ) + 1)) + bernoulli p * (n : ℚ) := by
  have h3 : (p : ℚ) + 1 ≠ 0 := by positivity
  rw [sum_range_pow, Finset.sum_range_succ]
  have h1 : (p + 1).choose p = p + 1 := Nat.choose_succ_self_right p
  have h2 : p + 1 - p = 1 := by omega
  have h4 : bernoulli p * (((p + 1).choose p : ℕ) : ℚ) * (n : ℚ) ^ (p + 1 - p) / ((p : ℚ) + 1) =
      bernoulli p * (n : ℚ) := by
    rw [h1, h2, div_eq_iff h3]
    push_cast
    ring
  rw [h4]

/-- Twice a Bernoulli number has odd denominator. -/
theorem two_B (p : ℕ) : I2 (2 * bernoulli p) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases Nat.eq_zero_or_pos p with hp | hp
    · rw [hp, bernoulli_zero]
      exact ⟨1, odd_one, 2, by norm_num⟩
    · have h := faul p 2
      have hs : (∑ k ∈ Finset.range 2, (k : ℚ) ^ p) = 1 := by
        simp [Finset.sum_range_succ, hp.ne']
      have ht : (∑ i ∈ Finset.range p, bernoulli i * ((p + 1).choose i : ℚ) *
          ((2 : ℕ) : ℚ) ^ (p + 1 - i) / ((p : ℚ) + 1)) = ∑ i ∈ Finset.range p,
            (2 * bernoulli i) * ((p.choose i : ℚ) * (2 ^ (p - i) / ((p - i + 1 : ℕ) : ℚ))) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have e1 : p + 1 - i = p - i + 1 := by omega
        have e2 := Nat.choose_mul_succ_eq p i
        rw [e1] at e2
        have e3 : (p.choose i : ℚ) * ((p : ℚ) + 1) =
            ((p + 1).choose i : ℚ) * ((p - i + 1 : ℕ) : ℚ) := by exact_mod_cast e2
        have n1 : (p : ℚ) + 1 ≠ 0 := by positivity
        have n2 : ((p - i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have e4 : ((p + 1).choose i : ℚ) / ((p : ℚ) + 1) =
            (p.choose i : ℚ) / ((p - i + 1 : ℕ) : ℚ) := by
          rw [div_eq_div_iff n1 n2]
          exact e3.symm
        rw [e1, Nat.cast_ofNat, pow_succ]
        calc bernoulli i * ((p + 1).choose i : ℚ) * (2 ^ (p - i) * 2) / ((p : ℚ) + 1)
            = bernoulli i * (2 ^ (p - i) * 2) * (((p + 1).choose i : ℚ) / ((p : ℚ) + 1)) := by
              ring
          _ = _ := by
              rw [e4]
              ring
      rw [hs, ht, Nat.cast_ofNat] at h
      have h5 : 2 * bernoulli p = ((1 : ℤ) : ℚ) + -(∑ i ∈ Finset.range p,
            (2 * bernoulli i) * ((p.choose i : ℚ) * (2 ^ (p - i) / ((p - i + 1 : ℕ) : ℚ)))) := by
        rw [Int.cast_one]
        linear_combination -h
      rw [h5]
      refine (I2.int 1).add (I2.neg (I2.sum fun i hi => ?_))
      exact (ih i (Finset.mem_range.1 hi)).mul ((I2.nat _).mul (I2.powdiv _))

theorem shift (L : ℕ) (hL : 1 ≤ L) (j : ℤ) (s : ℕ) :
    ∃ t : ℤ, (2 ^ L + j) ^ 2 ^ s = j ^ 2 ^ s + 2 ^ (L + s) * t := by
  induction s with
  | zero => exact ⟨1, by rw [pow_zero, pow_one, pow_one, add_zero]; ring⟩
  | succ s ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨q, hq⟩ : ∃ q, L + s = q + 1 := ⟨L + s - 1, by omega⟩
    refine ⟨j ^ 2 ^ s * t + 2 ^ q * t ^ 2, ?_⟩
    have h1 : L + (s + 1) = q + 1 + 1 := by omega
    rw [pow_succ (2 : ℕ) s, pow_mul, pow_mul, ht, hq, h1, pow_succ (2 : ℤ) (q + 1),
      pow_succ (2 : ℤ) q]
    ring

theorem powsum (s L : ℕ) : ∃ z : ℤ, (∑ j ∈ Finset.range (2 ^ (L + 1)), (j : ℤ) ^ 2 ^ s) =
    2 ^ L * (1 + 2 ^ s * z) := by
  induction L with
  | zero =>
    refine ⟨0, ?_⟩
    simp [Finset.sum_range_succ]
  | succ L ih =>
    obtain ⟨z, hz⟩ := ih
    choose t ht using fun j : ℕ => shift (L + 1) (by omega) (j : ℤ) s
    refine ⟨z + ∑ j ∈ Finset.range (2 ^ (L + 1)), t j, ?_⟩
    have h1 : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) := by
      rw [pow_succ (2 : ℕ) (L + 1)]
      ring
    have h2 : (∑ j ∈ Finset.range (2 ^ (L + 1)), ((2 ^ (L + 1) + j : ℕ) : ℤ) ^ 2 ^ s) =
        (∑ j ∈ Finset.range (2 ^ (L + 1)), (j : ℤ) ^ 2 ^ s) +
          2 ^ (L + 1 + s) * ∑ j ∈ Finset.range (2 ^ (L + 1)), t j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ht j, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    rw [h1, Finset.sum_range_add, h2, hz, pow_add (2 : ℤ) (L + 1) s,
      pow_succ (2 : ℤ) L]
    ring

theorem cong (q : ℕ) : ∃ y : ℚ, I2 y ∧ 2 * bernoulli (2 ^ (q + 1)) = 1 + 2 ^ (q + 1) * y := by
  obtain ⟨z, hz⟩ := powsum (q + 1) q
  have h := faul (2 ^ (q + 1)) (2 ^ (q + 1))
  have hz' : (∑ k ∈ Finset.range (2 ^ (q + 1)), (k : ℚ) ^ 2 ^ (q + 1)) =
      2 ^ q * (1 + 2 ^ (q + 1) * (z : ℚ)) := by
    exact_mod_cast congrArg (fun x : ℤ => (x : ℚ)) hz
  have hm : Odd (2 ^ (q + 1) + 1) := by
    refine ⟨2 ^ q, ?_⟩
    rw [pow_succ]
    ring
  have hP : (((2 ^ (q + 1) : ℕ)) : ℚ) = 2 ^ (q + 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hQi : I2 ((2 : ℚ) ^ q) := (by simpa using I2.nat 2 : I2 (2 : ℚ)).pow q
  have hI : I2 (1 / ((2 : ℚ) ^ (q + 1) + 1)) := by
    have h1 := I2.inv hm
    rwa [Nat.cast_add, Nat.cast_one, hP] at h1
  rw [hz'] at h
  clear hz hz' hm
  generalize 2 ^ (q + 1) = m at h hP ⊢
  rw [hP] at h
  have hQ : (2 : ℚ) ^ (q + 1) = 2 ^ q * 2 := pow_succ _ _
  have hQ0 : (2 : ℚ) ^ q ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [hQ] at h hI ⊢
  clear hP hQ
  generalize (2 : ℚ) ^ q = Q at h hQ0 hQi hI ⊢
  have he : (∑ i ∈ Finset.range m, bernoulli i * ((m + 1).choose i : ℚ) *
      (Q * 2) ^ (m + 1 - i) / (Q * 2 + 1)) = Q * 2 * Q * ∑ i ∈ Finset.range m,
        (2 * bernoulli i) * (((m + 1).choose i : ℚ) * ((Q * 2) ^ (m - 1 - i) *
          (1 / (Q * 2 + 1)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have e1 : m + 1 - i = m - 1 - i + 2 := by omega
    rw [e1, pow_add]
    ring
  have h2 : I2 (Q * 2) := hQi.mul (by simpa using I2.nat 2)
  have hY : I2 (∑ i ∈ Finset.range m, (2 * bernoulli i) * (((m + 1).choose i : ℚ) *
      ((Q * 2) ^ (m - 1 - i) * (1 / (Q * 2 + 1))))) :=
    I2.sum fun i _ => (two_B i).mul ((I2.nat _).mul ((h2.pow _).mul hI))
  rw [he] at h
  generalize (∑ i ∈ Finset.range m, (2 * bernoulli i) * (((m + 1).choose i : ℚ) *
      ((Q * 2) ^ (m - 1 - i) * (1 / (Q * 2 + 1))))) = Y at h hY
  refine ⟨(z : ℚ) + -Y, (I2.int z).add hY.neg, ?_⟩
  apply mul_left_cancel₀ hQ0
  linear_combination -h

theorem primes_eq (M : ℕ) (hM : M = 2 ^ 34) :
    (Finset.range (M + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ M) =
      {2, 3, 5, 17, 257, 65537} := by
  ext p
  rw [Finset.mem_filter, Finset.mem_range, hM]
  constructor
  · rintro ⟨_, hp, hd⟩
    obtain ⟨j, hj, hj2⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have h1 : p = 2 ^ j + 1 := by
      have := hp.pos
      omega
    subst h1
    clear hd hj2
    interval_cases j <;> first
      | (simp; done)
      | (exfalso; revert hp; norm_num; done)
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by norm_num, by norm_num⟩

theorem staudt (k M : ℕ) (hk : 2 * k = M) (hM : M = 2 ^ 34) :
    ∃ z : ℤ, bernoulli M = (z : ℚ) - 9415110953 / 8589934590 := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  refine ⟨z, ?_⟩
  rw [hk, primes_eq M hM] at hz
  have hs : (∑ p ∈ ({2, 3, 5, 17, 257, 65537} : Finset ℕ), (1 : ℚ) / p) =
      9415110953 / 8589934590 := by
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_insert (by norm_num), Finset.sum_singleton]
    norm_num
  rw [hs] at hz
  rw [hz]
  ring

theorem num_eq (B : ℚ) (z : ℤ) (h : B = (z : ℚ) - 9415110953 / 8589934590) :
    B.num = z * 8589934590 - 9415110953 := by
  have h1 : B = ((z * 8589934590 - 9415110953 : ℤ) : ℚ) / ((8589934590 : ℤ) : ℚ) := by
    rw [h]
    push_cast
    ring
  have h2 : IsCoprime (z * 8589934590 - 9415110953 : ℤ) (8589934590 : ℤ) :=
    ⟨3314910613, 3633351441 - 3314910613 * z, by ring⟩
  rw [h1]
  exact Rat.num_div_eq_of_coprime (by norm_num) (Int.isCoprime_iff_gcd_eq_one.1 h2)

/-- At `n = 33` the quotient of A081739 is not an integer. -/
theorem key (B : ℚ) (z x : ℤ) (h : B = (z : ℚ) - 9415110953 / 8589934590)
    (y : ℚ) (hy : I2 y) (h2 : 2 * B = 1 + 2 ^ (33 + 1) * y)
    (hx : (-1 / 2 ^ 33) * ((B.num : ℚ) + 1) = (x : ℚ)) : False := by
  rw [num_eq B z h] at hx
  obtain ⟨b, ⟨c, hb⟩, a, ha⟩ := hy
  have e1 : ((z * 8589934590 - 9415110953 : ℤ) : ℚ) = 4294967295 * (2 * B) := by
    rw [h]
    push_cast
    ring
  have e2 : ((z * 8589934590 - 9415110953 : ℤ) : ℚ) * (b : ℚ) =
      4294967295 * ((b : ℚ) + 17179869184 * (a : ℚ)) := by
    rw [e1, h2, ← ha]
    ring
  have e3 : ((z * 8589934590 - 9415110953 : ℤ) : ℚ) + 1 = -8589934592 * (x : ℚ) := by
    rw [← hx]
    ring
  have e4 : (-8589934592 * x - 1) * (b : ℤ) = 4294967295 * ((b : ℤ) + 17179869184 * a) := by
    have e5 : (-8589934592 * (x : ℚ) - 1) * (b : ℚ) =
        4294967295 * ((b : ℚ) + 17179869184 * (a : ℚ)) := by
      rw [← e3, ← e2]
      ring
    exact_mod_cast e5
  have e6 : -8589934592 * (x * (b : ℤ)) - (b : ℤ) =
      4294967295 * (b : ℤ) + 73786976277658337280 * a := by
    linear_combination e4
  have e7 : (b : ℤ) = 2 * (c : ℤ) + 1 := by
    rw [hb]
    push_cast
    ring
  generalize x * (b : ℤ) = w at e6
  omega

end R10A081739

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a081739_c2.main) := by
  intro h
  obtain ⟨x, _, hx, _, _⟩ := h 33 (by norm_num)
  obtain ⟨y, hy, h2⟩ := R10A081739.cong 33
  obtain ⟨z, hz⟩ := R10A081739.staudt (2 ^ 33) (2 ^ (33 + 1)) (by norm_num) (by norm_num)
  unfold OMA.S_oeis_a081739_c2.a OMA.S_oeis_a081739_c2.N at hx
  generalize bernoulli (2 ^ (33 + 1)) = B at hx h2 hz
  exact R10A081739.key B z x hz y hy h2 hx
