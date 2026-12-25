import OMAStatements.S_oeis_a144637_integrality_parity
import Mathlib

/-!
Proof. Put `Y(x) = A(6x)/18`. The equation for `A` becomes `Y = x^2 - 6xY - 3Y^2 - 36Y^3`, and
`Y` has no constant term, so the coefficient of `x^n` in `Y` is determined by the lower ones. The
recurrence defines an integer sequence `c`; its series solves the equation, which gives a series
`A` and, by uniqueness of the solution, `6^n [x^n]A / 18 = c n` for every solution `A`. Modulo 2
the equation reads `Y = x^2 + Y^2`, and `Y^2` is `Y(x^2)` in characteristic 2, so `c n` is odd
exactly for `n = 2^k`, `k ≥ 1`.
-/

namespace OMA.A144637Proof

open PowerSeries

/-- If `P` vanishes below degree `n` and `Q` has no constant term, the `n`-th coefficient of
`P * Q` is zero. -/
theorem coeff_mul_eq_zero_of {R : Type*} [CommRing R] (P Q : R⟦X⟧) (n : ℕ)
    (hP : ∀ i < n, coeff i P = 0) (hQ : constantCoeff Q = 0) : coeff n (P * Q) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  have h' : i + j = n := by simpa using hij
  show coeff i P * coeff j Q = 0
  rcases le_or_gt n i with hi | hi
  · have hj : j = 0 := by omega
    rw [hj, coeff_zero_eq_constantCoeff_apply, hQ, mul_zero]
  · rw [hP i hi, zero_mul]

theorem coeff_pow_congr {R : Type*} [CommRing R] (P Q : R⟦X⟧) (n : ℕ)
    (h : ∀ i < n, coeff i P = coeff i Q) (hP : constantCoeff P = 0) (hQ : constantCoeff Q = 0) :
    coeff n (P ^ 2) = coeff n (Q ^ 2) ∧ coeff n (P ^ 3) = coeff n (Q ^ 3) := by
  have hD : ∀ i < n, coeff i (P - Q) = 0 := fun i hi => by rw [map_sub, h i hi, sub_self]
  constructor
  · have h1 := coeff_mul_eq_zero_of (P - Q) (P + Q) n hD (by rw [map_add, hP, hQ, add_zero])
    have e : (P - Q) * (P + Q) = P ^ 2 - Q ^ 2 := by ring
    rw [e, map_sub, sub_eq_zero] at h1
    exact h1
  · have h1 := coeff_mul_eq_zero_of (P - Q) (P ^ 2 + P * Q + Q ^ 2) n hD
      (by rw [map_add, map_add, map_mul, map_pow, map_pow, hP, hQ]; ring)
    have e : (P - Q) * (P ^ 2 + P * Q + Q ^ 2) = P ^ 3 - Q ^ 3 := by ring
    rw [e, map_sub, sub_eq_zero] at h1
    exact h1

theorem coeff_X_mul_congr {R : Type*} [CommRing R] (P Q : R⟦X⟧) (n : ℕ)
    (h : ∀ i < n, coeff i P = coeff i Q) : coeff n (X * P) = coeff n (X * Q) := by
  have hD : ∀ i < n, coeff i (P - Q) = 0 := fun i hi => by rw [map_sub, h i hi, sub_self]
  have h1 := coeff_mul_eq_zero_of (P - Q) X n hD constantCoeff_X
  have e : (P - Q) * X = X * P - X * Q := by ring
  rw [e, map_sub, sub_eq_zero] at h1
  exact h1

/-- One step of the recurrence `Y = x^2 - 6xY - 3Y^2 - 36Y^3`. -/
noncomputable def G (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  (if n = 2 then 1 else 0) - 6 * coeff n (X * mk f) - 3 * coeff n (mk f ^ 2)
    - 36 * coeff n (mk f ^ 3)

/-- The coefficients of `Y`, by strong recursion. -/
noncomputable def c (n : ℕ) : ℤ :=
  G (fun m => if h : m < n then c m else 0) n
termination_by n
decreasing_by all_goals assumption

theorem c_eq (n : ℕ) : c n = G (fun m => if h : m < n then c m else 0) n := by
  rw [c]

theorem c_zero : c 0 = 0 := by
  rw [c_eq]
  have h0 : mk (fun m => if h : m < 0 then c m else 0) = (0 : ℤ⟦X⟧) := by
    ext m
    rw [coeff_mk, dif_neg (Nat.not_lt_zero m), map_zero]
  unfold G
  rw [h0]
  simp

theorem W_const : constantCoeff (mk c) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, c_zero]

theorem T_const (n : ℕ) : constantCoeff (mk fun m => if h : m < n then c m else 0) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  split_ifs <;> simp [c_zero]

theorem T_agree (n : ℕ) :
    ∀ i < n, coeff i (mk fun m => if h : m < n then c m else 0) = coeff i (mk c) := by
  intro i hi
  rw [coeff_mk, coeff_mk, dif_pos hi]

theorem hW : mk c = X ^ 2 - C 6 * (X * mk c) - C 3 * mk c ^ 2 - C 36 * mk c ^ 3 := by
  ext n
  rw [coeff_mk, c_eq n]
  unfold G
  rw [coeff_X_mul_congr _ _ n (T_agree n), (coeff_pow_congr _ _ n (T_agree n) (T_const n) W_const).1,
    (coeff_pow_congr _ _ n (T_agree n) (T_const n) W_const).2]
  simp only [map_sub, coeff_C_mul, coeff_X_pow]

theorem hc (n : ℕ) : c n = (if n = 2 then 1 else 0) - 6 * coeff n (X * mk c)
    - 3 * coeff n (mk c ^ 2) - 36 * coeff n (mk c ^ 3) := by
  have h1 := congrArg (coeff n) hW
  simp only [coeff_mk, map_sub, coeff_C_mul, coeff_X_pow] at h1
  exact h1

/-- The series `Y` over `ℚ`. -/
noncomputable def Yq : ℚ⟦X⟧ := map (Int.castRingHom ℚ) (mk c)

theorem hYq : Yq = X ^ 2 - 6 * (X * Yq) - 3 * Yq ^ 2 - 36 * Yq ^ 3 := by
  have h1 := congrArg (map (Int.castRingHom ℚ)) hW
  simp only [map_sub, map_mul, map_pow, map_X, map_ofNat] at h1
  exact h1

theorem Yq_const : constantCoeff (C (18 : ℚ) * Yq) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_C_mul, Yq, coeff_map, coeff_mk, c_zero]
  simp

theorem hB0 : 2 * (C (18 : ℚ) * Yq) ^ 3 + 3 * (C (18 : ℚ) * Yq) ^ 2
    + 18 * (1 + 6 * X) * (C (18 : ℚ) * Yq) = 9 * (6 * X) ^ 2 := by
  simp only [map_ofNat]
  linear_combination 324 * hYq

/-- The rescaled equation has at most one solution without constant term. -/
theorem coeff_rec (P : ℚ⟦X⟧) (hP : 2 * P ^ 3 + 3 * P ^ 2 + 18 * (1 + 6 * X) * P = 9 * (6 * X) ^ 2)
    (n : ℕ) : 18 * coeff n P = 324 * (if n = 2 then 1 else 0) - 2 * coeff n (P ^ 3)
      - 3 * coeff n (P ^ 2) - 108 * coeff n (X * P) := by
  have e : C (18 : ℚ) * P = C 324 * X ^ 2 - C 2 * P ^ 3 - C 3 * P ^ 2 - C 108 * (X * P) := by
    simp only [map_ofNat]
    linear_combination hP
  have h1 := congrArg (coeff n) e
  simp only [map_sub, coeff_C_mul, coeff_X_pow] at h1
  exact h1

theorem uniq (P Q : ℚ⟦X⟧) (hP0 : constantCoeff P = 0) (hQ0 : constantCoeff Q = 0)
    (hP : 2 * P ^ 3 + 3 * P ^ 2 + 18 * (1 + 6 * X) * P = 9 * (6 * X) ^ 2)
    (hQ : 2 * Q ^ 3 + 3 * Q ^ 2 + 18 * (1 + 6 * X) * Q = 9 * (6 * X) ^ 2) : P = Q := by
  ext n
  refine Nat.strong_induction_on n (fun n ih => ?_)
  have a1 := coeff_pow_congr P Q n ih hP0 hQ0
  have a2 := coeff_X_mul_congr P Q n ih
  have k1 := coeff_rec P hP n
  have k2 := coeff_rec Q hQ n
  rw [a1.1, a1.2, a2] at k1
  exact mul_left_cancel₀ (by norm_num : (18 : ℚ) ≠ 0) (k1.trans k2.symm)

theorem six_mul_C : (6 : ℚ⟦X⟧) * (C (1 / 6 : ℚ) * X) = X := by
  have h6 : (6 : ℚ⟦X⟧) * C (1 / 6 : ℚ) = 1 := by
    rw [show (6 : ℚ⟦X⟧) = C (6 : ℚ) by rw [map_ofNat], ← map_mul]
    norm_num
  rw [← mul_assoc, h6, one_mul]

theorem transport (B : ℚ⟦X⟧) (h : 2 * B ^ 3 + 3 * B ^ 2 + 18 * (1 + 6 * X) * B = 9 * (6 * X) ^ 2) :
    2 * (rescale (1 / 6 : ℚ) B) ^ 3 + 3 * (rescale (1 / 6 : ℚ) B) ^ 2
      + 18 * (1 + X) * rescale (1 / 6 : ℚ) B = 9 * X ^ 2 := by
  have h1 := congrArg (rescale (1 / 6 : ℚ)) h
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, rescale_X] at h1
  rw [six_mul_C] at h1
  exact h1

theorem back (A : ℚ⟦X⟧) (h : 2 * A ^ 3 + 3 * A ^ 2 + 18 * (1 + X) * A = 9 * X ^ 2) :
    2 * (rescale (6 : ℚ) A) ^ 3 + 3 * (rescale (6 : ℚ) A) ^ 2
      + 18 * (1 + 6 * X) * rescale (6 : ℚ) A = 9 * (6 * X) ^ 2 := by
  have h1 := congrArg (rescale (6 : ℚ)) h
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, rescale_X] at h1
  exact h1

/-- In characteristic 2 the square of a series is the series in `x^2`. -/
theorem coeff_sq_zmod2 (V : (ZMod 2)⟦X⟧) (n : ℕ) :
    coeff n (V ^ 2) = if 2 ∣ n then coeff (n / 2) V else 0 := by
  rw [sq, coeff_mul_eq_coeff_trunc_mul_trunc V V (by omega : n < n + 1), ← sq,
    ← Polynomial.coe_pow, Polynomial.coeff_coe, ← ZMod.expand_card,
    Polynomial.coeff_expand (by norm_num : 0 < 2), coeff_trunc, if_pos (by omega : n / 2 < n + 1)]

/-- The recurrence for the parities. -/
theorem u_rec (n : ℕ) : ((c n : ℤ) : ZMod 2) =
    (if n = 2 then 1 else 0) + (if 2 ∣ n then ((c (n / 2) : ℤ) : ZMod 2) else 0) := by
  have h1 := congrArg (fun z : ℤ => (z : ZMod 2)) (hc n)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_ite,
    Int.cast_one, Int.cast_zero] at h1
  have h6 : (6 : ZMod 2) = 0 := by decide
  have h36 : (36 : ZMod 2) = 0 := by decide
  have h3 : (3 : ZMod 2) = 1 := by decide
  rw [h6, h36, h3, zero_mul, zero_mul, sub_zero, sub_zero, one_mul, CharTwo.sub_eq_add] at h1
  rw [h1]
  congr 1
  have e : ((coeff n (mk c ^ 2) : ℤ) : ZMod 2)
      = coeff n ((map (Int.castRingHom (ZMod 2)) (mk c)) ^ 2) := by
    rw [← map_pow, coeff_map, eq_intCast]
  rw [e, coeff_sq_zmod2, coeff_map, coeff_mk, eq_intCast]

/-- Parity pattern: a function on `ℕ` with values in `ZMod 2` obeying the recurrence is `1`
exactly at the powers `2^k`, `k ≥ 1`. -/
theorem parity_pattern (u : ℕ → ZMod 2)
    (hu : ∀ n, u n = (if n = 2 then 1 else 0) + (if 2 ∣ n then u (n / 2) else 0)) :
    ∀ n, 1 ≤ n → (u n = 1 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k) := by
  intro n
  refine Nat.strong_induction_on n (fun n ih => ?_)
  intro hn
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have h2 : 2 ∣ m + m := ⟨m, by ring⟩
    have h3 : (m + m) / 2 = m := by omega
    rw [hu (m + m), if_pos h2, h3]
    rcases le_or_gt m 1 with hm1 | hm1
    · have hm' : m = 1 := by omega
      subst hm'
      have hu1 : u 1 = 0 := by
        rw [hu 1, if_neg (show ¬ (1 : ℕ) = 2 by omega), if_neg (show ¬ (2 : ℕ) ∣ 1 by omega),
          add_zero]
      rw [if_pos (show (1 : ℕ) + 1 = 2 by norm_num), hu1, add_zero]
      exact ⟨fun _ => ⟨1, le_refl 1, by norm_num⟩, fun _ => rfl⟩
    · rw [if_neg (show ¬ (m + m = 2) by omega), zero_add, ih m (by omega) hm]
      constructor
      · rintro ⟨k, hk, hke⟩
        exact ⟨k + 1, by omega, by rw [pow_succ, ← hke]; ring⟩
      · rintro ⟨k, hk, hke⟩
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ] at hke
        generalize ht : 2 ^ j = t at hke
        have hmt : m = t := by omega
        refine ⟨j, ?_, by rw [hmt, ← ht]⟩
        rcases Nat.eq_zero_or_pos j with hj | hj
        · subst hj
          rw [pow_zero] at ht
          omega
        · exact hj
  · have hnd : ¬ 2 ∣ 2 * m + 1 := by omega
    rw [hu (2 * m + 1), if_neg (show ¬ (2 * m + 1 = 2) by omega), if_neg hnd, add_zero]
    constructor
    · intro h
      exact absurd h (by decide)
    · rintro ⟨k, hk, hke⟩
      have hd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := hd
      rw [ht] at hke
      omega

theorem odd_iff_zmod (z : ℤ) : Odd z ↔ ((z : ℤ) : ZMod 2) = 1 := by
  have key : ∀ x : ZMod 2, x = 1 ↔ x ≠ 0 := by decide
  rw [key, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.not_even_iff_odd, even_iff_two_dvd]
  norm_num

end OMA.A144637Proof

open PowerSeries OMA.A144637Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a144637_integrality_parity.main := by
  refine ⟨⟨rescale (1 / 6 : ℚ) (C (18 : ℚ) * Yq), ?_⟩, ?_⟩
  · unfold OMA.S_oeis_a144637_integrality_parity.IsEgf
    refine ⟨?_, transport _ hB0⟩
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, Yq_const]
  · intro A hA n hn
    obtain ⟨hA1, hA2⟩ := hA
    have hR0 : constantCoeff (rescale (6 : ℚ) A) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply, hA1]
    have hEq := uniq _ _ hR0 Yq_const (back A hA2) hB0
    have h1 := congrArg (coeff n) hEq
    rw [coeff_rescale, coeff_C_mul, Yq, coeff_map, coeff_mk, eq_intCast] at h1
    refine ⟨c n, ?_, ?_⟩
    · rw [h1]
      ring
    · rw [odd_iff_zmod]
      exact parity_pattern (fun m => ((c m : ℤ) : ZMod 2)) u_rec n hn
