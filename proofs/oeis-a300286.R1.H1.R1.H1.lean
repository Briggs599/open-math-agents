import OMAReductions.R_oeis_a300286_R1_H1_R1

/-!
For `x ≥ 100`: an even `x` halves, and `2 * (x / 2) ≤ x`; an odd prime goes to `2x + 1` with
`100 (2x + 1) ≤ 201 x` and `2^100 * 201^100 ≤ 2^201 * 100^100`; an odd composite goes to
`3x + 1` with `100 (3x + 1) ≤ 301 x` and `2^100 * 301^100 ≤ 2^259 * 100^100`.
-/

theorem OMA.solution : OMA.R_oeis_a300286_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a300286_R1_H1_R1.H1
  intro x hx
  by_cases he : x % 2 = 0
  · simp only [OMA.S_oeis_a300286.step, he, ↓reduceIte]
    calc 2 ^ 100 * (x / 2) ^ 100 = (2 * (x / 2)) ^ 100 := (mul_pow _ _ _).symm
      _ ≤ x ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ = 2 ^ 0 * x ^ 100 := by rw [pow_zero, one_mul]
  · by_cases hp : x.Prime
    · simp only [OMA.S_oeis_a300286.step, he, hp, ↓reduceIte]
      have h2 : (100 * (2 * x + 1)) ^ 100 ≤ (201 * x) ^ 100 :=
        Nat.pow_le_pow_left (by omega) 100
      rw [mul_pow, mul_pow] at h2
      have h3 : 2 ^ 100 * 201 ^ 100 ≤ 2 ^ 201 * 100 ^ 100 := by decide +kernel
      generalize (2 * x + 1) ^ 100 = A at h2 ⊢
      generalize x ^ 100 = X at h2 ⊢
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 100 ^ 100 by positivity)
      calc 100 ^ 100 * (2 ^ 100 * A)
          = 2 ^ 100 * (100 ^ 100 * A) := Nat.mul_left_comm _ _ _
        _ ≤ 2 ^ 100 * (201 ^ 100 * X) := mul_le_mul_of_nonneg_left h2 (Nat.zero_le _)
        _ = (2 ^ 100 * 201 ^ 100) * X := (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 ^ 201 * 100 ^ 100) * X := mul_le_mul_of_nonneg_right h3 (Nat.zero_le _)
        _ = 100 ^ 100 * (2 ^ 201 * X) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
    · simp only [OMA.S_oeis_a300286.step, he, hp, ↓reduceIte]
      have h2 : (100 * (3 * x + 1)) ^ 100 ≤ (301 * x) ^ 100 :=
        Nat.pow_le_pow_left (by omega) 100
      rw [mul_pow, mul_pow] at h2
      have h3 : 2 ^ 100 * 301 ^ 100 ≤ 2 ^ 259 * 100 ^ 100 := by decide +kernel
      generalize (3 * x + 1) ^ 100 = A at h2 ⊢
      generalize x ^ 100 = X at h2 ⊢
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 100 ^ 100 by positivity)
      calc 100 ^ 100 * (2 ^ 100 * A)
          = 2 ^ 100 * (100 ^ 100 * A) := Nat.mul_left_comm _ _ _
        _ ≤ 2 ^ 100 * (301 ^ 100 * X) := mul_le_mul_of_nonneg_left h2 (Nat.zero_le _)
        _ = (2 ^ 100 * 301 ^ 100) * X := (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 ^ 259 * 100 ^ 100) * X := mul_le_mul_of_nonneg_right h3 (Nat.zero_le _)
        _ = 100 ^ 100 * (2 ^ 259 * X) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
