import OMAReductions.R_oeis_a300286_R1_H1_R1

/-!
Multiplying the step bounds gives `2^(100k) * z k ^ 100 ≤ 2^(w 0 + ... + w (k-1)) * z 0 ^ 100`
by induction on `k`. When the exponent sum is at most `100 k`, cancel `2^(100k)`; then
`z k ^ 100 ≤ z 0 ^ 100`, so `z k ≤ z 0`.
-/

theorem OMA.solution : OMA.R_oeis_a300286_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a300286_R1_H1_R1.H2
  intro z w hstep
  have key : ∀ k : ℕ,
      2 ^ (100 * k) * z k ^ 100 ≤ 2 ^ (∑ i ∈ Finset.range k, w i) * z 0 ^ 100 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc 2 ^ (100 * (k + 1)) * z (k + 1) ^ 100
          = 2 ^ (100 * k) * (2 ^ 100 * z (k + 1) ^ 100) := by ring
        _ ≤ 2 ^ (100 * k) * (2 ^ w k * z k ^ 100) := Nat.mul_le_mul_left _ (hstep k)
        _ = 2 ^ w k * (2 ^ (100 * k) * z k ^ 100) := by ring
        _ ≤ 2 ^ w k * (2 ^ (∑ i ∈ Finset.range k, w i) * z 0 ^ 100) :=
            Nat.mul_le_mul_left _ ih
        _ = 2 ^ (∑ i ∈ Finset.range (k + 1), w i) * z 0 ^ 100 := by
            rw [Finset.sum_range_succ]
            ring
  intro k hk
  have h1 := key k
  have h2 : 2 ^ (∑ i ∈ Finset.range k, w i) * z 0 ^ 100 ≤ 2 ^ (100 * k) * z 0 ^ 100 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk)
  have h3 : z k ^ 100 ≤ z 0 ^ 100 :=
    Nat.le_of_mul_le_mul_left (h1.trans h2) (by positivity)
  by_contra h
  push_neg at h
  have h4 : z 0 ^ 100 < z k ^ 100 := Nat.pow_lt_pow_left h (by norm_num)
  exact absurd h3 (not_le.mpr h4)
