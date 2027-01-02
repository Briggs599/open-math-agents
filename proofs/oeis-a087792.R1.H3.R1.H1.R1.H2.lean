import OMAReductions.R_oeis_a087792_R1_H3_R1_H1_R1

/-!
Induction on `N`: multiply the identity for `N` by `4` and replace `4 · y N` by
`3 · y (N+1) + d N`; the new summand is `3 ^ N · 4 ^ 0 · d N`.
-/

theorem OMA.solution : OMA.R_oeis_a087792_R1_H3_R1_H1_R1.H2 := by
  intro y d hy N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, show N + 1 - 1 - N = 0 by omega, pow_zero, mul_one]
    have hs : (∑ k ∈ Finset.range N, (3 : ℤ) ^ k * 4 ^ (N + 1 - 1 - k) * d k) =
        4 * ∑ k ∈ Finset.range N, (3 : ℤ) ^ k * 4 ^ (N - 1 - k) * d k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [show N + 1 - 1 - k = (N - 1 - k) + 1 by omega, pow_succ]
      ring
    rw [hs]
    linear_combination 4 * ih + (3 : ℤ) ^ N * hy N
