import OMAReductions.R_oeis_a072124_R1_H2_R1_H1_R1

/-!
With `u = y + z`, the difference of the two sides is
`(y - z)^2 + (N - x) * (2*u - x - 3*N)`, and both factors of the second term are
nonnegative because `x ≤ N` and `3*N < x + u`.
-/

theorem OMA.solution : OMA.R_oeis_a072124_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a072124_R1_H2_R1_H1_R1.H2
  intro x y z N h1 h2
  have h1' : (3 * N : ℤ) < x + y + z := by exact_mod_cast h1
  have h2' : (x : ℤ) ≤ N := by exact_mod_cast h2
  have hf : (0 : ℤ) ≤ 2 * ((y : ℤ) + z) - x - 3 * N := by linarith
  have key : ((x : ℤ) + y + z) ^ 2 + 3 * (N : ℤ) ^ 2 ≤
      2 * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2) + 2 * (N : ℤ) * ((x : ℤ) + y + z) := by
    nlinarith [sq_nonneg ((y : ℤ) - z), mul_nonneg (sub_nonneg.2 h2') hf]
  exact_mod_cast key
