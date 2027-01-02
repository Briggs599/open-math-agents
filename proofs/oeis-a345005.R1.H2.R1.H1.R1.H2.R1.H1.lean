import OMAReductions.R_oeis_a345005_R1_H2_R1_H1_R1_H2_R1

/-!
Only `k = 585 = 3^2 * 5 * 13` meets the hypotheses in this range, and `sigma 585 = 1092 ≠ 1170`.
In fact no `k` with `345 < k ≤ 690` and `k % 36 = 9` is perfect, which is checked directly.
-/

theorem OMA.solution : OMA.R_oeis_a345005_R1_H2_R1_H1_R1_H2_R1.H1 := by
  have key : ∀ k < 691, 345 < k → k % 36 = 9 → ∑ d ∈ Nat.divisors k, d ≠ 2 * k := by
    decide +kernel
  unfold OMA.R_oeis_a345005_R1_H2_R1_H1_R1_H2_R1.H1
  intro k h1 h2 h3 _ _ _ _ _ _ _
  rw [ArithmeticFunction.sigma_one_apply]
  exact key k (by omega) h1 h3
