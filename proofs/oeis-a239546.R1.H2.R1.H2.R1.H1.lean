import OMAReductions.R_oeis_a239546_R1_H2_R1_H2_R1

/-!
By direct computation no odd `m` with `300 < m ≤ 600` has divisor sum `2 * m`
(there is no odd perfect number in this range), so the step holds on this finite range.
-/

theorem OMA.solution : OMA.R_oeis_a239546_R1_H2_R1_H2_R1.H1 := by
  have key : ∀ m < 601, 300 < m → m % 2 = 1 → (Nat.divisors m).sum id ≠ 2 * m := by
    decide +kernel
  unfold OMA.R_oeis_a239546_R1_H2_R1_H2_R1.H1
  intro m h1 h2 hp ho
  unfold OMA.S_oeis_a239546.IsPerfect at hp
  exact absurd hp.2 (key m (by omega) h1 (Nat.odd_iff.mp ho))
