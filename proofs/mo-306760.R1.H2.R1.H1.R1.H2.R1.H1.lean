import OMAReductions.R_mo_306760_R1_H2_R1_H1_R1_H2_R1

/-!
By direct computation no `n` with `300 < n ≤ 600` has nonunitary divisor sum equal to `n`
(the solutions below 3000 are 24, 112 and 1984), so the implication holds vacuously on this range.
-/

theorem OMA.solution : OMA.R_mo_306760_R1_H2_R1_H1_R1_H2_R1.H1 := by
  have key : ∀ n < 601, 300 < n → OMA.S_mo_306760.nonunitaryDivisorSum n ≠ n := by
    decide +kernel
  unfold OMA.R_mo_306760_R1_H2_R1_H1_R1_H2_R1.H1
  intro n h1 h2 _ _ _ hs
  exact absurd hs (key n (by omega) h1)
