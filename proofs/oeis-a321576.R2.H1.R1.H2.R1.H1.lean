import OMAReductions.R_oeis_a321576_R2_H1_R1_H2_R1

/-!
By direct computation no `p` with `300 < p ≤ 600` has `2 ^ p - 1 ≡ 1 [MOD p * p]`
(the only primes below 4000 with `2 ^ (p - 1) ≡ 1 [MOD p ^ 2]` are 1093 and 3511),
so the step holds on this finite range.
-/

theorem OMA.solution : OMA.R_oeis_a321576_R2_H1_R1_H2_R1.H1 := by
  have key : ∀ p < 601, 300 < p → (2 ^ p - 1) % (p * p) ≠ 1 % (p * p) := by
    decide +kernel
  unfold OMA.R_oeis_a321576_R2_H1_R1_H2_R1.H1
  intro p h1 h2 _ hm
  exact absurd hm (key p (by omega) h1)
