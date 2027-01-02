import OMAReductions.R_oeis_a230668_R2_H1_R1_H2_R1

/-!
By direct computation, no odd `m` with `300 < m ≤ 600` has all five of `m, m+2, ..., m+8`
prime or base-2 Fermat pseudoprimes, so the implication holds on this range.
-/

theorem OMA.solution : OMA.R_oeis_a230668_R2_H1_R1_H2_R1.H1 := by
  have key : ∀ m < 601, 300 < m → m % 2 = 1 →
      ¬ (∀ i < 5, (m + 2 * i).Prime ∨ (1 < m + 2 * i ∧ 2 ^ (m + 2 * i - 1) % (m + 2 * i) = 1)) := by
    decide +kernel
  unfold OMA.R_oeis_a230668_R2_H1_R1_H2_R1.H1
  intro m h1 h2 h3 _ hG
  exact absurd hG (key m (by omega) h1 (Nat.odd_iff.mp h3))
