import OMAReductions.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a077714

/-!
`nextPrimePrefix x` is the infimum of a set of primes.  If the set is empty the infimum is
`0`; if it is nonempty the infimum belongs to it, so it is a prime and in particular not `0`.
-/

theorem OMA.solution : OMA.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1
  intro x
  have e : nextPrimePrefix x = sInf {p : ℕ | p.Prime ∧ ∃ d k : ℕ,
      1 ≤ d ∧ d ≤ 9 ∧ (Nat.digits 10 x).length ≤ k ∧ p = d * 10 ^ k + x} := rfl
  rw [e]
  set S : Set ℕ := {p : ℕ | p.Prime ∧ ∃ d k : ℕ,
      1 ≤ d ∧ d ≤ 9 ∧ (Nat.digits 10 x).length ≤ k ∧ p = d * 10 ^ k + x} with hS
  constructor
  · intro h
    rcases Set.eq_empty_or_nonempty S with h' | ⟨q, hq⟩
    · rw [h', Nat.sInf_empty] at h
      exact absurd rfl h
    · rw [hS] at hq
      simp only [Set.mem_setOf_eq] at hq
      obtain ⟨hp, d, k, h1, h9, hk, rfl⟩ := hq
      exact ⟨d, k, h1, h9, hk, hp⟩
  · rintro ⟨d, k, h1, h9, hk, hp⟩
    have hmem : d * 10 ^ k + x ∈ S := by
      rw [hS]
      simp only [Set.mem_setOf_eq]
      exact ⟨hp, d, k, h1, h9, hk, rfl⟩
    have hprime : ∀ q ∈ S, q.Prime := by
      intro q hq
      rw [hS] at hq
      simp only [Set.mem_setOf_eq] at hq
      exact hq.1
    exact (hprime _ (Nat.sInf_mem ⟨_, hmem⟩)).ne_zero
