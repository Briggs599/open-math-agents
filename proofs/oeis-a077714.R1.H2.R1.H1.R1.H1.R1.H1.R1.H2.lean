import OMAReductions.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a077714

/-!
For `x = 0` the admissible values are `d * 10 ^ k`; `2 = 2 * 10 ^ 0` is one of them and is the
least prime, so the infimum is `2`.  For `x = 2` we need `k ≥ 1` (2 has one digit), so
`d * 10 ^ k + 2` is even and larger than `2`, hence never prime: the set is empty and
`sInf ∅ = 0`.
-/

theorem OMA.solution : OMA.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2
  constructor
  · have e : nextPrimePrefix 0 = sInf {p : ℕ | p.Prime ∧ ∃ d k : ℕ,
        1 ≤ d ∧ d ≤ 9 ∧ (Nat.digits 10 0).length ≤ k ∧ p = d * 10 ^ k + 0} := rfl
    rw [e]
    set S : Set ℕ := {p : ℕ | p.Prime ∧ ∃ d k : ℕ,
        1 ≤ d ∧ d ≤ 9 ∧ (Nat.digits 10 0).length ≤ k ∧ p = d * 10 ^ k + 0} with hS
    have hmem : (2 : ℕ) ∈ S := by
      rw [hS]
      simp only [Set.mem_setOf_eq]
      exact ⟨Nat.prime_two, 2, 0, by norm_num, by norm_num, by simp, by norm_num⟩
    have hprime : ∀ q ∈ S, q.Prime := by
      intro q hq
      rw [hS] at hq
      simp only [Set.mem_setOf_eq] at hq
      exact hq.1
    exact le_antisymm (Nat.sInf_le hmem) (hprime _ (Nat.sInf_mem ⟨2, hmem⟩)).two_le
  · have e : nextPrimePrefix 2 = sInf {p : ℕ | p.Prime ∧ ∃ d k : ℕ,
        1 ≤ d ∧ d ≤ 9 ∧ (Nat.digits 10 2).length ≤ k ∧ p = d * 10 ^ k + 2} := rfl
    rw [e]
    have hempty : {p : ℕ | p.Prime ∧ ∃ d k : ℕ,
        1 ≤ d ∧ d ≤ 9 ∧ (Nat.digits 10 2).length ≤ k ∧ p = d * 10 ^ k + 2} = ∅ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp, d, k, hd1, hd9, hk, rfl⟩
      have hk1 : 1 ≤ k := by
        first
          | (rw [Nat.digits_of_lt 10 2 (by norm_num) (by norm_num)] at hk; simpa using hk)
          | (norm_num at hk; omega)
          | (simp at hk; omega)
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h2 : 2 ∣ d * 10 ^ (k' + 1) + 2 := ⟨d * 5 * 10 ^ k' + 1, by ring⟩
      rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h
      · omega
      · have hpos : 0 < d * 10 ^ (k' + 1) := Nat.mul_pos (by omega) (by positivity)
        omega
    rw [hempty, Nat.sInf_empty]
