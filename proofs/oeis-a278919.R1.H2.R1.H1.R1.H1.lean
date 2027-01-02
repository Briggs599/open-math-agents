import OMAReductions.R_oeis_a278919_R1_H2_R1_H1_R1
import Mathlib

/-!
Step H1 of reduction oeis-a278919.R1.H2.R1.H1.R1: if sigma n is odd then n = 2^e u^2 with u odd.
Induction over prime powers and coprime products: sigma(p^k) for odd p has the parity of k + 1,
and sigma is multiplicative.
-/

namespace RED1A278919

theorem main : ∀ n : ℕ, Odd (ArithmeticFunction.sigma 1 n) →
    ∃ e u : ℕ, Odd u ∧ n = 2 ^ e * u ^ 2 := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
  · intro p k hp hk hodd
    by_cases p2 : p = 2
    · subst p2
      exact ⟨k, 1, odd_one, by ring⟩
    · have hpo : Odd p := hp.eq_two_or_odd'.resolve_left p2
      have hpm : p % 2 = 1 := Nat.odd_iff.mp hpo
      have par : ∀ m : ℕ, (∑ j ∈ Finset.range m, p ^ j) % 2 = m % 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hpm, one_pow]
          omega
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hodd
      have h1 := par (k + 1)
      rw [Nat.odd_iff.mp hodd] at h1
      obtain ⟨t, ht⟩ : ∃ t, k = t + t := ⟨k / 2, by omega⟩
      exact ⟨0, p ^ t, hpo.pow, by rw [ht, pow_add]; ring⟩
  · intro h
    rw [ArithmeticFunction.map_zero] at h
    obtain ⟨m, hm⟩ := h
    omega
  · intro _
    exact ⟨0, 1, odd_one, by norm_num⟩
  · intro a b _ _ hab iha ihb hodd
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab] at hodd
    obtain ⟨ha, hb⟩ := Nat.odd_mul.mp hodd
    obtain ⟨e1, u1, hu1, rfl⟩ := iha ha
    obtain ⟨e2, u2, hu2, rfl⟩ := ihb hb
    exact ⟨e1 + e2, u1 * u2, hu1.mul hu2, by ring⟩

end RED1A278919

theorem OMA.solution : OMA.R_oeis_a278919_R1_H2_R1_H1_R1.H1 := by
  intro n hn
  have hs : OMA.S_oeis_a278919.sigma n = ArithmeticFunction.sigma 1 n :=
    (ArithmeticFunction.sigma_one_apply n).symm
  rw [hs] at hn
  exact RED1A278919.main n hn
