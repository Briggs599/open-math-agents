import OMAStatements.S_arxiv_2310_02413

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_02413.main := by
  intro r hr s x₀ h1 h2
  have hr0 : r ≠ 0 := by omega
  have hprime : (Ideal.span {X - C x₀} : Ideal (Polynomial ℂ)).IsPrime :=
    (Ideal.span_singleton_prime (X_sub_C_ne_zero x₀)).2 (prime_X_sub_C x₀)
  have hmon : ((X : Polynomial (Polynomial ℂ)) ^ r - C s).Monic := monic_X_pow_sub_C s hr0
  have hdeg : ((X : Polynomial (Polynomial ℂ)) ^ r - C s).natDegree = r := natDegree_X_pow_sub_C
  refine IsEisensteinAt.irreducible ⟨?_, ?_, ?_⟩ hprime hmon.isPrimitive (by omega)
  · rw [hmon.leadingCoeff]
    exact fun h => hprime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  · intro n hn
    rw [hdeg] at hn
    rw [coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [if_neg hr0.symm, if_pos rfl, zero_sub]
      exact neg_mem (Ideal.mem_span_singleton.2 h1)
    · rw [if_neg (show ¬ n = r by omega), if_neg (show ¬ n = 0 by omega), sub_zero]
      exact Submodule.zero_mem _
  · rw [coeff_sub, coeff_X_pow, coeff_C, if_neg hr0.symm, if_pos rfl, zero_sub,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    exact h2 (dvd_neg.1 h)
