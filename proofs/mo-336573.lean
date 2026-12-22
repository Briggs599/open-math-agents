import OMAStatements.S_mo_336573

open Polynomial in
theorem OMA.d267_topQuotient_one :
    OMA.S_mo_336573.topQuotient 1 1 = OMA.S_mo_336573.k + OMA.S_mo_336573.h := by
  simp [OMA.S_mo_336573.topQuotient, Finset.sum_range_succ] <;> ring

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336573.main) := by
  intro H
  obtain ⟨a, b, hab⟩ := H 1 1 one_pos one_pos 1
  rw [OMA.d267_topQuotient_one] at hab
  have hab' : OMA.S_mo_336573.h = OMA.S_mo_336573.h ^ 2 * a + OMA.S_mo_336573.k ^ 2 * b := by
    have e := hab
    norm_num at e
    linear_combination e
  have e := congrArg (Polynomial.eval (0 : Polynomial ℤ)) hab'
  simp only [OMA.S_mo_336573.h, OMA.S_mo_336573.k, eval_add, eval_mul, eval_pow, eval_C,
    eval_X] at e
  have hz : (X : Polynomial ℤ) * (1 - X * Polynomial.eval 0 a) = 0 := by
    linear_combination e
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact X_ne_zero h0
  · have h2 := congrArg (Polynomial.eval (0 : ℤ)) h1
    simp at h2
