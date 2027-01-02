import OMAStatements.S_mo_144285_c2
import Mathlib

/-! With `D(t) = (1 - p t)(1 - p² t)` the model denominator is `D(t)` times the generic one, so the
quotient is `1 / D(t)`. For the reflected point `r = 1 / (p³ t)` the cross-multiplied identity
`t D(r) = r D(t)` follows from `p³ t r = 1`. -/

namespace RR1A

open OMA.S_mo_144285_c2

theorem model_eq (p : ℕ) (t : ℚ) :
    modelDenominator p t = ((1 - p * t) * (1 - (p : ℚ) ^ 2 * t)) * goodDenominator p t := by
  simp only [modelDenominator, goodDenominator, eulerDenominator, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

theorem quot_eq (p : ℕ) (t : ℚ) (h : modelDenominator p t ≠ 0) :
    (1 - p * t) * (1 - (p : ℚ) ^ 2 * t) ≠ 0 ∧
      zetaQuotient p t = 1 / ((1 - p * t) * (1 - (p : ℚ) ^ 2 * t)) := by
  have h' := h
  rw [model_eq] at h'
  have hA := left_ne_zero_of_mul h'
  refine ⟨hA, ?_⟩
  unfold zetaQuotient
  rw [div_eq_div_iff h hA, model_eq]
  ring

end RR1A

theorem OMA.solution : type_of% @OMA.S_mo_144285_c2.main := by
  intro p t hp ht h1 h2
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hr : (p : ℚ) ^ 3 * t * OMA.S_mo_144285_c2.reflect p t = 1 := by
    unfold OMA.S_mo_144285_c2.reflect
    exact mul_one_div_cancel (mul_ne_zero (pow_ne_zero 3 hp0) ht.ne')
  obtain ⟨a1, e1⟩ := RR1A.quot_eq p t h1
  obtain ⟨a2, e2⟩ := RR1A.quot_eq p _ h2
  rw [e1, e2]
  rw [mul_one_div, mul_one_div, div_eq_div_iff a1 a2]
  linear_combination (OMA.S_mo_144285_c2.reflect p t - t) * hr
