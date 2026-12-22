import OMAStatements.S_arxiv_1910_12161

namespace LogDer1910
open Polynomial

theorem key (s : Multiset ℂ) (z : ℂ) (hz : ((s.map fun a => X - C a).prod).eval z ≠ 0) :
    (derivative (s.map fun a => X - C a).prod).eval z / ((s.map fun a => X - C a).prod).eval z
      = (s.map fun w => 1 / (z - w)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at hz ⊢
    rw [eval_mul] at hz
    have ha : z - a ≠ 0 := by
      have h1 := left_ne_zero_of_mul hz
      simpa using h1
    have hs : ((s.map fun a => X - C a).prod).eval z ≠ 0 := right_ne_zero_of_mul hz
    rw [derivative_mul, derivative_X_sub_C, ← ih hs]
    simp only [eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C]
    rw [div_add_div _ _ ha hs]

end LogDer1910

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_12161.main := by
  intro p z hz
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hz
  have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have hQz : ((p.roots.map fun a => X - C a).prod).eval z ≠ 0 := by
    intro h
    apply hz
    rw [← hfac, eval_mul, h, mul_zero]
  rw [← LogDer1910.key p.roots z hQz]
  conv_lhs => rw [← hfac]
  rw [derivative_C_mul, eval_mul, eval_mul, eval_C, mul_div_mul_left _ _ hc]
