import OMAStatements.S_arxiv_2212_10781

namespace OMA.S_arxiv_2212_10781

open LaurentPolynomial

theorem d294_eq (tail : LaurentPolynomial ℤ) :
    pairedMass tail = tail * T (-1) - tail * T (-3) := by
  unfold pairedMass
  have hab : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by
    rw [← T_add, show (1 : ℤ) + -1 = 0 by norm_num, T_zero]
  have hb3 : (T (-1) : LaurentPolynomial ℤ) ^ 3 = T (-3) := by
    rw [T_pow]
    norm_num
  linear_combination (tail * (2 * T (-1) - T 1)) * hab - tail * hb3

theorem d294_deg_le (f : LaurentPolynomial ℤ) (n : ℤ) (h : ∀ m, n < m → f.coeff m = 0) :
    f.degree ≤ n := by
  unfold LaurentPolynomial.degree
  apply Finset.max_le
  intro m hm
  rw [Finsupp.mem_support_iff] at hm
  exact WithBot.coe_le_coe.2 (not_lt.1 fun hlt => hm (h m hlt))

theorem d294_coeff_zero (f : LaurentPolynomial ℤ) (hf : f.degree ≤ 1) (m : ℤ) (hm : 1 < m) :
    f.coeff m = 0 := by
  by_contra hne
  have h1 : ((m : ℤ) : WithBot ℤ) ≤ f.coeff.support.max :=
    Finset.le_max (Finsupp.mem_support_iff.2 hne)
  have h2 : ((m : ℤ) : WithBot ℤ) ≤ ((1 : ℤ) : WithBot ℤ) := h1.trans hf
  have h3 : m ≤ 1 := WithBot.coe_le_coe.1 h2
  omega

theorem d294_key (f : LaurentPolynomial ℤ) (k m : ℤ) : (f * T k).coeff m = f.coeff (m - k) := by
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
    sub_eq_add_neg]

theorem d294_main : ∀ (tail : LaurentPolynomial ℤ) (htail : tail.degree ≤ 1),
    (pairedMass tail).degree ≤ 0 := by
  intro tail htail
  rw [d294_eq]
  apply d294_deg_le
  intro m hm
  have hs : (tail * T (-1) - tail * T (-3)).coeff m =
      (tail * T (-1)).coeff m - (tail * T (-3)).coeff m := by first | rfl | simp
  rw [hs, d294_key, d294_key, d294_coeff_zero tail htail _ (by omega),
    d294_coeff_zero tail htail _ (by omega), sub_zero]

end OMA.S_arxiv_2212_10781

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_10781.main := OMA.S_arxiv_2212_10781.d294_main
