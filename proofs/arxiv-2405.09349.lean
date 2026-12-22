import OMAStatements.S_arxiv_2405_09349

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09349.main := by
  intro m r a b hm hr
  have he2 : (OMA.S_arxiv_2405_09349.energy m r) ^ 2 = (r : ℂ) ^ 2 + (m : ℂ) ^ 2 := by
    unfold OMA.S_arxiv_2405_09349.energy
    exact_mod_cast (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r ^ 2 + m ^ 2))
  have hne : OMA.S_arxiv_2405_09349.energy m r ≠ 0 := by
    intro h
    have h3 : (r : ℂ) ^ 2 + (m : ℂ) ^ 2 = 0 := by rw [← he2, h, zero_pow two_ne_zero]
    have h4 : r ^ 2 + m ^ 2 = 0 := by exact_mod_cast h3
    have h5 : 0 < r ^ 2 + m ^ 2 := by positivity
    linarith
  have hs : ((OMA.S_arxiv_2405_09349.energy m r)⁻¹) ^ 2 * ((r : ℂ) ^ 2 + (m : ℂ) ^ 2) = 1 := by
    rw [← he2, ← mul_pow, inv_mul_cancel₀ hne, one_pow]
  show (1 / 2 : ℂ) • ((1 + (OMA.S_arxiv_2405_09349.energy m r)⁻¹ • OMA.S_arxiv_2405_09349.symbol m r) *
      OMA.S_arxiv_2405_09349.weights a b *
      (1 + (OMA.S_arxiv_2405_09349.energy m r)⁻¹ • OMA.S_arxiv_2405_09349.symbol m r)) +
    (1 / 2 : ℂ) • ((1 - (OMA.S_arxiv_2405_09349.energy m r)⁻¹ • OMA.S_arxiv_2405_09349.symbol m r) *
      OMA.S_arxiv_2405_09349.weights a b *
      (1 - (OMA.S_arxiv_2405_09349.energy m r)⁻¹ • OMA.S_arxiv_2405_09349.symbol m r)) =
    ((a : ℂ) + b) • (1 : OMA.S_arxiv_2405_09349.Block) +
      ((m : ℂ) / (OMA.S_arxiv_2405_09349.energy m r) ^ 2 * ((a : ℂ) - b)) •
        ((m : ℂ) • (Matrix.kroneckerMap (· * ·) OMA.S_arxiv_2405_09349.sigma3 (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          (r : ℂ) • (Matrix.kroneckerMap (· * ·) OMA.S_arxiv_2405_09349.sigma1 OMA.S_arxiv_2405_09349.sigma3))
  rw [show (m : ℂ) / (OMA.S_arxiv_2405_09349.energy m r) ^ 2 =
      (m : ℂ) * ((OMA.S_arxiv_2405_09349.energy m r)⁻¹) ^ 2 by rw [div_eq_mul_inv, inv_pow]]
  generalize (OMA.S_arxiv_2405_09349.energy m r)⁻¹ = s at hs ⊢
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
      OMA.S_arxiv_2405_09349.sigma1, OMA.S_arxiv_2405_09349.sigma3,
      OMA.S_arxiv_2405_09349.weights, OMA.S_arxiv_2405_09349.symbol, Matrix.one_apply] <;>
    first
      | ring1
      | linear_combination (b : ℂ) * hs
      | linear_combination (a : ℂ) * hs
      | linear_combination (-(b : ℂ)) * hs
      | linear_combination (-(a : ℂ)) * hs
