import OMAStatements.S_mo_362117

theorem OMA.solution : type_of% @OMA.S_mo_362117.main := by
  have hcov : ∀ w : ℂ, OMA.S_mo_362117.cover w = w ^ 2 := fun w => rfl
  have dcover : ∀ w : ℂ, deriv OMA.S_mo_362117.cover w = 2 * w := by
    intro w
    have h : OMA.S_mo_362117.cover = fun x : ℂ => x ^ 2 := rfl
    rw [h, (hasDerivAt_pow 2 w).deriv]
    norm_num
  have hbranch : ∀ z : ℂ, OMA.S_mo_362117.branch z ↔ z = 0 := by
    intro z
    constructor
    · rintro ⟨w, hw, hd⟩
      rw [dcover] at hd
      have hw0 : w = 0 := by
        rcases mul_eq_zero.1 hd with h | h
        · norm_num at h
        · exact h
      rw [← hw, hcov, hw0]
      norm_num
    · intro hz
      exact ⟨0, by rw [hcov, hz]; norm_num, by rw [dcover]; norm_num⟩
  refine ⟨?_, hbranch, ?_, ?_⟩
  · intro w t
    rw [hcov, hcov]
    exact sq_eq_sq_iff_eq_or_eq_neg
  · intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      unfold OMA.S_mo_362117.gen
      exact mul_div_cancel_left₀ w hw
    · intro w
      unfold OMA.S_mo_362117.gen OMA.S_mo_362117.constantTerm
      rw [hcov]
      ring
    · intro A B h
      have hsq : ∀ w : ℂ,
          A.eval (w ^ 2) * (r.eval (w ^ 2) * w) + B.eval (w ^ 2) = 0 := by
        intro w
        have h0 := h w
        unfold OMA.S_mo_362117.gen at h0
        rw [hcov] at h0
        exact h0
      have hB : ∀ w : ℂ, B.eval (w ^ 2) = 0 := by
        intro w
        have h1 := hsq w
        have h2 := hsq (-w)
        rw [neg_sq] at h2
        linear_combination (h1 + h2) / 2
      have hB0 : B = 0 := by
        apply Polynomial.funext
        intro z
        obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
        rw [← hw, hB w, Polynomial.eval_zero]
      have hAr : A * r = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℂ)).infinite_compl
        intro z hz
        have hz0 : z ≠ 0 := hz
        obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
        have hw0 : w ≠ 0 := by
          rintro rfl
          apply hz0
          rw [← hw]
          norm_num
        have e := hsq w
        rw [hB w, add_zero, hw] at e
        show Polynomial.IsRoot (A * r) z
        rw [Polynomial.IsRoot, Polynomial.eval_mul]
        have e2 : (A.eval z * r.eval z) * w = 0 := by
          rw [← e]
          ring
        rcases mul_eq_zero.1 e2 with h3 | h3
        · exact h3
        · exact absurd h3 hw0
      refine ⟨?_, hB0⟩
      rcases mul_eq_zero.1 hAr with h3 | h3
      · exact h3
      · exact absurd h3 hr
    · intro z
      unfold OMA.S_mo_362117.disc OMA.S_mo_362117.constantTerm
      rw [hbranch]
      constructor
      · intro h
        have h' : 4 * (z * r.eval z ^ 2) = 0 := by linear_combination h
        rcases mul_eq_zero.1 h' with h4 | h4
        · norm_num at h4
        · rcases mul_eq_zero.1 h4 with h5 | h5
          · exact Or.inl h5
          · exact Or.inr (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h5)
      · rintro (h | h)
        · rw [h]
          ring
        · rw [h]
          ring
  · refine ⟨?_, ?_, ?_⟩
    · simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ)
    · simp [OMA.S_mo_362117.disc, OMA.S_mo_362117.constantTerm]
    · rw [hbranch]
      exact one_ne_zero
