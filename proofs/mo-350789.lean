import OMAStatements.S_mo_350789

theorem OMA.solution : type_of% @OMA.S_mo_350789.main := by
  intro Γ _ k hk F _ _ f R hR r
  have key : ∀ n : ℕ, OMA.S_mo_350789.moment f (k / 2) R n =
      (2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) •
        iteratedDeriv n (ModularForm.Λ hk f) (k / 2) := by
    intro n
    unfold OMA.S_mo_350789.moment
    rw [← CuspForm.Λ_eq_mellin hk f]
    exact (CuspForm.differentiable_Λ hk f).differentiableOn.circleIntegral_one_div_sub_center_pow_smul
      hR n
  have hc : ∀ n : ℕ, (2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) ≠ 0 := by
    intro n
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero) (by exact_mod_cast Nat.factorial_ne_zero n)
  constructor
  · intro h n hn
    rw [key, h n hn, smul_zero]
  · intro h n hn
    have h1 := h n hn
    rw [key] at h1
    exact (smul_eq_zero.1 h1).resolve_left (hc n)
