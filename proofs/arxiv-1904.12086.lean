import OMAStatements.S_arxiv_1904_12086

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_12086.main := by
  intro p q θ ρ lam hp hp1 hρ hlam hdecay f
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = q / 2 * ρ ^ θ - 2 * lam := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; linarith
  have hap : 0 < a * p := mul_pos ha hp
  let G : ℝ → ℝ := fun y => -(1 / (a * p)) * Real.exp (-a * y ^ p)
  have hGc : Continuous G :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_rpow_const hp.le)))
  have hG : ∀ t : ℝ, 0 < t → HasDerivAt G (f t) t := by
    intro t ht
    have h1 := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht.ne')
    have h2 := ((h1.const_mul (-a)).exp).const_mul (-(1 / (a * p)))
    have key : f t = -(1 / (a * p)) * (Real.exp (-a * t ^ p) * (-a * (p * t ^ (p - 1)))) := by
      show t ^ (p - 1) * Real.exp (2 * lam * t ^ p - q / 2 * ρ ^ θ * t ^ p) = _
      have e1 : 2 * lam * t ^ p - q / 2 * ρ ^ θ * t ^ p = -a * t ^ p := by
        rw [ha_def]
        ring
      have e2 : -(1 / (a * p)) * (Real.exp (-a * t ^ p) * (-a * (p * t ^ (p - 1)))) =
          (a * p) / (a * p) * (t ^ (p - 1) * Real.exp (-a * t ^ p)) := by
        ring
      rw [e1, e2, div_self hap.ne', one_mul]
    rw [key]
    exact h2
  have hfnn : ∀ t : ℝ, 0 < t → 0 ≤ f t := by
    intro t ht
    show 0 ≤ t ^ (p - 1) * Real.exp (2 * lam * t ^ p - q / 2 * ρ ^ θ * t ^ p)
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  refine ⟨1 / (a * p), by positivity, fun T hT => ?_⟩
  have hint : IntervalIntegrable f volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hGc.continuousOn
      (fun x hx => hG x hx.1) (fun x hx => hfnn x hx.1)
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hGc.continuousOn
    (fun x hx => hG x hx.1) hint]
  show -(1 / (a * p)) * Real.exp (-a * T ^ p) - -(1 / (a * p)) * Real.exp (-a * (0 : ℝ) ^ p) ≤
    1 / (a * p)
  rw [Real.zero_rpow hp.ne', mul_zero, Real.exp_zero, mul_one]
  have h3 : 0 < 1 / (a * p) * Real.exp (-a * T ^ p) := mul_pos (by positivity) (Real.exp_pos _)
  linarith
