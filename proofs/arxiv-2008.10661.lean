import OMAStatements.S_arxiv_2008_10661

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_10661.main := by
  intro u v hu' hv' hu hv
  have hq : OMA.S_arxiv_2008_10661.q =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X := (RatFunc.algebraMap_X).symm
  have hinjA := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
  have key : ∀ c : RatFunc ℚ, (c.denom).coeff 0 ≠ 0 →
      c * (1 + OMA.S_arxiv_2008_10661.q - OMA.S_arxiv_2008_10661.q * c) = 0 → c = 0 := by
    intro c hd hc
    by_contra hne
    have h1 : OMA.S_arxiv_2008_10661.q * c = 1 + OMA.S_arxiv_2008_10661.q := by
      rcases mul_eq_zero.mp hc with h | h
      · exact absurd h hne
      · linear_combination -h
    rw [hq] at h1
    have hc' := RatFunc.num_div_denom c
    have hD : algebraMap (Polynomial ℚ) (RatFunc ℚ) c.denom ≠ 0 :=
      (map_ne_zero_iff _ hinjA).mpr c.denom_ne_zero
    have h3 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X * c.num) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 + Polynomial.X) * c.denom) := by
      rw [map_mul, map_mul, map_add, map_one]
      calc algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X *
            algebraMap (Polynomial ℚ) (RatFunc ℚ) c.num
          = algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X *
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) c.num /
              algebraMap (Polynomial ℚ) (RatFunc ℚ) c.denom) *
            algebraMap (Polynomial ℚ) (RatFunc ℚ) c.denom := by
            rw [mul_assoc, div_mul_cancel₀ _ hD]
        _ = (1 + algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) *
            algebraMap (Polynomial ℚ) (RatFunc ℚ) c.denom := by rw [hc', h1]
    have h4 := hinjA h3
    have h5 : (Polynomial.X * c.num).coeff 0 = ((1 + Polynomial.X) * c.denom).coeff 0 := by
      rw [h4]
    rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
      Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_X_zero, add_zero,
      one_mul] at h5
    exact hd h5.symm
  have h1q : (1 + OMA.S_arxiv_2008_10661.q : RatFunc ℚ) ≠ 0 := by
    have hp : (1 + Polynomial.X : Polynomial ℚ) ≠ 0 := by
      intro h
      have h' := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
      simp at h'
    have : (1 + OMA.S_arxiv_2008_10661.q : RatFunc ℚ) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 + Polynomial.X) := by
      rw [map_add, map_one, hq]
    rw [this]
    exact (map_ne_zero_iff _ hinjA).mpr hp
  have c1 : ∀ φ ψ : PowerSeries (RatFunc ℚ), PowerSeries.coeff 1 (φ * ψ) =
      PowerSeries.coeff 0 φ * PowerSeries.coeff 1 ψ + PowerSeries.coeff 1 φ * PowerSeries.coeff 0 ψ := by
    intro φ ψ
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton] <;> rfl
  have c2 : ∀ φ ψ : PowerSeries (RatFunc ℚ), PowerSeries.coeff 2 (φ * ψ) =
      PowerSeries.coeff 0 φ * PowerSeries.coeff 2 ψ + (PowerSeries.coeff 1 φ * PowerSeries.coeff 1 ψ +
        PowerSeries.coeff 2 φ * PowerSeries.coeff 0 ψ) := by
    intro φ ψ
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] <;> rfl
  have hdu : (PowerSeries.constantCoeff u).denom.coeff 0 ≠ 0 := by
    have := (hu' 0).1
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
  have hdv : (PowerSeries.constantCoeff v).denom.coeff 0 ≠ 0 := by
    have := (hv' 0).1
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
  have e0u := congrArg PowerSeries.constantCoeff hu
  have e0v := congrArg PowerSeries.constantCoeff hv
  simp only [map_mul, map_sub, map_add, map_one, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X] at e0u e0v
  have hu0 : PowerSeries.constantCoeff u = 0 := key _ hdu (by linear_combination e0u)
  have hv0 : PowerSeries.constantCoeff v = 0 := key _ hdv (by linear_combination e0v)
  have e1u := congrArg (PowerSeries.coeff 1) hu
  have e2u := congrArg (PowerSeries.coeff 2) hu
  have e1v := congrArg (PowerSeries.coeff 1) hv
  have e2v := congrArg (PowerSeries.coeff 2) hv
  simp [c1, c2, PowerSeries.coeff_C, PowerSeries.coeff_one, PowerSeries.coeff_X, hu0, hv0]
    at e1u e2u e1v e2v
  refine ⟨hu0, hv0, ?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff h1q]
    first
      | linear_combination e1u
      | linear_combination -e1u
  · rw [eq_div_iff (pow_ne_zero 3 h1q)]
    first
      | linear_combination (1 + OMA.S_arxiv_2008_10661.q) ^ 2 * e2u +
          OMA.S_arxiv_2008_10661.q * (2 + PowerSeries.coeff 1 u * (1 + OMA.S_arxiv_2008_10661.q) + OMA.S_arxiv_2008_10661.q) * e1u
      | linear_combination (1 + OMA.S_arxiv_2008_10661.q) ^ 2 * e2u -
          OMA.S_arxiv_2008_10661.q * (2 + PowerSeries.coeff 1 u * (1 + OMA.S_arxiv_2008_10661.q) + OMA.S_arxiv_2008_10661.q) * e1u
      | linear_combination -(1 + OMA.S_arxiv_2008_10661.q) ^ 2 * e2u +
          OMA.S_arxiv_2008_10661.q * (2 + PowerSeries.coeff 1 u * (1 + OMA.S_arxiv_2008_10661.q) + OMA.S_arxiv_2008_10661.q) * e1u
      | linear_combination -(1 + OMA.S_arxiv_2008_10661.q) ^ 2 * e2u -
          OMA.S_arxiv_2008_10661.q * (2 + PowerSeries.coeff 1 u * (1 + OMA.S_arxiv_2008_10661.q) + OMA.S_arxiv_2008_10661.q) * e1u
  · rw [eq_div_iff h1q]
    first
      | linear_combination e1v
      | linear_combination -e1v
  · rw [eq_div_iff (pow_ne_zero 3 h1q)]
    first
      | linear_combination (1 + OMA.S_arxiv_2008_10661.q) ^ 2 * e2v +
          (1 + OMA.S_arxiv_2008_10661.q ^ 2 + OMA.S_arxiv_2008_10661.q * (PowerSeries.coeff 1 v * (1 + OMA.S_arxiv_2008_10661.q) - OMA.S_arxiv_2008_10661.q)) * e1v
      | linear_combination (1 + OMA.S_arxiv_2008_10661.q) ^ 2 * e2v -
          (1 + OMA.S_arxiv_2008_10661.q ^ 2 + OMA.S_arxiv_2008_10661.q * (PowerSeries.coeff 1 v * (1 + OMA.S_arxiv_2008_10661.q) - OMA.S_arxiv_2008_10661.q)) * e1v
      | linear_combination -(1 + OMA.S_arxiv_2008_10661.q) ^ 2 * e2v +
          (1 + OMA.S_arxiv_2008_10661.q ^ 2 + OMA.S_arxiv_2008_10661.q * (PowerSeries.coeff 1 v * (1 + OMA.S_arxiv_2008_10661.q) - OMA.S_arxiv_2008_10661.q)) * e1v
      | linear_combination -(1 + OMA.S_arxiv_2008_10661.q) ^ 2 * e2v -
          (1 + OMA.S_arxiv_2008_10661.q ^ 2 + OMA.S_arxiv_2008_10661.q * (PowerSeries.coeff 1 v * (1 + OMA.S_arxiv_2008_10661.q) - OMA.S_arxiv_2008_10661.q)) * e1v
