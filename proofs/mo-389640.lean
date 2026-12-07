import OMAStatements.S_mo_389640

theorem OMA.solution : type_of% @OMA.S_mo_389640.main := by
  intro p p'
  have hdl : ((Int.gcd p p' : ℕ) : ℤ) ∣ p := Int.gcd_dvd_left ..
  have hdr : ((Int.gcd p p' : ℕ) : ℤ) ∣ p' := Int.gcd_dvd_right ..
  have hb : ((Int.gcd p p' : ℕ) : ℤ) = p * Int.gcdA p p' + p' * Int.gcdB p p' :=
    Int.gcd_eq_gcd_ab p p'
  obtain ⟨u, hu⟩ := hdl
  obtain ⟨v, hv⟩ := hdr
  generalize ((Int.gcd p p' : ℕ) : ℤ) = g at hu hv hb ⊢
  generalize Int.gcdA p p' = a at hb
  generalize Int.gcdB p p' = b at hb
  by_cases h0 : g = 0
  · subst h0
    have hp : p = 0 := by rw [hu, zero_mul]
    have hp' : p' = 0 := by rw [hv, zero_mul]
    refine ⟨1, ?_⟩
    subst hp hp'
    ext i; fin_cases i <;> simp
  · have hdet : a * u + b * v = 1 := by
      have h1 : g * (a * u + b * v) = g * 1 := by
        linear_combination (-1 : ℤ) * hb - a * hu - b * hv
      exact mul_left_cancel₀ h0 h1
    refine ⟨⟨!![a, b; -v, u], ?_⟩, ?_⟩
    · rw [Matrix.det_fin_two_of]; linear_combination hdet
    · ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        first
          | linear_combination -hb
          | linear_combination hb
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        first
          | linear_combination (-v) * hu + u * hv
          | linear_combination v * hu - u * hv
          | (rw [hu, hv]; ring)
