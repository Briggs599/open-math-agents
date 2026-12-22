import OMAStatements.S_arxiv_1909_08885

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08885.main := by
  intro n A B hn hA hB Φ hd1 hd2 hd3 hd4 t r ht hr
  have hD : 0 ≤ ((n : ℝ) - 2) ^ 2 + 4 * B := by linarith
  have hsq := Real.sq_sqrt hD
  have hρ : OMA.S_arxiv_1909_08885.rho n B ^ 2 + ((n : ℝ) - 2) * OMA.S_arxiv_1909_08885.rho n B = B := by
    unfold OMA.S_arxiv_1909_08885.rho
    linear_combination (1 / 4 : ℝ) * hsq
  set ρ := OMA.S_arxiv_1909_08885.rho n B with hρdef
  have hF1 : ∀ s : ℝ, 0 < s → HasDerivAt (fun u => u ^ ρ * Φ t u)
      (ρ * s ^ (ρ - 1) * Φ t s + s ^ ρ * deriv (Φ t) s) s := fun s hs =>
    (Real.hasDerivAt_rpow_const (p := ρ) (Or.inl hs.ne')).mul (hd3 t s ht hs).hasDerivAt
  have hev : deriv (fun u => u ^ ρ * Φ t u) =ᶠ[nhds r]
      fun s => ρ * s ^ (ρ - 1) * Φ t s + s ^ ρ * deriv (Φ t) s := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact (hF1 s hs).deriv
  have hG := (((Real.hasDerivAt_rpow_const (p := ρ - 1) (Or.inl hr.ne')).const_mul ρ).mul
      (hd3 t r ht hr).hasDerivAt).add
    ((Real.hasDerivAt_rpow_const (p := ρ) (Or.inl hr.ne')).mul (hd4 t r ht hr).hasDerivAt)
  have hX2 : deriv (fun s => deriv (fun u => u ^ ρ * Φ t u) s) r =
      ρ * ((ρ - 1) * r ^ (ρ - 1 - 1)) * Φ t r + ρ * r ^ (ρ - 1) * deriv (Φ t) r +
        (ρ * r ^ (ρ - 1) * deriv (Φ t) r + r ^ ρ * deriv (deriv (Φ t)) r) :=
    hev.deriv_eq.trans hG.deriv
  have hX1 : deriv (fun u => u ^ ρ * Φ t u) r =
      ρ * r ^ (ρ - 1) * Φ t r + r ^ ρ * deriv (Φ t) r := (hF1 r hr).deriv
  have hkey : OMA.S_arxiv_1909_08885.radialAdjoint A B n (fun s u => u ^ ρ * Φ s u) t r =
      r ^ ρ * OMA.S_arxiv_1909_08885.radialAdjoint A 0 ((n : ℝ) + 2 * ρ) Φ t r := by
    simp only [OMA.S_arxiv_1909_08885.radialAdjoint, deriv_const_mul_field]
    rw [hX2, hX1, Real.rpow_sub_one hr.ne' (ρ - 1), Real.rpow_sub_one hr.ne' ρ]
    linear_combination (-(r ^ ρ * Φ t r / r ^ 2)) * hρ
  rw [hkey]
  have hpos : r ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hr ρ).ne'
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 hpos
    · exact h1
  · intro h
    rw [h, mul_zero]
