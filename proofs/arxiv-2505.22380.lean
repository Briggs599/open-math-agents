import OMAStatements.S_arxiv_2505_22380

open Filter Topology OMA.S_arxiv_2505_22380 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_22380.main := by
  have hreal : ∀ d : ℕ, periodCoeff d =
      (((3 * d).factorial : ℝ) / ((d : ℝ) * (d.factorial : ℝ) ^ 3) : ℝ) := by
    intro d
    simp [periodCoeff]
  have hnorm : ∀ d : ℕ, ‖periodCoeff d‖ = ((3 * d).factorial : ℝ) / ((d : ℝ) * (d.factorial : ℝ) ^ 3) := by
    intro d
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hratio : ∀ n : ℕ, 1 ≤ n → ‖periodCoeff n.succ‖ / ‖periodCoeff n‖ =
      (3 + 1 / (n : ℝ)) * (3 + 2 / (n : ℝ)) * (3 + 3 / (n : ℝ)) / (1 + 1 / (n : ℝ)) ^ 4 := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [hnorm, hnorm]
    have e1 : 3 * n.succ = 3 * n + 2 + 1 := by omega
    rw [e1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hf : ((3 * n).factorial : ℝ) ≠ 0 := by positivity
    have hg : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ => (3 + 1 / (n : ℝ)) * (3 + 2 / (n : ℝ)) * (3 + 3 / (n : ℝ)) /
      (1 + 1 / (n : ℝ)) ^ 4) atTop (𝓝 ((3 + 0) * (3 + 2 * 0) * (3 + 3 * 0) / (1 + 0) ^ 4)) := by
    have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 (2 * 0)) :=
      (h0.const_mul 2).congr (fun n => by ring)
    have h3 : Tendsto (fun n : ℕ => 3 / (n : ℝ)) atTop (𝓝 (3 * 0)) :=
      (h0.const_mul 3).congr (fun n => by ring)
    refine ((((tendsto_const_nhds.add h0).mul (tendsto_const_nhds.add h2)).mul
      (tendsto_const_nhds.add h3)).div ((tendsto_const_nhds.add h0).pow 4) (by norm_num))
  have hlim' : Tendsto (fun n : ℕ => ‖periodCoeff n.succ‖ / ‖periodCoeff n‖) atTop
      (𝓝 ((27 : NNReal) : ℝ)) := by
    have e : ((3 : ℝ) + 0) * (3 + 2 * 0) * (3 + 3 * 0) / (1 + 0) ^ 4 = ((27 : NNReal) : ℝ) := by
      norm_num
    rw [e] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hratio n hn).symm
  rw [FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto ℂ periodCoeff (by norm_num) hlim']
  rw [one_div, ENNReal.coe_inv (by norm_num)]
  norm_num
