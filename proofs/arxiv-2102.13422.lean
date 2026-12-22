import OMAStatements.S_arxiv_2102_13422

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13422.main := by
  intro a b lam μ p r cap g P R F Rx W ha hb hlam hlam1 hμ hμp hr hr6 hR0 hR hF hI hE1 hE2
  have hμ0 : 0 < μ := by linarith
  have hr0 : 0 < r := by
    have := le_max_right p 4
    linarith
  have key : a * ((3 * μ - 2) / (2 * μ)) * g + b * ((μ - 2) / (2 * μ)) * g ^ 2 +
      lam * ((r - μ) / (μ * r)) * W - 4 * cap =
      4 * (a / 2 * g + P / 2 + b / 4 * g ^ 2 - F - lam / r * W - cap) +
        1 / 2 * (R - (μ - 2) / μ * P) + (μ * F - Rx) / μ -
        (a * g + P + b * g ^ 2 - Rx - lam * W) / μ -
        (a / 2 * g + 3 / 2 * P + R / 2 + b / 2 * g ^ 2 - 3 * (F + lam / r * W)) := by
    field_simp
    ring
  have t3 : (μ * F - Rx) / μ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hμ0.le
  rw [hE1, hE2, zero_div] at key
  linarith
