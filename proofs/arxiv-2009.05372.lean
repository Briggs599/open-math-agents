import OMAStatements.S_arxiv_2009_05372

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_05372.main := by
  intro n k μ hn hk0 hk1 hμ
  have hw : 0 < 1 - k := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm : 0 < (1 - k) * (n : ℝ) := mul_pos hw (by linarith)
  have hden : 0 < (n : ℝ) * (1 - k) + 2 := by nlinarith
  have hT : ((1 - k) ^ 2 * (n : ℝ) ^ 2 + (1 - k) * (1 + 2 * k) * n + 2) /
      ((n : ℝ) * (1 - k) + 2) < μ ↔
      ((1 - k) ^ 2 * (n : ℝ) ^ 2 + (1 - k) * (1 + 2 * k) * n + 2) <
        μ * ((n : ℝ) * (1 - k) + 2) := div_lt_iff₀ hden
  unfold OMA.S_arxiv_2009_05372.shiftedStrauss
  dsimp only
  split_ifs with ha
  · rw [WithTop.coe_lt_coe]
    set a := ((1 - k) * (n : ℝ) + μ - 1) / (2 * (1 - k)) with ha_def
    set b := ((1 - k) * (n : ℝ) + μ + 1 + 2 * k) / (2 * (1 - k)) with hb_def
    set c := 1 + 2 / ((1 - k) * (n : ℝ)) with hc_def
    have h2m : 0 < 2 / ((1 - k) * (n : ℝ)) := div_pos two_pos hm
    have hc : 0 < c := by rw [hc_def]; linarith
    have hc1 : 0 < c ^ 2 - c := by
      have e : c ^ 2 - c = c * (2 / ((1 - k) * (n : ℝ))) := by rw [hc_def]; ring
      rw [e]
      exact mul_pos hc h2m
    have hq : a * c ^ 2 - b * c - 1 =
        (μ - ((1 - k) ^ 2 * (n : ℝ) ^ 2 + (1 - k) * (1 + 2 * k) * n + 2) /
          ((n : ℝ) * (1 - k) + 2)) * ((c ^ 2 - c) / (2 * (1 - k))) := by
      rw [ha_def, hb_def, hc_def]
      field_simp [hw.ne', hn0, hden.ne']
      ring
    have hD : (2 * a * c - b) ^ 2 - (b ^ 2 + 4 * a) = 4 * a * (a * c ^ 2 - b * c - 1) := by
      ring
    have hpos2 : 0 < (c ^ 2 - c) / (2 * (1 - k)) := div_pos hc1 (by linarith)
    have hs := Real.sqrt_nonneg (b ^ 2 + 4 * a)
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * a)]
    constructor
    · intro h
      have hx : 0 < 2 * a * c - b := by linarith
      have h2 : Real.sqrt (b ^ 2 + 4 * a) < 2 * a * c - b := by linarith
      rw [Real.sqrt_lt' hx] at h2
      have hq0 : 0 < a * (a * c ^ 2 - b * c - 1) := by nlinarith
      have hq1 : 0 < a * c ^ 2 - b * c - 1 := by
        by_contra hc0
        push_neg at hc0
        nlinarith
      rw [hq] at hq1
      by_contra hc0
      push_neg at hc0
      nlinarith
    · intro hTμ
      have hq1 : 0 < a * c ^ 2 - b * c - 1 := by
        rw [hq]
        exact mul_pos (by linarith) hpos2
      have hac : 0 < a * c ^ 2 := mul_pos ha (pow_pos hc 2)
      have hx : 0 < 2 * a * c - b := by
        by_contra hc0
        push_neg at hc0
        nlinarith
      have h2 : b ^ 2 + 4 * a < (2 * a * c - b) ^ 2 := by nlinarith
      have h3 : Real.sqrt (b ^ 2 + 4 * a) < 2 * a * c - b := (Real.sqrt_lt' hx).2 h2
      linarith
  · constructor
    · intro h
      exact absurd h not_top_lt
    · intro h
      exfalso
      have hA : (1 - k) * (n : ℝ) + μ - 1 ≤ 0 := by
        by_contra hc
        push_neg at hc
        exact ha (div_pos hc (by linarith))
      have h' := hT.1 h
      nlinarith [sq_nonneg ((1 - k) * (n : ℝ)), mul_nonneg hk0 hm.le,
        mul_le_mul_of_nonneg_right (show μ ≤ 1 - (1 - k) * n by linarith) hden.le]
