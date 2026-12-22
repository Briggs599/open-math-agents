import OMAStatements.S_arxiv_2610_03384

namespace Prof2610

theorem key (lam L s : ℝ) (hlam : 0 < lam) (hL : 0 < L) :
    Real.sinh (lam * s) / Real.sinh (lam * L) ≤
      Real.exp (-lam * (L - s)) / (1 - Real.exp (-2 * (lam * L))) := by
  have hlamL : 0 < lam * L := mul_pos hlam hL
  have hsinh : 0 < Real.sinh (lam * L) := Real.sinh_pos_iff.2 hlamL
  have hUi : Real.exp (-(lam * L)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hUi0 := Real.exp_pos (-(lam * L))
  have e2 : Real.exp (-2 * (lam * L)) = Real.exp (-(lam * L)) * Real.exp (-(lam * L)) := by
    rw [← Real.exp_add]
    ring_nf
  have hD : 0 < 1 - Real.exp (-2 * (lam * L)) := by
    rw [e2]
    nlinarith
  rw [div_le_div_iff₀ hsinh hD, Real.sinh_eq, Real.sinh_eq]
  have e1 : Real.exp (-lam * (L - s)) = Real.exp (lam * s) * Real.exp (-(lam * L)) := by
    rw [← Real.exp_add]
    ring_nf
  have e3 : Real.exp (lam * L) * Real.exp (-(lam * L)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hA := Real.exp_pos (lam * s)
  have hAi := Real.exp_pos (-(lam * s))
  have h4 : Real.exp (lam * s) * Real.exp (-(lam * L)) * Real.exp (lam * L) =
      Real.exp (lam * s) := by
    rw [mul_assoc, mul_comm (Real.exp (-(lam * L))), e3, mul_one]
  have h5 : 0 ≤ Real.exp (-(lam * s)) * (1 - Real.exp (-(lam * L)) * Real.exp (-(lam * L))) :=
    mul_nonneg hAi.le (by nlinarith)
  rw [e1, e2]
  nlinarith [h4, h5]

end Prof2610

open OMA.S_arxiv_2610_03384 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03384.main := by
  intro lam l dp dq hlam hl hdp hdq
  have hlaml : 0 < lam * l := mul_pos hlam hl
  have hD : 0 < 1 - Real.exp (-2 * (lam * l)) := by
    have : Real.exp (-2 * (lam * l)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    linarith
  refine ⟨fun t _ => ?_, fun δ hδ _ t ht => ?_⟩
  · have k1 := Prof2610.key lam l (l - t) hlam hl
    have k2 := Prof2610.key lam l t hlam hl
    rw [sub_sub_cancel] at k1
    unfold profile majorant
    calc Real.sinh (lam * (l - t)) / Real.sinh (lam * l) * dp +
          Real.sinh (lam * t) / Real.sinh (lam * l) * dq
        ≤ Real.exp (-lam * t) / (1 - Real.exp (-2 * (lam * l))) * dp +
          Real.exp (-lam * (l - t)) / (1 - Real.exp (-2 * (lam * l))) * dq :=
          add_le_add (mul_le_mul_of_nonneg_right k1 hdp) (mul_le_mul_of_nonneg_right k2 hdq)
      _ = (dp * Real.exp (-lam * t) + dq * Real.exp (-lam * (l - t))) /
          (1 - Real.exp (-2 * (lam * l))) := by ring
  · unfold majorant
    rw [div_le_div_iff_of_pos_right hD]
    have h1 : Real.exp (-lam * t) ≤ Real.exp (-lam * (δ * l)) :=
      Real.exp_le_exp.2 (by nlinarith [ht.1])
    have h2 : Real.exp (-lam * (l - t)) ≤ Real.exp (-lam * (δ * l)) :=
      Real.exp_le_exp.2 (by nlinarith [ht.2])
    nlinarith [mul_le_mul_of_nonneg_left h1 hdp, mul_le_mul_of_nonneg_left h2 hdq]
