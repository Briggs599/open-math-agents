import OMAStatements.S_mo_313026

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_313026.main := by
  intro Ω V G B T _ μ _ _ _ _ _ _ _ _ val grad D N S _ g gh f h u uh hu huhS huh hweak hdisc
    mesh C K hmesh hC hK hdual w hwS hw lift hlift
  have horth : ∀ v ∈ S, D v = 0 → inner ℝ (grad (u - uh)) (grad v) = 0 := by
    intro v hvS hv0
    rw [grad.map_sub, inner_sub_left, hweak v hv0, hdisc v hvS hv0, sub_self]
  have h1 : ‖grad (u - uh)‖ ≤ ‖grad (u - w)‖ := by
    have hd : uh - w ∈ S := S.sub_mem huhS hwS
    have hD : D (uh - w) = 0 := by rw [D.map_sub, huh, hw, sub_self]
    have ho := horth _ hd hD
    have hsplit : grad (u - w) = grad (u - uh) + grad (uh - w) := by
      rw [← grad.map_add, sub_add_sub_cancel]
    have hsq := norm_add_sq_real (grad (u - uh)) (grad (uh - w))
    rw [ho, mul_zero, add_zero, ← hsplit] at hsq
    nlinarith [norm_nonneg (grad (u - uh)), norm_nonneg (grad (u - w)),
      sq_nonneg ‖grad (uh - w)‖, sq_nonneg (‖grad (u - uh)‖ - ‖grad (u - w)‖)]
  refine ⟨h1, ?_⟩
  have hD0 : D (u - uh - lift) = 0 := by rw [D.map_sub, D.map_sub, hu, huh, hlift, sub_self]
  obtain ⟨z, hz0, hzeq, hzK, zh, hzhS, hzh0, hzC⟩ := hdual (val (u - uh - lift))
  have hkey : ‖val (u - uh - lift)‖ ^ 2 =
      inner ℝ (grad (u - uh)) (grad (z - zh)) - inner ℝ (grad lift) (grad z) := by
    rw [← real_inner_self_eq_norm_sq, ← hzeq _ hD0, grad.map_sub (u - uh) lift, inner_sub_left,
      grad.map_sub z zh, inner_sub_right, horth zh hzhS hzh0, sub_zero]
  have hb1 : inner ℝ (grad (u - uh)) (grad (z - zh)) ≤
      ‖grad (u - w)‖ * (C * mesh * ‖val (u - uh - lift)‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul h1 hzC (norm_nonneg _) (norm_nonneg _))
  have hb2 : - inner ℝ (grad lift) (grad z) ≤ ‖grad lift‖ * (K * ‖val (u - uh - lift)‖) := by
    have h3 := abs_real_inner_le_norm (grad lift) (grad z)
    have h4 : ‖grad lift‖ * ‖grad z‖ ≤ ‖grad lift‖ * (K * ‖val (u - uh - lift)‖) :=
      mul_le_mul_of_nonneg_left hzK (norm_nonneg _)
    have h5 := neg_abs_le (inner ℝ (grad lift) (grad z))
    linarith
  have hXnn : 0 ≤ C * mesh * ‖grad (u - w)‖ + K * ‖grad lift‖ :=
    add_nonneg (mul_nonneg (mul_nonneg hC hmesh.le) (norm_nonneg _)) (mul_nonneg hK (norm_nonneg _))
  have hQ := norm_nonneg (val (u - uh - lift))
  have hprod : ‖val (u - uh - lift)‖ ^ 2 ≤
      ‖val (u - uh - lift)‖ * (C * mesh * ‖grad (u - w)‖ + K * ‖grad lift‖) := by
    nlinarith [hkey, hb1, hb2]
  have hX : ‖val (u - uh - lift)‖ ≤ C * mesh * ‖grad (u - w)‖ + K * ‖grad lift‖ := by
    nlinarith [hprod, hQ, hXnn]
  have htri : ‖val (u - uh)‖ ≤ ‖val (u - uh - lift)‖ + ‖val lift‖ := by
    have he : val (u - uh) = val (u - uh - lift) + val lift := by
      rw [← val.map_add, sub_add_cancel]
    rw [he]
    exact norm_add_le _ _
  linarith
