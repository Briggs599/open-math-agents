import OMAStatements.S_mo_73453

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
open OMA.S_mo_73453 in
theorem OMA.solution : type_of% @OMA.S_mo_73453.main := by
  intro a b ha hb hab d
  have hc : ∀ u : Dir, |inner ℝ (d : V) (u : V)| ≤ 1 := fun u => by
    have h1 := abs_real_inner_le_norm (d : V) (u : V)
    rwa [d.2, u.2, mul_one] at h1
  have hr : ∀ u : Dir, radius a b d u
      = (a u + b u) / 2 + inner ℝ (d : V) (u : V) * ((b u - a u) / 2) := fun u => rfl
  have hn : ∀ u : Dir, ‖surface a b d u‖ = radius a b d u := by
    intro u
    have h := abs_le.mp (hc u)
    have h2 := hab u
    have hpos : 0 ≤ radius a b d u := by
      rw [hr]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + inner ℝ (d : V) (u : V))
        (by linarith : (0:ℝ) ≤ b u - a u)]
    rw [surface, norm_smul, u.2, mul_one, Real.norm_eq_abs, abs_of_nonneg hpos]
  refine ⟨?_, fun u => ?_⟩
  · show Continuous (fun u : Dir =>
      ((a u + b u) / 2 + inner ℝ (d : V) (u : V) * ((b u - a u) / 2)) • (u : V))
    exact (((ha.add hb).div_const 2).add ((continuous_const.inner continuous_subtype_val).mul
      ((hb.sub ha).div_const 2))).smul continuous_subtype_val
  · have h := abs_le.mp (hc u)
    have h2 := hab u
    have m1 := mul_nonneg (by linarith : (0:ℝ) ≤ 1 + inner ℝ (d : V) (u : V))
        (by linarith : (0:ℝ) ≤ b u - a u)
    have m2 := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - inner ℝ (d : V) (u : V))
        (by linarith : (0:ℝ) ≤ b u - a u)
    rw [hn, hr]
    refine ⟨by nlinarith, by nlinarith, fun hp => ?_, fun hp => ?_, fun e => ?_, fun e => ?_⟩
    · nlinarith [mul_pos hp (by linarith : (0:ℝ) < b u - a u)]
    · nlinarith [mul_neg_of_neg_of_pos hp (by linarith : (0:ℝ) < b u - a u)]
    · have : inner ℝ (d : V) (u : V) = 1 := by
        rw [e, real_inner_self_eq_norm_sq, d.2]; norm_num
      rw [this]; ring
    · have : inner ℝ (d : V) (u : V) = -1 := by
        rw [e, inner_neg_right, real_inner_self_eq_norm_sq, d.2]; norm_num
      rw [this]; ring
