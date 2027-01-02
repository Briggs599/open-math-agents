import OMAStatements.S_mo_371247_c2
import Mathlib

/-! The kernel is `(0, G (x - y))` with `G s = s (1 / 2 - s / (4π))`, the Green function of the circle
up to sign. For `u = f'` with `-u'' = λ u` the function `G u' - G' u + G'' f` has derivative
`G u'' = -λ G u`. Since `G 0 = G (2π) = 0` and `G' 0 - G' (2π) = 1`, its increment over one period
is `u y`, and the fundamental theorem of calculus gives the claim. -/

namespace RR1B

open OMA.S_mo_371247_c2 Real

/-- The Green function of the circle on one period. -/
noncomputable def G (s : ℝ) : ℝ := s * (1 / 2 - s / (4 * π))

theorem hasDerivAt_G (y x : ℝ) :
    HasDerivAt (fun x => G (x - y)) (1 / 2 - (x - y) / (2 * π)) x := by
  have h0 : HasDerivAt (fun x : ℝ => x - y) 1 x := (hasDerivAt_id' x).sub_const y
  have h := h0.mul ((h0.div_const (4 * π)).const_sub (1 / 2))
  refine h.congr_deriv ?_
  show 1 * (1 / 2 - (x - y) / (4 * π)) + (x - y) * (-(1 / (4 * π))) = 1 / 2 - (x - y) / (2 * π)
  ring

theorem hasDerivAt_G' (y x : ℝ) :
    HasDerivAt (fun x => 1 / 2 - (x - y) / (2 * π)) (-(1 / (2 * π))) x := by
  have h0 : HasDerivAt (fun x : ℝ => x - y) 1 x := (hasDerivAt_id' x).sub_const y
  have h := (h0.div_const (2 * π)).const_sub (1 / 2)
  exact h

theorem periodic_deriv {f : ℝ → ℝ} {c : ℝ} (h : Function.Periodic f c) (x : ℝ) :
    deriv f (x + c) = deriv f x := by
  have h1 := deriv_comp_add_const f c x
  have h2 : (fun x => f (x + c)) = f := funext h
  rw [h2] at h1
  exact h1.symm

theorem green {f : ℝ → ℝ} {l : ℝ} (hf : ContDiff ℝ (1 + 1 + 1) f)
    (hper : Function.Periodic f (2 * π)) (hl : 0 < l)
    (he : ∀ x, -deriv (deriv (deriv f)) x = l * deriv f x) (y : ℝ) :
    ∫ x in y..(y + 2 * π), -(G (x - y)) * deriv f x = l⁻¹ * deriv f y := by
  have hpi : π ≠ 0 := pi_ne_zero
  have c0 : ContDiff ℝ (1 + 1) (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have c1 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp c0).2.2
  have d0 : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    ((contDiff_succ_iff_deriv.mp hf).1 x).hasDerivAt
  have d1 : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x =>
    ((contDiff_succ_iff_deriv.mp c0).1 x).hasDerivAt
  have d2 : ∀ x, HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x := fun x =>
    (c1.differentiable (by first | exact le_rfl | exact one_ne_zero | norm_num) x).hasDerivAt
  have key : ∀ x, HasDerivAt
      (fun x => l⁻¹ * (G (x - y) * deriv (deriv f) x
        - (1 / 2 - (x - y) / (2 * π)) * deriv f x + -(1 / (2 * π)) * f x))
      (-(G (x - y)) * deriv f x) x := by
    intro x
    have h := ((((hasDerivAt_G y x).mul (d2 x)).sub ((hasDerivAt_G' y x).mul (d1 x))).add
      ((d0 x).const_mul (-(1 / (2 * π))))).const_mul l⁻¹
    refine h.congr_deriv ?_
    have e : deriv (deriv (deriv f)) x = -(l * deriv f x) := by
      have := he x
      linarith
    have hi : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
    first
    | show l⁻¹ * (((1 / 2 - (x - y) / (2 * π)) * deriv (deriv f) x
          + G (x - y) * deriv (deriv (deriv f)) x)
          - (-(1 / (2 * π)) * deriv f x + (1 / 2 - (x - y) / (2 * π)) * deriv (deriv f) x)
          + -(1 / (2 * π)) * deriv f x) = -(G (x - y)) * deriv f x
    | skip
    rw [e]
    linear_combination (-(G (x - y)) * deriv f x) * hi
  have hc : Continuous (fun x => -(G (x - y)) * deriv f x) := by
    have hG : Continuous (fun x => G (x - y)) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_G y x).continuousAt
    exact hG.neg.mul c0.continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => key x)
    (hc.intervalIntegrable _ _)]
  have g0 : G (y - y) = 0 := by simp [G]
  have g1 : G (y + 2 * π - y) = 0 := by
    have : y + 2 * π - y = 2 * π := by ring
    have h4 : 2 * π / (4 * π) = 1 / 2 := by
      rw [div_eq_div_iff (mul_ne_zero four_ne_zero hpi) two_ne_zero]
      ring
    rw [this, G, h4, sub_self, mul_zero]
  have g2 : (y + 2 * π - y) / (2 * π) = 1 := by
    have : y + 2 * π - y = 2 * π := by ring
    rw [this]
    exact div_self (mul_ne_zero two_ne_zero hpi)
  have g3 : (y - y) / (2 * π) = 0 := by simp
  show l⁻¹ * (G (y + 2 * π - y) * deriv (deriv f) (y + 2 * π)
        - (1 / 2 - (y + 2 * π - y) / (2 * π)) * deriv f (y + 2 * π)
        + -(1 / (2 * π)) * f (y + 2 * π))
      - l⁻¹ * (G (y - y) * deriv (deriv f) y
        - (1 / 2 - (y - y) / (2 * π)) * deriv f y + -(1 / (2 * π)) * f y) = l⁻¹ * deriv f y
  rw [g0, g1, g2, g3, periodic_deriv hper y, hper y]
  ring

end RR1B

theorem OMA.solution : type_of% @OMA.S_mo_371247_c2.main := by
  refine ⟨fun x y => (0, RR1B.G (x - y)), fun _ _ _ => rfl, ?_⟩
  intro f l hf hper hl he y
  have h := RR1B.green (hf.of_le le_top) hper hl he y
  have hle : y ≤ y + 2 * Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo] at h
  exact h
