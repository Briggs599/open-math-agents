import OMAStatements.S_mo_383032
import Mathlib

namespace OMA.S_mo_383032.X0aux

theorem key_bound (c u v w : ℝ) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (hid : 4 * c ^ 2 = 2*u*v + 2*v*w + 2*w*u - u^2 - v^2 - w^2) :
    |c| * (u + v + w) ≤ 3 * √3 / 2 := by
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hS0 : 0 ≤ u + v + w := by linarith
  have hS3 : u + v + w ≤ 3 := by linarith
  have h1 : (u + v + w) ^ 2 - 12 * c ^ 2 = 2 * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by
    linear_combination (-3 : ℝ) * hid
  have hc2 : 12 * c ^ 2 ≤ (u + v + w) ^ 2 := by
    have := sq_nonneg (u - v); have := sq_nonneg (v - w); have := sq_nonneg (w - u)
    linarith
  have hS9 : (u + v + w) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ hS0 hS3 2
  have h2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg (u + v + w))
  have h3 := mul_le_mul hS9 hS9 (sq_nonneg _) (by norm_num)
  have hkey : (|c| * (u + v + w)) ^ 2 ≤ (3 * √3 / 2) ^ 2 := by
    have e : (3 * √3 / 2) ^ 2 = 27 / 4 := by
      have : (3 * √3 / 2) ^ 2 = 9 * √3 ^ 2 / 4 := by ring
      rw [this, hs3]; norm_num
    rw [e, mul_pow, sq_abs]
    nlinarith [h2, h3]
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq hkey (by positivity))

end OMA.S_mo_383032.X0aux

open OMA.S_mo_383032 OMA.S_mo_383032.X0aux in
theorem OMA.solution : type_of% @OMA.S_mo_383032.main := by
  refine ⟨?_, ?_⟩
  · intro x₁ y₁ x₂ y₂ x₃ y₃ hu hv hw
    have hk := key_bound ((x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁))
      ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) ((x₃ - x₂) ^ 2 + (y₃ - y₂) ^ 2)
      ((x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2) (by positivity) (by positivity) (by positivity)
      hu hv hw (by ring)
    unfold inertia
    have e : ∀ a S : ℝ, a / 2 * S / 36 = a * S / 72 := fun a S => by ring
    rw [e]
    linarith
  · unfold inertia
    have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have e1 : (1 - 0 : ℝ) * (√3 / 2 - 0) - (0 - 0) * (1 / 2 - 0) = √3 / 2 := by ring
    rw [e1, abs_of_nonneg (by positivity)]
    have e2 : ((1 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2) + ((1 / 2 - 1) ^ 2 + (√3 / 2 - 0) ^ 2) +
        ((0 - 1 / 2) ^ 2 + (0 - √3 / 2) ^ 2) = 3 := by
      have : ((1 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2) + ((1 / 2 - 1) ^ 2 + (√3 / 2 - 0) ^ 2) +
          ((0 - 1 / 2) ^ 2 + (0 - √3 / 2) ^ 2) = 3 / 2 + √3 ^ 2 / 2 := by ring
      rw [this, hs3]; norm_num
    rw [e2]; ring

