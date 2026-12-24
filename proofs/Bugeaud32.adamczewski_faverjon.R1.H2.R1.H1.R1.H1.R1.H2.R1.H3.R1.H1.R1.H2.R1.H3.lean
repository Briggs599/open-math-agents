import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib
open Polynomial Filter
open scoped BigOperators Topology

-- Step: hypothesis H3 of the reduction. Near a point z0 with |z0| < 1 take r = (|z0| + 1) / 2;
-- on |z| < r the terms are bounded by B * r ^ n, a summable geometric majorant, so the sum
-- is continuous on that open set and hence continuous at z0.

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  rintro a ⟨B, hB⟩
  intro z0 hz0
  have hz0' : |z0| < 1 := hz0
  have hr1 : (|z0| + 1) / 2 < 1 := by linarith
  have hr0 : (0 : ℝ) ≤ (|z0| + 1) / 2 := by positivity
  have hzr : |z0| < (|z0| + 1) / 2 := by linarith
  have hcont : ContinuousOn (fun z : ℝ => ∑' n : ℕ, (a n : ℝ) * z ^ n)
      {z : ℝ | |z| < (|z0| + 1) / 2} := by
    refine continuousOn_tsum (f := fun (n : ℕ) (z : ℝ) => (a n : ℝ) * z ^ n)
      (u := fun n => (B : ℝ) * ((|z0| + 1) / 2) ^ n)
      (fun n => (continuous_const.mul (continuous_pow n)).continuousOn) ?_ ?_
    · exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
    · intro n z hz
      have hz' : |z| < (|z0| + 1) / 2 := hz
      have hzle : |z| ≤ (|z0| + 1) / 2 := hz'.le
      show ‖(a n : ℝ) * z ^ n‖ ≤ (B : ℝ) * ((|z0| + 1) / 2) ^ n
      rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
      have h1 : (a n : ℝ) ≤ B := by exact_mod_cast hB n
      have h2 : |z| ^ n ≤ ((|z0| + 1) / 2) ^ n := by gcongr
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hopen : IsOpen {z : ℝ | |z| < (|z0| + 1) / 2} :=
    isOpen_lt continuous_abs continuous_const
  exact (hcont.continuousAt (hopen.mem_nhds hzr)).continuousWithinAt
