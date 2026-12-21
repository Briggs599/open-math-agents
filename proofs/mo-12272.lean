import OMAStatements.S_mo_12272
import Mathlib

namespace OMA.mo_12272_proof

theorem step_lb (d : ℕ) (hd : 2 ≤ d) (t w : ℂ) (hw : 1 ≤ ‖w‖) :
    ‖w‖ ^ 2 - ‖t‖ ≤ ‖w ^ d + t‖ := by
  have h1 : ‖w ^ d‖ - ‖-t‖ ≤ ‖w ^ d - -t‖ := norm_sub_norm_le _ _
  rw [sub_neg_eq_add, norm_neg, norm_pow] at h1
  have h2 : ‖w‖ ^ 2 ≤ ‖w‖ ^ d := pow_le_pow_right₀ hw hd
  linarith

theorem escape (d : ℕ) (hd : 2 ≤ d) (t z : ℂ) (hz : max 2 ‖t‖ < ‖z‖) :
    Filter.Tendsto (fun n : ℕ => ‖(fun w : ℂ => w ^ d + t)^[n] z‖)
      Filter.atTop Filter.atTop := by
  have h2 : 2 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hz
  have ht : ‖t‖ < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hz
  set r := ‖z‖ with hr
  set c := r ^ 2 - ‖t‖ - r with hc
  have hcpos : 0 < c := by nlinarith
  have key : ∀ n : ℕ, r + (n : ℝ) * c ≤ ‖(fun w : ℂ => w ^ d + t)^[n] z‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set x := ‖(fun w : ℂ => w ^ d + t)^[n] z‖ with hx
      have hn0 : (0 : ℝ) ≤ (n : ℝ) * c := mul_nonneg (Nat.cast_nonneg n) hcpos.le
      have hxr : r ≤ x := by linarith
      have hlb := step_lb d hd t ((fun w : ℂ => w ^ d + t)^[n] z) (by rw [← hx]; linarith)
      rw [← hx] at hlb
      have hq : 0 ≤ (x - r) * (x + r - 1) := mul_nonneg (by linarith) (by linarith)
      push_cast
      nlinarith
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - r) / c)
  refine ⟨N, fun n hn => ?_⟩
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h3 : b - r < (N : ℝ) * c := by rwa [div_lt_iff₀ hcpos] at hN
  have h4 : (N : ℝ) * c ≤ (n : ℝ) * c := mul_le_mul_of_nonneg_right hnN hcpos.le
  linarith [key n]

theorem main_proof :
    ∀ (d : ℕ), 2 ≤ d → ∀ (t : ℂ),
      (∀ z : ℂ, max 2 ‖t‖ < ‖z‖ →
        Filter.Tendsto (fun n : ℕ => ‖(fun w : ℂ => w ^ d + t)^[n] z‖)
          Filter.atTop Filter.atTop) ∧
      (2 < ‖t‖ →
        Filter.Tendsto (fun n : ℕ => ‖(fun w : ℂ => w ^ d + t)^[n] 0‖)
          Filter.atTop Filter.atTop) := by
  intro d hd t
  refine ⟨fun z hz => escape d hd t z hz, fun ht => ?_⟩
  have hd0 : d ≠ 0 := by omega
  have hz2 : (fun w : ℂ => w ^ d + t)^[2] 0 = t ^ d + t := by
    simp [zero_pow hd0]
  have hlb := step_lb d hd t t (by linarith)
  have hm : max 2 ‖t‖ < ‖(fun w : ℂ => w ^ d + t)^[2] 0‖ := by
    rw [hz2, max_eq_right (by linarith)]
    nlinarith
  have hE := escape d hd t _ hm
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  refine hE.congr (fun n => ?_)
  rw [Function.iterate_add_apply]

end OMA.mo_12272_proof

theorem OMA.solution : type_of% @OMA.S_mo_12272.main := OMA.mo_12272_proof.main_proof
