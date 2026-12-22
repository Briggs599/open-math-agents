import OMAStatements.S_mo_163495
import Mathlib

namespace D221M163

open Filter
open scoped Topology

theorem hopf (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (u c : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ)
    (ha : ‖a‖ = 1) (hua : u a = 0)
    (hu : ContinuousOn u {x | ‖x‖ ≤ 1}) (hc : ContinuousOn c {x | ‖x‖ ≤ 1})
    (hnn : ∀ x, ‖x‖ ≤ 1 → 0 ≤ u x) (hpos : ∀ x, ‖x‖ < 1 → 0 < u x)
    (htest : ∀ x, ‖x‖ < 1 → ∀ f g h : ℝ → ℝ,
      (∀ s, HasDerivAt f (g s) s) → (∀ s, HasDerivAt g (h s) s) →
      Continuous h →
      (∀ y, ‖y‖ ≤ 1 → f (‖y‖^2) ≤ u y) → f (‖x‖^2) = u x →
      4 * ‖x‖^2 * h (‖x‖^2) + 2 * (n : ℝ) * g (‖x‖^2) ≤ -c x * u x)
    (hlim : Tendsto (fun t : ℝ => (u ((1-t) • a) - u a) / t) (𝓝[>] 0) (𝓝 d)) :
    0 < d := by
  have hB1 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 = {x | ‖x‖ ≤ 1} := by
    ext x
    simp
  have hcomp1 : IsCompact {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1} := by
    rw [← hB1]
    exact isCompact_closedBall _ _
  have hB2 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1/2) = {x | ‖x‖ ≤ 1/2} := by
    ext x
    simp
  have hcomp2 : IsCompact {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1/2} := by
    rw [← hB2]
    exact isCompact_closedBall _ _
  have hsub : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1/2} ⊆ {x | ‖x‖ ≤ 1} := by
    intro x hx
    have hx' : ‖x‖ ≤ 1/2 := hx
    show ‖x‖ ≤ 1
    linarith
  have hne2 : ({x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1/2}).Nonempty := by
    refine ⟨0, ?_⟩
    show ‖(0 : EuclideanSpace ℝ (Fin n))‖ ≤ 1/2
    rw [norm_zero]
    norm_num
  obtain ⟨x1, hx1, hmin1⟩ := hcomp2.exists_isMinOn hne2 (hu.mono hsub)
  have hx1' : ‖x1‖ ≤ 1/2 := hx1
  have hm : 0 < u x1 := hpos x1 (by linarith)
  have hmin : ∀ y, ‖y‖ ≤ 1/2 → u x1 ≤ u y := fun y hy => isMinOn_iff.mp hmin1 y hy
  obtain ⟨C0, hC0⟩ := hcomp1.exists_bound_of_continuousOn hc
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C0 0 := ⟨_, rfl⟩
  have hC0' : 0 ≤ C := by rw [hCdef]; exact le_max_right _ _
  have hC : ∀ x, ‖x‖ ≤ 1 → |c x| ≤ C := by
    intro x hx
    have h1 : ‖c x‖ ≤ C0 := hC0 x hx
    rw [Real.norm_eq_abs] at h1
    rw [hCdef]
    exact le_trans h1 (le_max_left _ _)
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = 2 * (n : ℝ) + C + 1 := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hα1 : 1 ≤ α := by rw [hαdef]; linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = u x1 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact hm
  obtain ⟨w, hwdef⟩ : ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      w = fun y => ε * (Real.exp (-α * ‖y‖^2) - Real.exp (-α)) := ⟨_, rfl⟩
  have hw : ∀ y, w y = ε * (Real.exp (-α * ‖y‖^2) - Real.exp (-α)) := by
    intro y; rw [hwdef]
  have hwc : Continuous w := by
    rw [hwdef]
    fun_prop
  have hEa : 0 < Real.exp (-α) := Real.exp_pos _
  have hE1 : ∀ y : EuclideanSpace ℝ (Fin n), Real.exp (-α * ‖y‖^2) ≤ 1 := by
    intro y
    apply Real.exp_le_one_iff.mpr
    have h1 : 0 ≤ ‖y‖^2 := sq_nonneg _
    have h2 : 0 ≤ α * ‖y‖^2 := mul_nonneg (by linarith) h1
    linarith
  -- comparison
  have hcomp : ∀ y, ‖y‖ ≤ 1 → w y ≤ u y := by
    by_contra hne
    push_neg at hne
    obtain ⟨y0, hy0, hy0lt⟩ := hne
    obtain ⟨x0, hx0, hmin0⟩ :=
      hcomp1.exists_isMinOn ⟨y0, hy0⟩ (hu.sub hwc.continuousOn)
    have hx0' : ‖x0‖ ≤ 1 := hx0
    have hmin0' : ∀ y, ‖y‖ ≤ 1 → u x0 - w x0 ≤ u y - w y :=
      fun y hy => isMinOn_iff.mp hmin0 y hy
    obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = u x0 - w x0 := ⟨_, rfl⟩
    have hκ : κ < 0 := by
      have := hmin0' y0 hy0
      rw [hκdef]
      linarith
    have hux0 : 0 ≤ u x0 := hnn x0 hx0'
    have hx0lt : ‖x0‖ < 1 := by
      by_contra h
      have h1 : ‖x0‖ = 1 := le_antisymm hx0' (not_lt.mp h)
      have h2 : w x0 = 0 := by
        rw [hw, h1, one_pow, mul_one, sub_self, mul_zero]
      rw [h2] at hκdef
      linarith
    have hx0gt : 1/4 ≤ ‖x0‖^2 := by
      by_contra h
      push_neg at h
      have hn0' : 0 ≤ ‖x0‖ := norm_nonneg _
      have h1 : ‖x0‖ ≤ 1/2 := by nlinarith
      have h2 : ε ≤ u x0 := by rw [hεdef]; exact hmin x0 h1
      have h3 : w x0 < ε := by
        rw [hw]
        nlinarith [mul_le_mul_of_nonneg_left (hE1 x0) hε.le, mul_pos hε hEa]
      linarith
    have hf : ∀ s : ℝ, HasDerivAt (fun s => ε * (Real.exp (-α * s) - Real.exp (-α)) + κ)
        (ε * (-α * Real.exp (-α * s))) s := by
      intro s
      exact (((((hasDerivAt_id' (x := s)).const_mul (-α)).exp).sub_const
        (Real.exp (-α))).const_mul ε |>.add_const κ).congr_deriv (by ring)
    have hg : ∀ s : ℝ, HasDerivAt (fun s => ε * (-α * Real.exp (-α * s)))
        (ε * (α^2 * Real.exp (-α * s))) s := by
      intro s
      exact ((((hasDerivAt_id' (x := s)).const_mul (-α)).exp).const_mul (-α)).const_mul ε
        |>.congr_deriv (by ring)
    have hh : Continuous (fun s : ℝ => ε * (α^2 * Real.exp (-α * s))) := by
      fun_prop
    have htouch : ∀ y, ‖y‖ ≤ 1 →
        (fun s => ε * (Real.exp (-α * s) - Real.exp (-α)) + κ) (‖y‖^2) ≤ u y := by
      intro y hy
      show ε * (Real.exp (-α * ‖y‖^2) - Real.exp (-α)) + κ ≤ u y
      have h1 := hmin0' y hy
      rw [hw y] at h1
      rw [hκdef]
      linarith
    have hat : (fun s => ε * (Real.exp (-α * s) - Real.exp (-α)) + κ) (‖x0‖^2) = u x0 := by
      show ε * (Real.exp (-α * ‖x0‖^2) - Real.exp (-α)) + κ = u x0
      rw [hκdef, hw x0]
      ring
    have hT : 4 * ‖x0‖^2 * (ε * (α^2 * Real.exp (-α * ‖x0‖^2))) +
        2 * (n : ℝ) * (ε * (-α * Real.exp (-α * ‖x0‖^2))) ≤ -c x0 * u x0 :=
      htest x0 hx0lt _ _ _ hf hg hh htouch hat
    have hEx : 0 < Real.exp (-α * ‖x0‖^2) := Real.exp_pos _
    have hu_le : u x0 ≤ ε * Real.exp (-α * ‖x0‖^2) := by
      have h1 : u x0 = w x0 + κ := by rw [hκdef]; ring
      rw [h1, hw x0]
      nlinarith [mul_pos hε hEa]
    have h1 : -c x0 * u x0 ≤ C * u x0 :=
      mul_le_mul_of_nonneg_right (le_trans (neg_le_abs (c x0)) (hC x0 hx0')) hux0
    have h2 : C * u x0 ≤ C * (ε * Real.exp (-α * ‖x0‖^2)) :=
      mul_le_mul_of_nonneg_left hu_le hC0'
    have hεE : 0 < ε * Real.exp (-α * ‖x0‖^2) := mul_pos hε hEx
    have h3 : (ε * Real.exp (-α * ‖x0‖^2)) * (4 * ‖x0‖^2 * α^2 - 2 * (n : ℝ) * α) ≤
        (ε * Real.exp (-α * ‖x0‖^2)) * C := by
      calc (ε * Real.exp (-α * ‖x0‖^2)) * (4 * ‖x0‖^2 * α^2 - 2 * (n : ℝ) * α)
          = 4 * ‖x0‖^2 * (ε * (α^2 * Real.exp (-α * ‖x0‖^2))) +
            2 * (n : ℝ) * (ε * (-α * Real.exp (-α * ‖x0‖^2))) := by ring
        _ ≤ -c x0 * u x0 := hT
        _ ≤ C * u x0 := h1
        _ ≤ C * (ε * Real.exp (-α * ‖x0‖^2)) := h2
        _ = (ε * Real.exp (-α * ‖x0‖^2)) * C := by ring
    have h4 : 4 * ‖x0‖^2 * α^2 - 2 * (n : ℝ) * α ≤ C := le_of_mul_le_mul_left h3 hεE
    have h5 : 1 * α^2 ≤ 4 * ‖x0‖^2 * α^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg α)
    have h6 : α^2 - 2 * (n : ℝ) * α = α * (C + 1) := by rw [hαdef]; ring
    have h7 : C + 1 ≤ α * (C + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hα1) (show (0:ℝ) ≤ C + 1 by linarith)]
    linarith
  -- along the ray
  have hray : ∀ t : ℝ, 0 < t → t < 1/2 →
      ε * Real.exp (-α) * α ≤ (u ((1-t) • a) - u a) / t := by
    intro t ht0 ht1
    have hnorm : ‖(1-t) • a‖ = 1 - t := by
      rw [norm_smul, ha, mul_one, Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < 1 - t by linarith)]
    have hle : ‖(1-t) • a‖ ≤ 1 := by rw [hnorm]; linarith
    have hwu := hcomp _ hle
    rw [hw, hnorm] at hwu
    have hexp : Real.exp (-α * (1-t)^2) = Real.exp (-α) * Real.exp (α * (2*t - t^2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 : α * (2*t - t^2) + 1 ≤ Real.exp (α * (2*t - t^2)) := Real.add_one_le_exp _
    have h3 : α * t ≤ α * (2*t - t^2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h2 : Real.exp (-α) * (α * t) ≤ Real.exp (-α * (1-t)^2) - Real.exp (-α) := by
      rw [hexp]
      nlinarith [mul_le_mul_of_nonneg_left h3 hEa.le, mul_le_mul_of_nonneg_left h1 hEa.le]
    rw [hua, sub_zero, le_div_iff₀ ht0]
    calc ε * Real.exp (-α) * α * t = ε * (Real.exp (-α) * (α * t)) := by ring
      _ ≤ ε * (Real.exp (-α * (1-t)^2) - Real.exp (-α)) :=
          mul_le_mul_of_nonneg_left h2 hε.le
      _ ≤ u ((1-t) • a) := hwu
  have hδ : 0 < ε * Real.exp (-α) * α := mul_pos (mul_pos hε hEa) (by linarith)
  have hge : ε * Real.exp (-α) * α ≤ d := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
    exact hray t ht.1 ht.2
  linarith

end D221M163

theorem OMA.solution : type_of% @OMA.S_mo_163495.main := by
  intro n a u c d ha hua hu hc hnn hpos htest hlim
  exact D221M163.hopf n a u c d ha hua hu hc hnn hpos htest hlim
