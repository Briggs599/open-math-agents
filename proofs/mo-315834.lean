import OMAStatements.S_mo_315834
import Mathlib

/-!
Proof for mo-315834. Witness: `F x = 1 - cos x + x² / (1 + x²)`.

* `F 0 = 0` and `F x > 0` for `x ≠ 0`, since `1 - cos x ≥ 0` and `x² / (1 + x²) > 0`.
* `F' x = sin x + 2x / (1 + x²)²`, with `|F'| ≤ 2` because `2|x| ≤ (1 + x²)²`.
* `F'' x = cos x + (2 - 6x²) / (1 + x²)³`, with `|F''| ≤ 7`, so `F'` is 7-Lipschitz.
* `F (±2π) < 1 ≤ 2 ≤ F (±π), F (±3π)`, so `F` attains its minimum on `[π, 3π]` (and on
  `[-3π, -π]`) at an interior point; these are two distinct nonzero local minimizers.
* Not convex: `F π ≥ 2 > (F 0 + F (2π)) / 2`.
-/

namespace OMA.mo315834_proof

open Real

noncomputable def F (x : ℝ) : ℝ := 1 - Real.cos x + x * x / (1 + x * x)

noncomputable def F1 (x : ℝ) : ℝ := Real.sin x + 2 * x / ((1 + x * x) * (1 + x * x))

noncomputable def F2 (x : ℝ) : ℝ := Real.cos x + (2 - 6 * (x * x)) / (1 + x * x) ^ 3

theorem D_pos (x : ℝ) : 0 < 1 + x * x := by
  have := mul_self_nonneg x
  linarith

theorem hasDerivAt_q (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * y / (1 + y * y))
      (2 * x / ((1 + x * x) * (1 + x * x))) x := by
  have hD : (1 + x * x) ≠ 0 := (D_pos x).ne'
  have h1 : HasDerivAt (fun y : ℝ => y * y) (1 * x + x * 1) x :=
    (hasDerivAt_id x).mul (hasDerivAt_id x)
  have h2 : HasDerivAt (fun y : ℝ => 1 + y * y) (1 * x + x * 1) x := h1.const_add 1
  have h3 : HasDerivAt (fun y : ℝ => y * y / (1 + y * y))
      (((1 * x + x * 1) * (1 + x * x) - x * x * (1 * x + x * 1)) / (1 + x * x) ^ 2) x :=
    h1.div h2 hD
  refine h3.congr_deriv ?_
  first
  | ring
  | (rw [div_eq_div_iff (pow_ne_zero 2 hD) (mul_ne_zero hD hD)]; ring)
  | (rw [show (1 * x + x * 1) * (1 + x * x) - x * x * (1 * x + x * 1) = 2 * x by ring,
      show (1 + x * x) ^ 2 = (1 + x * x) * (1 + x * x) by ring])
  | (field_simp; ring)

theorem hasDerivAt_h (x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * y / ((1 + y * y) * (1 + y * y)))
      ((2 - 6 * (x * x)) / (1 + x * x) ^ 3) x := by
  have hD : (1 + x * x) ≠ 0 := (D_pos x).ne'
  have h1 : HasDerivAt (fun y : ℝ => y * y) (1 * x + x * 1) x :=
    (hasDerivAt_id x).mul (hasDerivAt_id x)
  have h2 : HasDerivAt (fun y : ℝ => 1 + y * y) (1 * x + x * 1) x := h1.const_add 1
  have h4 : HasDerivAt (fun y : ℝ => (1 + y * y) * (1 + y * y))
      ((1 * x + x * 1) * (1 + x * x) + (1 + x * x) * (1 * x + x * 1)) x := h2.mul h2
  have h5 : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul 2
  have h6 : HasDerivAt (fun y : ℝ => 2 * y / ((1 + y * y) * (1 + y * y)))
      ((2 * 1 * ((1 + x * x) * (1 + x * x)) - 2 * x * ((1 * x + x * 1) * (1 + x * x) +
        (1 + x * x) * (1 * x + x * 1))) / ((1 + x * x) * (1 + x * x)) ^ 2) x :=
    h5.div h4 (mul_ne_zero hD hD)
  refine h6.congr_deriv ?_
  first
  | (rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hD hD)) (pow_ne_zero 3 hD)]; ring)
  | (rw [show 2 * 1 * ((1 + x * x) * (1 + x * x)) - 2 * x * ((1 * x + x * 1) * (1 + x * x) +
        (1 + x * x) * (1 * x + x * 1)) = (2 - 6 * (x * x)) * (1 + x * x) by ring,
      show ((1 + x * x) * (1 + x * x)) ^ 2 = (1 + x * x) ^ 3 * (1 + x * x) by ring,
      mul_div_mul_right _ _ hD])
  | (field_simp; ring)

theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (F1 x) x := by
  have h := ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).add (hasDerivAt_q x)
  show HasDerivAt (fun y : ℝ => 1 - Real.cos y + y * y / (1 + y * y))
    (Real.sin x + 2 * x / ((1 + x * x) * (1 + x * x))) x
  first
  | exact h.congr_deriv (by ring)
  | (convert h using 1 <;> first | rfl | ring)

theorem hasDerivAt_F1 (x : ℝ) : HasDerivAt F1 (F2 x) x := by
  have h := (Real.hasDerivAt_sin x).add (hasDerivAt_h x)
  show HasDerivAt (fun y : ℝ => Real.sin y + 2 * y / ((1 + y * y) * (1 + y * y)))
    (Real.cos x + (2 - 6 * (x * x)) / (1 + x * x) ^ 3) x
  exact h

theorem differentiable_F : Differentiable ℝ F := fun x => (hasDerivAt_F x).differentiableAt

theorem deriv_F : deriv F = F1 := funext fun x => (hasDerivAt_F x).deriv

theorem differentiable_F1 : Differentiable ℝ F1 := fun x => (hasDerivAt_F1 x).differentiableAt

theorem deriv_F1 : deriv F1 = F2 := funext fun x => (hasDerivAt_F1 x).deriv

theorem F1_abs_le (x : ℝ) : |F1 x| ≤ 2 := by
  have hD := D_pos x
  have hDD : 0 < (1 + x * x) * (1 + x * x) := mul_pos hD hD
  have hs1 := Real.sin_le_one x
  have hs2 := Real.neg_one_le_sin x
  have hu : 2 * x / ((1 + x * x) * (1 + x * x)) ≤ 1 := by
    rw [div_le_iff₀ hDD]
    nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1), mul_self_nonneg x, mul_self_nonneg (x * x)]
  have hl : -1 ≤ 2 * x / ((1 + x * x) * (1 + x * x)) := by
    rw [le_div_iff₀ hDD]
    nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1), mul_self_nonneg x, mul_self_nonneg (x * x)]
  rw [abs_le]
  unfold F1
  constructor <;> linarith

theorem F2_abs_le (x : ℝ) : |F2 x| ≤ 7 := by
  have hx := mul_self_nonneg x
  have hD3 : 1 + x * x ≤ (1 + x * x) ^ 3 := by
    nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx]
  have hpos : 0 < (1 + x * x) ^ 3 := by linarith
  have hc1 := Real.cos_le_one x
  have hc2 := Real.neg_one_le_cos x
  have hu : (2 - 6 * (x * x)) / (1 + x * x) ^ 3 ≤ 6 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have hl : -6 ≤ (2 - 6 * (x * x)) / (1 + x * x) ^ 3 := by
    rw [le_div_iff₀ hpos]
    nlinarith
  rw [abs_le]
  unfold F2
  constructor <;> linarith

theorem F1_lipschitz : LipschitzWith 7 F1 := by
  have bound : ∀ x, ‖deriv F1 x‖ ≤ 7 := by
    intro x
    rw [deriv_F1, Real.norm_eq_abs]
    exact F2_abs_le x
  first
  | (apply lipschitzWith_of_nnnorm_deriv_le differentiable_F1
     intro x
     rw [← NNReal.coe_le_coe, coe_nnnorm]
     first
     | simpa using bound x
     | exact_mod_cast bound x)
  | (apply LipschitzWith.of_dist_le_mul
     intro a b
     rw [Real.dist_eq, Real.dist_eq]
     have h := Convex.norm_image_sub_le_of_norm_deriv_le
       (fun x _ => differentiable_F1 x) (fun x _ => bound x) convex_univ
       (Set.mem_univ b) (Set.mem_univ a)
     rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
     simpa using h)

theorem q_nonneg (x : ℝ) : 0 ≤ x * x / (1 + x * x) :=
  div_nonneg (mul_self_nonneg x) (D_pos x).le

theorem q_lt_one (x : ℝ) : x * x / (1 + x * x) < 1 := by
  rw [div_lt_iff₀ (D_pos x)]
  linarith

theorem F_ge (x : ℝ) : 1 - Real.cos x ≤ F x := by
  have := q_nonneg x
  unfold F
  linarith

theorem F_lt (x : ℝ) : F x < 2 - Real.cos x := by
  have := q_lt_one x
  unfold F
  linarith

theorem F_zero : F 0 = 0 := by
  unfold F
  simp

theorem F_pos {x : ℝ} (hx : x ≠ 0) : 0 < F x := by
  have h1 : 0 < x * x / (1 + x * x) := div_pos (mul_self_pos.mpr hx) (D_pos x)
  have h2 := Real.cos_le_one x
  unfold F
  linarith

theorem cos3pi_eq : Real.cos (3 * π) = -1 := by
  rw [show 3 * π = π + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi]

theorem F_two_pi : F (2 * π) < 1 := by
  have := F_lt (2 * π)
  rw [Real.cos_two_pi] at this
  linarith

theorem F_neg_two_pi : F (-(2 * π)) < 1 := by
  have := F_lt (-(2 * π))
  rw [Real.cos_neg, Real.cos_two_pi] at this
  linarith

theorem F_pi : 2 ≤ F π := by
  have := F_ge π
  rw [Real.cos_pi] at this
  linarith

theorem F_neg_pi : 2 ≤ F (-π) := by
  have := F_ge (-π)
  rw [Real.cos_neg, Real.cos_pi] at this
  linarith

theorem F_three_pi : 2 ≤ F (3 * π) := by
  have := F_ge (3 * π)
  rw [cos3pi_eq] at this
  linarith

theorem F_neg_three_pi : 2 ≤ F (-(3 * π)) := by
  have := F_ge (-(3 * π))
  rw [Real.cos_neg, cos3pi_eq] at this
  linarith

theorem exists_localMin (a b c : ℝ) (hac : a < c) (hcb : c < b) (ha : F c < F a)
    (hb : F c < F b) : ∃ x, a < x ∧ x < b ∧ IsLocalMin F x := by
  have hcont : Continuous F := differentiable_F.continuous
  obtain ⟨x, hx, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc a b)).exists_isMinOn
    ⟨c, hac.le, hcb.le⟩ hcont.continuousOn
  have hxc : F x ≤ F c := isMinOn_iff.mp hmin c ⟨hac.le, hcb.le⟩
  have hxa : a ≠ x := by
    intro h
    rw [← h] at hxc
    linarith
  have hxb : x ≠ b := by
    intro h
    rw [h] at hxc
    linarith
  have h1 : a < x := lt_of_le_of_ne hx.1 hxa
  have h2 : x < b := lt_of_le_of_ne hx.2 hxb
  exact ⟨x, h1, h2, hmin.isLocalMin (Icc_mem_nhds h1 h2)⟩

theorem not_convex : ¬ ConvexOn ℝ Set.univ F := by
  intro hconv
  have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * π))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have key : F π ≤ 1 / 2 * F 0 + 1 / 2 * F (2 * π) := by
    calc F π = F ((1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 * π)) := by
          congr 1
          simp only [smul_eq_mul]
          ring
      _ ≤ (1 / 2 : ℝ) • F 0 + (1 / 2 : ℝ) • F (2 * π) := h
      _ = 1 / 2 * F 0 + 1 / 2 * F (2 * π) := by simp only [smul_eq_mul]
  rw [F_zero] at key
  have h1 := F_two_pi
  have h2 := F_pi
  linarith

theorem solve : ∃ f : ℝ → ℝ,
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
    ¬ ConvexOn ℝ Set.univ f ∧
    (∀ x : ℝ, x ≠ 0 → f 0 < f x) ∧
    (∃ x y : ℝ, x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ IsLocalMin f x ∧ IsLocalMin f y) ∧
    (∃ M : ℝ, ∀ x, ‖deriv f x‖ ≤ M) ∧
    (∃ L : NNReal, LipschitzWith L (deriv f)) := by
  have hpi := Real.pi_pos
  obtain ⟨x1, hx1a, hx1b, hx1⟩ := exists_localMin π (3 * π) (2 * π)
    (by linarith) (by linarith) (by linarith [F_two_pi, F_pi])
    (by linarith [F_two_pi, F_three_pi])
  obtain ⟨x2, hx2a, hx2b, hx2⟩ := exists_localMin (-(3 * π)) (-π) (-(2 * π))
    (by linarith) (by linarith) (by linarith [F_neg_two_pi, F_neg_three_pi])
    (by linarith [F_neg_two_pi, F_neg_pi])
  refine ⟨F, differentiable_F, ?_, not_convex, ?_, ?_, ?_, ?_⟩
  · rw [deriv_F]
    exact differentiable_F1
  · intro x hx
    rw [F_zero]
    exact F_pos hx
  · refine ⟨x1, x2, ?_, ?_, ?_, hx1, hx2⟩
    · intro h
      linarith
    · intro h
      linarith
    · intro h
      linarith
  · refine ⟨2, fun x => ?_⟩
    rw [deriv_F, Real.norm_eq_abs]
    exact F1_abs_le x
  · refine ⟨7, ?_⟩
    rw [deriv_F]
    exact F1_lipschitz

end OMA.mo315834_proof

theorem OMA.solution : type_of% @OMA.S_mo_315834.main :=
  OMA.mo315834_proof.solve
