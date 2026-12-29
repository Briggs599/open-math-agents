import OMAStatements.S_mo_283344_c2
import Mathlib

namespace OMA.mo_283344_c2_proof

open OMA.S_mo_283344_c2 Matrix

/-- One-dimensional samples. -/
noncomputable def pts (v : Fin 4 → ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
  fun i => WithLp.toLp 2 (fun _ => v i)

theorem pts_apply (v : Fin 4 → ℝ) (i : Fin 4) (j : Fin 1) : pts v i j = v i := rfl

theorem gram (v : Fin 4 → ℝ) :
    (design (pts v))ᵀ * design (pts v) = Matrix.of (fun _ _ => ∑ i, v i ^ 2) := by
  ext a b
  simp [design, pts_apply, Matrix.mul_apply, sq]

theorem gram_inv (v : Fin 4 → ℝ) (h : ∑ i, v i ^ 2 ≠ 0) :
    ((design (pts v))ᵀ * design (pts v))⁻¹ =
      Matrix.of (fun _ _ => (∑ i, v i ^ 2)⁻¹) := by
  rw [gram]
  apply Matrix.inv_eq_left_inv
  ext a b
  fin_cases a
  fin_cases b
  simp [Matrix.mul_apply, h]

theorem coeff_eq (v y : Fin 4 → ℝ) (h : ∑ i, v i ^ 2 ≠ 0) :
    coeff (pts v) y = fun _ => (∑ i, v i ^ 2)⁻¹ * ∑ i, v i * y i := by
  unfold coeff
  rw [gram_inv v h]
  funext a
  simp [Matrix.mulVec, dotProduct, design, pts_apply]

theorem res_sq (v y : Fin 4 → ℝ) (h : ∑ i, v i ^ 2 ≠ 0) :
    ‖OMA.S_mo_283344_c2.residual (pts v) y‖ ^ 2 =
      ∑ i, (v i * ((∑ j, v j ^ 2)⁻¹ * ∑ j, v j * y j) - y i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold OMA.S_mo_283344_c2.residual
  rw [coeff_eq v y h]
  simp [Matrix.mulVec, dotProduct, design, pts_apply, PiLp.toLp_apply]

theorem norm_one (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ = |w 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

theorem dist_pts (v : Fin 4 → ℝ) (i j : Fin 4) : ‖pts v i - pts v j‖ = |v i - v j| := by
  rw [norm_one, PiLp.sub_apply, pts_apply, pts_apply]

theorem pts_ne (v : Fin 4 → ℝ) (i j : Fin 4) (h : v i ≠ v j) : pts v i ≠ pts v j := by
  intro e
  apply h
  have := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) e
  simpa [pts_apply] using this

/-- The samples `x`: class `1` at `-2, -1`, class `2` at `-2, -1`. -/
noncomputable def u : Fin 4 → ℝ := ![-2, -1, -2, -1]
/-- The samples `x'`: class `1` at `-2, -1`, class `2` moved to `1, 2`. -/
noncomputable def w : Fin 4 → ℝ := ![-2, -1, 1, 2]
/-- The labels. -/
noncomputable def y : Fin 4 → ℝ := ![1, 1, 2, 2]

theorem u0 : u 0 = -2 := rfl
theorem u1 : u 1 = -1 := rfl
theorem u2 : u 2 = -2 := rfl
theorem u3 : u 3 = -1 := rfl
theorem w0 : w 0 = -2 := rfl
theorem w1 : w 1 = -1 := rfl
theorem w2 : w 2 = 1 := rfl
theorem w3 : w 3 = 2 := rfl
theorem y0 : y 0 = 1 := rfl
theorem y1 : y 1 = 1 := rfl
theorem y2 : y 2 = 2 := rfl
theorem y3 : y 3 = 2 := rfl

theorem su : ∑ i, u i ^ 2 = 10 := by
  simp only [Fin.sum_univ_four, u0, u1, u2, u3]
  norm_num

theorem sw : ∑ i, w i ^ 2 = 10 := by
  simp only [Fin.sum_univ_four, w0, w1, w2, w3]
  norm_num

theorem ru : ‖OMA.S_mo_283344_c2.residual (pts u) y‖ ^ 2 = 19 / 10 := by
  rw [res_sq u y (by rw [su]; norm_num), su]
  simp only [Fin.sum_univ_four, u0, u1, u2, u3, y0, y1, y2, y3]
  norm_num

theorem rw_w : ‖OMA.S_mo_283344_c2.residual (pts w) y‖ ^ 2 = 91 / 10 := by
  rw [res_sq w y (by rw [sw]; norm_num), sw]
  simp only [Fin.sum_univ_four, w0, w1, w2, w3, y0, y1, y2, y3]
  norm_num

theorem gram_unit (v : Fin 4 → ℝ) (h : ∑ i, v i ^ 2 ≠ 0) :
    IsUnit ((design (pts v))ᵀ * design (pts v)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, gram]
  simpa using h

theorem adm_u : Admissible 1 2 (pts u) y := by
  refine ⟨by norm_num, ?_, ⟨0, 1, y0, y1, pts_ne u 0 1 (by rw [u0, u1]; norm_num)⟩,
    ⟨2, 3, y2, y3, pts_ne u 2 3 (by rw [u2, u3]; norm_num)⟩,
    gram_unit u (by rw [su]; norm_num)⟩
  intro i
  fin_cases i <;> norm_num [y]

theorem adm_w : Admissible 1 2 (pts w) y := by
  refine ⟨by norm_num, ?_, ⟨0, 1, y0, y1, pts_ne w 0 1 (by rw [w0, w1]; norm_num)⟩,
    ⟨2, 3, y2, y3, pts_ne w 2 3 (by rw [w2, w3]; norm_num)⟩,
    gram_unit w (by rw [sw]; norm_num)⟩
  intro i
  fin_cases i <;> norm_num [y]

theorem dists : ∀ i j k : Fin 4, y i = y j → y j ≠ y k →
    |u i - u j| = |w i - w j| ∧ |u i - u k| < |w i - w k| := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [y, u, w, abs_of_nonneg, abs_of_nonpos]

theorem hyp : ∀ i j k : Fin 4, y i = y j → y j ≠ y k →
    ‖pts u i - pts u j‖ = ‖pts w i - pts w j‖ ∧ ‖pts u i - pts u k‖ < ‖pts w i - pts w k‖ := by
  intro i j k h1 h2
  rw [dist_pts, dist_pts, dist_pts, dist_pts]
  exact dists i j k h1 h2

theorem main_aux : ¬ StrictConjecture ∧ ¬ WeakConjecture := by
  constructor
  · intro H
    have h := H 4 1 1 2 (pts u) (pts w) y adm_u adm_w hyp
    have h2 := mul_self_lt_mul_self (norm_nonneg _) h
    rw [← sq, ← sq, ru, rw_w] at h2
    norm_num at h2
  · intro H
    have h := H 4 1 1 2 (pts u) (pts w) y adm_u adm_w
      (fun i j k h1 h2 => ⟨(hyp i j k h1 h2).1, le_of_lt (hyp i j k h1 h2).2⟩)
    have h2 := mul_self_le_mul_self (norm_nonneg _) h
    rw [← sq, ← sq, ru, rw_w] at h2
    norm_num at h2

end OMA.mo_283344_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_283344_c2.main :=
  OMA.mo_283344_c2_proof.main_aux
