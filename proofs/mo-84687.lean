import OMAStatements.S_mo_84687
import Mathlib

namespace OMA.T6M84687
open OMA.S_mo_84687
open MeasureTheory

/-! ### Sums and products over the upper triangle -/

theorem sumU {m : ℕ} (F : Fin m × Fin m → ℝ) :
    ∑ p : UpperIdx m, F p.1 = ∑ i, ∑ j, if i ≤ j then F (i, j) else 0 := by
  have h := Finset.sum_subtype (p := fun p : Fin m × Fin m => p.1 ≤ p.2)
    (F := inferInstanceAs (Fintype (UpperIdx m)))
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≤ p.2) (fun p => by simp) F
  refine h.symm.trans ?_
  rw [Finset.sum_filter, Fintype.sum_prod_type]

theorem prodU {m : ℕ} (F : Fin m × Fin m → ℝ) :
    ∏ p : UpperIdx m, F p.1 = ∏ i, ∏ j, if i ≤ j then F (i, j) else 1 := by
  have h := Finset.prod_subtype (p := fun p : Fin m × Fin m => p.1 ≤ p.2)
    (F := inferInstanceAs (Fintype (UpperIdx m)))
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≤ p.2) (fun p => by simp) F
  refine h.symm.trans ?_
  rw [Finset.prod_filter, Fintype.prod_prod_type]

/-- Extension of the coordinates by zero. -/
noncomputable def ex {m : ℕ} (a : UpperIdx m → ℝ) (q : Fin m × Fin m) : ℝ :=
  if h : q.1 ≤ q.2 then a ⟨q, h⟩ else 0

theorem ex_coe {m : ℕ} (a : UpperIdx m → ℝ) (p : UpperIdx m) : ex a p.1 = a p :=
  dif_pos p.2

theorem symm_le {m : ℕ} (a : UpperIdx m → ℝ) {i j : Fin m} (h : i ≤ j) :
    toSymm a i j = ex a (i, j) := by
  simp [toSymm, ex, h]

theorem symm_gt {m : ℕ} (a : UpperIdx m → ℝ) {i j : Fin m} (h : j < i) :
    toSymm a i j = ex a (j, i) := by
  have h1 : ¬ i ≤ j := not_le.mpr h
  have h2 : j ≤ i := h.le
  simp [toSymm, ex, h1, h2]

/-- Indicator of the diagonal. -/
noncomputable def dq {m : ℕ} (q : Fin m × Fin m) : ℝ := if q.1 = q.2 then 1 else 0

/-- Multiplicity of a coordinate in `tr(A²)`. -/
noncomputable def cq {m : ℕ} (q : Fin m × Fin m) : ℝ := if q.1 = q.2 then 1 else 2

/-- One-dimensional integrals. -/
noncomputable def gq {m : ℕ} (q : Fin m × Fin m) : ℝ :=
  if q.1 = q.2 then Real.sqrt (2 * Real.pi) else Real.sqrt Real.pi

theorem tr_eq {m : ℕ} (a : UpperIdx m → ℝ) :
    Matrix.trace (toSymm a) = ∑ p : UpperIdx m, dq p.1 * a p := by
  have h : ∀ p : UpperIdx m, dq p.1 * a p = dq p.1 * ex a p.1 := by
    intro p
    rw [ex_coe]
  refine Eq.symm ((Finset.sum_congr rfl fun p _ => h p).trans
    ((sumU (fun q => dq q * ex a q)).trans ?_))
  show _ = ∑ i : Fin m, toSymm a i i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · show (if i ≤ i then dq (i, i) * ex a (i, i) else 0) = toSymm a i i
    rw [symm_le a (le_refl i)]
    simp [dq]
  · intro j _ hj
    have hj' : ¬ i = j := fun h => hj h.symm
    simp [dq, hj']
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem trsq_eq {m : ℕ} (a : UpperIdx m → ℝ) :
    Matrix.trace (toSymm a * toSymm a) = ∑ p : UpperIdx m, cq p.1 * a p ^ 2 := by
  have h : ∀ p : UpperIdx m, cq p.1 * a p ^ 2 = cq p.1 * ex a p.1 ^ 2 := by
    intro p
    rw [ex_coe]
  have hr : ∑ p : UpperIdx m, cq p.1 * a p ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, if i ≤ j then cq (i, j) * ex a (i, j) ^ 2 else 0 :=
    (Finset.sum_congr rfl fun p _ => h p).trans (sumU (fun q => cq q * ex a q ^ 2))
  have hl : Matrix.trace (toSymm a * toSymm a) =
      ∑ i : Fin m, ∑ j : Fin m, toSymm a i j * toSymm a j i := rfl
  have h1 : ∀ i j : Fin m, toSymm a i j * toSymm a j i =
      (if i ≤ j then ex a (i, j) ^ 2 else 0) + (if j < i then ex a (j, i) ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [symm_le a hij.le, symm_gt a hij, if_pos hij.le, if_neg (not_lt.mpr hij.le)]
      ring
    · subst hij
      rw [symm_le a (le_refl i), if_pos (le_refl i), if_neg (lt_irrefl i)]
      ring
    · rw [symm_gt a hij, symm_le a hij.le, if_neg (not_le.mpr hij), if_pos hij]
      ring
  have h2 : ∀ i j : Fin m, (if i ≤ j then cq (i, j) * ex a (i, j) ^ 2 else 0) =
      (if i ≤ j then ex a (i, j) ^ 2 else 0) + (if i < j then ex a (i, j) ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · have h3 : cq (i, j) = 2 := if_neg hij.ne
      rw [if_pos hij.le, if_pos hij.le, if_pos hij, h3]
      ring
    · subst hij
      have h3 : cq (i, i) = 1 := if_pos rfl
      rw [if_pos (le_refl i), if_pos (le_refl i), if_neg (lt_irrefl i), h3]
      ring
    · rw [if_neg (not_le.mpr hij), if_neg (not_le.mpr hij), if_neg (not_lt.mpr hij.le)]
      ring
  rw [hl, hr]
  simp only [h1, h2, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

theorem weight_eq {m : ℕ} (x : ℝ) (a : UpperIdx m → ℝ) :
    weight x a = Real.exp (-(1 / 2 : ℝ) * (∑ p : UpperIdx m, cq p.1 * a p ^ 2) -
      x * (∑ p : UpperIdx m, dq p.1 * a p) ^ 2) := by
  show Real.exp (-(1 / 2 : ℝ) * Matrix.trace (toSymm a * toSymm a) -
    x * (Matrix.trace (toSymm a)) ^ 2) = _
  rw [trsq_eq, tr_eq]

theorem sum_dq (m : ℕ) : ∑ p : UpperIdx m, dq p.1 = (m : ℝ) := by
  have h := tr_eq (fun _ : UpperIdx m => (1 : ℝ))
  have h1 : Matrix.trace (toSymm (fun _ : UpperIdx m => (1 : ℝ))) = (m : ℝ) := by
    simp [Matrix.trace, toSymm]
  rw [h1] at h
  rw [h]
  exact Finset.sum_congr rfl fun p _ => (mul_one _).symm

/-! ### The value at zero -/

theorem Z0_prod (m : ℕ) :
    Z m 0 = ∏ p : UpperIdx m, Real.sqrt (Real.pi / (cq p.1 / 2)) := by
  have h : ∀ a : UpperIdx m → ℝ, weight 0 a =
      ∏ p : UpperIdx m, Real.exp (-(cq p.1 / 2) * a p ^ 2) := by
    intro a
    rw [weight_eq, ← Real.exp_sum]
    congr 1
    rw [zero_mul, sub_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h1 : Z m 0 = ∫ a : UpperIdx m → ℝ,
      ∏ p : UpperIdx m, Real.exp (-(cq p.1 / 2) * a p ^ 2) := by
    show (∫ a : UpperIdx m → ℝ, weight 0 a) = _
    simp only [h]
  rw [h1]
  refine (integral_fintype_prod_volume_eq_prod
    (fun (r : UpperIdx m) (t : ℝ) => Real.exp (-(cq r.1 / 2) * t ^ 2))).trans ?_
  exact Finset.prod_congr rfl fun p _ => integral_gaussian _

theorem row_prod {m : ℕ} (s t : ℝ) (i : Fin m) :
    (∏ j : Fin m, if i ≤ j then (if i = j then s else t) else 1) =
      s * t ^ (m - 1 - (i : ℕ)) := by
  have h : ∀ j : Fin m, (if i ≤ j then (if i = j then s else t) else 1) =
      (if i = j then s else 1) * (if i < j then t else 1) := by
    intro j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, hij.le, hij.ne]
    · subst hij
      simp
    · simp [not_le.mpr hij, hij.ne', not_lt.mpr hij.le]
  have hc : (Finset.univ.filter fun j : Fin m => i < j).card = m - 1 - (i : ℕ) := by
    have h3 : (Finset.univ.filter fun j : Fin m => i < j) = Finset.Ioi i := by
      ext j
      simp
    rw [h3, Fin.card_Ioi]
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_mul_distrib, Finset.prod_ite_eq,
    if_pos (Finset.mem_univ i), ← Finset.prod_filter, Finset.prod_const, hc]

theorem exp_count (m : ℕ) : (∑ i : Fin m, (m - 1 - (i : ℕ))) * 2 = m * (m - 1) := by
  have h1 : ∑ i : Fin m, (m - 1 - (i : ℕ)) = ∑ i ∈ Finset.range m, (m - 1 - i) :=
    Fin.sum_univ_eq_sum_range (fun i => m - 1 - i) m
  have h2 : ∑ i ∈ Finset.range m, (m - 1 - i) = ∑ i ∈ Finset.range m, i :=
    Finset.sum_range_reflect (fun i => i) m
  rw [h1, h2, Finset.sum_range_id_mul_two]

theorem sqrt_pow_rpow {y : ℝ} (hy : 0 ≤ y) (n : ℕ) {e : ℝ} (h : 1 / 2 * (n : ℝ) = e) :
    Real.sqrt y ^ n = Real.rpow y e := by
  show Real.sqrt y ^ n = y ^ e
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy, h]

theorem Z0_eq (m : ℕ) : Z m 0 = Real.rpow (2 * Real.pi) ((m : ℝ) / 2) *
    Real.rpow Real.pi ((m * (m - 1) : ℕ) / 4 : ℝ) := by
  have h : ∀ p : UpperIdx m, Real.sqrt (Real.pi / (cq p.1 / 2)) = gq p.1 := by
    intro p
    unfold cq gq
    by_cases hp : p.1.1 = p.1.2
    · rw [if_pos hp, if_pos hp]
      congr 1
      ring
    · rw [if_neg hp, if_neg hp]
      congr 1
      ring
  have h1 : Z m 0 = ∏ i : Fin m, (Real.sqrt (2 * Real.pi) *
      Real.sqrt Real.pi ^ (m - 1 - (i : ℕ))) := by
    rw [Z0_prod]
    refine (Finset.prod_congr rfl fun p _ => h p).trans ((prodU gq).trans ?_)
    exact Finset.prod_congr rfl fun i _ =>
      row_prod (Real.sqrt (2 * Real.pi)) (Real.sqrt Real.pi) i
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]
  congr 1
  · exact sqrt_pow_rpow (by positivity) m (by ring)
  · refine sqrt_pow_rpow Real.pi_pos.le _ ?_
    have h2 : ((∑ i : Fin m, (m - 1 - (i : ℕ)) : ℕ) : ℝ) * 2 = ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast exp_count m
    linarith

theorem Z0_pos (m : ℕ) : 0 < Z m 0 := by
  rw [Z0_eq]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos Real.pi_pos _)

/-! ### The rank-one change of variables -/

/-- The linear map `a ↦ a + c (tr a) d`, `d` the diagonal indicator. -/
noncomputable def shear (m : ℕ) (c : ℝ) : Matrix (UpperIdx m) (UpperIdx m) ℝ :=
  1 + Matrix.replicateCol Unit (fun p : UpperIdx m => c * dq p.1) *
    Matrix.replicateRow Unit (fun p : UpperIdx m => dq p.1)

theorem dq_sq {m : ℕ} (q : Fin m × Fin m) : dq q * dq q = dq q := by
  unfold dq
  split_ifs <;> norm_num

theorem shear_det (m : ℕ) (c : ℝ) : (shear m c).det = 1 + c * (m : ℝ) := by
  unfold shear
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow, ← sum_dq m, Finset.mul_sum]
  congr 1
  show ∑ p : UpperIdx m, dq p.1 * (c * dq p.1) = ∑ p : UpperIdx m, c * dq p.1
  refine Finset.sum_congr rfl fun p _ => ?_
  linear_combination c * dq_sq p.1

theorem shear_apply {m : ℕ} (c : ℝ) (a : UpperIdx m → ℝ) (p : UpperIdx m) :
    Matrix.toLin' (shear m c) a p = a p + c * dq p.1 * ∑ r : UpperIdx m, dq r.1 * a r := by
  rw [Matrix.toLin'_apply]
  unfold shear
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  rw [Finset.mul_sum]
  show ∑ r : UpperIdx m, (Matrix.replicateCol Unit (fun p : UpperIdx m => c * dq p.1) *
    Matrix.replicateRow Unit (fun p : UpperIdx m => dq p.1)) p r * a r = _
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_unique]
  show c * dq p.1 * dq r.1 * a r = c * dq p.1 * (dq r.1 * a r)
  ring

theorem weight_shear {m : ℕ} {x c : ℝ}
    (key : 2 * c + c ^ 2 * (m : ℝ) + 2 * x * (1 + c * (m : ℝ)) ^ 2 = 0) (a : UpperIdx m → ℝ) :
    weight x (Matrix.toLin' (shear m c) a) = weight 0 a := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∑ r : UpperIdx m, dq r.1 * a r = s := ⟨_, rfl⟩
  have h1 : ∑ p : UpperIdx m, cq p.1 * Matrix.toLin' (shear m c) a p ^ 2 =
      (∑ p : UpperIdx m, cq p.1 * a p ^ 2) + 2 * c * s * s + c ^ 2 * s ^ 2 * (m : ℝ) := by
    have h3 : ∀ p : UpperIdx m, cq p.1 * Matrix.toLin' (shear m c) a p ^ 2 =
        cq p.1 * a p ^ 2 + 2 * c * s * (dq p.1 * a p) + c ^ 2 * s ^ 2 * dq p.1 := by
      intro p
      rw [shear_apply, hs]
      unfold cq dq
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun p _ => h3 p, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_dq, hs]
  have h2 : ∑ p : UpperIdx m, dq p.1 * Matrix.toLin' (shear m c) a p =
      s + c * s * (m : ℝ) := by
    have h3 : ∀ p : UpperIdx m, dq p.1 * Matrix.toLin' (shear m c) a p =
        dq p.1 * a p + c * s * dq p.1 := by
      intro p
      rw [shear_apply, hs]
      linear_combination c * s * dq_sq p.1
    rw [Finset.sum_congr rfl fun p _ => h3 p, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_dq, hs]
  rw [weight_eq, weight_eq, h1, h2, hs]
  congr 1
  linear_combination (-(s ^ 2) / 2) * key

theorem weight_cont {m : ℕ} (x : ℝ) : Continuous (fun a : UpperIdx m → ℝ => weight x a) := by
  have h : (fun a : UpperIdx m → ℝ => weight x a) = fun a =>
      Real.exp (-(1 / 2 : ℝ) * (∑ p : UpperIdx m, cq p.1 * a p ^ 2) -
        x * (∑ p : UpperIdx m, dq p.1 * a p) ^ 2) := funext fun a => weight_eq x a
  rw [h]
  fun_prop

theorem Z_ratio (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Z m x = (Real.sqrt (1 + 2 * (m : ℝ) * x))⁻¹ * Z m 0 := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpos : 0 < 1 + 2 * (m : ℝ) * x := by positivity
  obtain ⟨q, hq⟩ : ∃ q : ℝ, Real.sqrt (1 + 2 * (m : ℝ) * x) = q := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.sqrt_pos.mpr hpos
  have hq2 : q ^ 2 = 1 + 2 * (m : ℝ) * x := hq ▸ Real.sq_sqrt hpos.le
  have hq1 : 1 + q ≠ 0 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * (q * (1 + q)) = -2 * x :=
    ⟨-2 * x / (q * (1 + q)), div_mul_cancel₀ _ (mul_ne_zero hq0.ne' hq1)⟩
  have hk : (1 + c * (m : ℝ)) * q = 1 := by
    apply mul_right_cancel₀ hq1
    linear_combination (m : ℝ) * hc + hq2
  have key : 2 * c + c ^ 2 * (m : ℝ) + 2 * x * (1 + c * (m : ℝ)) ^ 2 = 0 := by
    linear_combination (1 + c * (m : ℝ)) ^ 2 * hc -
      c * ((1 + c * (m : ℝ)) + (1 + c * (m : ℝ)) * q + 1) * hk
  have hkinv : 1 + c * (m : ℝ) = q⁻¹ := eq_inv_of_mul_eq_one_left hk
  have hne : (shear m c).det ≠ 0 := by
    rw [shear_det, hkinv]
    exact inv_ne_zero hq0.ne'
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hne
  have hcont : Continuous (Matrix.toLin' (shear m c)) := LinearMap.continuous_on_pi _
  have h1 : ∫ a, weight x a ∂(Measure.map (Matrix.toLin' (shear m c)) volume) =
      ∫ a, weight x (Matrix.toLin' (shear m c) a) :=
    integral_map hcont.measurable.aemeasurable (weight_cont x).aestronglyMeasurable
  have h2 : ∫ a, weight x (Matrix.toLin' (shear m c) a) = Z m 0 := by
    simp only [weight_shear key]
    rfl
  rw [h2, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), shear_det, hkinv,
    inv_inv, abs_of_pos hq0, smul_eq_mul] at h1
  have h3 : q * Z m x = Z m 0 := h1
  rw [hq, ← h3, ← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul]

theorem Fm_eq (m : ℕ) (x y : ℝ) (hx : Z m x ≠ 0) :
    Fm m x y = (Z m x / Z m 0) * expDet m x y := by
  have h : ∀ a : UpperIdx m → ℝ,
      |Matrix.det (y • (1 : Matrix (Fin m) (Fin m) ℝ) + toSymm a)| *
        Real.exp (-x * (Matrix.trace (toSymm a)) ^ 2) * weight 0 a =
      |Matrix.det (y • (1 : Matrix (Fin m) (Fin m) ℝ) + toSymm a)| * weight x a := by
    intro a
    rw [mul_assoc]
    congr 1
    show Real.exp (-x * (Matrix.trace (toSymm a)) ^ 2) *
      Real.exp (-(1 / 2 : ℝ) * Matrix.trace (toSymm a * toSymm a) -
        0 * (Matrix.trace (toSymm a)) ^ 2) =
      Real.exp (-(1 / 2 : ℝ) * Matrix.trace (toSymm a * toSymm a) -
        x * (Matrix.trace (toSymm a)) ^ 2)
    rw [← Real.exp_add]
    congr 1
    ring
  unfold Fm expDet
  simp only [h]
  rw [div_mul_eq_mul_div, ← mul_assoc (Z m x), mul_inv_cancel₀ hx, one_mul, div_eq_inv_mul]

end OMA.T6M84687

theorem OMA.solution : type_of% @OMA.S_mo_84687.main := by
  intro m x y hx
  have h0 := OMA.T6M84687.Z0_pos m
  have hr := OMA.T6M84687.Z_ratio m hx
  have hpos : 0 < 1 + 2 * (m : ℝ) * x := by positivity
  have hq : 0 < (Real.sqrt (1 + 2 * (m : ℝ) * x))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hZ : 0 < OMA.S_mo_84687.Z m x := by
    rw [hr]
    exact mul_pos hq h0
  refine ⟨hZ, OMA.T6M84687.Z0_eq m, ?_, OMA.T6M84687.Fm_eq m x y hZ.ne'⟩
  rw [hr, mul_div_assoc, div_self h0.ne', mul_one]
