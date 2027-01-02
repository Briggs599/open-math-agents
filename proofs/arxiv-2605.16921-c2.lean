import OMAStatements.S_arxiv_2605_16921_c2
import Mathlib

/-! The statement is false for `d = 2`. Take a random lattice `g ℤ³` of determinant at most one and
project its primitive points `(x, t)` with `0 < t` and `t ^ 3 ≤ det g` to `x / t`. -/

namespace ProjLat

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open OMA.S_arxiv_2605_16921_c2

/-- Three by three real matrices, as functions (so that `volume` is Lebesgue measure). -/
abbrev G := Fin 3 → Fin 3 → ℝ

/-- Determinant. -/
noncomputable def dt (g : G) : ℝ := Matrix.det (Matrix.of g)

/-- Left multiplication by `M`. -/
noncomputable def lm (M : Matrix (Fin 3) (Fin 3) ℝ) (g : G) : G := fun i j => ∑ k, M i k * g k j

/-- Right multiplication by an integer matrix. -/
noncomputable def rm (g : G) (h : Matrix (Fin 3) (Fin 3) ℤ) : G := fun i j => ∑ k, g i k * (h k j : ℝ)

/-- The matrix of the affine map `x ↦ A x + b`. -/
def aff (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A 0 0, A 0 1, b 0; A 1 0, A 1 1, b 1; 0, 0, 1]

/-- Primitive integer vectors. -/
def Prim (z : Fin 3 → ℤ) : Prop := ∀ e : ℤ, (∀ i, e ∣ z i) → IsUnit e

/-- The linear forms given by the rows of `g`. -/
noncomputable def row (g : G) (i : Fin 3) (z : Fin 3 → ℤ) : ℝ := ∑ j, g i j * (z j : ℝ)

/-- The vectors that are used. -/
def Adm (g : G) (z : Fin 3 → ℤ) : Prop := Prim z ∧ 0 < row g 2 z ∧ row g 2 z ^ 3 ≤ dt g

/-- The projected point. -/
noncomputable def pt (g : G) (z : Fin 3 → ℤ) : Point 2 :=
  fun i => row g i.castSucc z / row g 2 z

/-- The configuration of `g`. -/
noncomputable def Lam (g : G) : Configuration 2 := ⟨{p | ∃ z, Adm g z ∧ p = pt g z}⟩

/-- No affine relation with integer coefficients. -/
def QInd (s : Set (Point 2)) : Prop :=
  ∀ (r : ℕ) (p : Fin r → Point 2) (c : Fin r → ℤ), Function.Injective p → (∀ i, p i ∈ s) →
    ∑ i, c i = 0 → ∑ i, (c i : ℝ) • p i = 0 → c = 0

/-- No triangle of small nonzero area. -/
def Tri (s : Set (Point 2)) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s,
    ¬ (0 < (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) ∧
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) < 1)

/-! ### Part A: algebra -/

theorem dt_eq (g : G) : dt g = g 0 0 * g 1 1 * g 2 2 - g 0 0 * g 1 2 * g 2 1 -
    g 0 1 * g 1 0 * g 2 2 + g 0 1 * g 1 2 * g 2 0 + g 0 2 * g 1 0 * g 2 1 -
    g 0 2 * g 1 1 * g 2 0 := by
  unfold dt
  rw [Matrix.det_fin_three]
  rfl

theorem row_eq (g : G) (i : Fin 3) (z : Fin 3 → ℤ) :
    row g i z = g i 0 * z 0 + g i 1 * z 1 + g i 2 * z 2 := by
  unfold row
  rw [Fin.sum_univ_three]

theorem row_rm (g : G) (h : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) (z : Fin 3 → ℤ) :
    row (rm g h) i z = row g i (h.mulVec z) := by
  rw [row_eq, row_eq]
  simp only [rm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  push_cast
  ring

theorem dt_rm (g : G) (h : Matrix (Fin 3) (Fin 3) ℤ) : dt (rm g h) = dt g * (h.det : ℝ) := by
  rw [dt_eq, dt_eq, Matrix.det_fin_three]
  simp only [rm, Fin.sum_univ_three]
  push_cast
  ring

theorem rm_rm (g : G) (h k : Matrix (Fin 3) (Fin 3) ℤ) : rm (rm g h) k = rm g (h * k) := by
  funext i j
  simp only [rm, Matrix.mul_apply, Fin.sum_univ_three]
  push_cast
  ring

theorem rm_one (g : G) : rm g 1 = g := by
  funext i j
  simp only [rm, Matrix.one_apply]
  simp

theorem prim_mulVec (h : Matrix (Fin 3) (Fin 3) ℤ) (hh : h.det = 1) (z : Fin 3 → ℤ)
    (hz : Prim z) : Prim (h.mulVec z) := by
  intro e he
  refine hz e fun i => ?_
  have h1 : h.adjugate.mulVec (h.mulVec z) = z := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hh, one_smul, Matrix.one_mulVec]
  rw [← h1]
  change e ∣ ∑ j, h.adjugate i j * h.mulVec z j
  exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (he j) _

theorem lam_rm_subset (g : G) (h : Matrix (Fin 3) (Fin 3) ℤ) (hh : h.det = 1) :
    (Lam (rm g h)).points ⊆ (Lam g).points := by
  rintro p ⟨z, ⟨hz, h1, h2⟩, rfl⟩
  rw [row_rm] at h1 h2
  rw [dt_rm, hh, Int.cast_one, mul_one] at h2
  refine ⟨h.mulVec z, ⟨prim_mulVec h hh z hz, h1, h2⟩, ?_⟩
  funext i
  simp only [pt, row_rm]

theorem config_ext {S T : Configuration 2} (h : S.points = T.points) : S = T := by
  cases S
  cases T
  simp only at h
  rw [h]

theorem lam_rm (g : G) (h : Matrix (Fin 3) (Fin 3) ℤ) (hh : h.det = 1) : Lam (rm g h) = Lam g := by
  refine config_ext (Subset.antisymm (lam_rm_subset g h hh) ?_)
  have h1 : h.adjugate.det = 1 := by
    have h2 := congrArg Matrix.det (Matrix.mul_adjugate h)
    rw [hh, one_smul, Matrix.det_mul, hh, one_mul, Matrix.det_one] at h2
    exact h2
  have h3 := lam_rm_subset (rm g h) h.adjugate h1
  rwa [rm_rm, Matrix.mul_adjugate, hh, one_smul, rm_one] at h3

theorem lam_smul_subset (g : G) (c : ℝ) (hc : 0 < c) :
    (Lam (c • g)).points ⊆ (Lam g).points := by
  have hr : ∀ i z, row (c • g) i z = c * row g i z := by
    intro i z
    rw [row_eq, row_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hd : dt (c • g) = c ^ 3 * dt g := by
    rw [dt_eq, dt_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rintro p ⟨z, ⟨hz, h1, h2⟩, rfl⟩
  rw [hr] at h1 h2
  rw [hd, mul_pow] at h2
  refine ⟨z, ⟨hz, (mul_pos_iff_of_pos_left hc).mp h1,
    le_of_mul_le_mul_left h2 (pow_pos hc 3)⟩, ?_⟩
  funext i
  simp only [pt, hr]
  exact mul_div_mul_left _ _ hc.ne'

theorem lam_smul (g : G) (c : ℝ) (hc : 0 < c) : Lam (c • g) = Lam g := by
  refine config_ext (Subset.antisymm (lam_smul_subset g c hc) ?_)
  have h3 := lam_smul_subset (c • g) c⁻¹ (inv_pos.mpr hc)
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h3

theorem lam_aff (g : G) (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (hA : A.det = 1) :
    Lam (lm (aff A b) g) = (Lam g).affine A b := by
  have e0 : ∀ j, lm (aff A b) g 0 j = A 0 0 * g 0 j + A 0 1 * g 1 j + b 0 * g 2 j := by
    intro j
    simp [lm, aff, Fin.sum_univ_three]
  have e1 : ∀ j, lm (aff A b) g 1 j = A 1 0 * g 0 j + A 1 1 * g 1 j + b 1 * g 2 j := by
    intro j
    simp [lm, aff, Fin.sum_univ_three]
  have e2 : ∀ j, lm (aff A b) g 2 j = g 2 j := by
    intro j
    simp [lm, aff, Fin.sum_univ_three]
  have r0 : ∀ z, row (lm (aff A b) g) 0 z =
      A 0 0 * row g 0 z + A 0 1 * row g 1 z + b 0 * row g 2 z := by
    intro z
    simp only [row_eq, e0]
    ring
  have r1 : ∀ z, row (lm (aff A b) g) 1 z =
      A 1 0 * row g 0 z + A 1 1 * row g 1 z + b 1 * row g 2 z := by
    intro z
    simp only [row_eq, e1]
    ring
  have r2 : ∀ z, row (lm (aff A b) g) 2 z = row g 2 z := by
    intro z
    simp only [row_eq, e2]
  have hd : dt (lm (aff A b) g) = dt g := by
    have h1 : dt (lm (aff A b) g) = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * dt g := by
      rw [dt_eq, dt_eq]
      simp only [e0, e1, e2]
      ring
    rw [h1, ← Matrix.det_fin_two, hA, one_mul]
  have hadm : ∀ z, Adm (lm (aff A b) g) z ↔ Adm g z := by
    intro z
    unfold Adm
    rw [r2, hd]
  have hpt : ∀ z, Adm g z → pt (lm (aff A b) g) z = A.mulVec (pt g z) + b := by
    intro z hz
    have ht : row g 2 z ≠ 0 := hz.2.1.ne'
    funext i
    fin_cases i
    · change row (lm (aff A b) g) 0 z / row (lm (aff A b) g) 2 z = A.mulVec (pt g z) 0 + b 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, r0, r2]
      change _ = A 0 0 * (row g 0 z / row g 2 z) + A 0 1 * (row g 1 z / row g 2 z) + b 0
      field_simp
    · change row (lm (aff A b) g) 1 z / row (lm (aff A b) g) 2 z = A.mulVec (pt g z) 1 + b 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, r1, r2]
      change _ = A 1 0 * (row g 0 z / row g 2 z) + A 1 1 * (row g 1 z / row g 2 z) + b 1
      field_simp
  refine config_ext (Subset.antisymm ?_ ?_)
  · rintro p ⟨z, hz, rfl⟩
    have h1 := (hadm z).mp hz
    exact ⟨pt g z, ⟨z, h1, rfl⟩, (hpt z h1).symm⟩
  · rintro p ⟨q, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, (hadm z).mpr hz, (hpt z hz).symm⟩

theorem prim_bezout (z : Fin 3 → ℤ) (hz : Prim z) : ∃ u : Fin 3 → ℤ, ∑ i, u i * z i = 1 := by
  obtain ⟨e, he⟩ := (IsPrincipalIdealRing.principal (Ideal.span (range z))).principal
  have h1 : ∀ i, e ∣ z i := by
    intro i
    rw [← Ideal.mem_span_singleton]
    have h2 : z i ∈ Ideal.span (range z) := Ideal.subset_span (mem_range_self i)
    rw [he] at h2
    exact h2
  have h3 : (1 : ℤ) ∈ Ideal.span (range z) := by
    rw [he]
    exact Ideal.mem_span_singleton.mpr (hz e h1).dvd
  exact Ideal.mem_span_range_iff_exists_fun.mp h3

theorem adm_dt_pos (g : G) (z : Fin 3 → ℤ) (hz : Adm g z) : 0 < dt g :=
  lt_of_lt_of_le (pow_pos hz.2.1 3) hz.2.2

theorem ker_zero (g : G) (hg : dt g ≠ 0) (v : Fin 3 → ℝ) (hv : ∀ i, ∑ j, g i j * v j = 0) :
    v = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero (M := Matrix.of g) hg (funext hv)

theorem pt_inj (g : G) (z w : Fin 3 → ℤ) (hz : Adm g z) (hw : Adm g w) (h : pt g z = pt g w) :
    z = w := by
  have tz := hz.2.1
  have tw := hw.2.1
  have h1 : ∀ i, row g i z * row g 2 w = row g i w * row g 2 z := by
    intro i
    fin_cases i
    · exact (div_eq_div_iff tz.ne' tw.ne').mp (congrFun h 0)
    · exact (div_eq_div_iff tz.ne' tw.ne').mp (congrFun h 1)
    · exact mul_comm _ _
  have h2 := ker_zero g (adm_dt_pos g z hz).ne'
    (fun j => row g 2 w * (z j : ℝ) - row g 2 z * (w j : ℝ)) (by
      intro i
      have h3 := h1 i
      rw [row_eq g i z, row_eq g i w] at h3
      rw [Fin.sum_univ_three]
      linear_combination h3)
  have h4 : ∀ j, row g 2 w * (z j : ℝ) = row g 2 z * (w j : ℝ) := fun j =>
    sub_eq_zero.mp (congrFun h2 j)
  obtain ⟨u, hu⟩ := prim_bezout z hz.1
  have hcross : ∀ j k, z k * w j = w k * z j := by
    intro j k
    have h5 : (row g 2 w * row g 2 z) * ((z k : ℝ) * w j) =
        (row g 2 w * row g 2 z) * ((w k : ℝ) * z j) := by
      linear_combination (row g 2 z * (w j : ℝ)) * h4 k - (row g 2 z * (w k : ℝ)) * h4 j
    have h6 := mul_left_cancel₀ (mul_pos tw tz).ne' h5
    exact_mod_cast h6
  have h7 : ∀ j, w j = (∑ k, u k * w k) * z j := by
    intro j
    calc w j = (∑ k, u k * z k) * w j := by rw [hu, one_mul]
      _ = (∑ k, u k * w k) * z j := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, mul_assoc, hcross j k]
  have h8 : IsUnit (∑ k, u k * w k) := hw.1 _ fun j => ⟨z j, h7 j⟩
  rcases Int.isUnit_iff.mp h8 with h9 | h9
  · funext j
    rw [h7 j, h9, one_mul]
  · exfalso
    have h10 : row g 2 w = -row g 2 z := by
      rw [row_eq g 2 w, row_eq g 2 z, h7 0, h7 1, h7 2, h9]
      push_cast
      ring
    linarith

theorem lam_tri (g : G) : Tri (Lam g).points := by
  rintro p ⟨z, hz, rfl⟩ q ⟨w, hw, rfl⟩ r ⟨v, hv, rfl⟩ ⟨h1, h2⟩
  have tz := hz.2.1
  have tw := hw.2.1
  have tv := hv.2.1
  have hD := adm_dt_pos g z hz
  let N : ℤ := z 0 * (w 1 * v 2 - w 2 * v 1) - z 1 * (w 0 * v 2 - w 2 * v 0) +
    z 2 * (w 0 * v 1 - w 1 * v 0)
  have hN : dt g * (N : ℝ) = ((pt g w 0 - pt g z 0) * (pt g v 1 - pt g z 1) -
      (pt g w 1 - pt g z 1) * (pt g v 0 - pt g z 0)) *
      (row g 2 z * row g 2 w * row g 2 v) := by
    have h3 : ((pt g w 0 - pt g z 0) * (pt g v 1 - pt g z 1) -
        (pt g w 1 - pt g z 1) * (pt g v 0 - pt g z 0)) *
        (row g 2 z * row g 2 w * row g 2 v) =
        row g 0 z * (row g 1 w * row g 2 v - row g 2 w * row g 1 v) -
        row g 1 z * (row g 0 w * row g 2 v - row g 2 w * row g 0 v) +
        row g 2 z * (row g 0 w * row g 1 v - row g 1 w * row g 0 v) := by
      change ((row g 0 w / row g 2 w - row g 0 z / row g 2 z) *
        (row g 1 v / row g 2 v - row g 1 z / row g 2 z) -
        (row g 1 w / row g 2 w - row g 1 z / row g 2 z) *
        (row g 0 v / row g 2 v - row g 0 z / row g 2 z)) * _ = _
      have a1 := tz.ne'
      have a2 := tw.ne'
      have a3 := tv.ne'
      field_simp
      ring
    rw [h3, dt_eq]
    simp only [row_eq, N]
    push_cast
    ring
  have h4 : row g 2 z * row g 2 w * row g 2 v ≤ dt g := by
    have h5 : (row g 2 z * row g 2 w * row g 2 v) ^ 3 ≤ dt g ^ 3 := by
      calc (row g 2 z * row g 2 w * row g 2 v) ^ 3
          = row g 2 z ^ 3 * row g 2 w ^ 3 * row g 2 v ^ 3 := by ring
        _ ≤ dt g * dt g * dt g :=
          mul_le_mul (mul_le_mul hz.2.2 hw.2.2 (by positivity) hD.le) hv.2.2
            (by positivity) (by positivity)
        _ = dt g ^ 3 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) hD.le h5
  have hT : 0 < row g 2 z * row g 2 w * row g 2 v := mul_pos (mul_pos tz tw) tv
  have h6 : 0 < dt g * (N : ℝ) := by
    rw [hN]
    exact mul_pos h1 hT
  have h7 : dt g * (N : ℝ) < dt g * 1 := by
    rw [hN, mul_one]
    exact lt_of_lt_of_le (mul_lt_of_lt_one_left hT h2) h4
  have h8 : (0 : ℝ) < N := (mul_pos_iff_of_pos_left hD).mp h6
  have h9 : (N : ℝ) < 1 := lt_of_mul_lt_mul_left h7 hD.le
  have h10 : 0 < N := by exact_mod_cast h8
  have h11 : N < 1 := by exact_mod_cast h9
  omega

theorem row_finite (g : G) (hg : dt g ≠ 0) (B : ℝ) :
    {z : Fin 3 → ℤ | ∀ i, |row g i z| ≤ B}.Finite := by
  have hunit : IsUnit (Matrix.of g).det := isUnit_iff_ne_zero.mpr hg
  have hcont : Continuous fun v : Fin 3 → ℝ => ((Matrix.of g)⁻¹).mulVec v :=
    Continuous.matrix_mulVec continuous_const continuous_id
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : Fin 3 → ℝ) B).image hcont).isBounded.subset_closedBall 0
  refine (Set.finite_Icc (fun _ : Fin 3 => -⌈R⌉) (fun _ => ⌈R⌉)).subset ?_
  intro z hz
  have hB : 0 ≤ B := (abs_nonneg _).trans (hz 0)
  have h1 : (fun i => row g i z) ∈ Metric.closedBall (0 : Fin 3 → ℝ) B := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
    exact hz
  have h2 := hR (mem_image_of_mem _ h1)
  have h3 : ((Matrix.of g)⁻¹).mulVec (fun i => row g i z) = fun j => (z j : ℝ) := by
    have h4 : (fun i => row g i z) = (Matrix.of g).mulVec (fun j => (z j : ℝ)) := rfl
    rw [h4, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have h5 : (fun j => (z j : ℝ)) ∈ Metric.closedBall (0 : Fin 3 → ℝ) R := by
    rw [← h3]
    exact h2
  rw [mem_closedBall_zero_iff] at h5
  have h6 : ∀ j, |(z j : ℝ)| ≤ (⌈R⌉ : ℝ) := fun j =>
    ((norm_le_pi_norm (fun j => (z j : ℝ)) j).trans h5).trans (Int.le_ceil R)
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have h7 := (abs_le.mp (h6 j)).1
    exact_mod_cast h7
  · have h7 := (abs_le.mp (h6 j)).2
    exact_mod_cast h7

theorem lam_locfin (g : G) : (Lam g).locallyFinite := by
  intro K hK
  by_cases hD : 0 < dt g
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ((row_finite g hD.ne' ((|R| + 1) * (1 + dt g))).image (pt g)).subset ?_
    rintro p ⟨⟨z, hz, rfl⟩, hpK⟩
    refine ⟨z, ?_, rfl⟩
    have ht := hz.2.1
    have ht1 : row g 2 z ≤ 1 + dt g := by
      by_contra hcon
      have h1 : 1 ≤ row g 2 z := by linarith
      have h2 : row g 2 z ≤ row g 2 z ^ 3 := le_self_pow₀ h1 (by norm_num)
      linarith [hz.2.2]
    have h1 := mem_closedBall_zero_iff.mp (hR hpK)
    have h2 : ∀ i : Fin 2, |row g i.castSucc z| ≤ (|R| + 1) * (1 + dt g) := by
      intro i
      have h3 : |row g i.castSucc z / row g 2 z| ≤ R := (norm_le_pi_norm (pt g z) i).trans h1
      rw [abs_div, abs_of_pos ht, div_le_iff₀ ht] at h3
      have h4 := le_abs_self R
      have h5 := abs_nonneg R
      calc |row g i.castSucc z| ≤ R * row g 2 z := h3
        _ ≤ (|R| + 1) * row g 2 z := mul_le_mul_of_nonneg_right (by linarith) ht.le
        _ ≤ (|R| + 1) * (1 + dt g) := mul_le_mul_of_nonneg_left ht1 (by linarith)
    intro i
    fin_cases i
    · exact h2 0
    · exact h2 1
    · change |row g 2 z| ≤ _
      rw [abs_of_pos ht]
      have h5 := abs_nonneg R
      calc row g 2 z ≤ 1 * (1 + dt g) := by linarith
        _ ≤ (|R| + 1) * (1 + dt g) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · have h1 : (Lam g).points = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro p ⟨z, hz, -⟩
      exact hD (lt_of_lt_of_le (pow_pos hz.2.1 3) hz.2.2)
    rw [h1, empty_inter]
    exact finite_empty

theorem entry_measurable (i j : Fin 3) : Measurable fun g : G => g i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem row_measurable (i : Fin 3) (z : Fin 3 → ℤ) : Measurable fun g : G => row g i z := by
  unfold row
  exact Finset.measurable_sum _ fun j _ => (entry_measurable i j).mul measurable_const

theorem dt_measurable : Measurable dt := by
  have h : dt = fun g : G => g 0 0 * g 1 1 * g 2 2 - g 0 0 * g 1 2 * g 2 1 -
      g 0 1 * g 1 0 * g 2 2 + g 0 1 * g 1 2 * g 2 0 + g 0 2 * g 1 0 * g 2 1 -
      g 0 2 * g 1 1 * g 2 0 := funext dt_eq
  rw [h]
  have e := entry_measurable
  exact ((((((((e 0 0).mul (e 1 1)).mul (e 2 2)).sub (((e 0 0).mul (e 1 2)).mul (e 2 1))).sub
    (((e 0 1).mul (e 1 0)).mul (e 2 2))).add (((e 0 1).mul (e 1 2)).mul (e 2 0))).add
    (((e 0 2).mul (e 1 0)).mul (e 2 1))).sub (((e 0 2).mul (e 1 1)).mul (e 2 0)))

theorem lam_count (g : G) (B : Set (Point 2)) : (Lam g).count B =
    ∑' z : Fin 3 → ℤ, {g : G | Adm g z ∧ pt g z ∈ B}.indicator (fun _ => (1 : ℝ≥0∞)) g := by
  have h1 : (Lam g).points ∩ B = pt g '' {z | Adm g z ∧ pt g z ∈ B} := by
    ext p
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hB⟩
      exact ⟨z, ⟨hz, hB⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hB⟩
  have h2 : InjOn (pt g) {z | Adm g z ∧ pt g z ∈ B} := fun z hz w hw h =>
    pt_inj g z w hz.1 hw.1 h
  unfold Configuration.count
  rw [h1, h2.encard_image, ← ENNReal.tsum_set_one,
    tsum_subtype {z | Adm g z ∧ pt g z ∈ B} (fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun z => ?_
  by_cases hz : Adm g z ∧ pt g z ∈ B
  · rw [indicator_of_mem (show z ∈ {z | Adm g z ∧ pt g z ∈ B} from hz),
      indicator_of_mem (show g ∈ {g : G | Adm g z ∧ pt g z ∈ B} from hz)]
  · rw [indicator_of_notMem (show z ∉ {z | Adm g z ∧ pt g z ∈ B} from hz),
      indicator_of_notMem (show g ∉ {g : G | Adm g z ∧ pt g z ∈ B} from hz)]

theorem adm_measurableSet (z : Fin 3 → ℤ) : MeasurableSet {g : G | Adm g z} := by
  by_cases hz : Prim z
  · have h1 : {g : G | Adm g z} = {g | 0 < row g 2 z} ∩ {g | row g 2 z ^ 3 ≤ dt g} := by
      ext g
      exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
    rw [h1]
    exact (measurableSet_lt measurable_const (row_measurable 2 z)).inter
      (measurableSet_le ((row_measurable 2 z).pow_const 3) dt_measurable)
  · have h1 : {g : G | Adm g z} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      exact fun g h => hz h.1
    rw [h1]
    exact MeasurableSet.empty

theorem pt_measurable (z : Fin 3 → ℤ) : Measurable fun g : G => pt g z :=
  measurable_pi_lambda _ fun i => (row_measurable i.castSucc z).div (row_measurable 2 z)

theorem lam_measurable : Measurable Lam := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap _ (⨆ B : {B : Set (Point 2) // MeasurableSet B},
    MeasurableSpace.comap (Configuration.count (d := 2) B.val) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun B => ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  have h1 : Configuration.count (d := 2) B.val ∘ Lam = fun g => ∑' z : Fin 3 → ℤ,
      {g : G | Adm g z ∧ pt g z ∈ B.val}.indicator (fun _ => (1 : ℝ≥0∞)) g :=
    funext fun g => lam_count g B.val
  rw [h1]
  exact Measurable.ennreal_tsum fun z => measurable_const.indicator
    ((adm_measurableSet z).inter (pt_measurable z B.property))

/-! ### Part B: finite measure -/

/-! A set of finite volume that meets every orbit. -/

abbrev CvP := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

noncomputable abbrev cvM2 : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
noncomputable abbrev cvM3 : Measure (ℝ × ℝ × ℝ) := (volume : Measure ℝ).prod cvM2
noncomputable abbrev cvM4 : Measure (ℝ × ℝ × ℝ × ℝ) := (volume : Measure ℝ).prod cvM3
noncomputable abbrev cvM5 : Measure (ℝ × ℝ × ℝ × ℝ × ℝ) := (volume : Measure ℝ).prod cvM4
noncomputable abbrev cvM6 : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := (volume : Measure ℝ).prod cvM5
noncomputable abbrev cvM7 : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := (volume : Measure ℝ).prod cvM6
noncomputable abbrev cvM8 : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  (volume : Measure ℝ).prod cvM7
noncomputable abbrev cvM9 : Measure CvP := (volume : Measure ℝ).prod cvM8

/-- One more factor. -/
theorem cv_haar {β : Type} [NormedAddCommGroup β] [MeasurableSpace β] [BorelSpace β]
    [SecondCountableTopology β] (ν : Measure β) [SFinite ν] [ν.IsAddHaarMeasure] :
    ((volume : Measure ℝ).prod ν).IsAddHaarMeasure := inferInstance

theorem cv_haar2 : cvM2.IsAddHaarMeasure := by
  exact cv_haar volume

theorem cv_haar3 : cvM3.IsAddHaarMeasure := by
  haveI := cv_haar2
  exact cv_haar cvM2

theorem cv_haar4 : cvM4.IsAddHaarMeasure := by
  haveI := cv_haar3
  exact cv_haar cvM3

theorem cv_haar5 : cvM5.IsAddHaarMeasure := by
  haveI := cv_haar4
  exact cv_haar cvM4

theorem cv_haar6 : cvM6.IsAddHaarMeasure := by
  haveI := cv_haar5
  exact cv_haar cvM5

theorem cv_haar7 : cvM7.IsAddHaarMeasure := by
  haveI := cv_haar6
  exact cv_haar cvM6

theorem cv_haar8 : cvM8.IsAddHaarMeasure := by
  haveI := cv_haar7
  exact cv_haar cvM7

theorem cv_haar9 : cvM9.IsAddHaarMeasure := by
  haveI := cv_haar8
  exact cv_haar cvM8

/-- The entries of `g`, rows permuted by `σ`, in the order of integration. -/
def cvT (σ : Equiv.Perm (Fin 3)) (g : G) : CvP :=
  (g (σ 0) 0, g (σ 1) 0, g (σ 2) 0, g (σ 0) 1, g (σ 0) 2, g (σ 1) 1, g (σ 2) 1, g (σ 1) 2, g (σ 2) 2)

def cvMat (p : CvP) : G :=
  ![![p.1, p.2.2.2.1, p.2.2.2.2.1],
    ![p.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1],
    ![p.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2]]

def cvE (σ : Equiv.Perm (Fin 3)) : G ≃ₗ[ℝ] CvP where
  toFun := cvT σ
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  invFun := fun p i => cvMat p (σ.symm i)
  left_inv := by
    intro g
    have h : ∀ k j, cvMat (cvT σ g) k j = g (σ k) j := by
      intro k j
      fin_cases k <;> fin_cases j <;> rfl
    funext i j
    show cvMat (cvT σ g) (σ.symm i) j = g i j
    rw [h, Equiv.apply_symm_apply]
  right_inv := by
    intro p
    show cvT σ (fun i => cvMat p (σ.symm i)) = p
    simp only [cvT, Equiv.symm_apply_apply]
    rfl

theorem cv_pre (σ : Equiv.Perm (Fin 3)) {S : Set CvP} (hS : MeasurableSet S) (h : cvM9 S < ⊤) :
    volume (cvT σ ⁻¹' S) < ⊤ := by
  have hc : Continuous (cvT σ) := by
    unfold cvT
    fun_prop
  haveI : (Measure.map (cvT σ) (volume : Measure G)).IsAddHaarMeasure :=
    (cvE σ).toContinuousLinearEquiv.isAddHaarMeasure_map (volume : Measure G)
  haveI := cv_haar9
  have h1 := Measure.isAddLeftInvariant_eq_smul (Measure.map (cvT σ) (volume : Measure G)) cvM9
  have h3 : volume (cvT σ ⁻¹' S) = Measure.map (cvT σ) (volume : Measure G) S :=
    (Measure.map_apply hc.measurable hS).symm
  rw [h3, h1, Measure.coe_nnreal_smul_apply]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top h

/-! ### Slices -/

theorem cv_step {β : Type} [MeasurableSpace β] (ν : Measure β) [SFinite ν] {S : Set (ℝ × β)}
    (hS : MeasurableSet S) (c r : ℝ) (κ : ℝ≥0∞) (h1 : ∀ x y, (x, y) ∈ S → |x - c| ≤ r)
    (h2 : ∀ x, ν (Prod.mk x ⁻¹' S) ≤ κ) :
    ((volume : Measure ℝ).prod ν) S ≤ ENNReal.ofReal (2 * r) * κ := by
  rw [Measure.prod_apply hS]
  have h3 : ∀ x, ν (Prod.mk x ⁻¹' S) ≤ (Icc (c - r) (c + r)).indicator (fun _ => κ) x := by
    intro x
    by_cases hx : x ∈ Icc (c - r) (c + r)
    · rw [indicator_of_mem hx]
      exact h2 x
    · rw [indicator_of_notMem hx]
      have h4 : Prod.mk x ⁻¹' S = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun y hy => hx ?_
        have h := abs_le.1 (h1 x y hy)
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [h4, measure_empty]
  refine (lintegral_mono h3).trans (le_of_eq ?_)
  have e : c + r - (c - r) = 2 * r := by ring
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, e, mul_comm]

theorem cv_last {S : Set ℝ} (c r : ℝ) (h1 : ∀ x ∈ S, |x - c| ≤ r) :
    volume S ≤ ENNReal.ofReal (2 * r) := by
  have e : c + r - (c - r) = 2 * r := by ring
  rw [← e, ← Real.volume_Icc]
  refine measure_mono fun x hx => ?_
  have h := abs_le.1 (h1 x hx)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The constraints on the entries. -/
def CvR (a p q s r y z t w : ℝ) : Prop :=
  |a| ≤ 6 ∧ |p| ≤ |a| ∧ |q| ≤ |a| ∧ |s| ≤ |a| ∧ |r| ≤ |a| ∧
  |y - p * s / a| ≤ 6 / |a| ∧ |z - q * s / a| ≤ |y - p * s / a| ∧
  |t - p * r / a| ≤ |y - p * s / a| ∧
  |w - (q * r / a + (z - q * s / a) * (t - p * r / a) / (y - p * s / a))| ≤
    1 / (|a| * |y - p * s / a|)

def cvS : Set CvP :=
  {v | |v.1| ≤ 6} ∩ ({v | |v.2.1| ≤ |v.1|} ∩ ({v | |v.2.2.1| ≤ |v.1|} ∩
  ({v | |v.2.2.2.1| ≤ |v.1|} ∩ ({v | |v.2.2.2.2.1| ≤ |v.1|} ∩
  ({v | |v.2.2.2.2.2.1 - v.2.1 * v.2.2.2.1 / v.1| ≤ 6 / |v.1|} ∩
  ({v | |v.2.2.2.2.2.2.1 - v.2.2.1 * v.2.2.2.1 / v.1| ≤
      |v.2.2.2.2.2.1 - v.2.1 * v.2.2.2.1 / v.1|} ∩
  ({v | |v.2.2.2.2.2.2.2.1 - v.2.1 * v.2.2.2.2.1 / v.1| ≤
      |v.2.2.2.2.2.1 - v.2.1 * v.2.2.2.1 / v.1|} ∩
  {v | |v.2.2.2.2.2.2.2.2 - (v.2.2.1 * v.2.2.2.2.1 / v.1 +
      (v.2.2.2.2.2.2.1 - v.2.2.1 * v.2.2.2.1 / v.1) *
      (v.2.2.2.2.2.2.2.1 - v.2.1 * v.2.2.2.2.1 / v.1) /
      (v.2.2.2.2.2.1 - v.2.1 * v.2.2.2.1 / v.1))| ≤
      1 / (|v.1| * |v.2.2.2.2.2.1 - v.2.1 * v.2.2.2.1 / v.1|)})))))))

theorem cv_mem (a p q s r y z t w : ℝ) :
    ((a, p, q, s, r, y, z, t, w) : CvP) ∈ cvS ↔ CvR a p q s r y z t w := Iff.rfl

theorem cv_meas : MeasurableSet cvS := by
  unfold cvS
  refine (measurableSet_le ?_ ?_).inter ((measurableSet_le ?_ ?_).inter
    ((measurableSet_le ?_ ?_).inter ((measurableSet_le ?_ ?_).inter ((measurableSet_le ?_ ?_).inter
    ((measurableSet_le ?_ ?_).inter ((measurableSet_le ?_ ?_).inter ((measurableSet_le ?_ ?_).inter
    (measurableSet_le ?_ ?_)))))))) <;> fun_prop

theorem cv_inner (a p q s r y : ℝ)
    (hm : MeasurableSet {v : ℝ × ℝ × ℝ | CvR a p q s r y v.1 v.2.1 v.2.2}) :
    cvM3 {v : ℝ × ℝ × ℝ | CvR a p q s r y v.1 v.2.1 v.2.2} ≤ ENNReal.ofReal (48 / |a| / |a|) := by
  by_cases hb : |y - p * s / a| ≤ 6 / |a|
  · have h1 : cvM3 {v : ℝ × ℝ × ℝ | CvR a p q s r y v.1 v.2.1 v.2.2} ≤
        ENNReal.ofReal (2 * |y - p * s / a|) * (ENNReal.ofReal (2 * |y - p * s / a|) *
          ENNReal.ofReal (2 * (1 / (|a| * |y - p * s / a|)))) := by
      refine cv_step cvM2 hm (q * s / a) _ _ (fun z v h => h.2.2.2.2.2.2.1) fun z => ?_
      refine cv_step volume (measurable_prodMk_left hm) (p * r / a) _ _
        (fun t w h => h.2.2.2.2.2.2.2.1) fun t => ?_
      exact cv_last (q * r / a + (z - q * s / a) * (t - p * r / a) / (y - p * s / a)) _
        fun w h => h.2.2.2.2.2.2.2.2
    refine h1.trans ?_
    have h0 : 0 ≤ 2 * |y - p * s / a| := by positivity
    rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h0]
    refine ENNReal.ofReal_le_ofReal ?_
    generalize |y - p * s / a| = b at hb h0 ⊢
    have hα : 0 ≤ |a| := abs_nonneg a
    generalize |a| = α at hb hα ⊢
    by_cases hb0 : b = 0
    · rw [hb0]
      have : 0 ≤ 48 / α / α := by positivity
      simpa using this
    by_cases ha0 : α = 0
    · rw [ha0]
      simp
    have e1 : 2 * b * (2 * b * (2 * (1 / (α * b)))) = 8 * b / α := by
      field_simp <;> ring
    have e2 : 48 / α / α = 8 * (6 / α) / α := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (by linarith) hα
  · have h4 : {v : ℝ × ℝ × ℝ | CvR a p q s r y v.1 v.2.1 v.2.2} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun v hv => hb hv.2.2.2.2.2.1
    rw [h4, measure_empty]
    exact bot_le

theorem cv_slice (a : ℝ) : cvM8 (Prod.mk a ⁻¹' cvS) ≤ ENNReal.ofReal 55296 := by
  by_cases ha : |a| ≤ 6
  swap
  · have h4 : Prod.mk a ⁻¹' cvS = ∅ := eq_empty_iff_forall_notMem.2 fun v hv => ha hv.1
    rw [h4, measure_empty]
    exact bot_le
  have m1 : MeasurableSet (Prod.mk a ⁻¹' cvS) := measurable_prodMk_left cv_meas
  have h1 : cvM8 (Prod.mk a ⁻¹' cvS) ≤ ENNReal.ofReal (2 * |a|) * (ENNReal.ofReal (2 * |a|) *
      (ENNReal.ofReal (2 * |a|) * (ENNReal.ofReal (2 * |a|) *
      (ENNReal.ofReal (2 * (6 / |a|)) * ENNReal.ofReal (48 / |a| / |a|))))) := by
    refine cv_step cvM7 m1 0 _ _ (fun p v h => ?_) fun p => ?_
    · have h' : ((a, p, v) : CvP) ∈ cvS := h
      rw [sub_zero]
      exact h'.2.1
    have m2 := measurable_prodMk_left (x := p) m1
    refine cv_step cvM6 m2 0 _ _ (fun q v h => ?_) fun q => ?_
    · have h' : ((a, p, q, v) : CvP) ∈ cvS := h
      rw [sub_zero]
      exact h'.2.2.1
    have m3 := measurable_prodMk_left (x := q) m2
    refine cv_step cvM5 m3 0 _ _ (fun s v h => ?_) fun s => ?_
    · have h' : ((a, p, q, s, v) : CvP) ∈ cvS := h
      rw [sub_zero]
      exact h'.2.2.2.1
    have m4 := measurable_prodMk_left (x := s) m3
    refine cv_step cvM4 m4 0 _ _ (fun r v h => ?_) fun r => ?_
    · have h' : ((a, p, q, s, r, v) : CvP) ∈ cvS := h
      rw [sub_zero]
      exact h'.2.2.2.2.1
    have m5 := measurable_prodMk_left (x := r) m4
    refine cv_step cvM3 m5 (p * s / a) _ _ (fun y v h => ?_) fun y => ?_
    · have h' : ((a, p, q, s, r, y, v) : CvP) ∈ cvS := h
      exact h'.2.2.2.2.2.1
    exact cv_inner a p q s r y (measurable_prodMk_left (x := y) m5)
  refine h1.trans ?_
  have h0 : 0 ≤ 2 * |a| := by positivity
  have h5 : 0 ≤ 2 * (6 / |a|) := by positivity
  rw [← ENNReal.ofReal_mul h5, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h0,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hα : 0 ≤ |a| := abs_nonneg a
  generalize |a| = α at ha hα ⊢
  by_cases ha0 : α = 0
  · rw [ha0]
    norm_num
  have e1 : 2 * α * (2 * α * (2 * α * (2 * α * (2 * (6 / α) * (48 / α / α))))) = 9216 * α := by
    field_simp <;> ring
  rw [e1]
  linarith

theorem cv_vol : cvM9 cvS < ⊤ := by
  have h := cv_step cvM8 cv_meas 0 6 (ENNReal.ofReal 55296) (fun a v h => by
    rw [sub_zero]
    exact h.1) cv_slice
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-! ### Real inequalities -/

theorem cv_real {a p q s r y z t w : ℝ} (ha : a ≠ 0) (hb : a * y - s * p ≠ 0) (h1 : |p| ≤ |a|)
    (h2 : |q| ≤ |a|) (h3 : |s| ≤ |a| / 2) (h4 : |r| ≤ |a| / 2)
    (h5 : |a * z - s * q| ≤ |a * y - s * p|) (h6 : |a * t - r * p| ≤ |a * y - s * p| / 2)
    (h7 : |a| ≤ 3 / 2 * |s| ∨ |a| ≤ 3 / 2 * |y| ∨ |a| ≤ 3 / 2 * |z|)
    (h8 : |a * y - s * p| ≤ 3 / 2 * |a * t - r * p| ∨ |a * y - s * p| ≤ 3 / 2 * |a * w - r * q|)
    (h9 : |a * (y * w - z * t) - s * (p * w - q * t) + r * (p * z - q * y)| ≤ 1) :
    CvR a p q s r y z t w := by
  have hA : 0 < |a| := abs_pos.2 ha
  have hi : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hd : ∀ x y v : ℝ, a * y - x * v = a * (y - v * x / a) := by
    intro x y v
    linear_combination x * v * hi
  rw [hd s y p] at hb h5 h6 h8
  rw [hd s z q] at h5
  rw [hd r t p] at h6 h8
  rw [hd r w q] at h8
  have hdet : a * (y * w - z * t) - s * (p * w - q * t) + r * (p * z - q * y) =
      a * ((y - p * s / a) * (w - q * r / a) - (z - q * s / a) * (t - p * r / a)) := by
    linear_combination (y * q * r + p * s * w - z * p * r - q * s * t) * hi
  rw [hdet, abs_mul] at h9
  rw [abs_mul, abs_mul] at h5 h6
  rw [abs_mul, abs_mul, abs_mul] at h8
  have k1 : |p * s / a| ≤ |a| / 2 := by
    rw [abs_div, abs_mul, div_le_iff₀ hA]
    linarith [mul_le_mul h1 h3 (abs_nonneg s) (abs_nonneg a)]
  have k2 : |q * s / a| ≤ |a| / 2 := by
    rw [abs_div, abs_mul, div_le_iff₀ hA]
    linarith [mul_le_mul h2 h3 (abs_nonneg s) (abs_nonneg a)]
  unfold CvR
  have y1 : |y| ≤ |y - p * s / a| + |p * s / a| := by
    have h := abs_add_le (y - p * s / a) (p * s / a)
    rwa [sub_add_cancel] at h
  have z1 : |z| ≤ |z - q * s / a| + |q * s / a| := by
    have h := abs_add_le (z - q * s / a) (q * s / a)
    rwa [sub_add_cancel] at h
  have b0 : y - p * s / a ≠ 0 := (mul_ne_zero_iff.1 hb).2
  have hw : w - (q * r / a + (z - q * s / a) * (t - p * r / a) / (y - p * s / a)) =
      (w - q * r / a) - (z - q * s / a) * (t - p * r / a) / (y - p * s / a) := by ring
  rw [hw]
  clear hw hdet hd
  generalize y - p * s / a = b at hb h5 h6 h8 h9 y1 b0 ⊢
  generalize z - q * s / a = b' at h5 h9 z1 ⊢
  generalize t - p * r / a = u at h6 h8 h9 ⊢
  generalize w - q * r / a = e at h8 h9 ⊢
  have hB : 0 < |b| := abs_pos.2 b0
  have h5' : |b'| ≤ |b| := le_of_mul_le_mul_left h5 hA
  have h6' : |u| ≤ |b| / 2 := le_of_mul_le_mul_left (by linarith) hA
  have h8' : |b| ≤ 3 / 2 * |e| := by
    rcases h8 with h | h
    · have h' : |b| ≤ 3 / 2 * |u| := le_of_mul_le_mul_left (by linarith) hA
      linarith
    · exact le_of_mul_le_mul_left (by linarith) hA
  have h7' : |a| ≤ 6 * |b| := by
    rcases h7 with h | h | h <;> linarith
  have c1 : |b' * u / b| ≤ |b| / 2 := by
    rw [abs_div, abs_mul, div_le_iff₀ hB]
    linarith [mul_le_mul h5' h6' (abs_nonneg u) (abs_nonneg b)]
  have c2 : |b| ≤ 6 * |e - b' * u / b| := by
    have h := abs_sub_abs_le_abs_sub e (b' * u / b)
    linarith
  have c3 : |a| * (|b| * |e - b' * u / b|) ≤ 1 := by
    have h : b * (e - b' * u / b) = b * e - b' * u := by
      linear_combination (-(b' * u)) * mul_inv_cancel₀ b0
    rw [← abs_mul, h]
    exact h9
  have d1 : |a| * |b| * |b| ≤ 6 := by
    linarith [mul_le_mul_of_nonneg_left c2 (mul_pos hA hB).le]
  have d2 : |a| ≤ 6 := by
    by_contra hc
    push_neg at hc
    have e1 : |a| / 6 ≤ |b| := by linarith
    have e2 : 1 < |b| := by linarith
    have e3 : 1 * 1 < |b| * |b| := mul_lt_mul'' e2 e2 zero_le_one zero_le_one
    linarith [mul_lt_mul'' hc e3 (by norm_num) (by norm_num)]
  have d3 : |b| ≤ 6 / |a| := by
    rw [le_div_iff₀ hA]
    by_contra hc
    push_neg at hc
    have e1 : 6 * 6 < (|b| * |a|) * (|b| * |a|) := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left d1 hA.le]
  refine ⟨d2, h1, h2, by linarith, by linarith, d3, h5', by linarith, ?_⟩
  rw [le_div_iff₀ (mul_pos hA hB)]
  linarith [c3, show |e - b' * u / b| * (|a| * |b|) = |a| * (|b| * |e - b' * u / b|) by ring]

/-! ### Near minimal bases -/

theorem cv_near {ι : Type} [Nonempty ι] (f : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (h : ∀ i, δ ≤ f i) :
    ∃ i, ∀ j, f i ≤ 3 / 2 * f j := by
  have hb : BddBelow (range f) := ⟨δ, by
    rintro _ ⟨i, rfl⟩
    exact h i⟩
  have h1 : δ ≤ ⨅ i, f i := le_ciInf h
  have h2 : (⨅ i, f i) < 3 / 2 * (⨅ i, f i) := by linarith
  obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt h2
  refine ⟨i, fun j => ?_⟩
  have h3 := ciInf_le hb j
  linarith

/-- The largest absolute value. -/
def cvN (v : Fin 3 → ℝ) : ℝ := max |v 0| (max |v 1| |v 2|)

theorem cvN_ge (v : Fin 3 → ℝ) (i : Fin 3) : |v i| ≤ cvN v := by
  unfold cvN
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem cvN_ex (v : Fin 3 → ℝ) : ∃ i, cvN v = |v i| := by
  unfold cvN
  rcases max_choice |v 0| (max |v 1| |v 2|) with h | h
  · exact ⟨0, h⟩
  · rcases max_choice |v 1| |v 2| with h' | h'
    · exact ⟨1, h.trans h'⟩
    · exact ⟨2, h.trans h'⟩

theorem cvN_perm (v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    cvN v = |v (σ 0)| ∨ cvN v = |v (σ 1)| ∨ cvN v = |v (σ 2)| := by
  obtain ⟨i, hi⟩ := cvN_ex v
  have h := σ.apply_symm_apply i
  generalize σ.symm i = k at h
  rw [← h] at hi
  fin_cases k
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

theorem cv_sum_le (c v : Fin 3 → ℝ) : |∑ i, c i * v i| ≤ (|c 0| + |c 1| + |c 2|) * cvN v := by
  rw [Fin.sum_univ_three]
  have h0 := mul_le_mul_of_nonneg_left (cvN_ge v 0) (abs_nonneg (c 0))
  have h1 := mul_le_mul_of_nonneg_left (cvN_ge v 1) (abs_nonneg (c 1))
  have h2 := mul_le_mul_of_nonneg_left (cvN_ge v 2) (abs_nonneg (c 2))
  rw [← abs_mul] at h0 h1 h2
  have h3 := abs_add_le (c 0 * v 0 + c 1 * v 1) (c 2 * v 2)
  have h4 := abs_add_le (c 0 * v 0) (c 1 * v 1)
  linarith

theorem cv_one {n : ℤ} (h : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by
  have h1 := Int.one_le_abs h
  exact_mod_cast h1

/-- First columns are bounded below. -/
theorem cv_low1 (g : G) (hg : dt g ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ h : Matrix (Fin 3) (Fin 3) ℤ,
    h.det = 1 → δ ≤ cvN fun i => rm g h i 0 := by
  obtain ⟨m, hm⟩ : ∃ m : Fin 3 → Fin 3 → ℝ, ∀ (h : Matrix (Fin 3) (Fin 3) ℤ) j,
      dt g * (h j 0 : ℝ) = ∑ i, m j i * rm g h i 0 := by
    refine ⟨![![g 1 1 * g 2 2 - g 1 2 * g 2 1, g 0 2 * g 2 1 - g 0 1 * g 2 2,
        g 0 1 * g 1 2 - g 0 2 * g 1 1],
      ![g 1 2 * g 2 0 - g 1 0 * g 2 2, g 0 0 * g 2 2 - g 0 2 * g 2 0,
        g 0 2 * g 1 0 - g 0 0 * g 1 2],
      ![g 1 0 * g 2 1 - g 1 1 * g 2 0, g 0 1 * g 2 0 - g 0 0 * g 2 1,
        g 0 0 * g 1 1 - g 0 1 * g 1 0]], fun h j => ?_⟩
    fin_cases j <;> (simp [rm, dt, Matrix.det_fin_three, Fin.sum_univ_three]; ring)
  have hC : ∀ j, |m j 0| + |m j 1| + |m j 2| ≤ ∑ k, (|m k 0| + |m k 1| + |m k 2|) := fun j =>
    Finset.single_le_sum (f := fun k => |m k 0| + |m k 1| + |m k 2|)
      (fun k _ => by positivity) (Finset.mem_univ j)
  generalize ∑ k, (|m k 0| + |m k 1| + |m k 2|) = C at hC
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  have hd : 0 < |dt g| := abs_pos.2 hg
  refine ⟨|dt g| / (C + 1), by positivity, fun h hh => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, h j 0 ≠ 0 := by
    by_contra hc
    push_neg at hc
    rw [Matrix.det_fin_three, hc 0, hc 1, hc 2] at hh
    simp at hh
  have h1 : |∑ i, m j i * rm g h i 0| ≤ (|m j 0| + |m j 1| + |m j 2|) * cvN fun i => rm g h i 0 :=
    cv_sum_le (m j) (fun i => rm g h i 0)
  rw [← hm h j, abs_mul] at h1
  have h2 : 0 ≤ cvN fun i => rm g h i 0 := (abs_nonneg _).trans (cvN_ge _ 0)
  have h3 := mul_le_mul_of_nonneg_right (hC j) h2
  have h4 := mul_le_mul_of_nonneg_left (cv_one hj) hd.le
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The second column with its component along the first removed. -/
def cvD (A : G) (i0 : Fin 3) (i : Fin 3) : ℝ := A i0 0 * A i 1 - A i0 1 * A i 0

theorem cv_low2 (g : G) (hg : dt g ≠ 0) (i0 : Fin 3) : ∃ δ : ℝ, 0 < δ ∧
    ∀ h : Matrix (Fin 3) (Fin 3) ℤ, h.det = 1 → (∀ i, |rm g h i 0| ≤ |rm g h i0 0|) →
      rm g h i0 0 ≠ 0 → δ ≤ cvN (cvD (rm g h) i0) := by
  have hid : ∀ h : Matrix (Fin 3) (Fin 3) ℤ,
      dt g * ((h 1 0 * h 2 1 - h 2 0 * h 1 1 : ℤ) : ℝ) =
        ∑ i, g i 0 * ![rm g h 1 0 * rm g h 2 1 - rm g h 2 0 * rm g h 1 1,
          rm g h 2 0 * rm g h 0 1 - rm g h 0 0 * rm g h 2 1,
          rm g h 0 0 * rm g h 1 1 - rm g h 1 0 * rm g h 0 1] i ∧
      dt g * ((h 2 0 * h 0 1 - h 0 0 * h 2 1 : ℤ) : ℝ) =
        ∑ i, g i 1 * ![rm g h 1 0 * rm g h 2 1 - rm g h 2 0 * rm g h 1 1,
          rm g h 2 0 * rm g h 0 1 - rm g h 0 0 * rm g h 2 1,
          rm g h 0 0 * rm g h 1 1 - rm g h 1 0 * rm g h 0 1] i ∧
      dt g * ((h 0 0 * h 1 1 - h 1 0 * h 0 1 : ℤ) : ℝ) =
        ∑ i, g i 2 * ![rm g h 1 0 * rm g h 2 1 - rm g h 2 0 * rm g h 1 1,
          rm g h 2 0 * rm g h 0 1 - rm g h 0 0 * rm g h 2 1,
          rm g h 0 0 * rm g h 1 1 - rm g h 1 0 * rm g h 0 1] i := by
    intro h
    refine ⟨?_, ?_, ?_⟩ <;> (simp [rm, dt, Matrix.det_fin_three, Fin.sum_univ_three]; ring)
  have hC : ∀ j, |g 0 j| + |g 1 j| + |g 2 j| ≤ ∑ k, (|g 0 k| + |g 1 k| + |g 2 k|) := fun j =>
    Finset.single_le_sum (f := fun k => |g 0 k| + |g 1 k| + |g 2 k|)
      (fun k _ => by positivity) (Finset.mem_univ j)
  generalize ∑ k, (|g 0 k| + |g 1 k| + |g 2 k|) = C at hC
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  have hd : 0 < |dt g| := abs_pos.2 hg
  refine ⟨|dt g| / (2 * C + 1), by positivity, fun h hh hmax hne => ?_⟩
  have hid' := hid h
  generalize rm g h = A at hid' hmax hne ⊢
  have hN0 : 0 ≤ cvN (cvD A i0) := (abs_nonneg _).trans (cvN_ge _ 0)
  have hpos : 0 < |A i0 0| := abs_pos.2 hne
  have hw : ∀ i j : Fin 3, |A i 0 * A j 1 - A j 0 * A i 1| ≤ 2 * cvN (cvD A i0) := by
    intro i j
    have e : A i0 0 * (A i 0 * A j 1 - A j 0 * A i 1) =
        A i 0 * cvD A i0 j + -(A j 0 * cvD A i0 i) := by
      unfold cvD
      ring
    have e1 := abs_add_le (A i 0 * cvD A i0 j) (-(A j 0 * cvD A i0 i))
    rw [← e, abs_neg, abs_mul, abs_mul, abs_mul] at e1
    have e2 := mul_le_mul (hmax i) (cvN_ge (cvD A i0) j) (abs_nonneg _) hpos.le
    have e3 := mul_le_mul (hmax j) (cvN_ge (cvD A i0) i) (abs_nonneg _) hpos.le
    refine le_of_mul_le_mul_left ?_ hpos
    linarith
  have hW : cvN ![A 1 0 * A 2 1 - A 2 0 * A 1 1, A 2 0 * A 0 1 - A 0 0 * A 2 1,
      A 0 0 * A 1 1 - A 1 0 * A 0 1] ≤ 2 * cvN (cvD A i0) :=
    max_le (hw 1 2) (max_le (hw 2 0) (hw 0 1))
  have fin : ∀ (n : ℤ) (j : Fin 3), n ≠ 0 →
      dt g * (n : ℝ) = ∑ i, g i j * ![A 1 0 * A 2 1 - A 2 0 * A 1 1,
        A 2 0 * A 0 1 - A 0 0 * A 2 1, A 0 0 * A 1 1 - A 1 0 * A 0 1] i →
      |dt g| / (2 * C + 1) ≤ cvN (cvD A i0) := by
    intro n j hn he
    have h1 : |∑ i, g i j * ![A 1 0 * A 2 1 - A 2 0 * A 1 1,
        A 2 0 * A 0 1 - A 0 0 * A 2 1, A 0 0 * A 1 1 - A 1 0 * A 0 1] i| ≤
        (|g 0 j| + |g 1 j| + |g 2 j|) * cvN ![A 1 0 * A 2 1 - A 2 0 * A 1 1,
        A 2 0 * A 0 1 - A 0 0 * A 2 1, A 0 0 * A 1 1 - A 1 0 * A 0 1] :=
      cv_sum_le (fun i => g i j) _
    rw [← he, abs_mul] at h1
    have h3 := mul_le_mul (hC j) hW ((abs_nonneg _).trans (cvN_ge _ 0)) hC0
    have h4 := mul_le_mul_of_nonneg_left (cv_one hn) hd.le
    rw [div_le_iff₀ (by positivity)]
    have h5 : |dt g| ≤ C * (2 * cvN (cvD A i0)) := by
      refine le_trans ?_ h3
      refine le_trans ?_ h1
      linarith
    linarith
  by_cases c0 : h 1 0 * h 2 1 - h 2 0 * h 1 1 = 0
  · by_cases c1 : h 2 0 * h 0 1 - h 0 0 * h 2 1 = 0
    · by_cases c2 : h 0 0 * h 1 1 - h 1 0 * h 0 1 = 0
      · exfalso
        rw [Matrix.det_fin_three] at hh
        have : (0 : ℤ) = 1 := by
          linear_combination hh - h 0 2 * c0 - h 1 2 * c1 - h 2 2 * c2
        exact zero_ne_one this
      · exact fin _ 2 c2 hid'.2.2
    · exact fin _ 1 c1 hid'.2.1
  · exact fin _ 0 c0 hid'.1

/-- Nearest multiple. -/
theorem cv_round (x a : ℝ) (ha : a ≠ 0) : ∃ k : ℤ, |x + k * a| ≤ |a| / 2 := by
  refine ⟨-round (x / a), ?_⟩
  have h := abs_sub_round (x / a)
  have e : x + ((-round (x / a) : ℤ) : ℝ) * a = (x / a - round (x / a)) * a := by
    push_cast
    linear_combination (-x) * mul_inv_cancel₀ ha
  rw [e, abs_mul]
  linarith [mul_le_mul_of_nonneg_right h (abs_nonneg a)]

theorem cv_two : ∀ i0 i1 : Fin 3, i0 ≠ i1 → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i0 ∧ σ 1 = i1 := by
  decide

theorem cv_red (g : G) (h0 : 0 < dt g) (h1 : dt g ≤ 1) :
    ∃ (h : Matrix (Fin 3) (Fin 3) ℤ) (σ : Equiv.Perm (Fin 3)), h.det = 1 ∧ cvT σ (rm g h) ∈ cvS := by
  obtain ⟨δ, hδ, hl⟩ := cv_low1 g h0.ne'
  haveI : Nonempty {h : Matrix (Fin 3) (Fin 3) ℤ // h.det = 1} := ⟨⟨1, Matrix.det_one⟩⟩
  obtain ⟨⟨a, ha⟩, hamin⟩ := cv_near
    (fun h : {h : Matrix (Fin 3) (Fin 3) ℤ // h.det = 1} => cvN fun i => rm g h.1 i 0) δ hδ
    fun h => hl h.1 h.2
  obtain ⟨i0, hi0⟩ : ∃ i0, cvN (fun i => rm g a i 0) = |rm g a i0 0| :=
    cvN_ex fun i => rm g a i 0
  have hv : rm g a i0 0 ≠ 0 := by
    intro hc
    have h2 := hl a ha
    rw [hi0, hc, abs_zero] at h2
    linarith
  have hmax : ∀ i, |rm g a i 0| ≤ |rm g a i0 0| := fun i =>
    (cvN_ge (fun i => rm g a i 0) i).trans hi0.le
  have hcol : ∀ h : Matrix (Fin 3) (Fin 3) ℤ, (∀ j, h j 0 = a j 0) →
      ∀ i, rm g h i 0 = rm g a i 0 := by
    intro h hh i
    simp only [rm, hh]
  obtain ⟨δ', hδ', hl'⟩ := cv_low2 g h0.ne' i0
  haveI : Nonempty {h : Matrix (Fin 3) (Fin 3) ℤ // h.det = 1 ∧ ∀ j, h j 0 = a j 0} :=
    ⟨⟨a, ha, fun _ => rfl⟩⟩
  obtain ⟨⟨b, hb, hba⟩, hbmin⟩ := cv_near
    (fun h : {h : Matrix (Fin 3) (Fin 3) ℤ // h.det = 1 ∧ ∀ j, h j 0 = a j 0} =>
      cvN (cvD (rm g h.1) i0)) δ' hδ' fun h => hl' h.1 h.2.1
        (fun i => by rw [hcol h.1 h.2.2, hcol h.1 h.2.2]; exact hmax i)
        (by rw [hcol h.1 h.2.2]; exact hv)
  have hpos := hl' b hb (fun i => by rw [hcol b hba, hcol b hba]; exact hmax i)
    (by rw [hcol b hba]; exact hv)
  have hv' : rm g b i0 0 ≠ 0 := by rw [hcol b hba]; exact hv
  have hmax' : ∀ i, |rm g b i 0| ≤ |rm g b i0 0| := fun i => by
    rw [hcol b hba, hcol b hba]; exact hmax i
  have hfirst : ∀ h : Matrix (Fin 3) (Fin 3) ℤ, h.det = 1 →
      |rm g b i0 0| ≤ 3 / 2 * cvN fun i => rm g h i 0 := fun h hh => by
    rw [hcol b hba]
    exact hi0.ge.trans (hamin ⟨h, hh⟩)
  have hsecond : ∀ h : Matrix (Fin 3) (Fin 3) ℤ, h.det = 1 → (∀ j, h j 0 = b j 0) →
      cvN (cvD (rm g b) i0) ≤ 3 / 2 * cvN (cvD (rm g h) i0) := fun h hh hj =>
    hbmin ⟨h, hh, fun j => (hj j).trans (hba j)⟩
  obtain ⟨i1, hi1⟩ := cvN_ex (cvD (rm g b) i0)
  have hβ : cvD (rm g b) i0 i1 ≠ 0 := by
    intro hc
    rw [hi1, hc, abs_zero] at hpos
    linarith
  have h01 : i0 ≠ i1 := by
    rintro rfl
    exact hβ (by unfold cvD; ring)
  obtain ⟨σ, s0, s1⟩ := cv_two i0 i1 h01
  subst s0
  subst s1
  have hdet : dt (rm g b) = dt g := by rw [dt_rm, hb, Int.cast_one, mul_one]
  have hdm : ∀ i, |cvD (rm g b) (σ 0) i| ≤ |cvD (rm g b) (σ 0) (σ 1)| := fun i =>
    (cvN_ge _ i).trans hi1.le
  -- the size reductions
  obtain ⟨k, hk⟩ := cv_round (rm g b (σ 0) 1) (rm g b (σ 0) 0) hv'
  obtain ⟨m, hm⟩ := cv_round (rm g b (σ 0) 0 * rm g b (σ 1) 2 - rm g b (σ 0) 2 * rm g b (σ 1) 0)
    (cvD (rm g b) (σ 0) (σ 1)) hβ
  obtain ⟨l, hl3⟩ := cv_round (rm g b (σ 0) 2 + m * rm g b (σ 0) 1) (rm g b (σ 0) 0) hv'
  have f1 := hfirst (b * !![k, -1, 0; 1, 0, 0; 0, 0, 1]) (by
    rw [Matrix.det_mul, hb, Matrix.det_fin_three]
    simp)
  have f2 := hsecond (b * !![1, l, 0; 0, m, -1; 0, 1, 0]) (by
    rw [Matrix.det_mul, hb, Matrix.det_fin_three]
    simp) (fun j => by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp)
  refine ⟨b * !![1, k, l; 0, 1, m; 0, 0, 1], σ, ?_, ?_⟩
  · rw [Matrix.det_mul, hb, Matrix.det_fin_three]
    simp
  rw [← rm_rm] at f1 f2 ⊢
  generalize rm g b = A at f1 f2 hk hm hl3 hv' hmax' hβ hdm hi1 hdet ⊢
  have c0 : ∀ i, rm A !![1, k, l; 0, 1, m; 0, 0, 1] i 0 = A i 0 := fun i => by
    simp [rm, Fin.sum_univ_three]
  have c1 : ∀ i, rm A !![1, k, l; 0, 1, m; 0, 0, 1] i 1 = A i 1 + k * A i 0 := fun i => by
    simp [rm, Fin.sum_univ_three] <;> ring
  have c2 : ∀ i, rm A !![1, k, l; 0, 1, m; 0, 0, 1] i 2 = A i 2 + m * A i 1 + l * A i 0 :=
    fun i => by
      simp [rm, Fin.sum_univ_three] <;> ring
  have d0 : ∀ i, rm A !![k, -1, 0; 1, 0, 0; 0, 0, 1] i 0 = A i 1 + k * A i 0 := fun i => by
    simp [rm, Fin.sum_univ_three] <;> ring
  have e0 : ∀ i, rm A !![1, l, 0; 0, m, -1; 0, 1, 0] i 0 = A i 0 := fun i => by
    simp [rm, Fin.sum_univ_three]
  have e1 : ∀ i, rm A !![1, l, 0; 0, m, -1; 0, 1, 0] i 1 = A i 2 + m * A i 1 + l * A i 0 :=
    fun i => by
      simp [rm, Fin.sum_univ_three] <;> ring
  have hX : ∀ i j : Fin 3, A i 0 * (A j 1 + k * A j 0) - (A i 1 + k * A i 0) * A j 0 =
      cvD A i j := by
    intro i j
    unfold cvD
    ring
  have hY : ∀ i j : Fin 3, A i 0 * (A j 2 + m * A j 1 + l * A j 0) -
      (A i 2 + m * A i 1 + l * A i 0) * A j 0 =
      A i 0 * A j 2 - A i 2 * A j 0 + m * cvD A i j := by
    intro i j
    unfold cvD
    ring
  have hsd : |A (σ 0) 0 * ((A (σ 1) 1 + k * A (σ 1) 0) * (A (σ 2) 2 + m * A (σ 2) 1 + l * A (σ 2) 0) -
      (A (σ 2) 1 + k * A (σ 2) 0) * (A (σ 1) 2 + m * A (σ 1) 1 + l * A (σ 1) 0)) -
      (A (σ 0) 1 + k * A (σ 0) 0) * (A (σ 1) 0 * (A (σ 2) 2 + m * A (σ 2) 1 + l * A (σ 2) 0) -
      A (σ 2) 0 * (A (σ 1) 2 + m * A (σ 1) 1 + l * A (σ 1) 0)) +
      (A (σ 0) 2 + m * A (σ 0) 1 + l * A (σ 0) 0) * (A (σ 1) 0 * (A (σ 2) 1 + k * A (σ 2) 0) -
      A (σ 2) 0 * (A (σ 1) 1 + k * A (σ 1) 0))| ≤ 1 := by
    have h2 := Matrix.det_permute σ (Matrix.of A)
    have h3 : |((Matrix.of A).submatrix σ id).det| = |dt A| := by
      rw [h2, abs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, dt]
    have h4 : |((Matrix.of A).submatrix σ id).det| ≤ 1 := by
      rw [h3, hdet, abs_of_pos h0]
      exact h1
    rw [Matrix.det_fin_three] at h4
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq] at h4
    refine le_of_eq_of_le (congrArg abs ?_) h4
    ring
  have hZ : ∀ i, cvD (rm A !![1, l, 0; 0, m, -1; 0, 1, 0]) (σ 0) i =
      A (σ 0) 0 * (A i 2 + m * A i 1 + l * A i 0) -
      (A (σ 0) 2 + m * A (σ 0) 1 + l * A (σ 0) 0) * A i 0 := by
    intro i
    unfold cvD
    rw [e0 i, e0 (σ 0), e1 i, e1 (σ 0)]
  have g1 : |A (σ 0) 0| ≤ 3 / 2 * |A (σ 0) 1 + k * A (σ 0) 0| ∨
      |A (σ 0) 0| ≤ 3 / 2 * |A (σ 1) 1 + k * A (σ 1) 0| ∨
      |A (σ 0) 0| ≤ 3 / 2 * |A (σ 2) 1 + k * A (σ 2) 0| := by
    rw [← d0 (σ 0), ← d0 (σ 1), ← d0 (σ 2)]
    rcases cvN_perm (fun i => rm A !![k, -1, 0; 1, 0, 0; 0, 0, 1] i 0) σ with h | h | h <;>
      rw [h] at f1
    · exact Or.inl f1
    · exact Or.inr (Or.inl f1)
    · exact Or.inr (Or.inr f1)
  have g2 : |cvD A (σ 0) (σ 1)| ≤ 3 / 2 * |A (σ 0) 0 * (A (σ 1) 2 + m * A (σ 1) 1 + l * A (σ 1) 0) -
      (A (σ 0) 2 + m * A (σ 0) 1 + l * A (σ 0) 0) * A (σ 1) 0| ∨
      |cvD A (σ 0) (σ 1)| ≤ 3 / 2 * |A (σ 0) 0 * (A (σ 2) 2 + m * A (σ 2) 1 + l * A (σ 2) 0) -
      (A (σ 0) 2 + m * A (σ 0) 1 + l * A (σ 0) 0) * A (σ 2) 0| := by
    rw [← hZ (σ 1), ← hZ (σ 2)]
    rw [hi1] at f2
    rcases cvN_perm (cvD (rm A !![1, l, 0; 0, m, -1; 0, 1, 0]) (σ 0)) σ with h | h | h <;>
      rw [h] at f2
    · exfalso
      have h5 : cvD (rm A !![1, l, 0; 0, m, -1; 0, 1, 0]) (σ 0) (σ 0) = 0 := by
        unfold cvD
        ring
      rw [h5, abs_zero, mul_zero] at f2
      exact hβ (abs_nonpos_iff.1 f2)
    · exact Or.inl f2
    · exact Or.inr f2
  have hmem : CvR (A (σ 0) 0) (A (σ 1) 0) (A (σ 2) 0) (A (σ 0) 1 + k * A (σ 0) 0)
      (A (σ 0) 2 + m * A (σ 0) 1 + l * A (σ 0) 0) (A (σ 1) 1 + k * A (σ 1) 0)
      (A (σ 2) 1 + k * A (σ 2) 0) (A (σ 1) 2 + m * A (σ 1) 1 + l * A (σ 1) 0)
      (A (σ 2) 2 + m * A (σ 2) 1 + l * A (σ 2) 0) := by
    refine cv_real hv' ?_ (hmax' _) (hmax' _) hk hl3 ?_ ?_ g1 ?_ hsd
    · rw [hX]
      exact hβ
    · rw [hX, hX]
      exact hdm _
    · rw [hY, hX]
      exact hm
    · rw [hX]
      exact g2
  show cvT σ (rm A !![1, k, l; 0, 1, m; 0, 0, 1]) ∈ cvS
  unfold cvT
  rw [c0, c0, c0, c1, c1, c1, c2, c2, c2]
  exact (cv_mem _ _ _ _ _ _ _ _ _).2 hmem

theorem cover : ∃ F : Set G, MeasurableSet F ∧ volume F < ⊤ ∧
    ∀ g : G, 0 < dt g → dt g ≤ 1 → ∃ h : Matrix (Fin 3) (Fin 3) ℤ, h.det = 1 ∧ rm g h ∈ F := by
  have hc : ∀ σ, Measurable (cvT σ) := by
    intro σ
    have h : Continuous (cvT σ) := by
      unfold cvT
      fun_prop
    exact h.measurable
  refine ⟨⋃ σ, cvT σ ⁻¹' cvS, MeasurableSet.iUnion fun σ => hc σ cv_meas, ?_, fun g h0 h1 => ?_⟩
  · exact (measure_iUnion_fintype_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun σ _ => cv_pre σ cv_meas cv_vol)
  · obtain ⟨h, σ, h2, h3⟩ := cv_red g h0 h1
    exact ⟨h, h2, mem_iUnion.2 ⟨σ, h3⟩⟩

/-- The group of integer matrices of determinant one. -/
abbrev Gam := Matrix.SpecialLinearGroup (Fin 3) ℤ

instance gam_countable : Countable Gam := by
  haveI : Countable (Matrix (Fin 3) (Fin 3) ℤ) := inferInstanceAs (Countable (Fin 3 → Fin 3 → ℤ))
  exact Subtype.coe_injective.countable

/-- Matrices with determinant in `(0, 1]`. -/
def YY : Set G := {g | 0 < dt g ∧ dt g ≤ 1}

theorem yy_measurable : MeasurableSet YY :=
  (measurableSet_lt measurable_const dt_measurable).inter
    (measurableSet_le dt_measurable measurable_const)

theorem rm_measurable (h : Matrix (Fin 3) (Fin 3) ℤ) : Measurable fun g : G => rm g h := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  unfold rm
  exact Finset.measurable_sum _ fun k _ => (entry_measurable i k).mul measurable_const

theorem lm_measurable (M : Matrix (Fin 3) (Fin 3) ℝ) : Measurable fun g : G => lm M g := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  unfold lm
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul (entry_measurable k j)

theorem dt_lm (M : Matrix (Fin 3) (Fin 3) ℝ) (g : G) : dt (lm M g) = M.det * dt g := by
  rw [dt_eq, dt_eq, Matrix.det_fin_three]
  simp only [lm, Fin.sum_univ_three]
  ring

/-- A matrix of determinant one preserves the volume of the rows. -/
theorem row_preserving (N : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.det = 1) :
    MeasurePreserving (fun u : Fin 3 → ℝ => N.mulVec u) volume volume := by
  refine ⟨(Continuous.matrix_mulVec continuous_const continuous_id).measurable, ?_⟩
  have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := N) (by rw [hN]; exact one_ne_zero)
  rw [hN, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h1
  exact h1

theorem rows_preserving (N : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.det = 1) :
    MeasurePreserving (fun (g : G) (i : Fin 3) => N.mulVec (g i)) volume volume :=
  volume_preserving_pi fun _ => row_preserving N hN

theorem rm_preserving (h : Matrix (Fin 3) (Fin 3) ℤ) (hh : h.det = 1) :
    MeasurePreserving (fun g : G => rm g h) volume volume := by
  let N : Matrix (Fin 3) (Fin 3) ℝ := fun j k => (h k j : ℝ)
  have hN : N.det = 1 := by
    rw [Matrix.det_fin_three] at hh ⊢
    have h1 : ((h 0 0 * h 1 1 * h 2 2 - h 0 0 * h 1 2 * h 2 1 - h 0 1 * h 1 0 * h 2 2 +
      h 0 1 * h 1 2 * h 2 0 + h 0 2 * h 1 0 * h 2 1 - h 0 2 * h 1 1 * h 2 0 : ℤ) : ℝ) = 1 := by
      rw [hh, Int.cast_one]
    push_cast at h1
    simp only [N]
    linarith
  have h2 := rows_preserving N hN
  have h3 : (fun (g : G) (i : Fin 3) => N.mulVec (g i)) = fun g : G => rm g h := by
    funext g i j
    simp only [Matrix.mulVec, dotProduct, rm, N]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rwa [h3] at h2

/-- Transposition, as a linear map. -/
def trL : G →ₗ[ℝ] G where
  toFun g := fun i j => g j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tr_preserving : MeasurePreserving (fun g : G => trL g) volume volume := by
  have h1 : trL ∘ₗ trL = LinearMap.id := by
    ext g i j
    rfl
  have h2 : LinearMap.det trL * LinearMap.det trL = 1 := by
    rw [← LinearMap.det_comp, h1, LinearMap.det_id]
  have h3 : LinearMap.det trL ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  have h4 : |(LinearMap.det trL)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.mp h2 with h5 | h5
    · rw [h5, inv_one, abs_one]
    · rw [h5, inv_neg, inv_one, abs_neg, abs_one]
  refine ⟨trL.continuous_of_finiteDimensional.measurable, ?_⟩
  have h5 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure G) h3
  rw [h4, ENNReal.ofReal_one, one_smul] at h5
  exact h5

theorem lm_preserving (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det = 1) :
    MeasurePreserving (fun g : G => lm M g) volume volume := by
  have h1 := tr_preserving.comp ((rows_preserving M hM).comp tr_preserving)
  have h2 : (fun g : G => trL g) ∘ ((fun (g : G) (i : Fin 3) => M.mulVec (g i)) ∘
      fun g : G => trL g) = fun g : G => lm M g := by
    funext g i j
    rfl
  rwa [h2] at h1

theorem rm_yy (h : Gam) (g : G) : rm g h.1 ∈ YY ↔ g ∈ YY := by
  unfold YY
  rw [mem_setOf_eq, mem_setOf_eq, dt_rm, h.2, Int.cast_one, mul_one]

theorem rm_pres_yy (h : Gam) :
    MeasurePreserving (fun g : G => rm g h.1) (volume.restrict YY) (volume.restrict YY) := by
  have h1 := (rm_preserving h.1 h.2).restrict_preimage yy_measurable
  have h2 : (fun g : G => rm g h.1) ⁻¹' YY = YY := by
    ext g
    exact rm_yy h g
  rwa [h2] at h1

theorem lm_pres_yy (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det = 1) :
    MeasurePreserving (fun g : G => lm M g) (volume.restrict YY) (volume.restrict YY) := by
  have h1 := (lm_preserving M hM).restrict_preimage yy_measurable
  have h2 : (fun g : G => lm M g) ⁻¹' YY = YY := by
    ext g
    unfold YY
    rw [mem_preimage, mem_setOf_eq, mem_setOf_eq, dt_lm, hM, one_mul]
  rwa [h2] at h1

theorem unfold_sum (a b : G → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ g in YY, a g * ∑' h : Gam, b (rm g h.1) = ∫⁻ g in YY, b g * ∑' h : Gam, a (rm g h.1) := by
  have h1 : ∀ h : Gam, ∫⁻ g in YY, a g * b (rm g h.1) =
      ∫⁻ g in YY, b g * a (rm g (h⁻¹).1) := by
    intro h
    have h2 : Measurable fun g : G => b g * a (rm g (h⁻¹).1) :=
      hb.mul (ha.comp (rm_measurable _))
    rw [← (rm_pres_yy h).lintegral_comp h2]
    refine lintegral_congr fun g => ?_
    have h3 : rm (rm g h.1) (h⁻¹).1 = g := by
      have h4 : h.1 * (h⁻¹).1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [rm_rm, h4, rm_one]
    rw [h3, mul_comm]
  have m1 : ∀ h : Gam, Measurable fun g : G => a g * b (rm g h.1) := fun h =>
    ha.mul (hb.comp (rm_measurable h.1))
  have m2 : ∀ h : Gam, Measurable fun g : G => b g * a (rm g h.1) := fun h =>
    hb.mul (ha.comp (rm_measurable h.1))
  have e1 : ∫⁻ g in YY, ∑' h : Gam, a g * b (rm g h.1) =
      ∑' h : Gam, ∫⁻ g in YY, a g * b (rm g h.1) :=
    lintegral_tsum fun h => (m1 h).aemeasurable
  have e2 : ∫⁻ g in YY, ∑' h : Gam, b g * a (rm g h.1) =
      ∑' h : Gam, ∫⁻ g in YY, b g * a (rm g h.1) :=
    lintegral_tsum fun h => (m2 h).aemeasurable
  simp only [← ENNReal.tsum_mul_left]
  refine (e1.trans ((tsum_congr h1).trans ?_)).trans e2.symm
  exact (Equiv.inv Gam).tsum_eq fun h : Gam => ∫⁻ g in YY, b g * a (rm g h.1)

/-- The size of a matrix. -/
noncomputable def nn (g : G) : ℕ := ⌈‖g‖⌉₊

theorem nn_measurable : Measurable nn := Nat.measurable_ceil.comp measurable_norm

/-- The matrices of least size in their class. -/
def FF : Set G := {g | ∀ h : Gam, nn g ≤ nn (rm g h.1)}

theorem ff_measurable : MeasurableSet FF := by
  unfold FF
  rw [setOf_forall]
  exact MeasurableSet.iInter fun h =>
    measurableSet_le nn_measurable (nn_measurable.comp (rm_measurable h.1))

theorem rm_mul (g : G) (h k : Gam) : rm (rm g h.1) k.1 = rm g (h * k).1 := by
  rw [rm_rm, ← Matrix.SpecialLinearGroup.coe_mul]

theorem ff_exists (g : G) : ∃ h : Gam, rm g h.1 ∈ FF := by
  obtain ⟨n, ⟨h, hn⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ))
    (range fun h : Gam => nn (rm g h.1)) ⟨_, 1, rfl⟩
  refine ⟨h, fun k => ?_⟩
  rw [rm_mul]
  have h1 := hmin _ ⟨h * k, rfl⟩
  have h2 : nn (rm g h.1) = n := hn
  rw [h2]
  exact not_lt.mp h1

theorem ff_finite (g : G) (hg : dt g ≠ 0) : {h : Gam | rm g h.1 ∈ FF}.Finite := by
  obtain ⟨h0, hh0⟩ := ff_exists g
  let n := nn (rm g h0.1)
  have h1 : ∀ h : Gam, rm g h.1 ∈ FF → nn (rm g h.1) ≤ n := by
    intro h hh
    have h2 := hh (h⁻¹ * h0)
    rwa [rm_mul, mul_inv_cancel_left] at h2
  have h3 : {z : Fin 3 → Fin 3 → ℤ | ∀ j, z j ∈ {z : Fin 3 → ℤ | ∀ i, |row g i z| ≤ (n : ℝ)}}.Finite :=
    Set.Finite.pi' fun _ => row_finite g hg n
  refine Set.Finite.of_finite_image (f := fun (h : Gam) (j k : Fin 3) => h.1 k j) (h3.subset ?_) ?_
  · rintro _ ⟨h, hh, rfl⟩ j i
    have h4 : row g i (fun k => h.1 k j) = rm g h.1 i j := rfl
    have h5 : |rm g h.1 i j| ≤ ‖rm g h.1‖ :=
      (norm_le_pi_norm (rm g h.1 i) j).trans (norm_le_pi_norm (rm g h.1) i)
    have h6 : ‖rm g h.1‖ ≤ (nn (rm g h.1) : ℝ) := Nat.le_ceil _
    have h7 : (nn (rm g h.1) : ℝ) ≤ n := by exact_mod_cast h1 h hh
    change |row g i (fun k => h.1 k j)| ≤ (n : ℝ)
    rw [h4]
    exact (h5.trans h6).trans h7
  · intro h _ k _ hhk
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    exact congrFun (congrFun hhk j) i

/-- The number of matrices of least size in a class. -/
noncomputable def NN (g : G) : ℝ≥0∞ := ∑' h : Gam, FF.indicator (fun _ => (1 : ℝ≥0∞)) (rm g h.1)

theorem ind_measurable {S : Set G} (hS : MeasurableSet S) :
    Measurable (S.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hS

theorem nn_sum_measurable : Measurable NN :=
  Measurable.ennreal_tsum fun h => (ind_measurable ff_measurable).comp (rm_measurable h.1)

theorem NN_rm (g : G) (h : Gam) : NN (rm g h.1) = NN g := by
  unfold NN
  simp only [rm_mul]
  exact (Equiv.mulLeft h).tsum_eq fun k : Gam => FF.indicator (fun _ => (1 : ℝ≥0∞)) (rm g k.1)

theorem NN_ne_zero (g : G) : NN g ≠ 0 := by
  obtain ⟨h, hh⟩ := ff_exists g
  intro h0
  have h1 := ENNReal.tsum_eq_zero.mp h0 h
  rw [indicator_of_mem hh] at h1
  exact one_ne_zero h1

theorem NN_ne_top (g : G) (hg : dt g ≠ 0) : NN g ≠ ⊤ := by
  unfold NN
  have hfin := ff_finite g hg
  have hs : ∑' h : Gam, FF.indicator (fun _ => (1 : ℝ≥0∞)) (rm g h.1) =
      ∑ h ∈ hfin.toFinset, FF.indicator (fun _ => (1 : ℝ≥0∞)) (rm g h.1) :=
    tsum_eq_sum fun h hh => by
      have h3 : rm g h.1 ∉ FF := fun h2 => hh (hfin.mem_toFinset.mpr h2)
      exact indicator_of_notMem h3 (fun _ => (1 : ℝ≥0∞))
  rw [hs]
  refine (ENNReal.sum_lt_top.mpr fun h hh => ?_).ne
  have hh := hfin.mem_toFinset.mp hh
  rw [indicator_of_mem (show rm g h.1 ∈ FF from hh)]
  exact ENNReal.one_lt_top

/-- The weight. -/
noncomputable def ww (g : G) : ℝ≥0∞ := FF.indicator (fun _ => (1 : ℝ≥0∞)) g * (NN g)⁻¹

theorem ww_measurable : Measurable ww :=
  (ind_measurable ff_measurable).mul nn_sum_measurable.inv

theorem ww_sum (g : G) (hg : dt g ≠ 0) : ∑' h : Gam, ww (rm g h.1) = 1 := by
  unfold ww
  simp only [NN_rm]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel (NN_ne_zero g) (NN_ne_top g hg)

theorem exists_measure : ∃ m : Measure G, IsProbabilityMeasure m ∧
    m ≪ volume.restrict {g | 0 < dt g} ∧
    ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M.det = 1 → ∀ E : Set G, MeasurableSet E →
      (∀ g (h : Matrix (Fin 3) (Fin 3) ℤ), h.det = 1 → (rm g h ∈ E ↔ g ∈ E)) →
      m (lm M ⁻¹' E) = m E := by
  have hY : ∀ᵐ g ∂(volume.restrict YY), g ∈ YY := ae_restrict_mem yy_measurable
  let m0 : Measure G := (volume.restrict YY).withDensity ww
  have hm0 : ∀ E : Set G, MeasurableSet E →
      m0 E = ∫⁻ g in YY, E.indicator (fun _ => (1 : ℝ≥0∞)) g * ww g := by
    intro E hE
    rw [withDensity_apply _ hE, ← lintegral_indicator hE]
    refine lintegral_congr fun g => ?_
    by_cases hg : g ∈ E
    · rw [indicator_of_mem hg, indicator_of_mem hg, one_mul]
    · rw [indicator_of_notMem hg, indicator_of_notMem hg, zero_mul]
  have huniv : m0 univ = ∫⁻ g in YY, ww g := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  -- finite
  have hfin : m0 univ ≠ ⊤ := by
    obtain ⟨F, hF, hFv, hFc⟩ := cover
    have h1 : ∫⁻ g in YY, ww g ≤
        ∫⁻ g in YY, ww g * ∑' h : Gam, F.indicator (fun _ => (1 : ℝ≥0∞)) (rm g h.1) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hY] with g hg
      obtain ⟨h, hh, hhF⟩ := hFc g hg.1 hg.2
      have h2 : (1 : ℝ≥0∞) ≤ ∑' h : Gam, F.indicator (fun _ => (1 : ℝ≥0∞)) (rm g h.1) := by
        refine le_trans ?_ (ENNReal.le_tsum (⟨h, hh⟩ : Gam))
        rw [indicator_of_mem (show rm g (⟨h, hh⟩ : Gam).1 ∈ F from hhF)]
      calc ww g = ww g * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_right h2 (ww g)
    rw [unfold_sum ww _ ww_measurable (ind_measurable hF)] at h1
    have h3 : ∫⁻ g in YY, F.indicator (fun _ => (1 : ℝ≥0∞)) g * ∑' h : Gam, ww (rm g h.1) ≤
        volume F := by
      calc ∫⁻ g in YY, F.indicator (fun _ => (1 : ℝ≥0∞)) g * ∑' h : Gam, ww (rm g h.1)
          = ∫⁻ g in YY, F.indicator (fun _ => (1 : ℝ≥0∞)) g := by
            refine lintegral_congr_ae ?_
            filter_upwards [hY] with g hg
            rw [ww_sum g hg.1.ne', mul_one]
        _ ≤ ∫⁻ g, F.indicator (fun _ => (1 : ℝ≥0∞)) g :=
            lintegral_mono' Measure.restrict_le_self le_rfl
        _ = volume F := by
            rw [lintegral_indicator hF, lintegral_const, one_mul, Measure.restrict_apply_univ]
    rw [huniv]
    exact ((h1.trans h3).trans_lt hFv).ne
  -- not zero
  have hne : m0 univ ≠ 0 := by
    intro h0
    rw [huniv, lintegral_eq_zero_iff ww_measurable] at h0
    have h1 := unfold_sum (fun _ => 1) ww measurable_const ww_measurable
    have h2 : ∫⁻ g in YY, ww g * ∑' _ : Gam, (1 : ℝ≥0∞) = 0 := by
      have hm : Measurable fun g : G => ww g * ∑' _ : Gam, (1 : ℝ≥0∞) :=
        ww_measurable.mul measurable_const
      rw [lintegral_eq_zero_iff hm]
      filter_upwards [h0] with g hg
      have h3 : ww g = 0 := hg
      change ww g * _ = 0
      rw [h3, zero_mul]
    have h3 : ∫⁻ g in YY, (1 : ℝ≥0∞) * ∑' h : Gam, ww (rm g h.1) = volume YY := by
      calc ∫⁻ g in YY, (1 : ℝ≥0∞) * ∑' h : Gam, ww (rm g h.1) = ∫⁻ _ in YY, (1 : ℝ≥0∞) := by
            refine lintegral_congr_ae ?_
            filter_upwards [hY] with g hg
            rw [ww_sum g hg.1.ne', mul_one]
        _ = volume YY := by rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
    have h4 : volume YY = 0 := by rw [← h3, ← h2]; exact h1
    have hdc : Continuous dt := by
      have h5 : dt = fun g : G => g 0 0 * g 1 1 * g 2 2 - g 0 0 * g 1 2 * g 2 1 -
        g 0 1 * g 1 0 * g 2 2 + g 0 1 * g 1 2 * g 2 0 + g 0 2 * g 1 0 * g 2 1 -
        g 0 2 * g 1 1 * g 2 0 := funext dt_eq
      rw [h5]
      fun_prop
    have h5 : IsOpen {g : G | 0 < dt g ∧ dt g < 1} :=
      (isOpen_lt continuous_const hdc).inter (isOpen_lt hdc continuous_const)
    have h6 : {g : G | 0 < dt g ∧ dt g < 1}.Nonempty := by
      refine ⟨![![1 / 2, 0, 0], ![0, 1, 0], ![0, 0, 1]], ?_⟩
      have h7 : dt ![![1 / 2, 0, 0], ![0, 1, 0], ![0, 0, 1]] = 1 / 2 := by
        rw [dt_eq]
        simp
      rw [mem_setOf_eq, h7]
      norm_num
    have h8 : {g : G | 0 < dt g ∧ dt g < 1} ⊆ YY := fun g hg => ⟨hg.1, hg.2.le⟩
    exact (h5.measure_pos volume h6).ne' (measure_mono_null h8 h4)
  -- invariant
  have hinv : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M.det = 1 → ∀ E : Set G, MeasurableSet E →
      (∀ g (h : Matrix (Fin 3) (Fin 3) ℤ), h.det = 1 → (rm g h ∈ E ↔ g ∈ E)) →
      m0 (lm M ⁻¹' E) = m0 E := by
    intro M hM E hE hEi
    have hunit : IsUnit M.det := by rw [hM]; exact isUnit_one
    have hMi : (M⁻¹).det = 1 := by
      have h1 := congrArg Matrix.det (Matrix.nonsing_inv_mul M hunit)
      rwa [Matrix.det_mul, hM, mul_one, Matrix.det_one] at h1
    let a : G → ℝ≥0∞ := fun g => E.indicator (fun _ => (1 : ℝ≥0∞)) g * ww (lm M⁻¹ g)
    have ha : Measurable a := (ind_measurable hE).mul (ww_measurable.comp (lm_measurable _))
    have hlr : ∀ (g : G) (h : Gam), lm M⁻¹ (rm g h.1) = rm (lm M⁻¹ g) h.1 := by
      intro g h
      funext i j
      simp only [lm, rm, Fin.sum_univ_three]
      ring
    have hll : ∀ g : G, lm M⁻¹ (lm M g) = g := by
      intro g
      have h1 : ∀ (P Q : Matrix (Fin 3) (Fin 3) ℝ) (g : G), lm P (lm Q g) = lm (P * Q) g := by
        intro P Q g
        funext i j
        simp only [lm, Matrix.mul_apply, Fin.sum_univ_three]
        ring
      rw [h1, Matrix.nonsing_inv_mul M hunit]
      funext i j
      simp [lm, Matrix.one_apply]
    rw [hm0 _ (lm_measurable M hE), hm0 _ hE]
    calc ∫⁻ g in YY, (lm M ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) g * ww g
        = ∫⁻ g in YY, a (lm M g) := by
          refine lintegral_congr fun g => ?_
          simp only [a, hll]
          rfl
      _ = ∫⁻ g in YY, a g := (lm_pres_yy M hM).lintegral_comp ha
      _ = ∫⁻ g in YY, a g * ∑' h : Gam, ww (rm g h.1) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hY] with g hg
          rw [ww_sum g hg.1.ne', mul_one]
      _ = ∫⁻ g in YY, ww g * ∑' h : Gam, a (rm g h.1) := unfold_sum a ww ha ww_measurable
      _ = ∫⁻ g in YY, E.indicator (fun _ => (1 : ℝ≥0∞)) g * ww g := by
          refine lintegral_congr_ae ?_
          filter_upwards [hY] with g hg
          have h1 : ∀ h : Gam, a (rm g h.1) =
              E.indicator (fun _ => (1 : ℝ≥0∞)) g * ww (rm (lm M⁻¹ g) h.1) := by
            intro h
            simp only [a, hlr]
            congr 1
            by_cases hgE : g ∈ E
            · rw [indicator_of_mem hgE, indicator_of_mem ((hEi g h.1 h.2).mpr hgE)]
            · rw [indicator_of_notMem hgE,
                indicator_of_notMem fun h2 => hgE ((hEi g h.1 h.2).mp h2)]
          rw [tsum_congr h1, ENNReal.tsum_mul_left, ww_sum _ (by
            rw [dt_lm, hMi, one_mul]
            exact hg.1.ne'), mul_one, mul_comm]
  refine ⟨(m0 univ)⁻¹ • m0, ⟨?_⟩, ?_, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hne hfin
  · have h1 : m0 ≪ volume.restrict YY := withDensity_absolutelyContinuous _ _
    have h2 : volume.restrict YY ≪ volume.restrict {g : G | 0 < dt g} :=
      (Measure.restrict_mono (fun g hg => hg.1) le_rfl).absolutelyContinuous
    exact (Measure.smul_absolutelyContinuous).trans (h1.trans h2)
  · intro M hM E hE hEi
    rw [Measure.smul_apply, Measure.smul_apply, hinv M hM E hE hEi]

/-! ### Part D: almost every `g` -/

theorem null_line (a : Fin 3 → ℝ) (ha : a ≠ 0) :
    volume {u : Fin 3 → ℝ | ∑ j, a j * u j = 0} = 0 := by
  let l : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := ∑ j, a j • LinearMap.proj j
  have hl : ∀ u, l u = ∑ j, a j * u j := by
    intro u
    simp [l, LinearMap.sum_apply]
  have h1 : {u : Fin 3 → ℝ | ∑ j, a j * u j = 0} = (LinearMap.ker l : Set (Fin 3 → ℝ)) := by
    ext u
    rw [SetLike.mem_coe, LinearMap.mem_ker, hl]
    rfl
  rw [h1]
  refine Measure.addHaar_submodule volume _ ?_
  intro h2
  refine ha (funext fun j => ?_)
  have h3 : Pi.single j (1 : ℝ) ∈ LinearMap.ker l := by
    rw [h2]
    exact Submodule.mem_top
  rw [LinearMap.mem_ker, hl] at h3
  simpa [Pi.single_apply] using h3

/-- A property of the last row that holds almost everywhere. -/
theorem ae_last {P : (Fin 3 → ℝ) → Prop} (h : ∀ᵐ u : Fin 3 → ℝ, P u) :
    ∀ᵐ g : G, P (g 2) :=
  (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => (volume : Measure (Fin 3 → ℝ))) 2).ae h

theorem lam_nonempty : ∀ᵐ g ∂(volume.restrict {g : G | 0 < dt g}), (Lam g).points.Nonempty := by
  have h1 : ∀ᵐ u : Fin 3 → ℝ, ∀ a : Fin 3 → ℤ, a ≠ 0 → ∑ j, (a j : ℝ) * u j ≠ 0 := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases ha : a = 0
    · exact Filter.Eventually.of_forall fun u h => absurd ha h
    · have h2 := null_line (fun j => (a j : ℝ)) (fun h => ha (funext fun j => by
        have h3 : (a j : ℝ) = 0 := congrFun h j
        exact_mod_cast h3))
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2] with u hu _ h3
      exact hu h3
  have h2 := ae_last h1
  rw [ae_restrict_iff' (measurableSet_lt measurable_const dt_measurable)]
  filter_upwards [h2] with g hg hD
  have hD' : 0 < dt g := hD
  -- a small positive value of the last row
  let f : (Fin 3 → ℤ) →+ ℝ :=
    { toFun := fun z => row g 2 z
      map_zero' := by simp [row]
      map_add' := by
        intro z w
        simp only [row_eq, Pi.add_apply]
        push_cast
        ring }
  have hf : ∀ z, f z = row g 2 z := fun _ => rfl
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hne
    refine hg z hne ?_
    rw [← hz, hf, row]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let δ : ℝ := min 1 (dt g)
  have hδ : 0 < δ := lt_min one_pos hD'
  have hex : ∃ z, 0 < row g 2 z ∧ row g 2 z < δ := by
    have h3 : Dense (f.range : Set ℝ) ∨ ∃ a, f.range = AddSubgroup.closure {a} :=
      AddSubgroup.dense_or_cyclic f.range
    rcases h3 with h3 | ⟨a, ha⟩
    · obtain ⟨x, ⟨z, hz⟩, hx⟩ := h3.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hδ)
      have h4 : row g 2 z = x := hz
      exact ⟨z, by rw [h4]; exact hx.1, by rw [h4]; exact hx.2⟩
    · exfalso
      have h4 : ∀ z, ∃ n : ℤ, n • a = f z := by
        intro z
        have h5 : f z ∈ AddSubgroup.closure {a} := by
          rw [← ha]
          exact ⟨z, rfl⟩
        exact AddSubgroup.mem_closure_singleton.mp h5
      obtain ⟨m, hm⟩ := h4 (Pi.single 0 1)
      obtain ⟨n, hn⟩ := h4 (Pi.single 1 1)
      have h6 : f (n • Pi.single 0 1) = f (m • Pi.single 1 1) := by
        rw [map_zsmul, map_zsmul, ← hm, ← hn, smul_smul, smul_smul, mul_comm]
      have h7 := hinj h6
      have h8 : n = 0 := by simpa using congrFun h7 0
      rw [h8, zero_smul] at hn
      have h9 : f (Pi.single 1 1) = f 0 := by rw [← hn, map_zero]
      have h10 := congrFun (hinj h9) 1
      simp at h10
  obtain ⟨z, hz1, hz2⟩ := hex
  -- divide by the greatest common divisor
  obtain ⟨e, he⟩ := (IsPrincipalIdealRing.principal (Ideal.span (range z))).principal
  have h3 : ∀ i, e ∣ z i := by
    intro i
    rw [← Ideal.mem_span_singleton]
    have h4 : z i ∈ Ideal.span (range z) := Ideal.subset_span (mem_range_self i)
    rw [he] at h4
    exact h4
  choose w hw using h3
  have he0 : e ≠ 0 := by
    intro h0
    have h4 : z = 0 := funext fun i => by rw [hw i, h0, zero_mul]; rfl
    rw [h4] at hz1
    simp [row] at hz1
  have hprim : Prim w := by
    intro d hd
    have h4 : e ∈ Ideal.span (range z) := by
      rw [he]
      exact Ideal.mem_span_singleton_self e
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h4
    have h5 : e * (∑ i, c i * w i) = e * 1 := by
      rw [mul_one]
      conv_rhs => rw [← hc]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hw i]; ring
    have h6 := mul_left_cancel₀ he0 h5
    refine isUnit_of_dvd_one ?_
    rw [← h6]
    exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (hd i) _
  have hrow : row g 2 z = (e : ℝ) * row g 2 w := by
    rw [row_eq, row_eq, hw 0, hw 1, hw 2]
    push_cast
    ring
  have hneg : ∀ v : Fin 3 → ℤ, row g 2 (-v) = -row g 2 v := by
    intro v
    simp only [row_eq, Pi.neg_apply]
    push_cast
    ring
  have hfin : ∀ v : Fin 3 → ℤ, Prim v → 0 < row g 2 v → row g 2 v ≤ row g 2 z →
      (Lam g).points.Nonempty := by
    intro v hv h4 h5
    refine ⟨pt g v, v, ⟨hv, h4, ?_⟩, rfl⟩
    have h6 : row g 2 v ≤ 1 := (h5.trans hz2.le).trans (min_le_left _ _)
    have h7 : row g 2 v ≤ dt g := (h5.trans hz2.le).trans (min_le_right _ _)
    exact (pow_le_of_le_one h4.le h6 (by norm_num)).trans h7
  have habs : (1 : ℝ) ≤ |(e : ℝ)| := by
    have h4 := Int.one_le_abs he0
    exact_mod_cast h4
  have h5 : row g 2 z = |(e : ℝ)| * |row g 2 w| := by
    rw [← abs_mul, ← hrow, abs_of_pos hz1]
  have h6 : |row g 2 w| ≤ row g 2 z := by
    rw [h5]
    exact le_mul_of_one_le_left (abs_nonneg _) habs
  have h7 : row g 2 w ≠ 0 := by
    intro h0
    rw [hrow, h0, mul_zero] at hz1
    exact lt_irrefl _ hz1
  rcases lt_or_gt_of_ne h7 with h8 | h8
  · refine hfin (-w) ?_ ?_ ?_
    · intro d hd
      exact hprim d fun i => by
        have h9 := hd i
        rwa [Pi.neg_apply, dvd_neg] at h9
    · rw [hneg]
      linarith
    · rw [hneg]
      rwa [abs_of_neg h8] at h6
  · exact hfin w hprim h8 (by rwa [abs_of_pos h8] at h6)

theorem null_of_lines (N : Set (Fin 3 → ℝ)) (hN : MeasurableSet N) (v : Fin 3 → ℝ)
    (h : ∀ᵐ u : Fin 3 → ℝ, ∀ᵐ s : ℝ, u + s • v ∉ N) : ∀ᵐ u : Fin 3 → ℝ, u ∉ N := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hf : Measurable fun p : (Fin 3 → ℝ) × ℝ => p.1 + p.2 • v :=
    (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  let A : Set ((Fin 3 → ℝ) × ℝ) := (fun p : (Fin 3 → ℝ) × ℝ => p.1 + p.2 • v) ⁻¹' N
  have hA : MeasurableSet A := hf hN
  have h1 : (volume : Measure (Fin 3 → ℝ)).prod ν A = 0 := by
    rw [Measure.measure_prod_null hA]
    filter_upwards [h] with u hu
    have h2 : ∀ᵐ s ∂ν, u + s • v ∉ N := ae_restrict_of_ae hu
    exact measure_eq_zero_iff_ae_notMem.mpr h2
  rw [Measure.prod_apply_symm hA] at h1
  have h3 : ∀ s : ℝ, volume ((fun u : Fin 3 → ℝ => (u, s)) ⁻¹' A) = volume N := by
    intro s
    exact measure_preimage_add_right volume (s • v) N
  simp only [h3] at h1
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one] at h1
  exact measure_eq_zero_iff_ae_notMem.mp h1

/-- The value of the linear form `u` at `z`. -/
def lin (u : Fin 3 → ℝ) (z : Fin 3 → ℤ) : ℝ := ∑ j, u j * (z j : ℝ)

theorem ae_lin : ∀ᵐ u : Fin 3 → ℝ, ∀ z : Fin 3 → ℤ, z ≠ 0 → lin u z ≠ 0 := by
  refine ae_all_iff.mpr fun a => ?_
  by_cases ha : a = 0
  · exact Filter.Eventually.of_forall fun u h => absurd ha h
  · have h2 := null_line (fun j => (a j : ℝ)) (fun h => ha (funext fun j => by
      have h3 : (a j : ℝ) = 0 := congrFun h j
      exact_mod_cast h3))
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2] with u hu _ h3
    refine hu ?_
    change ∑ j, (a j : ℝ) * u j = 0
    rw [← h3, lin]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem prim_ne_zero (z : Fin 3 → ℤ) (hz : Prim z) : z ≠ 0 := by
  intro h
  have h1 := hz 0 (fun i => by rw [h]; exact dvd_zero _)
  exact not_isUnit_zero h1

theorem prim_parallel (z w : Fin 3 → ℤ) (hz : Prim z) (hw : Prim w) (s t : ℝ) (hs : s ≠ 0)
    (ht : t ≠ 0) (h4 : ∀ j, s * (z j : ℝ) = t * (w j : ℝ)) : z = w ∨ z = -w := by
  obtain ⟨u, hu⟩ := prim_bezout z hz
  have hcross : ∀ j k, z k * w j = w k * z j := by
    intro j k
    have h5 : (s * t) * ((z k : ℝ) * w j) = (s * t) * ((w k : ℝ) * z j) := by
      linear_combination (t * (w j : ℝ)) * h4 k - (t * (w k : ℝ)) * h4 j
    have h6 := mul_left_cancel₀ (mul_ne_zero hs ht) h5
    exact_mod_cast h6
  have h7 : ∀ j, w j = (∑ k, u k * w k) * z j := by
    intro j
    calc w j = (∑ k, u k * z k) * w j := by rw [hu, one_mul]
      _ = (∑ k, u k * w k) * z j := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, mul_assoc, hcross j k]
  have h8 : IsUnit (∑ k, u k * w k) := hw _ fun j => ⟨z j, h7 j⟩
  rcases Int.isUnit_iff.mp h8 with h9 | h9
  · left
    funext j
    rw [h7 j, h9, one_mul]
  · right
    funext j
    rw [Pi.neg_apply, h7 j, h9]
    ring

/-- A sum of simple fractions with different poles has finitely many zeros. -/
theorem fractions_finite (r : ℕ) (C a b : Fin r → ℝ) (i0 : Fin r) (hC : C i0 ≠ 0)
    (hb : b i0 ≠ 0) (hab : ∀ j, j ≠ i0 → a j * b i0 - a i0 * b j ≠ 0) :
    {s : ℝ | (∀ i, a i + s * b i ≠ 0) ∧ ∑ i, C i / (a i + s * b i) = 0}.Finite := by
  classical
  let P : Polynomial ℝ := ∑ i, Polynomial.C (C i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.C (a j) + Polynomial.X * Polynomial.C (b j))
  have hev : ∀ s, P.eval s = ∑ i, C i * ∏ j ∈ Finset.univ.erase i, (a j + s * b j) := by
    intro s
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
  have hP : P ≠ 0 := by
    intro h0
    let s0 : ℝ := -a i0 / b i0
    have hs0 : a i0 + s0 * b i0 = 0 := by
      simp only [s0]
      field_simp
      ring
    have h1 := hev s0
    rw [h0, Polynomial.eval_zero, Finset.sum_eq_single i0] at h1
    · rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact hC h2
      · obtain ⟨j, hj, hj2⟩ := Finset.prod_eq_zero_iff.mp h2
        refine hab j (Finset.ne_of_mem_erase hj) ?_
        linear_combination b i0 * hj2 - b j * hs0
    · intro i _ hi
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i0⟩) hs0, mul_zero]
    · intro h2
      exact absurd (Finset.mem_univ i0) h2
  refine (P.roots.toFinset.finite_toSet).subset ?_
  rintro s ⟨hs, hs2⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def, hev]
  have h1 : ∀ i, C i * ∏ j ∈ Finset.univ.erase i, (a j + s * b j) =
      (C i / (a i + s * b i)) * ∏ j, (a j + s * b j) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun j => a j + s * b j) (Finset.mem_univ i),
      ← mul_assoc, div_mul_cancel₀ _ (hs i)]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, hs2, zero_mul]

theorem lin_measurable (z : Fin 3 → ℤ) : Measurable fun u : Fin 3 → ℝ => lin u z := by
  unfold lin
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const

theorem lin_add_smul (u v : Fin 3 → ℝ) (s : ℝ) (z : Fin 3 → ℤ) :
    lin (u + s • v) z = lin u z + s * lin v z := by
  unfold lin
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem ae_indep (r : ℕ) (z : Fin r → Fin 3 → ℤ) (c : Fin r → ℤ) (i0 : Fin r) (hc : c i0 ≠ 0)
    (hz : ∀ i, Prim (z i)) (hzz : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) :
    ∀ᵐ u : Fin 3 → ℝ, (∀ i, lin u (z i) ≠ 0) →
      ¬ ∀ k, ∑ i, ((c i : ℝ) * (z i k : ℝ)) / lin u (z i) = 0 := by
  obtain ⟨v, hv⟩ := ae_lin.exists
  obtain ⟨k0, hk0⟩ := Function.ne_iff.mp (prim_ne_zero (z i0) (hz i0))
  let N : Set (Fin 3 → ℝ) := (⋂ i, {u | lin u (z i) ≠ 0}) ∩
    {u | ∑ i, ((c i : ℝ) * (z i k0 : ℝ)) / lin u (z i) = 0}
  have hN : MeasurableSet N := by
    refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) ?_
    · exact (lin_measurable (z i)) (measurableSet_singleton (0 : ℝ)).compl
    · exact (Finset.measurable_sum _ fun i _ =>
        measurable_const.div (lin_measurable (z i))) (measurableSet_singleton (0 : ℝ))
  have hline : ∀ᵐ u : Fin 3 → ℝ, ∀ᵐ s : ℝ, u + s • v ∉ N := by
    have h1 : ∀ᵐ u : Fin 3 → ℝ, ∀ j, j ≠ i0 →
        lin u (z j) * lin v (z i0) - lin u (z i0) * lin v (z j) ≠ 0 := by
      refine ae_all_iff.mpr fun j => ?_
      by_cases hj : j = i0
      · exact Filter.Eventually.of_forall fun u h => absurd hj h
      · have h2 := null_line (fun k => (z j k : ℝ) * lin v (z i0) - (z i0 k : ℝ) * lin v (z j)) (by
          intro h3
          have h4 := prim_parallel (z j) (z i0) (hz j) (hz i0) (lin v (z i0)) (lin v (z j))
            (hv _ (prim_ne_zero _ (hz i0))) (hv _ (prim_ne_zero _ (hz j))) (fun k => by
              have h5 := congrFun h3 k
              simp only [Pi.zero_apply] at h5
              linear_combination h5)
          rcases h4 with h4 | h4
          · exact (hzz j i0 hj).1 h4
          · exact (hzz j i0 hj).2 h4)
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2] with u hu _ h3
        refine hu ?_
        change ∑ k, ((z j k : ℝ) * lin v (z i0) - (z i0 k : ℝ) * lin v (z j)) * u k = 0
        rw [← h3]
        simp only [lin, Fin.sum_univ_three]
        ring
    filter_upwards [h1] with u hu
    have h2 := fractions_finite r (fun i => (c i : ℝ) * (z i k0 : ℝ)) (fun i => lin u (z i))
      (fun i => lin v (z i)) i0
      (mul_ne_zero (Int.cast_ne_zero.mpr hc) (Int.cast_ne_zero.mpr hk0))
      (hv _ (prim_ne_zero _ (hz i0))) hu
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (h2.measure_zero volume)] with s hs hsN
    refine hs ⟨fun i => ?_, ?_⟩
    · have h3 : lin (u + s • v) (z i) ≠ 0 := mem_iInter.mp hsN.1 i
      rwa [lin_add_smul] at h3
    · have h3 : ∑ i, ((c i : ℝ) * (z i k0 : ℝ)) / lin (u + s • v) (z i) = 0 := hsN.2
      simpa only [lin_add_smul] using h3
  filter_upwards [null_of_lines N hN v hline] with u hu hu1 hu2
  exact hu ⟨mem_iInter.mpr hu1, hu2 k0⟩

theorem lam_qind : ∀ᵐ g ∂(volume.restrict {g : G | 0 < dt g}), QInd (Lam g).points := by
  have h1 : ∀ᵐ u : Fin 3 → ℝ, ∀ (r : ℕ) (z : Fin r → Fin 3 → ℤ) (c : Fin r → ℤ) (i0 : Fin r),
      c i0 ≠ 0 → (∀ i, Prim (z i)) → (∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) →
      (∀ i, lin u (z i) ≠ 0) →
      ¬ ∀ k, ∑ i, ((c i : ℝ) * (z i k : ℝ)) / lin u (z i) = 0 := by
    refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun z => ae_all_iff.mpr fun c =>
      ae_all_iff.mpr fun i0 => ?_
    by_cases h : c i0 ≠ 0 ∧ (∀ i, Prim (z i)) ∧ ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j
    · filter_upwards [ae_indep r z c i0 h.1 h.2.1 h.2.2] with u hu _ _ _ using hu
    · exact Filter.Eventually.of_forall fun u a1 a2 a3 => absurd ⟨a1, a2, a3⟩ h
  have h2 := ae_last h1
  rw [ae_restrict_iff' (measurableSet_lt measurable_const dt_measurable)]
  filter_upwards [h2] with g hg hD r p c hinj hp hc hpc
  have hD' : 0 < dt g := hD
  choose z hz hpz using hp
  by_contra hc0
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hc0
  have hlin : ∀ i, lin (g 2) (z i) = row g 2 (z i) := fun _ => rfl
  refine hg r z c i0 hi0 (fun i => (hz i).1) ?_ (fun i => (hz i).2.1.ne') ?_
  · intro i j hij
    constructor
    · intro h3
      exact hij (hinj (by rw [hpz i, hpz j, h3]))
    · intro h3
      have h4 := (hz i).2.1
      have h5 := (hz j).2.1
      have h6 : row g 2 (-z j) = -row g 2 (z j) := by
        simp only [row_eq, Pi.neg_apply]
        push_cast
        ring
      rw [h3, h6] at h4
      linarith
  · have h3 := ker_zero g hD'.ne'
      (fun k => ∑ i, ((c i : ℝ) * (z i k : ℝ)) / row g 2 (z i)) (by
        intro l
        have h4 : ∑ k, g l k * ∑ i, ((c i : ℝ) * (z i k : ℝ)) / row g 2 (z i) =
            ∑ i, (c i : ℝ) * (row g l (z i) / row g 2 (z i)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_three, row_eq g l]
          ring
        rw [h4]
        have h5 : ∀ m : Fin 2, ∑ i, (c i : ℝ) * (row g m.castSucc (z i) / row g 2 (z i)) = 0 := by
          intro m
          have h6 := congrFun hpc m
          rw [Finset.sum_apply] at h6
          refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h6
          rw [Pi.smul_apply, smul_eq_mul, hpz i]
          rfl
        fin_cases l
        · exact h5 0
        · exact h5 1
        · change ∑ i, (c i : ℝ) * (row g 2 (z i) / row g 2 (z i)) = 0
          have h7 : ∀ i, (c i : ℝ) * (row g 2 (z i) / row g 2 (z i)) = (c i : ℝ) := by
            intro i
            rw [div_self (hz i).2.1.ne', mul_one]
          rw [Finset.sum_congr rfl fun i _ => h7 i]
          exact_mod_cast hc)
    intro k
    exact congrFun h3 k

/-! ### Part C: ergodicity -/

/-- A measurable set of reals that is invariant under a dense set of translations. -/
theorem dense_const (T : Set ℝ) (hT : MeasurableSet T) (H : Set ℝ) (hH : Dense H)
    (h : ∀ p ∈ H, ∀ᵐ s : ℝ, (s + p ∈ T ↔ s ∈ T)) :
    (∀ᵐ s : ℝ, s ∈ T) ∨ ∀ᵐ s : ℝ, s ∉ T := by
  let f : ℝ → ℝ := T.indicator fun _ => (1 : ℝ)
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    intro a b
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
      continuous_const.intervalIntegrable a b
    exact ⟨Integrable.indicator h1.1 hT, Integrable.indicator h1.2 hT⟩
  let φ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
  have hφc : Continuous φ := intervalIntegral.continuous_primitive hint 0
  have hadd1 : ∀ b : ℝ, ∀ p ∈ H, φ (b + p) = φ b + φ p := by
    intro b p hp
    have h1 : φ p + ∫ t in p..(b + p), f t = φ (b + p) :=
      intervalIntegral.integral_add_adjacent_intervals (hint 0 p) (hint p (b + p))
    have h2 : ∫ t in (0 : ℝ)..b, f (t + p) = ∫ t in (0 + p)..(b + p), f t :=
      intervalIntegral.integral_comp_add_right f p
    rw [zero_add] at h2
    have h3 : ∫ t in (0 : ℝ)..b, f (t + p) = φ b := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [h p hp] with s hs _
      by_cases h4 : s ∈ T
      · rw [show f (s + p) = 1 from indicator_of_mem (hs.mpr h4) _,
          show f s = 1 from indicator_of_mem h4 _]
      · rw [show f (s + p) = 0 from indicator_of_notMem (fun h5 => h4 (hs.mp h5)) _,
          show f s = 0 from indicator_of_notMem h4 _]
    rw [← h1, ← h2, h3, add_comm]
  have hadd : ∀ b p : ℝ, φ (b + p) = φ b + φ p := by
    intro b
    have h1 : (fun p => φ (b + p)) = fun p => φ b + φ p :=
      Continuous.ext_on hH (hφc.comp (continuous_const.add continuous_id))
        (continuous_const.add hφc) fun p hp => hadd1 b p hp
    exact fun p => congrFun h1 p
  let ψ : ℝ →+ ℝ :=
    { toFun := φ
      map_zero' := intervalIntegral.integral_same
      map_add' := hadd }
  have hlin : ∀ x, φ x = x * φ 1 := by
    intro x
    have h1 := map_real_smul ψ hφc x (1 : ℝ)
    rw [smul_eq_mul, smul_eq_mul, mul_one] at h1
    exact h1
  have hreal : ∀ a b : ℝ, a ≤ b → volume.real (Ioo a b ∩ T) = (b - a) * φ 1 := by
    intro a b hab
    have h1 : φ a + ∫ t in a..b, f t = φ b :=
      intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)
    have h2 : ∫ t in a..b, f t = volume.real (Ioo a b ∩ T) := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
        setIntegral_indicator hT, setIntegral_const, smul_eq_mul, mul_one]
    rw [← h2, sub_mul, ← hlin, ← hlin]
    linarith
  have hν : volume.restrict T = ENNReal.ofReal (φ 1) • (volume : Measure ℝ) := by
    refine Real.measure_ext_Ioo_rat fun p q => ?_
    rw [Measure.restrict_apply measurableSet_Ioo, Measure.smul_apply, smul_eq_mul, Real.volume_Ioo]
    rcases le_total (p : ℝ) q with hpq | hpq
    · have h1 : volume (Ioo (p : ℝ) q ∩ T) ≠ ⊤ :=
        measure_ne_top_of_subset inter_subset_left (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      rw [← ENNReal.ofReal_toReal h1]
      change ENNReal.ofReal (volume.real (Ioo (p : ℝ) q ∩ T)) = _
      rw [hreal _ _ hpq, mul_comm, ENNReal.ofReal_mul' (sub_nonneg.mpr hpq)]
    · rw [Ioo_eq_empty (not_lt.mpr hpq), empty_inter, measure_empty,
        ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hpq), mul_zero]
  have h1 : ENNReal.ofReal (φ 1) * volume Tᶜ = 0 := by
    have h2 : volume.restrict T Tᶜ = 0 := by
      rw [Measure.restrict_apply hT.compl, compl_inter_self, measure_empty]
    rw [hν, Measure.smul_apply, smul_eq_mul] at h2
    exact h2
  rcases mul_eq_zero.mp h1 with h2 | h2
  · right
    have h3 : volume.restrict T univ = 0 := by
      rw [hν, h2, zero_smul]
      rfl
    rw [Measure.restrict_apply_univ] at h3
    exact measure_eq_zero_iff_ae_notMem.mp h3
  · left
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2] with s hs
    exact not_notMem.mp hs

/-- The action of integer matrices on rows. -/
def act (u : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℤ) : Fin 3 → ℝ := fun j => ∑ k, u k * (h k j : ℝ)

/-- Add the multiples `z k` of the columns to the column `i`. -/
def shear (i : Fin 3) (z : Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun k j => (if k = j then 1 else 0) + if j = i then z k else 0

theorem shear_det (i : Fin 3) (z : Fin 3 → ℤ) (hz : z i = 0) : (shear i z).det = 1 := by
  rw [Matrix.det_fin_three]
  fin_cases i <;> simp_all [shear]

theorem act_shear (u : Fin 3 → ℝ) (i : Fin 3) (z : Fin 3 → ℤ) :
    act u (shear i z) = u + lin u z • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [act, shear, lin, Fin.sum_univ_three] <;> ring

theorem lin_single (i : Fin 3) (z : Fin 3 → ℤ) : lin (Pi.single i (1 : ℝ)) z = z i := by
  simp [lin, Pi.single_apply]

theorem shift_dense (u : Fin 3 → ℝ) (hu : ∀ z : Fin 3 → ℤ, z ≠ 0 → lin u z ≠ 0) (i : Fin 3) :
    Dense {p : ℝ | ∃ z : Fin 3 → ℤ, z i = 0 ∧ lin u z = p} := by
  let f : (Fin 3 → ℤ) →+ ℝ :=
    { toFun := fun z => lin u z
      map_zero' := by simp [lin]
      map_add' := by
        intro z w
        simp only [lin, Fin.sum_univ_three, Pi.add_apply]
        push_cast
        ring }
  let K : AddSubgroup (Fin 3 → ℤ) := (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) i).ker
  have hK : ∀ z, z ∈ K ↔ z i = 0 := fun z => AddMonoidHom.mem_ker
  have hset : {p : ℝ | ∃ z : Fin 3 → ℤ, z i = 0 ∧ lin u z = p} = (K.map f : Set ℝ) := by
    ext p
    constructor
    · rintro ⟨z, hz, hp⟩
      exact ⟨z, (hK z).mpr hz, hp⟩
    · rintro ⟨z, hz, hp⟩
      exact ⟨z, (hK z).mp hz, hp⟩
  rw [hset]
  rcases AddSubgroup.dense_or_cyclic (K.map f) with h | ⟨a, ha⟩
  · exact h
  · exfalso
    obtain ⟨j, k, hj, hk, hjk⟩ : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
      fin_cases i
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    have h4 : ∀ z : Fin 3 → ℤ, z i = 0 → ∃ n : ℤ, n • a = f z := by
      intro z hz
      have h5 : f z ∈ AddSubgroup.closure {a} := by
        rw [← ha]
        exact ⟨z, (hK z).mpr hz, rfl⟩
      exact AddSubgroup.mem_closure_singleton.mp h5
    obtain ⟨m, hm⟩ := h4 (Pi.single j 1) (Pi.single_eq_of_ne hj.symm 1)
    obtain ⟨n, hn⟩ := h4 (Pi.single k 1) (Pi.single_eq_of_ne hk.symm 1)
    have h6 : f (n • Pi.single j 1 - m • Pi.single k 1) = 0 := by
      rw [map_sub, map_zsmul, map_zsmul, ← hm, ← hn, smul_smul, smul_smul, mul_comm, sub_self]
    have h7 : n • (Pi.single j 1 : Fin 3 → ℤ) - m • Pi.single k 1 = 0 := by
      by_contra hne
      exact hu _ hne h6
    have h8 : n = 0 := by
      have h9 := congrFun h7 j
      simpa [Pi.single_eq_of_ne hjk] using h9
    rw [h8, zero_smul] at hn
    have h10 : (Pi.single k 1 : Fin 3 → ℤ) ≠ 0 := by
      intro h11
      have h12 := congrFun h11 k
      simp at h12
    exact hu _ h10 hn.symm

theorem line_ne_zero (u v : Fin 3 → ℝ) (hu : u 0 ≠ 0) : ∀ᵐ s : ℝ, (u + s • v) 0 ≠ 0 := by
  have h1 : {s : ℝ | (u + s • v) 0 = 0} ⊆ {-u 0 / v 0} := by
    intro s hs
    have h2 : u 0 + s * v 0 = 0 := hs
    have h3 : v 0 ≠ 0 := by
      intro h4
      rw [h4, mul_zero, add_zero] at h2
      exact hu h2
    rw [mem_singleton_iff, eq_div_iff h3]
    linarith
  exact measure_eq_zero_iff_ae_notMem.mp (measure_mono_null h1 Real.volume_singleton)

theorem ae_shift {V : Type} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V]
    (μ : Measure V) [μ.IsAddRightInvariant] (t : V) {P : V → Prop} (h : ∀ᵐ v ∂μ, P v) :
    ∀ᵐ v ∂μ, P (v + t) :=
  (measurePreserving_add_right μ t).quasiMeasurePreserving.ae h

theorem translate_one (S : Set (Fin 3 → ℝ)) (hS : MeasurableSet S)
    (h : ∀ u (g : Matrix (Fin 3) (Fin 3) ℤ), g.det = 1 → u 0 ≠ 0 → act u g 0 ≠ 0 →
      (act u g ∈ S ↔ u ∈ S)) (i : Fin 3) (t : ℝ) :
    ∀ᵐ u : Fin 3 → ℝ, (u + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ∈ S ↔ u ∈ S) := by
  let e : Fin 3 → ℝ := Pi.single i (1 : ℝ)
  let A : Set (Fin 3 → ℝ) := (fun u => u + t • e) ⁻¹' S
  have hA : MeasurableSet A := (measurable_id.add_const (t • e)) hS
  have h1 := null_of_lines ((A \ S) ∪ (S \ A)) ((hA.diff hS).union (hS.diff hA)) e (by
    filter_upwards [ae_lin] with u hu
    have hu0 : u 0 ≠ 0 := by
      have h2 := hu (Pi.single 0 1) (by
        intro h3
        have h4 := congrFun h3 0
        simp at h4)
      have h5 : lin u (Pi.single 0 1) = u 0 := by simp [lin, Pi.single_apply]
      rwa [h5] at h2
    let T : Set ℝ := (fun s : ℝ => u + s • e) ⁻¹' S
    have hT : MeasurableSet T :=
      (continuous_const.add (continuous_id.smul continuous_const)).measurable hS
    have h3 := dense_const T hT _ (shift_dense u hu i) (by
      rintro p ⟨z, hz, rfl⟩
      have h4 := line_ne_zero u e hu0
      filter_upwards [h4, ae_shift volume (lin u z) h4] with s hs1 hs2
      have h5 : act (u + s • e) (shear i z) = u + (s + lin u z) • e := by
        rw [act_shear, lin_add_smul, show lin e z = z i from lin_single i z, hz, Int.cast_zero,
          mul_zero, add_zero, add_smul, add_assoc]
      have h6 := h (u + s • e) (shear i z) (shear_det i z hz) hs1 (by rw [h5]; exact hs2)
      rw [h5] at h6
      exact h6)
    have hadd : ∀ s : ℝ, u + s • e + t • e = u + (s + t) • e := by
      intro s
      rw [add_smul, add_assoc]
    rcases h3 with h3 | h3
    · filter_upwards [h3, ae_shift volume t h3] with s hs1 hs2
      rintro (⟨-, h4⟩ | ⟨-, h4⟩)
      · exact h4 hs1
      · refine h4 ?_
        change u + s • e + t • e ∈ S
        rw [hadd]
        exact hs2
    · filter_upwards [h3, ae_shift volume t h3] with s hs1 hs2
      rintro (⟨h4, -⟩ | ⟨h4, -⟩)
      · refine hs2 ?_
        change u + s • e + t • e ∈ S at h4
        rw [hadd] at h4
        exact h4
      · exact hs1 h4)
  filter_upwards [h1] with u hu
  constructor
  · intro h2
    by_contra h3
    exact hu (Or.inl ⟨h2, h3⟩)
  · intro h2
    by_contra h3
    exact hu (Or.inr ⟨h2, h3⟩)

theorem translate_all (S : Set (Fin 3 → ℝ)) (hS : MeasurableSet S)
    (h : ∀ u (g : Matrix (Fin 3) (Fin 3) ℤ), g.det = 1 → u 0 ≠ 0 → act u g 0 ≠ 0 →
      (act u g ∈ S ↔ u ∈ S)) : (∀ᵐ u : Fin 3 → ℝ, u ∈ S) ∨ ∀ᵐ u : Fin 3 → ℝ, u ∉ S := by
  have h1 : ∀ t : Fin 3 → ℝ, ∀ᵐ u : Fin 3 → ℝ, (u + t ∈ S ↔ u ∈ S) := by
    intro t
    have h2 := translate_one S hS h 0 (t 0)
    have h3 := ae_shift volume (t 0 • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ))
      (translate_one S hS h 1 (t 1))
    have h4 := ae_shift volume (t 0 • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) +
      t 1 • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ)) (translate_one S hS h 2 (t 2))
    filter_upwards [h2, h3, h4] with u a1 a2 a3
    have h5 : u + t = u + (t 0 • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) +
        t 1 • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ)) + t 2 • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) := by
      funext j
      fin_cases j <;> simp
    rw [h5, a3, ← add_assoc, a2, a1]
  let A : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := (fun p => p.1 + p.2) ⁻¹' S
  let B : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := Prod.fst ⁻¹' S
  have hA : MeasurableSet A := (measurable_fst.add measurable_snd) hS
  have hB : MeasurableSet B := measurable_fst hS
  have hAB : MeasurableSet ((A \ B) ∪ (B \ A)) := (hA.diff hB).union (hB.diff hA)
  have h2 : (volume : Measure (Fin 3 → ℝ)).prod (volume : Measure (Fin 3 → ℝ))
      ((A \ B) ∪ (B \ A)) = 0 := by
    rw [Measure.prod_apply_symm hAB]
    have h3 : ∀ t : Fin 3 → ℝ, volume ((fun u : Fin 3 → ℝ => (u, t)) ⁻¹' ((A \ B) ∪ (B \ A))) = 0 := by
      intro t
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h1 t] with u hu
      rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
      · exact a2 (hu.mp a1)
      · exact a2 (hu.mpr a1)
    simp only [h3, lintegral_zero]
  rw [Measure.measure_prod_null hAB] at h2
  obtain ⟨u, hu⟩ := h2.exists
  have h3 : ∀ᵐ t : Fin 3 → ℝ, (u, t) ∉ (A \ B) ∪ (B \ A) := measure_eq_zero_iff_ae_notMem.mp hu
  have h4 := ae_shift volume (-u) h3
  by_cases huS : u ∈ S
  · left
    filter_upwards [h4] with t ht
    by_contra h5
    refine ht (Or.inr ⟨huS, fun h6 => h5 ?_⟩)
    have h7 : u + (t + -u) ∈ S := h6
    rwa [add_comm t, add_neg_cancel_left] at h7
  · right
    filter_upwards [h4] with t ht h5
    refine ht (Or.inl ⟨?_, huS⟩)
    change u + (t + -u) ∈ S
    rwa [add_comm t, add_neg_cancel_left]

/-- A matrix of determinant one with the last row `u`. -/
noncomputable def sec (u : Fin 3 → ℝ) : G := ![![0, 1 / u 0, 0], ![0, 0, 1], u]

theorem sec_dt (u : Fin 3 → ℝ) (hu : u 0 ≠ 0) : dt (sec u) = 1 := by
  rw [dt_eq]
  simp [sec, hu]

theorem sec_measurable : Measurable sec := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  fin_cases i
  · fin_cases j
    · exact measurable_const
    · exact measurable_const.div (measurable_pi_apply 0)
    · exact measurable_const
  · fin_cases j
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
  · exact measurable_pi_apply j

/-- Matrices of determinant one with the same last row. -/
theorem same_row (g k : G) (hg : dt g = 1) (hk : dt k = 1) (h : g 2 = k 2) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ), A.det = 1 ∧ k = lm (aff A b) g := by
  have hunit : IsUnit (Matrix.of g).det := by
    rw [show (Matrix.of g).det = 1 from hg]
    exact isUnit_one
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of k * (Matrix.of g)⁻¹
  have hMg : M * Matrix.of g = Matrix.of k := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  have hMd : M.det = 1 := by
    have h1 := congrArg Matrix.det hMg
    rw [Matrix.det_mul, show (Matrix.of g).det = 1 from hg, show (Matrix.of k).det = 1 from hk,
      mul_one] at h1
    exact h1
  have hM2 : ∀ j, M 2 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 j := by
    intro j
    rw [← Matrix.mul_nonsing_inv _ hunit]
    simp only [M, Matrix.mul_apply, Matrix.of_apply, h]
  have a0 : M 2 0 = 0 := by rw [hM2]; simp
  have a1 : M 2 1 = 0 := by rw [hM2]; simp
  have a2 : M 2 2 = 1 := by rw [hM2]; simp
  refine ⟨!![M 0 0, M 0 1; M 1 0, M 1 1], ![M 0 2, M 1 2], ?_, ?_⟩
  · rw [Matrix.det_fin_three, a0, a1, a2] at hMd
    rw [Matrix.det_fin_two_of]
    linarith
  · have h3 : aff !![M 0 0, M 0 1; M 1 0, M 1 1] ![M 0 2, M 1 2] = M := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [aff, a0, a1, a2]
    rw [h3]
    funext i j
    have h4 := congrFun (congrFun hMg i) j
    rw [Matrix.mul_apply] at h4
    exact h4.symm

theorem null_of_last (B : Set G) (hB : MeasurableSet B)
    (h : ∀ g : G, ∀ᵐ v : Fin 3 → ℝ, g + (Pi.single 2 v : G) ∉ B) : ∀ᵐ g : G, g ∉ B := by
  let ν : Measure (Fin 3 → ℝ) := volume.restrict (Icc 0 1)
  have hν : ν univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc_pi]
    simp
  have hf : Measurable fun p : G × (Fin 3 → ℝ) => p.1 + (Pi.single 2 p.2 : G) :=
    (continuous_fst.add ((continuous_single (A := fun _ : Fin 3 => Fin 3 → ℝ) 2).comp
      continuous_snd)).measurable
  let A : Set (G × (Fin 3 → ℝ)) := (fun p : G × (Fin 3 → ℝ) => p.1 + (Pi.single 2 p.2 : G)) ⁻¹' B
  have hA : MeasurableSet A := hf hB
  have h1 : (volume : Measure G).prod ν A = 0 := by
    rw [Measure.measure_prod_null hA]
    refine Filter.Eventually.of_forall fun g => ?_
    have h2 : ∀ᵐ v ∂ν, g + (Pi.single 2 v : G) ∉ B := ae_restrict_of_ae (h g)
    exact measure_eq_zero_iff_ae_notMem.mpr h2
  rw [Measure.prod_apply_symm hA] at h1
  have h3 : ∀ v : Fin 3 → ℝ, volume ((fun g : G => (g, v)) ⁻¹' A) = volume B := by
    intro v
    exact measure_preimage_add_right volume (Pi.single 2 v : G) B
  simp only [h3] at h1
  rw [lintegral_const, hν, mul_one] at h1
  exact measure_eq_zero_iff_ae_notMem.mp h1

/-- The cube root. -/
noncomputable def cbrt (x : ℝ) : ℝ := x ^ (((3 : ℕ) : ℝ)⁻¹)

theorem cbrt_pow (x : ℝ) (hx : 0 < x) : cbrt x ^ 3 = x :=
  Real.rpow_inv_natCast_pow hx.le (by norm_num)

theorem cbrt_pos (x : ℝ) (hx : 0 < x) : 0 < cbrt x := Real.rpow_pos_of_pos hx _

theorem dt_smul_last (a b u : Fin 3 → ℝ) (c : ℝ) :
    dt ![a, b, c • u] = c * dt ![a, b, u] := by
  rw [dt_eq, dt_eq]
  simp
  ring

theorem transfer (N : Set (Fin 3 → ℝ)) (hN : volume N = 0) :
    ∀ᵐ g : G, 0 < dt g → (cbrt (dt g))⁻¹ • g 2 ∉ N := by
  let N' := toMeasurable volume N
  have hN' : volume N' = 0 := by rw [measure_toMeasurable, hN]
  let B : Set G := {g | 0 < dt g} ∩ (fun g => (cbrt (dt g))⁻¹ • g 2) ⁻¹' N'
  have hcm : Measurable fun g : G => (cbrt (dt g))⁻¹ • g 2 := by
    have h1 : Measurable fun g : G => (cbrt (dt g))⁻¹ := (dt_measurable.pow_const _).inv
    exact h1.smul (measurable_pi_apply 2)
  have hB : MeasurableSet B := (measurableSet_lt measurable_const dt_measurable).inter
    (hcm (measurableSet_toMeasurable _ _))
  have h1 := null_of_last B hB (by
    intro g
    let l : (Fin 3 → ℝ) → ℝ := fun u => dt ![g 0, g 1, u]
    have hl : Differentiable ℝ l := by
      have h2 : l = fun u => dt ![g 0, g 1, u] := rfl
      simp only [dt_eq] at h2
      rw [h2]
      simp
      fun_prop
    have h3 : volume ((fun u => √(l u) • u) '' (N' ∩ {u | 0 < l u})) = 0 := by
      refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
        (measure_mono_null inter_subset_left hN')
      exact (hl.differentiableOn.sqrt fun u hu => (show 0 < l u from hu.2).ne').smul
        differentiableOn_id
    have h4 : ∀ᵐ u : Fin 3 → ℝ, 0 < l u → (cbrt (l u))⁻¹ • u ∉ N' := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h3] with u hu hlu hmem
      refine hu ⟨(cbrt (l u))⁻¹ • u, ⟨hmem, ?_⟩, ?_⟩
      · change 0 < dt ![g 0, g 1, (cbrt (l u))⁻¹ • u]
        rw [dt_smul_last]
        exact mul_pos (inv_pos.mpr (cbrt_pos _ hlu)) hlu
      · have hq := cbrt_pos _ hlu
        have h5 : l ((cbrt (l u))⁻¹ • u) = cbrt (l u) ^ 2 := by
          change dt ![g 0, g 1, (cbrt (l u))⁻¹ • u] = _
          rw [dt_smul_last]
          change (cbrt (l u))⁻¹ * l u = _
          rw [inv_mul_eq_iff_eq_mul₀ hq.ne', ← pow_succ', cbrt_pow _ hlu]
        change √(l ((cbrt (l u))⁻¹ • u)) • ((cbrt (l u))⁻¹ • u) = u
        rw [h5, Real.sqrt_sq hq.le, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
    filter_upwards [ae_shift volume (g 2) h4] with v hv
    have h5 : g + (Pi.single 2 v : G) = ![g 0, g 1, v + g 2] := by
      funext i
      fin_cases i
      · simp
      · simp
      · simp [add_comm]
    rintro ⟨h6, h7⟩
    rw [h5] at h6
    rw [h5] at h7
    exact hv h6 h7)
  filter_upwards [h1] with g hg hD hmem
  exact hg ⟨hD, subset_toMeasurable _ _ hmem⟩

theorem dt_smul (g : G) (c : ℝ) : dt (c • g) = c ^ 3 * dt g := by
  rw [dt_eq (c • g), dt_eq g]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem ergo (E : Set G) (hE : MeasurableSet E)
    (h1 : ∀ g (h : Matrix (Fin 3) (Fin 3) ℤ), h.det = 1 → (rm g h ∈ E ↔ g ∈ E))
    (h2 : ∀ g (c : ℝ), 0 < c → (c • g ∈ E ↔ g ∈ E))
    (h3 : ∀ g (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ), A.det = 1 →
      (lm (aff A b) g ∈ E ↔ g ∈ E)) :
    volume.restrict {g | 0 < dt g} E = 0 ∨ volume.restrict {g | 0 < dt g} Eᶜ = 0 := by
  have hrow : ∀ g k : G, dt g = 1 → dt k = 1 → g 2 = k 2 → (k ∈ E ↔ g ∈ E) := by
    intro g k hg hk h
    obtain ⟨A, b, hA, rfl⟩ := same_row g k hg hk h
    exact h3 g A b hA
  let S : Set (Fin 3 → ℝ) := {u | u 0 ≠ 0} ∩ sec ⁻¹' E
  have hp0 : Measurable fun u : Fin 3 → ℝ => u 0 := measurable_pi_apply 0
  have hS0 : MeasurableSet {u : Fin 3 → ℝ | u 0 ≠ 0} := hp0 (measurableSet_singleton (0 : ℝ)).compl
  have hS : MeasurableSet S := hS0.inter (sec_measurable hE)
  have hmem : ∀ u : Fin 3 → ℝ, u 0 ≠ 0 → (u ∈ S ↔ sec u ∈ E) := fun u hu =>
    ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
  have hconst := translate_all S hS (by
    intro u h hh hu0 hw0
    rw [hmem _ hu0, hmem _ hw0, ← h1 (sec u) h hh]
    refine hrow _ _ ?_ (sec_dt _ hw0) rfl
    rw [dt_rm, hh, sec_dt _ hu0, Int.cast_one, mul_one])
  have hne : ∀ᵐ g : G, g 2 0 ≠ 0 := by
    refine ae_last (P := fun u => u 0 ≠ 0) ?_
    filter_upwards [ae_lin] with u hu
    have h4 := hu (Pi.single 0 1) (by
      intro h5
      have h6 := congrFun h5 0
      simp at h6)
    have h5 : lin u (Pi.single 0 1) = u 0 := by simp [lin, Pi.single_apply]
    rwa [h5] at h4
  have hkey : ∀ g : G, 0 < dt g → g 2 0 ≠ 0 → (g ∈ E ↔ (cbrt (dt g))⁻¹ • g 2 ∈ S) := by
    intro g hD hg0
    have hq := inv_pos.mpr (cbrt_pos _ hD)
    have h4 : ((cbrt (dt g))⁻¹ • g 2) 0 ≠ 0 := mul_ne_zero hq.ne' hg0
    have h5 : dt ((cbrt (dt g))⁻¹ • g) = 1 := by
      rw [dt_smul, inv_pow, cbrt_pow _ hD, inv_mul_cancel₀ hD.ne']
    rw [hmem _ h4, ← h2 g _ hq]
    exact hrow _ _ (sec_dt _ h4) h5 rfl
  have hpos : MeasurableSet {g : G | 0 < dt g} := measurableSet_lt measurable_const dt_measurable
  rcases hconst with h4 | h4
  · right
    have h5 : volume Sᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h4] with u hu h6 using h6 hu
    rw [measure_eq_zero_iff_ae_notMem, ae_restrict_iff' hpos]
    filter_upwards [transfer _ h5, hne] with g hg hg0 hD h6
    exact h6 ((hkey g hD hg0).mpr (not_notMem.mp (hg hD)))
  · left
    have h5 : volume S = 0 := measure_eq_zero_iff_ae_notMem.mpr h4
    rw [measure_eq_zero_iff_ae_notMem, ae_restrict_iff' hpos]
    filter_upwards [transfer _ h5, hne] with g hg hg0 hD h6
    exact hg hD ((hkey g hD hg0).mp h6)

/-! ### Part E: point processes -/

theorem count_measurable (B : Set (Point 2)) (hB : MeasurableSet B) :
    Measurable (Configuration.count (d := 2) B) := by
  refine Measurable.mono (comap_measurable (Configuration.count (d := 2) B)) ?_ le_rfl
  exact le_iSup (fun B : {B : Set (Point 2) // MeasurableSet B} =>
    MeasurableSpace.comap (Configuration.count (d := 2) B.val) inferInstance) ⟨B, hB⟩

theorem count_zero_iff (B : Set (Point 2)) (S : Configuration 2) :
    S.count B = 0 ↔ S.points ∩ B = ∅ := by
  unfold Configuration.count
  rw [ENat.toENNReal_eq_zero, Set.encard_eq_zero]

/-- The event that there is no point in `B`. -/
def Zer (B : Set (Point 2)) : Set (Configuration 2) := Configuration.count (d := 2) B ⁻¹' {0}

theorem mem_zer (B : Set (Point 2)) (S : Configuration 2) : S ∈ Zer B ↔ S.points ∩ B = ∅ :=
  count_zero_iff B S

theorem zer_measurable (B : Set (Point 2)) (hB : MeasurableSet B) : MeasurableSet (Zer B) :=
  count_measurable B hB (measurableSet_singleton 0)

theorem zer_union (B C : Set (Point 2)) : Zer (B ∪ C) = Zer B ∩ Zer C := by
  ext S
  rw [mem_inter_iff, mem_zer, mem_zer, mem_zer, inter_union_distrib_left, union_empty_iff]

theorem not_poisson (μ : Measure (Configuration 2)) [IsProbabilityMeasure μ]
    (h1 : ∀ᵐ S ∂μ, Tri S.points) (h2 : ∀ᵐ S ∂μ, S.points.Nonempty) : ¬ PoissonLaw μ := by
  rintro ⟨η, hη, hind⟩
  have hη0 : η ≠ 0 := by
    intro h0
    have h3 := hη univ MeasurableSet.univ
    rw [h0, ENNReal.coe_zero, zero_mul,
      lintegral_eq_zero_iff (count_measurable univ MeasurableSet.univ)] at h3
    obtain ⟨S, hS1, hS2⟩ := (h3.and h2).exists
    have h4 := (count_zero_iff univ S).mp hS1
    rw [inter_univ] at h4
    exact hS2.ne_empty h4
  have hlt : ∀ B : Set (Point 2), MeasurableSet B → volume B ≠ 0 → μ.real (Zer B) < 1 := by
    intro B hB hv
    refine lt_of_le_of_ne measureReal_le_one ?_
    intro h3
    have h4 : μ (Zer B)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (zer_measurable B hB)]
      have h5 := ENNReal.ofReal_toReal (measure_ne_top μ (Zer B))
      have h6 : (μ (Zer B)).toReal = 1 := h3
      rw [← h5, h6, ENNReal.ofReal_one]
    have h5 : ∫⁻ S, S.count B ∂μ = 0 := by
      rw [lintegral_eq_zero_iff (count_measurable B hB)]
      exact h4
    rw [hη B hB] at h5
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact hη0 (ENNReal.coe_eq_zero.mp h6)
    · exact hv h6
  have hmul : ∀ B C : Set (Point 2), MeasurableSet B → MeasurableSet C → Disjoint B C →
      μ.real (Zer B ∩ Zer C) = μ.real (Zer B) * μ.real (Zer C) := by
    intro B C hB hC hd
    have h3 := (hind B C hB hC hd).measure_inter_preimage_eq_mul {0} {0}
      (measurableSet_singleton 0) (measurableSet_singleton 0)
    have h4 : μ (Zer B ∩ Zer C) = μ (Zer B) * μ (Zer C) := h3
    unfold Measure.real
    rw [h4, ENNReal.toReal_mul]
  let b : Point 2 → Set (Point 2) := fun c => Metric.closedBall c (1 / 20)
  have hb : ∀ c, MeasurableSet (b c) := fun c => Metric.isClosed_closedBall.measurableSet
  have hbv : ∀ c, volume (b c) ≠ 0 := fun c =>
    (Metric.measure_closedBall_pos volume c (by norm_num)).ne'
  have hmem : ∀ c p : Point 2, p ∈ b c → |p 0 - c 0| ≤ 1 / 20 ∧ |p 1 - c 1| ≤ 1 / 20 := by
    intro c p hp
    have h3 := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 20)).mp (Metric.mem_closedBall.mp hp)
    exact ⟨h3 0, h3 1⟩
  let u : Point 2 := ![0, 0]
  let v : Point 2 := ![1 / 2, 0]
  let w : Point 2 := ![0, 1 / 2]
  have hu : ∀ p ∈ b u, |p 0| ≤ 1 / 20 ∧ |p 1| ≤ 1 / 20 := by
    intro p hp
    simpa [u] using hmem u p hp
  have hv : ∀ p ∈ b v, |p 0 - 1 / 2| ≤ 1 / 20 ∧ |p 1| ≤ 1 / 20 := by
    intro p hp
    simpa [v] using hmem v p hp
  have hw : ∀ p ∈ b w, |p 0| ≤ 1 / 20 ∧ |p 1 - 1 / 2| ≤ 1 / 20 := by
    intro p hp
    simpa [w] using hmem w p hp
  have duv : Disjoint (b u) (b v) := by
    rw [Set.disjoint_left]
    intro p hp hq
    have h3 := abs_le.mp (hu p hp).1
    have h4 := abs_le.mp (hv p hq).1
    linarith [h3.1, h3.2, h4.1, h4.2]
  have duw : Disjoint (b u) (b w) := by
    rw [Set.disjoint_left]
    intro p hp hq
    have h3 := abs_le.mp (hu p hp).2
    have h4 := abs_le.mp (hw p hq).2
    linarith [h3.1, h3.2, h4.1, h4.2]
  have dvw : Disjoint (b v) (b w) := by
    rw [Set.disjoint_left]
    intro p hp hq
    have h3 := abs_le.mp (hv p hp).2
    have h4 := abs_le.mp (hw p hq).2
    linarith [h3.1, h3.2, h4.1, h4.2]
  have mu := zer_measurable _ (hb u)
  have mv := zer_measurable _ (hb v)
  have mw := zer_measurable _ (hb w)
  have e1 := hmul _ _ (hb u) (hb v) duv
  have e2 := hmul _ _ (hb u) (hb w) duw
  have e3 := hmul _ _ (hb v) (hb w) dvw
  have e4 := hmul _ _ ((hb u).union (hb v)) (hb w) (Set.disjoint_union_left.mpr ⟨duw, dvw⟩)
  rw [zer_union, e1] at e4
  have full : μ.real ((Zer (b u) ∪ Zer (b v)) ∪ Zer (b w)) = 1 := by
    have h3 : μ ((Zer (b u) ∪ Zer (b v)) ∪ Zer (b w)) = 1 := by
      rw [← prob_compl_eq_zero_iff ((mu.union mv).union mw)]
      have h4 : ∀ᵐ S ∂μ, S ∈ (Zer (b u) ∪ Zer (b v)) ∪ Zer (b w) := by
        filter_upwards [h1] with S hS
        by_contra hcon
        simp only [mem_union, not_or, mem_zer] at hcon
        obtain ⟨⟨n1, n2⟩, n3⟩ := hcon
        obtain ⟨p, hp1, hp2⟩ := nonempty_iff_ne_empty.mpr n1
        obtain ⟨q, hq1, hq2⟩ := nonempty_iff_ne_empty.mpr n2
        obtain ⟨r, hr1, hr2⟩ := nonempty_iff_ne_empty.mpr n3
        refine hS p hp1 q hq1 r hr1 ?_
        obtain ⟨a1, a2⟩ := hu p hp2
        obtain ⟨a3, a4⟩ := hv q hq2
        obtain ⟨a5, a6⟩ := hw r hr2
        rw [abs_le] at a1 a2 a3 a4 a5 a6
        have b1 : 2 / 5 ≤ q 0 - p 0 := by linarith [a3.1, a1.2]
        have b2 : q 0 - p 0 ≤ 3 / 5 := by linarith [a3.2, a1.1]
        have b3 : 2 / 5 ≤ r 1 - p 1 := by linarith [a6.1, a2.2]
        have b4 : r 1 - p 1 ≤ 3 / 5 := by linarith [a6.2, a2.1]
        have b5 : |(q 1 - p 1) * (r 0 - p 0)| ≤ 1 / 10 * (1 / 10) := by
          rw [abs_mul]
          refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num)
          · rw [abs_le]
            constructor <;> linarith [a4.1, a4.2, a2.1, a2.2]
          · rw [abs_le]
            constructor <;> linarith [a5.1, a5.2, a1.1, a1.2]
        rw [abs_le] at b5
        have b6 : 2 / 5 * (2 / 5) ≤ (q 0 - p 0) * (r 1 - p 1) :=
          mul_le_mul b1 b3 (by norm_num) (by linarith)
        have b7 : (q 0 - p 0) * (r 1 - p 1) ≤ 3 / 5 * (3 / 5) :=
          mul_le_mul b2 b4 (by linarith) (by norm_num)
        constructor <;> linarith [b5.1, b5.2]
      exact h4
    unfold Measure.real
    rw [h3, ENNReal.toReal_one]
  have s1 := measureReal_union_add_inter (μ := μ) (s := Zer (b u)) mv
  have s2 := measureReal_union_add_inter (μ := μ) (s := Zer (b u) ∪ Zer (b v)) mw
  rw [union_inter_distrib_right] at s2
  have s3 := measureReal_union_add_inter (μ := μ) (s := Zer (b u) ∩ Zer (b w)) (mv.inter mw)
  have s4 : Zer (b u) ∩ Zer (b w) ∩ (Zer (b v) ∩ Zer (b w)) =
      Zer (b u) ∩ Zer (b v) ∩ Zer (b w) := by
    ext S
    simp only [mem_inter_iff]
    tauto
  rw [s4, e4, e2, e3] at s3
  rw [e1] at s1
  rw [full] at s2
  have t1 := hlt _ (hb u) (hbv u)
  have t2 := hlt _ (hb v) (hbv v)
  have t3 := hlt _ (hb w) (hbv w)
  have t4 := mul_pos (mul_pos (sub_pos.mpr t1) (sub_pos.mpr t2)) (sub_pos.mpr t3)
  nlinarith [t4, s1, s2, s3]

/-- Configurations that meet a compact set of tuples. -/
theorem meets_measurable {r : ℕ} (K : Set (Fin r → Point 2)) (hK : IsCompact K) :
    ∃ E : Set (Fin r → Configuration 2), MeasurableSet E ∧
      ∀ S : Fin r → Configuration 2, (∀ i, (S i).locallyFinite) →
        (S ∈ E ↔ ∃ p ∈ K, ∀ i, p i ∈ (S i).points) := by
  let q : ℕ → Fin r → Point 2 := TopologicalSpace.denseSeq (Fin r → Point 2)
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => Nat.one_div_pos_of_nat
  let E : Set (Fin r → Configuration 2) := ⋂ k : ℕ, ⋃ n : ℕ, ⋃ _ : ∃ p ∈ K, dist p (q n) < ε k,
    ⋂ i : Fin r, {S | S i ∈ (Zer (Metric.ball (q n i) (ε k)))ᶜ}
  refine ⟨E, ?_, fun S hS => ⟨fun h => ?_, ?_⟩⟩
  · refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun i => ?_
    exact (measurable_pi_apply i) (zer_measurable _ Metric.isOpen_ball.measurableSet).compl
  · by_contra hcon
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    let Y : Set (Fin r → Point 2) :=
      {y | ∀ i, y i ∈ (S i).points ∩ Metric.closedBall (0 : Point 2) (R + 2)}
    have hY : Y.Finite := Set.Finite.pi' fun i => hS i _ (isCompact_closedBall 0 (R + 2))
    have hd : Disjoint Y K := by
      rw [Set.disjoint_left]
      intro y hy hyK
      exact hcon ⟨y, hyK, fun i => (hy i).1⟩
    obtain ⟨δ, hδ, hδ2⟩ := Metric.exists_pos_forall_lt_edist hY.isCompact hK.isClosed hd
    have hδ' : (0 : ℝ) < δ := hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hδ')
    have h1 := mem_iInter.mp h k
    obtain ⟨n, hn⟩ := mem_iUnion.mp h1
    obtain ⟨⟨p, hp, hpq⟩, hn2⟩ := mem_iUnion.mp hn
    have hn3 : ∀ i, ∃ x, x ∈ (S i).points ∧ x ∈ Metric.ball (q n i) (ε k) := by
      intro i
      have h3 : S i ∈ (Zer (Metric.ball (q n i) (ε k)))ᶜ := mem_iInter.mp hn2 i
      rw [mem_compl_iff, mem_zer] at h3
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr h3
      exact ⟨x, hx.1, hx.2⟩
    choose y hy1 hy2 using hn3
    have hε1 : ε k ≤ 1 := by
      have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact (div_le_one (by linarith)).mpr (by linarith)
    have hyq : dist y (q n) < ε k := (dist_pi_lt_iff (hε k)).mpr fun i => Metric.mem_ball.mp (hy2 i)
    have hyp : dist y p < 2 * ε k := by
      have h4 := dist_triangle y (q n) p
      rw [dist_comm (q n) p] at h4
      linarith
    have hyY : y ∈ Y := by
      intro i
      refine ⟨hy1 i, ?_⟩
      have h4 := Metric.mem_closedBall.mp (hR hp)
      have h5 := dist_triangle y p 0
      have h6 : dist (y i) 0 ≤ dist y 0 := dist_le_pi_dist y 0 i
      rw [Metric.mem_closedBall]
      linarith
    have h7 := hδ2 y hyY p hp
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ'.le] at h7
    have h8 : ε k < δ / 2 := hk
    linarith
  · rintro ⟨p, hp, hpS⟩
    refine mem_iInter.mpr fun k => ?_
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (Fin r → Point 2)).exists_dist_lt p (hε k)
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨p, hp, hn⟩, mem_iInter.mpr fun i => ?_⟩⟩
    change S i ∈ (Zer (Metric.ball (q n i) (ε k)))ᶜ
    rw [mem_compl_iff, mem_zer]
    intro h3
    have h4 : p i ∈ (S i).points ∩ Metric.ball (q n i) (ε k) :=
      ⟨hpS i, Metric.mem_ball.mpr ((dist_le_pi_dist p (q n) i).trans_lt hn)⟩
    rw [h3] at h4
    exact h4

theorem avoid_map {r : ℕ} (m : Measure G) (K : Set (Fin r → Point 2)) (hK : IsCompact K)
    (h : ∀ᵐ g ∂m, ¬ ∃ p ∈ K, ∀ i, p i ∈ (Lam g).points) :
    ∀ᵐ S ∂(m.map Lam), S.locallyFinite → ¬ ∃ p ∈ K, ∀ i, p i ∈ S.points := by
  obtain ⟨E, hE, hE2⟩ := meets_measurable K hK
  have hF : MeasurableSet ((fun (S : Configuration 2) (_ : Fin r) => S) ⁻¹' E) :=
    (measurable_pi_lambda _ fun _ => measurable_id) hE
  have h0 : m.map Lam ((fun (S : Configuration 2) (_ : Fin r) => S) ⁻¹' E) = 0 := by
    rw [Measure.map_apply lam_measurable hF, measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with g hg hgE
    exact hg ((hE2 _ fun _ => lam_locfin g).mp hgE)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with S hS hlf hp
  exact hS ((hE2 _ fun _ => hlf).mpr hp)

theorem qind_map (m : Measure G) (h : ∀ᵐ g ∂m, QInd (Lam g).points) :
    ∀ᵐ S ∂(m.map Lam), S.locallyFinite → QInd S.points := by
  let K : (r : ℕ) → (Fin r → ℤ) → ℕ → Set (Fin r → Point 2) := fun r c n =>
    Metric.closedBall 0 (n : ℝ) ∩ ({p | (∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (p i) (p j))} ∩
      {p | ∑ i, (c i : ℝ) • p i = 0})
  have hK : ∀ r c n, IsCompact (K r c n) := by
    intro r c n
    refine (isCompact_closedBall _ _).inter_right ?_
    refine IsClosed.inter ?_ ?_
    · simp only [setOf_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
    · exact isClosed_eq (continuous_finset_sum _ fun i _ =>
        (continuous_apply i).const_smul (c i : ℝ)) continuous_const
  have key : ∀ (r : ℕ) (c : Fin r → ℤ) (n : ℕ), ∀ᵐ S ∂(m.map Lam), c ≠ 0 → ∑ i, c i = 0 →
      S.locallyFinite → ¬ ∃ p ∈ K r c n, ∀ i, p i ∈ S.points := by
    intro r c n
    by_cases hc : c ≠ 0 ∧ ∑ i, c i = 0
    · have h1 := avoid_map m (K r c n) (hK r c n) (by
        filter_upwards [h] with g hg
        rintro ⟨p, ⟨-, hp1, hp2⟩, hp3⟩
        refine hc.1 (hg r p c ?_ hp3 hc.2 hp2)
        intro i j hij
        by_contra hne
        have h2 := hp1 i j hne
        rw [hij, dist_self] at h2
        have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
        linarith)
      filter_upwards [h1] with S hS _ _ using hS
    · exact Filter.Eventually.of_forall fun S h1 h2 => absurd ⟨h1, h2⟩ hc
  have key2 : ∀ᵐ S ∂(m.map Lam), ∀ (r : ℕ) (c : Fin r → ℤ) (n : ℕ), c ≠ 0 → ∑ i, c i = 0 →
      S.locallyFinite → ¬ ∃ p ∈ K r c n, ∀ i, p i ∈ S.points :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun c => ae_all_iff.mpr fun n => key r c n
  filter_upwards [key2] with S hS hlf r p c hinj hp hc hpc
  by_contra hc0
  have hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ dist (p i) (p j) := by
    have h1 : ∀ x : Fin r × Fin r, ∃ δ : ℝ, 0 < δ ∧ (x.1 ≠ x.2 → δ ≤ dist (p x.1) (p x.2)) := by
      intro x
      by_cases hx : x.1 = x.2
      · exact ⟨1, one_pos, fun h => absurd hx h⟩
      · exact ⟨dist (p x.1) (p x.2), dist_pos.mpr fun h => hx (hinj h), fun _ => le_rfl⟩
    choose d hd1 hd2 using h1
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x, δ ∈ Ioc 0 (d x) :=
      Filter.eventually_all.mpr fun x => Ioc_mem_nhdsGT (hd1 x)
    obtain ⟨δ, hδ1, hδ⟩ := (h2.and self_mem_nhdsWithin).exists
    have hδ2 : ∀ x, δ ≤ d x := fun x => (hδ1 x).2
    exact ⟨δ, hδ, fun i j hij => (hδ2 (i, j)).trans (hd2 (i, j) hij)⟩
  obtain ⟨δ, hδ, hδ2⟩ := hpos
  obtain ⟨n1, hn1⟩ := exists_nat_one_div_lt hδ
  obtain ⟨n2, hn2⟩ := exists_nat_ge ‖p‖
  refine hS r c (max n1 n2) hc0 hc hlf ⟨p, ⟨?_, ?_, hpc⟩, hp⟩
  · rw [mem_closedBall_zero_iff]
    exact hn2.trans (by exact_mod_cast le_max_right n1 n2)
  · intro i j hij
    refine le_trans ?_ (hδ2 i j hij)
    refine le_trans ?_ hn1.le
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : (n1 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_left n1 n2
    linarith

/-- Twice the signed area. -/
def area (p : Fin 3 → Point 2) : ℝ :=
  (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)

theorem area_continuous : Continuous area := by
  unfold area
  fun_prop

theorem tri_map (m : Measure G) :
    ∀ᵐ S ∂(m.map Lam), S.locallyFinite → Tri S.points := by
  let K : ℕ → Set (Fin 3 → Point 2) := fun n =>
    Metric.closedBall 0 (n : ℝ) ∩ ({p | 1 / ((n : ℝ) + 1) ≤ area p} ∩
      {p | area p ≤ 1 - 1 / ((n : ℝ) + 1)})
  have hK : ∀ n, IsCompact (K n) := fun n => (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const area_continuous).inter
      (isClosed_le area_continuous continuous_const))
  have hp0 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have key : ∀ᵐ S ∂(m.map Lam), ∀ n : ℕ, S.locallyFinite →
      ¬ ∃ p ∈ K n, ∀ i, p i ∈ S.points := by
    refine ae_all_iff.mpr fun n => avoid_map m (K n) (hK n) (Filter.Eventually.of_forall ?_)
    rintro g ⟨p, ⟨-, hp1, hp2⟩, hp3⟩
    have h1 := hp0 n
    exact lam_tri g _ (hp3 0) _ (hp3 1) _ (hp3 2) ⟨lt_of_lt_of_le h1 hp1, by
      have h3 : area p ≤ 1 - 1 / ((n : ℝ) + 1) := hp2
      have h2 : area p < 1 := by linarith
      exact h2⟩
  filter_upwards [key] with S hS hlf p hp q hq r hr hcon
  let t : Fin 3 → Point 2 := ![p, q, r]
  have h1 : 0 < area t := hcon.1
  have h2 : area t < 1 := hcon.2
  obtain ⟨n1, hn1⟩ := exists_nat_one_div_lt h1
  obtain ⟨n3, hn3⟩ := exists_nat_one_div_lt (sub_pos.mpr h2)
  obtain ⟨n2, hn2⟩ := exists_nat_ge ‖t‖
  let n := max n2 (max n1 n3)
  have a1 : (n1 : ℝ) ≤ n := by exact_mod_cast (le_max_left n1 n3).trans (le_max_right n2 _)
  have a3 : (n3 : ℝ) ≤ n := by exact_mod_cast (le_max_right n1 n3).trans (le_max_right n2 _)
  have a2 : (n2 : ℝ) ≤ n := by exact_mod_cast le_max_left n2 (max n1 n3)
  have b1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n1 : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have b3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n3 : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have c1 : 1 / ((n : ℝ) + 1) ≤ area t := by linarith
  have c3 : area t ≤ 1 - 1 / ((n : ℝ) + 1) := by linarith
  refine hS n hlf ⟨t, ⟨?_, c1, c3⟩, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact hn2.trans a2
  · intro i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr

theorem locfin_map (m : Measure G) : ∀ᵐ S ∂(m.map Lam), S.locallyFinite := by
  have h1 : ∀ᵐ S ∂(m.map Lam), ∀ n : ℕ, S.count (Metric.closedBall (0 : Point 2) n) ≠ ⊤ := by
    refine ae_all_iff.mpr fun n => ?_
    refine (ae_map_iff (p := fun S : Configuration 2 =>
      S.count (Metric.closedBall (0 : Point 2) n) ≠ ⊤) lam_measurable.aemeasurable
      ((count_measurable _ Metric.isClosed_closedBall.measurableSet)
        (measurableSet_singleton (⊤ : ℝ≥0∞)).compl)).mpr ?_
    refine Filter.Eventually.of_forall fun g => ?_
    have h2 := lam_locfin g _ (isCompact_closedBall (0 : Point 2) n)
    unfold Configuration.count
    rw [Ne, ENat.toENNReal_eq_top]
    exact Set.encard_ne_top_iff.mpr h2
  filter_upwards [h1] with S hS K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have h2 := hS n
  unfold Configuration.count at h2
  rw [Ne, ENat.toENNReal_eq_top] at h2
  exact (Set.encard_ne_top_iff.mp h2).subset
    (inter_subset_inter_right _ (hR.trans (Metric.closedBall_subset_closedBall hn)))

theorem nonempty_map (m : Measure G) (h : ∀ᵐ g ∂m, (Lam g).points.Nonempty) :
    ∀ᵐ S ∂(m.map Lam), S.points.Nonempty := by
  have h0 : m.map Lam (Zer univ) = 0 := by
    rw [Measure.map_apply lam_measurable (zer_measurable _ MeasurableSet.univ),
      measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with g hg hgE
    have h1 := (mem_zer univ (Lam g)).mp hgE
    rw [inter_univ] at h1
    exact hg.ne_empty h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with S hS
  rw [mem_zer, inter_univ] at hS
  exact nonempty_iff_ne_empty.mpr hS

theorem aff_measurable (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Point 2) (hA : A.det = 1) :
    Measurable (Configuration.affine (d := 2) A b) := by
  have hinj : Function.Injective fun x : Point 2 => A.mulVec x + b := by
    intro x y hxy
    have h1 : A.mulVec x = A.mulVec y := add_right_cancel hxy
    have h2 := congrArg (A⁻¹).mulVec h1
    have h3 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (by rw [hA]; exact isUnit_one)
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h3, Matrix.one_mulVec,
      Matrix.one_mulVec] at h2
  have hf : Measurable fun x : Point 2 => A.mulVec x + b :=
    ((Continuous.matrix_mulVec continuous_const continuous_id).add continuous_const).measurable
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap _ (⨆ B : {B : Set (Point 2) // MeasurableSet B},
    MeasurableSpace.comap (Configuration.count (d := 2) B.val) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun B => ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  have h1 : Configuration.count (d := 2) B.val ∘ Configuration.affine A b =
      Configuration.count ((fun x : Point 2 => A.mulVec x + b) ⁻¹' B.val) := by
    funext S
    have h2 : (fun x : Point 2 => A.mulVec x + b) '' S.points ∩ B.val =
        (fun x : Point 2 => A.mulVec x + b) ''
          (S.points ∩ (fun x : Point 2 => A.mulVec x + b) ⁻¹' B.val) :=
      (image_inter_preimage _ _ _).symm
    change (((fun x : Point 2 => A.mulVec x + b) '' S.points ∩ B.val).encard).toENNReal = _
    rw [h2, hinj.encard_image]
    rfl
  rw [h1]
  exact count_measurable _ (hf B.property)

/-- The cut-and-project set of the statement. -/
def cps {m : ℕ} (W : Set (Point m)) (L : (Point 2 × Point m) ≃ₗ[ℝ] (Point 2 × Point m))
    (a : Point 2 × Point m) : Set (Point 2) :=
  Prod.fst '' {x : Point 2 × Point m | x.2 ∈ W ∧ ∃ (i : Fin 2 → ℤ) (j : Fin m → ℤ),
    x = L (fun k => (i k : ℝ), fun k => (j k : ℝ)) + a}

theorem cps_finite {m : ℕ} (W : Set (Point m))
    (L : (Point 2 × Point m) ≃ₗ[ℝ] (Point 2 × Point m)) (a : Point 2 × Point m)
    (s : Set (Point 2)) (hs : QInd s) : (s ∩ cps W L a).Finite := by
  by_contra hinf
  obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq (show (s ∩ cps W L a).Infinite from hinf)
    (m + 4)
  let e : Fin (m + 4) ≃ t := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc])).symm
  let p : Fin (m + 4) → Point 2 := fun i => (e i : Point 2)
  have hp : ∀ i, p i ∈ s ∩ cps W L a := fun i => ht (e i).2
  have hinj : Function.Injective p := fun i j hij => e.injective (Subtype.ext hij)
  have hrep : ∀ i, ∃ (x : Fin 2 → ℤ) (y : Fin m → ℤ),
      p i = (L (fun k => (x k : ℝ), fun k => (y k : ℝ)) + a).1 := by
    intro i
    obtain ⟨z, ⟨-, x, y, hz⟩, hz2⟩ := (hp i).2
    exact ⟨x, y, by rw [← hz2, hz]⟩
  choose x y hxy using hrep
  let A : Matrix (Fin 2 ⊕ Fin m ⊕ Unit) (Fin (m + 4)) ℤ := fun k i =>
    Sum.elim (fun k => x i k) (Sum.elim (fun k => y i k) (fun _ => 1)) k
  obtain ⟨c, hc0, hAc, -⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
  have h1 : ∀ k, ∑ i, x i k * c i = 0 := fun k => congrFun hAc (Sum.inl k)
  have h2 : ∀ k, ∑ i, y i k * c i = 0 := fun k => congrFun hAc (Sum.inr (Sum.inl k))
  have h3 : ∑ i, c i = 0 := by
    have h4 : ∑ i, (1 : ℤ) * c i = 0 := congrFun hAc (Sum.inr (Sum.inr ()))
    simpa only [one_mul] using h4
  have h3' : ∑ i, (c i : ℝ) = 0 := by exact_mod_cast h3
  refine hc0 (hs (m + 4) p c hinj (fun i => (hp i).1) h3 ?_)
  have h5 : ∑ i, (c i : ℝ) • (((fun k => (x i k : ℝ)), fun k => (y i k : ℝ)) :
      Point 2 × Point m) = 0 := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      funext k
      rw [Finset.sum_apply]
      have h6 := h1 k
      have h7 : ∑ i, (x i k : ℝ) * (c i : ℝ) = 0 := by exact_mod_cast h6
      exact (Finset.sum_congr rfl fun i _ => mul_comm (c i : ℝ) (x i k : ℝ)).trans h7
    · rw [Prod.snd_sum]
      funext k
      rw [Finset.sum_apply]
      have h6 := h2 k
      have h7 : ∑ i, (y i k : ℝ) * (c i : ℝ) = 0 := by exact_mod_cast h6
      exact (Finset.sum_congr rfl fun i _ => mul_comm (c i : ℝ) (y i k : ℝ)).trans h7
  have h8 : ∑ i, (c i : ℝ) • (L (((fun k => (x i k : ℝ)), fun k => (y i k : ℝ)) :
      Point 2 × Point m) + a) = 0 := by
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, h3', zero_smul, add_zero,
      ← map_smul, ← map_sum]
    rw [h5, map_zero]
  have h9 := congrArg Prod.fst h8
  rw [Prod.fst_sum] at h9
  rw [show (0 : Point 2) = (0 : Point 2 × Point m).1 from rfl, ← h9]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hxy i, Prod.smul_fst]

theorem cps_locfin {m : ℕ} (W : Set (Point m)) (hW : IsCompact W)
    (L : (Point 2 × Point m) ≃ₗ[ℝ] (Point 2 × Point m)) (a : Point 2 × Point m) :
    Configuration.locallyFinite ⟨cps W L a⟩ := by
  intro K hK
  have hcont : Continuous fun z : Point 2 × Point m => L.symm (z - a) :=
    (LinearMap.continuous_of_finiteDimensional L.symm.toLinearMap).comp
      (continuous_id.sub continuous_const)
  obtain ⟨R, hR⟩ := ((hK.prod hW).image hcont).isBounded.subset_closedBall 0
  let N : ℤ := ⌈R⌉
  let F : Set ((Fin 2 → ℤ) × (Fin m → ℤ)) :=
    (Set.Icc (fun _ => -N) fun _ => N) ×ˢ (Set.Icc (fun _ => -N) fun _ => N)
  have hF : F.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine (hF.image fun q => (L (((fun k => (q.1 k : ℝ)), fun k => (q.2 k : ℝ)) :
    Point 2 × Point m) + a).1).subset ?_
  rintro p ⟨⟨z, ⟨hz1, x, y, hz2⟩, rfl⟩, hzK⟩
  have h1 : L.symm (z - a) = (((fun k => (x k : ℝ)), fun k => (y k : ℝ)) : Point 2 × Point m) := by
    rw [hz2, add_sub_cancel_right, LinearEquiv.symm_apply_apply]
  have h2 := hR (Set.mem_image_of_mem (fun z : Point 2 × Point m => L.symm (z - a))
    (Set.mk_mem_prod hzK hz1))
  have h3 : ‖(((fun k => (x k : ℝ)), fun k => (y k : ℝ)) : Point 2 × Point m)‖ ≤ R := by
    have h4 : L.symm (z - a) ∈ Metric.closedBall (0 : Point 2 × Point m) R := h2
    rw [h1, mem_closedBall_zero_iff] at h4
    exact h4
  have hRN : R ≤ (N : ℝ) := Int.le_ceil R
  have key : ∀ n : ℤ, |(n : ℝ)| ≤ R → -N ≤ n ∧ n ≤ N := by
    intro n hn
    have h5 := abs_le.mp (hn.trans hRN)
    exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
  have hx : ∀ k, |(x k : ℝ)| ≤ R := fun k =>
    ((norm_le_pi_norm (fun k => (x k : ℝ)) k).trans (norm_fst_le
      (((fun k => (x k : ℝ)), fun k => (y k : ℝ)) : Point 2 × Point m))).trans h3
  have hy : ∀ k, |(y k : ℝ)| ≤ R := fun k =>
    ((norm_le_pi_norm (fun k => (y k : ℝ)) k).trans (norm_snd_le
      (((fun k => (x k : ℝ)), fun k => (y k : ℝ)) : Point 2 × Point m))).trans h3
  refine ⟨(x, y), ⟨⟨fun k => (key _ (hx k)).1, fun k => (key _ (hx k)).2⟩,
    ⟨fun k => (key _ (hy k)).1, fun k => (key _ (hy k)).2⟩⟩, ?_⟩
  simp only [hz2]

/-- The pairs of equal points in a ball. -/
def diagBall (c : Point 2) (n : ℕ) : Set (Fin 2 → Point 2) :=
  (fun x : Point 2 => fun _ : Fin 2 => x) '' Metric.closedBall c n

theorem diagBall_compact (c : Point 2) (n : ℕ) : IsCompact (diagBall c n) :=
  (isCompact_closedBall c (n : ℝ)).image (continuous_pi fun _ => continuous_id)

theorem no_coupling (μ ν : Measure (Configuration 2)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h1 : ∀ᵐ S ∂μ, S.locallyFinite) (h2 : ∀ᵐ S ∂μ, QInd S.points)
    (h3 : CutProjectLaw ν) : ¬ MeetsInInvariantCoupling μ ν := by
  rintro ⟨γ, hγ, hfst, hsnd, hinv, hmeet⟩
  obtain ⟨m, W, hW, -, hcp⟩ := h3
  have g1 : ∀ᵐ z ∂γ, z.1.locallyFinite :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hfst]; exact h1)
  have g2 : ∀ᵐ z ∂γ, QInd z.1.points :=
    ae_of_ae_map (p := fun S : Configuration 2 => QInd S.points)
      measurable_fst.aemeasurable (by rw [hfst]; exact h2)
  have g3 : ∀ᵐ z ∂γ, ∃ (L : (Point 2 × Point m) ≃ₗ[ℝ] (Point 2 × Point m))
      (a : Point 2 × Point m), z.2.points = cps W L a :=
    ae_of_ae_map (p := fun S : Configuration 2 =>
      ∃ (L : (Point 2 × Point m) ≃ₗ[ℝ] (Point 2 × Point m))
        (a : Point 2 × Point m), S.points = cps W L a)
      measurable_snd.aemeasurable (by rw [hsnd]; exact hcp)
  have g4 : ∀ᵐ z ∂γ, z.2.locallyFinite := by
    filter_upwards [g3] with z hz
    obtain ⟨L, a, hL⟩ := hz
    have h4 := cps_locfin W hW L a
    intro K hK
    rw [hL]
    exact h4 K hK
  have g5 : ∀ᵐ z ∂γ, (z.1.points ∩ z.2.points).Finite := by
    filter_upwards [g2, g3] with z hz1 hz2
    obtain ⟨L, a, hL⟩ := hz2
    rw [hL]
    exact cps_finite W L a _ hz1
  have hJ : ∀ (c : Point 2) (n : ℕ), ∃ J : Set (Configuration 2 × Configuration 2),
      MeasurableSet J ∧ ∀ z : Configuration 2 × Configuration 2, z.1.locallyFinite →
        z.2.locallyFinite → (z ∈ J ↔ ∃ x ∈ Metric.closedBall c (n : ℝ),
          x ∈ z.1.points ∧ x ∈ z.2.points) := by
    intro c n
    obtain ⟨E, hE, hE2⟩ := meets_measurable (diagBall c n) (diagBall_compact c n)
    let T : Configuration 2 × Configuration 2 → Fin 2 → Configuration 2 :=
      fun z i => if i = 0 then z.1 else z.2
    have hT : Measurable T := by
      refine measurable_pi_lambda _ fun i => ?_
      by_cases hi : i = 0
      · simp only [T, hi, if_true]
        exact measurable_fst
      · simp only [T, hi, if_false]
        exact measurable_snd
    have hT0 : ∀ z, T z 0 = z.1 := fun z => if_pos rfl
    have hT1 : ∀ z, T z 1 = z.2 := fun z => if_neg (by decide)
    refine ⟨T ⁻¹' E, hT hE, fun z hz1 hz2 => ?_⟩
    have h4 := hE2 (T z) (by
      intro i
      fin_cases i
      · exact hz1
      · exact hz2)
    rw [mem_preimage, h4]
    constructor
    · rintro ⟨p, ⟨x, hx, rfl⟩, hp⟩
      have h5 := hp 0
      have h6 := hp 1
      rw [hT0] at h5
      rw [hT1] at h6
      exact ⟨x, hx, h5, h6⟩
    · rintro ⟨x, hx, hx1, hx2⟩
      refine ⟨fun _ => x, ⟨x, hx, rfl⟩, fun i => ?_⟩
      fin_cases i
      · exact hx1
      · exact hx2
  choose J hJm hJs using hJ
  have hU : γ (⋃ n : ℕ, J 0 n) ≠ 0 := by
    intro h0
    have h4 : ∀ᵐ z ∂γ, z ∉ ⋃ n : ℕ, J 0 n := measure_eq_zero_iff_ae_notMem.mp h0
    obtain ⟨z, hz1, hz2, hz3, x, hx1, hx2⟩ := (h4.and (g1.and (g4.and hmeet))).exists
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact hz1 (mem_iUnion.mpr ⟨n, (hJs 0 n z hz2 hz3).mpr
      ⟨x, mem_closedBall_zero_iff.mpr hn, hx1, hx2⟩⟩)
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hU
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := Matrix.det_one
  have htr : ∀ c : Point 2, γ (J c n) = γ (J 0 n) := by
    intro c
    have hTm : Measurable fun z : Configuration 2 × Configuration 2 =>
        (z.1.affine 1 c, z.2.affine 1 c) :=
      ((aff_measurable 1 c hone).comp measurable_fst).prodMk
        ((aff_measurable 1 c hone).comp measurable_snd)
    have h4 := hinv 1 c hone
    have g1' : ∀ᵐ z ∂γ, (z.1.affine 1 c).locallyFinite :=
      ae_of_ae_map (p := fun z : Configuration 2 × Configuration 2 => z.1.locallyFinite)
        hTm.aemeasurable (by rw [h4]; exact g1)
    have g4' : ∀ᵐ z ∂γ, (z.2.affine 1 c).locallyFinite :=
      ae_of_ae_map (p := fun z : Configuration 2 × Configuration 2 => z.2.locallyFinite)
        hTm.aemeasurable (by rw [h4]; exact g4)
    have hmemaff : ∀ (S : Configuration 2) (x : Point 2),
        x ∈ (S.affine 1 c).points ↔ x - c ∈ S.points := by
      intro S x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa only [Matrix.one_mulVec, add_sub_cancel_right] using hy
      · intro hx
        exact ⟨x - c, hx, by simp only [Matrix.one_mulVec, sub_add_cancel]⟩
    conv_lhs => rw [← h4]
    rw [Measure.map_apply hTm (hJm c n)]
    refine measure_congr ?_
    filter_upwards [g1, g4, g1', g4'] with z hz1 hz2 hz3 hz4
    refine propext ?_
    change (z.1.affine 1 c, z.2.affine 1 c) ∈ J c n ↔ z ∈ J 0 n
    rw [hJs c n _ hz3 hz4, hJs 0 n z hz1 hz2]
    constructor
    · rintro ⟨x, hx, hx1, hx2⟩
      refine ⟨x - c, ?_, (hmemaff _ _).mp hx1, (hmemaff _ _).mp hx2⟩
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact Metric.mem_closedBall.mp hx
    · rintro ⟨x, hx, hx1, hx2⟩
      refine ⟨x + c, ?_, (hmemaff _ _).mpr ?_, (hmemaff _ _).mpr ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
        exact mem_closedBall_zero_iff.mp hx
      · rwa [add_sub_cancel_right]
      · rwa [add_sub_cancel_right]
  let U : ℕ → Set (Configuration 2 × Configuration 2) :=
    fun N => ⋃ k : ℕ, J (fun _ => ((N + k : ℕ) : ℝ)) n
  have hUanti : Antitone U := by
    intro N N' hNN z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨N' - N + k, ?_⟩
    have h4 : N + (N' - N + k) = N' + k := by omega
    rw [h4]
    exact hk
  have hUm : ∀ N, MeasurableSet (U N) := fun N => MeasurableSet.iUnion fun k => hJm _ _
  have hUle : ∀ N, γ (J 0 n) ≤ γ (U N) := by
    intro N
    rw [← htr (fun _ => ((N + 0 : ℕ) : ℝ))]
    exact measure_mono (subset_iUnion
      (fun k : ℕ => J (fun _ => ((N + k : ℕ) : ℝ)) n) 0)
  have hI : γ (J 0 n) ≤ γ (⋂ N, U N) := by
    rw [hUanti.measure_iInter (fun N => (hUm N).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact le_iInf hUle
  have hI0 : γ (⋂ N, U N) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [g1, g4, g5] with z hz1 hz2 hz3 hz
    obtain ⟨M, hM⟩ := (hz3.image fun x : Point 2 => x 0).bddAbove
    obtain ⟨N, hN⟩ := exists_nat_gt (M + n)
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hz N)
    obtain ⟨x, hx, hx1, hx2⟩ := (hJs _ n z hz1 hz2).mp hk
    have h4 : x 0 ≤ M := hM ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have h5 := (dist_le_pi_dist x (fun _ => ((N + k : ℕ) : ℝ)) 0).trans (Metric.mem_closedBall.mp hx)
    rw [Real.dist_eq] at h5
    have h6 := (abs_le.mp h5).1
    have h7 : ((N + k : ℕ) : ℝ) = (N : ℝ) + k := Nat.cast_add N k
    have h8 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [h7] at h6
    linarith
  rw [hI0] at hI
  exact absurd hI (not_le.mpr hn)

end ProjLat

/-! ### Part F: conclusion -/

open ProjLat MeasureTheory Set OMA.S_arxiv_2605_16921_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_16921_c2.main) := by
  intro H
  obtain ⟨m, hm, hac, hinv⟩ := exists_measure
  have hmeas := lam_measurable
  haveI : IsProbabilityMeasure (m.map Lam) := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hlf := locfin_map m
  have hq : ∀ᵐ S ∂(m.map Lam), QInd S.points := by
    filter_upwards [hlf, qind_map m (hac.ae_le lam_qind)] with S h1 h2 using h2 h1
  have ht : ∀ᵐ S ∂(m.map Lam), Tri S.points := by
    filter_upwards [hlf, tri_map m] with S h1 h2 using h2 h1
  have hne := nonempty_map m (hac.ae_le lam_nonempty)
  have hpre : ∀ (E : Set (Configuration 2)), MeasurableSet E →
      ∀ g (h : Matrix (Fin 3) (Fin 3) ℤ), h.det = 1 → (rm g h ∈ Lam ⁻¹' E ↔ g ∈ Lam ⁻¹' E) := by
    intro E _ g h hh
    simp only [mem_preimage, lam_rm g h hh]
  have haffm : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Point 2), A.det = 1 →
      Measurable (Configuration.affine (d := 2) A b) := aff_measurable
  have hI : Invariant (m.map Lam) := by
    intro A b hA
    ext E hE
    rw [Measure.map_apply (haffm A b hA) hE, Measure.map_apply hmeas (haffm A b hA hE),
      Measure.map_apply hmeas hE]
    have h1 : Lam ⁻¹' (Configuration.affine A b ⁻¹' E) = lm (aff A b) ⁻¹' (Lam ⁻¹' E) := by
      ext g
      simp only [mem_preimage, lam_aff g A b hA]
    rw [h1]
    refine hinv _ ?_ _ (hmeas hE) (hpre E hE)
    have h2 := Matrix.det_fin_two A
    rw [hA] at h2
    simp [aff, Matrix.det_fin_three]
    linarith
  have hE : IsErgodic (m.map Lam) := by
    intro E hE hEi
    have h3 := ergo (Lam ⁻¹' E) (hmeas hE) (hpre E hE)
      (fun g c hc => by simp only [mem_preimage, lam_smul g c hc])
      (fun g A b hA => by
        have h4 := hEi A b hA
        simp only [mem_preimage, lam_aff g A b hA]
        exact Set.ext_iff.mp h4 (Lam g))
    rcases h3 with h3 | h3
    · left
      rw [Measure.map_apply hmeas hE]
      exact hac h3
    · right
      rw [← prob_compl_eq_zero_iff hE, Measure.map_apply hmeas hE.compl]
      exact hac h3
  rcases H 2 le_rfl (m.map Lam) inferInstance hlf hI hE with h | ⟨ν, hν, hcp, -, hc⟩
  · exact not_poisson _ ht hne h
  · exact no_coupling _ ν hlf hq hcp hc
