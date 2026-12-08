import OMAStatements.S_mo_432360
import Mathlib

namespace OMA.mo_432360_proof
open OMA.S_mo_432360

lemma mono_of {g g' : ℝ → ℝ} (hg : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t)
    (hpos : ∀ t, 0 ≤ t → 0 ≤ g' t) : MonotoneOn g (Set.Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hpos t (interior_subset ht))

lemma expInt (T : ℝ) : ∫ t in (0 : ℝ)..T, Real.exp (-t) = 1 - Real.exp (-T) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    exact ((hasDerivAt_neg x).exp.neg).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
  simp only [neg_zero, Real.exp_zero]
  ring

lemma expMul (t : ℝ) : Real.exp (-t) * Real.exp t = 1 := by
  rw [← Real.exp_add]; simp

lemma core (S I R : ℝ → ℝ) (h : SIR S I R) (hS0 : S 0 = 1) (hI0 : I 0 = 1)
    (hR0 : R 0 = 1) (T : ℝ) (hT : 0 ≤ T) :
    1 - Real.exp (-T) ≤ cumulative S I R T ∧ cumulative S I R T ≤ 5 / 2 := by
  have hS1 : ∀ t, 0 ≤ t → S t ≤ 1 := by
    have hm : MonotoneOn (fun t => (1 - S t) * Real.exp t) (Set.Ici 0) := by
      refine mono_of (g' := fun t => S t * I t * Real.exp t) ?_ ?_
      · intro t ht
        exact (((hasDerivAt_const t (1 : ℝ)).sub (h t ht).2.2.2.1).mul
          (Real.hasDerivAt_exp t)).congr_deriv (by simp only [Pi.sub_apply]; ring)
      · intro t ht
        exact mul_nonneg (mul_nonneg (h t ht).1 (h t ht).2.1) (Real.exp_pos t).le
    intro t ht
    have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [hS0, sub_self, zero_mul] at this
    have hp := Real.exp_pos t
    by_contra hc
    push_neg at hc
    nlinarith
  have hI1 : ∀ t, 0 ≤ t → I t ≤ 1 := by
    have hm : MonotoneOn (fun t => -I t) (Set.Ici 0) := by
      refine mono_of (g' := fun t => I t * (3 - S t)) ?_ ?_
      · intro t ht
        exact ((h t ht).2.2.2.2.1.neg).congr_deriv (by ring)
      · intro t ht
        exact mul_nonneg (h t ht).2.1 (by linarith [hS1 t ht])
    intro t ht
    have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [hI0] at this
    linarith
  have hRe : ∀ t, 0 ≤ t → Real.exp (-t) ≤ R t := by
    have hm : MonotoneOn (fun t => R t * Real.exp t) (Set.Ici 0) := by
      refine mono_of (g' := fun t => I t * Real.exp t) ?_ ?_
      · intro t ht
        exact ((h t ht).2.2.2.2.2.mul (Real.hasDerivAt_exp t)).congr_deriv (by ring)
      · intro t ht
        exact mul_nonneg (h t ht).2.1 (Real.exp_pos t).le
    intro t ht
    have h1 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [hR0, Real.exp_zero, mul_one] at h1
    calc Real.exp (-t) = Real.exp (-t) * 1 := by ring
      _ ≤ Real.exp (-t) * (R t * Real.exp t) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = R t * (Real.exp (-t) * Real.exp t) := by ring
      _ = R t := by rw [expMul, mul_one]
  have hIcc : Set.uIcc (0 : ℝ) T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hSc : ContinuousOn S (Set.Icc 0 T) :=
    fun x hx => (h x hx.1).2.2.2.1.continuousAt.continuousWithinAt
  have hIc : ContinuousOn I (Set.Icc 0 T) :=
    fun x hx => (h x hx.1).2.2.2.2.1.continuousAt.continuousWithinAt
  have hRc : ContinuousOn R (Set.Icc 0 T) :=
    fun x hx => (h x hx.1).2.2.2.2.2.continuousAt.continuousWithinAt
  have hFi : IntervalIntegrable (fun t => (S t - 1) ^ 2 + I t ^ 2 + R t)
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [hIcc]
    exact (((hSc.sub continuousOn_const).pow 2).add (hIc.pow 2)).add hRc
  refine ⟨?_, ?_⟩
  · rw [← expInt T]
    unfold cumulative
    refine intervalIntegral.integral_mono_on hT
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _) hFi ?_
    intro x hx
    have := hRe x hx.1
    nlinarith [sq_nonneg (S x - 1), sq_nonneg (I x)]
  · have hV : ∀ x ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun t => -(3 / 2 * I t + (1 - S t) + R t))
          (7 / 2 * I x - 5 / 2 * I x * S x + (1 - S x) + R x) x := by
      intro x hx
      rw [hIcc] at hx
      have hh := h x hx.1
      exact ((((hasDerivAt_const x (3 / 2 : ℝ)).mul hh.2.2.2.2.1).add
        ((hasDerivAt_const x (1 : ℝ)).sub hh.2.2.2.1)).add hh.2.2.2.2.2).neg.congr_deriv
        (by ring)
    have hVi : IntervalIntegrable
        (fun x => 7 / 2 * I x - 5 / 2 * I x * S x + (1 - S x) + R x)
        MeasureTheory.volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rw [hIcc]
      exact (((continuousOn_const.mul hIc).sub ((continuousOn_const.mul hIc).mul hSc)).add
        (continuousOn_const.sub hSc)).add hRc
    have hle := intervalIntegral.integral_mono_on hT hFi hVi (by
      intro x hx
      have a1 := hS1 x hx.1
      have a2 := hI1 x hx.1
      have a3 := (h x hx.1).1
      have a4 := (h x hx.1).2.1
      nlinarith [mul_nonneg a3 (sub_nonneg.mpr a1), mul_nonneg a4 (sub_nonneg.mpr a2),
        mul_nonneg a4 (sub_nonneg.mpr a1)])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hV hVi] at hle
    unfold cumulative
    have b1 := hS1 T hT
    have b2 := (h T hT).2.1
    have b3 := (h T hT).2.2.1
    simp only [hS0, hI0, hR0] at hle
    linarith

end OMA.mo_432360_proof

open Filter OMA.S_mo_432360
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_432360.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    exact min_eq_left (le_min (by norm_num) (by norm_num))
  · intro S I R h hS0 hI0 hR0
    have hb := OMA.mo_432360_proof.core S I R h hS0 hI0 hR0
    refine ⟨hb, ?_, ?_⟩
    · have hb0 : ∀ T : ℝ, 0 ≤ T → 0 ≤ cumulative S I R T := by
        intro T hT
        have := (hb T hT).1
        have : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (5 / 2 : ℝ))).div_atTop tendsto_id) ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with T hT
        exact div_nonneg (hb0 T hT.le) hT.le
      · filter_upwards [eventually_gt_atTop 0] with T hT
        show cumulative S I R T / T ≤ 5 / 2 / T
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hb T hT.le).2 (inv_nonneg.mpr hT.le)
    · intro hall
      obtain ⟨T, hT1, hT2⟩ := ((hall (1 / 4) (by norm_num)).and (eventually_ge_atTop 1)).exists
      have h1 := (hb T (by linarith)).1
      have e := OMA.mo_432360_proof.expMul T
      have e1 := Real.add_one_le_exp T
      have hp := Real.exp_pos (-T)
      nlinarith [mul_nonneg hp.le (by linarith : (0 : ℝ) ≤ Real.exp T - 2)]
  · refine ⟨?_, ?_⟩
    · intro t _
      refine ⟨by norm_num, le_rfl, (Real.exp_pos _).le, ?_, ?_, ?_⟩
      · simpa using hasDerivAt_const t (1 : ℝ)
      · simpa using hasDerivAt_const t (0 : ℝ)
      · exact (hasDerivAt_neg t).exp.congr_deriv (by ring)
    · intro T _
      unfold cumulative
      rw [intervalIntegral.integral_congr (g := fun t => Real.exp (-t)) (fun t _ => by simp)]
      exact OMA.mo_432360_proof.expInt T
