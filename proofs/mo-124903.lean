import OMAStatements.S_mo_124903
import Mathlib

namespace OMA.mo_124903_proof

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- A family bounded in `L²` on a probability space is uniformly integrable in `L¹`. -/
lemma unifIntegrable_one_of_L2_bound {Ω : Type} {𝓕 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (D : ℕ → Ω → ℝ)
    (hD : ∀ n, MemLp (D n) 2 P) (C : ℝ≥0) (hC : ∀ n, eLpNorm (D n) 2 P ≤ C) :
    UnifIntegrable D 1 P := by
  intro ε hε
  have hC1 : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  refine ⟨(ε / ((C : ℝ) + 1)) ^ 2, by positivity, fun i s hs hμs => ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict s) (p := 1) (q := 2)
    (by norm_num) (hD i).1.restrict
  rw [Measure.restrict_apply_univ] at h1
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  rw [hexp] at h1
  have hsq : (ENNReal.ofReal ((ε / ((C : ℝ) + 1)) ^ 2)) ^ (1 / 2 : ℝ)
      = ENNReal.ofReal (ε / ((C : ℝ) + 1)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have h2 : eLpNorm (D i) 2 (P.restrict s) ≤ (C : ℝ≥0∞) :=
    (eLpNorm_restrict_le _ _ _ _).trans (hC i)
  have h3 : P s ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal ((ε / ((C : ℝ) + 1)) ^ 2)) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow hμs (by norm_num)
  calc eLpNorm (D i) 1 (P.restrict s)
      ≤ eLpNorm (D i) 2 (P.restrict s) * P s ^ (1 / 2 : ℝ) := h1
    _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (ε / ((C : ℝ) + 1)) := by
        rw [← hsq]
        exact mul_le_mul' h2 h3
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
        apply ENNReal.ofReal_le_ofReal
        have hC0 : (0 : ℝ) ≤ (C : ℝ) := C.2
        rw [mul_div_assoc', div_le_iff₀ hC1]
        nlinarith

end OMA.mo_124903_proof

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_124903.main := by
  intro Ω 𝓕 P _ 𝓕₁ hsub D d hD hd hbound hlim hmean
  obtain ⟨C, hC⟩ := hbound
  have hUI : UnifIntegrable D 1 P :=
    OMA.mo_124903_proof.unifIntegrable_one_of_L2_bound P D hD C hC
  have hL1 : Tendsto (fun n => eLpNorm (D n - d) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top (fun n => (hD n).1)
      (hd.mono_exponent (by norm_num)) hUI hlim
  have hdi : Integrable d P := hd.integrable (by norm_num)
  have hbd : ∀ n, eLpNorm (P[d | 𝓕₁]) 1 P ≤ eLpNorm (D n - d) 1 P := by
    intro n
    have hDi : Integrable (D n) P := (hD n).integrable (by norm_num)
    have h1 : P[d | 𝓕₁] =ᵐ[P] P[d - D n | 𝓕₁] := by
      filter_upwards [condExp_sub hdi hDi 𝓕₁, hmean n] with x hx hx2
      rw [hx, Pi.sub_apply, hx2, Pi.zero_apply, sub_zero]
    rw [eLpNorm_congr_ae h1, eLpNorm_sub_comm]
    exact eLpNorm_one_condExp_le_eLpNorm _
  have h0 : eLpNorm (P[d | 𝓕₁]) 1 P ≤ 0 := ge_of_tendsto' hL1 hbd
  exact (eLpNorm_eq_zero_iff integrable_condExp.1 one_ne_zero).mp (nonpos_iff_eq_zero.mp h0)
