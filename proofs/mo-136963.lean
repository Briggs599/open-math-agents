import OMAStatements.S_mo_136963
import Mathlib

/-! Own proof (D86). Take `g := f - 𝒜u`, so `g + 𝒜u = f` trivially and the initial trace is
inherited. For a test `φ` and `v ∈ V`, the separated test `φ • v` is a.e. equal to
`t ↦ φ t • v`, so `𝒜u (φ • v) = ∫ φ(t) A(t)u(t)(v)`. The Bochner integral `∫ φ' • i(u)` exists
(`u ∈ L² ⊆ L¹` on a finite interval, `φ'` bounded), so pairing it with `i v` commutes with the
integral. Formulation (c) then gives exactly the weak-derivative identity. -/

namespace OMA.D86_136963

open MeasureTheory Set Filter
open scoped ContDiff Topology
open OMA.S_mo_136963

theorem sep_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℝ}
    (φ : TimeTest T) (v : V) :
    ∀ᵐ t ∂timeMeasure T, (separatedTest φ v : TimeSpace V T) t = φ.toFun t • v := by
  have hφ : MemLp φ.toFun 2 (timeMeasure T) :=
    φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact
  have hrw : (separatedTest φ v : TimeSpace V T) =
      (((ContinuousLinearMap.lsmul ℝ ℝ).flip : V →L[ℝ] ℝ →L[ℝ] V) v).compLp
        (hφ.toLp φ.toFun) := rfl
  have h1 := ContinuousLinearMap.coeFn_compLp
    (((ContinuousLinearMap.lsmul ℝ ℝ).flip : V →L[ℝ] ℝ →L[ℝ] V) v) (hφ.toLp φ.toFun)
  have h2 := hφ.coeFn_toLp
  filter_upwards [h1, h2] with t ht1 ht2
  rw [hrw, ht1, ht2]
  simp [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]

theorem weak_deriv {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (i : V →L[ℝ] H) (A : SpatialOperator V T) (u : TimeSpace V T)
    (f : TimeDual V T) (u₀ : H) (hS : ScalarFormulation i A u f u₀) :
    HasWeakTimeDerivative i u (f - A.onTime u) := by
  intro φ
  ext v
  have key := hS.1 v φ
  have hdc : Continuous (deriv φ.toFun) := φ.smooth.continuous_deriv
    (by first | exact WithTop.coe_le_coe.mpr le_top | simp | exact_mod_cast le_top)
  have hdm : MemLp (deriv φ.toFun) ⊤ (timeMeasure T) :=
    hdc.memLp_top_of_hasCompactSupport φ.compact.deriv _
  have hu : Integrable (fun t => (u : ℝ → V) t) (timeMeasure T) :=
    (Lp.memLp u).integrable one_le_two
  have hiu : Integrable (fun t => i ((u : ℝ → V) t)) (timeMeasure T) :=
    i.integrable_comp hu
  have hint : Integrable (fun t => deriv φ.toFun t • i ((u : ℝ → V) t)) (timeMeasure T) :=
    hiu.smul_of_top_right hdm
  have e1 : inner ℝ (∫ t, deriv φ.toFun t • i (u t) ∂timeMeasure T) (i v) =
      ∫ t, deriv φ.toFun t * inner ℝ (i (u t)) (i v) ∂timeMeasure T := by
    calc inner ℝ (∫ t, deriv φ.toFun t • i (u t) ∂timeMeasure T) (i v)
        = inner ℝ (i v) (∫ t, deriv φ.toFun t • i (u t) ∂timeMeasure T) := real_inner_comm _ _
      _ = ∫ t, inner ℝ (i v) (deriv φ.toFun t • i (u t)) ∂timeMeasure T :=
          (integral_inner hint (i v)).symm
      _ = ∫ t, deriv φ.toFun t * inner ℝ (i (u t)) (i v) ∂timeMeasure T := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          show inner ℝ (i v) (deriv φ.toFun t • i (u t)) = deriv φ.toFun t * inner ℝ (i (u t)) (i v)
          rw [real_inner_smul_right, real_inner_comm]
  have e2 : A.onTime u (separatedTest φ v) =
      ∫ t, φ.toFun t * A.atTime t (u t) v ∂timeMeasure T := by
    rw [A.pairing]
    refine integral_congr_ae ?_
    filter_upwards [sep_ae φ v] with t ht
    rw [ht, map_smul, smul_eq_mul]
  show -(inner ℝ (∫ t, deriv φ.toFun t • i (u t) ∂timeMeasure T) (i v)) =
    f (separatedTest φ v) - A.onTime u (separatedTest φ v)
  rw [e1, e2]
  linarith

end OMA.D86_136963

theorem OMA.solution : type_of% @OMA.S_mo_136963.main := by
  intro V H _ _ _ _ _ _ T _ i _ _ A u f u₀ hS
  exact ⟨⟨f - A.onTime u, OMA.D86_136963.weak_deriv i A u f u₀ hS, sub_add_cancel _ _⟩, hS.2⟩
