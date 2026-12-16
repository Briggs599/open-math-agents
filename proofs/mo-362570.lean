import OMAStatements.S_mo_362570
import Mathlib

/-! Own proof (D83). Take `b = σ = 0` and the family
`X x t ω = x + t · 1{W 1 ω = x}`. For each fixed `x` the event `{W 1 = x}` is null
(`W 1` is Gaussian with variance one), hence `F 0`-measurable by completeness, so every
`X x` is adapted, has continuous paths and solves `X = x` almost surely, with the zero
Itô integral. But for every `ω`, at time one the map `x ↦ X x 1 ω` jumps at `x = W 1 ω`,
so it is not even continuous there. -/

namespace OMA.mo_362570_proof

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- The family of solutions, modified on the null sets `{W 1 = x}`. -/
noncomputable def Xc {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + (t : ℝ) * (if W 1 ω = x then 1 else 0)

lemma null_level {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (x : ℝ) :
    P {ω | W 1 ω = x} = 0 := by
  have hlaw := hW.toIsPreBrownianReal.hasLaw_eval 1
  have hms : MeasurableSet {y : ℝ | y = x} := by
    first
    | exact measurableSet_singleton x
    | simp
  rw [hlaw.measure_eq hms, gaussianReal_apply 0 one_ne_zero]
  apply setLIntegral_measure_zero
  have : ({y : ℝ | y = x} : Set ℝ) = {x} := rfl
  rw [this]
  first
  | exact Real.volume_singleton
  | simp

lemma meas_Xc {Ω : Type} [m : MeasurableSpace Ω] (F : MeasureTheory.Filtration ℝ≥0 m)
    (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (hA0 : MeasurableSet[F 0] {ω | W 1 ω = x}) (t : ℝ≥0) :
    Measurable[F t] (Xc W x t) := by
  have hA : MeasurableSet[F t] {ω | W 1 ω = x} := F.mono (by first | positivity | simp) _ hA0
  have hi : Measurable[F t] (fun ω => if W 1 ω = x then (1 : ℝ) else 0) :=
    Measurable.ite hA measurable_const measurable_const
  exact (measurable_const.mul hi).const_add x

lemma not_cont {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ¬ Continuous (fun x => Xc W x 1 ω) := by
  intro hc
  have hs0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (W 1 ω)
  rw [add_zero] at hs0
  have h1 := (hc.tendsto (W 1 ω)).comp hs0
  have hval : ∀ n : ℕ, Xc W (W 1 ω + 1 / ((n : ℝ) + 1)) 1 ω = W 1 ω + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hne : W 1 ω ≠ W 1 ω + 1 / ((n : ℝ) + 1) := by
      intro h
      linarith
    rw [Xc, if_neg hne]
    simp
  have h2 : ((fun x => Xc W x 1 ω) ∘ fun n : ℕ => W 1 ω + 1 / ((n : ℝ) + 1)) =
      fun n : ℕ => W 1 ω + 1 / ((n : ℝ) + 1) := funext fun n => hval n
  rw [h2] at h1
  have h3 := tendsto_nhds_unique h1 hs0
  have e : Xc W (W 1 ω) 1 ω = W 1 ω + 1 := by
    rw [Xc, if_pos rfl]
    simp
  rw [e] at h3
  linarith

end OMA.mo_362570_proof

open MeasureTheory ProbabilityTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_362570.main := by
  intro Ω m P _ F W hnull _ hB hall
  have hW : IsBrownianReal W P := hB.1
  have hnullx : ∀ x : ℝ, P {ω | W 1 ω = x} = 0 := fun x =>
    OMA.mo_362570_proof.null_level P W hW x
  obtain ⟨N, hN0, hN⟩ := hall (fun _ => 0) (fun _ => 0) (OMA.mo_362570_proof.Xc W)
    (differentiable_const 0) (differentiable_const 0)
    ⟨0, LipschitzWith.const 0⟩ ⟨0, LipschitzWith.const 0⟩ (by
      intro x
      have hA0 := hnull _ (hnullx x)
      refine ⟨?_, ?_, fun _ _ => 0, ?_, ?_, ?_, ?_⟩
      · intro t
        first
        | exact OMA.mo_362570_proof.meas_Xc F W x hA0 t
        | exact (OMA.mo_362570_proof.meas_Xc F W x hA0 t).stronglyMeasurable
      · refine MeasureTheory.ae_of_all _ (fun ω => ?_)
        unfold OMA.mo_362570_proof.Xc
        first
        | fun_prop
        | exact continuous_const.add (NNReal.continuous_coe.mul continuous_const)
      · intro t
        first
        | exact measurable_const
        | exact stronglyMeasurable_const
      · exact MeasureTheory.ae_of_all _ (fun ω => continuous_const)
      · intro t
        convert tendstoInMeasure_of_tendsto_ae (μ := P) (f := fun (_ : ℕ) (_ : Ω) => (0 : ℝ))
          (g := fun _ => (0 : ℝ)) (fun n => aestronglyMeasurable_const)
          (MeasureTheory.ae_of_all _ (fun ω => tendsto_const_nhds)) using 1
        try (funext n ω; simp [OMA.S_mo_362570.itoSum])
      · rw [MeasureTheory.ae_iff]
        refine MeasureTheory.measure_mono_null (fun ω hω => ?_) (hnullx x)
        by_contra hne
        rw [Set.mem_setOf_eq] at hne hω
        apply hω
        intro t
        simp only [intervalIntegral.integral_zero, add_zero]
        rw [OMA.mo_362570_proof.Xc, if_neg hne]
        simp)
  have hex : ∃ ω, ω ∉ N := by
    by_contra h
    push_neg at h
    have hu : N = Set.univ := Set.eq_univ_of_forall h
    rw [hu, measure_univ] at hN0
    exact one_ne_zero hN0
  obtain ⟨ω, hω⟩ := hex
  exact OMA.mo_362570_proof.not_cont W ω (hN ω hω 1).continuous
