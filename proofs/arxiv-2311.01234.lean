import OMAStatements.S_arxiv_2311_01234

namespace OMA.S_arxiv_2311_01234

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable def d294_F {d m : ℕ} (drift : Coordinates (d + 1) × Coordinates m → Coordinates d)
    (weight : (Coordinates (d + 1) × Frequency d) × Coordinates m → ℂ) (δ : ℝ)
    (p : (Coordinates (d + 1) × Frequency d) × Coordinates m) : ℂ :=
  multiplier δ (drift (p.1.1, p.2)) p.1.2 • weight p

theorem d294_mult_bounds {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (dr : Coordinates d) (ξ : Frequency d) :
    0 ≤ multiplier δ dr ξ ∧ multiplier δ dr ξ ≤ 1 := by
  unfold multiplier
  have hS : 0 ≤ spatialSquare ξ := by
    unfold spatialSquare
    exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have h1 : 0 ≤ δ * spatialSquare ξ := mul_nonneg hδ.le hS
  have h2 : 0 ≤ (transportSymbol dr ξ) ^ 2 + δ * spatialSquare ξ := by positivity
  exact ⟨div_nonneg h1 h2, div_le_one_of_le₀ (by nlinarith [sq_nonneg (transportSymbol dr ξ)]) h2⟩

theorem d294_mult_lim {d : ℕ} (dr : Coordinates d) (ξ : Frequency d)
    (hτ : transportSymbol dr ξ ≠ 0) :
    Tendsto (fun δ : ℝ => multiplier δ dr ξ) (𝓝[>] 0) (𝓝 0) := by
  unfold multiplier
  have h1 : Tendsto (fun δ : ℝ => δ * spatialSquare ξ) (𝓝[>] 0) (𝓝 (0 * spatialSquare ξ)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
  have h2 : Tendsto (fun δ : ℝ => (transportSymbol dr ξ) ^ 2 + δ * spatialSquare ξ) (𝓝[>] 0)
      (𝓝 ((transportSymbol dr ξ) ^ 2 + 0 * spatialSquare ξ)) := h1.const_add _
  have h3 := h1.div h2 (by rw [zero_mul, add_zero]; exact pow_ne_zero 2 hτ)
  have e : 0 * spatialSquare ξ / ((transportSymbol dr ξ) ^ 2 + 0 * spatialSquare ξ) = 0 := by
    rw [zero_mul, zero_div]
  rw [e] at h3
  exact h3

theorem d294_tau_meas (d : ℕ) :
    Measurable (fun q : Coordinates d × Frequency d => transportSymbol q.1 q.2) := by
  apply Continuous.measurable
  unfold transportSymbol
  fun_prop

theorem d294_S_meas (d : ℕ) : Measurable (fun ξ : Frequency d => spatialSquare ξ) := by
  apply Continuous.measurable
  unfold spatialSquare
  fun_prop

theorem d294_main : ∀ (d m : ℕ) (μ : Measure (Coordinates m)) [IsFiniteMeasure μ]
    (ν : Measure (Coordinates (d + 1) × Frequency d)) [IsFiniteMeasure ν]
    (drift : Coordinates (d + 1) × Coordinates m → Coordinates d)
    (weight : (Coordinates (d + 1) × Frequency d) × Coordinates m → ℂ),
    Measurable drift →
    (ν.map Prod.fst).AbsolutelyContinuous volume →
    (∀ᵐ z ∂(volume : Measure (Coordinates (d + 1))), ∀ ξ : Frequency d,
      ∀ᵐ v ∂μ, transportSymbol (drift (z, v)) ξ ≠ 0) →
    Integrable weight (ν.prod μ) →
    Tendsto (fun δ : ℝ => ∫ z, ∫ v, multiplier δ (drift (z.1, v)) z.2 •
      weight (z, v) ∂μ ∂ν) (𝓝[>] 0) (𝓝 0) := by
  intro d m μ _ ν _ drift weight hdrift hac hae hw
  have hg : Measurable (fun p : (Coordinates (d + 1) × Frequency d) × Coordinates m =>
      (drift (p.1.1, p.2), p.1.2)) :=
    (hdrift.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  have hτg : Measurable (fun p : (Coordinates (d + 1) × Frequency d) × Coordinates m =>
      transportSymbol (drift (p.1.1, p.2)) p.1.2) := (d294_tau_meas d).comp hg
  have hmult : ∀ δ : ℝ, Measurable (fun p : (Coordinates (d + 1) × Frequency d) × Coordinates m =>
      multiplier δ (drift (p.1.1, p.2)) p.1.2) := by
    intro δ
    have hS : Measurable (fun p : (Coordinates (d + 1) × Frequency d) × Coordinates m =>
        spatialSquare p.1.2) := (d294_S_meas d).comp measurable_fst.snd
    unfold multiplier
    exact (measurable_const.mul hS).div ((hτg.pow_const 2).add (measurable_const.mul hS))
  have hFm : ∀ δ : ℝ, AEStronglyMeasurable (d294_F drift weight δ) (ν.prod μ) := by
    intro δ
    exact (hmult δ).aestronglyMeasurable.smul hw.aestronglyMeasurable
  have hbound : ∀ δ : ℝ, 0 < δ → ∀ p, ‖d294_F drift weight δ p‖ ≤ ‖weight p‖ := by
    intro δ hδ p
    unfold d294_F
    obtain ⟨h0, h1⟩ := d294_mult_bounds δ hδ (drift (p.1.1, p.2)) p.1.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have hint : ∀ δ : ℝ, 0 < δ → Integrable (d294_F drift weight δ) (ν.prod μ) := fun δ hδ =>
    hw.norm.mono' (hFm δ) (ae_of_all _ (hbound δ hδ))
  have hmeasSet : MeasurableSet {p : (Coordinates (d + 1) × Frequency d) × Coordinates m |
      transportSymbol (drift (p.1.1, p.2)) p.1.2 ≠ 0} :=
    hτg (measurableSet_singleton (0 : ℝ)).compl
  have hae_prod : ∀ᵐ p ∂(ν.prod μ), transportSymbol (drift (p.1.1, p.2)) p.1.2 ≠ 0 := by
    rw [Measure.ae_prod_iff_ae_ae hmeasSet]
    have h1 : ∀ᵐ z ∂(ν.map Prod.fst), ∀ ξ : Frequency d, ∀ᵐ v ∂μ,
        transportSymbol (drift (z, v)) ξ ≠ 0 := hac.ae_le hae
    have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
    filter_upwards [h2] with x hx using hx x.2
  have hlim : ∀ᵐ p ∂(ν.prod μ), Tendsto (fun δ => d294_F drift weight δ p) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hae_prod] with p hp
    have h := (d294_mult_lim (drift (p.1.1, p.2)) p.1.2 hp).smul_const (weight p)
    rw [zero_smul] at h
    exact h
  have key : Tendsto (fun δ => ∫ p, d294_F drift weight δ p ∂(ν.prod μ)) (𝓝[>] 0)
      (𝓝 (∫ _p, (0 : ℂ) ∂(ν.prod μ))) :=
    tendsto_integral_filter_of_dominated_convergence (fun p => ‖weight p‖)
      (Eventually.of_forall hFm)
      (eventually_nhdsWithin_of_forall fun δ hδ => ae_of_all _ (hbound δ hδ)) hw.norm hlim
  rw [integral_zero] at key
  have heq : ∀ δ : ℝ, δ ∈ Ioi (0 : ℝ) → ∫ p, d294_F drift weight δ p ∂(ν.prod μ) =
      ∫ z, ∫ v, multiplier δ (drift (z.1, v)) z.2 • weight (z, v) ∂μ ∂ν :=
    fun δ hδ => integral_prod _ (hint δ hδ)
  exact key.congr' (eventually_nhdsWithin_of_forall heq)

end OMA.S_arxiv_2311_01234

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_01234.main := OMA.S_arxiv_2311_01234.d294_main
