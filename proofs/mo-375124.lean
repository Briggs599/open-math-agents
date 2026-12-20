import OMAStatements.S_mo_375124

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_375124

section D250

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}

theorem d250_P2_prob {μ : Measure X} (h : P2 μ) : IsProbabilityMeasure μ := by
  obtain ⟨hp, -⟩ := h
  exact hp

theorem d250_ae_range (hf : MeasurableEmbedding f) {m : Measure X} {ρ : Measure Y}
    (h : ρ ≪ m.map f) : ∀ᵐ y ∂ρ, y ∈ range f := by
  have h1 : ∀ᵐ y ∂(m.map f), y ∈ range f := by
    rw [hf.ae_map_iff]
    exact Filter.Eventually.of_forall fun x => mem_range_self x
  exact h.ae_le h1

theorem d250_map_comap (hf : MeasurableEmbedding f) {m : Measure X} {ρ : Measure Y}
    (h : ρ ≪ m.map f) : (ρ.comap f).map f = ρ := by
  rw [hf.map_comap, Measure.restrict_eq_self_of_ae_mem (d250_ae_range hf h)]

theorem d250_ac_of_map (hf : MeasurableEmbedding f) {μ m : Measure X}
    (h : μ.map f ≪ m.map f) : μ ≪ m := by
  intro s hs
  have h1 : m.map f (f '' s) = 0 := by
    rw [hf.map_apply, hf.injective.preimage_image]
    exact hs
  have h2 := h h1
  rwa [hf.map_apply, hf.injective.preimage_image] at h2

theorem d250_coupling_map (hf : MeasurableEmbedding f) {π : Measure (X × X)} {μ ν : Measure X}
    (h : Coupling π μ ν) : Coupling (π.map (Prod.map f f)) (μ.map f) (ν.map f) := by
  obtain ⟨h1, h2⟩ := h
  have he : Measurable (Prod.map f f) := (hf.prodMap hf).measurable
  have k1 : (π.map (Prod.map f f)).map Prod.fst = μ.map f := by
    rw [Measure.map_map measurable_fst he,
      show (Prod.fst ∘ Prod.map f f : X × X → Y) = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf.measurable measurable_fst, h1]
  have k2 : (π.map (Prod.map f f)).map Prod.snd = ν.map f := by
    rw [Measure.map_map measurable_snd he,
      show (Prod.snd ∘ Prod.map f f : X × X → Y) = f ∘ Prod.snd from rfl,
      ← Measure.map_map hf.measurable measurable_snd, h2]
  unfold Coupling
  exact ⟨k1, k2⟩

theorem d250_coupling_comap (hf : MeasurableEmbedding f) {π' : Measure (Y × Y)}
    {μ ν : Measure X} (h : Coupling π' (μ.map f) (ν.map f)) :
    Coupling (π'.comap (Prod.map f f)) μ ν ∧
      (π'.comap (Prod.map f f)).map (Prod.map f f) = π' := by
  have he := hf.prodMap hf
  obtain ⟨h1, h2⟩ := h
  have a1 : ∀ᵐ z ∂π', z.1 ∈ range f := by
    have h3 : ∀ᵐ y ∂(π'.map Prod.fst), y ∈ range f := by
      rw [h1, hf.ae_map_iff]
      exact Filter.Eventually.of_forall fun x => mem_range_self x
    exact ae_of_ae_map measurable_fst.aemeasurable h3
  have a2 : ∀ᵐ z ∂π', z.2 ∈ range f := by
    have h3 : ∀ᵐ y ∂(π'.map Prod.snd), y ∈ range f := by
      rw [h2, hf.ae_map_iff]
      exact Filter.Eventually.of_forall fun x => mem_range_self x
    exact ae_of_ae_map measurable_snd.aemeasurable h3
  have hr : ∀ᵐ z ∂π', z ∈ range (Prod.map f f) := by
    filter_upwards [a1, a2] with z hz1 hz2
    obtain ⟨a, ha⟩ := hz1
    obtain ⟨b, hb⟩ := hz2
    exact ⟨(a, b), Prod.ext ha hb⟩
  have hmc : (π'.comap (Prod.map f f)).map (Prod.map f f) = π' := by
    rw [he.map_comap, Measure.restrict_eq_self_of_ae_mem hr]
  have k1 : ((π'.comap (Prod.map f f)).map Prod.fst).map f = μ.map f := by
    rw [Measure.map_map hf.measurable measurable_fst,
      show (f ∘ Prod.fst : X × X → Y) = Prod.fst ∘ Prod.map f f from rfl,
      ← Measure.map_map measurable_fst he.measurable, hmc, h1]
  have k2 : ((π'.comap (Prod.map f f)).map Prod.snd).map f = ν.map f := by
    rw [Measure.map_map hf.measurable measurable_snd,
      show (f ∘ Prod.snd : X × X → Y) = Prod.snd ∘ Prod.map f f from rfl,
      ← Measure.map_map measurable_snd he.measurable, hmc, h2]
  have c1 : (π'.comap (Prod.map f f)).map Prod.fst = μ := by
    rw [← hf.comap_map ((π'.comap (Prod.map f f)).map Prod.fst), k1, hf.comap_map]
  have c2 : (π'.comap (Prod.map f f)).map Prod.snd = ν := by
    rw [← hf.comap_map ((π'.comap (Prod.map f f)).map Prod.snd), k2, hf.comap_map]
  have hc : Coupling (π'.comap (Prod.map f f)) μ ν := by
    unfold Coupling
    exact ⟨c1, c2⟩
  exact ⟨hc, hmc⟩

theorem d250_cost_map (hi : Isometry f) (hf : MeasurableEmbedding f) (π : Measure (X × X)) :
    cost (π.map (Prod.map f f)) = cost π := by
  unfold cost
  rw [(hf.prodMap hf).lintegral_map]
  refine lintegral_congr fun z => ?_
  simp only [Prod.map_fst, Prod.map_snd, hi.edist_eq]

theorem d250_w2sq_map (hi : Isometry f) (hf : MeasurableEmbedding f) (μ ν : Measure X) :
    w2sq (μ.map f) (ν.map f) = w2sq μ ν := by
  unfold w2sq
  apply le_antisymm
  · refine le_iInf fun π => ?_
    refine (iInf_le (fun π' : {π' : Measure (Y × Y) // Coupling π' (μ.map f) (ν.map f)} =>
      cost π'.val) ⟨π.val.map (Prod.map f f), d250_coupling_map hf π.2⟩).trans ?_
    exact (d250_cost_map hi hf π.val).le
  · refine le_iInf fun π' => ?_
    obtain ⟨hc, hmc⟩ := d250_coupling_comap hf π'.2
    refine (iInf_le (fun π : {π : Measure (X × X) // Coupling π μ ν} => cost π.val)
      ⟨π'.val.comap (Prod.map f f), hc⟩).trans ?_
    have h3 := d250_cost_map hi hf (π'.val.comap (Prod.map f f))
    rw [hmc] at h3
    exact h3.ge

theorem d250_P2_map (hi : Isometry f) (hf : MeasurableEmbedding f) {μ : Measure X}
    (h : P2 μ) : P2 (μ.map f) := by
  obtain ⟨hp, x, hx⟩ := h
  haveI := hp
  have hpm : IsProbabilityMeasure (μ.map f) :=
    Measure.isProbabilityMeasure_map hf.measurable.aemeasurable
  have hm : MemLp (fun y => dist (f x) y) 2 (μ.map f) := by
    rw [hf.memLp_map_measure_iff]
    have hcomp : ((fun y => dist (f x) y) ∘ f) = fun y => dist x y := by
      funext y
      simp only [Function.comp_apply, hi.dist_eq]
    rw [hcomp]
    exact hx
  unfold P2
  exact ⟨hpm, f x, hm⟩

theorem d250_P2_of_map (hi : Isometry f) (hf : MeasurableEmbedding f) {μ : Measure X}
    (h : P2 (μ.map f)) : P2 μ := by
  obtain ⟨hp, y, hy⟩ := h
  have hpμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).1 hp
  haveI := hpμ
  rw [hf.memLp_map_measure_iff] at hy
  rcases isEmpty_or_nonempty X with hX | hX
  · have h1 := hpμ.measure_univ
    rw [Set.univ_eq_empty_iff.mpr hX, measure_empty] at h1
    exact absurd h1 zero_ne_one
  obtain ⟨x⟩ := hX
  have hc : MemLp (fun _ : X => dist (f x) y) 2 μ := memLp_const _
  have hm : MemLp (fun z => dist x z) 2 μ := by
    refine (hc.add hy).of_le ?_ ?_
    · exact (continuous_const.dist continuous_id).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => ?_
      simp only [Pi.add_apply, Function.comp_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      calc dist x z = dist (f x) (f z) := (hi.dist_eq x z).symm
        _ ≤ dist (f x) y + dist y (f z) := dist_triangle _ _ _
  unfold P2
  exact ⟨hpμ, x, hm⟩

theorem d250_renyi_map (hf : MeasurableEmbedding f) (D : ℝ) {μ m : Measure X}
    [SigmaFinite μ] [SigmaFinite m] (h : μ ≪ m) :
    renyi D (μ.map f) (m.map f) = renyi D μ m := by
  unfold renyi invDensity
  rw [hf.lintegral_map]
  apply lintegral_congr_ae
  filter_upwards [h.ae_le (hf.rnDeriv_map μ m)] with x hx
  exact congrArg (fun a : ℝ≥0∞ => a ^ (-(1 / D))) hx

theorem d250_distortion_map (hi : Isometry f) (hf : MeasurableEmbedding f) (K D : ℝ)
    (t : Time) {μ ν m : Measure X} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite m]
    (hμ : μ ≪ m) (hν : ν ≪ m) {π : Measure (X × X)} (hπ : Coupling π μ ν) :
    distortion K D t (μ.map f) (ν.map f) (m.map f) (π.map (Prod.map f f)) =
      distortion K D t μ ν m π := by
  obtain ⟨h1, h2⟩ := hπ
  unfold distortion invDensity
  rw [(hf.prodMap hf).lintegral_map]
  apply lintegral_congr_ae
  have a1 : ∀ᵐ z ∂π, (μ.map f).rnDeriv (m.map f) (f z.1) = μ.rnDeriv m z.1 := by
    have h3 : ∀ᵐ x ∂(π.map Prod.fst), (μ.map f).rnDeriv (m.map f) (f x) = μ.rnDeriv m x := by
      rw [h1]
      exact hμ.ae_le (hf.rnDeriv_map μ m)
    exact ae_of_ae_map measurable_fst.aemeasurable h3
  have a2 : ∀ᵐ z ∂π, (ν.map f).rnDeriv (m.map f) (f z.2) = ν.rnDeriv m z.2 := by
    have h3 : ∀ᵐ x ∂(π.map Prod.snd), (ν.map f).rnDeriv (m.map f) (f x) = ν.rnDeriv m x := by
      rw [h2]
      exact hν.ae_le (hf.rnDeriv_map ν m)
    exact ae_of_ae_map measurable_snd.aemeasurable h3
  filter_upwards [a1, a2] with z hz1 hz2
  simp only [Prod.map_fst, Prod.map_snd, hi.dist_eq, hz1, hz2]

theorem d250_CD_map (hi : Isometry f) (hf : MeasurableEmbedding f) {m : Measure X}
    [SigmaFinite m] {K N : ℝ} (h : CD K N m) : CD K N (m.map f) := by
  intro μ' ν' hμ' hν' hμm hνm
  obtain ⟨μ, rfl⟩ : ∃ μ : Measure X, μ.map f = μ' := ⟨_, d250_map_comap hf hμm⟩
  obtain ⟨ν, rfl⟩ : ∃ ν : Measure X, ν.map f = ν' := ⟨_, d250_map_comap hf hνm⟩
  have hμ := d250_P2_of_map hi hf hμ'
  have hν := d250_P2_of_map hi hf hν'
  have hμm' := d250_ac_of_map hf hμm
  have hνm' := d250_ac_of_map hf hνm
  haveI := d250_P2_prob hμ
  haveI := d250_P2_prob hν
  obtain ⟨π, γ, hπ, hcost, h0, h1, hγ, hgeo, hdist⟩ := h μ ν hμ hν hμm' hνm'
  refine ⟨π.map (Prod.map f f), fun t => (γ t).map f, d250_coupling_map hf hπ,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d250_cost_map hi hf, hcost, d250_w2sq_map hi hf]
  · show (γ 0).map f = μ.map f
    rw [h0]
  · show (γ 1).map f = ν.map f
    rw [h1]
  · intro t
    obtain ⟨hP, hac⟩ := hγ t
    exact ⟨d250_P2_map hi hf hP, hf.absolutelyContinuous_map hac⟩
  · intro s t
    show w2sq ((γ s).map f) ((γ t).map f) = _
    rw [d250_w2sq_map hi hf, d250_w2sq_map hi hf, hgeo s t]
  · intro t D hD
    obtain ⟨hP, hac⟩ := hγ t
    haveI := d250_P2_prob hP
    rw [d250_distortion_map hi hf K D t hμm' hνm' hπ]
    show distortion K D t μ ν m π ≤ renyi D ((γ t).map f) (m.map f)
    rw [d250_renyi_map hf D hac]
    exact hdist t D hD

theorem d250_CD_of_map (hi : Isometry f) (hf : MeasurableEmbedding f) {m : Measure X}
    [SigmaFinite m] {K N : ℝ} (h : CD K N (m.map f)) : CD K N m := by
  intro μ ν hμ hν hμm hνm
  haveI := d250_P2_prob hμ
  haveI := d250_P2_prob hν
  obtain ⟨π', γ', hπ', hcost, h0, h1, hγ, hgeo, hdist⟩ :=
    h (μ.map f) (ν.map f) (d250_P2_map hi hf hμ) (d250_P2_map hi hf hν)
      (hf.absolutelyContinuous_map hμm) (hf.absolutelyContinuous_map hνm)
  obtain ⟨hπ, hπe⟩ := d250_coupling_comap hf hπ'
  have hγe : ∀ t, ((γ' t).comap f).map f = γ' t := fun t => d250_map_comap hf (hγ t).2
  have hP : ∀ t, P2 ((γ' t).comap f) := by
    intro t
    have h2 := (hγ t).1
    rw [← hγe t] at h2
    exact d250_P2_of_map hi hf h2
  have hac : ∀ t, (γ' t).comap f ≪ m := by
    intro t
    apply d250_ac_of_map hf
    rw [hγe t]
    exact (hγ t).2
  refine ⟨π'.comap (Prod.map f f), fun t => (γ' t).comap f, hπ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← d250_cost_map hi hf, hπe, hcost, d250_w2sq_map hi hf]
  · show (γ' 0).comap f = μ
    rw [h0, hf.comap_map]
  · show (γ' 1).comap f = ν
    rw [h1, hf.comap_map]
  · intro t
    exact ⟨hP t, hac t⟩
  · intro s t
    show w2sq ((γ' s).comap f) ((γ' t).comap f) = _
    rw [← d250_w2sq_map hi hf, hγe s, hγe t, hgeo s t, d250_w2sq_map hi hf]
  · intro t D hD
    haveI := d250_P2_prob (hP t)
    rw [← d250_distortion_map hi hf K D t hμm hνm hπ, hπe]
    show _ ≤ renyi D ((γ' t).comap f) m
    rw [← d250_renyi_map hf D (hac t), hγe t]
    exact hdist t D hD

end D250

end OMA.S_mo_375124

theorem OMA.solution : type_of% @OMA.S_mo_375124.main := by
  intro X Y _ _ _ _ _ _ f hi hf m _ K N _
  exact ⟨OMA.S_mo_375124.d250_CD_map hi hf, OMA.S_mo_375124.d250_CD_of_map hi hf⟩
