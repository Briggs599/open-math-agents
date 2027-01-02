import OMAStatements.S_mo_149439
import Mathlib

/-! Own disproof. The docstring of the statement says that no boundedness of the domain is assumed.
Take the epigraph of a smooth convex function with one small bend of angle `δ_k = 2^(-k)/40` at every
natural number `k`, each bend at a tiny scale `e_k`. At the `k`-th bend put a cut-off potential
`M (a x - y) + log |z - pole|` with `M ~ 2/δ_k²`, rescaled to size `e_k`. The linear part cancels the main
part of the normal derivative of the logarithm, so the boundary seminorms and the `L²` norms of the
Laplacians are square summable. The second derivatives are at least `1/(100 e_k)` on a box of area
`2 e_k²` at every bend, so they are not square integrable.

Scope: the counterexample is an unbounded convex domain, which the statement allows on purpose; it says
nothing about bounded domains, where the usual question lives. -/


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- Two-sided local bound for the length of an image under a strictly differentiable curve. -/
theorem curve_loc (γ : ℝ → Pl) (v : Pl) (x e : ℝ) (h : HasStrictDerivAt γ v x)
    (he : 0 < e) (hev : e < ‖v‖) :
    ∃ u ∈ 𝓝 x, ∀ s ⊆ u,
      μH[1] (γ '' s) ≤ ENNReal.ofReal (‖v‖ + e) * volume s ∧
      ENNReal.ofReal (‖v‖ - e) * volume s ≤ μH[1] (γ '' s) := by
  have h1 := h.hasStrictFDerivAt.isLittleO.def he
  rw [nhds_prod_eq] at h1
  obtain ⟨u, hu, hsub⟩ := Filter.mem_prod_same_iff.1 h1
  refine ⟨u, hu, fun s hs => ?_⟩
  have key : ∀ y ∈ s, ∀ z ∈ s, ‖γ y - γ z - (y - z) • v‖ ≤ e * |y - z| := by
    intro y hy z hz
    have := hsub (Set.mk_mem_prod (hs hy) (hs hz))
    simpa [Real.norm_eq_abs] using this
  have up : ∀ y ∈ s, ∀ z ∈ s, ‖γ y - γ z‖ ≤ (‖v‖ + e) * |y - z| := by
    intro y hy z hz
    have h2 := key y hy z hz
    have h3 : ‖γ y - γ z‖ ≤ ‖γ y - γ z - (y - z) • v‖ + ‖(y - z) • v‖ := by
      simpa using norm_add_le (γ y - γ z - (y - z) • v) ((y - z) • v)
    rw [norm_smul, Real.norm_eq_abs] at h3
    nlinarith
  have lo : ∀ y ∈ s, ∀ z ∈ s, (‖v‖ - e) * |y - z| ≤ ‖γ y - γ z‖ := by
    intro y hy z hz
    have h2 := key y hy z hz
    have h3 := norm_sub_norm_le ((y - z) • v) (γ y - γ z)
    rw [norm_sub_rev ((y - z) • v) (γ y - γ z), norm_smul, Real.norm_eq_abs] at h3
    nlinarith
  have hp : 0 < ‖v‖ - e := sub_pos.2 hev
  have hq : 0 ≤ ‖v‖ + e := by positivity
  constructor
  · have hL : LipschitzOnWith (Real.toNNReal (‖v‖ + e)) γ s := by
      refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hq]
      exact up y hy z hz
    have h4 := hL.hausdorffMeasure_image_le (d := 1) zero_le_one
    rw [ENNReal.rpow_one, hausdorffMeasure_real] at h4
    exact h4
  · have hA : AntilipschitzWith (Real.toNNReal (‖v‖ - e)⁻¹) (fun y : s => γ y) := by
      refine AntilipschitzWith.of_le_mul_dist fun y z => ?_
      rw [Real.coe_toNNReal _ (inv_nonneg.2 hp.le), Subtype.dist_eq, Real.dist_eq, dist_eq_norm,
        inv_mul_eq_div, le_div_iff₀ hp]
      have := lo y y.2 z z.2
      rw [mul_comm]
      exact this
    have h4 := hA.le_hausdorffMeasure_image (d := 1) zero_le_one Set.univ
    have h5 : μH[1] (Set.univ : Set s) = volume s := by
      rw [← (isometry_subtype_coe (s := s)).hausdorffMeasure_image (Or.inl zero_le_one),
        Set.image_univ, Subtype.range_coe, hausdorffMeasure_real]
    rw [h5, ENNReal.rpow_one, Set.image_univ, ← Set.image_eq_range] at h4
    calc ENNReal.ofReal (‖v‖ - e) * volume s
        ≤ ENNReal.ofReal (‖v‖ - e) * (ENNReal.ofReal (‖v‖ - e)⁻¹ * μH[1] (γ '' s)) := by
          gcongr
          exact h4
      _ = μH[1] (γ '' s) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one,
            one_mul]

/-- Length density of a regular embedded curve. -/
theorem curve_measure (γ γ' : ℝ → Pl) (hemb : Topology.IsClosedEmbedding γ)
    (hd : ∀ x, HasStrictDerivAt γ (γ' x) x) (h0 : ∀ x, γ' x ≠ 0) :
    (μH[1] : Measure Pl).restrict (range γ) =
      Measure.map γ (volume.withDensity fun x => ENNReal.ofReal ‖γ' x‖) := by
  have hm : MeasurableEmbedding γ := hemb.measurableEmbedding
  set ν : Measure ℝ := Measure.comap γ μH[1] with hν
  have hap : ∀ s : Set ℝ, ν s = μH[1] (γ '' s) := fun s => hm.comap_apply _ s
  have hn : ∀ x, 0 < ‖γ' x‖ := fun x => norm_pos_iff.2 (h0 x)
  have hac : ν ≪ volume := by
    intro s hs
    refine measure_null_of_locally_null s fun x _ => ?_
    obtain ⟨u, hu, hb⟩ := curve_loc γ (γ' x) x (‖γ' x‖ / 2) (hd x) (half_pos (hn x))
      (half_lt_self (hn x))
    refine ⟨s ∩ u, inter_mem_nhdsWithin s hu, ?_⟩
    have h1 := (hb (s ∩ u) inter_subset_right).1
    rw [measure_mono_null inter_subset_left hs, mul_zero] at h1
    rw [hap]
    exact le_antisymm h1 bot_le
  have : IsLocallyFiniteMeasure ν := by
    refine ⟨fun x => ?_⟩
    obtain ⟨u, hu, hb⟩ := curve_loc γ (γ' x) x (‖γ' x‖ / 2) (hd x) (half_pos (hn x))
      (half_lt_self (hn x))
    obtain ⟨r, hr, hru⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hu
    refine ⟨closedBall x r, closedBall_mem_nhds x hr, ?_⟩
    rw [hap]
    refine lt_of_le_of_lt (hb _ hru).1 ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  have hlim : ∀ x, Tendsto (fun r => ν (closedBall x r) / volume (closedBall x r)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal ‖γ' x‖)) := by
    intro x
    rw [ENNReal.tendsto_nhds ENNReal.ofReal_ne_top]
    intro ε hε
    set e : ℝ := min (‖γ' x‖ / 2) (min ε 1).toReal with he
    have hm1 : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hm0 : 0 < (min ε 1).toReal :=
      ENNReal.toReal_pos (lt_min hε one_pos).ne' hm1
    have he0 : 0 < e := lt_min (half_pos (hn x)) hm0
    have he1 : e < ‖γ' x‖ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hn x))
    have he2 : ENNReal.ofReal e ≤ ε :=
      (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
        ((ENNReal.ofReal_toReal hm1).le.trans (min_le_left _ _))
    obtain ⟨u, hu, hb⟩ := curve_loc γ (γ' x) x e (hd x) he0 he1
    obtain ⟨r0, hr0, hru⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hu
    filter_upwards [Ioc_mem_nhdsGT hr0] with r hr
    have hs : closedBall x r ⊆ u := (closedBall_subset_closedBall hr.2).trans hru
    have hv0 : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr.1).ne'
    have hvt : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    obtain ⟨b1, b2⟩ := hb _ hs
    rw [← hap] at b1 b2
    constructor
    · rw [ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hvt)]
      refine le_trans ?_ b2
      gcongr
      rw [ENNReal.ofReal_sub _ he0.le]
      gcongr
    · rw [ENNReal.div_le_iff hv0 hvt]
      refine b1.trans ?_
      gcongr
      rw [ENNReal.ofReal_add (norm_nonneg _) he0.le]
      gcongr
  have hrn : ν.rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal ‖γ' x‖ := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume] with x hx
    exact tendsto_nhds_unique hx (hlim x)
  have hfin : ν = volume.withDensity fun x => ENNReal.ofReal ‖γ' x‖ := by
    rw [← withDensity_congr_ae hrn, Measure.withDensity_rnDeriv_eq ν volume hac]
  rw [← hfin, hν, hm.map_comap]

/-- A weak derivative agrees almost everywhere with any locally integrable one. -/
theorem weak_unique (W : Set Pl) (hW : IsOpen W) (D E : Pl → ℝ)
    (hD : LocallyIntegrableOn D W volume) (hE : LocallyIntegrableOn E W volume)
    (h : ∀ v : Pl → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v → HasCompactSupport v →
      tsupport v ⊆ W → (∫ x, v x • (D x - E x)) = 0) :
    ∀ᵐ x ∂(volume : Measure Pl), x ∈ W → D x = E x := by
  have := hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure Pl))
    (f := fun x => D x - E x) (hD.sub hE) h
  filter_upwards [this] with x hx hxW
  exact sub_eq_zero.1 (hx hxW)

/-- Norm of the tangent of a graph. -/
theorem graph_strict (φ φ' : ℝ → ℝ) (x : ℝ) (h : HasStrictDerivAt φ (φ' x) x) :
    HasStrictDerivAt (fun t => (!₂[t, φ t] : Pl)) (!₂[1, φ' x] : Pl) x := by
  have h1 : HasStrictDerivAt (fun t => (![t, φ t] : Fin 2 → ℝ)) ![1, φ' x] x := by
    rw [hasStrictDerivAt_pi]
    intro i
    fin_cases i
    · exact hasStrictDerivAt_id x
    · exact h
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm :
    (Fin 2 → ℝ) →L[ℝ] Pl).hasStrictFDerivAt.comp_hasStrictDerivAt x h1

theorem graph_closed (φ : ℝ → ℝ) (h : Continuous φ) :
    Topology.IsClosedEmbedding (fun t => (!₂[t, φ t] : Pl)) := by
  have hc : Continuous (fun t => (!₂[t, φ t] : Pl)) := by
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_id
    · exact h
  have hp : Continuous (fun p : Pl => p 0) := by fun_prop
  exact Function.LeftInverse.isClosedEmbedding (f := fun p : Pl => p 0) (fun t => by simp) hp hc

/-- Shear coordinates of an epigraph. -/
noncomputable def shear (φ : ℝ → ℝ) (p : ℝ × ℝ) : Pl := !₂[p.1, φ p.1 + p.2]

theorem shear_zero (φ : ℝ → ℝ) (p : ℝ × ℝ) : shear φ p 0 = p.1 := by simp [shear]

theorem shear_one (φ : ℝ → ℝ) (p : ℝ × ℝ) : shear φ p 1 = φ p.1 + p.2 := by simp [shear]

theorem shear_cont (φ : ℝ → ℝ) (h : Continuous φ) : Continuous (shear φ) := by
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact (h.comp continuous_fst).add continuous_snd

theorem shear_closed (φ : ℝ → ℝ) (h : Continuous φ) :
    Topology.IsClosedEmbedding (shear φ) := by
  have h0 : Continuous (fun p : Pl => p 0) := by fun_prop
  have h1 : Continuous (fun p : Pl => p 1) := by fun_prop
  refine Function.LeftInverse.isClosedEmbedding
    (f := fun z : Pl => ((z 0, z 1 - φ (z 0)) : ℝ × ℝ)) (fun p => ?_)
    (h0.prodMk (h1.sub (h.comp h0))) (shear_cont φ h)
  simp [shear_zero, shear_one]

theorem shear_mp (φ : ℝ → ℝ) (h : Continuous φ) :
    MeasurePreserving (shear φ) volume volume := by
  have h1 : MeasurePreserving (fun p : ℝ × ℝ => (p.1, φ p.1 + p.2)) volume volume := by
    refine (MeasurePreserving.id volume).skew_product (g := fun x t => φ x + t) ?_ ?_
    · exact ((h.comp continuous_fst).add continuous_snd).measurable
    · exact ae_of_all _ fun x => (measurePreserving_add_left volume (φ x)).map_eq
  have h2 := (volume_preserving_finTwoArrow ℝ).symm
  have h3 := (PiLp.volume_preserving_toLp (Fin 2)).comp (h2.comp h1)
  exact h3

/-- Divergence theorem on an epigraph, for compactly supported fields. -/
theorem div_epi (φ φ' : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ')
    (F G : Pl → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (sF : HasCompactSupport F) (sG : HasCompactSupport G) :
    (∫ z in {z : Pl | φ (z 0) < z 1},
      (fderiv ℝ F z (PiLp.single 2 0 1) + fderiv ℝ G z (PiLp.single 2 1 1))) =
      ∫ x, (φ' x * F (!₂[x, φ x]) - G (!₂[x, φ x])) := by
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have emb := shear_closed φ cφ
  have cS := shear_cont φ cφ
  have dF : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have dG : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have pre : shear φ ⁻¹' {z : Pl | φ (z 0) < z 1} = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext p
    simp [shear_zero, shear_one]
  rw [← (shear_mp φ cφ).setIntegral_preimage_emb emb.measurableEmbedding, pre]
  let F0 : ℝ × ℝ → ℝ := fun p => fderiv ℝ F (shear φ p) (PiLp.single 2 0 1)
  let F1 : ℝ × ℝ → ℝ := fun p => fderiv ℝ F (shear φ p) (PiLp.single 2 1 1)
  let G1 : ℝ × ℝ → ℝ := fun p => fderiv ℝ G (shear φ p) (PiLp.single 2 1 1)
  have sdF : HasCompactSupport (fun p => fderiv ℝ F (shear φ p)) :=
    (sF.fderiv (𝕜 := ℝ)).comp_isClosedEmbedding emb
  have sdG : HasCompactSupport (fun p => fderiv ℝ G (shear φ p)) :=
    (sG.fderiv (𝕜 := ℝ)).comp_isClosedEmbedding emb
  have cF0 : Continuous F0 := (dF.comp cS).clm_apply continuous_const
  have cF1 : Continuous F1 := (dF.comp cS).clm_apply continuous_const
  have cG1 : Continuous G1 := (dG.comp cS).clm_apply continuous_const
  have sF0 : HasCompactSupport F0 := sdF.mono' fun p hp => by
    apply subset_tsupport
    intro h0
    apply hp
    have h1 : fderiv ℝ F (shear φ p) = 0 := h0
    simp only [F0, h1]
    rfl
  have sF1 : HasCompactSupport F1 := sdF.mono' fun p hp => by
    apply subset_tsupport
    intro h0
    apply hp
    have h1 : fderiv ℝ F (shear φ p) = 0 := h0
    simp only [F1, h1]
    rfl
  have sG1 : HasCompactSupport G1 := sdG.mono' fun p hp => by
    apply subset_tsupport
    intro h0
    apply hp
    have h1 : fderiv ℝ G (shear φ p) = 0 := h0
    simp only [G1, h1]
    rfl
  let A : ℝ × ℝ → ℝ := fun p => F0 p + φ' p.1 * F1 p
  let B : ℝ × ℝ → ℝ := fun p => G1 p - φ' p.1 * F1 p
  have cφ1 : Continuous fun p : ℝ × ℝ => φ' p.1 := hc.comp continuous_fst
  have iA : Integrable A := (cF0.add (cφ1.mul cF1)).integrable_of_hasCompactSupport
    (sF0.add sF1.mul_left)
  have iB : Integrable B := (cG1.sub (cφ1.mul cF1)).integrable_of_hasCompactSupport
    (sG1.sub sF1.mul_left)
  -- derivatives along the coordinate lines
  have dv : ∀ (x t : ℝ), HasDerivAt (fun x => shear φ (x, t))
      ((PiLp.single 2 0 1 : Pl) + φ' x • (PiLp.single 2 1 1 : Pl)) x := by
    intro x t
    have h1 : HasDerivAt (fun x => (![x, φ x + t] : Fin 2 → ℝ)) ![1, φ' x] x := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hasDerivAt_id x
      · exact (hφ x).add_const t
    have h2 := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm :
      (Fin 2 → ℝ) →L[ℝ] Pl).hasFDerivAt.comp_hasDerivAt x h1
    have h3 : (PiLp.single 2 0 1 : Pl) + φ' x • (PiLp.single 2 1 1 : Pl) = !₂[1, φ' x] := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp
    rw [h3]
    exact h2
  have dt : ∀ (x t : ℝ), HasDerivAt (fun t => shear φ (x, t)) (PiLp.single 2 1 1 : Pl) t := by
    intro x t
    have h1 : HasDerivAt (fun t => (![x, φ x + t] : Fin 2 → ℝ)) ![0, 1] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hasDerivAt_const t x
      · exact (hasDerivAt_id t).const_add (φ x)
    have h2 := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm :
      (Fin 2 → ℝ) →L[ℝ] Pl).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : (PiLp.single 2 1 1 : Pl) = !₂[0, 1] := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp
    rw [h3]
    exact h2
  have hFd : ∀ z, HasFDerivAt F (fderiv ℝ F z) z := fun z =>
    (hF.differentiable one_ne_zero z).hasFDerivAt
  have hGd : ∀ z, HasFDerivAt G (fderiv ℝ G z) z := fun z =>
    (hG.differentiable one_ne_zero z).hasFDerivAt
  have ex : ∀ x t, HasDerivAt (fun x => F (shear φ (x, t))) (A (x, t)) x := by
    intro x t
    have := (hFd (shear φ (x, t))).comp_hasDerivAt x (dv x t)
    have e : A (x, t) = fderiv ℝ F (shear φ (x, t))
        ((PiLp.single 2 0 1 : Pl) + φ' x • (PiLp.single 2 1 1 : Pl)) := by
      rw [map_add, map_smul, smul_eq_mul]
    rw [e]
    exact this
  have et : ∀ x t, HasDerivAt (fun t => G (shear φ (x, t)) - φ' x * F (shear φ (x, t)))
      (B (x, t)) t := by
    intro x t
    exact ((hGd (shear φ (x, t))).comp_hasDerivAt t (dt x t)).sub
      (((hFd (shear φ (x, t))).comp_hasDerivAt t (dt x t)).const_mul (φ' x))
  have embx : ∀ t, Topology.IsClosedEmbedding (fun x : ℝ => ((x, t) : ℝ × ℝ)) := fun t =>
    Function.LeftInverse.isClosedEmbedding (f := Prod.fst) (fun x => rfl) continuous_fst
      (by fun_prop)
  have embt : ∀ x, Topology.IsClosedEmbedding (fun t : ℝ => ((x, t) : ℝ × ℝ)) := fun x =>
    Function.LeftInverse.isClosedEmbedding (f := Prod.snd) (fun t => rfl) continuous_snd
      (by fun_prop)
  have I1 : ∀ t, ∫ x, A (x, t) = 0 := by
    intro t
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x => ex x t) ?_ ?_
    · exact ((cF0.add (cφ1.mul cF1)).comp (embx t).continuous).integrable_of_hasCompactSupport
        ((sF0.add sF1.mul_left).comp_isClosedEmbedding (embx t))
    · exact ((hF.continuous.comp cS).comp (embx t).continuous).integrable_of_hasCompactSupport
        ((sF.comp_isClosedEmbedding emb).comp_isClosedEmbedding (embx t))
  have I2 : ∀ x, ∫ t in Ioi (0 : ℝ), B (x, t) = φ' x * F (!₂[x, φ x]) - G (!₂[x, φ x]) := by
    intro x
    have sK : HasCompactSupport (fun t => G (shear φ (x, t)) - φ' x * F (shear φ (x, t))) :=
      ((sG.comp_isClosedEmbedding emb).comp_isClosedEmbedding (embt x)).sub
        (((sF.comp_isClosedEmbedding emb).comp_isClosedEmbedding (embt x)).mul_left)
    have hlim : Tendsto (fun t => G (shear φ (x, t)) - φ' x * F (shear φ (x, t))) atTop
        (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      have h1 := hasCompactSupport_iff_eventuallyEq.1 sK
      have h2 : (atTop : Filter ℝ) ≤ cocompact ℝ := atTop_le_cocompact
      rw [Filter.coclosedCompact_eq_cocompact] at h1
      filter_upwards [h2 h1] with t ht
      exact ht.symm
    have := integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun t => G (shear φ (x, t)) - φ' x * F (shear φ (x, t)))
      (f' := fun t => B (x, t)) (a := 0) (m := 0)
      (et x 0).continuousAt.continuousWithinAt (fun t _ => et x t)
      (((cG1.sub (cφ1.mul cF1)).comp (embt x).continuous).integrable_of_hasCompactSupport
        ((sG1.sub sF1.mul_left).comp_isClosedEmbedding (embt x))).integrableOn hlim
    rw [this]
    simp [shear]
  have split : ∀ p : ℝ × ℝ, F0 p + G1 p = A p + B p := by
    intro p
    simp only [A, B]
    ring
  calc ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), (F0 p + G1 p)
      = ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), (A p + B p) := by simp_rw [split]
    _ = (∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), A p) +
          ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), B p :=
        integral_add iA.integrableOn iB.integrableOn
    _ = 0 + ∫ x, (φ' x * F (!₂[x, φ x]) - G (!₂[x, φ x])) := by
        congr 1
        · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
            integral_prod_symm]
          · simp [I1]
          · have := iA.integrableOn (s := (univ : Set ℝ) ×ˢ Ioi (0 : ℝ))
            rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
              Measure.restrict_univ] at this
            exact this
        · rw [Measure.volume_eq_prod, setIntegral_prod _ iB.integrableOn, setIntegral_univ]
          simp_rw [I2]
    _ = _ := zero_add _

/-- The one-dimensional kernel constant. -/
noncomputable def Ck : ℝ≥0∞ := ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s|) ^ (-(3 / 2) : ℝ))

theorem Ck_lt : Ck < ∞ := by
  have := finite_integral_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)
  simpa [Ck, Real.norm_eq_abs] using this

theorem ker_scale (x r : ℝ) (hr : 0 < r) :
    (∫⁻ y : ℝ, ENNReal.ofReal ((1 + |x - y| / r) ^ (-(3 / 2) : ℝ))) = ENNReal.ofReal r * Ck := by
  have hm : Measurable fun s : ℝ => ENNReal.ofReal ((1 + |s|) ^ (-(3 / 2) : ℝ)) := by
    fun_prop
  have h1 : (∫⁻ y : ℝ, ENNReal.ofReal ((1 + |x - y| / r) ^ (-(3 / 2) : ℝ))) =
      ∫⁻ y : ℝ, ENNReal.ofReal ((1 + |r⁻¹ * y|) ^ (-(3 / 2) : ℝ)) := by
    rw [← lintegral_add_left_eq_self (μ := volume)
      (fun y : ℝ => ENNReal.ofReal ((1 + |x - y| / r) ^ (-(3 / 2) : ℝ))) x]
    refine lintegral_congr fun y => ?_
    have : |x - (x + y)| / r = |r⁻¹ * y| := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hr), show x - (x + y) = -y by ring, abs_neg]
      field_simp
    rw [this]
  have h2 := Real.map_volume_mul_left (inv_ne_zero hr.ne')
  rw [h1, ← lintegral_map (f := fun s : ℝ => ENNReal.ofReal ((1 + |s|) ^ (-(3 / 2) : ℝ))) hm
    (measurable_const_mul r⁻¹), h2, lintegral_smul_measure, inv_inv, abs_of_pos hr, smul_eq_mul, Ck]

/-- Fractional seminorm bound from a one-sided kernel bound. -/
theorem frac_bound (h κ ρ : ℝ → ℝ) (hκ : Measurable κ) (hρ : Measurable ρ)
    (hκ0 : ∀ x, 0 ≤ κ x) (hρ0 : ∀ x, 0 < ρ x)
    (H : ∀ x y, |x| ≤ |y| → (h x - h y) ^ 2 / (x - y) ^ 2 ≤
      κ x / ρ x ^ 2 * (1 + |x - y| / ρ x) ^ (-(3 / 2) : ℝ)) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((h x - h y) ^ 2 / (x - y) ^ 2)) ≤
      2 * (Ck * ∫⁻ x, ENNReal.ofReal (κ x / ρ x)) := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (κ x / ρ x ^ 2 * (1 + |x - y| / ρ x) ^ (-(3 / 2) : ℝ))
  have mK : Measurable (Function.uncurry K) := by
    unfold K Function.uncurry
    fun_prop
  have hK : (∫⁻ x, ∫⁻ y, K x y) = Ck * ∫⁻ x, ENNReal.ofReal (κ x / ρ x) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    have h0 : 0 ≤ κ x / ρ x ^ 2 := div_nonneg (hκ0 x) (sq_nonneg _)
    simp only [K]
    simp_rw [ENNReal.ofReal_mul h0]
    rw [lintegral_const_mul _ (by fun_prop), ker_scale x (ρ x) (hρ0 x), ← mul_assoc,
      ← ENNReal.ofReal_mul h0, mul_comm]
    congr 2
    have := (hρ0 x).ne'
    field_simp
  have hle : ∀ x y, ENNReal.ofReal ((h x - h y) ^ 2 / (x - y) ^ 2) ≤ K x y + K y x := by
    intro x y
    rcases le_total |x| |y| with hxy | hxy
    · exact (ENNReal.ofReal_le_ofReal (H x y hxy)).trans le_self_add
    · have := H y x hxy
      rw [show (h y - h x) ^ 2 = (h x - h y) ^ 2 by ring,
        show (y - x) ^ 2 = (x - y) ^ 2 by ring] at this
      exact (ENNReal.ofReal_le_ofReal this).trans le_add_self
  calc (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((h x - h y) ^ 2 / (x - y) ^ 2))
      ≤ ∫⁻ x, ∫⁻ y, (K x y + K y x) :=
        lintegral_mono fun x => lintegral_mono fun y => hle x y
    _ = (∫⁻ x, ∫⁻ y, K x y) + ∫⁻ x, ∫⁻ y, K y x := by
        have e1 : (fun x => ∫⁻ y, (K x y + K y x)) =
            fun x => (∫⁻ y, K x y) + ∫⁻ y, K y x :=
          funext fun x => lintegral_add_left (mK.comp measurable_prodMk_left) _
        rw [e1]
        exact lintegral_add_left mK.lintegral_prod_right' _
    _ = 2 * (Ck * ∫⁻ x, ENNReal.ofReal (κ x / ρ x)) := by
        rw [lintegral_lintegral_swap (f := fun x y => K y x)
          (mK.comp measurable_swap).aemeasurable, hK, two_mul]

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-- The weight `√(1+t²)`. -/
noncomputable def rho (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2)

theorem rho_sq (t : ℝ) : rho t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)

theorem rho_pos (t : ℝ) : 0 < rho t := Real.sqrt_pos.2 (by positivity)

theorem one_le_rho (t : ℝ) : 1 ≤ rho t := by
  have := rho_sq t
  nlinarith [rho_pos t, sq_nonneg t]

theorem abs_le_rho (t : ℝ) : |t| ≤ rho t :=
  abs_le_of_sq_le_sq (by rw [rho_sq]; linarith) (rho_pos t).le

theorem rho_deriv (t : ℝ) : HasDerivAt rho (t / rho t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have h2 := h1.sqrt (by positivity)
  refine h2.congr_deriv ?_
  rw [mul_div_mul_left _ _ two_ne_zero]
  rfl

/-- Families of functions of size `ρ^n` whose derivatives have size `ρ^(n-1)`, uniformly. -/
def Cl (S : Set (ℝ × ℝ)) (n : ℤ) (f : ℝ × ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ S, ∀ t, ∃ d, HasDerivAt (f i) d t ∧
    |f i t| ≤ C * rho t ^ n ∧ |d| ≤ C * rho t ^ (n - 1)

variable {S : Set (ℝ × ℝ)} {n m : ℤ} {f g : ℝ × ℝ → ℝ → ℝ}

theorem rz (t : ℝ) (n : ℤ) : 0 < rho t ^ n := zpow_pos (rho_pos t) n

theorem Cl.add (hf : Cl S n f) (hg : Cl S n g) : Cl S n (fun i t => f i t + g i t) := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨D, hD, h2⟩ := hg
  refine ⟨C + D, by positivity, fun i hi t => ?_⟩
  obtain ⟨d, a1, a2, a3⟩ := h1 i hi t
  obtain ⟨e, b1, b2, b3⟩ := h2 i hi t
  refine ⟨d + e, a1.add b1, ?_, ?_⟩
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add a2 b2)
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add a3 b3)

theorem Cl.mul (hf : Cl S n f) (hg : Cl S m g) : Cl S (n + m) (fun i t => f i t * g i t) := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨D, hD, h2⟩ := hg
  refine ⟨2 * (C * D), by positivity, fun i hi t => ?_⟩
  obtain ⟨d, a1, a2, a3⟩ := h1 i hi t
  obtain ⟨e, b1, b2, b3⟩ := h2 i hi t
  have r0 := (rho_pos t).ne'
  have p1 := (rz t n).le
  have p2 := (rz t m).le
  have p3 := (rz t (n - 1)).le
  have p4 := (rz t (m - 1)).le
  refine ⟨d * g i t + f i t * e, a1.mul b1, ?_, ?_⟩
  · rw [abs_mul, zpow_add₀ r0]
    have := mul_le_mul a2 b2 (abs_nonneg _) (by positivity)
    have h3 : 0 ≤ C * D * (rho t ^ n * rho t ^ m) := by positivity
    nlinarith
  · have e1 : rho t ^ (n - 1) * rho t ^ m = rho t ^ (n + m - 1) := by
      rw [← zpow_add₀ r0]
      congr 1
      ring
    have e2 : rho t ^ n * rho t ^ (m - 1) = rho t ^ (n + m - 1) := by
      rw [← zpow_add₀ r0]
      congr 1
      ring
    have q1 := mul_le_mul a3 b2 (abs_nonneg _) (by positivity)
    have q2 := mul_le_mul a2 b3 (abs_nonneg _) (by positivity)
    calc |d * g i t + f i t * e| ≤ |d| * |g i t| + |f i t| * |e| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ C * rho t ^ (n - 1) * (D * rho t ^ m) + C * rho t ^ n * (D * rho t ^ (m - 1)) :=
          add_le_add q1 q2
      _ = C * D * (rho t ^ (n - 1) * rho t ^ m) + C * D * (rho t ^ n * rho t ^ (m - 1)) := by
          ring
      _ = 2 * (C * D) * rho t ^ (n + m - 1) := by
          rw [e1, e2]
          ring

theorem Cl.const (c : ℝ × ℝ → ℝ) (C : ℝ) (h : ∀ i ∈ S, |c i| ≤ C) :
    Cl S 0 (fun i _ => c i) := by
  refine ⟨|C|, abs_nonneg _, fun i hi t => ⟨0, hasDerivAt_const t (c i), ?_, ?_⟩⟩
  · simpa using (h i hi).trans (le_abs_self C)
  · rw [abs_zero]
    exact mul_nonneg (abs_nonneg _) (rz t _).le

theorem Cl.mono (hf : Cl S n f) (h : n ≤ m) : Cl S m f := by
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨C, hC, fun i hi t => ?_⟩
  obtain ⟨d, a1, a2, a3⟩ := h1 i hi t
  exact ⟨d, a1, a2.trans (by gcongr; exact one_le_rho t),
    a3.trans (by gcongr; exact one_le_rho t)⟩

theorem Cl.congr (hf : Cl S n f) (h : ∀ i ∈ S, ∀ t, f i t = g i t) : Cl S n g := by
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨C, hC, fun i hi t => ?_⟩
  have : f i = g i := funext (h i hi)
  rw [← this]
  exact h1 i hi t

theorem Cl.inv (hf : Cl S n f) (c : ℝ) (hc : 0 < c) (h : ∀ i ∈ S, ∀ t, c * rho t ^ n ≤ f i t) :
    Cl S (-n) (fun i t => (f i t)⁻¹) := by
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨c⁻¹ + C * c⁻¹ ^ 2, by positivity, fun i hi t => ?_⟩
  obtain ⟨d, a1, a2, a3⟩ := h1 i hi t
  have p := rz t n
  have r0 := (rho_pos t).ne'
  have hl := h i hi t
  have hf0 : 0 < f i t := lt_of_lt_of_le (by positivity) hl
  have hi' : (f i t)⁻¹ ≤ c⁻¹ * rho t ^ (-n) := by
    rw [zpow_neg, ← mul_inv]
    exact inv_anti₀ (by positivity) hl
  refine ⟨_, a1.inv hf0.ne', ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.2 hf0)]
    refine hi'.trans ?_
    have := rz t (-n)
    have h3 : 0 ≤ C * c⁻¹ ^ 2 * rho t ^ (-n) := by positivity
    rw [add_mul]
    linarith
  · have e1 : rho t ^ (n - 1) * (rho t ^ (-n)) ^ 2 = rho t ^ (-n - 1) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ r0]
      congr 1
      push_cast
      ring
    have h2 : |-d / f i t ^ 2| = |d| * (f i t)⁻¹ ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < f i t ^ 2), div_eq_mul_inv, inv_pow]
    rw [h2]
    have h4 : (f i t)⁻¹ ^ 2 ≤ (c⁻¹ * rho t ^ (-n)) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 hf0.le) hi' 2
    calc |d| * (f i t)⁻¹ ^ 2 ≤ C * rho t ^ (n - 1) * (c⁻¹ * rho t ^ (-n)) ^ 2 :=
          mul_le_mul a3 h4 (by positivity) (by have := rz t (n - 1); positivity)
      _ = C * c⁻¹ ^ 2 * (rho t ^ (n - 1) * (rho t ^ (-n)) ^ 2) := by ring
      _ = C * c⁻¹ ^ 2 * rho t ^ (-n - 1) := by rw [e1]
      _ ≤ (c⁻¹ + C * c⁻¹ ^ 2) * rho t ^ (-n - 1) := by
          have := rz t (-n - 1)
          have h3 : 0 ≤ c⁻¹ * rho t ^ (-n - 1) := by positivity
          rw [add_mul]
          linarith

theorem Cl.sqrt (hf : Cl S 0 f) (c : ℝ) (hc : 0 < c) (h : ∀ i ∈ S, ∀ t, c ≤ f i t) :
    Cl S 0 (fun i t => Real.sqrt (f i t)) := by
  obtain ⟨C, hC, h1⟩ := hf
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  refine ⟨(1 + C) + C * (Real.sqrt c)⁻¹, by positivity, fun i hi t => ?_⟩
  obtain ⟨d, a1, a2, a3⟩ := h1 i hi t
  have hl := h i hi t
  have hf0 : 0 < f i t := hc.trans_le hl
  have hs : Real.sqrt c ≤ Real.sqrt (f i t) := Real.sqrt_le_sqrt hl
  refine ⟨_, a1.sqrt hf0.ne', ?_, ?_⟩
  · rw [zpow_zero, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)] at *
    have h2 : Real.sqrt (f i t) ≤ 1 + C := by
      rw [Real.sqrt_le_left (by positivity)]
      have := (le_abs_self _).trans a2
      nlinarith
    have : 0 ≤ C * (Real.sqrt c)⁻¹ := by positivity
    linarith
  · have p := rz t (0 - 1)
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (f i t)), div_eq_mul_inv]
    have h3 : (2 * Real.sqrt (f i t))⁻¹ ≤ (Real.sqrt c)⁻¹ := by
      apply inv_anti₀ hsc
      linarith
    calc |d| * (2 * Real.sqrt (f i t))⁻¹ ≤ C * rho t ^ (0 - 1 : ℤ) * (Real.sqrt c)⁻¹ :=
          mul_le_mul a3 h3 (by positivity) (by positivity)
      _ ≤ _ := by
          have h5 : 0 ≤ (1 + C) * rho t ^ (0 - 1 : ℤ) := by positivity
          have h6 : C * rho t ^ (0 - 1 : ℤ) * (Real.sqrt c)⁻¹ =
              C * (Real.sqrt c)⁻¹ * rho t ^ (0 - 1 : ℤ) := by ring
          rw [h6, add_mul]
          exact le_add_of_nonneg_left h5

theorem Cl.crho : Cl S 1 (fun _ t => rho t) := by
  refine ⟨1, zero_le_one, fun i _ t => ⟨_, rho_deriv t, ?_, ?_⟩⟩
  · rw [zpow_one, one_mul, abs_of_pos (rho_pos t)]
  · rw [sub_self, zpow_zero, mul_one, abs_div, abs_of_pos (rho_pos t), div_le_one (rho_pos t)]
    exact abs_le_rho t

theorem Cl.cid : Cl S 1 (fun _ t => t) := by
  refine ⟨1, zero_le_one, fun i _ t => ⟨_, hasDerivAt_id t, ?_, ?_⟩⟩
  · rw [zpow_one, one_mul]
    exact abs_le_rho t
  · simp

/-- A function with bounded start and derivative of class `0` has class `1`. -/
theorem Cl.prim (hg : Cl S 0 g) (c : ℝ) (h0 : ∀ i ∈ S, |f i 0| ≤ c)
    (h : ∀ i ∈ S, ∀ t, HasDerivAt (f i) (g i t) t) : Cl S 1 f := by
  obtain ⟨C, hC, h1⟩ := hg
  refine ⟨|c| + C, by positivity, fun i hi t => ⟨g i t, h i hi t, ?_, ?_⟩⟩
  · have hb : ∀ x ∈ (univ : Set ℝ), ‖g i x‖ ≤ C := fun x _ => by
      obtain ⟨d, _, a2, _⟩ := h1 i hi x
      simpa using a2
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (h i hi x).hasDerivWithinAt) hb (mem_univ 0) (mem_univ t)
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
    have h3 := abs_sub_abs_le_abs_sub (f i t) (f i 0)
    have h4 := (h0 i hi).trans (le_abs_self c)
    have h5 := abs_le_rho t
    have h6 := one_le_rho t
    rw [zpow_one]
    nlinarith [abs_nonneg c]
  · obtain ⟨d, _, a2, _⟩ := h1 i hi t
    rw [sub_self, zpow_zero, mul_one] at *
    exact a2.trans (le_add_of_nonneg_left (abs_nonneg c))

/-- A function with derivative of size `ρ^(-2)` is of class `0`. -/
theorem Cl.prim0 (c C : ℝ) (hC : 0 ≤ C) (d : ℝ × ℝ → ℝ → ℝ) (h0 : ∀ i ∈ S, |f i 0| ≤ c)
    (h : ∀ i ∈ S, ∀ t, HasDerivAt (f i) (d i t) t)
    (hd : ∀ i ∈ S, ∀ t, |d i t| ≤ C * (1 / (1 + t ^ 2))) : Cl S 0 f := by
  refine ⟨|c| + C * 2, by positivity, fun i hi t => ⟨d i t, h i hi t, ?_, ?_⟩⟩
  · have m1 : Monotone fun t => C * Real.arctan t - f i t := by
      refine monotone_of_hasDerivAt_nonneg
        (fun x => ((Real.hasDerivAt_arctan x).const_mul C).sub (h i hi x)) fun x => ?_
      have := (abs_le.1 (hd i hi x)).2
      simpa using this
    have m2 : Monotone fun t => C * Real.arctan t + f i t := by
      refine monotone_of_hasDerivAt_nonneg
        (fun x => ((Real.hasDerivAt_arctan x).const_mul C).add (h i hi x)) fun x => ?_
      have := (abs_le.1 (hd i hi x)).1
      show 0 ≤ C * (1 / (1 + x ^ 2)) + d i x
      linarith
    have b1 := Real.arctan_lt_pi_div_two t
    have b2 := Real.neg_pi_div_two_lt_arctan t
    have b3 := Real.pi_le_four
    have b4 : C * Real.arctan t ≤ C * 2 := mul_le_mul_of_nonneg_left (by linarith) hC
    have b5 : C * (-2) ≤ C * Real.arctan t := mul_le_mul_of_nonneg_left (by linarith) hC
    have h4 := abs_le.1 ((h0 i hi).trans (le_abs_self c))
    rw [zpow_zero, mul_one, abs_le]
    rcases le_total 0 t with ht | ht
    · have c1 := m1 ht
      have c2 := m2 ht
      simp only [Real.arctan_zero, mul_zero] at c1 c2
      constructor <;> linarith [h4.1, h4.2]
    · have c1 := m1 ht
      have c2 := m2 ht
      simp only [Real.arctan_zero, mul_zero] at c1 c2
      constructor <;> linarith [h4.1, h4.2]
  · refine (hd i hi t).trans ?_
    rw [← rho_sq, one_div, ← zpow_natCast, ← zpow_neg]
    have h1 : rho t ^ (-((2 : ℕ) : ℤ)) ≤ rho t ^ (0 - 1 : ℤ) :=
      zpow_le_zpow_right₀ (one_le_rho t) (by norm_num)
    have h2 := rz t (0 - 1)
    have h3 : 0 ≤ |c| * rho t ^ (0 - 1 : ℤ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hC]

theorem Cl.logc (hf : Cl S 2 f) (c : ℝ) (hc : 0 < c) (h : ∀ i ∈ S, ∀ t, c * rho t ^ 2 ≤ f i t) :
    Cl S 1 (fun i t => Real.log (f i t)) := by
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨(C + c⁻¹ + 2) + C * c⁻¹, by positivity, fun i hi t => ?_⟩
  obtain ⟨d, a1, a2, a3⟩ := h1 i hi t
  have hl := h i hi t
  have r1 := one_le_rho t
  have hf0 : 0 < f i t := lt_of_lt_of_le (by positivity) hl
  refine ⟨_, a1.log hf0.ne', ?_, ?_⟩
  · have r2 : Real.log (rho t) ≤ rho t := (Real.log_le_sub_one_of_pos (rho_pos t)).trans (by linarith)
    have r3 : 0 ≤ Real.log (rho t) := Real.log_nonneg r1
    have e2 : Real.log (c * rho t ^ 2) = Real.log c + 2 * Real.log (rho t) := by
      rw [Real.log_mul hc.ne' (by positivity), Real.log_pow]
      push_cast
      ring
    have l1 := Real.log_le_log (by positivity) hl
    have a2' : f i t ≤ (C + 1) * rho t ^ 2 := by
      have := (le_abs_self _).trans a2
      have h5 : rho t ^ (2 : ℤ) = rho t ^ 2 := by norm_cast
      rw [h5] at this
      nlinarith [sq_nonneg (rho t)]
    have l2 := Real.log_le_log hf0 a2'
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at l2
    push_cast at l2
    have l3 : Real.log (C + 1) ≤ C := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < C + 1)
      linarith
    have l4 : -Real.log c ≤ c⁻¹ := by
      rw [← Real.log_inv]
      have := Real.log_le_sub_one_of_pos (inv_pos.2 hc)
      linarith
    have l5 : 0 < c⁻¹ := inv_pos.2 hc
    rw [e2] at l1
    have l6 : 0 ≤ C * c⁻¹ * rho t := by have := rho_pos t; positivity
    have l7 : C + c⁻¹ ≤ (C + c⁻¹) * rho t := le_mul_of_one_le_right (by positivity) r1
    rw [zpow_one, abs_le]
    constructor <;> nlinarith
  · have h5 : rho t ^ (2 - 1 : ℤ) = rho t := by norm_num
    rw [h5] at a3
    rw [sub_self, zpow_zero, mul_one, abs_div, abs_of_pos hf0, div_le_iff₀ hf0]
    have h6 : rho t ≤ rho t ^ 2 := by nlinarith
    have h7 : C * rho t ≤ C * c⁻¹ * (c * rho t ^ 2) := by
      have : C * c⁻¹ * (c * rho t ^ 2) = C * rho t ^ 2 := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h6 hC
    have h8 : C * c⁻¹ * (c * rho t ^ 2) ≤ C * c⁻¹ * f i t :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    have h9 : 0 ≤ (C + c⁻¹ + 2) * f i t := by positivity
    rw [add_mul]
    linarith

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-- Parameters: slope `a ∈ [0,1]` and half-angle `δ ∈ (0,1/10]`. -/
def S0 : Set (ℝ × ℝ) := {i | (0 ≤ i.1 ∧ i.1 ≤ 1) ∧ 0 < i.2 ∧ i.2 ≤ 1 / 10}

noncomputable def tau (t : ℝ) : ℝ := t * (rho t)⁻¹
noncomputable def lam2 (i : ℝ × ℝ) : ℝ := 1 + i.1 ^ 2
noncomputable def ww (i : ℝ × ℝ) (t : ℝ) : ℝ := (1 + -(i.1 * i.2) * tau t)⁻¹
noncomputable def kap (i : ℝ × ℝ) (t : ℝ) : ℝ := lam2 i * (tau t * ww i t)
noncomputable def qq (i : ℝ × ℝ) (t : ℝ) : ℝ := i.1 + i.2 * kap i t
noncomputable def eta (i : ℝ × ℝ) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, kap i x
noncomputable def ph (i : ℝ × ℝ) (t : ℝ) : ℝ := i.1 * t + i.2 * eta i t
noncomputable def y1 (i : ℝ × ℝ) (t : ℝ) : ℝ := kap i t * (t - i.1) - eta i t
noncomputable def DD (i : ℝ × ℝ) (t : ℝ) : ℝ := (t - i.1) ^ 2 + (ph i t + 1) ^ 2

theorem tau_sq (t : ℝ) : tau t ^ 2 = 1 - (rho t)⁻¹ ^ 2 := by
  have h := rho_sq t
  have h0 := (rho_pos t).ne'
  unfold tau
  field_simp
  linarith

theorem abs_tau (t : ℝ) : |tau t| ≤ 1 := by
  rw [tau, abs_mul, abs_of_pos (inv_pos.2 (rho_pos t)), ← div_eq_mul_inv, div_le_one (rho_pos t)]
  exact abs_le_rho t

theorem tau_deriv (t : ℝ) : HasDerivAt tau ((rho t)⁻¹ ^ 3) t := by
  have h0 := (rho_pos t).ne'
  have h := (hasDerivAt_id t).mul ((rho_deriv t).inv h0)
  refine h.congr_deriv ?_
  show (1 : ℝ) * (rho t)⁻¹ + t * (-(t / rho t) / rho t ^ 2) = (rho t)⁻¹ ^ 3
  have h2 := rho_sq t
  field_simp
  linarith

theorem Cl.rinv {S : Set (ℝ × ℝ)} : Cl S (-1) (fun _ t => (rho t)⁻¹) :=
  Cl.crho.inv 1 one_pos fun _ _ t => by simp

theorem Cl.ctau {S : Set (ℝ × ℝ)} : Cl S 0 (fun _ t => tau t) :=
  (Cl.cid.mul Cl.rinv).mono (by norm_num)

theorem cA : Cl S0 0 (fun i _ => i.1) :=
  Cl.const _ 1 fun i hi => by rw [abs_of_nonneg hi.1.1]; exact hi.1.2

theorem cD : Cl S0 0 (fun i _ => i.2) :=
  Cl.const _ 1 fun i hi => by rw [abs_of_pos hi.2.1]; linarith [hi.2.2]

theorem cN (c : ℝ) : Cl S0 0 (fun _ _ => c) := Cl.const _ |c| fun _ _ => le_rfl

theorem lam2_ge (i : ℝ × ℝ) : 1 ≤ lam2 i := by
  unfold lam2
  nlinarith [sq_nonneg i.1]

theorem lam2_le {i : ℝ × ℝ} (hi : i ∈ S0) : lam2 i ≤ 2 := by
  have h1 := hi.1.1
  have h2 := hi.1.2
  unfold lam2
  nlinarith

theorem cL : Cl S0 0 (fun i _ => lam2 i) :=
  Cl.const _ 2 fun i hi => by
    rw [abs_of_pos (by linarith [lam2_ge i])]
    exact lam2_le hi

theorem den_ge {i : ℝ × ℝ} (hi : i ∈ S0) (t : ℝ) : 9 / 10 ≤ 1 + -(i.1 * i.2) * tau t := by
  have h1 : |i.1 * i.2 * tau t| ≤ 1 / 10 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hi.1.1, abs_of_pos hi.2.1]
    have h2 : i.1 * i.2 ≤ 1 / 10 := by nlinarith [hi.1.1, hi.1.2, hi.2.1, hi.2.2]
    have h3 : 0 ≤ i.1 * i.2 := mul_nonneg hi.1.1 hi.2.1.le
    nlinarith [abs_tau t, abs_nonneg (tau t)]
  have := (abs_le.1 h1).2
  linarith

theorem cden : Cl S0 0 (fun i t => 1 + -(i.1 * i.2) * tau t) := by
  have h : Cl S0 0 (fun i _ => -(i.1 * i.2)) := Cl.const _ 1 fun i hi => by
    rw [abs_neg, abs_of_nonneg (mul_nonneg hi.1.1 hi.2.1.le)]
    nlinarith [hi.1.1, hi.1.2, hi.2.1, hi.2.2]
  exact (cN 1).add ((h.mul Cl.ctau).mono (by norm_num))

theorem cw : Cl S0 0 ww :=
  (cden.inv (9 / 10) (by norm_num) fun i hi t => by
    rw [zpow_zero, mul_one]
    exact den_ge hi t).mono (by norm_num)

theorem ck : Cl S0 0 kap :=
  (cL.mul ((Cl.ctau.mul cw).mono (by norm_num : (0 : ℤ) + 0 ≤ 0))).mono (by norm_num)

theorem kap_deriv {i : ℝ × ℝ} (hi : i ∈ S0) (t : ℝ) :
    HasDerivAt (kap i) (lam2 i * ((rho t)⁻¹ ^ 3 * ww i t ^ 2)) t := by
  have hd : (1 + -(i.1 * i.2) * tau t) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (den_ge hi t)).ne'
  have h1 : HasDerivAt (fun t => 1 + -(i.1 * i.2) * tau t) (-(i.1 * i.2) * (rho t)⁻¹ ^ 3) t :=
    ((tau_deriv t).const_mul _).const_add 1
  have h2 := ((tau_deriv t).mul (h1.inv hd)).const_mul (lam2 i)
  refine h2.congr_deriv ?_
  show lam2 i * ((rho t)⁻¹ ^ 3 * (1 + -(i.1 * i.2) * tau t)⁻¹ +
    tau t * (-(-(i.1 * i.2) * (rho t)⁻¹ ^ 3) / (1 + -(i.1 * i.2) * tau t) ^ 2)) = _
  have r0 := (rho_pos t).ne'
  unfold ww
  field_simp
  ring

theorem kap_cont {i : ℝ × ℝ} (hi : i ∈ S0) : Continuous (kap i) :=
  continuous_iff_continuousAt.2 fun t => (kap_deriv hi t).continuousAt

theorem eta_deriv {i : ℝ × ℝ} (hi : i ∈ S0) (t : ℝ) : HasDerivAt (eta i) (kap i t) t :=
  intervalIntegral.integral_hasDerivAt_right ((kap_cont hi).intervalIntegrable _ _)
    ((kap_cont hi).stronglyMeasurableAtFilter _ _) (kap_cont hi).continuousAt

theorem eta_zero (i : ℝ × ℝ) : eta i 0 = 0 := intervalIntegral.integral_same

theorem ce : Cl S0 1 eta :=
  ck.prim 0 (fun i _ => by rw [eta_zero, abs_zero]) fun _ hi t => eta_deriv hi t

theorem ph_deriv {i : ℝ × ℝ} (hi : i ∈ S0) (t : ℝ) : HasDerivAt (ph i) (qq i t) t := by
  have h := ((hasDerivAt_id t).const_mul i.1).add ((eta_deriv hi t).const_mul i.2)
  refine h.congr_deriv ?_
  rw [mul_one]
  rfl

theorem cq : Cl S0 0 qq := cA.add ((cD.mul ck).mono (by norm_num))

theorem cat : Cl S0 1 (fun i t => i.1 * t) := (cA.mul Cl.cid).mono (by norm_num)

theorem cph : Cl S0 1 ph := cat.add ((cD.mul ce).mono (by norm_num))

theorem ww_bd {i : ℝ × ℝ} (hi : i ∈ S0) (t : ℝ) : 0 < ww i t ∧ ww i t ≤ 10 / 9 := by
  have h := den_ge hi t
  refine ⟨inv_pos.2 (by linarith), ?_⟩
  unfold ww
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

theorem cy : Cl S0 0 y1 := by
  refine Cl.prim0 2 6 (by norm_num)
    (fun i t => lam2 i * ((rho t)⁻¹ ^ 3 * ww i t ^ 2) * (t - i.1)) ?_ ?_ ?_
  · intro i hi
    have h0 : tau 0 = 0 := by simp [tau]
    simp [y1, eta_zero, kap, h0]
  · intro i hi t
    have h := ((kap_deriv hi t).mul ((hasDerivAt_id t).sub_const i.1)).sub (eta_deriv hi t)
    refine h.congr_deriv ?_
    simp
  · intro i hi t
    have r0 := rho_pos t
    obtain ⟨w0, w1⟩ := ww_bd hi t
    have l0 := lam2_ge i
    have l1 := lam2_le hi
    have h1 : |t - i.1| ≤ 2 * rho t := by
      have := abs_sub t i.1
      have h2 := abs_le_rho t
      have h3 := one_le_rho t
      rw [abs_of_nonneg hi.1.1] at this
      linarith [hi.1.2]
    have h4 : ww i t ^ 2 ≤ 5 / 4 := by nlinarith
    have h5 : lam2 i * ww i t ^ 2 ≤ 5 / 2 := by nlinarith [sq_nonneg (ww i t)]
    rw [abs_mul, abs_of_nonneg (by positivity), ← rho_sq, one_div]
    calc lam2 i * ((rho t)⁻¹ ^ 3 * ww i t ^ 2) * |t - i.1|
        = (lam2 i * ww i t ^ 2) * ((rho t)⁻¹ ^ 3 * |t - i.1|) := by ring
      _ ≤ 5 / 2 * ((rho t)⁻¹ ^ 3 * (2 * rho t)) := by gcongr
      _ = 5 * (rho t ^ 2)⁻¹ := by field_simp
      _ ≤ 6 * (rho t ^ 2)⁻¹ := by gcongr; norm_num

/-- `D = λ²ρ² + δ d₁`. -/
noncomputable def d1 (i : ℝ × ℝ) (t : ℝ) : ℝ :=
  (2 * (i.1 * t + 1) + i.2 * eta i t) * eta i t

theorem DD_eq (i : ℝ × ℝ) (t : ℝ) : DD i t = lam2 i * rho t ^ 2 + i.2 * d1 i t := by
  rw [rho_sq]
  unfold DD ph lam2 d1
  ring

theorem cone : Cl S0 1 (fun _ _ => (1 : ℝ)) := (cN 1).mono (by norm_num)

theorem cd1 : Cl S0 2 d1 := by
  have h1 : Cl S0 1 (fun i t => 2 * (i.1 * t + 1) + i.2 * eta i t) :=
    (((cN 2).mul (cat.add cone)).mono (by norm_num : (0 : ℤ) + 1 ≤ 1)).add
      ((cD.mul ce).mono (by norm_num))
  exact (h1.mul ce).mono (by norm_num)

theorem crr : Cl S0 2 (fun _ t => rho t ^ 2) :=
  ((Cl.crho.mul Cl.crho).mono (by norm_num : (1 : ℤ) + 1 ≤ 2)).congr fun _ _ t => by ring

theorem cDD : Cl S0 2 DD :=
  (((cL.mul crr).mono (by norm_num : (0 : ℤ) + 2 ≤ 2)).add
    ((cD.mul cd1).mono (by norm_num))).congr fun i _ t => (DD_eq i t).symm

theorem eta_bd {i : ℝ × ℝ} (hi : i ∈ S0) (t : ℝ) : |eta i t| ≤ 20 / 9 * |t| := by
  have hb : ∀ x ∈ (univ : Set ℝ), ‖kap i x‖ ≤ 20 / 9 := fun x _ => by
    obtain ⟨w0, w1⟩ := ww_bd hi x
    have l0 := lam2_ge i
    have l1 := lam2_le hi
    have h1 := abs_tau x
    rw [Real.norm_eq_abs, kap, abs_mul, abs_mul, abs_of_pos w0, abs_of_pos (by linarith)]
    have h2 : |tau x| * ww i x ≤ 10 / 9 := by nlinarith [abs_nonneg (tau x)]
    have h3 : 0 ≤ |tau x| * ww i x := by positivity
    nlinarith
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (eta_deriv hi x).hasDerivWithinAt) hb (mem_univ 0) (mem_univ t)
  rwa [eta_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this

theorem DD_ge {i : ℝ × ℝ} (hi : i ∈ S0) (t : ℝ) : 1 / 10 * rho t ^ 2 ≤ DD i t := by
  have h1 := eta_bd hi t
  have h2 := hi.2.1
  have h3 := hi.2.2
  have hw : |i.2 * eta i t| ≤ 2 / 9 * |t| := by
    rw [abs_mul, abs_of_pos h2]
    nlinarith [abs_nonneg (eta i t), abs_nonneg t]
  have hw2 : (i.2 * eta i t) ^ 2 ≤ 4 / 81 * t ^ 2 := by
    rw [← sq_abs (i.2 * eta i t), ← sq_abs t]
    nlinarith [abs_nonneg (i.2 * eta i t), abs_nonneg t]
  have h4 : DD i t = lam2 i * rho t ^ 2 + 2 * (i.1 * t + 1) * (i.2 * eta i t) +
      (i.2 * eta i t) ^ 2 := by
    rw [DD_eq]
    unfold d1
    ring
  have h5 : (i.1 * t + 1) ^ 2 ≤ lam2 i * rho t ^ 2 := by
    rw [rho_sq]
    unfold lam2
    nlinarith [sq_nonneg (t - i.1)]
  have h6 : 0 ≤ (1 / 2 * (i.1 * t + 1) + 2 * (i.2 * eta i t)) ^ 2 := sq_nonneg _
  have h7 := lam2_ge i
  rw [h4, rho_sq] at *
  nlinarith [sq_nonneg t, mul_nonneg (sub_nonneg.2 h7) (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

noncomputable def lam (i : ℝ × ℝ) : ℝ := Real.sqrt (lam2 i)
noncomputable def mm (i : ℝ × ℝ) (t : ℝ) : ℝ := Real.sqrt (1 + (i.2 * tau t) ^ 2)
noncomputable def kk (i : ℝ × ℝ) : ℝ := Real.sqrt (1 + i.2 ^ 2)
noncomputable def MM (i : ℝ × ℝ) : ℝ := 2 / (lam2 i * i.2 ^ 2)
noncomputable def NN (i : ℝ × ℝ) (t : ℝ) : ℝ := Real.sqrt (1 + qq i t ^ 2)
noncomputable def QQ (i : ℝ × ℝ) (t : ℝ) : ℝ := 1 + t ^ 2 + ph i t ^ 2

noncomputable def zz (i : ℝ × ℝ) (t : ℝ) : ℝ :=
  y1 i t * (1 + -(i.1 * i.2) * tau t) + lam2 i * (i.1 * tau t) + (rho t)⁻¹ * (rho t)⁻¹ * d1 i t

noncomputable def g1 (i : ℝ × ℝ) (t : ℝ) : ℝ :=
  (rho t)⁻¹ * (rho t)⁻¹ * (-i.2 * ((1 + (1 + tau t ^ 2 * kk i ^ 2) * (mm i t * kk i + 1)⁻¹) *
    (kk i * (mm i t + kk i))⁻¹))

noncomputable def Eb (i : ℝ × ℝ) (t : ℝ) : ℝ :=
  (lam i * mm i t)⁻¹ * (g1 i t + zz i t * (DD i t)⁻¹)

noncomputable def Wb (i : ℝ × ℝ) (t : ℝ) : ℝ :=
  2 * (y1 i t + i.1 * kap i t) *
    (-(2 * (lam2 i)⁻¹) * eta i t + i.2 * (1 / 2) * Real.log (DD i t)) *
    ((QQ i t)⁻¹ * (NN i t)⁻¹)

/-- Normal derivative of the potential along the curve. -/
noncomputable def AA (i : ℝ × ℝ) (t : ℝ) : ℝ :=
  (MM i * (1 + i.1 * qq i t) + (qq i t * (t - i.1) - ph i t - 1) / DD i t) / NN i t

theorem lam_sq (i : ℝ × ℝ) : lam i ^ 2 = lam2 i := Real.sq_sqrt (by linarith [lam2_ge i])
theorem mm_sq (i : ℝ × ℝ) (t : ℝ) : mm i t ^ 2 = 1 + (i.2 * tau t) ^ 2 :=
  Real.sq_sqrt (by positivity)
theorem kk_sq (i : ℝ × ℝ) : kk i ^ 2 = 1 + i.2 ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_sqrt' {x : ℝ} (h : 0 ≤ x) : 1 ≤ Real.sqrt (1 + x) :=
  Real.one_le_sqrt.2 (by linarith)

theorem lam_ge (i : ℝ × ℝ) : 1 ≤ lam i := one_le_sqrt' (sq_nonneg _)
theorem mm_ge (i : ℝ × ℝ) (t : ℝ) : 1 ≤ mm i t := one_le_sqrt' (sq_nonneg _)
theorem kk_ge (i : ℝ × ℝ) : 1 ≤ kk i := one_le_sqrt' (sq_nonneg _)
theorem NN_ge (i : ℝ × ℝ) (t : ℝ) : 1 ≤ NN i t := one_le_sqrt' (sq_nonneg _)

theorem clam : Cl S0 0 (fun i _ => lam i) := Cl.const _ 2 fun i hi => by
  have h1 := lam_ge i
  have h2 := lam_sq i
  have h3 := lam2_le hi
  rw [abs_of_pos (by linarith)]
  nlinarith

theorem ckk : Cl S0 0 (fun i _ => kk i) := Cl.const _ 2 fun i hi => by
  have h1 := kk_ge i
  have h2 := kk_sq i
  have h3 := hi.2.1
  have h4 := hi.2.2
  rw [abs_of_pos (by linarith)]
  nlinarith

theorem Cl.sq0 {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ → ℝ} (h : Cl S 0 f) :
    Cl S 0 (fun i t => f i t ^ 2) :=
  ((h.mul h).mono (by norm_num : (0 : ℤ) + 0 ≤ 0)).congr fun _ _ _ => by ring

theorem Cl.mul0 {S : Set (ℝ × ℝ)} {n : ℤ} {f g : ℝ × ℝ → ℝ → ℝ} (h : Cl S 0 f) (k : Cl S n g) :
    Cl S n (fun i t => f i t * g i t) := (h.mul k).mono (by rw [zero_add])

theorem Cl.inv1 {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ → ℝ} (h : Cl S 0 f) (k : ∀ i t, 1 ≤ f i t) :
    Cl S 0 (fun i t => (f i t)⁻¹) :=
  (h.inv 1 one_pos fun i _ t => by simpa using k i t).mono (by norm_num)

theorem cmm : Cl S0 0 mm :=
  ((cN 1).add (cD.mul0 Cl.ctau).sq0).sqrt 1 one_pos fun i _ t => by
    have := sq_nonneg (i.2 * OMA.P_mo_149439.tau t)
    linarith

theorem cNN : Cl S0 0 NN :=
  ((cN 1).add cq.sq0).sqrt 1 one_pos fun i _ t => by
    have := sq_nonneg (qq i t)
    linarith

theorem cDi : Cl S0 (-2) (fun i t => (DD i t)⁻¹) :=
  cDD.inv (1 / 10) (by norm_num) fun i hi t => by
    have h := DD_ge hi t
    have e : rho t ^ (2 : ℤ) = rho t ^ 2 := by norm_cast
    rw [e]
    exact h

theorem cr2 : Cl S0 (-2) (fun _ t => (rho t)⁻¹ * (rho t)⁻¹) :=
  (Cl.rinv.mul Cl.rinv).mono (by norm_num)

theorem cQi : Cl S0 (-2) (fun i t => (QQ i t)⁻¹) := by
  have h : Cl S0 2 QQ :=
    (crr.add ((cph.mul cph).mono (by norm_num : (1 : ℤ) + 1 ≤ 2))).congr fun i _ t => by
      rw [rho_sq]
      unfold QQ
      ring
  refine h.inv 1 one_pos fun i _ t => ?_
  have e : rho t ^ (2 : ℤ) = rho t ^ 2 := by norm_cast
  rw [e, one_mul, rho_sq]
  unfold QQ
  linarith [sq_nonneg (ph i t)]

theorem czz : Cl S0 0 zz :=
  ((cy.mul0 cden).add (cL.mul0 (cA.mul0 Cl.ctau))).add ((cr2.mul cd1).mono (by norm_num))

theorem cg1 : Cl S0 (-2) g1 := by
  have h1 : Cl S0 0 (fun i t => (mm i t * kk i + 1)⁻¹) :=
    ((cmm.mul0 ckk).add (cN 1)).inv1 fun i t => by
      have := mm_ge i t
      have := kk_ge i
      nlinarith
  have h2 : Cl S0 0 (fun i t => (kk i * (mm i t + kk i))⁻¹) :=
    (ckk.mul0 (cmm.add ckk)).inv1 fun i t => by
      have := mm_ge i t
      have := kk_ge i
      nlinarith
  have h3 : Cl S0 0 (fun i _ => -i.2) := (((cN (-1)).mul0 cD)).congr fun _ _ _ => by ring
  exact (cr2.mul (h3.mul0 (((cN 1).add (((cN 1).add (Cl.ctau.sq0.mul0 ckk.sq0)).mul0 h1)).mul0
    h2))).mono (by norm_num)

theorem cEb : Cl S0 (-2) Eb :=
  ((clam.mul0 cmm).inv1 fun i t => by
    have := mm_ge i t
    have := lam_ge i
    nlinarith).mul0 (cg1.add (czz.mul0 cDi))

theorem cli : Cl S0 0 (fun i _ => (lam2 i)⁻¹) := cL.inv1 fun i _ => lam2_ge i

theorem cWb : Cl S0 (-1) Wb := by
  have hlog : Cl S0 1 (fun i t => Real.log (DD i t)) :=
    cDD.logc (1 / 10) (by norm_num) fun i hi t => DD_ge hi t
  have h1 : Cl S0 0 (fun i _ => -(2 * (lam2 i)⁻¹)) :=
    ((cN (-1)).mul0 ((cN 2).mul0 cli)).congr fun _ _ _ => by ring
  have h2 := ((cN 2).mul0 (cy.add (cA.mul0 ck))).mul0
    ((h1.mul0 ce).add ((cD.mul0 (cN (1 / 2))).mul0 hlog))
  exact (h2.mul (cQi.mul (cNN.inv1 NN_ge))).mono (by norm_num)

theorem ww_id {i : ℝ × ℝ} (hi : i ∈ S0) (t : ℝ) :
    ww i t * (1 + -(i.1 * i.2) * tau t) = 1 :=
  inv_mul_cancel₀ (lt_of_lt_of_le (by norm_num) (den_ge hi t)).ne'

theorem one_aq {i : ℝ × ℝ} (hi : i ∈ S0) (t : ℝ) : 1 + i.1 * qq i t = lam2 i * ww i t := by
  have h := ww_id hi t
  unfold qq kap
  have e : lam2 i = 1 + i.1 ^ 2 := rfl
  linear_combination (norm := (rw [e]; ring)) (-(1 + i.1 ^ 2)) * h

theorem NN_eq {i : ℝ × ℝ} (hi : i ∈ S0) (t : ℝ) : NN i t = lam i * mm i t * ww i t := by
  have h := ww_id hi t
  have w0 := (ww_bd hi t).1
  have h1 := lam_ge i
  have h2 := mm_ge i t
  have e : (lam i * mm i t * ww i t) ^ 2 = lam2 i * (1 + (i.2 * tau t) ^ 2) * ww i t ^ 2 := by
    rw [← lam_sq, ← mm_sq]
    ring
  have h3 : qq i t = ww i t * (i.1 + i.2 * tau t) := by
    unfold qq kap lam2
    linear_combination (-i.1) * h
  have h4 : (1 : ℝ) = (ww i t * (1 + -(i.1 * i.2) * tau t)) ^ 2 := by rw [h, one_pow]
  have h5 : 1 + qq i t ^ 2 = (lam i * mm i t * ww i t) ^ 2 := by
    rw [e, h3]
    nth_rewrite 1 [h4]
    unfold lam2
    ring
  rw [NN, h5, Real.sqrt_sq (by positivity)]

/-- The normal derivative is a constant up to `δ` times a function of class `-2`. -/
theorem AA_eq {i : ℝ × ℝ} (hi : i ∈ S0) (t : ℝ) :
    AA i t = MM i * lam i / kk i + i.2 * Eb i t := by
  have hd := hi.2.1
  have w0 := (ww_bd hi t).1
  have hw := ww_id hi t
  have hl := lam_ge i
  have hm := mm_ge i t
  have hk := kk_ge i
  have l0 := lam2_ge i
  have r0 := rho_pos t
  have hD : 0 < DD i t := lt_of_lt_of_le (by positivity) (DD_ge hi t)
  have l2 := lam_sq i
  have m2 := mm_sq i t
  have k2 := kk_sq i
  have t2 := tau_sq t
  have hD2 := DD_eq i t
  -- the numerator of the logarithmic part
  have hY : (qq i t * (t - i.1) - ph i t - 1) * (1 + -(i.1 * i.2) * tau t) +
      (rho t)⁻¹ ^ 2 * DD i t = i.2 * zz i t := by
    have hu : (rho t)⁻¹ ^ 2 * rho t ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ r0.ne', one_pow]
    rw [hD2]
    unfold zz y1 qq ph lam2 at *
    linear_combination (1 + i.1 ^ 2) * hu
  have e1 : AA i t = MM i * lam i / mm i t +
      (qq i t * (t - i.1) - ph i t - 1) * (1 + -(i.1 * i.2) * tau t) /
        (DD i t * (lam i * mm i t)) := by
    unfold AA
    rw [one_aq hi, NN_eq hi, ← l2]
    have hq : (1 + -(i.1 * i.2) * tau t) = (ww i t)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_comm]
      exact hw
    rw [hq]
    field_simp
  have e2 : MM i * lam i / mm i t = MM i * lam i / kk i +
      2 * (rho t)⁻¹ ^ 2 / (lam i * mm i t * kk i * (mm i t + kk i)) := by
    have h3 : (kk i - mm i t) * (mm i t + kk i) = i.2 ^ 2 * (rho t)⁻¹ ^ 2 := by
      linear_combination k2 - m2 - i.2 ^ 2 * t2
    have hmk : 0 < mm i t + kk i := by linarith
    have hM : MM i * lam i = 2 / (lam i * i.2 ^ 2) := by
      unfold MM
      rw [← l2]
      field_simp
    have h4 : (rho t)⁻¹ ^ 2 = (kk i - mm i t) * (mm i t + kk i) / i.2 ^ 2 := by
      rw [h3]
      field_simp
    rw [hM, h4]
    field_simp
    ring
  have e3 : (qq i t * (t - i.1) - ph i t - 1) * (1 + -(i.1 * i.2) * tau t) =
      i.2 * zz i t - (rho t)⁻¹ ^ 2 * DD i t := by linarith
  have e4 : 2 / (kk i * (mm i t + kk i)) - 1 = -i.2 * (i.2 *
      ((1 + (1 + tau t ^ 2 * kk i ^ 2) * (mm i t * kk i + 1)⁻¹) *
        (kk i * (mm i t + kk i))⁻¹)) := by
    have hmk : 0 < mm i t + kk i := by linarith
    have hmk2 : 0 < mm i t * kk i + 1 := by positivity
    field_simp
    have h5 : (mm i t * kk i) ^ 2 = 1 + i.2 ^ 2 * (1 + tau t ^ 2 * kk i ^ 2) := by
      rw [mul_pow, m2]
      linear_combination k2
    nlinarith [h5, k2]
  rw [e1, e2, e3]
  have e5 : i.2 * Eb i t = (lam i * mm i t)⁻¹ * ((rho t)⁻¹ ^ 2 *
      (2 / (kk i * (mm i t + kk i)) - 1) + i.2 * zz i t / DD i t) := by
    rw [e4]
    unfold Eb g1
    ring
  rw [e5]
  have hmk : 0 < mm i t + kk i := by linarith
  field_simp
  ring

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

theorem rho_lip (x y : ℝ) : rho x - |x - y| ≤ rho y := by
  have h1 := rho_sq x
  have h2 := rho_sq y
  have h3 := rho_pos x
  have h4 := rho_pos y
  have h5 := abs_le_rho x
  have h6 := abs_le_rho y
  have h7 : x ^ 2 ≤ (|y| + |x - y|) ^ 2 := by
    rw [← sq_abs x]
    have : |x| ≤ |y| + |x - y| := by
      have := abs_add_le y (x - y)
      rwa [add_sub_cancel] at this
    exact pow_le_pow_left₀ (abs_nonneg x) this 2
  have h8 : rho x ^ 2 ≤ (rho y + |x - y|) ^ 2 := by
    rw [h1]
    nlinarith [sq_abs y, abs_nonneg (x - y), abs_nonneg y]
  have := abs_le_of_sq_le_sq h8 (by positivity)
  have := (abs_le.1 this).2
  linarith

theorem rho_mono {x y : ℝ} (h : |x| ≤ |y|) : rho x ≤ rho y := by
  refine Real.sqrt_le_sqrt ?_
  have := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs, sq_abs] at this
  linarith

/-- Near points: a derivative bound `K ρ^(-j)` gives a difference quotient bound. -/
theorem near_bd (r r' : ℝ → ℝ) (K : ℝ) (j : ℕ) (hK : 0 ≤ K)
    (hd : ∀ t, HasDerivAt r (r' t) t) (hb : ∀ t, |r' t| ≤ K * (rho t)⁻¹ ^ j) (x y : ℝ)
    (h : |x - y| ≤ rho x / 2) :
    |r x - r y| ≤ K * (2 * (rho x)⁻¹) ^ j * |x - y| := by
  have hr := rho_pos x
  have hc : Convex ℝ (closedBall x (rho x / 2)) := convex_closedBall _ _
  have hB : ∀ z ∈ closedBall x (rho x / 2), ‖r' z‖ ≤ K * (2 * (rho x)⁻¹) ^ j := by
    intro z hz
    rw [mem_closedBall, Real.dist_eq, abs_sub_comm] at hz
    have h1 := rho_lip x z
    have h2 : (rho z)⁻¹ ≤ 2 * (rho x)⁻¹ := by
      have e : 2 * (rho x)⁻¹ = (rho x / 2)⁻¹ := by
        rw [inv_div]
        ring
      rw [e]
      exact inv_anti₀ (by positivity) (by linarith)
    rw [Real.norm_eq_abs]
    refine (hb z).trans ?_
    have := inv_pos.2 (rho_pos z)
    gcongr
  have hy : y ∈ closedBall x (rho x / 2) := by
    rw [mem_closedBall, Real.dist_eq, abs_sub_comm]
    exact h
  have := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) hB hy (mem_closedBall_self (by positivity))
  simpa [Real.norm_eq_abs] using this

/-- From a near bound and a far bound to the kernel bound of `frac_bound`. -/
theorem to_kernel (D r v K : ℝ) (hr : 0 < r) (hK : 0 ≤ K) (hv : 0 ≤ v)
    (h1 : v ≤ r / 2 → |D| ≤ K / r * v)
    (h2 : r / 2 ≤ v → D ^ 2 ≤ K ^ 2 * (1 + v / r) ^ (1 / 2 : ℝ)) :
    D ^ 2 / v ^ 2 ≤ 9 * K ^ 2 / r ^ 2 * (1 + v / r) ^ (-(3 / 2) : ℝ) := by
  have hu : 1 ≤ 1 + v / r := by
    have : 0 ≤ v / r := by positivity
    linarith
  have hu0 : 0 < 1 + v / r := by linarith
  have e0 : (1 + v / r) ^ (-2 : ℝ) = ((1 + v / r) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hu0.le, Real.rpow_two]
  rcases le_total v (r / 2) with hc | hc
  · have h3 := h1 hc
    rcases hv.eq_or_lt with h0 | h0
    · rw [← h0]
      simp
      positivity
    have h4 : D ^ 2 ≤ (K / r * v) ^ 2 := by
      rw [← sq_abs D]
      exact pow_le_pow_left₀ (abs_nonneg D) h3 2
    have h5 : (1 + v / r) ^ (-2 : ℝ) ≤ (1 + v / r) ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
    have h6 : 1 / 9 ≤ (1 + v / r) ^ (-2 : ℝ) := by
      rw [e0, one_div]
      refine inv_anti₀ (by positivity) ?_
      have : v / r ≤ 1 / 2 := by
        rw [div_le_iff₀ hr]
        linarith
      nlinarith
    calc D ^ 2 / v ^ 2 ≤ (K / r * v) ^ 2 / v ^ 2 := by gcongr
      _ = 9 * K ^ 2 / r ^ 2 * (1 / 9) := by field_simp
      _ ≤ _ := by
          gcongr
          exact h6.trans h5
  · have h3 := h2 hc
    have h0 : 0 < v := by linarith
    have h4 : ((v / r) ^ 2)⁻¹ ≤ 9 * (1 + v / r) ^ (-2 : ℝ) := by
      have hw : 1 / 2 ≤ v / r := by
        rw [le_div_iff₀ hr]
        linarith
      rw [e0]
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      nlinarith
    calc D ^ 2 / v ^ 2 ≤ K ^ 2 * (1 + v / r) ^ (1 / 2 : ℝ) / v ^ 2 := by gcongr
      _ = K ^ 2 / r ^ 2 * (1 + v / r) ^ (1 / 2 : ℝ) * ((v / r) ^ 2)⁻¹ := by field_simp
      _ ≤ K ^ 2 / r ^ 2 * (1 + v / r) ^ (1 / 2 : ℝ) * (9 * (1 + v / r) ^ (-2 : ℝ)) := by
          gcongr
      _ = 9 * K ^ 2 / r ^ 2 * ((1 + v / r) ^ (1 / 2 : ℝ) * (1 + v / r) ^ (-2 : ℝ)) := by ring
      _ = _ := by
          rw [← Real.rpow_add hu0]
          norm_num

/-- Decaying part: size `K/ρ`, derivative `K/ρ²`. -/
theorem decay_kernel (r r' : ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hd : ∀ t, HasDerivAt r (r' t) t)
    (h0 : ∀ t, |r t| ≤ K * (rho t)⁻¹) (h1 : ∀ t, |r' t| ≤ K * (rho t)⁻¹ ^ 2) (x y : ℝ)
    (hxy : |x| ≤ |y|) :
    (r x - r y) ^ 2 / (x - y) ^ 2 ≤
      9 * (4 * K * (rho x)⁻¹) ^ 2 / rho x ^ 2 * (1 + |x - y| / rho x) ^ (-(3 / 2) : ℝ) := by
  have hr := rho_pos x
  have hi := inv_pos.2 hr
  rw [← sq_abs (x - y)]
  refine to_kernel _ _ _ _ hr (by positivity) (abs_nonneg _) ?_ ?_
  · intro h
    refine (near_bd r r' K 2 hK hd h1 x y h).trans (le_of_eq ?_)
    rw [div_eq_mul_inv]
    ring
  · intro h
    have h3 : (rho y)⁻¹ ≤ (rho x)⁻¹ := inv_anti₀ hr (rho_mono hxy)
    have h4 : |r x - r y| ≤ 4 * K * (rho x)⁻¹ := by
      have := abs_sub (r x) (r y)
      have a := h0 x
      have b := (h0 y).trans (mul_le_mul_of_nonneg_left h3 hK)
      have c : 0 ≤ K * (rho x)⁻¹ := by positivity
      linarith
    have h5 : 1 ≤ (1 + |x - y| / rho x) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by have : 0 ≤ |x - y| / rho x := by positivity
                           linarith) (by norm_num)
    rw [← sq_abs]
    calc |r x - r y| ^ 2 ≤ (4 * K * (rho x)⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h5

/-- Slowly varying part: logarithmic modulus of continuity. -/
theorem slow_kernel (p p' : ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hd : ∀ t, HasDerivAt p (p' t) t)
    (h1 : ∀ t, |p' t| ≤ K * (rho t)⁻¹)
    (h2 : ∀ x y, |x| ≤ |y| → |p x - p y| ≤ K * (1 + Real.log (rho y / rho x))) (x y : ℝ)
    (hxy : |x| ≤ |y|) :
    (p x - p y) ^ 2 / (x - y) ^ 2 ≤
      9 * (5 * K) ^ 2 / rho x ^ 2 * (1 + |x - y| / rho x) ^ (-(3 / 2) : ℝ) := by
  have hr := rho_pos x
  have hi := inv_pos.2 hr
  rw [← sq_abs (x - y)]
  refine to_kernel _ _ _ _ hr (by positivity) (abs_nonneg _) ?_ ?_
  · intro h
    refine (near_bd p p' K 1 hK hd (fun t => by rw [pow_one]; exact h1 t) x y h).trans ?_
    rw [pow_one, div_eq_mul_inv]
    have : 0 ≤ K * (rho x)⁻¹ * |x - y| := by positivity
    nlinarith
  · intro h
    have hv : 0 ≤ |x - y| / rho x := by positivity
    have h3 : rho y / rho x ≤ 1 + |x - y| / rho x := by
      rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
      have := rho_lip y x
      rw [abs_sub_comm] at this
      linarith
    have hq : 0 < rho y / rho x := div_pos (rho_pos y) hr
    have h4 : Real.log (rho y / rho x) ≤ 4 * (1 + |x - y| / rho x) ^ (1 / 4 : ℝ) := by
      refine (Real.log_le_log hq h3).trans ?_
      have := Real.log_le_rpow_div (by linarith : 0 ≤ 1 + |x - y| / rho x)
        (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have h5 : 1 ≤ (1 + |x - y| / rho x) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have h6 : |p x - p y| ≤ 5 * K * (1 + |x - y| / rho x) ^ (1 / 4 : ℝ) := by
      refine (h2 x y hxy).trans ?_
      nlinarith
    rw [← sq_abs]
    calc |p x - p y| ^ 2 ≤ (5 * K * (1 + |x - y| / rho x) ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h6 2
      _ = _ := by
          rw [mul_pow, ← Real.rpow_natCast ((1 + |x - y| / rho x) ^ (1 / 4 : ℝ)),
            ← Real.rpow_mul (by linarith)]
          norm_num

/-- The cut-off profile. -/
noncomputable def bb (v : ℝ) : ℝ := Real.smoothTransition (2 - 2 * v)

theorem bb_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bb :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem bb_one {v : ℝ} (h : v ≤ 1 / 2) : bb v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem bb_zero {v : ℝ} (h : 1 ≤ v) : bb v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem bb_nonneg (v : ℝ) : 0 ≤ bb v := Real.smoothTransition.nonneg _
theorem bb_le (v : ℝ) : bb v ≤ 1 := Real.smoothTransition.le_one _

theorem bb_bounds : ∃ B : ℝ, 1 ≤ B ∧ ∀ v, |deriv bb v| ≤ B ∧ |deriv (deriv bb) v| ≤ B := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv bb) :=
    (contDiff_infty_iff_deriv.1 bb_smooth).2
  have h2 : Continuous (deriv (deriv bb)) :=
    (contDiff_infty_iff_deriv.1 h1).2.continuous
  have s1 : HasCompactSupport (deriv bb) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 2)) fun v hv => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with hv | hv
    · have : bb =ᶠ[𝓝 v] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds hv] with w hw
        exact bb_one (by have := mem_Iio.1 hw; linarith)
      rw [this.deriv_eq, deriv_const]
    · have : bb =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hv] with w hw
        exact bb_zero (by have := mem_Ioi.1 hw; linarith)
      rw [this.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := s1.exists_bound_of_continuous h1.continuous
  obtain ⟨D, hD⟩ := s1.deriv.exists_bound_of_continuous h2
  refine ⟨max 1 (max C D), le_max_left _ _, fun v => ⟨?_, ?_⟩⟩
  · exact (hC v).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hD v).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-- `∫ 1/ρ` over the set where `s log ρ² < 1`. -/
theorem int_log (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    (∫⁻ x in {x : ℝ | s * Real.log (rho x ^ 2) < 1}, ENNReal.ofReal ((rho x)⁻¹)) ≤
      ENNReal.ofReal (5 / s) := by
  set R : ℝ := Real.exp (1 / (2 * s)) with hR
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hsub : {x : ℝ | s * Real.log (rho x ^ 2) < 1} ⊆ Ioc (-R) R := by
    intro x hx
    have hx' : s * Real.log (rho x ^ 2) < 1 := hx
    rw [Real.log_pow] at hx'
    have h1 : Real.log (rho x) < 1 / (2 * s) := by
      rw [lt_div_iff₀ (by positivity)]
      push_cast at hx'
      linarith
    have h2 : rho x < R := (Real.log_lt_iff_lt_exp (rho_pos x)).1 h1
    have h3 := abs_lt.1 (lt_of_le_of_lt (abs_le_rho x) h2)
    exact ⟨h3.1, h3.2.le⟩
  have hc : Continuous fun x : ℝ => (rho x)⁻¹ :=
    (continuous_iff_continuousAt.2 fun t => (rho_deriv t).continuousAt).inv₀
      fun t => (rho_pos t).ne'
  have h1 : ∫ x in (-R)..R, (rho x)⁻¹ = Real.arsinh R - Real.arsinh (-R) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_arsinh x)
      (hc.intervalIntegrable _ _)
  have h2 : Real.arsinh R ≤ 2 + 1 / (2 * s) := by
    unfold Real.arsinh
    have h3 : Real.sqrt (1 + R ^ 2) ≤ 1 + R := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have h4 : R + Real.sqrt (1 + R ^ 2) ≤ 3 * R := by linarith
    refine (Real.log_le_log (by positivity) h4).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), hR, Real.log_exp]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  calc (∫⁻ x in {x : ℝ | s * Real.log (rho x ^ 2) < 1}, ENNReal.ofReal ((rho x)⁻¹))
      ≤ ∫⁻ x in Ioc (-R) R, ENNReal.ofReal ((rho x)⁻¹) := lintegral_mono_set hsub
    _ = ENNReal.ofReal (∫ x in Ioc (-R) R, (rho x)⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact (hc.integrableOn_Icc (a := -R) (b := R)).mono_set Ioc_subset_Icc_self
        · exact ae_of_all _ fun x => (inv_pos.2 (rho_pos x)).le
    _ ≤ ENNReal.ofReal (5 / s) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← intervalIntegral.integral_of_le (by linarith), h1, Real.arsinh_neg]
        have h5 : 1 ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
        have h6 : 1 / (2 * s) = 1 / 2 * (1 / s) := by field_simp
        have h7 : 5 / s = 5 * (1 / s) := by ring
        rw [h6] at h2
        rw [h7]
        linarith

theorem int_cube : (∫⁻ x : ℝ, ENNReal.ofReal ((rho x)⁻¹ ^ 2 * (rho x)⁻¹)) ≤ ENNReal.ofReal 4 := by
  calc (∫⁻ x : ℝ, ENNReal.ofReal ((rho x)⁻¹ ^ 2 * (rho x)⁻¹))
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2)⁻¹) := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        rw [inv_pow, rho_sq]
        exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_rho x))
    _ = ENNReal.ofReal Real.pi := by
        rw [← integral_univ_inv_one_add_sq, ofReal_integral_eq_lintegral_ofReal
          integrable_inv_one_add_sq (ae_of_all _ fun x => by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal Real.pi_le_four

noncomputable def LQ (i : ℝ × ℝ) (t : ℝ) : ℝ := Real.log (QQ i t)

/-- The weighted normal derivative of the cut-off potential along the model curve. -/
noncomputable def hh (i : ℝ × ℝ) (s t : ℝ) : ℝ :=
  AA i t * bb (s * LQ i t) + s * deriv bb (s * LQ i t) * Wb i t

theorem cQQ : Cl S0 2 QQ :=
  (crr.add ((cph.mul cph).mono (by norm_num : (1 : ℤ) + 1 ≤ 2))).congr fun i _ t => by
    rw [rho_sq]
    unfold QQ
    ring

theorem QQ_ge (i : ℝ × ℝ) (t : ℝ) : rho t ^ 2 ≤ QQ i t := by
  rw [rho_sq]
  unfold QQ
  linarith [sq_nonneg (ph i t)]

theorem LQ_facts : ∃ C : ℝ, 1 ≤ C ∧ ∀ i ∈ S0, ∀ t, ∃ d, HasDerivAt (LQ i) d t ∧
    |d| ≤ C * (rho t)⁻¹ ∧ 2 * Real.log (rho t) ≤ LQ i t ∧ LQ i t ≤ 2 * Real.log (rho t) + C := by
  obtain ⟨C, hC, h⟩ := cQQ
  refine ⟨C + 1, by linarith, fun i hi t => ?_⟩
  obtain ⟨d, a1, a2, a3⟩ := h i hi t
  have hq := QQ_ge i t
  have r := rho_pos t
  have hq0 : 0 < QQ i t := lt_of_lt_of_le (by positivity) hq
  refine ⟨_, a1.log hq0.ne', ?_, ?_, ?_⟩
  · have h5 : rho t ^ (2 - 1 : ℤ) = rho t := by norm_num
    rw [h5] at a3
    rw [abs_div, abs_of_pos hq0]
    calc |d| / QQ i t ≤ C * rho t / rho t ^ 2 := by gcongr
      _ = C * (rho t)⁻¹ := by field_simp
      _ ≤ _ := by
          have := inv_pos.2 r
          nlinarith
  · have := Real.log_le_log (by positivity) hq
    rw [Real.log_pow] at this
    exact_mod_cast this
  · have h6 : QQ i t ≤ (C + 1) * rho t ^ 2 := by
      have := (le_abs_self _).trans a2
      have h5 : rho t ^ (2 : ℤ) = rho t ^ 2 := by norm_cast
      rw [h5] at this
      nlinarith [sq_nonneg (rho t)]
    have := Real.log_le_log hq0 h6
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    push_cast at this
    have h7 := Real.log_le_sub_one_of_pos (by positivity : 0 < C + 1)
    unfold LQ
    linarith

/-- Combination of the slow and the decaying part. -/
theorem combine (p p' r r' : ℝ → ℝ) (c s Kp Kr : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hKp : 0 ≤ Kp) (hKr : 0 ≤ Kr)
    (hr : ∀ t, HasDerivAt r (r' t) t) (hr0 : ∀ t, |r t| ≤ Kr * (rho t)⁻¹)
    (hr1 : ∀ t, |r' t| ≤ Kr * (rho t)⁻¹ ^ 2)
    (hp : ∀ t, HasDerivAt p (p' t) t) (hp1 : ∀ t, |p' t| ≤ Kp * (rho t)⁻¹)
    (hp2 : ∀ x y, |x| ≤ |y| → |p x - p y| ≤ Kp * (1 + Real.log (rho y / rho x)))
    (hz0 : ∀ x y, |x| ≤ |y| → 1 ≤ s * Real.log (rho x ^ 2) → p x = 0 ∧ p y = 0) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((c * p x + r x - (c * p y + r y)) ^ 2 / (x - y) ^ 2)) ≤
      2 * (Ck * ENNReal.ofReal (18 * (5 * Kp) ^ 2 * c ^ 2 * (5 / s) +
        18 * (4 * Kr) ^ 2 * 4)) := by
  have hz : ∀ t, 0 < (rho t)⁻¹ := fun t => inv_pos.2 (rho_pos t)
  let A : Set ℝ := {x : ℝ | s * Real.log (rho x ^ 2) < 1}
  have crho : Continuous rho := continuous_iff_continuousAt.2 fun t => (rho_deriv t).continuousAt
  have mrho : Measurable rho := crho.measurable
  have mA : MeasurableSet A :=
    measurableSet_lt ((Real.measurable_log.comp (mrho.pow_const 2)).const_mul s) measurable_const
  let κ : ℝ → ℝ := fun x => A.indicator (fun _ => 18 * (5 * Kp) ^ 2 * c ^ 2) x +
    18 * (4 * Kr * (rho x)⁻¹) ^ 2
  have hκ0 : ∀ x, 0 ≤ κ x := fun x =>
    add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (by positivity)
  have hκ : Measurable κ := (measurable_const.indicator mA).add (by fun_prop)
  refine (frac_bound (fun t => c * p t + r t) κ rho hκ mrho hκ0 rho_pos ?_).trans ?_
  · intro x y hxy
    have h1 := decay_kernel r r' Kr hKr hr hr0 hr1 x y hxy
    have h2 := slow_kernel p p' Kp hKp hp hp1 hp2 x y hxy
    set T : ℝ := (1 + |x - y| / rho x) ^ (-(3 / 2) : ℝ) with hT
    have hT0 : 0 ≤ T := Real.rpow_nonneg (by have := rho_pos x; positivity) _
    have h3 : (c * p x + r x - (c * p y + r y)) ^ 2 ≤ 2 * c ^ 2 * (p x - p y) ^ 2 + 2 * (r x - r y) ^ 2 := by
      have e0 : 2 * c ^ 2 * (p x - p y) ^ 2 + 2 * (r x - r y) ^ 2 -
          (c * p x + r x - (c * p y + r y)) ^ 2 = (c * (p x - p y) - (r x - r y)) ^ 2 := by ring
      have e9 := sq_nonneg (c * (p x - p y) - (r x - r y))
      linarith
    have h4 : (c * p x + r x - (c * p y + r y)) ^ 2 / (x - y) ^ 2 ≤
        2 * c ^ 2 * ((p x - p y) ^ 2 / (x - y) ^ 2) + 2 * ((r x - r y) ^ 2 / (x - y) ^ 2) := by
      calc _ ≤ (2 * c ^ 2 * (p x - p y) ^ 2 + 2 * (r x - r y) ^ 2) / (x - y) ^ 2 := by gcongr
        _ = _ := by ring
    refine h4.trans ?_
    by_cases hx : x ∈ A
    · have e1 : κ x = 18 * (5 * Kp) ^ 2 * c ^ 2 + 18 * (4 * Kr * (rho x)⁻¹) ^ 2 := by
        simp only [κ, Set.indicator_of_mem hx]
      calc _ ≤ 2 * c ^ 2 * (9 * (5 * Kp) ^ 2 / rho x ^ 2 * T) +
            2 * (9 * (4 * Kr * (rho x)⁻¹) ^ 2 / rho x ^ 2 * T) := by gcongr
        _ = _ := by rw [e1]; ring
    · have hx1 : 1 ≤ s * Real.log (rho x ^ 2) := not_lt.1 hx
      have e1 : κ x = 18 * (4 * Kr * (rho x)⁻¹) ^ 2 := by
        simp only [κ, Set.indicator_of_notMem hx, zero_add]
      obtain ⟨px, py⟩ := hz0 x y hxy hx1
      rw [px, py, e1]
      calc _ ≤ 2 * c ^ 2 * (((0 : ℝ) - 0) ^ 2 / (x - y) ^ 2) +
            2 * (9 * (4 * Kr * (rho x)⁻¹) ^ 2 / rho x ^ 2 * T) := by gcongr
        _ = _ := by ring
  · gcongr
    have e1 : ∀ x, ENNReal.ofReal (κ x / rho x) =
        A.indicator (fun x => ENNReal.ofReal (18 * (5 * Kp) ^ 2 * c ^ 2) *
          ENNReal.ofReal ((rho x)⁻¹)) x +
        ENNReal.ofReal (18 * (4 * Kr) ^ 2) *
          ENNReal.ofReal ((rho x)⁻¹ ^ 2 * (rho x)⁻¹) := by
      intro x
      have hx0 := hz x
      rw [← ENNReal.ofReal_mul (by positivity)]
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        simp only [κ, Set.indicator_of_mem hx]
        ring
      · rw [Set.indicator_of_notMem hx, zero_add]
        congr 1
        simp only [κ, Set.indicator_of_notMem hx]
        ring
    simp_rw [e1]
    rw [lintegral_add_right _ (by fun_prop), lintegral_indicator mA,
      lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    calc _ ≤ ENNReal.ofReal (18 * (5 * Kp) ^ 2 * c ^ 2) * ENNReal.ofReal (5 / s) +
          ENNReal.ofReal (18 * (4 * Kr) ^ 2) * ENNReal.ofReal 4 := by
          gcongr
          · exact int_log s hs hs1
          · exact int_cube
      _ = ENNReal.ofReal (18 * (5 * Kp) ^ 2 * c ^ 2 * (5 / s) +
            18 * (4 * Kr) ^ 2 * 4) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]

theorem boundary_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ S0, ∀ s : ℝ, 0 < s → s ≤ 1 →
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((hh i s x - hh i s y) ^ 2 / (x - y) ^ 2)) ≤
      2 * (Ck * ENNReal.ofReal (C * ((i.2 + s) ^ 2 + s / i.2 ^ 4))) := by
  obtain ⟨C1, hC1, f1⟩ := cEb
  obtain ⟨C2, hC2, f2⟩ := cWb
  obtain ⟨C3, hC3, f3⟩ := LQ_facts
  obtain ⟨B, hB, f4⟩ := bb_bounds
  set K0 : ℝ := B * (C1 + C2) * (1 + C3) with hK0
  set K1 : ℝ := 2 * B * C3 with hK1
  have hK00 : 0 ≤ K0 := by positivity
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨18 * 25 * 16 * 5 * K1 ^ 2 + 18 * 16 * 4 * K0 ^ 2, by positivity, ?_⟩
  intro i hi s hs hs1
  have hd := hi.2.1
  set η : ℝ := i.2 + s with hη
  have hη0 : 0 < η := by positivity
  choose e a1 a2 a3 using f1 i hi
  choose w b1 b2 b3 using f2 i hi
  choose l c1 c2 c3 c4 using f3 i hi
  have hbd : ∀ v, HasDerivAt bb (deriv bb v) v := fun v =>
    ((bb_smooth.differentiable (by simp)) v).hasDerivAt
  have hbd2 : ∀ v, HasDerivAt (deriv bb) (deriv (deriv bb) v) v := fun v =>
    (((contDiff_infty_iff_deriv.1 bb_smooth).2.differentiable (by simp)) v).hasDerivAt
  have hsl : ∀ t, HasDerivAt (fun t => s * LQ i t) (s * l t) t := fun t => (c1 t).const_mul s
  let p : ℝ → ℝ := fun t => bb (s * LQ i t)
  let p' : ℝ → ℝ := fun t => deriv bb (s * LQ i t) * (s * l t)
  let q : ℝ → ℝ := fun t => deriv bb (s * LQ i t)
  let q' : ℝ → ℝ := fun t => deriv (deriv bb) (s * LQ i t) * (s * l t)
  have hp : ∀ t, HasDerivAt p (p' t) t := fun t => (hbd _).comp t (hsl t)
  have hq : ∀ t, HasDerivAt q (q' t) t := fun t => (hbd2 _).comp t (hsl t)
  let r : ℝ → ℝ := fun t => i.2 * (Eb i t * p t) + s * (q t * Wb i t)
  let r' : ℝ → ℝ := fun t => i.2 * (e t * p t + Eb i t * p' t) +
    s * (q' t * Wb i t + q t * w t)
  have hr : ∀ t, HasDerivAt r (r' t) t := fun t =>
    (((a1 t).mul (hp t)).const_mul i.2).add (((hq t).mul (b1 t)).const_mul s)
  have hsum : ∀ t, hh i s t = MM i * lam i / kk i * p t + r t := by
    intro t
    simp only [hh, AA_eq hi, r, p, q]
    ring
  -- pointwise sizes, with `z = ρ⁻¹ ≤ 1`
  have hz : ∀ t, 0 < (rho t)⁻¹ ∧ (rho t)⁻¹ ≤ 1 := fun t =>
    ⟨inv_pos.2 (rho_pos t), inv_le_one_of_one_le₀ (one_le_rho t)⟩
  have z2 : ∀ t, rho t ^ (-2 : ℤ) = (rho t)⁻¹ ^ 2 := fun t => by
    rw [zpow_neg, inv_pow]
    norm_cast
  have z3 : ∀ t, rho t ^ (-2 - 1 : ℤ) = (rho t)⁻¹ ^ 3 := fun t => by
    rw [show (-2 - 1 : ℤ) = -3 by norm_num, zpow_neg, inv_pow]
    norm_cast
  have z1 : ∀ t, rho t ^ (-1 : ℤ) = (rho t)⁻¹ := fun t => zpow_neg_one _
  have z2' : ∀ t, rho t ^ (-1 - 1 : ℤ) = (rho t)⁻¹ ^ 2 := fun t => by
    rw [show (-1 - 1 : ℤ) = -2 by norm_num]
    exact z2 t
  have Ep : ∀ t, |p t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (bb_nonneg _)]
    exact bb_le _
  have Ep' : ∀ t, |p' t| ≤ B * C3 * s * (rho t)⁻¹ := fun t => by
    have := mul_le_mul (f4 (s * LQ i t)).1 (mul_le_mul_of_nonneg_left (c2 t) hs.le)
      (by positivity) (by positivity)
    rw [abs_mul, abs_mul s, abs_of_pos hs]
    refine this.trans (le_of_eq ?_)
    ring
  have Eq' : ∀ t, |q' t| ≤ B * C3 * (rho t)⁻¹ := fun t => by
    have := mul_le_mul (f4 (s * LQ i t)).2 (mul_le_mul_of_nonneg_left (c2 t) hs.le)
      (by positivity) (by positivity)
    rw [abs_mul, abs_mul s, abs_of_pos hs]
    refine this.trans ?_
    have h1 : 0 ≤ B * C3 * (rho t)⁻¹ := by have := (hz t).1; positivity
    nlinarith
  have hr0 : ∀ t, |r t| ≤ η * K0 * (rho t)⁻¹ := by
    intro t
    obtain ⟨g0, g1⟩ := hz t
    have h1 : |Eb i t * p t| ≤ C1 * (rho t)⁻¹ := by
      have := a2 t
      rw [z2] at this
      rw [abs_mul]
      calc |Eb i t| * |p t| ≤ C1 * (rho t)⁻¹ ^ 2 * 1 :=
            mul_le_mul this (Ep t) (abs_nonneg _) (by positivity)
        _ ≤ C1 * (rho t)⁻¹ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (by nlinarith) hC1
    have h2 : |q t * Wb i t| ≤ B * C2 * (rho t)⁻¹ := by
      have := b2 t
      rw [z1] at this
      rw [abs_mul]
      refine (mul_le_mul (f4 _).1 this (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    have h3 : C1 ≤ K0 ∧ B * C2 ≤ K0 := by
      constructor
      · calc C1 = 1 * C1 * 1 := by ring
          _ ≤ B * (C1 + C2) * (1 + C3) := by gcongr <;> linarith
      · calc B * C2 = B * C2 * 1 := by ring
          _ ≤ B * (C1 + C2) * (1 + C3) := by gcongr <;> linarith
    calc |r t| ≤ i.2 * |Eb i t * p t| + s * |q t * Wb i t| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul i.2, abs_mul s, abs_of_pos hd, abs_of_pos hs]
      _ ≤ i.2 * (K0 * (rho t)⁻¹) + s * (K0 * (rho t)⁻¹) := by
          gcongr
          · exact h1.trans (by gcongr; exact h3.1)
          · exact h2.trans (by gcongr; exact h3.2)
      _ = _ := by rw [hη]; ring
  have hr1 : ∀ t, |r' t| ≤ η * K0 * (rho t)⁻¹ ^ 2 := by
    intro t
    obtain ⟨g0, g1⟩ := hz t
    have a2t := a2 t
    have a3t := a3 t
    have b2t := b2 t
    have b3t := b3 t
    rw [z2] at a2t
    rw [z3] at a3t
    rw [z1] at b2t
    rw [z2'] at b3t
    have y3 : (rho t)⁻¹ ^ 3 ≤ (rho t)⁻¹ ^ 2 := pow_le_pow_of_le_one g0.le g1 (by norm_num)
    have h1 : |e t * p t + Eb i t * p' t| ≤ (C1 + C1 * (B * C3)) * (rho t)⁻¹ ^ 2 := by
      calc |e t * p t + Eb i t * p' t| ≤ |e t| * |p t| + |Eb i t| * |p' t| := by
            rw [← abs_mul, ← abs_mul]
            exact abs_add_le _ _
        _ ≤ C1 * (rho t)⁻¹ ^ 3 * 1 + C1 * (rho t)⁻¹ ^ 2 * (B * C3 * s * (rho t)⁻¹) := by
            gcongr
            · exact Ep t
            · exact Ep' t
        _ = C1 * (rho t)⁻¹ ^ 3 + C1 * (B * C3) * (rho t)⁻¹ ^ 2 * (s * (rho t)⁻¹) := by ring
        _ ≤ C1 * (rho t)⁻¹ ^ 2 + C1 * (B * C3) * (rho t)⁻¹ ^ 2 * 1 := by
            gcongr
            nlinarith
        _ = _ := by ring
    have h2 : |q' t * Wb i t + q t * w t| ≤ (B * C3 * C2 + B * C2) * (rho t)⁻¹ ^ 2 := by
      calc |q' t * Wb i t + q t * w t| ≤ |q' t| * |Wb i t| + |q t| * |w t| := by
            rw [← abs_mul, ← abs_mul]
            exact abs_add_le _ _
        _ ≤ B * C3 * (rho t)⁻¹ * (C2 * (rho t)⁻¹) + B * (C2 * (rho t)⁻¹ ^ 2) := by
            gcongr
            · exact Eq' t
            · exact (f4 _).1
        _ = _ := by ring
    have h3 : C1 + C1 * (B * C3) ≤ K0 ∧ B * C3 * C2 + B * C2 ≤ K0 := by
      have u1 : 0 ≤ B * C2 * (1 + C3) := by positivity
      have u2 : 0 ≤ B * C1 * (1 + C3) := by positivity
      have u3 : 0 ≤ (B - 1) * C1 := mul_nonneg (by linarith) hC1
      constructor <;> rw [hK0] <;> nlinarith
    calc |r' t| ≤ i.2 * |e t * p t + Eb i t * p' t| + s * |q' t * Wb i t + q t * w t| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul i.2, abs_mul s, abs_of_pos hd, abs_of_pos hs]
      _ ≤ i.2 * (K0 * (rho t)⁻¹ ^ 2) + s * (K0 * (rho t)⁻¹ ^ 2) := by
          gcongr
          · exact h1.trans (by gcongr; exact h3.1)
          · exact h2.trans (by gcongr; exact h3.2)
      _ = _ := by rw [hη]; ring
  have hp1 : ∀ t, |p' t| ≤ s * K1 * (rho t)⁻¹ := fun t => by
    refine (Ep' t).trans ?_
    have : 0 ≤ B * C3 * s * (rho t)⁻¹ := by have := (hz t).1; positivity
    rw [hK1]
    nlinarith
  have hp2 : ∀ x y, |x| ≤ |y| → |p x - p y| ≤ s * K1 * (1 + Real.log (rho y / rho x)) := by
    intro x y hxy
    have h1 : |p x - p y| ≤ B * |s * LQ i x - s * LQ i y| := by
      have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v _ => (hbd v).hasDerivWithinAt) (fun v _ => (f4 v).1) (mem_univ (s * LQ i y))
        (mem_univ (s * LQ i x))
      simpa [Real.norm_eq_abs] using this
    have h2 : 0 ≤ Real.log (rho y / rho x) :=
      Real.log_nonneg ((one_le_div (rho_pos x)).2 (rho_mono hxy))
    have h3 : |LQ i x - LQ i y| ≤ 2 * Real.log (rho y / rho x) + C3 := by
      rw [Real.log_div (rho_pos y).ne' (rho_pos x).ne'] at *
      rw [abs_le]
      constructor <;> linarith [c3 x, c4 x, c3 y, c4 y]
    rw [← mul_sub, abs_mul, abs_of_pos hs] at h1
    refine h1.trans ?_
    have h4 : |LQ i x - LQ i y| ≤ 2 * C3 * (1 + Real.log (rho y / rho x)) := by nlinarith
    calc B * (s * |LQ i x - LQ i y|) ≤ B * (s * (2 * C3 * (1 + Real.log (rho y / rho x)))) := by
          gcongr
      _ = _ := by rw [hK1]; ring
  set c : ℝ := MM i * lam i / kk i with hc
  have hcb : c ^ 2 ≤ 16 / i.2 ^ 4 := by
    have l0 := lam2_ge i
    have l1 := lam_ge i
    have l2 := lam_sq i
    have k1 := kk_ge i
    have hM : c = 2 / (lam i * i.2 ^ 2 * kk i) := by
      rw [hc, MM, ← l2]
      field_simp
    have h1 : 0 < c := by rw [hM]; positivity
    have h2 : c ≤ 2 / i.2 ^ 2 := by
      rw [hM]
      gcongr
      have : 1 ≤ lam i * kk i := by nlinarith
      have h3 : 0 < i.2 ^ 2 := by positivity
      nlinarith
    calc c ^ 2 ≤ (2 / i.2 ^ 2) ^ 2 := pow_le_pow_left₀ h1.le h2 2
      _ = 4 / i.2 ^ 4 := by rw [div_pow, ← pow_mul]; norm_num
      _ ≤ _ := by gcongr; norm_num
  have key := combine p p' r r' c s (s * K1) (η * K0) hs hs1 (by positivity) (by positivity)
    hr hr0 hr1 hp hp1 hp2 (by
      intro x y hxy hx1
      have hx0 : 0 < rho x ^ 2 := pow_pos (rho_pos x) 2
      have hy2 : rho x ^ 2 ≤ rho y ^ 2 := pow_le_pow_left₀ (rho_pos x).le (rho_mono hxy) 2
      constructor
      · exact bb_zero (hx1.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log hx0 (QQ_ge i x)) hs.le))
      · exact bb_zero (hx1.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log hx0 (hy2.trans (QQ_ge i y))) hs.le)))
  simp_rw [hsum]
  refine key.trans ?_
  gcongr 2 * (Ck * ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 18 * (5 * (s * K1)) ^ 2 * c ^ 2 * (5 / s) =
      18 * 25 * 5 * K1 ^ 2 * s * c ^ 2 := by field_simp; ring
  have h2 : 18 * 25 * 5 * K1 ^ 2 * s * c ^ 2 ≤
      18 * 25 * 5 * K1 ^ 2 * s * (16 / i.2 ^ 4) := by gcongr
  have h3 : 0 ≤ 18 * 25 * 16 * 5 * K1 ^ 2 * η ^ 2 := by positivity
  have h4 : 0 ≤ 18 * 16 * 4 * K0 ^ 2 * (s / i.2 ^ 4) := by positivity
  rw [h1]
  calc _ ≤ 18 * 25 * 5 * K1 ^ 2 * s * (16 / i.2 ^ 4) + 18 * (4 * (η * K0)) ^ 2 * 4 := by
        linarith
    _ = 18 * 25 * 16 * 5 * K1 ^ 2 * (s / i.2 ^ 4) + 18 * 16 * 4 * K0 ^ 2 * η ^ 2 := by
        ring
    _ ≤ _ := by
        rw [add_mul, mul_add, mul_add]
        linarith

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-! Interior estimate for one cluster, in plain coordinates `x, y`. -/

noncomputable def dd (a x y : ℝ) : ℝ := (x - a) ^ 2 + (y + 1) ^ 2
noncomputable def qd (x y : ℝ) : ℝ := 1 + x ^ 2 + y ^ 2
/-- The potential before the cut-off. -/
noncomputable def po (M a x y : ℝ) : ℝ := M * (a * x - y) + 1 / 2 * Real.log (dd a x y)
noncomputable def cu (s x y : ℝ) : ℝ := bb (s * Real.log (qd x y))

noncomputable def pox (M a x y : ℝ) : ℝ := M * a + (x - a) / dd a x y
noncomputable def poy (M a x y : ℝ) : ℝ := -M + (y + 1) / dd a x y
noncomputable def poxx (a x y : ℝ) : ℝ := ((y + 1) ^ 2 - (x - a) ^ 2) / dd a x y ^ 2
/-- First and second derivative of the cut-off in the direction with coordinate `x`. -/
noncomputable def cux (s x q : ℝ) : ℝ := deriv bb (s * Real.log q) * (s * (2 * x / q))
noncomputable def cuxx (s x q : ℝ) : ℝ :=
  deriv (deriv bb) (s * Real.log q) * (s * (2 * x / q)) ^ 2 +
    deriv bb (s * Real.log q) * (s * (2 / q - 4 * x ^ 2 / q ^ 2))

theorem qd_pos (x y : ℝ) : 0 < qd x y := by unfold qd; positivity

theorem bb_d (v : ℝ) : HasDerivAt bb (deriv bb v) v :=
  ((bb_smooth.differentiable (by simp)) v).hasDerivAt

theorem bb_d2 (v : ℝ) : HasDerivAt (deriv bb) (deriv (deriv bb) v) v :=
  (((contDiff_infty_iff_deriv.1 bb_smooth).2.differentiable (by simp)) v).hasDerivAt

/-- Derivative in `x` of a function of `c + x²`. -/
theorem cut_d (s c x : ℝ) (h : 0 < c + x ^ 2) :
    HasDerivAt (fun x => bb (s * Real.log (c + x ^ 2))) (cux s x (c + x ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => c + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add c
  exact (bb_d _).comp x ((h1.log h.ne').const_mul s)

theorem cut_d2 (s c x : ℝ) (h : 0 < c + x ^ 2) :
    HasDerivAt (fun x => cux s x (c + x ^ 2)) (cuxx s x (c + x ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => c + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add c
  have h2 := (bb_d2 _).comp x ((h1.log h.ne').const_mul s)
  have h3 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have h4 := (h3.div h1 h.ne').const_mul s
  refine (h2.mul h4).congr_deriv ?_
  show deriv (deriv bb) (s * Real.log (c + x ^ 2)) * (s * (2 * x / (c + x ^ 2))) *
      (s * (2 * x / (c + x ^ 2))) + deriv bb (s * Real.log (c + x ^ 2)) *
      (s * ((2 * (c + x ^ 2) - 2 * x * (2 * x)) / (c + x ^ 2) ^ 2)) = _
  have e1 : (2 * (c + x ^ 2) - 2 * x * (2 * x)) / (c + x ^ 2) ^ 2 =
      2 / (c + x ^ 2) - 4 * x ^ 2 / (c + x ^ 2) ^ 2 := by
    field_simp
    ring
  rw [e1]
  unfold cuxx
  ring

theorem po_dx (M a x y : ℝ) (h : 0 < dd a x y) :
    HasDerivAt (fun x => po M a x y) (pox M a x y) x := by
  have h1 : HasDerivAt (fun x : ℝ => dd a x y) (2 * (x - a)) x := by
    have := (((hasDerivAt_id x).sub_const a).pow 2).add_const ((y + 1) ^ 2)
    refine this.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun x : ℝ => M * (a * x - y)) (M * a) x := by
    have := (((hasDerivAt_id x).const_mul a).sub_const y).const_mul M
    refine this.congr_deriv ?_
    simp
  refine (h2.add ((h1.log h.ne').const_mul (1 / 2))).congr_deriv ?_
  unfold pox
  ring

theorem po_dy (M a x y : ℝ) (h : 0 < dd a x y) :
    HasDerivAt (fun y => po M a x y) (poy M a x y) y := by
  have h1 : HasDerivAt (fun y : ℝ => dd a x y) (2 * (y + 1)) y := by
    have := (((hasDerivAt_id y).add_const (1 : ℝ)).pow 2).const_add ((x - a) ^ 2)
    refine this.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun y : ℝ => M * (a * x - y)) (-M) y := by
    have := ((hasDerivAt_id y).const_sub (a * x)).const_mul M
    refine this.congr_deriv ?_
    simp
  refine (h2.add ((h1.log h.ne').const_mul (1 / 2))).congr_deriv ?_
  unfold poy
  ring

theorem po_dxx (M a x y : ℝ) (h : 0 < dd a x y) :
    HasDerivAt (fun x => pox M a x y) (poxx a x y) x := by
  have h1 : HasDerivAt (fun x : ℝ => dd a x y) (2 * (x - a)) x := by
    have := (((hasDerivAt_id x).sub_const a).pow 2).add_const ((y + 1) ^ 2)
    refine this.congr_deriv ?_
    simp
  refine ((((hasDerivAt_id x).sub_const a).div h1 h.ne').const_add (M * a)).congr_deriv ?_
  unfold poxx
  simp only [id]
  congr 1
  unfold dd
  ring

theorem po_dyy (M a x y : ℝ) (h : 0 < dd a x y) :
    HasDerivAt (fun y => poy M a x y) (-poxx a x y) y := by
  have h1 : HasDerivAt (fun y : ℝ => dd a x y) (2 * (y + 1)) y := by
    have := (((hasDerivAt_id y).add_const (1 : ℝ)).pow 2).const_add ((x - a) ^ 2)
    refine this.congr_deriv ?_
    simp
  refine ((((hasDerivAt_id y).add_const (1 : ℝ)).div h1 h.ne').const_add (-M)).congr_deriv ?_
  unfold poxx
  simp only [id]
  rw [← neg_div]
  congr 1
  unfold dd
  ring

/-- Laplacian of the cut-off potential. The second derivatives of the potential cancel. -/
noncomputable def lap (M a s x y : ℝ) : ℝ :=
  2 * (pox M a x y * cux s x (qd x y) + poy M a x y * cux s y (qd x y)) +
    po M a x y * (cuxx s x (qd x y) + cuxx s y (qd x y))

theorem cux_bd (B s x q : ℝ) (hB : ∀ v, |deriv bb v| ≤ B) (hs : 0 < s) (hq : 0 < q)
    (hx : x ^ 2 ≤ q) : |cux s x q| ≤ 2 * B * s * (Real.sqrt q)⁻¹ := by
  have hr : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have h1 : |x| ≤ Real.sqrt q := Real.abs_le_sqrt hx
  have h2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h3 : |2 * x / q| ≤ 2 * (Real.sqrt q)⁻¹ := by
    rw [abs_div, abs_mul, abs_of_pos hq, abs_two, div_le_iff₀ hq]
    calc 2 * |x| ≤ 2 * Real.sqrt q := by linarith
      _ = 2 * (Real.sqrt q)⁻¹ * Real.sqrt q ^ 2 := by field_simp
      _ = _ := by rw [h2]
  unfold cux
  rw [abs_mul, abs_mul, abs_of_pos hs]
  calc _ ≤ B * (s * (2 * (Real.sqrt q)⁻¹)) := by
        gcongr
        exact hB _
    _ = _ := by ring

theorem cuxx_bd (B s x q : ℝ) (hB : ∀ v, |deriv bb v| ≤ B) (hB2 : ∀ v, |deriv (deriv bb) v| ≤ B)
    (hs : 0 < s) (hs1 : s ≤ 1) (hq : 0 < q) (hx : x ^ 2 ≤ q) :
    |cuxx s x q| ≤ 10 * B * s * q⁻¹ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hi := inv_pos.2 hq
  have e1 : x ^ 2 * q⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hq]
    exact hx
  have e0 : 0 ≤ x ^ 2 * q⁻¹ := by positivity
  have h1 : (s * (2 * x / q)) ^ 2 ≤ 4 * s * q⁻¹ := by
    have : (s * (2 * x / q)) ^ 2 = 4 * s * q⁻¹ * (s * (x ^ 2 * q⁻¹)) := by
      rw [div_eq_mul_inv]
      ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  have h2 : |s * (2 / q - 4 * x ^ 2 / q ^ 2)| ≤ 6 * s * q⁻¹ := by
    have : s * (2 / q - 4 * x ^ 2 / q ^ 2) = s * q⁻¹ * (2 - 4 * (x ^ 2 * q⁻¹)) := by
      field_simp
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < s * q⁻¹)]
    have h3 : |2 - 4 * (x ^ 2 * q⁻¹)| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [mul_pos hs hi]
  unfold cuxx
  calc _ ≤ |deriv (deriv bb) (s * Real.log q)| * (s * (2 * x / q)) ^ 2 +
        |deriv bb (s * Real.log q)| * |s * (2 / q - 4 * x ^ 2 / q ^ 2)| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (s * (2 * x / q)))]
    _ ≤ B * (4 * s * q⁻¹) + B * (6 * s * q⁻¹) := by
        gcongr
        · exact hB2 _
        · exact hB _
    _ = _ := by ring

theorem po_bds (M a x y r : ℝ) (hM : 1 ≤ M) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hD : 1 ≤ dd a x y)
    (hr1 : 1 ≤ r) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |pox M a x y| ≤ 2 * M ∧ |poy M a x y| ≤ 2 * M ∧ |po M a x y| ≤ 6 * M * r := by
  have hr0 : 0 < r := by linarith
  have hD0 : 0 < dd a x y := by linarith
  have c1 : |(x - a) / dd a x y| ≤ 1 := by
    rw [abs_div, abs_of_pos hD0, div_le_one hD0]
    refine abs_le_of_sq_le_sq ?_ hD0.le
    have : (x - a) ^ 2 ≤ dd a x y := by unfold dd; linarith [sq_nonneg (y + 1)]
    nlinarith
  have c2 : |(y + 1) / dd a x y| ≤ 1 := by
    rw [abs_div, abs_of_pos hD0, div_le_one hD0]
    refine abs_le_of_sq_le_sq ?_ hD0.le
    have : (y + 1) ^ 2 ≤ dd a x y := by unfold dd; linarith [sq_nonneg (x - a)]
    nlinarith
  have hMa : 0 ≤ M * a := by positivity
  have hMa1 : M * a ≤ M := mul_le_of_le_one_right (by linarith) ha1
  refine ⟨?_, ?_, ?_⟩
  · have h := abs_le.1 c1
    unfold pox
    exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := abs_le.1 c2
    unfold poy
    exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  · have hDr : dd a x y ≤ (3 * r) ^ 2 := by
      have u1 : (x - a) ^ 2 ≤ (2 * r) ^ 2 := by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have := abs_sub x a
        rw [abs_of_nonneg ha] at this
        linarith
      have u2 : (y + 1) ^ 2 ≤ (2 * r) ^ 2 := by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have := abs_add_le y 1
        rw [abs_one] at this
        linarith
      unfold dd
      linarith [sq_nonneg r, show (3 * r) ^ 2 = (2 * r) ^ 2 + (2 * r) ^ 2 + r ^ 2 by ring]
    have e1 : Real.log (dd a x y) ≤ 2 * (3 * r) := by
      refine (Real.log_le_log hD0 hDr).trans ?_
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 3 * r)
      push_cast
      linarith
    have e2 : 0 ≤ Real.log (dd a x y) := Real.log_nonneg hD
    have e3 : |a * x - y| ≤ 2 * r := by
      have h1 : |a * x| ≤ r := by
        rw [abs_mul, abs_of_nonneg ha]
        exact (mul_le_of_le_one_left (abs_nonneg x) ha1).trans hx
      exact (abs_sub _ _).trans (by linarith)
    have e4 : |M * (a * x - y)| ≤ M * (2 * r) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < M)]
      exact mul_le_mul_of_nonneg_left e3 (by linarith)
    have e5 : |1 / 2 * Real.log (dd a x y)| ≤ 3 * r := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) e2)]
      linarith
    have e6 := mul_le_mul_of_nonneg_right hM hr0.le
    unfold po
    refine (abs_add_le _ _).trans ?_
    linarith

/-- Pointwise bound of the Laplacian where the pole is at distance at least one. -/
theorem lap_bd (B M a s x y : ℝ) (hB : ∀ v, |deriv bb v| ≤ B)
    (hB2 : ∀ v, |deriv (deriv bb) v| ≤ B) (hs : 0 < s) (hs1 : s ≤ 1) (hM : 1 ≤ M)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hD : 1 ≤ dd a x y) :
    |lap M a s x y| ≤ 200 * B * M * s * (Real.sqrt (qd x y))⁻¹ := by
  have hq := qd_pos x y
  set r : ℝ := Real.sqrt (qd x y) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hq
  have hr2 : r ^ 2 = qd x y := Real.sq_sqrt hq.le
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hxq : x ^ 2 ≤ qd x y := by unfold qd; linarith [sq_nonneg y]
  have hyq : y ^ 2 ≤ qd x y := by unfold qd; linarith [sq_nonneg x]
  have hx : |x| ≤ r := Real.abs_le_sqrt hxq
  have hy : |y| ≤ r := Real.abs_le_sqrt hyq
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by unfold qd; linarith [sq_nonneg x, sq_nonneg y])
  have b1 := cux_bd B s x _ hB hs hq hxq
  have b2 := cux_bd B s y _ hB hs hq hyq
  have b3 := cuxx_bd B s x _ hB hB2 hs hs1 hq hxq
  have b4 := cuxx_bd B s y _ hB hB2 hs hs1 hq hyq
  have hD0 : 0 < dd a x y := by linarith
  obtain ⟨d1, d2, d3⟩ := po_bds M a x y r hM ha ha1 hD hr1 hx hy
  have hqi : (qd x y)⁻¹ = r⁻¹ * r⁻¹ := by rw [← hr2, pow_two, mul_inv]
  have hri := inv_pos.2 hr0
  rw [hqi] at b3 b4
  unfold lap
  calc _ ≤ 2 * (|pox M a x y| * |cux s x (qd x y)| + |poy M a x y| * |cux s y (qd x y)|) +
        |po M a x y| * (|cuxx s x (qd x y)| + |cuxx s y (qd x y)|) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_two, ← abs_mul, ← abs_mul]
          gcongr
          exact abs_add_le _ _
        · rw [abs_mul]
          gcongr
          exact abs_add_le _ _
    _ ≤ 2 * (2 * M * (2 * B * s * r⁻¹) + 2 * M * (2 * B * s * r⁻¹)) +
        6 * M * r * (10 * B * s * (r⁻¹ * r⁻¹) + 10 * B * s * (r⁻¹ * r⁻¹)) := by gcongr
    _ = 136 * B * M * s * r⁻¹ := by field_simp; ring
    _ ≤ _ := by
        have : 0 ≤ B * M * s * r⁻¹ := by positivity
        nlinarith

/-- On the box `-1 ≤ x ≤ 1`, `3 ≤ y ≤ 4` the second derivative is bounded below. -/
theorem poxx_ge (a x y : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : -1 ≤ x) (hx1 : x ≤ 1)
    (hy : 3 ≤ y) (hy1 : y ≤ 4) : 1 / 100 ≤ poxx a x y := by
  have h1 : (x - a) ^ 2 ≤ 4 := by nlinarith
  have h2 : 16 ≤ (y + 1) ^ 2 := by nlinarith
  have h3 : (y + 1) ^ 2 ≤ 25 := by nlinarith
  have h4 : 0 < dd a x y := by unfold dd; nlinarith [sq_nonneg (x - a)]
  have h5 : dd a x y ≤ 29 := by unfold dd; linarith
  unfold poxx
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-! The boundary curve with infinitely many bends. -/

noncomputable def bump (x : ℝ) : ℝ := Real.smoothTransition ((1 / 16 - x ^ 2) * (64 / 3))

theorem bump_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bump :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem bump_one {x : ℝ} (h : |x| ≤ 1 / 8) : bump x = 1 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at h1
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem bump_zero {x : ℝ} (h : 1 / 4 ≤ |x|) : bump x = 0 := by
  have h1 := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at h1
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem tau_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) tau := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rho :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by
      have := sq_nonneg x
      simp only [id]
      positivity
  exact contDiff_id.mul (h.inv fun x => (rho_pos x).ne')

/-- One bend: the angle as a function of `x`, centred at `c`, width `e`. -/
noncomputable def ang (d e c x : ℝ) : ℝ := Real.arctan (d * tau ((x - c) / e))

noncomputable def angd (d e c x : ℝ) : ℝ :=
  1 / (1 + (d * tau ((x - c) / e)) ^ 2) * (d * ((rho ((x - c) / e))⁻¹ ^ 3 * (1 / e)))

theorem ang_deriv (d e c x : ℝ) : HasDerivAt (ang d e c) (angd d e c x) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x - c) / e) (1 / e) x :=
    ((hasDerivAt_id x).sub_const c).div_const e
  exact (((tau_deriv _).comp x h1).const_mul d).arctan

theorem ang_smooth (d e c : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ang d e c) := by
  refine Real.contDiff_arctan.comp (contDiff_const.mul (tau_smooth.comp ?_))
  fun_prop

theorem angd_eq (d e c : ℝ) : angd d e c = deriv (ang d e c) :=
  funext fun x => (ang_deriv d e c x).deriv.symm

theorem angd_smooth (d e c : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (angd d e c) := by
  rw [angd_eq]
  exact (contDiff_infty_iff_deriv.1 (ang_smooth d e c)).2

theorem angd_nonneg {d e : ℝ} (hd : 0 < d) (he : 0 < e) (c x : ℝ) : 0 ≤ angd d e c x := by
  have := inv_pos.2 (rho_pos ((x - c) / e))
  unfold angd
  positivity

theorem ang_bd {d : ℝ} (hd : 0 < d) (e c x : ℝ) : |ang d e c x| ≤ d := by
  have h1 : |d * tau ((x - c) / e)| ≤ d := by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le (abs_tau _)
  have h2 : ∀ y : ℝ, |Real.arctan y| ≤ |y| := by
    intro y
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
      (fun z _ => (Real.hasDerivAt_arctan z).hasDerivWithinAt) (fun z _ => by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
        linarith [sq_nonneg z]) (mem_univ 0) (mem_univ y)
    simpa [Real.norm_eq_abs] using this
  exact (h2 _).trans h1

/-- The localized bend, zero to the left of `c - 1/4` and constant to the right of `c + 1/4`. -/
noncomputable def bend (d e c x : ℝ) : ℝ := ∫ t in (c - 1)..x, angd d e c t * bump (t - c)

theorem bend_int_smooth (d e c : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => angd d e c t * bump (t - c)) :=
  (angd_smooth d e c).mul (bump_smooth.comp (by fun_prop))

theorem bend_deriv (d e c x : ℝ) :
    HasDerivAt (bend d e c) (angd d e c x * bump (x - c)) x := by
  have h := (bend_int_smooth d e c).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem bend_smooth (d e c : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bend d e c) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (bend_deriv d e c x).differentiableAt, ?_⟩
  have : deriv (bend d e c) = fun t => angd d e c t * bump (t - c) :=
    funext fun x => (bend_deriv d e c x).deriv
  rw [this]
  exact bend_int_smooth d e c

theorem bend_mono {d e : ℝ} (hd : 0 < d) (he : 0 < e) (c : ℝ) : Monotone (bend d e c) :=
  monotone_of_hasDerivAt_nonneg (bend_deriv d e c) fun x =>
    mul_nonneg (angd_nonneg hd he c x) (Real.smoothTransition.nonneg _)

theorem bend_left (d e c x : ℝ) (h : x ≤ c - 1 / 4) : bend d e c x = 0 := by
  unfold bend
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro t ht
  have h1 : t ≤ c - 1 / 4 := ht.2.trans (max_le (by linarith) h)
  show angd d e c t * bump (t - c) = 0
  rw [bump_zero, mul_zero]
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem bend_right (d e c x y : ℝ) (hx : c + 1 / 4 ≤ x) (hy : c + 1 / 4 ≤ y) :
    bend d e c x = bend d e c y := by
  have h : ∀ u v, c + 1 / 4 ≤ u → u ≤ v → bend d e c u = bend d e c v := by
    intro u v hu huv
    have hc := (bend_int_smooth d e c).continuous
    unfold bend
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (c - 1) u)
      (hc.intervalIntegrable u v)]
    rw [intervalIntegral.integral_congr (a := u) (b := v) (g := fun _ => (0 : ℝ)),
      intervalIntegral.integral_zero, add_zero]
    intro t ht
    rw [uIcc_of_le huv] at ht
    show angd d e c t * bump (t - c) = 0
    rw [bump_zero, mul_zero]
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.1]
  rcases le_total x y with h1 | h1
  · exact h x y hx h1
  · exact (h y x hy h1).symm

theorem bend_mid (d e c x : ℝ) (hx : |x - c| ≤ 1 / 8) :
    bend d e c x = bend d e c c + ang d e c x := by
  have hc := (bend_int_smooth d e c).continuous
  have h0 : ang d e c c = 0 := by simp [ang, tau]
  have h1 : ∫ t in c..x, angd d e c t * bump (t - c) = ang d e c x - ang d e c c := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ang_deriv d e c t)
      ((angd_smooth d e c).continuous.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    show angd d e c t * bump (t - c) = angd d e c t
    rw [bump_one, mul_one]
    have h2 := abs_sub_left_of_mem_uIcc ht
    exact h2.trans hx
  rw [h0, sub_zero] at h1
  rw [← h1]
  unfold bend
  exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)).symm

theorem bend_nonneg {d e : ℝ} (hd : 0 < d) (he : 0 < e) (c x : ℝ) : 0 ≤ bend d e c x := by
  rw [← bend_left d e c (min x (c - 1 / 4)) (min_le_right _ _)]
  exact bend_mono hd he c (min_le_left _ _)

theorem bend_le {d e : ℝ} (hd : 0 < d) (he : 0 < e) (c x : ℝ) : bend d e c x ≤ 2 * d := by
  have hg : Monotone fun x => ang d e c x - bend d e c x := by
    refine monotone_of_hasDerivAt_nonneg
      (fun x => (ang_deriv d e c x).sub (bend_deriv d e c x)) fun x => ?_
    have h1 := angd_nonneg hd he c x
    have h2 : bump (x - c) ≤ 1 := Real.smoothTransition.le_one _
    show 0 ≤ angd d e c x - angd d e c x * bump (x - c)
    nlinarith
  have h1 := hg (min_le_left x (c - 1 / 4))
  have h2 := bend_left d e c (min x (c - 1 / 4)) (min_le_right _ _)
  have h3 := abs_le.1 (ang_bd hd e c x)
  have h4 := abs_le.1 (ang_bd hd e c (min x (c - 1 / 4)))
  simp only [h2] at h1
  linarith

/-- The curve: smooth, with increasing slope in `[0,1]`, and the model profile near each `k`. -/
theorem curve_exists (d e : ℕ → ℝ) (hd : ∀ k, 0 < d k) (hd1 : ∀ k, d k ≤ 1 / 40 * (1 / 2) ^ k)
    (he : ∀ k, 0 < e k) :
    ∃ φ φ' : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x, HasDerivAt φ (φ' x) x) ∧
      Monotone φ' ∧ (∀ x, 0 ≤ φ' x ∧ φ' x ≤ 1) ∧
      ∀ k : ℕ, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
        ∀ x : ℝ, |x - (k : ℝ)| ≤ 1 / 8 → φ' x = qq (a, d k) ((x - (k : ℝ)) / e k) := by
  let w : ℕ → ℝ → ℝ := fun k => bend (d k) (e k) (k : ℝ)
  have sg : Summable fun k : ℕ => 2 * (1 / 40 * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_two.mul_left _).mul_left 2
  have hw1 : ∀ k x, w k x ≤ 2 * (1 / 40 * (1 / 2 : ℝ) ^ k) := fun k x =>
    (bend_le (hd k) (he k) k x).trans (by linarith [hd1 k])
  have hw0 : ∀ k x, 0 ≤ w k x := fun k x => bend_nonneg (hd k) (he k) k x
  have hws : ∀ x, Summable fun k => w k x := fun x =>
    Summable.of_nonneg_of_le (hw0 · x) (hw1 · x) sg
  let θ : ℝ → ℝ := fun x => ∑' k, w k x
  have hθ0 : ∀ x, 0 ≤ θ x := fun x => tsum_nonneg (hw0 · x)
  have hθ1 : ∀ x, θ x ≤ 1 / 10 := by
    intro x
    refine ((hws x).tsum_le_tsum (hw1 · x) sg).trans (le_of_eq ?_)
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_two]
    norm_num
  have hθm : Monotone θ := fun x y hxy =>
    (hws x).tsum_le_tsum (fun k => bend_mono (hd k) (he k) k hxy) (hws y)
  -- locally the sum is finite
  have hloc : ∀ N : ℕ, ∀ x < (N : ℝ) - 1 / 4, θ x = ∑ k ∈ Finset.range N, w k x := by
    intro N x hx
    refine tsum_eq_sum fun k hk => ?_
    have hk' : N ≤ k := by simpa using hk
    have : (N : ℝ) ≤ k := by exact_mod_cast hk'
    exact bend_left _ _ _ _ (by linarith)
  have hθs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (x + 1 / 4)
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => ∑ k ∈ Finset.range N, w k x :=
      ContDiff.sum fun k _ => bend_smooth _ _ _
    refine h1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show x < (N : ℝ) - 1 / 4 by linarith)] with y hy
    exact hloc N y hy
  have hpi := Real.pi_gt_three
  have hcos : ∀ x, 0 < Real.cos (θ x) := fun x =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ0 x], by linarith [hθ1 x]⟩
  let φ' : ℝ → ℝ := fun x => Real.tan (θ x)
  have hs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ' := by
    have h1 : φ' = fun x => Real.sin (θ x) / Real.cos (θ x) :=
      funext fun x => Real.tan_eq_sin_div_cos _
    rw [h1]
    exact (Real.contDiff_sin.comp hθs).div (Real.contDiff_cos.comp hθs) fun x => (hcos x).ne'
  have hb : ∀ x, 0 ≤ φ' x ∧ φ' x ≤ 1 := by
    intro x
    constructor
    · exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two (hθ0 x) (by linarith [hθ1 x])
    · rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hθ0 x], by linarith [hθ1 x]⟩
        ⟨by linarith, by linarith⟩ (by linarith [hθ1 x])
  have hder : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, φ' t) (φ' x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hs'.continuous.intervalIntegrable _ _)
      (hs'.continuous.stronglyMeasurableAtFilter _ _) hs'.continuous.continuousAt
  refine ⟨fun x => ∫ t in (0 : ℝ)..x, φ' t, φ', ?_, hder, ?_, hb, ?_⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hder x).differentiableAt, ?_⟩
    rw [show deriv (fun x => ∫ t in (0 : ℝ)..x, φ' t) = φ' from funext fun x => (hder x).deriv]
    exact hs'
  · intro x y hxy
    exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hθ0 x], by linarith [hθ1 x]⟩
      ⟨by linarith [hθ0 y], by linarith [hθ1 y]⟩ (hθm hxy)
  · intro k
    refine ⟨φ' k, (hb k).1, (hb k).2, fun x hx => ?_⟩
    have hx' := abs_le.1 hx
    have e1 : θ x = θ k + ang (d k) (e k) k x := by
      have h1 : ∀ j, w j x = w j k + if j = k then ang (d k) (e k) k x else 0 := by
        intro j
        by_cases hj : j = k
        · rw [if_pos hj, hj]
          exact bend_mid _ _ _ _ hx
        · rw [if_neg hj, add_zero]
          rcases lt_or_gt_of_ne hj with h2 | h2
          · have h3 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h2
            exact bend_right _ _ _ _ _ (by linarith) (by linarith)
          · have h3 : (k : ℝ) + 1 ≤ j := by exact_mod_cast h2
            show bend _ _ _ _ = bend _ _ _ _
            rw [bend_left _ _ _ _ (by linarith), bend_left _ _ _ _ (by linarith)]
      have h2 : Summable fun j => if j = k then ang (d k) (e k) k x else 0 :=
        (hasSum_ite_eq k _).summable
      calc θ x = ∑' j, (w j k + if j = k then ang (d k) (e k) k x else 0) := tsum_congr h1
        _ = _ := by rw [(hws k).tsum_add h2, tsum_ite_eq]
    set σ : ℝ := d k * tau ((x - k) / e k) with hσ
    have i0 : ((φ' k, d k) : ℝ × ℝ) ∈ S0 := by
      refine ⟨hb k, hd k, (hd1 k).trans ?_⟩
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hw := ww_id i0 ((x - k) / e k)
    have hden := den_ge i0 ((x - k) / e k)
    have hden0 : (1 - φ' k * σ) ≠ 0 := by
      have : 1 - φ' k * σ = 1 + -(φ' k * d k) * tau ((x - k) / e k) := by rw [hσ]; ring
      rw [this]
      exact (lt_of_lt_of_le (by norm_num) hden).ne'
    have e2 : φ' x = (φ' k + σ) / (1 - φ' k * σ) := by
      show Real.tan (θ x) = _
      have hc1 : Real.cos (ang (d k) (e k) k x) ≠ 0 := (Real.cos_arctan_pos _).ne'
      have ht : Real.tan (ang (d k) (e k) k x) = σ := Real.tan_arctan _
      rw [e1, Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add]
      have h5 : Real.sin (ang (d k) (e k) k x) = σ * Real.cos (ang (d k) (e k) k x) := by
        rw [← ht, Real.tan_mul_cos hc1]
      have h6 : Real.sin (θ k) = φ' k * Real.cos (θ k) := (Real.tan_mul_cos (hcos k).ne').symm
      have hck := (hcos k).ne'
      rw [h5, h6]
      have h7 : Real.cos (θ k) * Real.cos (ang (d k) (e k) k x) -
          φ' k * Real.cos (θ k) * (σ * Real.cos (ang (d k) (e k) k x)) =
          Real.cos (θ k) * Real.cos (ang (d k) (e k) k x) * (1 - φ' k * σ) := by ring
      rw [h7]
      field_simp
    have e3 : ww (φ' k, d k) ((x - k) / e k) = (1 - φ' k * σ)⁻¹ := by
      unfold ww
      congr 1
      rw [hσ]
      ring
    rw [e2]
    unfold qq kap lam2
    rw [e3]
    have hσ2 : tau ((x - k) / e k) * d k = σ := by rw [hσ]; ring
    show (φ' k + σ) / (1 - φ' k * σ) = φ' k + d k * ((1 + φ' k ^ 2) *
      (tau ((x - k) / e k) * (1 - φ' k * σ)⁻¹))
    have h8 : d k * ((1 + φ' k ^ 2) * (tau ((x - k) / e k) * (1 - φ' k * σ)⁻¹)) =
        (1 + φ' k ^ 2) * σ * (1 - φ' k * σ)⁻¹ := by rw [← hσ2]; ring
    rw [h8]
    field_simp
    ring

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-! The cluster potential as a smooth compactly supported function on the plane. -/

/-- A smooth function that equals `log` on `[1/2, ∞)`. -/
noncomputable def lg (v : ℝ) : ℝ := Real.log v * Real.smoothTransition (4 * v - 1)

theorem lg_eq {v : ℝ} (h : 1 / 2 ≤ v) : lg v = Real.log v := by
  rw [lg, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem lg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) lg := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v < 1 / 4
  · have h : lg =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hv] with w hw
      have hw' : w < 1 / 4 := hw
      rw [lg, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq h
  · have h0 : v ≠ 0 := by
      intro h
      rw [h] at hv
      norm_num at hv
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun v : ℝ => Real.smoothTransition (4 * v - 1)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact (Real.contDiffAt_log.2 h0).mul h1.contDiffAt

/-- The cluster potential. -/
noncomputable def cl (M a s : ℝ) (z : Pl) : ℝ :=
  (M * (a * z 0 - z 1) + 1 / 2 * lg (dd a (z 0) (z 1))) * cu s (z 0) (z 1)

theorem coord_smooth (i : Fin 2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Pl => z i) := by
  fun_prop

theorem cl_smooth (M a s : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cl M a s) := by
  have h0 := coord_smooth 0
  have h1 := coord_smooth 1
  have hdd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Pl => dd a (z 0) (z 1)) :=
    ((h0.sub contDiff_const).pow 2).add ((h1.add contDiff_const).pow 2)
  have hqd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Pl => qd (z 0) (z 1)) :=
    (contDiff_const.add (h0.pow 2)).add (h1.pow 2)
  have hcu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Pl => cu s (z 0) (z 1)) :=
    bb_smooth.comp (contDiff_const.mul (hqd.log fun z => (qd_pos _ _).ne'))
  exact ((contDiff_const.mul ((contDiff_const.mul h0).sub h1)).add
    (contDiff_const.mul (lg_smooth.comp hdd))).mul hcu

/-- The potential vanishes unless both coordinates are smaller than `exp (1/s)`. -/
theorem cl_zero (M a s : ℝ) (hs : 0 < s) (z : Pl) (h : Real.exp (1 / s) ≤ qd (z 0) (z 1)) :
    cl M a s z = 0 := by
  have h1 : 1 / s ≤ Real.log (qd (z 0) (z 1)) :=
    (Real.le_log_iff_exp_le (qd_pos _ _)).2 h
  have h2 : 1 ≤ s * Real.log (qd (z 0) (z 1)) := by
    rw [div_le_iff₀ hs] at h1
    linarith
  rw [cl, cu, bb_zero h2, mul_zero]

/-- Partial derivatives through plain coordinates. -/
theorem partial_zero (F : Pl → ℝ) (z : Pl) (d : ℝ) (hF : DifferentiableAt ℝ F z)
    (h : HasDerivAt (fun x => F (!₂[x, z 1])) d (z 0)) :
    fderiv ℝ F z (PiLp.single 2 0 1) = d := by
  have hz : (!₂[z 0, z 1] : Pl) = z := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp
  have h1 : HasDerivAt (fun x => (![x, z 1] : Fin 2 → ℝ)) ![1, 0] (z 0) := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_id _
    · exact hasDerivAt_const _ _
  have h2 : HasDerivAt (fun x => (!₂[x, z 1] : Pl)) (!₂[1, 0] : Pl) (z 0) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm :
      (Fin 2 → ℝ) →L[ℝ] Pl).hasFDerivAt.comp_hasDerivAt _ h1
  have h3 : (PiLp.single 2 0 1 : Pl) = !₂[1, 0] := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp
  have h4 : HasFDerivAt F (fderiv ℝ F z) (!₂[z 0, z 1] : Pl) := by
    rw [hz]
    exact hF.hasFDerivAt
  rw [h3]
  exact (h4.comp_hasDerivAt (z 0) h2).unique h

theorem partial_one (F : Pl → ℝ) (z : Pl) (d : ℝ) (hF : DifferentiableAt ℝ F z)
    (h : HasDerivAt (fun y => F (!₂[z 0, y])) d (z 1)) :
    fderiv ℝ F z (PiLp.single 2 1 1) = d := by
  have hz : (!₂[z 0, z 1] : Pl) = z := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp
  have h1 : HasDerivAt (fun y => (![z 0, y] : Fin 2 → ℝ)) ![0, 1] (z 1) := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id _
  have h2 : HasDerivAt (fun y => (!₂[z 0, y] : Pl)) (!₂[0, 1] : Pl) (z 1) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm :
      (Fin 2 → ℝ) →L[ℝ] Pl).hasFDerivAt.comp_hasDerivAt _ h1
  have h3 : (PiLp.single 2 1 1 : Pl) = !₂[0, 1] := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp
  have h4 : HasFDerivAt F (fderiv ℝ F z) (!₂[z 0, z 1] : Pl) := by
    rw [hz]
    exact hF.hasFDerivAt
  rw [h3]
  exact (h4.comp_hasDerivAt (z 1) h2).unique h

/-! The epigraph satisfies the geometric hypotheses. -/

def epi (φ : ℝ → ℝ) : Set Pl := {z | φ (z 0) < z 1}

theorem epi_open (φ : ℝ → ℝ) (h : Continuous φ) : IsOpen (epi φ) :=
  isOpen_lt (h.comp (by fun_prop)) (by fun_prop)

theorem epi_nonempty (φ : ℝ → ℝ) : (epi φ).Nonempty :=
  ⟨!₂[0, φ 0 + 1], by simp [epi]⟩

theorem epi_convex (φ φ' : ℝ → ℝ) (hd : ∀ x, HasDerivAt φ (φ' x) x) (hm : Monotone φ') :
    Convex ℝ (epi φ) := by
  have hc : ConvexOn ℝ univ φ := by
    refine MonotoneOn.convexOn_of_deriv convex_univ
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    have : deriv φ = φ' := funext fun x => (hd x).deriv
    rw [this]
    exact hm.monotoneOn _
  intro z hz w hw a b ha hb hab
  have hz' : φ (z 0) < z 1 := hz
  have hw' : φ (w 0) < w 1 := hw
  have h1 := hc.2 (mem_univ (z 0)) (mem_univ (w 0)) ha hb hab
  simp only [smul_eq_mul] at h1
  show φ ((a • z + b • w) 0) < (a • z + b • w) 1
  have e0 : (a • z + b • w) 0 = a * z 0 + b * w 0 := by simp
  have e1 : (a • z + b • w) 1 = a * z 1 + b * w 1 := by simp
  rw [e0, e1]
  refine lt_of_le_of_lt h1 ?_
  rcases ha.eq_or_lt with h2 | h2
  · rw [← h2] at hab ⊢
    have : b = 1 := by linarith
    rw [this]
    linarith
  · have h3 := mul_lt_mul_of_pos_left hz' h2
    have h4 := mul_le_mul_of_nonneg_left hw'.le hb
    linarith

theorem epi_frontier (φ : ℝ → ℝ) (h : Continuous φ) :
    frontier (epi φ) = range fun t => (!₂[t, φ t] : Pl) := by
  have hcl : closure (epi φ) = {z : Pl | φ (z 0) ≤ z 1} := by
    refine Subset.antisymm (closure_lt_subset_le (h.comp (by fun_prop)) (by fun_prop)) ?_
    intro z hz
    have hz' : φ (z 0) ≤ z 1 := hz
    have hc : Continuous fun t : ℝ => (!₂[z 0, z 1 + t] : Pl) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const
      · exact continuous_const.add continuous_id
    have h0 : (!₂[z 0, z 1 + 0] : Pl) = z := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp
    have ht : Tendsto (fun t : ℝ => (!₂[z 0, z 1 + t] : Pl)) (𝓝[>] 0) (𝓝 z) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [h0] at this
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have ht1 : (0 : ℝ) < t := ht0
    show φ ((!₂[z 0, z 1 + t] : Pl) 0) < (!₂[z 0, z 1 + t] : Pl) 1
    simp
    linarith
  rw [(epi_open φ h).frontier_eq, hcl]
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : φ (z 0) ≤ z 1 := h1
    have h2' : ¬ φ (z 0) < z 1 := h2
    refine ⟨z 0, PiLp.ext fun i => ?_⟩
    have h3 : φ (z 0) = z 1 := le_antisymm h1' (not_lt.1 h2')
    fin_cases i
    · simp
    · simpa using h3
  · rintro ⟨t, rfl⟩
    constructor
    · show φ ((!₂[t, φ t] : Pl) 0) ≤ (!₂[t, φ t] : Pl) 1
      simp
    · show ¬ φ ((!₂[t, φ t] : Pl) 0) < (!₂[t, φ t] : Pl) 1
      simp

open OMA.S_mo_149439 in
theorem epi_boundary (φ : ℝ → ℝ) (h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    PiecewiseSmoothBoundary (epi φ) := by
  rw [PiecewiseSmoothBoundary, epi_frontier φ h.continuous]
  rintro x ⟨c, rfl⟩
  have arc : ∀ σ : ℝ, σ ≠ 0 →
      RegularArc (fun t => (!₂[c + σ * t, φ (c + σ * t)] : Pl)) := by
    intro σ hσ
    have hl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t : ℝ => c + σ * t := by fun_prop
    have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t => (!₂[c + σ * t, φ (c + σ * t)] : Pl)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simpa using hl
      · exact h.comp hl
    refine ⟨hs, ?_, ?_⟩
    · intro u _ v _ huv
      have h1 := congrArg (fun z : Pl => z 0) huv
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero] at h1
      exact mul_left_cancel₀ hσ (by linarith)
    · intro t _ h0
      have h1 : HasDerivAt (fun t => (!₂[c + σ * t, φ (c + σ * t)] : Pl)) 0 t := by
        rw [← h0]
        exact (hs.differentiable (by simp) t).hasDerivAt
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Pl →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        t h1
      have h3 : HasDerivAt (fun t : ℝ => c + σ * t) σ t := by
        simpa using ((hasDerivAt_id t).const_mul σ).const_add c
      have h4 : HasDerivAt (fun t : ℝ => c + σ * t) 0 t := by
        exact h2
      exact hσ (h3.unique h4)
  refine ⟨1, one_pos, _, _, arc 1 one_ne_zero, arc (-1) (by norm_num), by simp, by simp, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨t, rfl⟩, hz⟩
    refine ⟨?_, hz⟩
    have h1 : |t - c| < 1 := by
      have h2 := PiLp.norm_apply_le ((!₂[t, φ t] : Pl) - !₂[c, φ c]) 0
      rw [mem_ball, dist_eq_norm] at hz
      have h3 := lt_of_le_of_lt h2 hz
      simpa [Real.norm_eq_abs] using h3
    have h4 := abs_lt.1 h1
    rcases le_total c t with h5 | h5
    · left
      refine ⟨t - c, ⟨by linarith, by linarith⟩, ?_⟩
      have : c + 1 * (t - c) = t := by ring
      simp only [this]
    · right
      refine ⟨c - t, ⟨by linarith, by linarith⟩, ?_⟩
      have : c + -1 * (c - t) = t := by ring
      simp only [this]
  · rintro ⟨hz | hz, hb⟩
    · obtain ⟨t, _, rfl⟩ := hz
      exact ⟨⟨_, rfl⟩, hb⟩
    · obtain ⟨t, _, rfl⟩ := hz
      exact ⟨⟨_, rfl⟩, hb⟩

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-! Weak formulation for a globally smooth potential. -/

noncomputable def gr (u : Pl → ℝ) (j : Fin 2) (z : Pl) : ℝ := fderiv ℝ u z (PiLp.single 2 j 1)

theorem gr_smooth {u : Pl → ℝ} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (j : Fin 2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gr u j) :=
  (hu.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

theorem gr_supp {v : Pl → ℝ} (j : Fin 2) {z : Pl} (hz : z ∉ tsupport v) : gr v j z = 0 := by
  have h : fderiv ℝ v z = 0 := by
    have := (tsupport_fderiv_subset ℝ (f := v))
    exact image_eq_zero_of_notMem_tsupport fun h => hz (this h)
  rw [gr, h]
  rfl

theorem gr_cs {v : Pl → ℝ} (hv : HasCompactSupport v) (j : Fin 2) : HasCompactSupport (gr v j) :=
  HasCompactSupport.intro hv fun _ hz => gr_supp j hz

theorem ibp (Ω : Set Pl) (u v : Pl → ℝ) (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v) (hs : HasCompactSupport v)
    (hΩ : tsupport v ⊆ Ω) (j : Fin 2) :
    (∫ x in Ω, u x * gr v j x) = -(∫ x in Ω, gr u j x * v x) := by
  have z1 : ∀ x, x ∉ Ω → u x * gr v j x = 0 := fun x hx => by
    rw [gr_supp j fun h => hx (hΩ h), mul_zero]
  have z2 : ∀ x, x ∉ Ω → gr u j x * v x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hΩ h), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z1,
    setIntegral_eq_integral_of_forall_compl_eq_zero z2]
  have cu := hu.continuous
  have cv := hv.continuous
  have cgu := (gr_smooth hu j).continuous
  have cgv := (gr_smooth hv j).continuous
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((cgu.mul cv).integrable_of_hasCompactSupport hs.mul_left)
    ((cu.mul cgv).integrable_of_hasCompactSupport (gr_cs hs j).mul_left)
    ((cu.mul cv).integrable_of_hasCompactSupport hs.mul_left)
    (fun x _ => hu.differentiable (by simp) x) (fun x _ => hv.differentiable (by simp) x)

/-- Integration over the boundary curve. -/
theorem bdry_integral (φ φ' : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ')
    (w : Pl → ℝ) :
    (∫ z, w z ∂((μH[1] : Measure Pl).restrict (range fun t => (!₂[t, φ t] : Pl)))) =
      ∫ x, Real.sqrt (1 + φ' x ^ 2) * w (!₂[x, φ x]) := by
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hst : ∀ x, HasStrictDerivAt φ (φ' x) x := fun x =>
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall hφ) hc.continuousAt
  have hn : ∀ x, ‖(!₂[1, φ' x] : Pl)‖ = Real.sqrt (1 + φ' x ^ 2) := fun x => by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hne : ∀ x, (!₂[1, φ' x] : Pl) ≠ 0 := fun x h => by
    have := congrArg (fun z : Pl => z 0) h
    simp at this
  have emb := graph_closed φ cφ
  rw [curve_measure _ (fun x => (!₂[1, φ' x] : Pl)) emb (fun x => graph_strict φ φ' x (hst x)) hne,
    emb.measurableEmbedding.integral_map]
  simp_rw [hn]
  have hm : Measurable fun x => Real.toNNReal (Real.sqrt (1 + φ' x ^ 2)) := by
    have := hc.measurable
    fun_prop
  have := integral_withDensity_eq_integral_smul (μ := (volume : Measure ℝ)) hm
    (fun x => w (!₂[x, φ x]))
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (Real.toNNReal (Real.sqrt (1 + φ' x ^ 2))) • w (!₂[x, φ x]) = _
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.sqrt_nonneg _), smul_eq_mul]

noncomputable def nd (φ' : ℝ → ℝ) (u : Pl → ℝ) (z : Pl) : ℝ :=
  (φ' (z 0) * gr u 0 z - gr u 1 z) / Real.sqrt (1 + φ' (z 0) ^ 2)

/-- The weak Neumann identity for a smooth potential on the epigraph. -/
theorem neumann (φ φ' : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ')
    (u v : Pl → ℝ) (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v) (hs : HasCompactSupport v) :
    (∫ x in epi φ, ∑ j : Fin 2, gr u j x * gr v j x) =
      (∫ x in epi φ, -(gr (gr u 0) 0 x + gr (gr u 1) 1 x) * v x) +
        ∫ z, nd φ' u z * v z ∂((μH[1] : Measure Pl).restrict
          (range fun t => (!₂[t, φ t] : Pl))) := by
  have s0 := gr_smooth hu 0
  have s1 := gr_smooth hu 1
  have D : ∀ (j : Fin 2) (x : Pl), fderiv ℝ (fun z => gr u j z * v z) x (PiLp.single 2 j 1) =
      gr (gr u j) j x * v x + gr u j x * gr v j x := by
    intro j x
    have h1 := ((gr_smooth hu j).differentiable (by simp) x).hasFDerivAt.mul
      (hv.differentiable (by simp) x).hasFDerivAt
    have h2 : fderiv ℝ (fun z => gr u j z * v z) x =
        gr u j x • fderiv ℝ v x + v x • fderiv ℝ (gr u j) x := h1.fderiv
    rw [h2]
    simp [gr]
    ring
  have key := div_epi φ φ' hφ hc (fun z => gr u 0 z * v z) (fun z => gr u 1 z * v z)
    ((s0.mul hv).of_le (by simp)) ((s1.mul hv).of_le (by simp)) hs.mul_left hs.mul_left
  simp_rw [D] at key
  have i1 : Integrable fun x => gr u 0 x * gr v 0 x + gr u 1 x * gr v 1 x :=
    ((s0.continuous.mul (gr_smooth hv 0).continuous).integrable_of_hasCompactSupport
      (gr_cs hs 0).mul_left).add
    ((s1.continuous.mul (gr_smooth hv 1).continuous).integrable_of_hasCompactSupport
      (gr_cs hs 1).mul_left)
  have i2 : Integrable fun x => -(gr (gr u 0) 0 x + gr (gr u 1) 1 x) * v x :=
    ((((gr_smooth s0 0).continuous.add (gr_smooth s1 1).continuous).neg).mul
      hv.continuous).integrable_of_hasCompactSupport hs.mul_left
  have e1 : (∫ x in epi φ, ∑ j : Fin 2, gr u j x * gr v j x) -
      (∫ x in epi φ, -(gr (gr u 0) 0 x + gr (gr u 1) 1 x) * v x) =
      ∫ x, (φ' x * (gr u 0 (!₂[x, φ x]) * v (!₂[x, φ x])) -
        gr u 1 (!₂[x, φ x]) * v (!₂[x, φ x])) := by
    simp_rw [Fin.sum_univ_two]
    rw [← integral_sub i1.integrableOn i2.integrableOn, ← key]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring
  have e2 : (∫ z, nd φ' u z * v z ∂((μH[1] : Measure Pl).restrict
      (range fun t => (!₂[t, φ t] : Pl)))) =
      ∫ x, (φ' x * (gr u 0 (!₂[x, φ x]) * v (!₂[x, φ x])) -
        gr u 1 (!₂[x, φ x]) * v (!₂[x, φ x])) := by
    rw [bdry_integral φ φ' hφ hc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hp : 0 < Real.sqrt (1 + φ' x ^ 2) := Real.sqrt_pos.2 (by positivity)
    show Real.sqrt (1 + φ' x ^ 2) * ((φ' x * gr u 0 (!₂[x, φ x]) - gr u 1 (!₂[x, φ x])) /
      Real.sqrt (1 + φ' x ^ 2) * v (!₂[x, φ x])) = _
    have h1 : ∀ c X y : ℝ, 0 < c → c * (X / c * y) = X * y := fun c X y h => by
      have := h.ne'
      field_simp
    rw [h1 _ _ _ hp]
    ring
  rw [e2, ← e1]
  ring

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-- Inner integral of `1/Q`. -/
theorem inner_int (x : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal ((qd x y)⁻¹)) ≤ ENNReal.ofReal (4 * (rho x)⁻¹) := by
  have r0 := rho_pos x
  have ri := inv_pos.2 r0
  have e : ∀ y, (qd x y)⁻¹ = (rho x)⁻¹ ^ 2 * (1 + ((rho x)⁻¹ * y) ^ 2)⁻¹ := by
    intro y
    have h1 : qd x y = rho x ^ 2 * (1 + ((rho x)⁻¹ * y) ^ 2) := by
      rw [mul_add, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ r0.ne', rho_sq]
      unfold qd
      ring
    rw [h1, mul_inv, inv_pow]
  have i1 : Integrable fun y : ℝ => (1 + ((rho x)⁻¹ * y) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' ri.ne'
  have i2 : ∫ y : ℝ, (1 + ((rho x)⁻¹ * y) ^ 2)⁻¹ = rho x * Real.pi := by
    have := Measure.integral_comp_mul_left (fun y : ℝ => (1 + y ^ 2)⁻¹) (rho x)⁻¹
    rw [this, integral_univ_inv_one_add_sq, inv_inv, abs_of_pos r0, smul_eq_mul]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (i1.const_mul _)
    (ae_of_all _ fun y => by positivity), integral_const_mul, i2]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (rho x)⁻¹ ^ 2 * (rho x * Real.pi) = Real.pi * (rho x)⁻¹ := by field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right Real.pi_le_four ri.le

/-- `∬ 1/Q` over the strip where the cut-off can be nonzero. -/
theorem strip_int (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    (∫⁻ x in {x : ℝ | s * Real.log (rho x ^ 2) < 1}, ∫⁻ y : ℝ, ENNReal.ofReal ((qd x y)⁻¹)) ≤
      ENNReal.ofReal (20 / s) := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal ((rho x)⁻¹) :=
    ((continuous_iff_continuousAt.2 fun t => (rho_deriv t).continuousAt).measurable.inv).ennreal_ofReal
  calc _ ≤ ∫⁻ x in {x : ℝ | s * Real.log (rho x ^ 2) < 1},
        ENNReal.ofReal 4 * ENNReal.ofReal ((rho x)⁻¹) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (by norm_num)]
        exact inner_int x
    _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (5 / s) := by
        rw [lintegral_const_mul _ hm]
        gcongr
        exact int_log s hs hs1
    _ = ENNReal.ofReal (20 / s) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-! Parameters of the clusters. -/

noncomputable def dl (k : ℕ) : ℝ := 1 / 40 * (1 / 2) ^ k
noncomputable def sk (k : ℕ) : ℝ := dl k ^ 6
noncomputable def ek (k : ℕ) : ℝ := dl k ^ 6 / (8 * Real.exp (2 / sk k))
noncomputable def Mk (a : ℕ → ℝ) (k : ℕ) : ℝ := MM (a k, dl k)

theorem dl_pos (k : ℕ) : 0 < dl k := by unfold dl; positivity

theorem dl_le (k : ℕ) : dl k ≤ 1 / 40 := by
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold dl
  linarith

theorem dl_sum : Summable dl := summable_geometric_two.mul_left (1 / 40)

theorem sk_pos (k : ℕ) : 0 < sk k := pow_pos (dl_pos k) 6

theorem sk_le (k : ℕ) : sk k ≤ 1 / 1000 := by
  have := pow_le_pow_left₀ (dl_pos k).le (dl_le k) 6
  unfold sk
  refine this.trans ?_
  norm_num

theorem ek_pos (k : ℕ) : 0 < ek k :=
  div_pos (pow_pos (dl_pos k) 6) (mul_pos (by norm_num) (Real.exp_pos _))

theorem ek_exp2 (k : ℕ) : ek k * Real.exp (2 / sk k) = dl k ^ 6 / 8 := by
  have h := (Real.exp_pos (2 / sk k)).ne'
  unfold ek
  field_simp

theorem ek_exp (k : ℕ) : ek k * Real.exp (1 / sk k) ≤ dl k ^ 6 / 8 := by
  rw [← ek_exp2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (ek_pos k).le
  exact div_le_div_of_nonneg_right (by norm_num) (sk_pos k).le

theorem Mk_nonneg (a : ℕ → ℝ) (k : ℕ) : 0 ≤ Mk a k := by
  have h1 := lam2_ge (a k, dl k)
  have h2 : 0 < lam2 (a k, dl k) := by linarith
  unfold Mk MM
  positivity

theorem Mk_le (a : ℕ → ℝ) (k : ℕ) : Mk a k ≤ 2 / dl k ^ 2 := by
  have h1 := lam2_ge (a k, dl k)
  have h2 : 0 < dl k ^ 2 := pow_pos (dl_pos k) 2
  show 2 / (lam2 (a k, dl k) * dl k ^ 2) ≤ 2 / dl k ^ 2
  exact div_le_div_of_nonneg_left (by norm_num) h2 (le_mul_of_one_le_left h2.le h1)

theorem Mk_one (a : ℕ → ℝ) (k : ℕ) (h : (a k, dl k) ∈ S0) : 1 ≤ Mk a k := by
  have h1 := lam2_le h
  have h3 := lam2_ge (a k, dl k)
  have h2 : 0 < dl k ^ 2 := pow_pos (dl_pos k) 2
  have h4 : dl k ^ 2 ≤ 1 := pow_le_one₀ (dl_pos k).le ((dl_le k).trans (by norm_num))
  show 1 ≤ 2 / (lam2 (a k, dl k) * dl k ^ 2)
  rw [one_le_div (by positivity)]
  nlinarith

theorem sum_Ms (a : ℕ → ℝ) (_h : ∀ k, 0 ≤ a k ∧ a k ≤ 1) :
    Summable fun k => Mk a k ^ 2 * sk k := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (sk_pos k).le)
    (fun k => ?_) dl_sum
  have h0 := dl_pos k
  have h1 := pow_le_pow_left₀ (Mk_nonneg a k) (Mk_le a k) 2
  calc Mk a k ^ 2 * sk k ≤ (2 / dl k ^ 2) ^ 2 * dl k ^ 6 :=
        mul_le_mul_of_nonneg_right h1 (sk_pos k).le
    _ = 4 * dl k * dl k := by field_simp <;> ring
    _ ≤ 1 * dl k := mul_le_mul_of_nonneg_right (by linarith [dl_le k]) h0.le
    _ = dl k := one_mul _

theorem sum_Me (a : ℕ → ℝ) (_h : ∀ k, 0 ≤ a k ∧ a k ≤ 1) :
    Summable fun k => (Mk a k * ek k * Real.exp (2 / sk k)) ^ 2 / sk k := by
  refine Summable.of_nonneg_of_le (fun k => div_nonneg (sq_nonneg _) (sk_pos k).le)
    (fun k => ?_) dl_sum
  have h0 := dl_pos k
  have hp : 0 < dl k ^ 6 / 8 := by positivity
  have h2 : Mk a k * ek k * Real.exp (2 / sk k) ≤ 2 / dl k ^ 2 * (dl k ^ 6 / 8) := by
    rw [mul_assoc, ek_exp2]
    exact mul_le_mul_of_nonneg_right (Mk_le a k) hp.le
  have h3 : 0 ≤ Mk a k * ek k * Real.exp (2 / sk k) :=
    mul_nonneg (mul_nonneg (Mk_nonneg a k) (ek_pos k).le) (Real.exp_pos _).le
  calc _ ≤ (2 / dl k ^ 2 * (dl k ^ 6 / 8)) ^ 2 / sk k :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ h3 h2 2) (sk_pos k).le
    _ = dl k / 16 * dl k := by unfold sk; field_simp <;> ring
    _ ≤ 1 * dl k := mul_le_mul_of_nonneg_right (by linarith [dl_le k]) h0.le
    _ = dl k := one_mul _

/-! The sum of the rescaled clusters. -/

noncomputable def tm (φ : ℝ → ℝ) (M a s e : ℕ → ℝ) (k : ℕ) (z : Pl) : ℝ :=
  e k * cl (M k) (a k) (s k) ((e k)⁻¹ • (z - !₂[(k : ℝ), φ k]))
noncomputable def uu (φ : ℝ → ℝ) (M a s e : ℕ → ℝ) (z : Pl) : ℝ := ∑' k, tm φ M a s e k z

structure Par (φ φ' : ℝ → ℝ) (M a s e : ℕ → ℝ) : Prop where
  hd : ∀ x, HasDerivAt φ (φ' x) x
  mono : Monotone φ'
  ha : ∀ k : ℕ, a k = φ' k
  a0 : ∀ k, 0 ≤ a k
  a1 : ∀ k, a k ≤ 1
  M1 : ∀ k, 1 ≤ M k
  s0 : ∀ k, 0 < s k
  s1 : ∀ k, s k ≤ 1
  e0 : ∀ k, 0 < e k
  e1 : ∀ k, e k * Real.exp (1 / s k) ≤ 1 / 8

theorem ph_zero (i : ℝ × ℝ) : ph i 0 = 0 := by
  unfold ph
  rw [eta_zero, mul_zero, mul_zero, add_zero]

theorem qq_zero (i : ℝ × ℝ) : qq i 0 = i.1 := by
  have : tau 0 = 0 := zero_mul _
  unfold qq kap
  rw [this, zero_mul, mul_zero, mul_zero, add_zero]

/-- From the slope near `k` to the curve near `k`. -/
theorem prof_of_slope (φ φ' : ℝ → ℝ) (hd : ∀ x, HasDerivAt φ (φ' x) x) (i : ℝ × ℝ) (hi : i ∈ S0)
    (e c : ℝ) (he : 0 < e)
    (h : ∀ x, |x - c| ≤ 1 / 8 → φ' x = qq i ((x - c) / e)) (x : ℝ) (hx : |x - c| ≤ 1 / 8) :
    φ x = φ c + e * ph i ((x - c) / e) := by
  have h1 : ∀ x ∈ Icc (c - 1 / 8) (c + 1 / 8),
      HasDerivWithinAt (fun x => φ x - e * ph i ((x - c) / e)) 0 (Icc (c - 1 / 8) (c + 1 / 8)) x := by
    intro x hx
    have h2 : |x - c| ≤ 1 / 8 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h3 : HasDerivAt (fun x : ℝ => (x - c) / e) (1 / e) x :=
      ((hasDerivAt_id x).sub_const c).div_const e
    have h4 := (hd x).sub (((ph_deriv hi ((x - c) / e)).comp x h3).const_mul e)
    refine (h4.congr_deriv ?_).hasDerivWithinAt
    rw [h x h2]
    field_simp
    ring
  have h5 := (convex_Icc (c - 1 / 8) (c + 1 / 8)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) h1 (fun z _ => by simp) (x := c) (y := x) ⟨by linarith, by linarith⟩
    ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
  rw [zero_mul] at h5
  have h6 := norm_le_zero_iff.1 h5
  have h7 : φ x - e * ph i ((x - c) / e) - (φ c - e * ph i ((c - c) / e)) = 0 := h6
  rw [sub_self, zero_div, ph_zero, mul_zero] at h7
  linarith

theorem geo_exists : ∃ φ φ' : ℝ → ℝ, ∃ a : ℕ → ℝ, Par φ φ' (Mk a) a sk ek ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ Continuous φ' ∧ (∀ x, 0 ≤ φ' x ∧ φ' x ≤ 1) ∧
    (∀ k, (a k, dl k) ∈ S0) ∧
    ∀ (k : ℕ) (x : ℝ), |x - (k : ℝ)| ≤ 1 / 8 →
      φ' x = qq (a k, dl k) ((x - (k : ℝ)) / ek k) ∧
      φ x = φ k + ek k * ph (a k, dl k) ((x - (k : ℝ)) / ek k) := by
  obtain ⟨φ, φ', h1, h2, h3, h4, h5⟩ := curve_exists dl ek dl_pos (fun k => le_rfl) ek_pos
  choose a a0 a1 hq using h5
  have hS : ∀ k, (a k, dl k) ∈ S0 := fun k =>
    ⟨⟨a0 k, a1 k⟩, dl_pos k, (dl_le k).trans (by norm_num)⟩
  have ha : ∀ k : ℕ, a k = φ' k := by
    intro k
    rw [hq k k (by rw [sub_self, abs_zero]; norm_num), sub_self, zero_div, qq_zero]
  refine ⟨φ, φ', a, ⟨h2, h3, ha, a0, a1, fun k => Mk_one a k (hS k), sk_pos,
    fun k => (sk_le k).trans (by norm_num), ek_pos, fun k => ?_⟩, h1, ?_, h4, hS,
    fun k x hx => ⟨hq k x hx, prof_of_slope φ φ' h2 _ (hS k) _ _ (ek_pos k) (hq k) x hx⟩⟩
  · refine (ek_exp k).trans ?_
    have : dl k ^ 6 ≤ 1 := pow_le_one₀ (dl_pos k).le ((dl_le k).trans (by norm_num))
    linarith
  · have h6 : deriv φ = φ' := funext fun x => (h2 x).deriv
    rw [← h6]
    exact (contDiff_infty_iff_deriv.1 h1).2.continuous

/-- The blow-up map at cluster `k`. -/
noncomputable def zm (φ : ℝ → ℝ) (e : ℕ → ℝ) (k : ℕ) (z : Pl) : Pl :=
  (e k)⁻¹ • (z - !₂[(k : ℝ), φ k])

theorem zm0 (φ : ℝ → ℝ) (e : ℕ → ℝ) (k : ℕ) (z : Pl) : zm φ e k z 0 = (z 0 - k) / e k := by
  rw [div_eq_inv_mul]
  simp [zm]

theorem zm1 (φ : ℝ → ℝ) (e : ℕ → ℝ) (k : ℕ) (z : Pl) : zm φ e k z 1 = (z 1 - φ k) / e k := by
  rw [div_eq_inv_mul]
  simp [zm]

theorem tm_zero {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e) (k : ℕ) (z : Pl)
    (hz : 1 / 8 ≤ |z 0 - k|) : tm φ M a s e k z = 0 := by
  have he := h.e0 k
  have hE : 1 ≤ Real.exp (1 / s k) := Real.one_le_exp (one_div_pos.2 (h.s0 k)).le
  have h1 : Real.exp (1 / s k) ≤ |zm φ e k z 0| := by
    rw [zm0, abs_div, abs_of_pos he, le_div_iff₀ he]
    linarith [h.e1 k]
  have h2 : Real.exp (1 / s k) ≤ qd (zm φ e k z 0) (zm φ e k z 1) := by
    have h3 := sq_abs (zm φ e k z 0)
    have h4 := sq_nonneg (zm φ e k z 1)
    unfold qd
    nlinarith
  show e k * cl (M k) (a k) (s k) (zm φ e k z) = 0
  rw [cl_zero _ _ _ (h.s0 k) _ h2, mul_zero]

theorem tm_smooth (φ : ℝ → ℝ) (M a s e : ℕ → ℝ) (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (tm φ M a s e k) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : Pl => (e k)⁻¹ • (z - !₂[(k : ℝ), φ k])) :=
    by
      have h0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Pl => z - !₂[(k : ℝ), φ k]) :=
        contDiff_id.sub contDiff_const
      first
        | exact h0.const_smul (e k)⁻¹
        | fun_prop
  exact contDiff_const.mul ((cl_smooth (M k) (a k) (s k)).comp h1)

theorem nat_gap {j k : ℕ} (h : j ≠ k) : 1 ≤ |(j : ℝ) - k| := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h1
    rw [abs_sub_comm]
    exact (by linarith : (1 : ℝ) ≤ k - j).trans (le_abs_self _)
  · have h2 : (k : ℝ) + 1 ≤ j := by exact_mod_cast h1
    exact (by linarith : (1 : ℝ) ≤ j - k).trans (le_abs_self _)

theorem uu_near {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e) (k : ℕ) (z : Pl)
    (hz : |z 0 - k| < 7 / 8) : uu φ M a s e =ᶠ[𝓝 z] tm φ M a s e k := by
  have ho : IsOpen {w : Pl | |w 0 - k| < 7 / 8} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [ho.mem_nhds hz] with w hw
  have hw' : |w 0 - k| < 7 / 8 := hw
  refine tsum_eq_single k fun j hj => tm_zero h j w ?_
  have h1 := nat_gap hj
  have h2 := abs_sub_le (j : ℝ) (w 0) k
  rw [abs_sub_comm (j : ℝ) (w 0)] at h2
  linarith

theorem uu_loc {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e) (z : Pl) :
    ∃ k, uu φ M a s e =ᶠ[𝓝 z] tm φ M a s e k := by
  rcases le_or_gt 0 (z 0 + 1 / 2) with h1 | h1
  · refine ⟨⌊z 0 + 1 / 2⌋₊, uu_near h _ z ?_⟩
    have h2 := Nat.floor_le h1
    have h3 := Nat.lt_floor_add_one (z 0 + 1 / 2)
    rw [abs_lt]
    constructor <;> linarith
  · refine ⟨0, ?_⟩
    have ho : IsOpen {w : Pl | w 0 < -(1 / 8)} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds (show z 0 < -(1 / 8) by linarith)] with w hw
    have hw' : w 0 < -(1 / 8) := hw
    have h2 : ∀ k, tm φ M a s e k w = 0 := fun k => tm_zero h k w (by
      have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [abs_of_nonpos (by linarith)]
      linarith)
    show ∑' k, tm φ M a s e k w = tm φ M a s e 0 w
    simp_rw [h2]
    exact tsum_zero

theorem uu_smooth {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uu φ M a s e) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨k, hk⟩ := uu_loc h z
  exact (tm_smooth φ M a s e k).contDiffAt.congr_of_eventuallyEq hk

theorem gr_congr {u v : Pl → ℝ} {z : Pl} (h : u =ᶠ[𝓝 z] v) (j : Fin 2) :
    gr u j =ᶠ[𝓝 z] gr v j := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with w hw
  show fderiv ℝ u w _ = fderiv ℝ v w _
  rw [hw]

theorem gr_scale (F : Pl → ℝ) (hF : Differentiable ℝ F) (b c : ℝ) (p : Pl) (j : Fin 2) (z : Pl) :
    gr (fun z => b * F (c • (z - p))) j z = b * (c * gr F j (c • (z - p))) := by
  have h1 : HasFDerivAt (fun z : Pl => c • (z - p)) (c • ContinuousLinearMap.id ℝ Pl) z :=
    ((hasFDerivAt_id z).sub_const p).const_smul c
  have h2 := ((hF (c • (z - p))).hasFDerivAt.comp z h1).const_mul b
  have h3 : fderiv ℝ (fun z => b * F (c • (z - p))) z =
      b • (fderiv ℝ F (c • (z - p))).comp (c • ContinuousLinearMap.id ℝ Pl) := h2.fderiv
  unfold gr
  rw [h3]
  simp

theorem cl_diff (M a s : ℝ) : Differentiable ℝ (cl M a s) :=
  (cl_smooth M a s).differentiable (by simp)

theorem tm_gr (φ : ℝ → ℝ) (M a s e : ℕ → ℝ) (k : ℕ) (he : 0 < e k) (j : Fin 2) (z : Pl) :
    gr (tm φ M a s e k) j z = gr (cl (M k) (a k) (s k)) j (zm φ e k z) := by
  have h := gr_scale _ (cl_diff (M k) (a k) (s k)) (e k) (e k)⁻¹ (!₂[(k : ℝ), φ k]) j z
  rw [← mul_assoc, mul_inv_cancel₀ he.ne', one_mul] at h
  exact h

theorem tm_gr2 (φ : ℝ → ℝ) (M a s e : ℕ → ℝ) (k : ℕ) (he : 0 < e k) (i j : Fin 2) (z : Pl) :
    gr (gr (tm φ M a s e k) i) j z =
      (e k)⁻¹ * gr (gr (cl (M k) (a k) (s k)) i) j (zm φ e k z) := by
  have h := gr_scale _ ((gr_smooth (cl_smooth (M k) (a k) (s k)) i).differentiable (by simp))
    1 (e k)⁻¹ (!₂[(k : ℝ), φ k]) j z
  have h1 : gr (tm φ M a s e k) i = fun z => 1 * gr (cl (M k) (a k) (s k)) i
      ((e k)⁻¹ • (z - !₂[(k : ℝ), φ k])) := by
    funext w
    rw [one_mul]
    exact tm_gr φ M a s e k he i w
  rw [h1, h, one_mul]
  rfl

theorem uu_gr {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e) (k : ℕ) (z : Pl)
    (hz : |z 0 - k| < 7 / 8) (j : Fin 2) :
    gr (uu φ M a s e) j z = gr (cl (M k) (a k) (s k)) j (zm φ e k z) :=
  (gr_congr (uu_near h k z hz) j).self_of_nhds.trans (tm_gr φ M a s e k (h.e0 k) j z)

theorem uu_gr2 {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e) (k : ℕ) (z : Pl)
    (hz : |z 0 - k| < 7 / 8) (i j : Fin 2) :
    gr (gr (uu φ M a s e) i) j z =
      (e k)⁻¹ * gr (gr (cl (M k) (a k) (s k)) i) j (zm φ e k z) :=
  (gr_congr (gr_congr (uu_near h k z hz) i) j).self_of_nhds.trans
    (tm_gr2 φ M a s e k (h.e0 k) i j z)

theorem uu_far_ev {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e) (z : Pl)
    (hz : ∀ k : ℕ, 1 / 8 < |z 0 - (k : ℝ)|) : uu φ M a s e =ᶠ[𝓝 z] fun _ => 0 := by
  obtain ⟨k, hk⟩ := uu_loc h z
  have ho : IsOpen {w : Pl | 1 / 8 < |w 0 - k|} := isOpen_lt continuous_const (by fun_prop)
  filter_upwards [hk, ho.mem_nhds (hz k)] with w h1 h2
  rw [h1]
  exact tm_zero h k w (le_of_lt h2)

theorem gr_zero (j : Fin 2) (z : Pl) : gr (fun _ => (0 : ℝ)) j z = 0 := by simp [gr]

theorem uu_far {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e) (z : Pl)
    (hz : ∀ k : ℕ, 1 / 8 < |z 0 - (k : ℝ)|) :
    uu φ M a s e z = 0 ∧ ∀ j, gr (uu φ M a s e) j z = 0 :=
  ⟨(uu_far_ev h z hz).self_of_nhds, fun j =>
    (gr_congr (uu_far_ev h z hz) j).self_of_nhds.trans (gr_zero j z)⟩

/-! Formulas for the unscaled cluster. -/

theorem cl_far (M a s : ℝ) (hs : 0 < s) (z : Pl) (h : Real.exp (1 / s) < qd (z 0) (z 1)) :
    cl M a s =ᶠ[𝓝 z] fun _ => 0 := by
  have ho : IsOpen {w : Pl | Real.exp (1 / s) < qd (w 0) (w 1)} := by
    unfold qd
    exact isOpen_lt continuous_const (by fun_prop)
  filter_upwards [ho.mem_nhds h] with w hw
  exact cl_zero M a s hs w (le_of_lt hw)

theorem cu_dx (s x y : ℝ) : HasDerivAt (fun x => cu s x y) (cux s x (qd x y)) x := by
  have h := cut_d s (1 + y ^ 2) x (by positivity)
  have e : ∀ x : ℝ, 1 + y ^ 2 + x ^ 2 = qd x y := fun x => by unfold qd; ring
  simp only [e] at h
  exact h

theorem cu_dy (s x y : ℝ) : HasDerivAt (fun y => cu s x y) (cux s y (qd x y)) y :=
  cut_d s (1 + x ^ 2) y (by positivity)

theorem cux_dx (s x y : ℝ) :
    HasDerivAt (fun x => cux s x (qd x y)) (cuxx s x (qd x y)) x := by
  have h := cut_d2 s (1 + y ^ 2) x (by positivity)
  have e : ∀ x : ℝ, 1 + y ^ 2 + x ^ 2 = qd x y := fun x => by unfold qd; ring
  simp only [e] at h
  exact h

theorem cux_dy (s x y : ℝ) :
    HasDerivAt (fun y => cux s y (qd x y)) (cuxx s y (qd x y)) y :=
  cut_d2 s (1 + x ^ 2) y (by positivity)

theorem vec0 (x y : ℝ) : (!₂[x, y] : Pl) 0 = x := by simp
theorem vec1 (x y : ℝ) : (!₂[x, y] : Pl) 1 = y := by simp

theorem cl_eq (M a s : ℝ) (z : Pl) (h : 1 / 2 < dd a (z 0) (z 1)) :
    cl M a s z = po M a (z 0) (z 1) * cu s (z 0) (z 1) := by
  rw [cl, lg_eq h.le, po]

theorem dd_evx (a x y : ℝ) (h : 1 / 2 < dd a x y) : ∀ᶠ t in 𝓝 x, 1 / 2 < dd a t y := by
  have hc : Continuous fun t => dd a t y := by unfold dd; fun_prop
  exact hc.continuousAt.eventually_const_lt h

theorem dd_evy (a x y : ℝ) (h : 1 / 2 < dd a x y) : ∀ᶠ t in 𝓝 y, 1 / 2 < dd a x t := by
  have hc : Continuous fun t => dd a x t := by unfold dd; fun_prop
  exact hc.continuousAt.eventually_const_lt h

theorem cl_gr0 (M a s : ℝ) (z : Pl) (h : 1 / 2 < dd a (z 0) (z 1)) :
    gr (cl M a s) 0 z = pox M a (z 0) (z 1) * cu s (z 0) (z 1) +
      po M a (z 0) (z 1) * cux s (z 0) (qd (z 0) (z 1)) := by
  refine partial_zero _ _ _ (cl_diff M a s z) ?_
  have h1 := (po_dx M a (z 0) (z 1) (by linarith)).mul (cu_dx s (z 0) (z 1))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [dd_evx a _ _ h] with t ht
  have h2 := cl_eq M a s (!₂[t, z 1]) (by rw [vec0, vec1]; exact ht)
  rw [vec0, vec1] at h2
  exact h2

theorem cl_gr1 (M a s : ℝ) (z : Pl) (h : 1 / 2 < dd a (z 0) (z 1)) :
    gr (cl M a s) 1 z = poy M a (z 0) (z 1) * cu s (z 0) (z 1) +
      po M a (z 0) (z 1) * cux s (z 1) (qd (z 0) (z 1)) := by
  refine partial_one _ _ _ (cl_diff M a s z) ?_
  have h1 := (po_dy M a (z 0) (z 1) (by linarith)).mul (cu_dy s (z 0) (z 1))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [dd_evy a _ _ h] with t ht
  have h2 := cl_eq M a s (!₂[z 0, t]) (by rw [vec0, vec1]; exact ht)
  rw [vec0, vec1] at h2
  exact h2

theorem cl_gr00' (M a s : ℝ) (z : Pl) (h : 1 / 2 < dd a (z 0) (z 1)) :
    gr (gr (cl M a s) 0) 0 z = poxx a (z 0) (z 1) * cu s (z 0) (z 1) +
      pox M a (z 0) (z 1) * cux s (z 0) (qd (z 0) (z 1)) +
      (pox M a (z 0) (z 1) * cux s (z 0) (qd (z 0) (z 1)) +
        po M a (z 0) (z 1) * cuxx s (z 0) (qd (z 0) (z 1))) := by
  refine partial_zero _ _ _ ((gr_smooth (cl_smooth M a s) 0).differentiable (by simp) z) ?_
  have hp : 0 < dd a (z 0) (z 1) := by linarith
  have h1 := ((po_dxx M a (z 0) (z 1) hp).mul (cu_dx s (z 0) (z 1))).add
    ((po_dx M a (z 0) (z 1) hp).mul (cux_dx s (z 0) (z 1)))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [dd_evx a _ _ h] with t ht
  have h2 := cl_gr0 M a s (!₂[t, z 1]) (by rw [vec0, vec1]; exact ht)
  rw [vec0, vec1] at h2
  exact h2

theorem cl_gr11' (M a s : ℝ) (z : Pl) (h : 1 / 2 < dd a (z 0) (z 1)) :
    gr (gr (cl M a s) 1) 1 z = -poxx a (z 0) (z 1) * cu s (z 0) (z 1) +
      poy M a (z 0) (z 1) * cux s (z 1) (qd (z 0) (z 1)) +
      (poy M a (z 0) (z 1) * cux s (z 1) (qd (z 0) (z 1)) +
        po M a (z 0) (z 1) * cuxx s (z 1) (qd (z 0) (z 1))) := by
  refine partial_one _ _ _ ((gr_smooth (cl_smooth M a s) 1).differentiable (by simp) z) ?_
  have hp : 0 < dd a (z 0) (z 1) := by linarith
  have h1 := ((po_dyy M a (z 0) (z 1) hp).mul (cu_dy s (z 0) (z 1))).add
    ((po_dy M a (z 0) (z 1) hp).mul (cux_dy s (z 0) (z 1)))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [dd_evy a _ _ h] with t ht
  have h2 := cl_gr1 M a s (!₂[z 0, t]) (by rw [vec0, vec1]; exact ht)
  rw [vec0, vec1] at h2
  exact h2

theorem cl_lap (M a s : ℝ) (z : Pl) (h : 1 / 2 < dd a (z 0) (z 1)) :
    gr (gr (cl M a s) 0) 0 z + gr (gr (cl M a s) 1) 1 z = lap M a s (z 0) (z 1) := by
  rw [cl_gr00' M a s z h, cl_gr11' M a s z h]
  unfold lap
  ring

theorem bb_flat {v : ℝ} (h : v < 1 / 2) : deriv bb v = 0 ∧ deriv (deriv bb) v = 0 := by
  have h1 : bb =ᶠ[𝓝 v] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds h] with w hw
    exact bb_one (le_of_lt hw)
  constructor
  · rw [h1.deriv_eq]
    simp
  · rw [h1.deriv.deriv_eq]
    simp

theorem cl_gr00 (M a s : ℝ) (z : Pl) (h : 1 / 2 < dd a (z 0) (z 1))
    (h2 : s * Real.log (qd (z 0) (z 1)) < 1 / 2) :
    gr (gr (cl M a s) 0) 0 z = poxx a (z 0) (z 1) := by
  obtain ⟨b1, b2⟩ := bb_flat h2
  rw [cl_gr00' M a s z h]
  unfold cu cux cuxx
  rw [b1, b2, bb_one h2.le]
  ring

theorem dd_ge (a x y : ℝ) (h : a * x ≤ y) : 1 ≤ dd a x y := by
  have h1 : 1 + a ^ 2 ≤ (y + 1) - a * (x - a) := by nlinarith
  have h0 : 0 < 1 + a ^ 2 := by positivity
  have h3 : (1 + a ^ 2) * (1 + a ^ 2) ≤ ((y + 1) - a * (x - a)) * ((y + 1) - a * (x - a)) :=
    mul_le_mul h1 h1 h0.le (h0.le.trans h1)
  have h4 : (1 + a ^ 2) * (1 + a ^ 2) ≤ (1 + a ^ 2) * dd a x y := by
    have h5 := sq_nonneg ((x - a) + a * (y + 1))
    have h6 : (1 + a ^ 2) * dd a x y = ((y + 1) - a * (x - a)) * ((y + 1) - a * (x - a)) +
        ((x - a) + a * (y + 1)) ^ 2 := by unfold dd; ring
    linarith
  have h7 := le_of_mul_le_mul_left h4 h0
  linarith [sq_nonneg a]

/-- A curve with increasing slope lies above its tangents. -/
theorem above_tangent (φ φ' : ℝ → ℝ) (hd : ∀ x, HasDerivAt φ (φ' x) x) (hm : Monotone φ')
    (c x : ℝ) : φ' c * (x - c) ≤ φ x - φ c := by
  have hc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  rcases lt_trichotomy c x with h | h | h
  · obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope φ φ' h hc.continuousOn fun y _ => hd y
    have h1 : 0 < x - c := by linarith
    rw [eq_div_iff h1.ne'] at e
    rw [← e]
    exact mul_le_mul_of_nonneg_right (hm ht.1.le) h1.le
  · rw [h, sub_self, sub_self, mul_zero]
  · obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope φ φ' h hc.continuousOn fun y _ => hd y
    have h1 : 0 < c - x := by linarith
    rw [eq_div_iff h1.ne'] at e
    have h2 := mul_le_mul_of_nonneg_right (hm ht.2.le) h1.le
    linarith

theorem epi_dd {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e) (k : ℕ) (z : Pl)
    (hz : φ (z 0) ≤ z 1) : 1 ≤ dd (a k) (zm φ e k z 0) (zm φ e k z 1) := by
  refine dd_ge _ _ _ ?_
  rw [zm0, zm1, ← mul_div_assoc, h.ha k]
  refine div_le_div_of_nonneg_right ?_ (h.e0 k).le
  have := above_tangent φ φ' h.hd h.mono k (z 0)
  linarith

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-! Square integrability of the potential, its gradient and its Laplacian. -/

/-- The comparison function `1/Q` cut off where `log Q ≥ 2/s`. -/
noncomputable def Kf (s : ℝ) : Pl → ℝ≥0∞ :=
  {w : Pl | s / 2 * Real.log (qd (w 0) (w 1)) < 1}.indicator
    fun w => ENNReal.ofReal ((qd (w 0) (w 1))⁻¹)

theorem qd_meas : Measurable fun w : Pl => qd (w 0) (w 1) := by
  have h : Continuous fun w : Pl => qd (w 0) (w 1) := by
    unfold qd
    fun_prop
  exact h.measurable

theorem Kf_meas (s : ℝ) : Measurable (Kf s) :=
  (qd_meas.inv.ennreal_ofReal).indicator
    (measurableSet_lt ((Real.measurable_log.comp qd_meas).const_mul _) measurable_const)

theorem Kf_int (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    (∫⁻ w, Kf s w) ≤ ENNReal.ofReal (40 / s) := by
  have hm := Kf_meas s
  have hc : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const
  have e : ∀ x y : ℝ, qd (shear (fun _ => 0) (x, y) 0) (shear (fun _ => 0) (x, y) 1) = qd x y := by
    intro x y
    rw [shear_zero, shear_one, zero_add]
  have hr : Measurable rho :=
    (continuous_iff_continuousAt.2 fun t => (rho_deriv t).continuousAt).measurable
  have hS : MeasurableSet {x : ℝ | s / 2 * Real.log (rho x ^ 2) < 1} :=
    measurableSet_lt ((Real.measurable_log.comp (hr.pow_const 2)).const_mul _) measurable_const
  have e1 : (∫⁻ w, Kf s w) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, Kf s (shear (fun _ => 0) (x, y)) := by
    rw [← (shear_mp (fun _ => 0) hc).lintegral_comp hm, Measure.volume_eq_prod]
    exact lintegral_prod _ (hm.comp (shear_cont _ hc).measurable).aemeasurable
  have e2 := strip_int (s / 2) (by positivity) (by linarith)
  have e3 : 20 / (s / 2) = 40 / s := by
    rw [div_div_eq_mul_div]
    norm_num
  rw [e3, ← lintegral_indicator hS] at e2
  rw [e1]
  refine le_trans (lintegral_mono fun x => ?_) e2
  by_cases hx : x ∈ {x : ℝ | s / 2 * Real.log (rho x ^ 2) < 1}
  · rw [indicator_of_mem hx]
    refine lintegral_mono fun y => ?_
    refine (indicator_le_self _ _ _).trans (le_of_eq ?_)
    show ENNReal.ofReal
      ((qd (shear (fun _ => 0) (x, y) 0) (shear (fun _ => 0) (x, y) 1))⁻¹) = _
    rw [e]
  · rw [indicator_of_notMem hx]
    have h0 : ∀ y : ℝ, Kf s (shear (fun _ => 0) (x, y)) = 0 := by
      intro y
      refine indicator_of_notMem (fun h => hx ?_) _
      have h1 : s / 2 * Real.log
        (qd (shear (fun _ => 0) (x, y) 0) (shear (fun _ => 0) (x, y) 1)) < 1 := h
      rw [e] at h1
      have h2 : Real.log (rho x ^ 2) ≤ Real.log (qd x y) := by
        refine Real.log_le_log (pow_pos (rho_pos x) 2) ?_
        rw [rho_sq]
        unfold qd
        linarith [sq_nonneg y]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
    simp [h0]

theorem zm_cont (φ : ℝ → ℝ) (e : ℕ → ℝ) (k : ℕ) : Continuous (zm φ e k) := by
  have h : Continuous fun z : Pl => z - !₂[(k : ℝ), φ k] := continuous_id.sub continuous_const
  exact h.const_smul (e k)⁻¹

theorem zm_int (G : Pl → ℝ≥0∞) (hG : Measurable G) (φ : ℝ → ℝ) (e : ℕ → ℝ) (k : ℕ)
    (he : 0 < e k) :
    (∫⁻ z, G (zm φ e k z)) = ENNReal.ofReal (e k ^ 2) * ∫⁻ z, G z := by
  have h1 : (∫⁻ z, G (zm φ e k z)) = ∫⁻ z : Pl, G ((e k)⁻¹ • z) :=
    lintegral_sub_right_eq_self (fun z : Pl => G ((e k)⁻¹ • z)) _
  have h2 := Measure.map_addHaar_smul (volume : Measure Pl) (inv_ne_zero he.ne')
  have h3 : (∫⁻ z, G z ∂(Measure.map (fun z : Pl => (e k)⁻¹ • z) volume)) =
      ∫⁻ z : Pl, G ((e k)⁻¹ • z) := lintegral_map hG (measurable_const_smul _)
  have h4 : |(((e k)⁻¹) ^ Module.finrank ℝ Pl)⁻¹| = e k ^ 2 := by
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv]
    exact abs_of_pos (pow_pos he 2)
  rw [h4] at h2
  rw [h1, ← h3, h2, lintegral_smul_measure, smul_eq_mul]

/-- A bound `K/√Q` on the support gives a pointwise bound of the square by `Kf`. -/
theorem Kf_bd (s K v : ℝ) (hs : 0 < s) (w : Pl)
    (h1 : qd (w 0) (w 1) ≤ Real.exp (1 / s) → |v| ≤ K * (Real.sqrt (qd (w 0) (w 1)))⁻¹)
    (h0 : Real.exp (1 / s) < qd (w 0) (w 1) → v = 0) :
    ENNReal.ofReal (v ^ 2) ≤ ENNReal.ofReal (K ^ 2) * Kf s w := by
  have hq := qd_pos (w 0) (w 1)
  rcases le_or_gt (qd (w 0) (w 1)) (Real.exp (1 / s)) with h | h
  · have hw : w ∈ {w : Pl | s / 2 * Real.log (qd (w 0) (w 1)) < 1} := by
      have h2 : Real.log (qd (w 0) (w 1)) ≤ 1 / s := (Real.log_le_iff_le_exp hq).2 h
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ s / 2)
      have h4 : s / 2 * (1 / s) = 1 / 2 := by field_simp
      show s / 2 * Real.log (qd (w 0) (w 1)) < 1
      linarith
    rw [Kf, indicator_of_mem hw, ← ENNReal.ofReal_mul (sq_nonneg K)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := pow_le_pow_left₀ (abs_nonneg v) (h1 h) 2
    rwa [sq_abs, mul_pow, inv_pow, Real.sq_sqrt hq.le] at h2
  · rw [h0 h]
    simp

theorem sqrt_exp (s q : ℝ) (hq : 0 < q) (h : q ≤ Real.exp (1 / s)) :
    Real.sqrt q ≤ Real.exp (1 / s) * (Real.sqrt q)⁻¹ := by
  have h1 := Real.sqrt_pos.2 hq
  rw [← div_eq_mul_inv, le_div_iff₀ h1, Real.mul_self_sqrt hq.le]
  exact h

theorem cl_bd (M a s : ℝ) (hM : 1 ≤ M) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hs : 0 < s) (w : Pl)
    (hD : 1 ≤ dd a (w 0) (w 1)) :
    ENNReal.ofReal (cl M a s w ^ 2) ≤ ENNReal.ofReal ((6 * M * Real.exp (1 / s)) ^ 2) * Kf s w := by
  have hM0 : 0 < M := by linarith
  refine Kf_bd s _ _ hs w (fun h => ?_) (fun h => cl_zero M a s hs w h.le)
  have hq := qd_pos (w 0) (w 1)
  have hx : |w 0| ≤ Real.sqrt (qd (w 0) (w 1)) :=
    Real.abs_le_sqrt (by unfold qd; linarith [sq_nonneg (w 1)])
  have hy : |w 1| ≤ Real.sqrt (qd (w 0) (w 1)) :=
    Real.abs_le_sqrt (by unfold qd; linarith [sq_nonneg (w 0)])
  have hr1 : 1 ≤ Real.sqrt (qd (w 0) (w 1)) :=
    Real.one_le_sqrt.2 (by unfold qd; linarith [sq_nonneg (w 0), sq_nonneg (w 1)])
  obtain ⟨-, -, d3⟩ := po_bds M a _ _ _ hM ha ha1 hD hr1 hx hy
  have e : cl M a s w = po M a (w 0) (w 1) * cu s (w 0) (w 1) := by
    rw [cl, lg_eq (v := dd a (w 0) (w 1)) (by linarith)]
    rfl
  have h1 : |cu s (w 0) (w 1)| ≤ 1 := by
    rw [cu, abs_of_nonneg (bb_nonneg _)]
    exact bb_le _
  rw [e, abs_mul]
  calc _ ≤ |po M a (w 0) (w 1)| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ 6 * M * Real.sqrt (qd (w 0) (w 1)) := by rw [mul_one]; exact d3
    _ ≤ 6 * M * (Real.exp (1 / s) * (Real.sqrt (qd (w 0) (w 1)))⁻¹) :=
        mul_le_mul_of_nonneg_left (sqrt_exp s _ hq h) (by positivity)
    _ = _ := by ring

/-- Product rule bound used for both partial derivatives. -/
theorem gr_bd_aux (B M s r p o c x E : ℝ) (hM : 1 ≤ M) (hB : 1 ≤ B) (hs : 0 < s) (hs1 : s ≤ 1)
    (hr1 : 1 ≤ r) (hp : |p| ≤ 2 * M) (ho : |o| ≤ 6 * M * r) (hc : |c| ≤ 1)
    (hx : |x| ≤ 2 * B * s * r⁻¹) (hE : r ≤ E * r⁻¹) :
    |p * c + o * x| ≤ 14 * B * M * E * r⁻¹ := by
  have hr : 0 < r := by linarith
  have hM0 : 0 < M := by linarith
  have hB0 : 0 < B := by linarith
  have hri := inv_pos.2 hr
  have hBM : 0 ≤ B * M := by positivity
  have h1 : |p * c| ≤ 2 * M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg p) hc).trans hp
  have h2 : |o * x| ≤ 12 * (B * M) := by
    rw [abs_mul]
    calc |o| * |x| ≤ 6 * M * r * (2 * B * s * r⁻¹) := by gcongr
      _ = 12 * (B * M) * s := by field_simp <;> ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hs1
  have h3 : M ≤ B * M := le_mul_of_one_le_left (by linarith) hB
  have h4 : 1 ≤ E * r⁻¹ := hr1.trans hE
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 14 * (B * M))
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ 14 * (B * M) * 1 := by linarith
    _ ≤ 14 * (B * M) * (E * r⁻¹) := h5
    _ = _ := by ring

theorem cl_gr_bd (B M a s : ℝ) (hB1 : 1 ≤ B) (hB : ∀ v, |deriv bb v| ≤ B) (hM : 1 ≤ M)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (w : Pl)
    (hD : 1 ≤ dd a (w 0) (w 1)) (j : Fin 2) :
    ENNReal.ofReal (gr (cl M a s) j w ^ 2) ≤
      ENNReal.ofReal ((14 * B * M * Real.exp (1 / s)) ^ 2) * Kf s w := by
  refine Kf_bd s _ _ hs w (fun h => ?_) (fun h => ?_)
  · have hq := qd_pos (w 0) (w 1)
    have hxq : w 0 ^ 2 ≤ qd (w 0) (w 1) := by unfold qd; linarith [sq_nonneg (w 1)]
    have hyq : w 1 ^ 2 ≤ qd (w 0) (w 1) := by unfold qd; linarith [sq_nonneg (w 0)]
    have hr1 : 1 ≤ Real.sqrt (qd (w 0) (w 1)) :=
      Real.one_le_sqrt.2 (by unfold qd; linarith [sq_nonneg (w 0), sq_nonneg (w 1)])
    obtain ⟨d1, d2, d3⟩ := po_bds M a _ _ _ hM ha ha1 hD hr1
      (Real.abs_le_sqrt hxq) (Real.abs_le_sqrt hyq)
    have h1 : |cu s (w 0) (w 1)| ≤ 1 := by
      rw [cu, abs_of_nonneg (bb_nonneg _)]
      exact bb_le _
    have hE := sqrt_exp s _ hq h
    fin_cases j
    · show |gr (cl M a s) 0 w| ≤ _
      rw [cl_gr0 M a s w (by linarith)]
      exact gr_bd_aux B M s _ _ _ _ _ _ hM hB1 hs hs1 hr1 d1 d3 h1
        (cux_bd B s _ _ hB hs hq hxq) hE
    · show |gr (cl M a s) 1 w| ≤ _
      rw [cl_gr1 M a s w (by linarith)]
      exact gr_bd_aux B M s _ _ _ _ _ _ hM hB1 hs hs1 hr1 d2 d3 h1
        (cux_bd B s _ _ hB hs hq hyq) hE
  · rw [(gr_congr (cl_far M a s hs w h) j).eq_of_nhds]
    simp [gr]

theorem cl_lap_bd (B M a s : ℝ) (hB : ∀ v, |deriv bb v| ≤ B)
    (hB2 : ∀ v, |deriv (deriv bb) v| ≤ B) (hM : 1 ≤ M)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (c : ℝ) (w : Pl)
    (hD : 1 ≤ dd a (w 0) (w 1)) :
    ENNReal.ofReal ((-(c * gr (gr (cl M a s) 0) 0 w + c * gr (gr (cl M a s) 1) 1 w)) ^ 2) ≤
      ENNReal.ofReal ((|c| * (200 * B * M * s)) ^ 2) * Kf s w := by
  refine Kf_bd s _ _ hs w (fun _ => ?_) (fun h => ?_)
  · rw [← mul_add, cl_lap M a s w (by linarith), abs_neg, abs_mul, mul_assoc (|c|)]
    exact mul_le_mul_of_nonneg_left
      (lap_bd B M a s _ _ hB hB2 hs hs1 hM ha ha1 hD) (abs_nonneg c)
  · have z : ∀ i j : Fin 2, gr (gr (cl M a s) i) j w = 0 := by
      intro i j
      have e0 : gr (fun _ : Pl => (0 : ℝ)) i = fun _ => 0 := by
        funext z
        simp [gr]
      rw [(gr_congr (gr_congr (cl_far M a s hs w h) i) j).eq_of_nhds, e0]
      simp [gr]
    rw [z, z]
    simp

/-- Summation over the clusters. -/
theorem L2_sum (φ : ℝ → ℝ) (s e K : ℕ → ℝ) (Ω : Set Pl) (hΩ : MeasurableSet Ω) (F : Pl → ℝ)
    (hF : Continuous F) (hs : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1) (he : ∀ k, 0 < e k)
    (hp : ∀ z ∈ Ω, ∃ k, ENNReal.ofReal (F z ^ 2) ≤
      ENNReal.ofReal (K k ^ 2) * Kf (s k) (zm φ e k z))
    (hK : Summable fun k => K k ^ 2 * (e k ^ 2 * (40 / s k))) :
    MemLp F 2 (volume.restrict Ω) := by
  have hm : ∀ k, Measurable fun z => Kf (s k) (zm φ e k z) := fun k =>
    (Kf_meas (s k)).comp (zm_cont φ e k).measurable
  have h0 : ∀ k, 0 ≤ K k ^ 2 * (e k ^ 2 * (40 / s k)) := fun k => by
    have := hs k
    positivity
  rw [memLp_two_iff_integrable_sq hF.aestronglyMeasurable]
  refine ⟨(hF.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => sq_nonneg (F z))]
  calc (∫⁻ z in Ω, ENNReal.ofReal (F z ^ 2))
      ≤ ∫⁻ z in Ω, ∑' k, ENNReal.ofReal (K k ^ 2) * Kf (s k) (zm φ e k z) := by
        refine setLIntegral_mono' hΩ fun z hz => ?_
        obtain ⟨k, hk⟩ := hp z hz
        exact hk.trans (ENNReal.le_tsum k)
    _ ≤ ∫⁻ z, ∑' k, ENNReal.ofReal (K k ^ 2) * Kf (s k) (zm φ e k z) :=
        setLIntegral_le_lintegral _ _
    _ = ∑' k, ∫⁻ z, ENNReal.ofReal (K k ^ 2) * Kf (s k) (zm φ e k z) :=
        lintegral_tsum fun k => ((hm k).const_mul _).aemeasurable
    _ ≤ ∑' k, ENNReal.ofReal (K k ^ 2 * (e k ^ 2 * (40 / s k))) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [lintegral_const_mul _ (hm k), zm_int _ (Kf_meas _) φ e k (he k),
          ENNReal.ofReal_mul (sq_nonneg (K k)), ENNReal.ofReal_mul (sq_nonneg (e k))]
        gcongr
        exact Kf_int _ (hs k) (hs1 k)
    _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg h0 hK]
        exact ENNReal.ofReal_lt_top

theorem Par.e_le {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e) (k : ℕ) :
    e k ≤ 1 := by
  have h1 : 1 ≤ Real.exp (1 / s k) := Real.one_le_exp (one_div_pos.2 (h.s0 k)).le
  have h2 := h.e1 k
  have h3 := le_mul_of_one_le_right (h.e0 k).le h1
  linarith

theorem Par.epi_meas {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e) :
    MeasurableSet (epi φ) :=
  (epi_open φ (continuous_iff_continuousAt.2 fun x => (h.hd x).continuousAt)).measurableSet

theorem L2_f {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e)
    (h1 : Summable fun k => M k ^ 2 * s k) :
    MemLp (fun z => -(gr (gr (uu φ M a s e) 0) 0 z + gr (gr (uu φ M a s e) 1) 1 z)) 2
      (volume.restrict (epi φ)) := by
  obtain ⟨B, hB1, hB⟩ := bb_bounds
  have hu := uu_smooth h
  refine L2_sum φ s e (fun k => |(e k)⁻¹| * (200 * B * M k * s k)) _ h.epi_meas _
    (((gr_smooth (gr_smooth hu 0) 0).continuous.add
      (gr_smooth (gr_smooth hu 1) 1).continuous).neg) h.s0 h.s1 h.e0 ?_ ?_
  · intro z hz
    obtain ⟨k, hk⟩ := uu_loc h z
    refine ⟨k, ?_⟩
    show ENNReal.ofReal ((-(gr (gr (uu φ M a s e) 0) 0 z +
      gr (gr (uu φ M a s e) 1) 1 z)) ^ 2) ≤ _
    rw [(gr_congr (gr_congr hk 0) 0).eq_of_nhds, (gr_congr (gr_congr hk 1) 1).eq_of_nhds,
      tm_gr2 φ M a s e k (h.e0 k), tm_gr2 φ M a s e k (h.e0 k)]
    exact cl_lap_bd B _ _ _ (fun v => (hB v).1) (fun v => (hB v).2) (h.M1 k) (h.a0 k) (h.a1 k)
      (h.s0 k) (h.s1 k) _ _ (epi_dd h k z (le_of_lt hz))
  · refine (h1.mul_left (200 ^ 2 * B ^ 2 * 40)).congr fun k => ?_
    have e0 := (h.e0 k).ne'
    have s0 := (h.s0 k).ne'
    rw [abs_of_pos (inv_pos.2 (h.e0 k))]
    field_simp <;> ring

/-- The hypothesis of `L2_u`, `L2_g` in the form used in the proofs. -/
theorem Me_weak {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e)
    (h2 : Summable fun k => (M k * e k * Real.exp (2 / s k)) ^ 2 / s k) :
    Summable fun k => (M k * e k * Real.exp (1 / s k)) ^ 2 / s k := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) h2
  · have := h.s0 k
    positivity
  · have hs := h.s0 k
    have he := h.e0 k
    have hM : 0 < M k := lt_of_lt_of_le one_pos (h.M1 k)
    have h3 : Real.exp (1 / s k) ≤ Real.exp (2 / s k) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) hs.le)
    gcongr

theorem L2_u {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e)
    (h3 : Summable fun k => (M k * e k * Real.exp (2 / s k)) ^ 2 / s k) :
    MemLp (uu φ M a s e) 2 (volume.restrict (epi φ)) := by
  have h2 := Me_weak h h3
  refine L2_sum φ s e (fun k => 6 * M k * Real.exp (1 / s k)) _ h.epi_meas _
    (uu_smooth h).continuous h.s0 h.s1 h.e0 ?_ ?_
  · intro z hz
    obtain ⟨k, hk⟩ := uu_loc h z
    refine ⟨k, ?_⟩
    rw [hk.eq_of_nhds]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (cl_bd (M k) (a k) (s k) (h.M1 k) (h.a0 k) (h.a1 k) (h.s0 k) (zm φ e k z)
        (epi_dd h k z (le_of_lt hz)))
    show (e k * cl (M k) (a k) (s k) (zm φ e k z)) ^ 2 ≤ _
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (h.e0 k).le (h.e_le k))
  · refine (h2.mul_left (36 * 40)).congr fun k => ?_
    (try dsimp only)
    ring

theorem L2_g {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ} (h : Par φ φ' M a s e)
    (h3 : Summable fun k => (M k * e k * Real.exp (2 / s k)) ^ 2 / s k) (j : Fin 2) :
    MemLp (gr (uu φ M a s e) j) 2 (volume.restrict (epi φ)) := by
  obtain ⟨B, hB1, hB⟩ := bb_bounds
  have h2 := Me_weak h h3
  refine L2_sum φ s e (fun k => 14 * B * M k * Real.exp (1 / s k)) _ h.epi_meas _
    (gr_smooth (uu_smooth h) j).continuous h.s0 h.s1 h.e0 ?_ ?_
  · intro z hz
    obtain ⟨k, hk⟩ := uu_loc h z
    refine ⟨k, ?_⟩
    rw [(gr_congr hk j).eq_of_nhds, tm_gr φ M a s e k (h.e0 k)]
    exact cl_gr_bd B _ _ _ hB1 (fun v => (hB v).1) (h.M1 k) (h.a0 k) (h.a1 k)
      (h.s0 k) (h.s1 k) _ (epi_dd h k z (le_of_lt hz)) j
  · refine (h2.mul_left (14 ^ 2 * B ^ 2 * 40)).congr fun k => ?_
    (try dsimp only)
    ring

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-! Boundary data: countable sum of scaled clusters. -/

/-- The normal derivative of one cluster along its model curve. -/
theorem m2_nd_alg {i : ℝ × ℝ} (hi : i ∈ S0) (s t : ℝ) :
    (qq i t * (pox (MM i) i.1 t (ph i t) * cu s t (ph i t) +
        po (MM i) i.1 t (ph i t) * cux s t (qd t (ph i t))) -
      (poy (MM i) i.1 t (ph i t) * cu s t (ph i t) +
        po (MM i) i.1 t (ph i t) * cux s (ph i t) (qd t (ph i t)))) / NN i t = hh i s t := by
  have hd := hi.2.1
  have l0 : 0 < lam2 i := lt_of_lt_of_le one_pos (lam2_ge i)
  have e1 : dd i.1 t (ph i t) = DD i t := rfl
  have e2 : qd t (ph i t) = QQ i t := rfl
  have h0 : MM i * i.2 * i.2 = 2 * (lam2 i)⁻¹ := by
    unfold MM
    field_simp
  have e3 : -(2 * (lam2 i)⁻¹) * eta i t + i.2 * (1 / 2) * Real.log (DD i t) =
      i.2 * po (MM i) i.1 t (ph i t) := by
    unfold po
    rw [e1]
    have h1 : i.1 * t - ph i t = -(i.2 * eta i t) := by
      unfold ph
      ring
    rw [h1]
    linear_combination (eta i t) * h0
  have e4 : qq i t * t - ph i t = i.2 * (y1 i t + i.1 * kap i t) := by
    unfold qq ph y1
    ring
  unfold hh Wb AA LQ
  rw [e3]
  unfold cux cu pox poy
  rw [e1, e2]
  linear_combination (2 * s * deriv bb (s * Real.log (QQ i t)) *
    po (MM i) i.1 t (ph i t) * (QQ i t)⁻¹ * (NN i t)⁻¹) * e4

theorem m2_hh_cont {i : ℝ × ℝ} (hi : i ∈ S0) (s : ℝ) : Continuous (hh i s) := by
  obtain ⟨C1, _, f1⟩ := cEb
  obtain ⟨C2, _, f2⟩ := cWb
  obtain ⟨C3, _, f3⟩ := LQ_facts
  have c1 : Continuous (Eb i) := continuous_iff_continuousAt.2 fun t => by
    obtain ⟨d, h, _⟩ := f1 i hi t
    exact h.continuousAt
  have c2 : Continuous (Wb i) := continuous_iff_continuousAt.2 fun t => by
    obtain ⟨d, h, _⟩ := f2 i hi t
    exact h.continuousAt
  have c3 : Continuous (LQ i) := continuous_iff_continuousAt.2 fun t => by
    obtain ⟨d, h, _⟩ := f3 i hi t
    exact h.continuousAt
  have c4 : Continuous (AA i) := by
    rw [show AA i = fun t => MM i * lam i / kk i + i.2 * Eb i t from funext (AA_eq hi)]
    exact continuous_const.add (continuous_const.mul c1)
  have c5 : Continuous (deriv bb) := (contDiff_infty_iff_deriv.1 bb_smooth).2.continuous
  have c6 : Continuous fun t => s * LQ i t := continuous_const.mul c3
  exact (c4.mul (bb_smooth.continuous.comp c6)).add
    ((continuous_const.mul (c5.comp c6)).mul c2)

theorem m2_hh_zero (i : ℝ × ℝ) (s t : ℝ) (hs : 0 < s) (h : Real.exp (1 / s) ≤ 1 + t ^ 2) :
    hh i s t = 0 := by
  have h1 : Real.exp (1 / s) ≤ QQ i t := by
    refine h.trans ?_
    rw [← rho_sq]
    exact QQ_ge i t
  have h2 : 1 / s ≤ LQ i t :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).2 h1
  have h3 : 1 ≤ s * LQ i t := by
    rw [div_le_iff₀ hs] at h2
    linarith
  have h4 : deriv bb (s * LQ i t) = 0 := by
    have : IsLocalMin bb (s * LQ i t) := Eventually.of_forall fun w => by
      rw [bb_zero h3]
      exact bb_nonneg w
    exact this.deriv_eq_zero
  rw [hh, bb_zero h3, h4]
  ring

theorem m2_hh_bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ i ∈ S0, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ t,
    |hh i s t| ≤ K / i.2 ^ 2 := by
  obtain ⟨C1, hC1, f1⟩ := cEb
  obtain ⟨C2, hC2, f2⟩ := cWb
  obtain ⟨B, hB, f4⟩ := bb_bounds
  refine ⟨2 + C1 + B * C2, by positivity, fun i hi s hs hs1 t => ?_⟩
  have hd := hi.2.1
  have hd1 := hi.2.2
  obtain ⟨_, _, a2, _⟩ := f1 i hi t
  obtain ⟨_, _, b2, _⟩ := f2 i hi t
  have z1 : rho t ^ (-2 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (one_le_rho t) (by norm_num)
  have z2 : rho t ^ (-1 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (one_le_rho t) (by norm_num)
  have a3 : |Eb i t| ≤ C1 := a2.trans (mul_le_of_le_one_right hC1 z1)
  have b3 : |Wb i t| ≤ C2 := b2.trans (mul_le_of_le_one_right hC2 z2)
  have d2 : 0 < i.2 ^ 2 := by positivity
  have d3 : 1 ≤ 1 / i.2 ^ 2 := by
    rw [le_div_iff₀ d2]
    nlinarith
  have l1 := lam_ge i
  have k1 := kk_ge i
  have hc : |MM i * lam i / kk i| ≤ 2 / i.2 ^ 2 := by
    have hM : MM i * lam i / kk i = 2 / (lam i * i.2 ^ 2 * kk i) := by
      rw [MM, ← lam_sq i]
      field_simp
    rw [hM, abs_of_pos (by positivity)]
    gcongr
    have h1 : 1 ≤ lam i * kk i := by nlinarith
    nlinarith
  have hA : |AA i t| ≤ 2 / i.2 ^ 2 + C1 := by
    rw [AA_eq hi]
    refine (abs_add_le _ _).trans (add_le_add hc ?_)
    rw [abs_mul, abs_of_pos hd]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans a3
  have hb : |bb (s * LQ i t)| ≤ 1 := by
    rw [abs_of_nonneg (bb_nonneg _)]
    exact bb_le _
  have h1 : |AA i t * bb (s * LQ i t)| ≤ 2 / i.2 ^ 2 + C1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hA
  have h2 : |s * deriv bb (s * LQ i t) * Wb i t| ≤ B * C2 := by
    rw [abs_mul, abs_mul, abs_of_pos hs]
    have h3 : s * |deriv bb (s * LQ i t)| ≤ B :=
      (mul_le_of_le_one_left (abs_nonneg _) hs1).trans (f4 _).1
    exact mul_le_mul h3 b3 (abs_nonneg _) (by linarith)
  have h5 : 0 ≤ (C1 + B * C2) * (1 / i.2 ^ 2 - 1) :=
    mul_nonneg (by positivity) (by linarith)
  have h6 : (2 + C1 + B * C2) / i.2 ^ 2 =
      2 / i.2 ^ 2 + C1 + B * C2 + (C1 + B * C2) * (1 / i.2 ^ 2 - 1) := by ring
  rw [h6, hh]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem m2_cv (f : ℝ → ℝ≥0∞) (hf : Measurable f) (c e : ℝ) (he : 0 < e) :
    (∫⁻ x, f ((x - c) / e)) = ENNReal.ofReal e * ∫⁻ x, f x := by
  have h0 := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun x => f (x / e)) c
  refine h0.trans ?_
  have h := Real.map_volume_mul_right (inv_ne_zero he.ne')
  have h2 := lintegral_map (μ := (volume : Measure ℝ)) hf (measurable_mul_const e⁻¹)
  rw [h, lintegral_smul_measure, inv_inv, abs_of_pos he, smul_eq_mul] at h2
  simp only [div_eq_mul_inv]
  exact h2.symm

theorem m2_alg1 (A B e : ℝ) (he : 0 < e) : A / B = (e ^ 2)⁻¹ * (A / (B / e ^ 2)) := by
  rw [div_div_eq_mul_div]
  have h : (e ^ 2)⁻¹ * (A * e ^ 2 / B) = (e ^ 2 * (e ^ 2)⁻¹) * (A / B) := by ring
  rw [h, mul_inv_cancel₀ (by positivity), one_mul]

/-- The quotient in the seminorm. -/
noncomputable def m2_qt (h : ℝ → ℝ) (x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((h x - h y) ^ 2 / (x - y) ^ 2)

theorem m2_qt_meas (h : ℝ → ℝ) (hc : Continuous h) : Measurable (Function.uncurry (m2_qt h)) := by
  have := hc.measurable
  unfold m2_qt Function.uncurry
  fun_prop

/-- Scale invariance of the double integral. -/
theorem m2_dbl (h : ℝ → ℝ) (hc : Continuous h) (c e : ℝ) (he : 0 < e) :
    (∫⁻ x, ∫⁻ y, m2_qt (fun x => h ((x - c) / e)) x y) = ∫⁻ x, ∫⁻ y, m2_qt h x y := by
  have m2 := m2_qt_meas h hc
  have i1 : ∀ u, Measurable (m2_qt h u) := fun u => m2.comp measurable_prodMk_left
  have i2 : Measurable fun u => ∫⁻ v, m2_qt h u v := m2.lintegral_prod_right'
  have e1 : ∀ x y, m2_qt (fun x => h ((x - c) / e)) x y =
      ENNReal.ofReal ((e ^ 2)⁻¹) * m2_qt h ((x - c) / e) ((y - c) / e) := by
    intro x y
    unfold m2_qt
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h3 : (x - c) / e - (y - c) / e = (x - y) / e := by ring
    rw [h3, div_pow]
    exact m2_alg1 _ _ e he
  have e2 : ∀ x, (∫⁻ y, m2_qt (fun x => h ((x - c) / e)) x y) =
      ENNReal.ofReal ((e ^ 2)⁻¹) * (ENNReal.ofReal e * ∫⁻ y, m2_qt h ((x - c) / e) y) := by
    intro x
    rw [← m2_cv (m2_qt h ((x - c) / e)) (i1 _) c e he,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun y => e1 x y
  rw [lintegral_congr e2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, m2_cv (fun u => ∫⁻ v, m2_qt h u v) i2 c e he,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have h4 : (e ^ 2)⁻¹ * e * e = 1 := by
    rw [mul_assoc, ← pow_two, inv_mul_cancel₀ (by positivity)]
  rw [h4, ENNReal.ofReal_one, one_mul]

/-- Pieces with disjoint supports: pointwise bound with cross terms. -/
theorem m2_piece (F : ℝ → ℝ) (G : ℕ → ℝ → ℝ)
    (H : ∀ x, ∃ j, F x = G j x ∧ ∀ k, k ≠ j → G k x = 0) (x y : ℝ) :
    m2_qt F x y ≤ 2 * ∑' k, m2_qt (G k) x y := by
  obtain ⟨j, hj, hj'⟩ := H x
  obtain ⟨l, hl, hl'⟩ := H y
  by_cases h : j = l
  · rw [← h] at hl
    have h1 : m2_qt F x y = m2_qt (G j) x y := by
      unfold m2_qt
      rw [hj, hl]
    rw [h1, two_mul]
    exact (ENNReal.le_tsum (f := fun k => m2_qt (G k) x y) j).trans le_self_add
  · have a := hj' l (Ne.symm h)
    have b := hl' j h
    have s2 : m2_qt (G j) x y + m2_qt (G l) x y ≤ ∑' k, m2_qt (G k) x y := by
      have := ENNReal.sum_le_tsum (f := fun k => m2_qt (G k) x y) {j, l}
      rwa [Finset.sum_pair h] at this
    have h3 : m2_qt F x y ≤ 2 * (m2_qt (G j) x y + m2_qt (G l) x y) := by
      unfold m2_qt
      rw [hj, hl, a, b, ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : (G j x - G l y) ^ 2 ≤ 2 * (G j x) ^ 2 + 2 * (G l y) ^ 2 := by
        nlinarith [sq_nonneg (G j x + G l y)]
      calc (G j x - G l y) ^ 2 / (x - y) ^ 2
          ≤ (2 * (G j x) ^ 2 + 2 * (G l y) ^ 2) / (x - y) ^ 2 := by gcongr
        _ = _ := by ring
    refine h3.trans ?_
    gcongr

theorem m2_sum_semi (F : ℝ → ℝ) (G : ℕ → ℝ → ℝ) (hG : ∀ k, Continuous (G k))
    (H : ∀ x, ∃ j, F x = G j x ∧ ∀ k, k ≠ j → G k x = 0) :
    (∫⁻ x, ∫⁻ y, m2_qt F x y) ≤ 2 * ∑' k, ∫⁻ x, ∫⁻ y, m2_qt (G k) x y := by
  have m := fun k => m2_qt_meas (G k) (hG k)
  have i1 : ∀ k u, Measurable (m2_qt (G k) u) := fun k u => (m k).comp measurable_prodMk_left
  have i2 : ∀ k, Measurable fun u => ∫⁻ v, m2_qt (G k) u v := fun k => (m k).lintegral_prod_right'
  have e1 : ∀ x, (∫⁻ y, 2 * ∑' k, m2_qt (G k) x y) = 2 * ∑' k, ∫⁻ y, m2_qt (G k) x y := by
    intro x
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_tsum fun k => (i1 k x).aemeasurable]
  calc (∫⁻ x, ∫⁻ y, m2_qt F x y) ≤ ∫⁻ x, ∫⁻ y, 2 * ∑' k, m2_qt (G k) x y :=
        lintegral_mono fun x => lintegral_mono fun y => m2_piece F G H x y
    _ = ∫⁻ x, 2 * ∑' k, ∫⁻ y, m2_qt (G k) x y := lintegral_congr e1
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_tsum fun k => (i2 k).aemeasurable]

theorem m2_sum_sq (F : ℝ → ℝ) (G : ℕ → ℝ → ℝ) (hG : ∀ k, Continuous (G k))
    (H : ∀ x, ∃ j, F x = G j x ∧ ∀ k, k ≠ j → G k x = 0) :
    (∫⁻ x, ENNReal.ofReal (F x ^ 2)) ≤ ∑' k, ∫⁻ x, ENNReal.ofReal (G k x ^ 2) := by
  have i1 : ∀ k, Measurable fun x => ENNReal.ofReal (G k x ^ 2) := fun k =>
    ((hG k).pow 2).measurable.ennreal_ofReal
  rw [← lintegral_tsum fun k => (i1 k).aemeasurable]
  refine lintegral_mono fun x => ?_
  obtain ⟨j, hj, _⟩ := H x
  show ENNReal.ofReal (F x ^ 2) ≤ ∑' k, ENNReal.ofReal (G k x ^ 2)
  rw [hj]
  exact ENNReal.le_tsum (f := fun k => ENNReal.ofReal (G k x ^ 2)) j

/-! From the graph to the line. -/

open OMA.S_mo_149439 in
theorem m2_bm_le (φ φ' : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ')
    (hb : ∀ x, 0 ≤ φ' x ∧ φ' x ≤ 1) :
    boundaryMeasure (epi φ) ≤
      (2 : ℝ≥0∞) • Measure.map (fun t => (!₂[t, φ t] : Pl)) (volume : Measure ℝ) := by
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hst : ∀ x, HasStrictDerivAt φ (φ' x) x := fun x =>
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall hφ) hc.continuousAt
  have hn : ∀ x, ‖(!₂[1, φ' x] : Pl)‖ = Real.sqrt (1 + φ' x ^ 2) := fun x => by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hne : ∀ x, (!₂[1, φ' x] : Pl) ≠ 0 := fun x h => by
    have := congrArg (fun z : Pl => z 0) h
    simp at this
  have emb := graph_closed φ cφ
  rw [boundaryMeasure, epi_frontier φ cφ,
    curve_measure _ (fun x => (!₂[1, φ' x] : Pl)) emb (fun x => graph_strict φ φ' x (hst x)) hne,
    ← Measure.map_smul]
  refine Measure.map_mono ?_ emb.continuous.measurable
  rw [← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  have h1 : ‖(!₂[1, φ' x] : Pl)‖ ≤ 2 := by
    rw [hn, Real.sqrt_le_left (by norm_num)]
    nlinarith [(hb x).1, (hb x).2]
  exact (ENNReal.ofReal_le_ofReal h1).trans (by simp)

open OMA.S_mo_149439 in
theorem m2_bm_int (φ φ' : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ')
    (hb : ∀ x, 0 ≤ φ' x ∧ φ' x ≤ 1) (w : Pl → ℝ≥0∞) :
    (∫⁻ z, w z ∂(boundaryMeasure (epi φ))) ≤ 2 * ∫⁻ x, w (!₂[x, φ x]) := by
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  refine (lintegral_mono' (m2_bm_le φ φ' hφ hc hb) le_rfl).trans ?_
  rw [lintegral_smul_measure, (graph_closed φ cφ).measurableEmbedding.lintegral_map, smul_eq_mul]

theorem m2_graph_dist (φ : ℝ → ℝ) (x y : ℝ) :
    |x - y| ≤ dist (!₂[x, φ x] : Pl) (!₂[y, φ y]) := by
  have h2 := PiLp.norm_apply_le ((!₂[x, φ x] : Pl) - !₂[y, φ y]) 0
  rw [dist_eq_norm]
  simpa [Real.norm_eq_abs] using h2

theorem m2_quot_le (φ : ℝ → ℝ) (g : Pl → ℝ) (x y : ℝ) :
    ENNReal.ofReal ((g (!₂[x, φ x]) - g (!₂[y, φ y])) ^ 2 /
      dist (!₂[x, φ x] : Pl) (!₂[y, φ y]) ^ 2) ≤ m2_qt (fun x => g (!₂[x, φ x])) x y := by
  unfold m2_qt
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases h : x = y
  · rw [h]
    simp
  · have h1 : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 h)
    have h2 := m2_graph_dist φ x y
    rw [← sq_abs (x - y)]
    gcongr

open OMA.S_mo_149439 in
/-- Finite integrals on the line give the boundary condition of the statement. -/
theorem m2_to_line (φ φ' : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ')
    (hb : ∀ x, 0 ≤ φ' x ∧ φ' x ≤ 1) (g : Pl → ℝ) (hg : Continuous g)
    (h1 : (∫⁻ x, ENNReal.ofReal (g (!₂[x, φ x]) ^ 2)) < ∞)
    (h2 : (∫⁻ x, ∫⁻ y, m2_qt (fun x => g (!₂[x, φ x])) x y) < ∞) :
    HasBoundaryHalfDerivative (epi φ) g := by
  constructor
  · rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
    refine ⟨(hg.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
    exact lt_of_le_of_lt (m2_bm_int φ φ' hφ hc hb fun z => ENNReal.ofReal (g z ^ 2))
      (ENNReal.mul_lt_top (by simp) h1)
  · refine lt_of_le_of_lt (m2_bm_int φ φ' hφ hc hb _) (ENNReal.mul_lt_top (by simp) ?_)
    have h3 : ∀ x : ℝ, (∫⁻ y, ENNReal.ofReal ((g (!₂[x, φ x]) - g y) ^ 2 /
        dist (!₂[x, φ x] : Pl) y ^ 2) ∂(boundaryMeasure (epi φ))) ≤
        2 * ∫⁻ y, m2_qt (fun x => g (!₂[x, φ x])) x y := fun x =>
      (m2_bm_int φ φ' hφ hc hb _).trans (by
        gcongr with y
        exact m2_quot_le φ g x y)
    refine lt_of_le_of_lt (lintegral_mono h3) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact ENNReal.mul_lt_top (by simp) h2

/-! Parameters. -/

theorem m2_par_S0 {a d : ℝ} {k : ℕ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hd : 0 < d ∧ d ≤ 1 / 40 * (1 / 2) ^ k) : ((a, d) : ℝ × ℝ) ∈ S0 := by
  refine ⟨ha, hd.1, hd.2.trans ?_⟩
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem m2_par_sq {d : ℝ} {k : ℕ} (hd : 0 < d ∧ d ≤ 1 / 40 * (1 / 2) ^ k) :
    d ≤ 1 / 40 ∧ 0 < d ^ 6 ∧ d ^ 6 ≤ d ∧ d ^ 6 ≤ 1 ∧ 5 * d ^ 2 ≤ (1 / 2) ^ k := by
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 := hd.1
  have h2 : d ≤ 1 / 40 := by linarith [hd.2]
  have h3 : d ^ 6 ≤ d ^ 1 := pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
  rw [pow_one] at h3
  refine ⟨h2, by positivity, h3, by linarith, ?_⟩
  have h4 : d ^ 2 ≤ 1 / 40 * d := by nlinarith
  linarith [hd.2]

theorem m2_semi_k : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (a d e : ℝ), 0 ≤ a ∧ a ≤ 1 →
    0 < d ∧ d ≤ 1 / 40 * (1 / 2) ^ k → 0 < e →
    (∫⁻ x, ∫⁻ y, m2_qt (fun x => hh (a, d) (d ^ 6) ((x - (k : ℝ)) / e)) x y) ≤
      2 * (Ck * ENNReal.ofReal (C * (1 / 2) ^ k)) := by
  obtain ⟨C, hC, h⟩ := boundary_bound
  refine ⟨C, hC, fun k a d e ha hd he => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := m2_par_sq hd
  have hi := m2_par_S0 ha hd
  have h0 := hd.1
  rw [m2_dbl (hh (a, d) (d ^ 6)) (m2_hh_cont hi _) (k : ℝ) e he]
  refine (h (a, d) hi (d ^ 6) p2 p4).trans ?_
  have h3 : (d + d ^ 6) ^ 2 + d ^ 6 / d ^ 4 ≤ (1 / 2) ^ k := by
    have h4 : d ^ 6 / d ^ 4 = d ^ 2 := by
      rw [div_eq_iff (by positivity)]
      ring
    have h5 : (d + d ^ 6) ^ 2 ≤ (2 * d) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [h4]
    nlinarith
  have h6 : ENNReal.ofReal (C * ((d + d ^ 6) ^ 2 + d ^ 6 / d ^ 4)) ≤
      ENNReal.ofReal (C * (1 / 2) ^ k) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h3 hC)
  show 2 * (Ck * ENNReal.ofReal (C * ((d + d ^ 6) ^ 2 + d ^ 6 / d ^ 4))) ≤ _
  gcongr

theorem m2_far_zero (a d e x c : ℝ) (hd : 0 < d)
    (he : 0 < e ∧ e * Real.exp (1 / d ^ 6) ≤ d ^ 6 / 8) (h : d ^ 6 / 8 < |x - c|) :
    hh (a, d) (d ^ 6) ((x - c) / e) = 0 := by
  have h6 : 0 < d ^ 6 := by positivity
  refine m2_hh_zero _ _ _ h6 ?_
  set E : ℝ := Real.exp (1 / d ^ 6) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE0 : 0 < E := by linarith
  have h1 : E ≤ |(x - c) / e| := by
    rw [abs_div, abs_of_pos he.1, le_div_iff₀ he.1, mul_comm]
    exact he.2.trans h.le
  have h3 := pow_le_pow_left₀ hE0.le h1 2
  rw [sq_abs] at h3
  nlinarith

theorem m2_l2_k : ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) (a d e : ℝ), 0 ≤ a ∧ a ≤ 1 →
    0 < d ∧ d ≤ 1 / 40 * (1 / 2) ^ k → 0 < e ∧ e * Real.exp (1 / d ^ 6) ≤ d ^ 6 / 8 →
    (∫⁻ x, ENNReal.ofReal (hh (a, d) (d ^ 6) ((x - (k : ℝ)) / e) ^ 2)) ≤
      ENNReal.ofReal (K * (1 / 2) ^ k) := by
  obtain ⟨K, hK, h⟩ := m2_hh_bd
  refine ⟨K ^ 2, by positivity, fun k a d e ha hd he => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := m2_par_sq hd
  have hi := m2_par_S0 ha hd
  have h0 := hd.1
  have h1 : ∀ x : ℝ, ENNReal.ofReal (hh (a, d) (d ^ 6) ((x - (k : ℝ)) / e) ^ 2) ≤
      (Icc ((k : ℝ) - d ^ 6 / 8) (k + d ^ 6 / 8)).indicator
        (fun _ => ENNReal.ofReal ((K / d ^ 2) ^ 2)) x := by
    intro x
    by_cases hx : |x - (k : ℝ)| ≤ d ^ 6 / 8
    · have hx' := abs_le.1 hx
      have hm : x ∈ Icc ((k : ℝ) - d ^ 6 / 8) (k + d ^ 6 / 8) :=
        ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      rw [Set.indicator_of_mem hm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs (hh _ _ _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h (a, d) hi (d ^ 6) p2 p4 _) 2
    · rw [m2_far_zero a d e x k h0 he (not_le.1 hx)]
      simp
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (K / d ^ 2) ^ 2 * ((k : ℝ) + d ^ 6 / 8 - (k - d ^ 6 / 8)) = K ^ 2 * (d ^ 2 / 4) := by
    field_simp
    ring
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

theorem m2_geo_lt (C : ℝ) : ∑' k : ℕ, ENNReal.ofReal (C * (1 / 2) ^ k) < ∞ :=
  Summable.tsum_ofReal_lt_top (summable_geometric_two.mul_left C)

/-- The boundary data of the glued potential satisfies the condition of the statement. -/
theorem half_data (φ φ' : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ')
    (hb : ∀ x, 0 ≤ φ' x ∧ φ' x ≤ 1) (g : Pl → ℝ) (hg : Continuous g) (a d s e : ℕ → ℝ)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (hd : ∀ k, 0 < d k ∧ d k ≤ 1 / 40 * (1 / 2) ^ k)
    (hs : ∀ k, s k = d k ^ 6) (he : ∀ k, 0 < e k ∧ e k * Real.exp (1 / s k) ≤ d k ^ 6 / 8)
    (hloc : ∀ (k : ℕ) (x : ℝ), |x - (k : ℝ)| ≤ 1 / 8 →
      g (!₂[x, φ x]) = hh (a k, d k) (s k) ((x - (k : ℝ)) / e k))
    (hzero : ∀ x : ℝ, (∀ k : ℕ, 1 / 8 < |x - (k : ℝ)|) → g (!₂[x, φ x]) = 0) :
    OMA.S_mo_149439.HasBoundaryHalfDerivative (epi φ) g := by
  simp_rw [hs] at he hloc
  let F : ℝ → ℝ := fun x => g (!₂[x, φ x])
  let G : ℕ → ℝ → ℝ := fun k x => hh (a k, d k) (d k ^ 6) ((x - (k : ℝ)) / e k)
  have hG : ∀ k, Continuous (G k) := fun k =>
    (m2_hh_cont (m2_par_S0 (ha k) (hd k)) _).comp ((continuous_id.sub continuous_const).div_const _)
  have hfar : ∀ (k : ℕ) (x : ℝ), 1 / 8 < |x - (k : ℝ)| → G k x = 0 := fun k x h =>
    m2_far_zero _ _ _ _ _ (hd k).1 (he k) (by linarith [(m2_par_sq (hd k)).2.2.2.1])
  have H : ∀ x, ∃ j, F x = G j x ∧ ∀ k, k ≠ j → G k x = 0 := by
    intro x
    by_cases hx : ∃ k : ℕ, |x - (k : ℝ)| ≤ 1 / 8
    · obtain ⟨j, hj⟩ := hx
      refine ⟨j, ?_, fun k hk => hfar k x ?_⟩
      · exact hloc j x hj
      · have hj' := abs_le.1 hj
        rw [lt_abs]
        rcases lt_or_gt_of_ne hk with h2 | h2
        · have h3 : (k : ℝ) + 1 ≤ j := by exact_mod_cast h2
          left
          linarith [hj'.1]
        · have h3 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h2
          right
          linarith [hj'.2]
    · have hx' : ∀ k : ℕ, 1 / 8 < |x - (k : ℝ)| := fun k => not_le.1 fun h => hx ⟨k, h⟩
      refine ⟨0, ?_, fun k _ => hfar k x (hx' k)⟩
      rw [hfar 0 x (hx' 0)]
      exact hzero x hx'
  refine m2_to_line φ φ' hφ hc hb g hg ?_ ?_
  · obtain ⟨K, _, h⟩ := m2_l2_k
    refine lt_of_le_of_lt (m2_sum_sq F G hG H) (lt_of_le_of_lt ?_ (m2_geo_lt K))
    exact ENNReal.tsum_le_tsum fun k => h k (a k) (d k) (e k) (ha k) (hd k) (he k)
  · obtain ⟨C, _, h⟩ := m2_semi_k
    refine lt_of_le_of_lt (m2_sum_semi F G hG H) (ENNReal.mul_lt_top (by simp) ?_)
    have h1 : ∑' k, (∫⁻ x, ∫⁻ y, m2_qt (G k) x y) ≤
        ∑' k : ℕ, 2 * (Ck * ENNReal.ofReal (C * (1 / 2) ^ k)) :=
      ENNReal.tsum_le_tsum fun k => h k (a k) (d k) (e k) (ha k) (hd k) (he k).1
    refine lt_of_le_of_lt h1 ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top Ck_lt (m2_geo_lt C))

variable {φ φ' : ℝ → ℝ} {M a s e : ℕ → ℝ}

/-- The normal derivative along the curve near the `k`-th bend. -/
theorem nd_hh (h : Par φ φ' M a s e) (k : ℕ) (d x : ℝ) (hi : ((a k, d) : ℝ × ℝ) ∈ S0)
    (hM : M k = MM (a k, d)) (hx : |x - (k : ℝ)| ≤ 1 / 8)
    (hq : φ' x = qq (a k, d) ((x - (k : ℝ)) / e k))
    (hp : φ x = φ k + e k * ph (a k, d) ((x - (k : ℝ)) / e k)) :
    nd φ' (uu φ M a s e) (!₂[x, φ x]) = hh (a k, d) (s k) ((x - (k : ℝ)) / e k) := by
  have e0 := (h.e0 k).ne'
  have hx' : |x - (k : ℝ)| < 7 / 8 := lt_of_le_of_lt hx (by norm_num)
  have w0 : zm φ e k (!₂[x, φ x]) 0 = (x - (k : ℝ)) / e k := zm0 φ e k (!₂[x, φ x])
  have w1 : zm φ e k (!₂[x, φ x]) 1 = ph (a k, d) ((x - (k : ℝ)) / e k) := by
    have h1 : zm φ e k (!₂[x, φ x]) 1 = (φ x - φ k) / e k := zm1 φ e k (!₂[x, φ x])
    rw [h1, hp, add_sub_cancel_left, mul_div_cancel_left₀ _ e0]
  have hD : 1 ≤ dd (a k) (zm φ e k (!₂[x, φ x]) 0) (zm φ e k (!₂[x, φ x]) 1) :=
    epi_dd h k (!₂[x, φ x]) le_rfl
  have hD' : 1 / 2 < dd (a k) (zm φ e k (!₂[x, φ x]) 0) (zm φ e k (!₂[x, φ x]) 1) := by linarith
  have g0 := (uu_gr h k (!₂[x, φ x]) hx' 0).trans (cl_gr0 (M k) (a k) (s k) _ hD')
  have g1 := (uu_gr h k (!₂[x, φ x]) hx' 1).trans (cl_gr1 (M k) (a k) (s k) _ hD')
  rw [w0, w1, hM] at g0 g1
  show (φ' x * gr (uu φ M a s e) 0 (!₂[x, φ x]) - gr (uu φ M a s e) 1 (!₂[x, φ x])) /
    Real.sqrt (1 + φ' x ^ 2) = _
  rw [g0, g1, hq]
  exact m2_nd_alg hi (s k) ((x - (k : ℝ)) / e k)

end OMA.P_mo_149439

namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-! Auxiliary facts for the final contradiction (REV1). -/

theorem memLp_pair {μ : Measure Pl} {f0 f1 : Pl → ℝ} (h0 : MemLp f0 2 μ) (h1 : MemLp f1 2 μ) :
    MemLp (fun z => (!₂[f0 z, f1 z] : Pl)) 2 μ := by
  refine memLp_piLp_iff.2 fun i => ?_
  fin_cases i
  · exact h0
  · exact h1

theorem memLp_coord {μ : Measure Pl} {D : Pl → Pl} (h : MemLp D 2 μ) (j : Fin 2) :
    MemLp (fun z => D z j) 2 μ :=
  memLp_piLp_iff.1 h j

/-- An `L²` function on `Ω` is locally integrable there. -/
theorem memLp_loc {Ω : Set Pl} {F : Pl → ℝ} (h : MemLp F 2 (volume.restrict Ω)) :
    LocallyIntegrableOn F Ω volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (h.locallyIntegrable (by norm_num))

/-- The box of width `2e` and height `e` above the point `(p,q)`. -/
def bx (p q e : ℝ) : Set Pl :=
  {z | (p - e ≤ z 0 ∧ z 0 ≤ p + e) ∧ q + 3 * e ≤ z 1 ∧ z 1 ≤ q + 4 * e}

theorem bx_meas (p q e : ℝ) : MeasurableSet (bx p q e) := by
  have h0 : Continuous fun z : Pl => z 0 := by fun_prop
  have h1 : Continuous fun z : Pl => z 1 := by fun_prop
  exact (((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)).inter
    ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const))).measurableSet

theorem bx_vol (p q e : ℝ) (he : 0 < e) : volume (bx p q e) = ENNReal.ofReal (2 * e ^ 2) := by
  have h1 : bx p q e = (WithLp.ofLp : Pl → (Fin 2 → ℝ)) ⁻¹'
      Icc ![p - e, q + 3 * e] ![p + e, q + 4 * e] := by
    ext z
    constructor
    · rintro ⟨⟨a1, a2⟩, a3, a4⟩
      constructor
      · intro i
        fin_cases i
        · exact a1
        · exact a3
      · intro i
        fin_cases i
        · exact a2
        · exact a4
    · rintro ⟨a, b⟩
      exact ⟨⟨a 0, b 0⟩, a 1, b 1⟩
  rw [h1, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_two]
  show ENNReal.ofReal (p + e - (p - e)) * ENNReal.ofReal (q + 4 * e - (q + 3 * e)) = _
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- Infinitely many disjoint boxes, each with the same amount of energy, exclude `L²`. -/
theorem blow {Ω : Set Pl} {F : Pl → ℝ} (hF : MemLp F 2 (volume.restrict Ω)) (B : ℕ → Set Pl)
    (hm : ∀ k, MeasurableSet (B k)) (hd : ∀ j k, j ≠ k → Disjoint (B j) (B k))
    (hs : ∀ k, B k ⊆ Ω) (c : ℝ) (hc : 0 < c) (e : ℕ → ℝ) (he : ∀ k, 0 < e k)
    (hv : ∀ k, volume (B k) = ENNReal.ofReal (2 * e k ^ 2))
    (hb : ∀ᵐ x ∂(volume : Measure Pl), ∀ k, x ∈ B k → c / e k ≤ F x) : False := by
  have hi : Integrable (fun x => F x ^ 2) (volume.restrict Ω) := hF.integrable_sq
  have hfin : (∫⁻ x in Ω, ENNReal.ofReal (F x ^ 2)) < ∞ := hi.lintegral_lt_top
  have h1 : ∀ k, ENNReal.ofReal (2 * c ^ 2) ≤ ∫⁻ x in B k, ENNReal.ofReal (F x ^ 2) := by
    intro k
    have e0 := he k
    have h2 : ENNReal.ofReal (2 * c ^ 2) =
        ∫⁻ _ in B k, ENNReal.ofReal ((c / e k) ^ 2) := by
      rw [setLIntegral_const, hv k, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp
    rw [h2]
    refine lintegral_mono_ae ((ae_restrict_iff' (hm k)).2 ?_)
    filter_upwards [hb] with x hx hxk
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (div_nonneg hc.le e0.le) (hx k hxk) 2)
  have h3 : (∑' _ : ℕ, ENNReal.ofReal (2 * c ^ 2)) ≤ ∫⁻ x in Ω, ENNReal.ofReal (F x ^ 2) :=
    calc (∑' _ : ℕ, ENNReal.ofReal (2 * c ^ 2))
        ≤ ∑' k, ∫⁻ x in B k, ENNReal.ofReal (F x ^ 2) := ENNReal.tsum_le_tsum h1
      _ = ∫⁻ x in ⋃ k, B k, ENNReal.ofReal (F x ^ 2) :=
          (lintegral_iUnion hm (fun j k hjk => hd j k hjk) _).symm
      _ ≤ _ := lintegral_mono_set (iUnion_subset hs)
  have h4 : ENNReal.ofReal (2 * c ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [ENNReal.tsum_const_eq_top_of_ne_zero h4] at h3
  exact absurd hfin (not_lt.2 h3)

/-- From the integrated identity on `Ω` to the almost everywhere identity. -/
theorem weak_eq {Ω : Set Pl} (hΩ : IsOpen Ω) {D E : Pl → ℝ}
    (hD : LocallyIntegrableOn D Ω volume) (hE : LocallyIntegrableOn E Ω volume)
    (h : ∀ v : Pl → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v → HasCompactSupport v →
      tsupport v ⊆ Ω → (∫ x in Ω, D x * v x) = ∫ x in Ω, E x * v x) :
    ∀ᵐ x ∂(volume : Measure Pl), x ∈ Ω → D x = E x := by
  refine weak_unique Ω hΩ D E hD hE fun v h1 h2 h3 => ?_
  have hout : ∀ x, x ∉ tsupport v → v x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have iK : ∀ G : Pl → ℝ, LocallyIntegrableOn G Ω volume →
      IntegrableOn (fun x => G x * v x) Ω volume := by
    intro G hG
    have g1 : IntegrableOn G (tsupport v) volume := hG.integrableOn_compact_subset h3 h2
    have g2 : IntegrableOn (fun x => G x * v x) (tsupport v) volume :=
      g1.mul_continuousOn h1.continuous.continuousOn h2
    have g3 : Integrable (fun x => G x * v x) volume :=
      (integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hn
        exact hx (by show G x * v x = 0; rw [hout x hn, mul_zero])).1 g2
    exact g3.integrableOn
  have z : ∀ x, x ∉ Ω → v x • (D x - E x) = 0 := fun x hx => by
    rw [hout x fun hn => hx (h3 hn), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z]
  have e1 : (∫ x in Ω, v x • (D x - E x)) = ∫ x in Ω, (D x * v x - E x * v x) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show v x • (D x - E x) = D x * v x - E x * v x
    rw [smul_eq_mul]
    ring
  rw [e1, integral_sub (iK D hD) (iK E hE), h v h1 h2 h3, sub_self]

end OMA.P_mo_149439


namespace OMA.P_mo_149439

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology MeasureTheory

/-! The contradiction. -/

theorem bx_in (p q e : ℝ) (he : 0 < e) (z : Pl) (hz : z ∈ bx p q e) :
    (-1 ≤ (z 0 - p) / e ∧ (z 0 - p) / e ≤ 1) ∧ 3 ≤ (z 1 - q) / e ∧ (z 1 - q) / e ≤ 4 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rw [le_div_iff₀ he, div_le_iff₀ he, le_div_iff₀ he, div_le_iff₀ he]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem ek_lt (k : ℕ) : ek k < 1 / 1000 := by
  have h1 := ek_exp k
  have h2 := sk_le k
  have h3 := sk_pos k
  have h4 : 1 ≤ Real.exp (1 / sk k) := Real.one_le_exp (by positivity)
  have h5 : ek k ≤ ek k * Real.exp (1 / sk k) := le_mul_of_one_le_right (ek_pos k).le h4
  have h6 : dl k ^ 6 = sk k := rfl
  linarith

theorem bx_near (q : ℝ) (k : ℕ) (z : Pl) (hz : z ∈ bx (k : ℝ) q (ek k)) :
    |z 0 - (k : ℝ)| ≤ 1 / 1000 := by
  have h := ek_lt k
  obtain ⟨⟨h1, h2⟩, -⟩ := hz
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem ph_lt {i : ℝ × ℝ} (hi : i ∈ S0) (t : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) : ph i t < 3 := by
  have hb := (abs_le.1 (eta_bd hi t)).2
  have ha : |t| ≤ 1 := abs_le.2 ⟨h1, h2⟩
  have a0 := hi.1.1
  have a1 := hi.1.2
  have d0 := hi.2.1
  have d1 := hi.2.2
  unfold ph
  have h5 : i.1 * t ≤ 1 := by nlinarith
  have h6 : eta i t ≤ 20 / 9 := by linarith
  have h7 : i.2 * eta i t ≤ i.2 * (20 / 9) := mul_le_mul_of_nonneg_left h6 d0.le
  linarith

theorem bx_epi (φ : ℝ → ℝ) (i : ℝ × ℝ) (hi : i ∈ S0) (k : ℕ)
    (hs : ∀ x : ℝ, |x - (k : ℝ)| ≤ 1 / 8 → φ x = φ k + ek k * ph i ((x - (k : ℝ)) / ek k)) :
    bx (k : ℝ) (φ k) (ek k) ⊆ epi φ := by
  intro z hz
  have e0 := ek_pos k
  have h1 := bx_in _ _ _ e0 z hz
  have h2 := hs (z 0) ((bx_near _ k z hz).trans (by norm_num))
  have h3 := ph_lt hi _ h1.1.1 h1.1.2
  have h4 := hz.2.1
  show φ (z 0) < z 1
  rw [h2]
  nlinarith

theorem bx_disj (q : ℕ → ℝ) (j k : ℕ) (hjk : j ≠ k) :
    Disjoint (bx (j : ℝ) (q j) (ek j)) (bx (k : ℝ) (q k) (ek k)) := by
  refine Set.disjoint_left.2 fun z hj hk => hjk ?_
  have h1 := abs_le.1 (bx_near _ j z hj)
  have h2 := abs_le.1 (bx_near _ k z hk)
  rcases lt_trichotomy j k with h3 | h3 | h3
  · have h4 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h3
    linarith
  · exact h3
  · have h4 : (k : ℝ) + 1 ≤ j := by exact_mod_cast h3
    linarith

theorem hess_ge {φ φ' : ℝ → ℝ} {M a : ℕ → ℝ} (h : Par φ φ' M a sk ek) (k : ℕ) (z : Pl)
    (hz : z ∈ bx (k : ℝ) (φ k) (ek k)) (hz' : z ∈ epi φ) :
    1 / 100 / ek k ≤ gr (gr (uu φ M a sk ek) 0) 0 z := by
  have e0 := ek_pos k
  have hn := bx_near _ k z hz
  have hD := epi_dd h k z (le_of_lt hz')
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := bx_in _ _ _ e0 z hz
  rw [← zm0 φ ek k z] at h1 h2
  rw [← zm1 φ ek k z] at h3 h4
  have s0 := sk_pos k
  have s1 := sk_le k
  have hq : qd (zm φ ek k z 0) (zm φ ek k z 1) ≤ 18 := by
    unfold qd
    nlinarith
  have hl : sk k * Real.log (qd (zm φ ek k z 0) (zm φ ek k z 1)) < 1 / 2 := by
    have h5 := Real.log_le_sub_one_of_pos (qd_pos (zm φ ek k z 0) (zm φ ek k z 1))
    have h6 : Real.log (qd (zm φ ek k z 0) (zm φ ek k z 1)) ≤ 17 := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 s0.le
    linarith
  rw [uu_gr2 h k z (lt_of_le_of_lt hn (by norm_num)) 0 0,
    cl_gr00 (M k) (a k) (sk k) _ (by linarith) hl, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left (poxx_ge (a k) _ _ (h.a0 k) (h.a1 k) h1 h2 h3 h4)
    (inv_pos.2 e0).le

open OMA.S_mo_149439 in
theorem no_second {φ φ' : ℝ → ℝ} {M a : ℕ → ℝ} (h : Par φ φ' M a sk ek)
    (hi : ∀ k, (a k, dl k) ∈ S0)
    (hs : ∀ (k : ℕ) (x : ℝ), |x - (k : ℝ)| ≤ 1 / 8 →
      φ x = φ k + ek k * ph (a k, dl k) ((x - (k : ℝ)) / ek k)) (D : Plane → Plane)
    (hD : HasWeakL2Gradient (epi φ) (fun x => gr (uu φ M a sk ek) 0 x) D) : False := by
  obtain ⟨-, hD2, hw⟩ := hD
  have hO := epi_open φ (continuous_iff_continuousAt.2 fun x => (h.hd x).continuousAt)
  have hg := gr_smooth (uu_smooth h) 0
  have hgg := gr_smooth hg 0
  have hD0 : MemLp (fun x => D x 0) 2 (volume.restrict (epi φ)) := memLp_coord hD2 0
  have l2 : LocallyIntegrableOn (gr (gr (uu φ M a sk ek) 0) 0) (epi φ) volume :=
    hgg.continuous.locallyIntegrable.locallyIntegrableOn _
  have ha := weak_eq hO (memLp_loc hD0) l2 (by
    intro v hv hs ht
    have a1 := hw 0 v ⟨hv, hs⟩ ht
    have a2 := ibp (epi φ) (gr (uu φ M a sk ek) 0) v hg hv hs ht 0
    exact neg_injective (a1.symm.trans a2))
  have hB : ∀ k : ℕ, bx (k : ℝ) (φ k) (ek k) ⊆ epi φ := fun k => bx_epi φ _ (hi k) k (hs k)
  refine blow hD0 (fun k : ℕ => bx (k : ℝ) (φ k) (ek k)) (fun k => bx_meas _ _ _)
    (bx_disj fun k => φ k) hB (1 / 100) (by norm_num) ek ek_pos
    (fun k => bx_vol _ _ _ (ek_pos k)) ?_
  filter_upwards [ha] with x hx k hk
  rw [hx (hB k hk)]
  exact hess_ge h k x hk (hB k hk)

end OMA.P_mo_149439

open MeasureTheory OMA.S_mo_149439 OMA.P_mo_149439 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149439.main) := by
  intro H
  obtain ⟨φ, φ', a, h, hφs, hφ', hb, hi, hloc⟩ := geo_exists
  have hc := hφs.continuous
  have hu := uu_smooth h
  have hab : ∀ k, 0 ≤ a k ∧ a k ≤ 1 := fun k => ⟨h.a0 k, h.a1 k⟩
  have hme := sum_Me a hab
  have hnd : Continuous (nd φ' (uu φ (Mk a) a sk ek)) := by
    have c0 := (gr_smooth hu 0).continuous
    have c1 := (gr_smooth hu 1).continuous
    have c2 : Continuous fun z : Pl => φ' (z 0) := hφ'.comp (by fun_prop)
    have c3 : Continuous fun z : Pl => Real.sqrt (1 + φ' (z 0) ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.add (c2.pow 2))
    exact ((c2.mul c0).sub c1).div c3 fun z => (Real.sqrt_pos.2 (by positivity)).ne'
  have hg : HasBoundaryHalfDerivative (epi φ) (nd φ' (uu φ (Mk a) a sk ek)) := by
    refine half_data φ φ' h.hd hφ' hb _ hnd a dl sk ek hab (fun k => ⟨dl_pos k, le_rfl⟩)
      (fun _ => rfl) (fun k => ⟨ek_pos k, ek_exp k⟩) ?_ ?_
    · intro k x hx
      exact nd_hh h k (dl k) x (hi k) rfl hx (hloc k x hx).1 (hloc k x hx).2
    · intro x hx
      have h1 := (uu_far h (!₂[x, φ x]) (fun k => by simpa using hx k)).2
      simp only [nd, h1 0, h1 1, mul_zero, sub_zero, zero_div]
  obtain ⟨D, hD⟩ := H (epi φ) (epi_open φ hc) (epi_nonempty φ) (epi_convex φ φ' h.hd h.mono)
    (epi_boundary φ hφs) _ _ (uu φ (Mk a) a sk ek)
    (fun z => !₂[gr (uu φ (Mk a) a sk ek) 0 z, gr (uu φ (Mk a) a sk ek) 1 z])
    (L2_f h (sum_Ms a hab)) hg
    ⟨L2_u h hme, memLp_pair (L2_g h hme 0) (L2_g h hme 1), fun j v hv ht => by
      have h1 := ibp (epi φ) (uu φ (Mk a) a sk ek) v hu hv.1 hv.2 ht j
      fin_cases j
      · exact h1
      · exact h1⟩
    (fun v hv => by
      have h1 := neumann φ φ' h.hd hφ' (uu φ (Mk a) a sk ek) v hu hv.1 hv.2
      rw [boundaryMeasure, epi_frontier φ hc]
      simp_rw [Fin.sum_univ_two] at h1 ⊢
      exact h1) 0
  exact no_second h hi (fun k x hx => (hloc k x hx).2) D hD
