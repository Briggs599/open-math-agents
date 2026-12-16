import OMAStatements.S_mo_422540
import Mathlib

namespace OMA.mo_422540_proof

open MeasureTheory Metric Filter Topology OMA.S_mo_422540
open scoped RealInnerProductSpace

variable {n : ℕ}

/-! ## Plane rotations taking one unit vector to another -/

/-- The rotation in the plane of `u` and `v` that takes `u` to `v`. -/
noncomputable def rotFun (u v x : Euc n) : Euc n :=
  x + (⟪u, x⟫ + (⟪u, v⟫ * ⟪u, x⟫ - ⟪v, x⟫) / (1 + ⟪u, v⟫)) • v
    - (⟪v, x⟫ + (⟪u, x⟫ - ⟪u, v⟫ * ⟪v, x⟫) / (1 + ⟪u, v⟫)) • u

noncomputable def rotL (u v : Euc n) : Euc n →ₗ[ℝ] Euc n where
  toFun := rotFun u v
  map_add' x y := by
    simp only [rotFun, inner_add_right]
    module
  map_smul' r x := by
    simp only [rotFun, real_inner_smul_right, RingHom.id_apply]
    module

theorem continuous_rotFun (u v : Euc n) : Continuous (rotFun u v) :=
  (rotL u v).continuous_of_finiteDimensional

theorem rot_inner_self (u v x : Euc n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hc : 1 + ⟪u, v⟫ ≠ 0) :
    ⟪rotFun u v x, rotFun u v x⟫ = ⟪x, x⟫ := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  unfold rotFun
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, huu, hvv]
  simp only [real_inner_comm u x, real_inner_comm v x, real_inner_comm u v]
  field_simp
  ring

theorem rot_norm (u v x : Euc n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hc : 1 + ⟪u, v⟫ ≠ 0) :
    ‖rotFun u v x‖ = ‖x‖ := by
  have h := rot_inner_self u v x hu hv hc
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem rot_self (u v : Euc n) (hu : ‖u‖ = 1) (hc : 1 + ⟪u, v⟫ ≠ 0) : rotFun u v u = v := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have h2 : (1 - ⟪u, v⟫ * ⟪u, v⟫) / (1 + ⟪u, v⟫) = 1 - ⟪u, v⟫ := by
    field_simp
    ring
  unfold rotFun
  rw [huu, real_inner_comm u v, h2]
  module

theorem contAt_rot (u y v0 : Euc n) (h : 1 + ⟪u, v0⟫ ≠ 0) :
    ContinuousAt (fun v => rotFun u v y) v0 := by
  have hd : ContinuousAt (fun v : Euc n => 1 + ⟪u, v⟫) v0 :=
    (continuous_const.add (continuous_const.inner continuous_id)).continuousAt
  have hi : Continuous (fun v : Euc n => ⟪u, v⟫) := continuous_const.inner continuous_id
  have hj : Continuous (fun v : Euc n => ⟪v, y⟫) := continuous_id.inner continuous_const
  have hP : ContinuousAt
      (fun v : Euc n => ⟪u, y⟫ + (⟪u, v⟫ * ⟪u, y⟫ - ⟪v, y⟫) / (1 + ⟪u, v⟫)) v0 :=
    continuousAt_const.add (((hi.mul continuous_const).sub hj).continuousAt.div hd h)
  have hQ : ContinuousAt
      (fun v : Euc n => ⟪v, y⟫ + (⟪u, y⟫ - ⟪u, v⟫ * ⟪v, y⟫) / (1 + ⟪u, v⟫)) v0 :=
    hj.continuousAt.add ((continuous_const.sub (hi.mul hj)).continuousAt.div hd h)
  show ContinuousAt (fun v : Euc n => y + (⟪u, y⟫ + (⟪u, v⟫ * ⟪u, y⟫ - ⟪v, y⟫) / (1 + ⟪u, v⟫)) • v
    - (⟪v, y⟫ + (⟪u, y⟫ - ⟪u, v⟫ * ⟪v, y⟫) / (1 + ⟪u, v⟫)) • u) v0
  exact (continuousAt_const.add (hP.smul continuousAt_id)).sub (hQ.smul continuousAt_const)

theorem contAt_rot_comp {X : Type*} [TopologicalSpace X] (u y : Euc n) (g : X → Euc n) (x0 : X)
    (hg : ContinuousAt g x0) (h : 1 + ⟪u, g x0⟫ ≠ 0) :
    ContinuousAt (fun x => rotFun u (g x) y) x0 := by
  have hi : ContinuousAt (fun x => ⟪u, g x⟫) x0 := continuousAt_const.inner hg
  have hj : ContinuousAt (fun x => ⟪g x, y⟫) x0 := hg.inner continuousAt_const
  have hd : ContinuousAt (fun x => 1 + ⟪u, g x⟫) x0 := continuousAt_const.add hi
  have hP : ContinuousAt
      (fun x => ⟪u, y⟫ + (⟪u, g x⟫ * ⟪u, y⟫ - ⟪g x, y⟫) / (1 + ⟪u, g x⟫)) x0 :=
    continuousAt_const.add (((hi.mul continuousAt_const).sub hj).div hd h)
  have hQ : ContinuousAt
      (fun x => ⟪g x, y⟫ + (⟪u, y⟫ - ⟪u, g x⟫ * ⟪g x, y⟫) / (1 + ⟪u, g x⟫)) x0 :=
    hj.add ((continuousAt_const.sub (hi.mul hj)).div hd h)
  have hR := (continuousAt_const (y := y)).add (hP.smul hg) |>.sub (hQ.smul (continuousAt_const (y := u)))
  exact hR

/-- The rotation as a linear isometry equivalence. -/
noncomputable def rotE (u v : Euc n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hc : 1 + ⟪u, v⟫ ≠ 0) :
    Euc n ≃ₗᵢ[ℝ] Euc n :=
  LinearIsometry.toLinearIsometryEquiv ⟨rotL u v, fun x => rot_norm u v x hu hv hc⟩ rfl

theorem rotE_apply (u v : Euc n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hc : 1 + ⟪u, v⟫ ≠ 0)
    (x : Euc n) : rotE u v hu hv hc x = rotFun u v x := rfl

/-! ## Transport of hyperplane integrals -/

theorem map_normal (w0 w : UnitNormal n) (hc : 1 + ⟪(w0 : Euc n), (w : Euc n)⟫ ≠ 0) :
    (NormalSpace w0).map
      ((rotE (w0 : Euc n) (w : Euc n) w0.2 w.2 hc : Euc n ≃ₗᵢ[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) =
      NormalSpace w := by
  set R := rotE (w0 : Euc n) (w : Euc n) w0.2 w.2 hc with hR
  have hRw : R (w0 : Euc n) = w := by
    rw [hR, rotE_apply]
    exact rot_self _ _ w0.2 hc
  ext y
  rw [Submodule.mem_map, Submodule.mem_orthogonal_singleton_iff_inner_right]
  constructor
  · rintro ⟨x, hx, hxy⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx
    have hxy' : R x = y := hxy
    rw [← hxy', ← hRw, LinearIsometryEquiv.inner_map_map]
    exact hx
  · intro hy
    refine ⟨R.symm y, ?_, R.apply_symm_apply y⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← LinearIsometryEquiv.inner_map_map R,
      hRw, R.apply_symm_apply]
    exact hy

/-- Transport isometry from `w0ᗮ` to `wᗮ`. -/
noncomputable def transE (w0 w : UnitNormal n) (hc : 1 + ⟪(w0 : Euc n), (w : Euc n)⟫ ≠ 0) :
    NormalSpace w0 ≃ₗᵢ[ℝ] NormalSpace w :=
  ((rotE (w0 : Euc n) (w : Euc n) w0.2 w.2 hc).submoduleMap (NormalSpace w0)).trans
    (LinearIsometryEquiv.ofEq _ _ (map_normal w0 w hc))

theorem transE_coe (w0 w : UnitNormal n) (hc : 1 + ⟪(w0 : Euc n), (w : Euc n)⟫ ≠ 0)
    (y : NormalSpace w0) :
    ((transE w0 w hc y : NormalSpace w) : Euc n) = rotFun (w0 : Euc n) (w : Euc n) y := rfl

theorem integral_transport (w0 w : UnitNormal n) (hc : 1 + ⟪(w0 : Euc n), (w : Euc n)⟫ ≠ 0)
    (g : Euc n → ℝ) :
    ∫ x : NormalSpace w, g x = ∫ y : NormalSpace w0, g (rotFun (w0 : Euc n) (w : Euc n) y) := by
  have h := (transE w0 w hc).measurePreserving.integral_comp
    (transE w0 w hc).toHomeomorph.measurableEmbedding (fun x : NormalSpace w => g x)
  exact h.symm

theorem setIntegral_transport (w0 w : UnitNormal n)
    (hc : 1 + ⟪(w0 : Euc n), (w : Euc n)⟫ ≠ 0) (g : Euc n → ℝ) (r : ℝ) :
    ∫ x in closedBall (0 : NormalSpace w) r, g x =
      ∫ y in closedBall (0 : NormalSpace w0) r, g (rotFun (w0 : Euc n) (w : Euc n) y) := by
  have hpre : (transE w0 w hc) ⁻¹' closedBall (0 : NormalSpace w) r =
      closedBall (0 : NormalSpace w0) r := by
    ext y
    simp only [Set.mem_preimage, mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
  have h := (transE w0 w hc).measurePreserving.setIntegral_preimage_emb
    (transE w0 w hc).toHomeomorph.measurableEmbedding (fun x : NormalSpace w => g x)
    (closedBall 0 r)
  rw [hpre] at h
  exact h.symm

/-! ## Bounds -/

theorem far_zero (f : Euc n → ℝ) (R0 : ℝ) (hz : ∀ z : Euc n, R0 < ‖z‖ → f z = 0)
    (a y : Euc n) (hy : ‖a‖ + R0 < ‖y‖) : f (a + y) = 0 := by
  apply hz
  have h1 : ‖y‖ ≤ ‖a + y‖ + ‖a‖ := by simpa using norm_sub_le (a + y) a
  linarith

theorem norm_smul_unit (b : ℝ) (w : UnitNormal n) : ‖b • (w : Euc n)‖ = |b| := by
  rw [norm_smul, w.2, mul_one, Real.norm_eq_abs]

theorem ne_neg_self (w1 : UnitNormal n) : 1 + ⟪(w1 : Euc n), (w1 : Euc n)⟫ ≠ 0 := by
  rw [real_inner_self_eq_norm_sq, w1.2]
  norm_num

theorem slice_integrable (f : Euc n → ℝ) (hf : Continuous f) (M R0 : ℝ)
    (hM : ∀ z, ‖f z‖ ≤ M) (hz : ∀ z : Euc n, R0 < ‖z‖ → f z = 0) (w : UnitNormal n) (b : ℝ) :
    Integrable (fun x : NormalSpace w => f (slice w b x)) := by
  have hbd : Integrable ((closedBall (0 : NormalSpace w) (|b| + R0)).indicator (fun _ => M)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  refine hbd.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (hf.comp (continuous_const.add continuous_subtype_val)).aestronglyMeasurable
  · by_cases hx : x ∈ closedBall (0 : NormalSpace w) (|b| + R0)
    · rw [Set.indicator_of_mem hx]
      exact hM _
    · rw [Set.indicator_of_notMem hx]
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      have h0 : f (slice w b x) = 0 :=
        far_zero f R0 hz _ _ (by rw [norm_smul_unit]; exact hx)
      rw [h0, norm_zero]

/-! ## Part 1: joint continuity for compactly supported functions -/

theorem radon_cont (f : Euc n → ℝ) (hf : Continuous f) (M R0 : ℝ) (hM : ∀ z, ‖f z‖ ≤ M)
    (hz : ∀ z : Euc n, R0 < ‖z‖ → f z = 0) :
    Continuous (fun p : UnitNormal n × ℝ => radon f p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w1, b1⟩
  have hcf : Continuous (fun p : UnitNormal n × ℝ => 1 + ⟪(w1 : Euc n), (p.1 : Euc n)⟫) :=
    continuous_const.add (continuous_const.inner (continuous_subtype_val.comp continuous_fst))
  have hev1 : ∀ᶠ p : UnitNormal n × ℝ in 𝓝 (w1, b1),
      1 + ⟪(w1 : Euc n), (p.1 : Euc n)⟫ ≠ 0 :=
    hcf.continuousAt.eventually_ne (ne_neg_self w1)
  have hev2 : ∀ᶠ p : UnitNormal n × ℝ in 𝓝 (w1, b1), |p.2| < |b1| + 1 :=
    (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
      (by simp)
  have hrep : (fun p : UnitNormal n × ℝ => ∫ y : NormalSpace w1,
      f (p.2 • (p.1 : Euc n) + rotFun (w1 : Euc n) (p.1 : Euc n) y)) =ᶠ[𝓝 (w1, b1)]
      (fun p : UnitNormal n × ℝ => radon f p.1 p.2) :=
    hev1.mono fun p hp => (integral_transport w1 p.1 hp (fun z => f (p.2 • (p.1 : Euc n) + z))).symm
  refine ContinuousAt.congr ?_ hrep
  have hbd : Integrable ((closedBall (0 : NormalSpace w1) (|b1| + 1 + R0)).indicator (fun _ => M)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  refine continuousAt_of_dominated ?_ ?_ hbd ?_
  · exact Eventually.of_forall fun p =>
      (hf.comp (continuous_const.add ((continuous_rotFun _ _).comp continuous_subtype_val))
        ).aestronglyMeasurable
  · filter_upwards [hev1, hev2] with p hp1 hp2
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ closedBall (0 : NormalSpace w1) (|b1| + 1 + R0)
    · rw [Set.indicator_of_mem hy]
      exact hM _
    · rw [Set.indicator_of_notMem hy]
      rw [mem_closedBall, dist_zero_right, not_le] at hy
      have hrot : ‖rotFun (w1 : Euc n) (p.1 : Euc n) (y : Euc n)‖ = ‖y‖ :=
        rot_norm _ _ _ w1.2 p.1.2 hp1
      have h0 : f (p.2 • (p.1 : Euc n) + rotFun (w1 : Euc n) (p.1 : Euc n) y) = 0 :=
        far_zero f R0 hz _ _ (by rw [norm_smul_unit, hrot]; linarith)
      rw [h0, norm_zero]
  · refine Eventually.of_forall fun y => ?_
    have h1 : ContinuousAt (fun p : UnitNormal n × ℝ => (p.1 : Euc n)) (w1, b1) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    have h2 := contAt_rot_comp (w1 : Euc n) (y : Euc n) (fun p : UnitNormal n × ℝ => (p.1 : Euc n))
      (w1, b1) h1 (ne_neg_self w1)
    have h3 := (continuous_snd.continuousAt.smul h1).add h2
    have h4 := ContinuousAt.comp (g := f) hf.continuousAt h3
    exact h4

/-! ## Part 2: truncated integrals -/

theorem within_cont (f : Euc n → ℝ) (hf : Continuous f) (b : ℝ) (r : ℕ) :
    Continuous (fun w : UnitNormal n => radonWithin f w b r) := by
  rw [continuous_iff_continuousAt]
  intro w1
  have hcf : Continuous (fun w : UnitNormal n => 1 + ⟪(w1 : Euc n), (w : Euc n)⟫) :=
    continuous_const.add (continuous_const.inner continuous_subtype_val)
  have hev : ∀ᶠ w : UnitNormal n in 𝓝 w1, 1 + ⟪(w1 : Euc n), (w : Euc n)⟫ ≠ 0 :=
    hcf.continuousAt.eventually_ne (ne_neg_self w1)
  have hrep : (fun w : UnitNormal n => ∫ y in closedBall (0 : NormalSpace w1) (r : ℝ),
      f (b • (w : Euc n) + rotFun (w1 : Euc n) (w : Euc n) y)) =ᶠ[𝓝 w1]
      (fun w : UnitNormal n => radonWithin f w b r) :=
    hev.mono fun w hw =>
      (setIntegral_transport w1 w hw (fun z => f (b • (w : Euc n) + z)) (r : ℝ)).symm
  refine ContinuousAt.congr ?_ hrep
  obtain ⟨Mr, hMr⟩ := (isCompact_closedBall (0 : Euc n) (|b| + r)).exists_bound_of_continuousOn
    hf.continuousOn
  haveI : IsFiniteMeasure (volume.restrict (closedBall (0 : NormalSpace w1) (r : ℝ))) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  refine continuousAt_of_dominated (bound := fun _ => Mr) ?_ ?_ (integrable_const Mr) ?_
  · exact Eventually.of_forall fun w =>
      (hf.comp (continuous_const.add ((continuous_rotFun _ _).comp continuous_subtype_val))
        ).aestronglyMeasurable
  · filter_upwards [hev] with w hw
    rw [ae_restrict_iff' measurableSet_closedBall]
    refine Eventually.of_forall fun y hy => hMr _ ?_
    rw [mem_closedBall, dist_zero_right] at hy ⊢
    have hrot : ‖rotFun (w1 : Euc n) (w : Euc n) (y : Euc n)‖ = ‖y‖ :=
      rot_norm _ _ _ w1.2 w.2 hw
    have h3 := norm_add_le (b • (w : Euc n)) (rotFun (w1 : Euc n) (w : Euc n) (y : Euc n))
    rw [norm_smul_unit, hrot] at h3
    linarith
  · refine Eventually.of_forall fun y => ?_
    have h1 : ContinuousAt (fun w : UnitNormal n => (w : Euc n)) w1 :=
      continuous_subtype_val.continuousAt
    have h2 := contAt_rot_comp (w1 : Euc n) (y : Euc n) (fun w : UnitNormal n => (w : Euc n))
      w1 h1 (ne_neg_self w1)
    have h3 := ((continuousAt_const (y := b)).smul h1).add h2
    have h4 := ContinuousAt.comp (g := f) hf.continuousAt h3
    exact h4

theorem cont_of_tails (f : Euc n → ℝ) (hf : Continuous f) (b : ℝ)
    (ht : LocallyUniformTails f b) : Continuous (fun w : UnitNormal n => radon f w b) := by
  have hU : TendstoLocallyUniformly (fun (r : ℕ) (w : UnitNormal n) => radonWithin f w b r)
      (fun w => radon f w b) atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε w0
    obtain ⟨N, U, hU, hUN⟩ := ht w0 ε hε
    exact ⟨U, hU, eventually_atTop.2 ⟨N, fun r hr w hw => by
      rw [Real.dist_eq]
      exact hUN w hw r hr⟩⟩
  exact hU.continuous (Eventually.frequently (Eventually.of_forall fun r => within_cont f hf b r))

theorem tails_of_cont (f : Euc n → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 ≤ f x) (b : ℝ)
    (hint : ∀ w : UnitNormal n, Integrable (fun x => f (slice w b x)))
    (hc : Continuous (fun w : UnitNormal n => radon f w b)) : LocallyUniformTails f b := by
  let T : ℕ → UnitNormal n → ℝ := fun r w => radon f w b - radonWithin f w b r
  have hTc : ∀ r, Continuous (T r) := fun r => hc.sub (within_cont f hf b r)
  have hTanti : Antitone T := by
    intro r r' hrr' w
    show radon f w b - radonWithin f w b r' ≤ radon f w b - radonWithin f w b r
    have hle : radonWithin f w b r ≤ radonWithin f w b r' := by
      unfold radonWithin
      refine setIntegral_mono_set (hint w).integrableOn
        (Eventually.of_forall fun x => hpos _) (Eventually.of_forall fun x hx => ?_)
      exact closedBall_subset_closedBall (by exact_mod_cast hrr') hx
    linarith
  have hT0 : ∀ w, Tendsto (fun r => T r w) atTop (𝓝 0) := by
    intro w
    have hlim : Tendsto (fun r : ℕ => radonWithin f w b r) atTop (𝓝 (radon f w b)) := by
      have h := tendsto_setIntegral_of_monotone (μ := volume)
        (s := fun r : ℕ => closedBall (0 : NormalSpace w) (r : ℝ))
        (fun r => measurableSet_closedBall)
        (fun r r' hrr' => closedBall_subset_closedBall (by exact_mod_cast hrr'))
        (hint w).integrableOn
      simp only [iUnion_closedBall_nat, setIntegral_univ] at h
      exact h
    have h2 := (tendsto_const_nhds (x := radon f w b)).sub hlim
    simpa [T] using h2
  have hD := Antitone.tendstoLocallyUniformly_of_forall_tendsto hTc hTanti continuous_const hT0
  intro w0 ε hε
  obtain ⟨t, ht, hev⟩ := Metric.tendstoLocallyUniformly_iff.1 hD ε hε w0
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, t, ht, fun w hw r hr => ?_⟩
  have h := hN r hr w hw
  rw [Real.dist_eq] at h
  rw [abs_sub_comm]
  simpa [T] using h

theorem core :
    (∀ (n : ℕ) (f : Euc n → ℝ), Continuous f → HasCompactSupport f →
      (∀ (w : UnitNormal n) (b : ℝ), Integrable (fun x => f (slice w b x))) ∧
      Continuous (fun p : UnitNormal n × ℝ => radon f p.1 p.2)) ∧
    (∀ (n : ℕ) (f : Euc n → ℝ), Continuous f → (∀ x, 0 ≤ f x) → ∀ b : ℝ,
      (∀ w : UnitNormal n, Integrable (fun x => f (slice w b x))) →
      (Continuous (fun w : UnitNormal n => radon f w b) ↔ LocallyUniformTails f b)) := by
  refine ⟨fun n f hf hcs => ?_, fun n f hf hpos b hint =>
    ⟨tails_of_cont f hf hpos b hint, cont_of_tails f hf b⟩⟩
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hcs
  obtain ⟨R0, hR0⟩ := (show IsCompact (tsupport f) from hcs).isBounded.subset_closedBall
    (0 : Euc n)
  have hz : ∀ z : Euc n, R0 < ‖z‖ → f z = 0 := by
    intro z hzR
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h := hR0 hmem
    rw [mem_closedBall, dist_zero_right] at h
    linarith
  exact ⟨fun w b => slice_integrable f hf M R0 hM hz w b, radon_cont f hf M R0 hM hz⟩

end OMA.mo_422540_proof

theorem OMA.solution : type_of% @OMA.S_mo_422540.main :=
  OMA.mo_422540_proof.core
