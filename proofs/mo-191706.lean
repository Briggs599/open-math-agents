import OMAStatements.S_mo_191706
import Mathlib

namespace OMA.Cyl
open Set Filter MeasureTheory Topology OMA.S_mo_191706
open scoped Convolution

/-! ### the mollifier -/

theorem bump_eq : bump = expNegInvGlue := by
  funext t
  unfold bump expNegInvGlue
  by_cases h : 0 < t
  · rw [if_pos h, if_neg (not_le.2 h), neg_div, one_div]
  · rw [if_neg h, if_pos (not_lt.1 h)]

theorem k0_smooth : ContDiff ℝ smooth kernel0 := by
  have h : ContDiff ℝ smooth bump := by
    rw [bump_eq]
    exact expNegInvGlue.contDiff
  exact (h.comp (contDiff_id.sub contDiff_const)).mul (h.comp (contDiff_const.sub contDiff_id))

theorem k0_nonneg (t : ℝ) : 0 ≤ kernel0 t := by
  unfold kernel0
  rw [bump_eq]
  exact mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem k0_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : kernel0 t = 0 := by
  unfold kernel0
  rw [bump_eq]
  rcases h with h | h
  · rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]
  · rw [expNegInvGlue.zero_of_nonpos (x := 3 / 4 - t) (by linarith), mul_zero]

theorem cs_of {f : ℝ → ℝ} {a b : ℝ} (h : ∀ t, t ≤ a ∨ b ≤ t → f t = 0) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun t ht => h t ?_
  by_contra hc
  push_neg at hc
  exact ht ⟨hc.1.le, hc.2.le⟩

theorem k0_int : 0 < ∫ s, kernel0 s := by
  refine k0_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (cs_of fun t => k0_zero) k0_nonneg (x := 1 / 2) ?_
  unfold kernel0
  rw [bump_eq]
  exact (mul_pos (expNegInvGlue.pos_of_pos (by norm_num))
    (expNegInvGlue.pos_of_pos (by norm_num))).ne'

theorem k_smooth : ContDiff ℝ smooth kernel := k0_smooth.div_const _

theorem k_int : ∫ t, kernel t = 1 := by
  unfold kernel
  rw [integral_div]
  exact div_self k0_int.ne'

theorem W_one : 1 ≤ width := by
  unfold width
  have h1 : 0 ≤ ∫ t, |deriv kernel t| := integral_nonneg fun _ => abs_nonneg _
  have h2 : 0 ≤ ∫ t, |deriv (deriv kernel) t| := integral_nonneg fun _ => abs_nonneg _
  linarith

theorem W_pos : 0 < width := one_pos.trans_le W_one

/-- The rescaled mollifier. -/
noncomputable def kap (t : ℝ) : ℝ := kernel (t / width) / width

theorem kap_smooth : ContDiff ℝ smooth kap :=
  (k_smooth.comp (contDiff_id.div_const width)).div_const width

theorem kap_nonneg (t : ℝ) : 0 ≤ kap t :=
  div_nonneg (div_nonneg (k0_nonneg _) k0_int.le) W_pos.le

theorem kap_zero {t : ℝ} (h : t ≤ width / 4 ∨ width ≤ t) : kap t = 0 := by
  have h2 : kernel0 (t / width) = 0 := k0_zero (by
    rcases h with h | h
    · left
      rw [div_le_iff₀ W_pos]
      linarith
    · right
      rw [le_div_iff₀ W_pos]
      linarith [W_pos])
  unfold kap kernel
  rw [h2, zero_div, zero_div]

theorem kap_cs : HasCompactSupport kap := cs_of fun t => kap_zero

theorem int_scale (g : ℝ → ℝ) : ∫ t, g (t / width) / width = ∫ t, g t := by
  rw [integral_div, Measure.integral_comp_div g width, abs_of_pos W_pos, smul_eq_mul,
    mul_div_cancel_left₀ _ W_pos.ne']

theorem kap_int : ∫ t, kap t = 1 := (int_scale kernel).trans k_int

theorem deriv_scale {g : ℝ → ℝ} (hg : ContDiff ℝ smooth g) (t : ℝ) :
    deriv (fun t => g (t / width) / width) t = deriv g (t / width) / width / width := by
  have h1 : HasDerivAt (fun t : ℝ => t / width) (1 / width) t := (hasDerivAt_id t).div_const width
  have h2 := ((hg.differentiable (by simp)) (t / width)).hasDerivAt
  have h3 := (h2.comp t h1).div_const width
  rw [show deriv g (t / width) / width / width = deriv g (t / width) * (1 / width) / width by ring]
  exact h3.deriv

theorem smooth_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ smooth g) : ContDiff ℝ smooth (deriv g) :=
  (contDiff_infty_iff_deriv.1 hg).2

theorem kap_d1 : ∫ t, |deriv kap t| ≤ 1 / 100 := by
  have h : ∀ t, |deriv kap t| = |deriv kernel (t / width)| / width / width := fun t => by
    rw [show deriv kap t = _ from deriv_scale k_smooth t, abs_div, abs_div, abs_of_pos W_pos]
  simp only [h]
  rw [integral_div, int_scale fun t => |deriv kernel t|, div_le_iff₀ W_pos]
  have h2 : 0 ≤ ∫ t, |deriv (deriv kernel) t| := integral_nonneg fun _ => abs_nonneg _
  unfold width
  linarith

theorem kap_d2 : ∫ t, |deriv (deriv kap) t| ≤ 1 / 100 := by
  have h0 : deriv kap = fun t => deriv kernel (t / width) / width / width :=
    funext fun t => deriv_scale k_smooth t
  have h : ∀ t, |deriv (deriv kap) t| =
      |deriv (deriv kernel) (t / width)| / width / (width * width) := fun t => by
    have h3 := (deriv_scale (smooth_deriv k_smooth) t)
    have h4 : HasDerivAt (fun t => deriv kernel (t / width) / width)
        (deriv (deriv kernel) (t / width) / width / width) t := by
      rw [← h3]
      exact (((smooth_deriv k_smooth).comp (contDiff_id.div_const width)).div_const
        width).differentiable (by simp) t |>.hasDerivAt
    rw [h0, (h4.div_const width).deriv, abs_div, abs_div, abs_div, abs_of_pos W_pos]
    ring
  simp only [h]
  rw [integral_div, int_scale fun t => |deriv (deriv kernel) t|,
    div_le_iff₀ (mul_pos W_pos W_pos)]
  have h1 : 0 ≤ ∫ t, |deriv kernel t| := integral_nonneg fun _ => abs_nonneg _
  have h2 : 0 ≤ ∫ t, |deriv (deriv kernel) t| := integral_nonneg fun _ => abs_nonneg _
  have h3 : 100 * (∫ t, |deriv (deriv kernel) t|) ≤ width := by
    unfold width
    linarith
  have h5 : width * 1 ≤ width * width := mul_le_mul_of_nonneg_left W_one W_pos.le
  linarith

/-! ### convolution against a bounded function -/

section conv
variable {κ : ℝ → ℝ} (hκ : ContDiff ℝ smooth κ) (hc : HasCompactSupport κ) {f : ℝ → ℝ}
  (hf : LocallyIntegrable f) (hb : ∀ s, |f s| ≤ 1)
include hκ hc hf

theorem conv_smooth : ContDiff ℝ smooth (fun r => ∫ t, κ t * f (r - t)) :=
  hc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) (n := ⊤) hκ hf

theorem conv_deriv (r : ℝ) :
    HasDerivAt (fun r => ∫ t, κ t * f (r - t)) (∫ t, deriv κ t * f (r - t)) r :=
  hc.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    (hκ.of_le (by simp)) hf r

include hb
theorem conv_int (r : ℝ) : Integrable (fun t => κ t * f (r - t)) := by
  have h1 : Integrable κ := hκ.continuous.integrable_of_hasCompactSupport hc
  have h2 : AEStronglyMeasurable (fun t => f (r - t)) volume :=
    hf.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_sub_left volume r)
  refine h1.abs.mono' (h1.aestronglyMeasurable.mul h2) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb _)

omit hf in
theorem conv_bound (r : ℝ) : |∫ t, κ t * f (r - t)| ≤ ∫ t, |κ t| := by
  have h1 : Integrable κ := hκ.continuous.integrable_of_hasCompactSupport hc
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le h1.abs (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb _)
end conv

/-! ### the profile `b` -/

/-- The facts about the scale used for the geometry. -/
structure Bf (b : ℝ → ℝ) : Prop where
  sm : ContDiff ℝ smooth b
  pos : ∀ r, 0 < b r
  le : ∀ r, b r ≤ 1
  d1 : ∀ r, |deriv b r| ≤ 1 / 100
  d2 : ∀ r, |deriv (deriv b) r| ≤ 1 / 100
  int : Integrable b

section scale
variable {H : ℝ → ℝ} (hm : MonotoneOn H (Ici 0)) (h1 : ∀ r ≥ 0, 1 ≤ H r)

/-- The reciprocal of `H`, extended to the left by a constant. -/
noncomputable def hh (H : ℝ → ℝ) (s : ℝ) : ℝ := (H (max s 0))⁻¹

noncomputable def BB (H : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t, kap t * hh H (r - t)

include h1
theorem hh_pos (s : ℝ) : 0 < hh H s :=
  inv_pos.2 (one_pos.trans_le (h1 _ (le_max_right _ _)))

theorem hh_le (s : ℝ) : hh H s ≤ 1 := inv_le_one_of_one_le₀ (h1 _ (le_max_right _ _))

theorem hh_abs (s : ℝ) : |hh H s| ≤ 1 := by
  rw [abs_of_pos (hh_pos h1 s)]
  exact hh_le h1 s

include hm
theorem hh_anti : Antitone (hh H) := fun s t hst =>
  inv_anti₀ (one_pos.trans_le (h1 _ (le_max_right _ _)))
    (hm (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _)) (max_le_max_right 0 hst))

theorem BB_ge (r : ℝ) : hh H r ≤ BB H r := by
  have h2 : ∫ t, kap t * hh H r = hh H r := by rw [integral_mul_const, kap_int, one_mul]
  rw [← h2]
  refine integral_mono ((kap_smooth.continuous.integrable_of_hasCompactSupport kap_cs).mul_const _)
    (conv_int kap_smooth kap_cs (hh_anti hm h1).locallyIntegrable (hh_abs h1) r) fun t => ?_
  by_cases ht : t ≤ width / 4
  · show kap t * _ ≤ kap t * _
    rw [kap_zero (Or.inl ht), zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hh_anti hm h1 (by linarith [W_pos])) (kap_nonneg t)

theorem BB_le (r : ℝ) : BB H r ≤ hh H (r - width) := by
  have h2 : ∫ t, kap t * hh H (r - width) = hh H (r - width) := by
    rw [integral_mul_const, kap_int, one_mul]
  rw [← h2]
  refine integral_mono (conv_int kap_smooth kap_cs (hh_anti hm h1).locallyIntegrable (hh_abs h1) r)
    ((kap_smooth.continuous.integrable_of_hasCompactSupport kap_cs).mul_const _) fun t => ?_
  by_cases ht : width ≤ t
  · show kap t * _ ≤ kap t * _
    rw [kap_zero (Or.inr ht), zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hh_anti hm h1 (by linarith)) (kap_nonneg t)

omit hm h1 in
theorem BB_const {r : ℝ} (hr : r < width / 4) : BB H r = hh H 0 := by
  have h2 : ∀ t, kap t * hh H (r - t) = kap t * hh H 0 := fun t => by
    by_cases ht : t ≤ width / 4
    · rw [kap_zero (Or.inl ht), zero_mul, zero_mul]
    · unfold hh
      rw [max_eq_right (by linarith), max_self]
  unfold BB
  simp only [h2]
  rw [integral_mul_const, kap_int, one_mul]

omit hm h1 in
theorem scale_eq (r : ℝ) : scale H r = BB H |r| := by
  unfold scale BB hh kap
  simp only [div_eq_mul_inv]

omit hm h1 in
theorem scale_eq' : scale H = fun r => BB H r + BB H (-r) - hh H 0 := by
  funext r
  rw [scale_eq]
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, BB_const (r := -r) (by linarith [W_pos]), add_sub_cancel_right]
  · rw [abs_of_nonpos h, BB_const (r := r) (by linarith [W_pos]), add_sub_cancel_left]

theorem scale_facts (hi : IntegrableOn (fun r => (H r)⁻¹) (Ici 0)) :
    Bf (scale H) ∧ ∀ r, (H |r|)⁻¹ ≤ scale H r := by
  have hl := (hh_anti hm h1).locallyIntegrable (μ := volume)
  have ha := hh_abs h1
  have k1 := smooth_deriv kap_smooth
  have c1 := kap_cs.deriv
  let B1 : ℝ → ℝ := fun r => ∫ t, deriv kap t * hh H (r - t)
  let B2 : ℝ → ℝ := fun r => ∫ t, deriv (deriv kap) t * hh H (r - t)
  have D0 : ∀ r, HasDerivAt (BB H) (B1 r) r := conv_deriv kap_smooth kap_cs hl
  have D1 : ∀ r, HasDerivAt B1 (B2 r) r := conv_deriv k1 c1 hl
  have Z1 : ∀ r, r < width / 4 → B1 r = 0 := fun r hr => by
    refine (D0 r).unique ((hasDerivAt_const r (hh H 0)).congr_of_eventuallyEq ?_)
    filter_upwards [Iio_mem_nhds hr] with s hs
    exact BB_const hs
  have Z2 : ∀ r, r < width / 4 → B2 r = 0 := fun r hr => by
    refine (D1 r).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Iio_mem_nhds hr] with s hs
    exact Z1 s hs
  have W4 : 0 < width / 4 := by linarith [W_pos]
  have E1 : ∀ r, HasDerivAt (scale H) (B1 r - B1 (-r)) r := fun r => by
    rw [scale_eq']
    have h2 := (D0 (-r)).comp r (hasDerivAt_neg r)
    refine (((D0 r).add h2).sub_const (hh H 0)).congr_deriv ?_
    ring
  have E2 : ∀ r, HasDerivAt (deriv (scale H)) (B2 r + B2 (-r)) r := fun r => by
    rw [show deriv (scale H) = fun r => B1 r - B1 (-r) from funext fun r => (E1 r).deriv]
    have h2 := (D1 (-r)).comp r (hasDerivAt_neg r)
    refine ((D1 r).sub h2).congr_deriv ?_
    ring
  have b1 : ∀ r, |B1 r| ≤ 1 / 100 := fun r => (conv_bound k1 c1 ha r).trans kap_d1
  have b2 : ∀ r, |B2 r| ≤ 1 / 100 := fun r =>
    (conv_bound (smooth_deriv k1) c1.deriv ha r).trans kap_d2
  have ge : ∀ r, hh H |r| ≤ scale H r := fun r => by
    rw [scale_eq]
    exact BB_ge hm h1 _
  refine ⟨⟨?_, fun r => (hh_pos h1 _).trans_le (ge r), fun r => ?_, fun r => ?_, fun r => ?_, ?_⟩,
    fun r => ?_⟩
  · rw [scale_eq']
    have h2 : ContDiff ℝ smooth (BB H) := conv_smooth kap_smooth kap_cs hl
    exact (h2.add (h2.comp contDiff_neg)).sub contDiff_const
  · rw [scale_eq]
    exact (BB_le hm h1 _).trans (hh_le h1 _)
  · rw [(E1 r).deriv]
    rcases le_total 0 r with h | h
    · rw [Z1 (-r) (by linarith), sub_zero]
      exact b1 r
    · rw [Z1 r (by linarith), zero_sub, abs_neg]
      exact b1 _
  · rw [(E2 r).deriv]
    rcases le_total 0 r with h | h
    · rw [Z2 (-r) (by linarith), add_zero]
      exact b2 r
    · rw [Z2 r (by linarith), zero_add]
      exact b2 _
  · -- integrability
    have i1 : IntegrableOn (hh H) (Ici (-width)) := by
      have u : Ici (-width) = Icc (-width) 0 ∪ Ici 0 := by
        rw [Icc_union_Ici_eq_Ici (by linarith [W_pos])]
      rw [u]
      refine (hl.integrableOn_isCompact isCompact_Icc).union (hi.congr_fun (fun s hs => ?_)
        measurableSet_Ici)
      show (H s)⁻¹ = (H (max s 0))⁻¹
      rw [max_eq_left hs]
    have i2 : Integrable (fun r => (Ici (-width)).indicator (hh H) (r - width)) :=
      ((integrable_indicator_iff measurableSet_Ici).2 i1).comp_sub_right width
    have i3 := i2.add i2.comp_neg
    have h2 : Continuous (scale H) := continuous_iff_continuousAt.2 fun r => (E1 r).continuousAt
    refine i3.mono' h2.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    have nn : ∀ s, 0 ≤ (Ici (-width)).indicator (hh H) s := fun s =>
      indicator_nonneg (fun s _ => (hh_pos h1 s).le) s
    have key : ∀ s, 0 ≤ s → BB H s ≤ (Ici (-width)).indicator (hh H) (s - width) := fun s hs => by
      rw [indicator_of_mem (show s - width ∈ Ici (-width) from by
        rw [mem_Ici]
        linarith)]
      exact BB_le hm h1 s
    rw [Real.norm_of_nonneg ((hh_pos h1 _).le.trans (ge r)), scale_eq]
    show _ ≤ (Ici (-width)).indicator (hh H) (r - width) +
      (Ici (-width)).indicator (hh H) (-r - width)
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]
      linarith [key r h, nn (-r - width)]
    · rw [abs_of_nonpos h]
      linarith [key (-r) (by linarith), nn (r - width)]
  · refine le_trans (le_of_eq ?_) (ge r)
    unfold hh
    rw [max_eq_left (abs_nonneg r)]

end scale

/-! ### the profile `a` and the surface -/

theorem prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) :
    HasDerivAt (fun r => ∫ t in (0 : ℝ)..r, f t) (f r) r :=
  (hf.integral_hasStrictDerivAt 0 r).hasDerivAt

theorem prim_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ smooth f) :
    ContDiff ℝ smooth (fun r => ∫ t in (0 : ℝ)..r, f t) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun r => (prim_deriv hf.continuous r).differentiableAt, ?_⟩
  rw [show deriv (fun r => ∫ t in (0 : ℝ)..r, f t) = f from
    funext fun r => (prim_deriv hf.continuous r).deriv]
  exact hf

theorem dd {f : ℝ → ℝ} (hf : ContDiff ℝ smooth f) (r : ℝ) : HasDerivAt f (deriv f r) r :=
  (hf.differentiable (by simp) r).hasDerivAt

section geo
variable {b : ℝ → ℝ} (hb : Bf b)
include hb

theorem inv_smooth : ContDiff ℝ smooth (fun r => (b r)⁻¹) := hb.sm.inv fun r => (hb.pos r).ne'

theorem ph_smooth : ContDiff ℝ smooth (phase b) := prim_smooth (inv_smooth hb)

theorem ph_deriv (r : ℝ) : HasDerivAt (phase b) (b r)⁻¹ r := prim_deriv (inv_smooth hb).continuous r

theorem a_smooth : ContDiff ℝ smooth (radius b) :=
  hb.sm.mul (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (ph_smooth hb))))

theorem a_d1 (r : ℝ) : deriv (radius b) r =
    deriv b r * (2 + 1 / 4 * Real.sin (phase b r)) + 1 / 4 * Real.cos (phase b r) := by
  have h := (dd hb.sm r).mul (((ph_deriv hb r).sin.const_mul (1 / 4)).const_add 2)
  rw [show deriv (radius b) r = _ from h.deriv]
  have := (hb.pos r).ne'
  field_simp

theorem a_d2 (r : ℝ) : deriv (deriv (radius b)) r =
    deriv (deriv b) r * (2 + 1 / 4 * Real.sin (phase b r)) +
      (deriv b r * Real.cos (phase b r) - Real.sin (phase b r)) * (1 / 4 * (b r)⁻¹) := by
  have h := ((dd (smooth_deriv hb.sm) r).mul
    (((ph_deriv hb r).sin.const_mul (1 / 4)).const_add 2)).add ((ph_deriv hb r).cos.const_mul (1 / 4))
  have h2 : deriv (fun r => deriv b r * (2 + 1 / 4 * Real.sin (phase b r)) +
    1 / 4 * Real.cos (phase b r)) r = _ := h.deriv
  rw [show deriv (radius b) = _ from funext (a_d1 hb), h2]
  ring

omit hb in
theorem s_bd (x : ℝ) : |2 + 1 / 4 * Real.sin x| ≤ 9 / 4 :=
  abs_le.2 ⟨by linarith [Real.neg_one_le_sin x], by linarith [Real.sin_le_one x]⟩

theorem a_ge (r : ℝ) : 7 / 4 * b r ≤ radius b r := by
  unfold radius
  have := mul_le_mul_of_nonneg_left (show (7 : ℝ) / 4 ≤ 2 + 1 / 4 * Real.sin (phase b r) by
    linarith [Real.neg_one_le_sin (phase b r)]) (hb.pos r).le
  linarith

theorem a_le (r : ℝ) : radius b r ≤ 9 / 4 * b r := by
  unfold radius
  have := mul_le_mul_of_nonneg_left (abs_le.1 (s_bd (phase b r))).2 (hb.pos r).le
  linarith

theorem a_pos (r : ℝ) : 0 < radius b r := by linarith [a_ge hb r, hb.pos r]

theorem a_d1_lt (r : ℝ) : |deriv (radius b) r| < 1 / 2 := by
  rw [a_d1 hb]
  have h1 : |deriv b r * (2 + 1 / 4 * Real.sin (phase b r))| ≤ 1 / 100 * (9 / 4) := by
    rw [abs_mul]
    exact mul_le_mul (hb.d1 r) (s_bd _) (abs_nonneg _) (by norm_num)
  have h2 : |1 / 4 * Real.cos (phase b r)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith [Real.abs_cos_le_one (phase b r)]
  linarith [abs_add_le (deriv b r * (2 + 1 / 4 * Real.sin (phase b r))) (1 / 4 * Real.cos (phase b r))]

theorem a_d2_le (r : ℝ) : |deriv (deriv (radius b)) r| ≤ (b r)⁻¹ := by
  have hi : 1 ≤ (b r)⁻¹ := (one_le_inv₀ (hb.pos r)).2 (hb.le r)
  rw [a_d2 hb]
  have h1 : |deriv (deriv b) r * (2 + 1 / 4 * Real.sin (phase b r))| ≤ 1 / 100 * (9 / 4) := by
    rw [abs_mul]
    exact mul_le_mul (hb.d2 r) (s_bd _) (abs_nonneg _) (by norm_num)
  have h3 : |deriv b r * Real.cos (phase b r) - Real.sin (phase b r)| ≤ 1 / 100 * 1 + 1 := by
    refine (abs_sub _ _).trans (add_le_add ?_ (Real.abs_sin_le_one _))
    rw [abs_mul]
    exact mul_le_mul (hb.d1 r) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
  have h2 : |(deriv b r * Real.cos (phase b r) - Real.sin (phase b r)) * (1 / 4 * (b r)⁻¹)| ≤
      (1 / 100 * 1 + 1) * (1 / 4 * (b r)⁻¹) := by
    rw [abs_mul, abs_of_pos (show 0 < 1 / 4 * (b r)⁻¹ by linarith)]
    exact mul_le_mul_of_nonneg_right h3 (by linarith)
  refine (abs_add_le _ _).trans ?_
  linarith

theorem a_int : Integrable (radius b) :=
  (hb.int.const_mul (9 / 4)).mono' (a_smooth hb).continuous.aestronglyMeasurable
    (ae_of_all _ fun r => by
      rw [Real.norm_of_nonneg (a_pos hb r).le]
      exact a_le hb r)

theorem sq_lt (r : ℝ) : 3 / 4 ≤ 1 - (deriv (radius b) r) ^ 2 := by
  have h := abs_lt.1 (a_d1_lt hb r)
  nlinarith

theorem sr_smooth : ContDiff ℝ smooth (fun t => Real.sqrt (1 - (deriv (radius b) t) ^ 2)) :=
  (contDiff_const.sub ((smooth_deriv (a_smooth hb)).pow 2)).sqrt fun r => by
    have := sq_lt hb r
    linarith

theorem he_smooth : ContDiff ℝ smooth (height (radius b)) := prim_smooth (sr_smooth hb)

theorem he_deriv (r : ℝ) : HasDerivAt (height (radius b))
    (Real.sqrt (1 - (deriv (radius b) r) ^ 2)) r := prim_deriv (sr_smooth hb).continuous r

theorem he_ge (r : ℝ) : 1 / 2 ≤ Real.sqrt (1 - (deriv (radius b) r) ^ 2) :=
  Real.le_sqrt_of_sq_le (by linarith [sq_lt hb r])

theorem unit_speed (r : ℝ) : (deriv (radius b) r) ^ 2 + (deriv (height (radius b)) r) ^ 2 = 1 := by
  rw [(he_deriv hb r).deriv, Real.sq_sqrt (by linarith [sq_lt hb r])]
  ring

theorem he_homeo : ∃ e : ℝ ≃ₜ ℝ, ∀ r, e r = height (radius b) r := by
  have hs : StrictMono (height (radius b)) := strictMono_of_deriv_pos fun r => by
    rw [(he_deriv hb r).deriv]
    linarith [he_ge hb r]
  have hd : ∀ r, HasDerivAt (fun r => height (radius b) r - 1 / 2 * r)
      (Real.sqrt (1 - (deriv (radius b) r) ^ 2) - 1 / 2 * 1) r := fun r =>
    (he_deriv hb r).sub ((hasDerivAt_id r).const_mul (1 / 2))
  have hm : Monotone (fun r => height (radius b) r - 1 / 2 * r) :=
    monotone_of_deriv_nonneg (fun r => (hd r).differentiableAt) fun r => by
      rw [(hd r).deriv]
      linarith [he_ge hb r]
  have h0 : height (radius b) 0 = 0 := intervalIntegral.integral_same
  have hsur : Function.Surjective (height (radius b)) := by
    refine (he_smooth hb).continuous.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [eventually_ge_atTop 0] with r hr
      have h := hm hr
      simp only [h0] at h
      show 1 / 2 * r ≤ _
      linarith
    · refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [eventually_le_atBot 0] with r hr
      have h := hm hr
      simp only [h0] at h
      show _ ≤ 1 / 2 * r
      linarith
  exact ⟨(hs.orderIsoOfSurjective _ hsur).toHomeomorph, fun r => rfl⟩

theorem surf_emb : IsClosedEmbedding (surface (radius b)) := by
  obtain ⟨e, he⟩ := he_homeo hb
  have ca := (a_smooth hb).continuous
  have ce : Continuous fun p : ℝ × ℝ × ℝ => e.symm p.2.2 :=
    e.symm.continuous.comp (continuous_snd.comp continuous_snd)
  have cd : Continuous fun p : ℝ × ℝ × ℝ => (radius b (e.symm p.2.2))⁻¹ :=
    (ca.comp ce).inv₀ fun p => (a_pos hb _).ne'
  let L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (e.symm p.2.2, p.1 * (radius b (e.symm p.2.2))⁻¹, p.2.1 * (radius b (e.symm p.2.2))⁻¹)
  let T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (radius b q.1 * q.2.1, radius b q.1 * q.2.2, e q.1)
  have hL : Continuous L :=
    ce.prodMk ((continuous_fst.mul cd).prodMk ((continuous_fst.comp continuous_snd).mul cd))
  have cT : Continuous fun q : ℝ × ℝ × ℝ => radius b q.1 := ca.comp continuous_fst
  have hT : Continuous T := (cT.mul (continuous_fst.comp continuous_snd)).prodMk
    ((cT.mul (continuous_snd.comp continuous_snd)).prodMk (e.continuous.comp continuous_fst))
  have hLT : Function.LeftInverse L T := fun q => by
    have hne := (a_pos hb q.1).ne'
    show (e.symm (e q.1), radius b q.1 * q.2.1 * (radius b (e.symm (e q.1)))⁻¹,
      radius b q.1 * q.2.2 * (radius b (e.symm (e q.1)))⁻¹) = q
    rw [e.symm_apply_apply, mul_comm (radius b q.1), mul_comm (radius b q.1),
      mul_inv_cancel_right₀ hne, mul_inv_cancel_right₀ hne]
  have c1 : IsClosed {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h2 := (hLT.isClosedEmbedding hL hT).comp
    ((Topology.IsClosedEmbedding.id (X := ℝ)).prodMap c1.isClosedEmbedding_subtypeVal)
  have h3 : surface (radius b) = T ∘ Prod.map id Subtype.val := funext fun q => by
    show (_, _, height (radius b) q.1) = (_, _, e q.1)
    rw [he]
    rfl
  rw [h3]
  exact h2

end geo

/-! ### the key one-dimensional estimate -/

theorem ci {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ} (h : ∀ r, R < |r| → f r = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (cs_of (a := -(R + 1)) (b := R + 1) fun t ht => h t (by
    rcases ht with ht | ht
    · exact lt_abs.2 (Or.inr (by linarith))
    · exact lt_abs.2 (Or.inl (by linarith))))

theorem lc {f f' : ℝ → ℝ} (hd : ∀ r, HasDerivAt f (f' r) r) {R c : ℝ} (h : ∀ r, R < |r| → f r = c)
    (r : ℝ) (hr : R < |r|) : f' r = 0 := by
  refine (hd r).unique ((hasDerivAt_const r c).congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with s hs
  exact h s hs

section geo2
variable {b : ℝ → ℝ} (hb : Bf b)
include hb

theorem da_cont : Continuous (deriv (radius b)) := (smooth_deriv (a_smooth hb)).continuous

theorem KE {g g' : ℝ → ℝ} (hd : ∀ r, HasDerivAt g (g' r) r) (hc : Continuous g') {R : ℝ}
    (hR : 0 ≤ R) (hz : ∀ r, R < |r| → g r = 0) :
    ∫ r, |g r| ≤ 10 * ∫ r, (|deriv (radius b) r| * |g r| + radius b r * |g' r|) := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun r => (hd r).continuousAt
  have hz' := lc hd hz
  have ca := (a_smooth hb).continuous
  have cp := (ph_smooth hb).continuous
  have cb := hb.sm.continuous
  have cdb := (smooth_deriv hb.sm).continuous
  have iJ : Integrable (fun r => |deriv (radius b) r| * |g r| + radius b r * |g' r|) :=
    ci (((da_cont hb).abs.mul cg.abs).add (ca.mul hc.abs)) fun r hr => by
      rw [hz r hr, hz' r hr, abs_zero, mul_zero, mul_zero, add_zero]
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ r, (|deriv (radius b) r| * |g r| + radius b r * |g' r|) := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by
    rw [hJ]
    exact integral_nonneg fun r => add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (a_pos hb r).le (abs_nonneg _))
  rw [← hJ]
  have key : ∀ δ : ℝ, 0 < δ → 83 / 100 * ∫ r, |g r| ≤ 8 * J + δ * (2 * R) := by
    intro δ hδ
    have rp : ∀ r, 0 < g r ^ 2 + δ ^ 2 := fun r => by positivity
    let G : ℝ → ℝ := fun r => Real.sqrt (g r ^ 2 + δ ^ 2) - δ
    let G' : ℝ → ℝ := fun r => (2 * g r * g' r) / (2 * Real.sqrt (g r ^ 2 + δ ^ 2))
    have hG : ∀ r, HasDerivAt G (G' r) r := fun r => by
      have h := ((((hd r).pow 2).add_const (δ ^ 2)).sqrt (rp r).ne').sub_const δ
      refine h.congr_deriv ?_
      show _ = (2 * g r * g' r) / (2 * Real.sqrt (g r ^ 2 + δ ^ 2))
      norm_num
    have sq1 : ∀ r, |g r| ≤ Real.sqrt (g r ^ 2 + δ ^ 2) := fun r =>
      Real.abs_le_sqrt (by nlinarith [sq_nonneg δ])
    have sq2 : ∀ r, Real.sqrt (g r ^ 2 + δ ^ 2) ≤ |g r| + δ := fun r =>
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs (g r), abs_nonneg (g r)]⟩
    have sq3 : ∀ r, δ ≤ Real.sqrt (g r ^ 2 + δ ^ 2) := fun r =>
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (g r)])
    have G0 : ∀ r, 0 ≤ G r := fun r => sub_nonneg.2 (sq3 r)
    have G1 : ∀ r, G r ≤ |g r| := fun r => by
      have := sq2 r
      show Real.sqrt (g r ^ 2 + δ ^ 2) - δ ≤ _
      linarith
    have G2 : ∀ r, |G' r| ≤ |g' r| := fun r => by
      have h0 : 0 < Real.sqrt (g r ^ 2 + δ ^ 2) := hδ.trans_le (sq3 r)
      show |(2 * g r * g' r) / (2 * Real.sqrt (g r ^ 2 + δ ^ 2))| ≤ _
      rw [abs_div, abs_of_pos (show 0 < 2 * Real.sqrt (g r ^ 2 + δ ^ 2) by linarith),
        div_le_iff₀ (by linarith), abs_mul, abs_mul, abs_two]
      nlinarith [mul_le_mul_of_nonneg_right (sq1 r) (abs_nonneg (g' r))]
    have Gz : ∀ r, R < |r| → G r = 0 := fun r hr => by
      show Real.sqrt (g r ^ 2 + δ ^ 2) - δ = 0
      rw [hz r hr, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hδ.le, sub_self]
    have Gz' := lc hG Gz
    have cG : Continuous G := continuous_iff_continuousAt.2 fun r => (hG r).continuousAt
    have cG' : Continuous G' := ((continuous_const.mul cg).mul hc).div
      (continuous_const.mul ((cg.pow 2).add continuous_const).sqrt) fun r => by
        have := hδ.trans_le (sq3 r)
        positivity
    let β : ℝ → ℝ := fun r => b r * (Real.cos (phase b r) * Real.sin (phase b r))
    let β' : ℝ → ℝ := fun r => deriv b r * (Real.cos (phase b r) * Real.sin (phase b r)) +
      (Real.cos (phase b r) ^ 2 - Real.sin (phase b r) ^ 2)
    have hβ : ∀ r, HasDerivAt β (β' r) r := fun r => by
      have h := (dd hb.sm r).mul ((ph_deriv hb r).cos.mul (ph_deriv hb r).sin)
      refine h.congr_deriv ?_
      show _ = deriv b r * (Real.cos (phase b r) * Real.sin (phase b r)) +
        (Real.cos (phase b r) ^ 2 - Real.sin (phase b r) ^ 2)
      have := (hb.pos r).ne'
      simp only [Pi.mul_apply]
      field_simp
      ring
    have cβ : Continuous β := cb.mul ((Real.continuous_cos.comp cp).mul (Real.continuous_sin.comp cp))
    have cβ' : Continuous β' :=
      (cdb.mul ((Real.continuous_cos.comp cp).mul (Real.continuous_sin.comp cp))).add
        (((Real.continuous_cos.comp cp).pow 2).sub ((Real.continuous_sin.comp cp).pow 2))
    have iD : Integrable (fun r => β' r * G r + β r * G' r) :=
      ci ((cβ'.mul cG).add (cβ.mul cG')) fun r hr => by
        rw [Gz r hr, Gz' r hr, mul_zero, mul_zero, add_zero]
    have z0 : ∫ r, (β' r * G r + β r * G' r) = 0 :=
      integral_eq_zero_of_hasDerivAt_of_integrable (fun r => (hβ r).mul (hG r)) iD
        (ci (cβ.mul cG) fun r hr => by rw [Pi.mul_apply, Gz r hr, mul_zero])
    have iG : Integrable G := ci cG Gz
    have pw : ∀ r, 83 / 100 * G r ≤ 8 * (|deriv (radius b) r| * |g r| + radius b r * |g' r|) -
        (β' r * G r + β r * G' r) := by
      intro r
      obtain ⟨c, hc'⟩ : ∃ c, c = Real.cos (phase b r) := ⟨_, rfl⟩
      obtain ⟨s, hs'⟩ : ∃ s, s = Real.sin (phase b r) := ⟨_, rfl⟩
      have cs1 : c ^ 2 + s ^ 2 = 1 := by rw [hc', hs', Real.cos_sq_add_sin_sq]
      have c1 : |c| ≤ 1 := by rw [hc']; exact Real.abs_cos_le_one _
      have s1 : |s| ≤ 1 := by rw [hs']; exact Real.abs_sin_le_one _
      have e1 : β' r = deriv b r * (c * s) + (c ^ 2 - s ^ 2) := by rw [hc', hs']
      have e2 : β r = b r * (c * s) := by rw [hc', hs']
      have e3 : deriv (radius b) r = deriv b r * (2 + 1 / 4 * s) + 1 / 4 * c := by
        rw [a_d1 hb, hc', hs']
      have id1 : 8 * c * deriv (radius b) r - β' r = 1 + deriv b r * (c * (16 + s)) := by
        rw [e1, e3]
        linear_combination cs1
      have w1 : |deriv b r * (c * (16 + s))| ≤ 1 / 100 * (1 * 17) := by
        rw [abs_mul, abs_mul]
        refine mul_le_mul (hb.d1 r) (mul_le_mul c1 ?_ (abs_nonneg _) zero_le_one)
          (by positivity) (by norm_num)
        exact abs_le.2 ⟨by linarith [(abs_le.1 s1).1], by linarith [(abs_le.1 s1).2]⟩
      have w2 : 83 / 100 * G r ≤ (8 * c * deriv (radius b) r - β' r) * G r := by
        rw [id1]
        exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 w1).1]) (G0 r)
      have w3 : c * deriv (radius b) r * G r ≤ |deriv (radius b) r| * |g r| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (G0 r)]
        exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) c1) (G1 r) (G0 r) (abs_nonneg _)
      have w4 : β r * G' r ≤ radius b r * |g' r| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul ?_ (G2 r) (abs_nonneg _) (a_pos hb r).le
        rw [e2, abs_mul, abs_mul, abs_of_pos (hb.pos r)]
        have h1 : |c| * |s| ≤ 1 := mul_le_one₀ c1 (abs_nonneg _) s1
        have h2 := mul_le_mul_of_nonneg_left h1 (hb.pos r).le
        linarith [a_ge hb r, hb.pos r]
      have w5 : 0 ≤ radius b r * |g' r| := mul_nonneg (a_pos hb r).le (abs_nonneg _)
      linarith
    have h1 : 83 / 100 * ∫ r, G r ≤ 8 * J - 0 := by
      rw [← z0, hJ, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (iJ.const_mul 8) iD]
      exact integral_mono (iG.const_mul _) ((iJ.const_mul 8).sub iD) pw
    have iI : Integrable ((Icc (-R) R).indicator fun _ => δ) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top))
    have h2 : ∫ r, |g r| ≤ (∫ r, G r) + δ * (2 * R) := by
      have e : ∫ r, (Icc (-R) R).indicator (fun _ => δ) r = δ * (2 * R) := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
          smul_eq_mul]
        ring
      rw [← e, ← integral_add iG iI]
      refine integral_mono (ci cg.abs fun r hr => by rw [hz r hr, abs_zero]) (iG.add iI) fun r => ?_
      show |g r| ≤ G r + (Icc (-R) R).indicator (fun _ => δ) r
      by_cases hr : R < |r|
      · rw [hz r hr, abs_zero, Gz r hr, zero_add]
        exact indicator_nonneg (fun _ _ => hδ.le) _
      · rw [indicator_of_mem (show r ∈ Icc (-R) R from abs_le.1 (not_lt.1 hr))]
        show _ ≤ Real.sqrt (g r ^ 2 + δ ^ 2) - δ + δ
        linarith [sq1 r]
    have h3 : 0 ≤ δ * (2 * R) := by positivity
    linarith
  have fin : 83 / 100 * ∫ r, |g r| ≤ 8 * J := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (ε / (2 * R + 1)) (by positivity)
    have h2 : ε / (2 * R + 1) * (2 * R) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith

theorem SU {g g' g'' : ℝ → ℝ} (hd : ∀ r, HasDerivAt g (g' r) r) (hd' : ∀ r, HasDerivAt g' (g'' r) r)
    (hc : Continuous g'') {R : ℝ} (hR : 0 ≤ R) (hz : ∀ r, R < |r| → g r = 0) :
    (∫ r, |g' r| ≤ 10 * ∫ r, (|deriv (radius b) r| * |g' r| + radius b r * |g'' r|)) ∧
    ∀ r, |g r| ≤ ∫ r, |g' r| := by
  have cg' : Continuous g' := continuous_iff_continuousAt.2 fun r => (hd' r).continuousAt
  have hz' := lc hd hz
  refine ⟨KE hb hd' hc hR hz', fun r => ?_⟩
  have h0 : g (R + 1) = 0 := hz _ (lt_abs.2 (Or.inl (by linarith)))
  have h1 : ∫ t in (R + 1)..r, g' t = g r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (cg'.intervalIntegrable _ _), h0, sub_zero]
  rw [← h1]
  have h2 : Integrable (fun r => |g' r|) := ci cg'.abs fun r hr => by rw [hz' r hr, abs_zero]
  exact (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := g')).trans
    (setIntegral_le_integral h2 (ae_of_all _ fun r => abs_nonneg (g' r)))

end geo2

/-! ### functions on the cylinder -/

section cyl
variable {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ smooth F)
include hF

theorem fd_smooth (v : ℝ × ℝ) : ContDiff ℝ smooth (fun q => fderiv ℝ F q v) :=
  (contDiff_infty_iff_fderiv.1 hF).2.clm_apply contDiff_const

theorem dr_smooth : ContDiff ℝ smooth (dr F) := fd_smooth hF _
theorem dth_smooth : ContDiff ℝ smooth (dtheta F) := fd_smooth hF _

theorem dr_has (r θ : ℝ) : HasDerivAt (fun r => F (r, θ)) (dr F (r, θ)) r :=
  ((hF.differentiable (by simp)) (r, θ)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ))

theorem dth_has (r θ : ℝ) : HasDerivAt (fun θ => F (r, θ)) (dtheta F (r, θ)) θ :=
  ((hF.differentiable (by simp)) (r, θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ r).prodMk (hasDerivAt_id θ))

omit hF in
theorem fd_out {R c : ℝ} (h : ∀ q : ℝ × ℝ, R < |q.1| → F q = c) (q : ℝ × ℝ) (hq : R < |q.1|)
    (v : ℝ × ℝ) : fderiv ℝ F q v = 0 := by
  have e : F =ᶠ[𝓝 q] fun _ => c := by
    filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds hq]
      with s hs
    exact h s hs
  rw [e.fderiv_eq, fderiv_fun_const]
  rfl

theorem par (r : ℝ) : HasDerivAt (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), F (r, θ))
    (∫ θ in (0 : ℝ)..(2 * Real.pi), dr F (r, θ)) r := by
  have c1 := (dr_smooth hF).continuous
  have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have cx : ∀ x : ℝ, Continuous fun θ : ℝ => (x, θ) := fun x => continuous_const.prodMk continuous_id
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := r - 1) (b := r + 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) |>.exists_bound_of_continuousOn c1.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball r 1) (bound := fun _ => M) (F := fun r θ => F (r, θ))
    (F' := fun r θ => dr F (r, θ)) (Metric.ball_mem_nhds r one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (hF.continuous.comp (cx x)).aestronglyMeasurable
  · exact (hF.continuous.comp (cx r)).intervalIntegrable _ _
  · exact (c1.comp (cx r)).aestronglyMeasurable
  · refine ae_of_all _ fun θ hθ x hx => hM (x, θ) ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [uIoc_of_le hp] at hθ
      exact ⟨hθ.1.le, hθ.2⟩
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun θ _ x _ => dr_has hF x θ

theorem dth_per (hp : ∀ r θ, F (r, θ + 2 * Real.pi) = F (r, θ)) (r θ : ℝ) :
    dtheta F (r, θ + 2 * Real.pi) = dtheta F (r, θ) := by
  have h := (dth_has hF r (θ + 2 * Real.pi)).comp_add_const θ (2 * Real.pi)
  simp only [hp] at h
  exact h.unique (dth_has hF r θ)

theorem dth_int (hp : ∀ r θ, F (r, θ + 2 * Real.pi) = F (r, θ)) (r : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), dtheta F (r, θ) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => dth_has hF r θ)
    (((dth_smooth hF).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
  have h := hp r 0
  rw [zero_add] at h
  rw [h, sub_self]

theorem ang_int (hp : ∀ r θ, F (r, θ + 2 * Real.pi) = F (r, θ)) (a : ℝ → ℝ) (r : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), angularHessian a F (r, θ) =
      deriv a r / a r * ∫ θ in (0 : ℝ)..(2 * Real.pi), dr F (r, θ) := by
  have cx : Continuous fun θ : ℝ => (r, θ) := continuous_const.prodMk continuous_id
  have h1 := dth_int (dth_smooth hF) (dth_per hF hp) r
  show ∫ θ in (0 : ℝ)..(2 * Real.pi), (dtheta (dtheta F) (r, θ) / (a r) ^ 2 +
    deriv a r / a r * dr F (r, θ)) = _
  rw [intervalIntegral.integral_add, intervalIntegral.integral_div, h1, zero_div, zero_add,
    intervalIntegral.integral_const_mul]
  · exact ((((dth_smooth (dth_smooth hF)).continuous.comp cx).div_const _)).intervalIntegrable _ _
  · exact (continuous_const.mul ((dr_smooth hF).continuous.comp cx)).intervalIntegrable _ _
end cyl

/-! ### the lower bound of the energy -/

theorem young {t κ p : ℝ} (ht : 0 ≤ t) (hκ : 0 < κ) (hp : 1 ≤ p) :
    t ≤ κ + κ ^ (1 - p) * t ^ p := by
  have h0 : 0 ≤ κ ^ (1 - p) * t ^ p :=
    mul_nonneg (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg ht _)
  rcases le_total t κ with h | h
  · linarith
  · have h1 := Real.self_le_rpow_of_one_le ((one_le_div hκ).2 h) hp
    have h2 : κ * (t / κ) ^ p = κ ^ (1 - p) * t ^ p := by
      rw [Real.div_rpow ht hκ.le, Real.rpow_sub hκ, Real.rpow_one]
      ring
    have h3 := mul_le_mul_of_nonneg_left h1 hκ.le
    rw [h2, mul_div_cancel₀ _ hκ.ne'] at h3
    linarith

section energy
variable {b : ℝ → ℝ} (hb : Bf b)
include hb

theorem int_ext {f : ℝ → ℝ} (hf : Continuous f) {R c : ℝ}
    (h : ∀ r, R < |r| → f r = radius b r * c) : Integrable f := by
  have h1 : Integrable (fun r => f r - radius b r * c) :=
    ci (hf.sub ((a_smooth hb).continuous.mul continuous_const)) fun r hr => by rw [h r hr, sub_self]
  refine (h1.add ((a_int hb).mul_const c)).congr (ae_of_all _ fun r => ?_)
  exact sub_add_cancel _ _

theorem A_pos : 0 < ∫ r, radius b r := by
  rw [integral_pos_iff_support_of_nonneg (fun r => (a_pos hb r).le) (a_int hb)]
  rw [show Function.support (radius b) = univ from
    eq_univ_of_forall fun r => (a_pos hb r).ne', Real.volume_univ]
  exact ENNReal.zero_lt_top

theorem en_low {p : ℝ} (hp : 1 ≤ p) : ∃ ε : ℝ, 0 < ε ∧
    ∀ u : CylinderCoordinates → ℝ, CompactCylinderTest u →
      ε ≤ smoothEnergy (radius b) p (fun q => 1 - u q) := by
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ r, radius b r := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; exact A_pos hb
  have pi0 := Real.pi_pos
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = 2 * Real.pi * A / (1 + 10 * A) := ⟨_, rfl⟩
  have c0 : 0 < c1 := by rw [hc1]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = c1 / (12 * Real.pi * A) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have K0 : 0 < κ ^ (1 - p) := Real.rpow_pos_of_pos κ0 _
  refine ⟨c1 / 2 / κ ^ (1 - p), by positivity, fun u ⟨us, up, R', hR', uz⟩ => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ → ℝ, v = fun q => 1 - u q := ⟨_, rfl⟩
  rw [show (fun q => 1 - u q) = v from hv.symm]
  have vs : ContDiff ℝ smooth v := by rw [hv]; exact contDiff_const.sub us
  have vp : ∀ r θ, v (r, θ + 2 * Real.pi) = v (r, θ) := fun r θ => by
    rw [hv]
    show 1 - _ = 1 - _
    rw [up]
  have vz : ∀ q : ℝ × ℝ, R' < |q.1| → v q = 1 := fun q hq => by
    rw [hv]
    show 1 - u (q.1, q.2) = 1
    rw [uz _ _ hq, sub_zero]
  have s1 := dr_smooth vs
  have s2 := dr_smooth s1
  have t1 := dth_smooth vs
  have z1 : ∀ q : ℝ × ℝ, R' < |q.1| → dr v q = 0 := fun q hq => fd_out vz q hq _
  have z2 : ∀ q : ℝ × ℝ, R' < |q.1| → dr (dr v) q = 0 := fun q hq => fd_out z1 q hq _
  have w1 : ∀ q : ℝ × ℝ, R' < |q.1| → dtheta v q = 0 := fun q hq => fd_out vz q hq _
  have w2 : ∀ q : ℝ × ℝ, R' < |q.1| → dtheta (dtheta v) q = 0 := fun q hq => fd_out w1 q hq _
  have w3 : ∀ q : ℝ × ℝ, R' < |q.1| → dr (dtheta v) q = 0 := fun q hq => fd_out w1 q hq _
  have ca := (a_smooth hb).continuous
  have cda := da_cont hb
  have ane : ∀ q : ℝ × ℝ, radius b q.1 ≠ 0 := fun q => (a_pos hb _).ne'
  have caf : Continuous fun q : ℝ × ℝ => radius b q.1 := ca.comp continuous_fst
  have cdaf : Continuous fun q : ℝ × ℝ => deriv (radius b) q.1 := cda.comp continuous_fst
  have cang : Continuous (angularHessian (radius b) v) :=
    ((dth_smooth t1).continuous.div (caf.pow 2) fun q => pow_ne_zero 2 (ane q)).add
      ((cdaf.div caf ane).mul s1.continuous)
  have cmix : Continuous (mixedHessian (radius b) v) :=
    ((dr_smooth t1).continuous.div caf ane).sub
      ((cdaf.div (caf.pow 2) fun q => pow_ne_zero 2 (ane q)).mul t1.continuous)
  have zang : ∀ q : ℝ × ℝ, R' < |q.1| → angularHessian (radius b) v q = 0 := fun q hq => by
    unfold angularHessian
    rw [w2 q hq, z1 q hq, zero_div, mul_zero, add_zero]
  have zmix : ∀ q : ℝ × ℝ, R' < |q.1| → mixedHessian (radius b) v q = 0 := fun q hq => by
    unfold mixedHessian
    rw [w3 q hq, w1 q hq, zero_div, mul_zero, sub_zero]
  have p0 : (0 : ℝ) ≤ p := zero_le_one.trans hp
  have pne : p ≠ 0 := by linarith
  have pw : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → Continuous fun q => |f q| ^ p := fun hf =>
    hf.abs.rpow_const fun _ => Or.inr p0
  let I : ℝ × ℝ → ℝ := fun q => radius b q.1 *
    (|v q| ^ p + |dr v q| ^ p + |dtheta v q / radius b q.1| ^ p + |dr (dr v) q| ^ p +
      2 * |mixedHessian (radius b) v q| ^ p + |angularHessian (radius b) v q| ^ p)
  have cI : Continuous I := caf.mul (((((pw vs.continuous).add (pw s1.continuous)).add
    (pw (t1.continuous.div caf ane))).add (pw s2.continuous)).add
      (continuous_const.mul (pw cmix)) |>.add (pw cang))
  let Φ : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), I (r, θ)
  have hΦ : smoothEnergy (radius b) p v = ∫ r, Φ r := rfl
  have cΦ : Continuous Φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun r θ => I (r, θ))
      (by exact cI) _ _
  have iΦ : Integrable Φ := int_ext hb cΦ (R := R') (c := 2 * Real.pi) fun r hr => by
    have e : ∀ θ, I (r, θ) = radius b r := fun θ => by
      show radius b r * (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / radius b r| ^ p +
        |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian (radius b) v (r, θ)| ^ p +
          |angularHessian (radius b) v (r, θ)| ^ p) = _
      rw [vz _ hr, z1 _ hr, z2 _ hr, w1 _ hr, zang _ hr, zmix _ hr, zero_div, abs_zero, abs_one,
        Real.one_rpow, Real.zero_rpow pne]
      ring
    show ∫ θ in (0 : ℝ)..(2 * Real.pi), I (r, θ) = _
    simp only [e]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  let P : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), v (r, θ)
  let P1 : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), dr v (r, θ)
  let P2 : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), dr (dr v) (r, θ)
  have d1 : ∀ r, HasDerivAt P (P1 r) r := par vs
  have d2 : ∀ r, HasDerivAt P1 (P2 r) r := par s1
  have d3 : Continuous P2 := continuous_iff_continuousAt.2 fun r => (par s2 r).continuousAt
  have cP : Continuous P := continuous_iff_continuousAt.2 fun r => (d1 r).continuousAt
  have cP1 : Continuous P1 := continuous_iff_continuousAt.2 fun r => (d2 r).continuousAt
  have Pz : ∀ r, R' < |r| → P r = 2 * Real.pi := fun r hr => by
    show ∫ θ in (0 : ℝ)..(2 * Real.pi), v (r, θ) = _
    simp only [fun θ => vz (r, θ) hr]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have P1z := lc d1 Pz
  have P2z := lc d2 P1z
  let L : ℝ → ℝ := fun r => radius b r * |P r| +
    (|deriv (radius b) r| * |P1 r| + radius b r * |P2 r|)
  have cX : Continuous fun r => |deriv (radius b) r| * |P1 r| + radius b r * |P2 r| :=
    (cda.abs.mul cP1.abs).add (ca.mul d3.abs)
  have iX : Integrable fun r => |deriv (radius b) r| * |P1 r| + radius b r * |P2 r| :=
    ci cX fun r hr => by rw [P1z r hr, P2z r hr, abs_zero, mul_zero, mul_zero, add_zero]
  have iP : Integrable fun r => radius b r * |P r| :=
    int_ext hb (ca.mul cP.abs) (R := R') (c := 2 * Real.pi) fun r hr => by
      rw [Pz r hr, abs_of_pos (by positivity)]
  have iL : Integrable L := iP.add iX
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ r, (|deriv (radius b) r| * |P1 r| + radius b r * |P2 r|) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by
    rw [hX]
    exact integral_nonneg fun r => add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (a_pos hb r).le (abs_nonneg _))
  have hL : ∫ r, L r = (∫ r, radius b r * |P r|) + X := by
    rw [hX]
    exact integral_add iP iX
  -- lower bound of `∫ L`
  have low : c1 ≤ ∫ r, L r := by
    have h1 := SU hb (g := fun r => P r - 2 * Real.pi) (fun r => (d1 r).sub_const _) d2 d3 hR'
      (fun r hr => by rw [Pz r hr, sub_self])
    have h2 : ∀ r, |P r - 2 * Real.pi| ≤ 10 * X := fun r => by
      rw [hX]
      exact (h1.2 r).trans h1.1
    have h3 : 2 * Real.pi * A ≤ (∫ r, radius b r * |P r|) + 10 * X * A := by
      rw [hA, ← integral_const_mul, ← integral_const_mul, ← integral_add iP ((a_int hb).const_mul _)]
      refine integral_mono ((a_int hb).const_mul _) (iP.add ((a_int hb).const_mul _)) fun r => ?_
      show 2 * Real.pi * radius b r ≤ radius b r * |P r| + 10 * X * radius b r
      have h4 : 2 * Real.pi ≤ |P r| + 10 * X := by
        have := (abs_le.1 (h2 r)).1
        linarith [le_abs_self (P r)]
      have := mul_le_mul_of_nonneg_left h4 (a_pos hb r).le
      linarith
    have h5 : 0 ≤ ∫ r, radius b r * |P r| :=
      integral_nonneg fun r => mul_nonneg (a_pos hb r).le (abs_nonneg _)
    rw [hc1, div_le_iff₀ (by positivity), hL]
    nlinarith [mul_nonneg h5 A0.le, mul_nonneg X0 A0.le]
  -- upper bound of `∫ L`
  have up2 : ∀ r, L r ≤ 6 * Real.pi * κ * radius b r + κ ^ (1 - p) * Φ r := by
    intro r
    have cx : Continuous fun θ : ℝ => ((r, θ) : ℝ × ℝ) := continuous_const.prodMk continuous_id
    have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have a0 := a_pos hb r
    have b1 : |P r| ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |v (r, θ)| :=
      intervalIntegral.abs_integral_le_integral_abs hπ
    have b2 : |P2 r| ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |dr (dr v) (r, θ)| :=
      intervalIntegral.abs_integral_le_integral_abs hπ
    have b3 : |deriv (radius b) r| * |P1 r| ≤
        radius b r * ∫ θ in (0 : ℝ)..(2 * Real.pi), |angularHessian (radius b) v (r, θ)| := by
      have h1 : |deriv (radius b) r / radius b r * P1 r| ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), |angularHessian (radius b) v (r, θ)| := by
        rw [← show _ = deriv (radius b) r / radius b r * P1 r from ang_int vs vp (radius b) r]
        exact intervalIntegral.abs_integral_le_integral_abs hπ
      have h2 := mul_le_mul_of_nonneg_left h1 a0.le
      rw [abs_mul, abs_div, abs_of_pos a0, ← mul_assoc, mul_div_cancel₀ _ a0.ne'] at h2
      exact h2
    have i1 := (vs.continuous.comp cx).abs.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have i2 := (s2.continuous.comp cx).abs.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have i3 := (cang.comp cx).abs.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have h1 : L r ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), radius b r *
        (|v (r, θ)| + |dr (dr v) (r, θ)| + |angularHessian (radius b) v (r, θ)|) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (f := fun θ => |v (r, θ)| + |dr (dr v) (r, θ)|)
        (g := fun θ => |angularHessian (radius b) v (r, θ)|) (i1.add i2) i3,
        intervalIntegral.integral_add (f := fun θ => |v (r, θ)|)
        (g := fun θ => |dr (dr v) (r, θ)|) i1 i2]
      have h2 := mul_le_mul_of_nonneg_left b1 a0.le
      have h3 := mul_le_mul_of_nonneg_left b2 a0.le
      show radius b r * |P r| + (|deriv (radius b) r| * |P1 r| + radius b r * |P2 r|) ≤ _
      linarith
    refine h1.trans ?_
    have h4 : 6 * Real.pi * κ * radius b r + κ ^ (1 - p) * Φ r =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (3 * κ * radius b r + κ ^ (1 - p) * I (r, θ)) := by
      rw [intervalIntegral.integral_add (f := fun _ => 3 * κ * radius b r)
        (g := fun θ => κ ^ (1 - p) * I (r, θ)) intervalIntegrable_const
        ((continuous_const.mul (cI.comp cx)).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
      show _ + κ ^ (1 - p) * Φ r = _ + κ ^ (1 - p) * Φ r
      ring
    rw [h4]
    refine intervalIntegral.integral_mono_on hπ
      ((continuous_const.mul (((vs.continuous.comp cx).abs.add (s2.continuous.comp cx).abs).add
        (cang.comp cx).abs)).intervalIntegrable _ _)
      ((continuous_const.add (continuous_const.mul (cI.comp cx))).intervalIntegrable _ _) fun θ _ => ?_
    have y1 := young (abs_nonneg (v (r, θ))) κ0 hp
    have y2 := young (abs_nonneg (dr (dr v) (r, θ))) κ0 hp
    have y3 := young (abs_nonneg (angularHessian (radius b) v (r, θ))) κ0 hp
    have n1 : 0 ≤ κ ^ (1 - p) * |dr v (r, θ)| ^ p := by positivity
    have n2 : 0 ≤ κ ^ (1 - p) * |dtheta v (r, θ) / radius b r| ^ p := by positivity
    have n3 : 0 ≤ κ ^ (1 - p) * |mixedHessian (radius b) v (r, θ)| ^ p := by positivity
    have h5 : |v (r, θ)| + |dr (dr v) (r, θ)| + |angularHessian (radius b) v (r, θ)| ≤
        3 * κ + κ ^ (1 - p) * (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p +
          |dtheta v (r, θ) / radius b r| ^ p + |dr (dr v) (r, θ)| ^ p +
            2 * |mixedHessian (radius b) v (r, θ)| ^ p +
              |angularHessian (radius b) v (r, θ)| ^ p) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 a0.le
    refine h6.trans (le_of_eq ?_)
    show _ = 3 * κ * radius b r + κ ^ (1 - p) * (radius b r * _)
    ring
  have up3 : ∫ r, L r ≤ 6 * Real.pi * κ * A + κ ^ (1 - p) * ∫ r, Φ r := by
    rw [hA, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((a_int hb).const_mul _) (iΦ.const_mul _)]
    exact integral_mono iL (((a_int hb).const_mul _).add (iΦ.const_mul _)) up2
  have e1 : 6 * Real.pi * κ * A = c1 / 2 := by
    rw [hκ]
    field_simp
    ring
  rw [hΦ, div_le_iff₀ K0]
  linarith

end energy

/-! ### smoothness from a weak equation -/

/-- Linearity of the integral for functions given up to a pointwise identity. -/
theorem I2 {f g s : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (h : ∀ r, s r = f r + g r) :
    ∫ r, s r = (∫ r, f r) + ∫ r, g r :=
  (integral_congr_ae (ae_of_all _ h)).trans (integral_add hf hg)

theorem I3 {f g k s : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (hk : Integrable k)
    (h : ∀ r, s r = f r + (g r + k r)) :
    ∫ r, s r = (∫ r, f r) + ((∫ r, g r) + ∫ r, k r) :=
  (I2 hf (hg.add hk) h).trans (congrArg _ (integral_add hg hk))

/-- Smooth functions vanishing outside a bounded interval. -/
def Ts (φ : ℝ → ℝ) : Prop := ContDiff ℝ smooth φ ∧ ∃ R : ℝ, 0 ≤ R ∧ ∀ r, R < |r| → φ r = 0

theorem Ts.d {φ : ℝ → ℝ} (h : Ts φ) : Ts (deriv φ) := by
  obtain ⟨hs, R, hR, hz⟩ := h
  exact ⟨smooth_deriv hs, R, hR, lc (dd hs) hz⟩

theorem Ts.iter {φ : ℝ → ℝ} (h : Ts φ) (k : ℕ) : Ts (deriv^[k] φ) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.d

theorem Ts.mi {φ G : ℝ → ℝ} (h : Ts φ) (hG : Continuous G) : Integrable (fun r => φ r * G r) := by
  obtain ⟨hs, R, hR, hz⟩ := h
  exact ci (hs.continuous.mul hG) fun r hr => by rw [hz r hr, zero_mul]

theorem Ts.ibp {φ G G' : ℝ → ℝ} (h : Ts φ) (hG : ∀ r, HasDerivAt G (G' r) r) (hG' : Continuous G') :
    ∫ r, deriv φ r * G r = -∫ r, φ r * G' r := by
  have cG : Continuous G := continuous_iff_continuousAt.2 fun r => (hG r).continuousAt
  have h1 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun r => (dd h.1 r).mul (hG r)) ((h.d.mi cG).add (h.mi hG')) (h.mi cG)
  rw [integral_add (h.d.mi cG) (h.mi hG')] at h1
  linarith

/-- The primitive vanishing at `0`. -/
noncomputable def pr (G : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, G t

theorem pr_cont {G : ℝ → ℝ} (hG : Continuous G) : Continuous (pr G) :=
  continuous_iff_continuousAt.2 fun r => (prim_deriv hG r).continuousAt

theorem cds {f f' : ℝ → ℝ} {k : ℕ} (hd : ∀ r, HasDerivAt f (f' r) r) (h : ContDiff ℝ k f') :
    ContDiff ℝ (k + 1 : ℕ) f := by
  have e : deriv f = f' := funext fun r => (hd r).deriv
  have h2 : ContDiff ℝ ((k : WithTop ℕ∞) + 1) f :=
    contDiff_succ_iff_deriv.2 ⟨fun r => (hd r).differentiableAt, fun h => absurd h (by simp), by
      rw [e]
      exact h⟩
  exact_mod_cast h2

theorem pr_iter {k : ℕ} {φ : ℝ → ℝ} (h : Ts φ) (c : ℝ) :
    ContDiff ℝ smooth (pr^[k] fun _ => c) ∧
      ∫ r, deriv^[k] φ r * (pr^[k] fun _ => c) r = (-1) ^ k * (c * ∫ r, φ r) := by
  induction k with
  | zero =>
    refine ⟨contDiff_const, ?_⟩
    show ∫ r, φ r * c = _
    rw [integral_mul_const, pow_zero, one_mul, mul_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨prim_smooth ih.1, ?_⟩
    have h1 := (h.iter k).ibp (G := pr (pr^[k] fun _ => c)) (prim_deriv ih.1.continuous)
      ih.1.continuous
    rw [h1, ih.2, pow_succ]
    ring

theorem Ts.comb {φ ψ : ℝ → ℝ} (h : Ts φ) (h' : Ts ψ) (t : ℝ) : Ts (fun r => φ r + t * ψ r) := by
  obtain ⟨hs, R, hR, hz⟩ := h
  obtain ⟨hs', R', hR', hz'⟩ := h'
  refine ⟨hs.add (contDiff_const.mul hs'), max R R', le_max_of_le_left hR, fun r hr => ?_⟩
  show φ r + t * ψ r = 0
  rw [hz r ((le_max_left _ _).trans_lt hr), hz' r ((le_max_right _ _).trans_lt hr), mul_zero,
    add_zero]

theorem d_comb {φ ψ : ℝ → ℝ} (h : ContDiff ℝ smooth φ) (h' : ContDiff ℝ smooth ψ) (t : ℝ) :
    deriv (fun r => φ r + t * ψ r) = fun r => deriv φ r + t * deriv ψ r :=
  funext fun r => ((dd h r).add ((dd h' r).const_mul t)).deriv

theorem i_comb {φ ψ : ℝ → ℝ} (h : ContDiff ℝ smooth φ) (h' : ContDiff ℝ smooth ψ) (t : ℝ) (k : ℕ) :
    deriv^[k] (fun r => φ r + t * ψ r) = fun r => deriv^[k] φ r + t * deriv^[k] ψ r := by
  induction k generalizing φ ψ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, d_comb h h', ih (smooth_deriv h) (smooth_deriv h')]
    rfl

/-- A smooth cutoff. -/
theorem cutoff {N : ℝ} (hN : 0 ≤ N) : ∃ χ : ℝ → ℝ, Ts χ ∧ (∀ r, 0 ≤ χ r) ∧ (∀ r, χ r ≤ 1) ∧
    ∀ r, |r| ≤ N → χ r = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨N + 1, N + 2, by linarith, by linarith⟩
  refine ⟨f, ⟨f.contDiff, N + 2, by linarith, fun r hr => f.zero_of_le_dist ?_⟩, fun r => f.nonneg,
    fun r => f.le_one, fun r hr => f.one_of_mem_closedBall ?_⟩
  · rw [dist_zero_right]
    exact hr.le
  · rw [mem_closedBall_zero_iff]
    exact hr.trans (by show N ≤ N + 1; linarith)

theorem weak_smooth (k : ℕ) {G : ℝ → ℝ} (hG : Continuous G)
    (h : ∀ φ, Ts φ → ∫ r, deriv^[k] φ r * G r = 0) : ContDiff ℝ smooth G := by
  induction k generalizing G with
  | zero =>
    have h1 : ∀ᵐ x ∂(volume : Measure ℝ), G x = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hG.locallyIntegrable fun g hg hc => ?_
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
      refine h g ⟨hg, max R 0, le_max_right _ _, fun r hr => ?_⟩
      by_contra hne
      have h2 := hR (subset_tsupport g hne)
      rw [mem_closedBall_zero_iff] at h2
      exact absurd (h2.trans (le_max_left R 0)) (not_le.2 hr)
    have h2 : G = fun _ => 0 := (hG.ae_eq_iff_eq volume continuous_const).1 h1
    rw [h2]
    exact contDiff_const
  | succ k ih =>
    obtain ⟨χ, hχ, χ0, -, χ1⟩ := cutoff zero_le_one
    have I0 : 0 < ∫ r, χ r := by
      obtain ⟨hs, R, hR, hz⟩ := hχ
      refine hs.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (cs_of (a := -(R + 1)) (b := R + 1) fun t ht => hz t (by
          rcases ht with ht | ht
          · exact lt_abs.2 (Or.inr (by linarith))
          · exact lt_abs.2 (Or.inl (by linarith)))) χ0 (x := 0) ?_
      rw [χ1 0 (by rw [abs_zero]; exact zero_le_one)]
      exact one_ne_zero
    obtain ⟨m, hm⟩ : ∃ m, m = ∫ r, χ r := ⟨_, rfl⟩
    rw [← hm] at I0
    obtain ⟨c, hc⟩ : ∃ c, c = (∫ r, deriv^[k] χ r * G r) / m := ⟨_, rfl⟩
    have P0 := fun φ (hφ : Ts φ) => pr_iter (k := k) hφ ((-1) ^ k * c)
    have key : ContDiff ℝ smooth (fun r => G r - (pr^[k] fun _ => (-1) ^ k * c) r) := by
      refine ih (hG.sub (P0 χ hχ).1.continuous) fun ψ hψ => ?_
      -- a primitive of `ψ - (∫ψ/m) χ`
      obtain ⟨s, hs⟩ : ∃ s, s = -((∫ r, ψ r) / m) := ⟨_, rfl⟩
      have hω := hψ.comb hχ s
      have Iω : ∫ r, (ψ r + s * χ r) = 0 := by
        have i1 : Integrable ψ := by simpa using hψ.mi (continuous_const (y := (1 : ℝ)))
        have i2 : Integrable χ := by simpa using hχ.mi (continuous_const (y := (1 : ℝ)))
        rw [integral_add i1 (i2.const_mul s), integral_const_mul, ← hm, hs, neg_mul,
          div_mul_cancel₀ _ I0.ne', add_neg_cancel]
      obtain ⟨ωs, R, hR, ωz⟩ := hω
      have iω : Integrable (fun r => ψ r + s * χ r) := ci ωs.continuous ωz
      let Φ : ℝ → ℝ := fun r => ∫ t in (-(R + 1))..r, (ψ t + s * χ t)
      have dΦ : ∀ r, HasDerivAt Φ (ψ r + s * χ r) r := fun r =>
        (ωs.continuous.integral_hasStrictDerivAt (-(R + 1)) r).hasDerivAt
      have eΦ : deriv Φ = fun r => ψ r + s * χ r := funext fun r => (dΦ r).deriv
      have tΦ : Ts Φ := by
        refine ⟨contDiff_infty_iff_deriv.2 ⟨fun r => (dΦ r).differentiableAt, by rw [eΦ]; exact ωs⟩,
          R + 1, by linarith, fun r hr => ?_⟩
        rcases lt_abs.1 hr with h1 | h1
        · have e1 : ∫ t in (-(R + 1))..r, (ψ t + s * χ t) = ∫ t, (ψ t + s * χ t) := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ωz t ?_
            by_contra hcon
            have h2 := abs_le.1 (not_lt.1 hcon)
            exact ht ⟨by linarith [h2.1], by linarith [h2.2]⟩
          exact e1.trans Iω
        · refine intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht => ωz t ?_)
          rw [uIoc_of_ge (by linarith)] at ht
          exact lt_abs.2 (Or.inr (by linarith [ht.2]))
      have z := h Φ tΦ
      rw [Function.iterate_succ_apply, eΦ, i_comb hψ.1 hχ.1] at z
      have e2 : ∫ r, (deriv^[k] ψ r + s * deriv^[k] χ r) * G r =
          (∫ r, deriv^[k] ψ r * G r) + s * ∫ r, deriv^[k] χ r * G r := by
        rw [← integral_const_mul, ← integral_add ((hψ.iter k).mi hG)
          (((hχ.iter k).mi hG).const_mul s)]
        exact integral_congr_ae (ae_of_all _ fun r => by ring)
      rw [e2] at z
      have e3 : ∫ r, deriv^[k] ψ r * (G r - (pr^[k] fun _ => (-1) ^ k * c) r) =
          (∫ r, deriv^[k] ψ r * G r) - ∫ r, deriv^[k] ψ r * (pr^[k] fun _ => (-1) ^ k * c) r := by
        rw [← integral_sub ((hψ.iter k).mi hG) ((hψ.iter k).mi (P0 χ hχ).1.continuous)]
        exact integral_congr_ae (ae_of_all _ fun r => by ring)
      have e4 : ((-1 : ℝ) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; norm_num
      have e5 : ∫ r, deriv^[k] χ r * G r = c * m := by rw [hc, div_mul_cancel₀ _ I0.ne']
      rw [e3, (P0 ψ hψ).2]
      rw [e5, hs] at z
      have e6 : -((∫ r, ψ r) / m) * (c * m) = -(c * ∫ r, ψ r) := by
        have := I0.ne'
        field_simp
      rw [e6] at z
      have e7 : (-1 : ℝ) ^ k * ((-1) ^ k * c * ∫ r, ψ r) = c * ∫ r, ψ r := by
        rw [← mul_assoc, ← mul_assoc, e4, one_mul]
      rw [e7]
      linarith
    have h3 := key.add (P0 χ hχ).1
    have e8 : (fun r => (G r - (pr^[k] fun _ => (-1) ^ k * c) r) +
        (pr^[k] fun _ => (-1) ^ k * c) r) = G := funext fun r => sub_add_cancel _ _
    rw [← e8]
    exact h3

/-- Smoothness of `e = f'` from the weak fourth order equation. -/
theorem weak_eq {a f e w a' : ℝ → ℝ} (ha : ContDiff ℝ smooth a) (ha' : ContDiff ℝ smooth a')
    (hw : ContDiff ℝ smooth w) (a0 : ∀ r, a r ≠ 0) (hf : ∀ r, HasDerivAt f (e r) r)
    (he : Continuous e)
    (h : ∀ φ, Ts φ → (∫ r, φ r * (a r * f r)) + (∫ r, deriv φ r * (w r * e r)) -
      (∫ r, deriv (deriv φ) r * (a' r * e r)) - ∫ r, deriv (deriv (deriv φ)) r * (a r * e r) = 0) :
    ContDiff ℝ smooth e := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun r => (hf r).continuousAt
  let K1 : ℝ → ℝ := fun r => w r * e r - pr (fun r => a r * f r) r
  have cK0 : Continuous (fun r => a r * f r) := ha.continuous.mul cf
  have cK1 : Continuous K1 := (hw.continuous.mul he).sub (pr_cont cK0)
  let K2 : ℝ → ℝ := fun r => pr K1 r + a' r * e r
  have cK2 : Continuous K2 := (pr_cont cK1).add (ha'.continuous.mul he)
  let G : ℝ → ℝ := fun r => pr K2 r - a r * e r
  have cG : Continuous G := (pr_cont cK2).sub (ha.continuous.mul he)
  have sG : ContDiff ℝ smooth G := weak_smooth 3 cG fun φ hφ => by
    show ∫ r, deriv (deriv (deriv φ)) r * (pr K2 r - a r * e r) = 0
    have c1 := hw.continuous.mul he
    have c2 := ha'.continuous.mul he
    have c3 := ha.continuous.mul he
    have i1 := hφ.ibp (G := pr fun r => a r * f r) (prim_deriv cK0) cK0
    have i2 := hφ.d.ibp (G := pr K1) (prim_deriv cK1) cK1
    have i3 := hφ.d.d.ibp (G := pr K2) (prim_deriv cK2) cK2
    have j1 : ∫ r, deriv φ r * K1 r = (∫ r, deriv φ r * (w r * e r)) -
        ∫ r, deriv φ r * pr (fun r => a r * f r) r := by
      exact (integral_congr_ae (ae_of_all _ fun r => mul_sub _ _ _)).trans
        (integral_sub (hφ.d.mi c1) (hφ.d.mi (pr_cont cK0)))
    have j2 : ∫ r, deriv (deriv φ) r * K2 r = (∫ r, deriv (deriv φ) r * pr K1 r) +
        ∫ r, deriv (deriv φ) r * (a' r * e r) := by
      exact (integral_congr_ae (ae_of_all _ fun r => mul_add _ _ _)).trans
        (integral_add (hφ.d.d.mi (pr_cont cK1)) (hφ.d.d.mi c2))
    have j3 : ∫ r, deriv (deriv (deriv φ)) r * (pr K2 r - a r * e r) =
        (∫ r, deriv (deriv (deriv φ)) r * pr K2 r) -
          ∫ r, deriv (deriv (deriv φ)) r * (a r * e r) := by
      exact (integral_congr_ae (ae_of_all _ fun r => mul_sub _ _ _)).trans
        (integral_sub (hφ.d.d.d.mi (pr_cont cK2)) (hφ.d.d.d.mi c3))
    have := h φ hφ
    rw [j3, i3, j2, i2, j1, i1]
    linarith
  have ee : e = fun r => (pr K2 r - G r) * (a r)⁻¹ := funext fun r => by
    show e r = (pr K2 r - (pr K2 r - a r * e r)) * (a r)⁻¹
    rw [sub_sub_cancel, mul_comm (a r), mul_inv_cancel_right₀ (a0 r)]
  have up : ∀ {g : ℝ → ℝ} (k : ℕ), ContDiff ℝ smooth g → ContDiff ℝ k g := fun k hg =>
    contDiff_infty.1 hg k
  have main : ∀ k : ℕ, ContDiff ℝ k e := by
    intro k
    induction k with
    | zero => exact contDiff_zero.2 he
    | succ k ih =>
      have f1 : ContDiff ℝ k f := (cds hf ih).of_le (by exact_mod_cast Nat.le_succ k)
      have k0 : ContDiff ℝ k (pr fun r => a r * f r) :=
        (cds (prim_deriv cK0) ((up k ha).mul f1)).of_le (by exact_mod_cast Nat.le_succ k)
      have k1 : ContDiff ℝ k K1 := ((up k hw).mul ih).sub k0
      have k2 : ContDiff ℝ k (pr K1) :=
        (cds (prim_deriv cK1) k1).of_le (by exact_mod_cast Nat.le_succ k)
      have k3 : ContDiff ℝ k K2 := k2.add ((up k ha').mul ih)
      have k4 : ContDiff ℝ (k + 1 : ℕ) (pr K2) := cds (prim_deriv cK2) k3
      rw [ee]
      exact (k4.sub (up _ sG)).mul ((up _ ha).inv a0)
  exact contDiff_infty.2 main

/-! ### the energy form on test functions -/

noncomputable def nn (a g : ℝ → ℝ) (r : ℝ) : ℝ := a r * ((g r) ^ 2 + (deriv g r) ^ 2 +
  (deriv (deriv g) r) ^ 2 + (deriv a r / a r * deriv g r) ^ 2)

noncomputable def ee (a g : ℝ → ℝ) (r : ℝ) : ℝ := a r * ((1 - g r) ^ 2 + (deriv g r) ^ 2 +
  (deriv (deriv g) r) ^ 2 + (deriv a r / a r * deriv g r) ^ 2)

noncomputable def cr (a g φ : ℝ → ℝ) (r : ℝ) : ℝ := a r * ((g r - 1) * φ r + deriv g r * deriv φ r +
  deriv (deriv g) r * deriv (deriv φ) r +
    deriv a r / a r * deriv g r * (deriv a r / a r * deriv φ r))

theorem abs_y {x κ : ℝ} (hκ : 0 < κ) : |x| ≤ κ + x ^ 2 / κ := by
  have h : κ + x ^ 2 / κ - |x| = ((|x| - κ / 2) ^ 2 + 3 / 4 * κ ^ 2) / κ := by
    rw [← sq_abs x]
    field_simp
    ring
  have h2 : 0 ≤ ((|x| - κ / 2) ^ 2 + 3 / 4 * κ ^ 2) / κ := by positivity
  linarith

section var
variable {b : ℝ → ℝ} (hb : Bf b)
include hb

theorem cm : Continuous fun r => deriv (radius b) r / radius b r :=
  (da_cont hb).div (a_smooth hb).continuous fun r => (a_pos hb r).ne'

theorem nn_int {g : ℝ → ℝ} (hg : Ts g) : Integrable (nn (radius b) g) := by
  have c := (a_smooth hb).continuous.mul ((((hg.1.continuous.pow 2).add
    (hg.d.1.continuous.pow 2)).add (hg.d.d.1.continuous.pow 2)).add
      (((cm hb).mul hg.d.1.continuous).pow 2))
  obtain ⟨hs, R, hR, hz⟩ := hg
  have z1 := lc (dd hs) hz
  have z2 := lc (dd (smooth_deriv hs)) z1
  refine ci (R := R) (f := nn (radius b) g) c fun r hr => ?_
  unfold nn
  rw [hz r hr, z1 r hr, z2 r hr]
  ring

theorem ee_int {g : ℝ → ℝ} (hg : Ts g) : Integrable (ee (radius b) g) := by
  have c := (a_smooth hb).continuous.mul (((((continuous_const (y := (1 : ℝ))).sub
    hg.1.continuous).pow 2 |>.add (hg.d.1.continuous.pow 2)).add (hg.d.d.1.continuous.pow 2)).add
      (((cm hb).mul hg.d.1.continuous).pow 2))
  obtain ⟨hs, R, hR, hz⟩ := hg
  have z1 := lc (dd hs) hz
  have z2 := lc (dd (smooth_deriv hs)) z1
  refine int_ext hb (f := ee (radius b) g) c (R := R) (c := 1) fun r hr => ?_
  unfold ee
  rw [hz r hr, z1 r hr, z2 r hr]
  ring

theorem cr_int {g φ : ℝ → ℝ} (hg : Ts g) (hφ : Ts φ) : Integrable (cr (radius b) g φ) := by
  have c := (a_smooth hb).continuous.mul ((((hg.1.continuous.sub
    (continuous_const (y := (1 : ℝ)))).mul hφ.1.continuous |>.add
      (hg.d.1.continuous.mul hφ.d.1.continuous)).add
        (hg.d.d.1.continuous.mul hφ.d.d.1.continuous)).add
          (((cm hb).mul hg.d.1.continuous).mul ((cm hb).mul hφ.d.1.continuous)))
  obtain ⟨hs, R, hR, hz⟩ := hφ
  have z1 := lc (dd hs) hz
  have z2 := lc (dd (smooth_deriv hs)) z1
  refine ci (R := R) (f := cr (radius b) g φ) c fun r hr => ?_
  unfold cr
  rw [hz r hr, z1 r hr, z2 r hr]
  ring

theorem nn_nonneg (g : ℝ → ℝ) (r : ℝ) : 0 ≤ nn (radius b) g r :=
  mul_nonneg (a_pos hb r).le (by positivity)

theorem ee_nonneg (g : ℝ → ℝ) (r : ℝ) : 0 ≤ ee (radius b) g r :=
  mul_nonneg (a_pos hb r).le (by positivity)

theorem expand {g φ : ℝ → ℝ} (hg : Ts g) (hφ : Ts φ) (t : ℝ) :
    ∫ r, ee (radius b) (fun r => g r + t * φ r) r = (∫ r, ee (radius b) g r) +
      2 * t * (∫ r, cr (radius b) g φ r) + t ^ 2 * ∫ r, nn (radius b) φ r := by
  rw [← integral_const_mul, ← integral_const_mul, add_assoc]
  refine I3 (ee_int hb hg) ((cr_int hb hg hφ).const_mul _) ((nn_int hb hφ).const_mul _) fun r => ?_
  show ee (radius b) (fun r => g r + t * φ r) r = ee (radius b) g r + (2 * t * cr (radius b) g φ r +
    t ^ 2 * nn (radius b) φ r)
  unfold ee cr nn
  rw [d_comb hg.1 hφ.1, d_comb hg.d.1 hφ.d.1]
  ring

/-- The weighted `L¹` size of the first two derivatives. -/
theorem T_le {g : ℝ → ℝ} (hg : Ts g) {κ : ℝ} (hκ : 0 < κ) :
    ∫ r, (|deriv (radius b) r| * |deriv g r| + radius b r * |deriv (deriv g) r|) ≤
      2 * κ * (∫ r, radius b r) + (∫ r, nn (radius b) g r) / κ := by
  have c : Continuous fun r => |deriv (radius b) r| * |deriv g r| +
      radius b r * |deriv (deriv g) r| :=
    ((da_cont hb).abs.mul hg.d.1.continuous.abs).add
      ((a_smooth hb).continuous.mul hg.d.d.1.continuous.abs)
  have i1 : Integrable fun r => |deriv (radius b) r| * |deriv g r| +
      radius b r * |deriv (deriv g) r| := by
    obtain ⟨hs, R, hR, hz⟩ := hg
    have z1 := lc (dd hs) hz
    have z2 := lc (dd (smooth_deriv hs)) z1
    exact ci c fun r hr => by rw [z1 r hr, z2 r hr, abs_zero, mul_zero, mul_zero, add_zero]
  rw [← integral_const_mul, ← integral_div,
    ← integral_add ((a_int hb).const_mul _) ((nn_int hb hg).div_const _)]
  refine integral_mono i1 (((a_int hb).const_mul _).add ((nn_int hb hg).div_const _)) fun r => ?_
  have a0 := a_pos hb r
  have e1 : |deriv (radius b) r| * |deriv g r| =
      radius b r * |deriv (radius b) r / radius b r * deriv g r| := by
    rw [abs_mul, abs_div, abs_of_pos a0, ← mul_assoc, mul_div_cancel₀ _ a0.ne']
  have h1 := mul_le_mul_of_nonneg_left
    (abs_y (x := deriv (radius b) r / radius b r * deriv g r) hκ) a0.le
  have h2 := mul_le_mul_of_nonneg_left (abs_y (x := deriv (deriv g) r) hκ) a0.le
  have h3 : radius b r * ((deriv (radius b) r / radius b r * deriv g r) ^ 2 / κ) +
      radius b r * ((deriv (deriv g) r) ^ 2 / κ) ≤ nn (radius b) g r / κ := by
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    refine div_le_div_of_nonneg_right ?_ hκ.le
    unfold nn
    nlinarith [mul_nonneg a0.le (sq_nonneg (g r)), mul_nonneg a0.le (sq_nonneg (deriv g r))]
  show |deriv (radius b) r| * |deriv g r| + radius b r * |deriv (deriv g) r| ≤
    2 * κ * radius b r + nn (radius b) g r / κ
  rw [e1]
  linarith

theorem C_loc (M : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ g, Ts g → ∀ r, |r| ≤ M → |deriv g r| ≤
    C * ∫ r, (|deriv (radius b) r| * |deriv g r| + radius b r * |deriv (deriv g) r|) := by
  rcases lt_or_ge M 0 with hM | hM
  · exact ⟨1, one_pos, fun g _ r hr => absurd (hr.trans_lt hM) (not_lt.2 (abs_nonneg r))⟩
  have ca := (a_smooth hb).continuous
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -(M + 1)) (b := M + 1)).exists_isMinOn
    ⟨0, by constructor <;> linarith⟩ ca.continuousOn
  have α0 := a_pos hb x
  refine ⟨10 + 1 / radius b x, by positivity, fun g hg r hr => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∫ r, (|deriv (radius b) r| * |deriv g r| +
    radius b r * |deriv (deriv g) r|) := ⟨_, rfl⟩
  rw [← hT]
  have c1 := hg.d.1.continuous
  have c2 := hg.d.d.1.continuous
  have h1 : ∫ r, |deriv g r| ≤ 10 * T := by
    obtain ⟨hs, R, hR, hz⟩ := hg
    rw [hT]
    exact (SU hb (dd hs) (dd (smooth_deriv hs)) c2 hR hz).1
  have i1 : Integrable fun r => |deriv g r| := by
    obtain ⟨hs, R, hR, hz⟩ := hg.d
    exact ci c1.abs fun r hr => by rw [hz r hr, abs_zero]
  have i2 : Integrable fun r => radius b r * |deriv (deriv g) r| := by
    obtain ⟨hs, R, hR, hz⟩ := hg.d.d
    exact ci (ca.mul c2.abs) fun r hr => by rw [hz r hr, abs_zero, mul_zero]
  have i3 : Integrable fun r => |deriv (radius b) r| * |deriv g r| := by
    obtain ⟨hs, R, hR, hz⟩ := hg.d
    exact ci ((da_cont hb).abs.mul c1.abs) fun r hr => by rw [hz r hr, abs_zero, mul_zero]
  have h2 : ∫ r, radius b r * |deriv (deriv g) r| ≤ T := by
    rw [hT, integral_add i3 i2]
    exact le_add_of_nonneg_left (integral_nonneg fun r => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hr1 := abs_le.1 hr
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ t in r..(r + 1), |deriv (deriv g) t| := ⟨_, rfl⟩
  have h3 : J ≤ 1 / radius b x * T := by
    have h4 : ∫ t in r..(r + 1), |deriv (deriv g) t| ≤
        ∫ t in r..(r + 1), 1 / radius b x * (radius b t * |deriv (deriv g) t|) := by
      refine intervalIntegral.integral_mono_on (by linarith) (c2.abs.intervalIntegrable _ _)
        ((continuous_const.mul (ca.mul c2.abs)).intervalIntegrable _ _) fun t ht => ?_
      have h5 : radius b x ≤ radius b t :=
        isMinOn_iff.1 hx t ⟨by linarith [ht.1, hr1.1], by linarith [ht.2, hr1.2]⟩
      have h6 := mul_le_mul_of_nonneg_right h5 (abs_nonneg (deriv (deriv g) t))
      rw [one_div, inv_mul_eq_div, le_div_iff₀ α0]
      linarith
    rw [intervalIntegral.integral_const_mul] at h4
    have h7 : ∫ t in r..(r + 1), radius b t * |deriv (deriv g) t| ≤ T := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact (setIntegral_le_integral i2 (ae_of_all _ fun t =>
        mul_nonneg (a_pos hb t).le (abs_nonneg _))).trans h2
    rw [hJ]
    exact h4.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
  have h8 : ∀ s ∈ Icc r (r + 1), |deriv g r| ≤ |deriv g s| + J := fun s hs => by
    have e : ∫ t in r..s, deriv (deriv g) t = deriv g s - deriv g r :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dd hg.d.1 t)
        (c2.intervalIntegrable _ _)
    have h9 : |∫ t in r..s, deriv (deriv g) t| ≤ J := by
      refine (intervalIntegral.abs_integral_le_integral_abs hs.1).trans ?_
      rw [hJ, intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set (c2.abs.integrableOn_Ioc) (ae_of_all _ fun _ => abs_nonneg _)
        (Ioc_subset_Ioc_right hs.2).eventuallyLE
    rw [e] at h9
    have := abs_sub_abs_le_abs_sub (deriv g r) (deriv g s)
    rw [abs_sub_comm] at this
    linarith
  have h10 : ∫ s in r..(r + 1), |deriv g r| ≤ ∫ s in r..(r + 1), (|deriv g s| + J) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((c1.abs.add continuous_const).intervalIntegrable _ _) h8
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (c1.abs.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, add_sub_cancel_left, one_smul,
    one_smul] at h10
  have h11 : ∫ s in r..(r + 1), |deriv g s| ≤ 10 * T := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_le_integral i1 (ae_of_all _ fun _ => abs_nonneg _)).trans h1
  linarith

end var

/-- Integrals against a fixed compactly supported function pass to locally uniform limits. -/
theorem ilim {ψ v : ℝ → ℝ} {u : ℕ → ℝ → ℝ} (hψ : Continuous ψ) {M : ℝ}
    (hz : ∀ r, M < |r| → ψ r = 0) (hu : ∀ n, Continuous (u n)) (hv : Continuous v)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n0, ∀ n ≥ n0, ∀ r, |r| ≤ M → |u n r - v r| ≤ ε) :
    Tendsto (fun n => ∫ r, ψ r * u n r) atTop (𝓝 (∫ r, ψ r * v r)) := by
  have mi : ∀ {w : ℝ → ℝ}, Continuous w → Integrable fun r => ψ r * w r := fun hw =>
    ci (hψ.mul hw) fun r hr => by rw [hz r hr, zero_mul]
  have iψ : Integrable fun r => |ψ r| := ci hψ.abs fun r hr => by rw [hz r hr, abs_zero]
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ r, |ψ r| := ⟨_, rfl⟩
  have I0 : 0 ≤ I := by
    rw [hI]
    exact integral_nonneg fun _ => abs_nonneg _
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨n0, hn⟩ := h (ε / (I + 1)) (by positivity)
  refine ⟨n0, fun n hn1 => ?_⟩
  rw [Real.dist_eq, ← integral_sub (mi (hu n)) (mi hv)]
  have h1 : ‖∫ r, (ψ r * u n r - ψ r * v r)‖ ≤ ∫ r, |ψ r| * (ε / (I + 1)) := by
    refine norm_integral_le_of_norm_le (iψ.mul_const _) (ae_of_all _ fun r => ?_)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hr : M < |r|
    · rw [hz r hr, abs_zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hn n hn1 r (not_lt.1 hr)) (abs_nonneg _)
  rw [integral_mul_const, ← hI] at h1
  refine lt_of_le_of_lt h1 ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-! ### the minimising sequence and its limit -/

section lim
variable {b : ℝ → ℝ} (hb : Bf b)
include hb

/-- A sequence of test functions which is Cauchy for the energy and asymptotically critical. -/
theorem min_seq : ∃ (g : ℕ → ℝ → ℝ) (M0 : ℝ), (∀ n, Ts (g n)) ∧
    (∀ n, ∫ r, nn (radius b) (g n) r ≤ M0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n0, ∀ n ≥ n0, ∀ k ≥ n0,
      ∫ r, nn (radius b) (fun r => g k r + (-1) * g n r) r ≤ ε) ∧
    ∀ φ, Ts φ → Tendsto (fun n => ∫ r, cr (radius b) (g n) φ r) atTop (𝓝 0) := by
  let S : Set ℝ := {x | ∃ g, Ts g ∧ ∫ r, ee (radius b) g r = x}
  have T0 : Ts (fun _ => (0 : ℝ)) := ⟨contDiff_const, 0, le_rfl, fun _ _ => rfl⟩
  have Sne : S.Nonempty := ⟨_, _, T0, rfl⟩
  have Sbd : BddBelow S := ⟨0, by
    rintro _ ⟨g, _, rfl⟩
    exact integral_nonneg (ee_nonneg hb g)⟩
  obtain ⟨m, hm⟩ : ∃ m, m = sInf S := ⟨_, rfl⟩
  have ge : ∀ g, Ts g → m ≤ ∫ r, ee (radius b) g r := fun g hg => by
    rw [hm]
    exact csInf_le Sbd ⟨g, hg, rfl⟩
  have ex : ∀ n : ℕ, ∃ g, Ts g ∧ ∫ r, ee (radius b) g r < m + 1 / ((n : ℝ) + 1) := fun n => by
    have h1 : sInf S < m + 1 / ((n : ℝ) + 1) := by
      rw [← hm]
      exact lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨g, hg, rfl⟩, h2⟩ := exists_lt_of_csInf_lt Sne h1
    exact ⟨g, hg, h2⟩
  choose g hg hlt using ex
  have N0 : ∀ φ, 0 ≤ ∫ r, nn (radius b) φ r := fun φ => integral_nonneg (nn_nonneg hb φ)
  refine ⟨g, 2 * (m + 1) + 2 * ∫ r, radius b r, hg, fun n => ?_, fun ε hε => ?_, fun φ hφ => ?_⟩
  · have h1 : ∫ r, nn (radius b) (g n) r ≤ 2 * (∫ r, ee (radius b) (g n) r) + 2 * ∫ r, radius b r := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((ee_int hb (hg n)).const_mul _) ((a_int hb).const_mul _)]
      refine integral_mono (nn_int hb (hg n)) (((ee_int hb (hg n)).const_mul _).add
        ((a_int hb).const_mul _)) fun r => ?_
      show nn (radius b) (g n) r ≤ 2 * ee (radius b) (g n) r + 2 * radius b r
      unfold nn ee
      have h2 : (g n r) ^ 2 + (deriv (g n) r) ^ 2 + (deriv (deriv (g n)) r) ^ 2 +
          (deriv (radius b) r / radius b r * deriv (g n) r) ^ 2 ≤
          2 * ((1 - g n r) ^ 2 + (deriv (g n) r) ^ 2 + (deriv (deriv (g n)) r) ^ 2 +
            (deriv (radius b) r / radius b r * deriv (g n) r) ^ 2) + 2 := by
        nlinarith [sq_nonneg (g n r - 2), sq_nonneg (deriv (g n) r),
          sq_nonneg (deriv (deriv (g n)) r),
          sq_nonneg (deriv (radius b) r / radius b r * deriv (g n) r)]
      have := mul_le_mul_of_nonneg_left h2 (a_pos hb r).le
      linarith
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith [hlt n]
  · obtain ⟨n0, hn0⟩ := exists_nat_gt (4 / ε)
    refine ⟨n0, fun n hn k hk => ?_⟩
    have small : ∀ j ≥ n0, 1 / ((j : ℝ) + 1) ≤ ε / 4 := fun j hj => by
      have h1 : (n0 : ℝ) ≤ j := by exact_mod_cast hj
      rw [div_lt_iff₀ hε] at hn0
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hψ : Ts (fun r => g k r + (-1) * g n r) := (hg k).comb (hg n) (-1)
    have e1 := expand hb (hg n) hψ 1
    have e2 := expand hb (hg n) hψ (1 / 2)
    have e3 : (fun r => g n r + 1 * (g k r + (-1) * g n r)) = g k := funext fun r => by ring
    rw [e3] at e1
    have e4 := ge _ ((hg n).comb hψ (1 / 2))
    rw [e2] at e4
    have := hlt n
    have := hlt k
    have := small n hn
    have := small k hk
    linarith
  · have h1 : ∀ n, (∫ r, cr (radius b) (g n) φ r) ^ 2 ≤
        1 / ((n : ℝ) + 1) * ∫ r, nn (radius b) φ r := fun n => by
      have h2 := discrim_le_zero (a := ∫ r, nn (radius b) φ r)
        (b := 2 * ∫ r, cr (radius b) (g n) φ r) (c := 1 / ((n : ℝ) + 1)) fun t => by
          have e4 := ge _ ((hg n).comb hφ t)
          rw [expand hb (hg n) hφ t] at e4
          have := hlt n
          nlinarith
      unfold discrim at h2
      nlinarith
    have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * ∫ r, nn (radius b) φ r) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        (∫ r, nn (radius b) φ r)
    have h4 : Tendsto (fun n => (∫ r, cr (radius b) (g n) φ r) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n => sq_nonneg _) h1 h3
    have h5 := h4.sqrt
    rw [Real.sqrt_zero] at h5
    refine squeeze_zero_norm (fun n => ?_) h5
    rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

theorem exists_f : ∃ f : ℝ → ℝ, ContDiff ℝ smooth f ∧ FiniteRadialEnergy (radius b) f ∧
    Tendsto f atTop (𝓝 1) ∧ Tendsto f atBot (𝓝 1) ∧
    ∀ φ, Ts φ → ∫ r, radius b r * (f r * φ r + deriv f r * deriv φ r +
      deriv (deriv f) r * deriv (deriv φ) r +
        deriv (radius b) r / radius b r * deriv f r *
          (deriv (radius b) r / radius b r * deriv φ r)) = 0 := by
  obtain ⟨g, M0, hg, hM, hC, hcr⟩ := min_seq hb
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ r, radius b r := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; exact A_pos hb
  have sa := a_smooth hb
  have ca := sa.continuous
  have sda := smooth_deriv sa
  -- smallness of the `L¹` size
  have TS : ∀ ε : ℝ, 0 < ε → ∃ n0, ∀ n ≥ n0, ∀ k ≥ n0,
      ∫ r, (|deriv (radius b) r| * |deriv (fun r => g k r + (-1) * g n r) r| +
        radius b r * |deriv (deriv (fun r => g k r + (-1) * g n r)) r|) ≤ ε := fun ε hε => by
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = ε / (4 * A) := ⟨_, rfl⟩
    have κ0 : 0 < κ := by rw [hκ]; positivity
    obtain ⟨n0, h0⟩ := hC (κ * (ε / 2)) (by positivity)
    refine ⟨n0, fun n hn k hk => (T_le hb ((hg k).comb (hg n) (-1)) κ0).trans ?_⟩
    have h1 := h0 n hn k hk
    have h2 : (∫ r, nn (radius b) (fun r => g k r + (-1) * g n r) r) / κ ≤ ε / 2 := by
      rw [div_le_iff₀ κ0]
      linarith
    have h3 : 2 * κ * (∫ r, radius b r) = ε / 2 := by
      rw [← hA, hκ]
      field_simp
      ring
    linarith
  have sup : ∀ φ, Ts φ → ∀ r, |φ r| ≤
      10 * ∫ r, (|deriv (radius b) r| * |deriv φ r| + radius b r * |deriv (deriv φ) r|) :=
    fun φ hφ r => by
      have h1 := hφ.d.d.1.continuous
      obtain ⟨hs, R, hR, hz⟩ := hφ
      have h2 := SU hb (dd hs) (dd (smooth_deriv hs)) h1 hR hz
      exact (h2.2 r).trans h2.1
  have U0 : ∀ ε : ℝ, 0 < ε → ∃ n0, ∀ n ≥ n0, ∀ k ≥ n0, ∀ r, |g k r - g n r| ≤ ε := fun ε hε => by
    obtain ⟨n0, h0⟩ := TS (ε / 10) (by positivity)
    refine ⟨n0, fun n hn k hk r => ?_⟩
    have h1 := sup _ ((hg k).comb (hg n) (-1)) r
    have h2 := h0 n hn k hk
    rw [show g k r - g n r = g k r + (-1) * g n r by ring]
    linarith
  have U1 : ∀ M ε : ℝ, 0 < ε → ∃ n0, ∀ n ≥ n0, ∀ k ≥ n0, ∀ r, |r| ≤ M →
      |deriv (g k) r - deriv (g n) r| ≤ ε := fun M ε hε => by
    obtain ⟨C, hC0, hCM⟩ := C_loc hb M
    obtain ⟨n0, h0⟩ := TS (ε / C) (by positivity)
    refine ⟨n0, fun n hn k hk r hr => ?_⟩
    have h1 := hCM _ ((hg k).comb (hg n) (-1)) r hr
    have h2 := mul_le_mul_of_nonneg_left (h0 n hn k hk) hC0.le
    rw [mul_div_cancel₀ _ hC0.ne'] at h2
    rw [d_comb (hg k).1 (hg n).1] at h1 h2
    rw [show deriv (g k) r - deriv (g n) r = deriv (g k) r + (-1) * deriv (g n) r by ring]
    exact h1.trans h2
  have lims : ∀ u : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∃ n0, ∀ n ≥ n0, ∀ k ≥ n0, |u k - u n| ≤ ε) →
      ∃ l, Tendsto u atTop (𝓝 l) := fun u hu => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨n0, h0⟩ := hu (ε / 2) (by positivity)
    exact ⟨n0, fun k hk n hn => lt_of_le_of_lt (h0 n hn k hk) (by linarith)⟩
  choose h hh using fun r => lims (fun n => g n r) fun ε hε => by
    obtain ⟨n0, h0⟩ := U0 ε hε
    exact ⟨n0, fun n hn k hk => h0 n hn k hk r⟩
  choose d hd using fun r => lims (fun n => deriv (g n) r) fun ε hε => by
    obtain ⟨n0, h0⟩ := U1 |r| ε hε
    exact ⟨n0, fun n hn k hk => h0 n hn k hk r le_rfl⟩
  have V0 : ∀ ε : ℝ, 0 < ε → ∃ n0, ∀ n ≥ n0, ∀ r, |g n r - h r| ≤ ε := fun ε hε => by
    obtain ⟨n0, h0⟩ := U0 ε hε
    refine ⟨n0, fun n hn r => ?_⟩
    rw [abs_sub_comm]
    refine le_of_tendsto ((hh r).sub_const _).abs ?_
    filter_upwards [eventually_ge_atTop n0] with k hk
    exact h0 n hn k hk r
  have V1 : ∀ M ε : ℝ, 0 < ε → ∃ n0, ∀ n ≥ n0, ∀ r, |r| ≤ M → |deriv (g n) r - d r| ≤ ε :=
    fun M ε hε => by
      obtain ⟨n0, h0⟩ := U1 M ε hε
      refine ⟨n0, fun n hn r hr => ?_⟩
      rw [abs_sub_comm]
      refine le_of_tendsto ((hd r).sub_const _).abs ?_
      filter_upwards [eventually_ge_atTop n0] with k hk
      exact h0 n hn k hk r hr
  have LU : TendstoLocallyUniformlyOn (fun n => deriv (g n)) d atTop univ := by
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x _ => ?_
    obtain ⟨n0, h0⟩ := V1 (|x| + 1) (ε / 2) (by positivity)
    refine ⟨Metric.ball x 1, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x one_pos), ?_⟩
    filter_upwards [eventually_ge_atTop n0] with n hn y hy
    have h1 : |y| ≤ |x| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have := abs_sub_abs_le_abs_sub y x
      linarith
    rw [dist_comm, Real.dist_eq]
    exact lt_of_le_of_lt (h0 n hn y h1) (by linarith)
  have cd : Continuous d := continuousOn_univ.1 (LU.continuousOn
    (Eventually.of_forall fun n => (hg n).d.1.continuous.continuousOn).frequently)
  have hder : ∀ r, HasDerivAt h (d r) r := fun r =>
    hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ LU
      (Eventually.of_forall fun n x _ => dd (hg n).1 x) (fun x _ => hh x) (mem_univ r)
  have ch : Continuous h := continuous_iff_continuousAt.2 fun r => (hder r).continuousAt
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun r => radius b r +
      deriv (radius b) r * deriv (radius b) r / radius b r := ⟨_, rfl⟩
  have sw : ContDiff ℝ smooth w := by
    rw [hw]
    exact sa.add ((sda.mul sda).div sa fun r => (a_pos hb r).ne')
  have wm : ∀ r, w r = radius b r + radius b r *
      (deriv (radius b) r / radius b r * (deriv (radius b) r / radius b r)) := fun r => by
    have := (a_pos hb r).ne'
    rw [hw]
    show radius b r + deriv (radius b) r * deriv (radius b) r / radius b r = _
    field_simp
  -- the weak equation
  have WE : ∀ φ, Ts φ → (∫ r, φ r * (radius b r * (1 - h r))) +
      (∫ r, deriv φ r * (w r * (-d r))) -
      (∫ r, deriv (deriv φ) r * (deriv (radius b) r * (-d r))) -
      ∫ r, deriv (deriv (deriv φ)) r * (radius b r * (-d r)) = 0 := by
    intro φ hφ
    have h3 := hφ.d.d.d
    have h2 := hφ.d.d
    have h1 := hφ.d
    obtain ⟨-, R, hR, z0⟩ := id hφ
    have z1 := lc (dd hφ.1) z0
    have z2 := lc (dd h1.1) z1
    have z3 := lc (dd h2.1) z2
    let q0 : ℝ → ℝ := fun r => φ r * radius b r
    let q1 : ℝ → ℝ := fun r => deriv φ r * w r - deriv (deriv φ) r * deriv (radius b) r -
      deriv (deriv (deriv φ)) r * radius b r
    have c0 : Continuous q0 := hφ.1.continuous.mul ca
    have c1 : Continuous q1 := ((h1.1.continuous.mul sw.continuous).sub
      (h2.1.continuous.mul sda.continuous)).sub (h3.1.continuous.mul ca)
    have y0 : ∀ r, R < |r| → q0 r = 0 := fun r hr => by
      show φ r * radius b r = 0
      rw [z0 r hr, zero_mul]
    have y1 : ∀ r, R < |r| → q1 r = 0 := fun r hr => by
      show deriv φ r * w r - deriv (deriv φ) r * deriv (radius b) r -
        deriv (deriv (deriv φ)) r * radius b r = 0
      rw [z1 r hr, z2 r hr, z3 r hr, zero_mul, zero_mul, zero_mul, sub_zero, sub_zero]
    have L0 := ilim c0 y0 (fun n => (hg n).1.continuous) ch fun ε hε => by
      obtain ⟨n0, h0⟩ := V0 ε hε
      exact ⟨n0, fun n hn r _ => h0 n hn r⟩
    have L1 := ilim c1 y1 (fun n => (hg n).d.1.continuous) cd (V1 R)
    have m0 : ∀ {v : ℝ → ℝ}, Continuous v → Integrable fun r => q0 r * v r := fun hv =>
      ci (c0.mul hv) fun r hr => by rw [y0 r hr, zero_mul]
    have m1 : ∀ {v : ℝ → ℝ}, Continuous v → Integrable fun r => q1 r * v r := fun hv =>
      ci (c1.mul hv) fun r hr => by rw [y1 r hr, zero_mul]
    have i0 : Integrable q0 := ci c0 y0
    have e1 : ∀ n, ∫ r, cr (radius b) (g n) φ r =
        (∫ r, q0 r * g n r) - (∫ r, q0 r) + ∫ r, q1 r * deriv (g n) r := fun n => by
      have cc : Continuous fun r => deriv (radius b) r * deriv (deriv φ) r +
          radius b r * deriv (deriv (deriv φ)) r :=
        (sda.continuous.mul h2.1.continuous).add (ca.mul h3.1.continuous)
      have k1 : ∫ r, deriv (deriv (g n)) r * (radius b r * deriv (deriv φ) r) =
          -∫ r, deriv (g n) r * (deriv (radius b) r * deriv (deriv φ) r +
            radius b r * deriv (deriv (deriv φ)) r) :=
        (hg n).d.ibp (G := fun r => radius b r * deriv (deriv φ) r)
          (fun r => (dd sa r).mul (dd h2.1 r)) cc
      have b1 : Integrable fun r => deriv φ r * (w r * deriv (g n) r) :=
        h1.mi (sw.continuous.mul (hg n).d.1.continuous)
      have b2 : Integrable fun r => deriv (deriv (g n)) r * (radius b r * deriv (deriv φ) r) :=
        (hg n).d.d.mi (ca.mul h2.1.continuous)
      have b3 : Integrable fun r => q0 r * g n r := m0 (hg n).1.continuous
      have b4 : Integrable fun r => deriv (g n) r * (deriv (radius b) r * deriv (deriv φ) r +
            radius b r * deriv (deriv (deriv φ)) r) := (hg n).d.mi cc
      have k2 : ∫ r, cr (radius b) (g n) φ r = (∫ r, (q0 r * g n r - q0 r)) +
          ((∫ r, deriv φ r * (w r * deriv (g n) r)) +
            ∫ r, deriv (deriv (g n)) r * (radius b r * deriv (deriv φ) r)) :=
        I3 (b3.sub i0) b1 b2 fun r => by
          show cr (radius b) (g n) φ r = (φ r * radius b r * g n r - φ r * radius b r) +
            (deriv φ r * (w r * deriv (g n) r) +
              deriv (deriv (g n)) r * (radius b r * deriv (deriv φ) r))
          unfold cr
          rw [wm]
          ring
      have k3 : ∫ r, deriv φ r * (w r * deriv (g n) r) = (∫ r, q1 r * deriv (g n) r) +
          ∫ r, deriv (g n) r * (deriv (radius b) r * deriv (deriv φ) r +
            radius b r * deriv (deriv (deriv φ)) r) :=
        I2 (m1 (hg n).d.1.continuous) b4 fun r => by
          show _ = (deriv φ r * w r - deriv (deriv φ) r * deriv (radius b) r -
            deriv (deriv (deriv φ)) r * radius b r) * deriv (g n) r + _
          ring
      have k4 : ∫ r, (q0 r * g n r - q0 r) = (∫ r, q0 r * g n r) - ∫ r, q0 r := integral_sub b3 i0
      rw [k2, k1, k4]
      linarith
    have L2 := (L0.sub_const (∫ r, q0 r)).add L1
    have L3 := tendsto_nhds_unique (L2.congr fun n => (e1 n).symm) (hcr φ hφ)
    have f0 : ∫ r, q0 r = (∫ r, φ r * (radius b r * (1 - h r))) + ∫ r, q0 r * h r :=
      I2 (hφ.mi (ca.mul (continuous_const.sub ch))) (m0 ch) fun r => by
        show φ r * radius b r = φ r * (radius b r * (1 - h r)) + φ r * radius b r * h r
        ring
    have f1 : ∫ r, deriv (deriv φ) r * (deriv (radius b) r * (-d r)) = (∫ r, q1 r * d r) +
        ((∫ r, deriv φ r * (w r * (-d r))) +
          ∫ r, deriv (deriv (deriv φ)) r * (radius b r * d r)) :=
      I3 (m1 cd) (h1.mi (sw.continuous.mul cd.neg)) (h3.mi (ca.mul cd)) fun r => by
        show deriv (deriv φ) r * (deriv (radius b) r * (-d r)) =
          (deriv φ r * w r - deriv (deriv φ) r * deriv (radius b) r -
            deriv (deriv (deriv φ)) r * radius b r) * d r + (deriv φ r * (w r * (-d r)) +
              deriv (deriv (deriv φ)) r * (radius b r * d r))
        ring
    have f2 : ∫ r, deriv (deriv (deriv φ)) r * (radius b r * (-d r)) =
        -∫ r, deriv (deriv (deriv φ)) r * (radius b r * d r) := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun r => by ring)
    linarith
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun r => 1 - h r := ⟨_, rfl⟩
  have df : ∀ r, HasDerivAt f (-d r) r := fun r => by
    rw [hf]
    exact (hder r).const_sub 1
  have se : ContDiff ℝ smooth (fun r => -d r) := weak_eq sa sda sw (fun r => (a_pos hb r).ne') df
    cd.neg fun φ hφ => by
      rw [hf]
      exact WE φ hφ
  have df1 : deriv f = fun r => -d r := funext fun r => (df r).deriv
  have sf : ContDiff ℝ smooth f :=
    contDiff_infty_iff_deriv.2 ⟨fun r => (df r).differentiableAt, by rw [df1]; exact se⟩
  have sf1 := smooth_deriv sf
  have sf2 := smooth_deriv sf1
  -- decay
  have dec : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r, R < |r| → |f r - 1| ≤ ε := fun ε hε => by
    obtain ⟨n0, h0⟩ := V0 ε hε
    obtain ⟨-, R, -, hz⟩ := hg n0
    refine ⟨R, fun r hr => ?_⟩
    have h1 := h0 n0 le_rfl r
    rw [hz r hr, zero_sub, abs_neg] at h1
    rw [hf]
    show |1 - h r - 1| ≤ ε
    rw [show 1 - h r - 1 = -h r by ring, abs_neg]
    exact h1
  have T1 : Tendsto f atTop (𝓝 1) := Metric.tendsto_atTop.2 fun ε hε => by
    obtain ⟨R, hR⟩ := dec (ε / 2) (by positivity)
    exact ⟨R + 1, fun r hr => lt_of_le_of_lt (hR r (lt_abs.2 (Or.inl (by linarith)))) (by linarith)⟩
  have T2 : Tendsto f atBot (𝓝 1) := Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨R, hR⟩ := dec (ε / 2) (by positivity)
    filter_upwards [eventually_le_atBot (-(R + 1))] with r hr
    exact lt_of_le_of_lt (hR r (lt_abs.2 (Or.inr (by linarith)))) (by linarith)
  -- finiteness of the energy
  have ls : ∀ (χ : ℝ → ℝ) (_ : Ts χ) (_ : ∀ r, 0 ≤ χ r) (_ : ∀ r, χ r ≤ 1) (q y : ℝ → ℝ)
      (_ : Continuous q) (_ : Continuous y) (_ : ∀ r, 0 ≤ q r) (z : ℕ → ℝ → ℝ)
      (_ : ∀ n, Continuous (z n)) (_ : ∀ n r, q r * z n r ^ 2 ≤ nn (radius b) (g n) r)
      (_ : Tendsto (fun n => ∫ r, χ r * (q r * y r) * z n r) atTop
        (𝓝 (-∫ r, χ r * (q r * y r ^ 2)))), ∫ r, χ r * (q r * y r ^ 2) ≤ M0 := by
    intro χ hχ χ0 χ1 q y cq cy q0 z cz hz hl
    have b1 : ∀ n, -(∫ r, χ r * (q r * y r) * z n r) ≤
        1 / 2 * (∫ r, χ r * (q r * y r ^ 2)) + 1 / 2 * M0 := fun n => by
      have i1 : Integrable fun r => χ r * (q r * y r ^ 2) := hχ.mi (cq.mul (cy.pow 2))
      have i2 := nn_int hb (hg n)
      have i3 : Integrable fun r => χ r * (q r * y r) * z n r := by
        have h0 : Integrable fun r => χ r * (q r * y r * z n r) := hχ.mi ((cq.mul cy).mul (cz n))
        exact h0.congr (ae_of_all _ fun r => (mul_assoc _ _ _).symm)
      have h1 : -(∫ r, χ r * (q r * y r) * z n r) ≤ ∫ r, (1 / 2 * (χ r * (q r * y r ^ 2)) +
          1 / 2 * nn (radius b) (g n) r) := by
        rw [← integral_neg]
        refine integral_mono i3.neg ((i1.const_mul _).add (i2.const_mul _)) fun r => ?_
        show -(χ r * (q r * y r) * z n r) ≤ 1 / 2 * (χ r * (q r * y r ^ 2)) +
          1 / 2 * nn (radius b) (g n) r
        have h2 : 0 ≤ χ r * q r * (y r + z n r) ^ 2 :=
          mul_nonneg (mul_nonneg (χ0 r) (q0 r)) (sq_nonneg _)
        have h3 : χ r * (q r * z n r ^ 2) ≤ 1 * (q r * z n r ^ 2) :=
          mul_le_mul_of_nonneg_right (χ1 r) (mul_nonneg (q0 r) (sq_nonneg _))
        nlinarith [hz n r]
      rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
        integral_const_mul] at h1
      linarith [hM n]
    have b2 := le_of_tendsto' hl.neg b1
    rw [neg_neg] at b2
    linarith
  have w0 : ∀ r, 0 ≤ w r := fun r => by
    rw [wm]
    have := (a_pos hb r).le
    have := mul_nonneg this (mul_self_nonneg (deriv (radius b) r / radius b r))
    linarith
  have bd : ∀ χ, Ts χ → (∀ r, 0 ≤ χ r) → (∀ r, χ r ≤ 1) →
      ∫ r, χ r * (w r * deriv f r ^ 2 + radius b r * deriv (deriv f) r ^ 2) ≤ 2 * M0 := by
    intro χ hχ χ0 χ1
    have r1 := ls χ hχ χ0 χ1 w (deriv f) sw.continuous sf1.continuous w0 (fun n => deriv (g n))
      (fun n => (hg n).d.1.continuous) (fun n r => by
        rw [wm]
        unfold nn
        have := (a_pos hb r).le
        nlinarith [mul_nonneg this (sq_nonneg (g n r)),
          mul_nonneg this (sq_nonneg (deriv (deriv (g n)) r))]) (by
        obtain ⟨-, R, hR, hz⟩ := id hχ
        have L := ilim (ψ := fun r => χ r * (w r * deriv f r))
          (hχ.1.continuous.mul (sw.continuous.mul sf1.continuous))
          (fun r hr => by
            show χ r * _ = 0
            rw [hz r hr, zero_mul]) (fun n => (hg n).d.1.continuous) cd (V1 R)
        refine L.trans (le_of_eq (congrArg _ ?_))
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun r => ?_)
        show χ r * (w r * deriv f r) * d r = -(χ r * (w r * deriv f r ^ 2))
        rw [df1]
        ring)
    have r2 := ls χ hχ χ0 χ1 (radius b) (deriv (deriv f)) ca sf2.continuous
      (fun r => (a_pos hb r).le) (fun n => deriv (deriv (g n)))
      (fun n => (hg n).d.d.1.continuous) (fun n r => by
        unfold nn
        have := (a_pos hb r).le
        nlinarith [mul_nonneg this (sq_nonneg (g n r)), mul_nonneg this (sq_nonneg (deriv (g n) r)),
          mul_nonneg this (sq_nonneg (deriv (radius b) r / radius b r * deriv (g n) r))]) (by
        let G : ℝ → ℝ := fun r => χ r * (radius b r * deriv (deriv f) r)
        have sG : ContDiff ℝ smooth G := hχ.1.mul (sa.mul sf2)
        have tG : Ts G := by
          obtain ⟨-, R, hR, hz⟩ := id hχ
          exact ⟨sG, R, hR, fun r hr => by
            show χ r * _ = 0
            rw [hz r hr, zero_mul]⟩
        obtain ⟨-, R, hR, hz⟩ := id tG.d
        have L := (ilim tG.d.1.continuous hz (fun n => (hg n).d.1.continuous) cd (V1 R)).neg
        have e1 : ∀ n, -∫ r, deriv G r * deriv (g n) r = ∫ r, G r * deriv (deriv (g n)) r :=
          fun n => by
            rw [tG.ibp (dd (hg n).d.1) (hg n).d.d.1.continuous, neg_neg]
        have e2 : -∫ r, deriv G r * d r = -∫ r, χ r * (radius b r * deriv (deriv f) r ^ 2) := by
          have h1 := tG.ibp (dd sf1) sf2.continuous
          have h2 : ∫ r, deriv G r * d r = -∫ r, deriv G r * deriv f r := by
            rw [← integral_neg, df1]
            exact integral_congr_ae (ae_of_all _ fun r => by ring)
          rw [h2, h1, neg_neg]
          refine congrArg _ (integral_congr_ae (ae_of_all _ fun r => ?_))
          show χ r * (radius b r * deriv (deriv f) r) * deriv (deriv f) r = _
          ring
        rw [e2] at L
        exact L.congr e1)
    have e : ∫ r, χ r * (w r * deriv f r ^ 2 + radius b r * deriv (deriv f) r ^ 2) =
        (∫ r, χ r * (w r * deriv f r ^ 2)) + ∫ r, χ r * (radius b r * deriv (deriv f) r ^ 2) := by
      have j1 : Integrable fun r => χ r * (w r * deriv f r ^ 2) :=
        hχ.mi (sw.continuous.mul (sf1.continuous.pow 2))
      have j2 : Integrable fun r => χ r * (radius b r * deriv (deriv f) r ^ 2) :=
        hχ.mi (ca.mul (sf2.continuous.pow 2))
      exact I2 j1 j2 fun r => mul_add _ _ _
    rw [e]
    linarith
  have cH : Continuous fun r => w r * deriv f r ^ 2 + radius b r * deriv (deriv f) r ^ 2 :=
    (sw.continuous.mul (sf1.continuous.pow 2)).add (ca.mul (sf2.continuous.pow 2))
  have H0 : ∀ r, 0 ≤ w r * deriv f r ^ 2 + radius b r * deriv (deriv f) r ^ 2 := fun r =>
    add_nonneg (mul_nonneg (w0 r) (sq_nonneg _)) (mul_nonneg (a_pos hb r).le (sq_nonneg _))
  have iH : Integrable fun r => w r * deriv f r ^ 2 + radius b r * deriv (deriv f) r ^ 2 := by
    refine integrable_of_intervalIntegral_norm_bounded (l := atTop) (a := fun n : ℕ => -(n : ℝ))
      (b := fun n : ℕ => (n : ℝ)) (2 * M0) (fun n => cH.integrableOn_Ioc)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
      (Eventually.of_forall fun n => ?_)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨χ, hχ, χ0, χ1, χn⟩ := cutoff hn
    refine le_trans ?_ (bd χ hχ χ0 χ1)
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_))
      (setIntegral_le_integral (hχ.mi cH) (ae_of_all _ fun r => mul_nonneg (χ0 r) (H0 r)))
    show ‖_‖ = χ r * _
    rw [Real.norm_of_nonneg (H0 r), χn r (abs_le.2 ⟨hr.1.le, hr.2⟩), one_mul]
  have fb : ∃ B : ℝ, ∀ r, |f r| ≤ B := by
    obtain ⟨n0, h0⟩ := V0 1 one_pos
    refine ⟨2 + 10 * ∫ r, (|deriv (radius b) r| * |deriv (g n0) r| +
      radius b r * |deriv (deriv (g n0)) r|), fun r => ?_⟩
    have h1 := abs_le.1 (h0 n0 le_rfl r)
    have h2 := abs_le.1 (sup _ (hg n0) r)
    rw [hf]
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  obtain ⟨B, hB⟩ := fb
  have iF : Integrable fun r => radius b r * f r ^ 2 := by
    refine ((a_int hb).mul_const (B ^ 2)).mono' (ca.mul (sf.continuous.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun r => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (a_pos hb r).le (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (a_pos hb r).le
    rw [← sq_abs (f r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB r) 2
  refine ⟨f, sf, ?_, T1, T2, fun φ hφ => ?_⟩
  · refine (iF.add iH).congr (ae_of_all _ fun r => ?_)
    show radius b r * f r ^ 2 + (w r * deriv f r ^ 2 + radius b r * deriv (deriv f) r ^ 2) =
      radius b r * ((f r) ^ 2 + (deriv f r) ^ 2 + (deriv (deriv f) r) ^ 2 +
        (deriv (radius b) r / radius b r * deriv f r) ^ 2)
    rw [wm]
    ring
  · have E0 := WE φ hφ
    have h1 := hφ.d
    have h2 := hφ.d.d
    have cc : Continuous fun r => deriv (radius b) r * deriv f r + radius b r * deriv (deriv f) r :=
      (sda.continuous.mul sf1.continuous).add (ca.mul sf2.continuous)
    have k1 : ∫ r, deriv (deriv (deriv φ)) r * (radius b r * deriv f r) =
        -∫ r, deriv (deriv φ) r * (deriv (radius b) r * deriv f r +
          radius b r * deriv (deriv f) r) :=
      h2.ibp (G := fun r => radius b r * deriv f r) (fun r => (dd sa r).mul (dd sf1 r)) cc
    have c0 : Continuous fun r => radius b r * f r := ca.mul sf.continuous
    have c1 : Continuous fun r => w r * deriv f r := sw.continuous.mul sf1.continuous
    have c2 : Continuous fun r => radius b r * deriv (deriv f) r := ca.mul sf2.continuous
    have c3 : Continuous fun r => deriv (radius b) r * deriv f r := sda.continuous.mul sf1.continuous
    have k2 : ∫ r, deriv (deriv φ) r * (deriv (radius b) r * deriv f r +
        radius b r * deriv (deriv f) r) = (∫ r, deriv (deriv φ) r * (deriv (radius b) r * deriv f r)) +
          ∫ r, deriv (deriv φ) r * (radius b r * deriv (deriv f) r) :=
      I2 (h2.mi c3) (h2.mi c2) fun r => mul_add _ _ _
    have E1 : (∫ r, φ r * (radius b r * f r)) + (∫ r, deriv φ r * (w r * deriv f r)) -
        (∫ r, deriv (deriv φ) r * (deriv (radius b) r * deriv f r)) -
        ∫ r, deriv (deriv (deriv φ)) r * (radius b r * deriv f r) = 0 := by
      rw [df1, hf]
      exact E0
    have k3 : ∫ r, radius b r * (f r * φ r + deriv f r * deriv φ r +
        deriv (deriv f) r * deriv (deriv φ) r + deriv (radius b) r / radius b r * deriv f r *
          (deriv (radius b) r / radius b r * deriv φ r)) = (∫ r, φ r * (radius b r * f r)) +
            ((∫ r, deriv φ r * (w r * deriv f r)) +
              ∫ r, deriv (deriv φ) r * (radius b r * deriv (deriv f) r)) :=
      I3 (hφ.mi c0) (h1.mi c1) (h2.mi c2) fun r => by
        show _ = φ r * (radius b r * f r) + (deriv φ r * (w r * deriv f r) +
          deriv (deriv φ) r * (radius b r * deriv (deriv f) r))
        rw [wm]
        ring
    rw [k3]
    rw [k1, k2] at E1
    linarith

end lim

/-- Integration in the angle keeps smoothness. -/
theorem par_smooth {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ smooth F) :
    ContDiff ℝ smooth (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), F (r, θ)) := by
  refine contDiff_infty.2 fun k => ?_
  induction k generalizing F with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun r => (par hF r).continuousAt)
  | succ k ih => exact cds (par hF) (ih (dr_smooth hF))

theorem pairing {b : ℝ → ℝ} (hb : Bf b) {f : ℝ → ℝ}
    (h : ∀ φ, Ts φ → ∫ r, radius b r * (f r * φ r + deriv f r * deriv φ r +
      deriv (deriv f) r * deriv (deriv φ) r +
        deriv (radius b) r / radius b r * deriv f r *
          (deriv (radius b) r / radius b r * deriv φ r)) = 0)
    (u : CylinderCoordinates → ℝ) (hu : CompactCylinderTest u) :
    testPairing (radius b) f u = 0 := by
  obtain ⟨us, up, R, hR, uz⟩ := hu
  let U : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), u (r, θ)
  have s1 := dr_smooth us
  have s2 := dr_smooth s1
  have U1 : deriv U = fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), dr u (r, θ) :=
    funext fun r => (par us r).deriv
  have U2 : deriv (deriv U) = fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), dr (dr u) (r, θ) := by
    rw [U1]
    exact funext fun r => (par s1 r).deriv
  have tU : Ts U := ⟨par_smooth us, R, hR, fun r hr => by
    show ∫ θ in (0 : ℝ)..(2 * Real.pi), u (r, θ) = 0
    simp only [fun θ => uz r θ hr]
    exact intervalIntegral.integral_zero⟩
  rw [← h U tU]
  unfold testPairing
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  have cx : Continuous fun θ : ℝ => ((r, θ) : ℝ × ℝ) := continuous_const.prodMk continuous_id
  have t2 := dth_smooth (dth_smooth us)
  have cang : Continuous fun θ : ℝ => angularHessian (radius b) u (r, θ) := by
    show Continuous fun θ : ℝ => dtheta (dtheta u) (r, θ) / (radius b r) ^ 2 +
      deriv (radius b) r / radius b r * dr u (r, θ)
    exact ((t2.continuous.comp cx).div_const _).add (continuous_const.mul (s1.continuous.comp cx))
  have i0 := (continuous_const (y := f r)).mul (us.continuous.comp cx)
  have i1 := (continuous_const (y := deriv f r)).mul (s1.continuous.comp cx)
  have i2 := (continuous_const (y := deriv (deriv f) r)).mul (s2.continuous.comp cx)
  have i3 := (continuous_const (y := deriv (radius b) r / radius b r * deriv f r)).mul cang
  show ∫ θ in (0 : ℝ)..(2 * Real.pi), radius b r *
    (f r * u (r, θ) + deriv f r * dr u (r, θ) + deriv (deriv f) r * dr (dr u) (r, θ) +
      (deriv (radius b) r / radius b r * deriv f r) * angularHessian (radius b) u (r, θ)) = _
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [U2, U1, intervalIntegral.integral_add
      (f := fun θ => f r * u (r, θ) + deriv f r * dr u (r, θ) + deriv (deriv f) r * dr (dr u) (r, θ))
      (g := fun θ => (deriv (radius b) r / radius b r * deriv f r) *
        angularHessian (radius b) u (r, θ))
      (((i0.add i1).add i2).intervalIntegrable _ _) (i3.intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun θ => f r * u (r, θ) + deriv f r * dr u (r, θ))
      (g := fun θ => deriv (deriv f) r * dr (dr u) (r, θ))
      ((i0.add i1).intervalIntegrable _ _) (i2.intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun θ => f r * u (r, θ)) (g := fun θ => deriv f r * dr u (r, θ))
      (i0.intervalIntegrable _ _) (i1.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ang_int us up (radius b) r]

end OMA.Cyl

theorem OMA.solution : type_of% @OMA.S_mo_191706.main := by
  intro H hm h1 hi
  obtain ⟨hb, hge⟩ := OMA.Cyl.scale_facts hm h1 hi
  refine ⟨hb.sm, OMA.Cyl.a_smooth hb, OMA.Cyl.he_smooth hb,
    fun r => ⟨hb.pos r, hge r, hb.le r, hb.d1 r, hb.d2 r⟩, hb.int,
    fun r => ⟨OMA.Cyl.a_pos hb r, OMA.Cyl.a_d1_lt hb r, OMA.Cyl.unit_speed hb r, ?_⟩,
    OMA.Cyl.a_int hb, OMA.Cyl.surf_emb hb, fun p hp => OMA.Cyl.en_low hb hp, ?_⟩
  · have H1 : 0 < H |r| := one_pos.trans_le (h1 _ (abs_nonneg r))
    have b0 := hb.pos r
    have h2 : (OMA.S_mo_191706.scale H r)⁻¹ ≤ H |r| := inv_le_of_inv_le₀ H1 (hge r)
    have h3 := OMA.Cyl.a_d2_le hb r
    have h4 : OMA.S_mo_191706.scale H r ≤ OMA.S_mo_191706.radius (OMA.S_mo_191706.scale H) r := by
      linarith [OMA.Cyl.a_ge hb r]
    unfold OMA.S_mo_191706.gaussianCurvature
    rw [abs_div, abs_neg, abs_of_pos (OMA.Cyl.a_pos hb r), div_le_iff₀ (OMA.Cyl.a_pos hb r)]
    have h5 : 1 ≤ H |r| * OMA.S_mo_191706.scale H r := by
      have := mul_le_mul_of_nonneg_right h2 b0.le
      rwa [inv_mul_cancel₀ b0.ne'] at this
    calc _ ≤ (OMA.S_mo_191706.scale H r)⁻¹ := h3
      _ ≤ H |r| * 1 := by linarith
      _ ≤ H |r| * (H |r| * OMA.S_mo_191706.scale H r) := mul_le_mul_of_nonneg_left h5 H1.le
      _ = (H |r|) ^ 2 * OMA.S_mo_191706.scale H r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  · obtain ⟨f, sf, fe, t1, t2, hφ⟩ := OMA.Cyl.exists_f hb
    exact ⟨f, sf, fe, t1, t2, OMA.Cyl.pairing hb hφ⟩
