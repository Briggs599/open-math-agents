import OMAStatements.S_mo_163495
import Mathlib

namespace OMA.mo_163495_proof

open MeasureTheory Set Topology Filter Metric OMA.S_mo_163495
open scoped ContDiff ENNReal Convolution

/-! ### Interior balls -/

theorem interior_ball {n : ℕ} {Ω : Set (Eucl n)} {x₀ : Eucl n} {ρ : Eucl n → ℝ}
    (h : IsDefiningAt Ω x₀ ρ) :
    ∃ R > 0, ∀ x : Eucl n,
      dist x (x₀ + R • (‖gradient ρ x₀‖⁻¹ • gradient ρ x₀)) ≤ R → x ≠ x₀ → x ∈ Ω := by
  set g := gradient ρ x₀ with hgdef
  have hg : 0 < ‖g‖ := norm_pos_iff.2 h.gradient_ne
  set ν := ‖g‖⁻¹ • g with hν
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg.ne']
  have hgν : ∀ v : Eucl n, inner ℝ g v = ‖g‖ * inner ℝ v ν := by
    intro v
    rw [hν, real_inner_smul_right, real_inner_comm, ← mul_assoc, mul_inv_cancel₀ hg.ne',
      one_mul]
  have hfd : ∀ v : Eucl n, fderiv ℝ ρ x₀ v = inner ℝ g v := by
    intro v
    rw [hgdef]
    unfold gradient
    exact (InnerProductSpace.toDual_symm_apply).symm
  have hd : Differentiable ℝ ρ := (contDiff_infty_iff_fderiv.1 h.smooth).1
  have hC1 : ContDiff ℝ 1 (fderiv ℝ ρ) :=
    ((contDiff_infty_iff_fderiv.1 h.smooth).2).of_le (by exact_mod_cast le_top)
  obtain ⟨K, s, hs, hK⟩ := hC1.contDiffAt (x := x₀) |>.exists_lipschitzOnWith
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem hs h.local_eq)
  have hKn : (0 : ℝ) ≤ K := K.2
  have taylor : ∀ x ∈ ball x₀ r,
      |ρ x - inner ℝ g (x - x₀)| ≤ K * ‖x - x₀‖ * ‖x - x₀‖ := by
    intro x hx
    have hsub : closedBall x₀ ‖x - x₀‖ ⊆ ball x₀ r := by
      intro z hz
      have h1 : dist z x₀ ≤ ‖x - x₀‖ := hz
      have h2 : dist x x₀ < r := hx
      rw [dist_eq_norm] at h2
      exact lt_of_le_of_lt h1 h2
    have := (convex_closedBall x₀ ‖x - x₀‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := ρ) (f' := fderiv ℝ ρ) (φ := fderiv ℝ ρ x₀) (C := K * ‖x - x₀‖)
      (x := x₀) (y := x)
      (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => by
        have h1 := hK.dist_le_mul z (hrs (hsub hz)).1 x₀ (hrs (mem_ball_self hr)).1
        rw [dist_eq_norm] at h1
        have h2 : dist z x₀ ≤ ‖x - x₀‖ := hz
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hKn))
      (mem_closedBall_self (norm_nonneg _))
      (by rw [mem_closedBall, dist_eq_norm])
    rw [hfd, h.zero, sub_zero, Real.norm_eq_abs] at this
    exact this
  set R := min (r / 4) (‖g‖ / (4 * (K + 1))) with hR
  have hR0 : 0 < R := lt_min (by positivity) (by positivity)
  have hR1 : R ≤ r / 4 := min_le_left _ _
  have hR2 : R ≤ ‖g‖ / (4 * (K + 1)) := min_le_right _ _
  have hR3 : R * (4 * (K + 1)) ≤ ‖g‖ := (le_div_iff₀ (by positivity)).1 hR2
  refine ⟨R, hR0, fun x hx hne => ?_⟩
  set a := ‖x - x₀‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hx' : ‖(x - x₀) - R • ν‖ ≤ R := by
    have : (x - x₀) - R • ν = x - (x₀ + R • ν) := by abel
    rw [this, ← dist_eq_norm]
    exact hx
  have hRν : ‖R • ν‖ = R := by rw [norm_smul, hν1, mul_one, Real.norm_of_nonneg hR0.le]
  have ha2 : a ≤ 2 * R := by
    have : a ≤ ‖(x - x₀) - R • ν‖ + ‖R • ν‖ := by
      have := norm_add_le ((x - x₀) - R • ν) (R • ν)
      rwa [sub_add_cancel] at this
    linarith
  have hsq : a ^ 2 ≤ 2 * R * inner ℝ (x - x₀) ν := by
    have h1 := norm_sub_sq_real (x - x₀) (R • ν)
    rw [real_inner_smul_right, hRν] at h1
    have h2 : ‖(x - x₀) - R • ν‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx' 2
    rw [h1] at h2
    nlinarith
  have hxr : x ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have ht := (abs_le.1 (taylor x hxr)).1
  rw [hgν] at ht
  have key : 0 < ρ x := by
    have h1 : R * (4 * (K + 1)) * inner ℝ (x - x₀) ν ≤ ‖g‖ * inner ℝ (x - x₀) ν := by
      refine mul_le_mul_of_nonneg_right hR3 ?_
      by_contra hneg
      push Not at hneg
      nlinarith [mul_neg_of_pos_of_neg hR0 hneg]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * (K + 1)),
      mul_pos ha0 ha0, mul_nonneg hKn (mul_pos ha0 ha0).le]
  exact (hrs hxr).2.2 key

/-! ### Smooth approximation and integration by parts -/

theorem zero_off {n : ℕ} {φ : Eucl n → ℝ} {K : Set (Eucl n)} (h : tsupport φ ⊆ K) {x : Eucl n}
    (hx : x ∉ K) : φ x = 0 ∧ ∀ v, fderiv ℝ φ x v = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport fun h' => hx (h h'), fun v => ?_⟩
  have : fderiv ℝ φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => hx (h (tsupport_fderiv_subset ℝ h'))
  rw [this]
  rfl

theorem mollify {n : ℕ} {Ω : Set (Eucl n)} (hΩ : IsOpen Ω) {φ : Eucl n → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∃ K, IsCompact K ∧ K ⊆ Ω ∧ tsupport φ ⊆ K ∧ ∀ ε > 0, ∃ ψ : Eucl n → ℝ,
      ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ K ∧ (∀ x, |ψ x - φ x| ≤ ε) ∧
      ∀ x v, |fderiv ℝ ψ x v - fderiv ℝ φ x v| ≤ ε * ‖v‖ := by
  obtain ⟨δ, hδ, hδΩ⟩ := hc.isCompact.exists_cthickening_subset_open hΩ hs
  refine ⟨cthickening δ (tsupport φ), hc.isCompact.cthickening, hδΩ,
    self_subset_cthickening _, ?_⟩
  intro ε hε
  have hcd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hcs : HasCompactSupport (fderiv ℝ φ) := hc.fderiv ℝ
  have u1 := hc.uniformContinuous_of_continuous hφ.continuous
  have u2 := hcs.uniformContinuous_of_continuous hcd
  obtain ⟨η₁, hη₁, h1⟩ := Metric.uniformContinuous_iff.1 u1 ε hε
  obtain ⟨η₂, hη₂, h2⟩ := Metric.uniformContinuous_iff.1 u2 ε hε
  set r := min δ (min η₁ η₂) with hr
  have hr0 : 0 < r := lt_min hδ (lt_min hη₁ hη₂)
  have hrδ : r ≤ δ := min_le_left _ _
  have hr1 : r ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr2 : r ≤ η₂ := (min_le_right _ _).trans (min_le_right _ _)
  let χ : ContDiffBump (0 : Eucl n) := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  have hχ : LocallyIntegrable (χ.normed volume) (volume : Measure (Eucl n)) :=
    χ.continuous_normed.locallyIntegrable
  have hder : ∀ x v, fderiv ℝ
      ((χ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x v =
      ((χ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun a => fderiv ℝ φ a v)) x := by
    intro x v
    rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hχ hφ x).fderiv]
    exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hχ hcs hcd x v
  refine ⟨(χ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ, ?_, ?_, ?_, ?_⟩
  · exact χ.hasCompactSupport_normed.contDiff_convolution_left _ χ.contDiff_normed
      hφ.continuous.locallyIntegrable
  · refine closure_minimal ?_ isClosed_cthickening
    refine (support_convolution_subset _).trans ?_
    rw [χ.support_normed_eq]
    rintro x ⟨a, ha, b, hb, rfl⟩
    refine mem_cthickening_of_dist_le _ b _ _ (subset_tsupport _ hb) ?_
    have hal : ‖a‖ < r := mem_ball_zero_iff.1 ha
    have : dist (a + b) b = ‖a‖ := by rw [dist_eq_norm, add_sub_cancel_right]
    simp only [this]
    exact hal.le.trans hrδ
  · intro x
    have := χ.dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := ε) (g := φ)
      hφ.continuous.aestronglyMeasurable (fun y hy => by
        have hy' : dist y x < r := hy
        exact (h1 (hy'.trans_le hr1)).le)
    rwa [Real.dist_eq] at this
  · intro x v
    rw [hder]
    have := χ.dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := ε * ‖v‖)
      (g := fun a => fderiv ℝ φ a v)
      (hcd.clm_apply continuous_const).aestronglyMeasurable (fun y hy => by
        have hy' : dist y x < r := hy
        have h3 := (h2 (hy'.trans_le hr2)).le
        rw [dist_eq_norm] at h3
        rw [dist_eq_norm, ← ContinuousLinearMap.sub_apply]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
    rwa [Real.dist_eq] at this

theorem integrable_mul {n : ℕ} {h g : Eucl n → ℝ} {K : Set (Eucl n)} (hK : IsCompact K)
    (I : IntegrableOn h K) (hg : Continuous g) (h0 : ∀ x, x ∉ K → g x = 0) :
    Integrable (fun x => h x * g x) := by
  have h1 : IntegrableOn (fun x => h x * g x) K := I.mul_continuousOn hg.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  intro x hx
  by_contra hxK
  exact hx (by simp [h0 x hxK])

theorem density {n : ℕ} {Ω : Set (Eucl n)} (hΩ : IsOpen Ω) {h₁ h₂ : Eucl n → ℝ} (e : Eucl n)
    (I1 : ∀ K, IsCompact K → K ⊆ Ω → IntegrableOn h₁ K)
    (I2 : ∀ K, IsCompact K → K ⊆ Ω → IntegrableOn h₂ K)
    (hsm : ∀ ψ : Eucl n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, (h₁ x * ψ x + h₂ x * fderiv ℝ ψ x e) = 0)
    {φ : Eucl n → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x in Ω, (h₁ x * φ x + h₂ x * fderiv ℝ φ x e) = 0 := by
  obtain ⟨K, hK, hKΩ, hφK, hm⟩ := mollify hΩ hφ hc hs
  have int : ∀ χ : Eucl n → ℝ, ContDiff ℝ 1 χ → tsupport χ ⊆ K →
      Integrable (fun x => h₁ x * χ x + h₂ x * fderiv ℝ χ x e) := by
    intro χ hχ hχK
    exact (integrable_mul hK (I1 K hK hKΩ) hχ.continuous fun x hx => (zero_off hχK hx).1).add
      (integrable_mul hK (I2 K hK hKΩ)
        ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        fun x hx => (zero_off hχK hx).2 e)
  set X := ∫ x in Ω, (h₁ x * φ x + h₂ x * fderiv ℝ φ x e) with hX
  set M := ∫ x in K, (|h₁ x| + |h₂ x| * ‖e‖) with hM
  have hM0 : 0 ≤ M := setIntegral_nonneg hK.measurableSet fun x _ => by positivity
  have IM : IntegrableOn (fun x => |h₁ x| + |h₂ x| * ‖e‖) K :=
    (I1 K hK hKΩ).abs.add ((I2 K hK hKΩ).abs.mul_const _)
  have key : ∀ ε > 0, |X| ≤ ε * M := by
    intro ε hε
    obtain ⟨ψ, hψ, hψK, h1, h2⟩ := hm ε hε
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    have hψc : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport _) hψK
    have z := hsm ψ hψ hψc (hψK.trans hKΩ)
    have e1 : X = ∫ x in Ω, ((h₁ x * φ x + h₂ x * fderiv ℝ φ x e) -
        (h₁ x * ψ x + h₂ x * fderiv ℝ ψ x e)) := by
      rw [integral_sub (int φ hφ hφK).integrableOn (int ψ hψ1 hψK).integrableOn, z, sub_zero]
    have e2 : X = ∫ x in K, ((h₁ x * φ x + h₂ x * fderiv ℝ φ x e) -
        (h₁ x * ψ x + h₂ x * fderiv ℝ ψ x e)) := by
      rw [e1]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hKΩ ?_
      intro x hx
      rw [(zero_off hφK hx.2).1, (zero_off hφK hx.2).2, (zero_off hψK hx.2).1,
        (zero_off hψK hx.2).2]
      ring
    rw [e2, ← Real.norm_eq_abs, hM, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (IM.const_mul ε) (ae_of_all _ fun x => ?_)
    have a1 := h1 x
    have a2 := h2 x e
    have e3 : (h₁ x * φ x + h₂ x * fderiv ℝ φ x e) - (h₁ x * ψ x + h₂ x * fderiv ℝ ψ x e) =
        -(h₁ x * (ψ x - φ x) + h₂ x * (fderiv ℝ ψ x e - fderiv ℝ φ x e)) := by ring
    rw [e3, norm_neg, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have b1 := mul_le_mul_of_nonneg_left a1 (abs_nonneg (h₁ x))
    have b2 := mul_le_mul_of_nonneg_left a2 (abs_nonneg (h₂ x))
    linarith
  by_contra hne
  have hpos : 0 < |X| := abs_pos.2 hne
  have h3 := key (|X| / (2 * (M + 1))) (by positivity)
  have h4 : |X| / (2 * (M + 1)) * M ≤ |X| / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

theorem int_fderiv_zero {n : ℕ} {f : Eucl n → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : Eucl n) : ∫ x, fderiv ℝ f x v = 0 := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcont : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable (fun x => fderiv ℝ f x v) :=
    hcont.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have i2 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Eucl n))) (f := fun _ : Eucl n => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa using i1) (by simpa using i2)
    (fun x _ => differentiableAt_const _) (fun x _ => hd x)
  simpa using h

theorem contDiffOn_of {n : ℕ} {Ω : Set (Eucl n)} (hΩ : IsOpen Ω) {u : Eucl n → ℝ}
    {du : Eucl n → (Eucl n →L[ℝ] ℝ)} (hd : ∀ x ∈ Ω, HasFDerivAt u (du x) x)
    (hcont : ContinuousOn du Ω) : ContDiffOn ℝ 1 u Ω := by
  have h : ContDiffOn ℝ (0 + 1) u Ω := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hΩ).2 ⟨?_, by simp, ?_⟩
    · exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · exact contDiffOn_zero.2 (hcont.congr fun x hx => (hd x hx).fderiv)
  rwa [zero_add] at h

/-- Integration by parts for a function that is `C¹` on `Ω` and a `C¹` test function. -/
theorem ibp {n : ℕ} {Ω : Set (Eucl n)} (hΩ : IsOpen Ω) {u : Eucl n → ℝ}
    {du : Eucl n → (Eucl n →L[ℝ] ℝ)} (hd : ∀ x ∈ Ω, HasFDerivAt u (du x) x)
    (hcont : ContinuousOn du Ω) {χ : Eucl n → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (e : Eucl n) :
    ∫ x in Ω, du x e * χ x = -∫ x in Ω, u x * fderiv ℝ χ x e := by
  have hu1 := contDiffOn_of hΩ hd hcont
  set f : Eucl n → ℝ := fun x => u x * χ x with hf
  have hfs : tsupport f ⊆ tsupport χ := tsupport_mul_subset_right
  have hf1 : ContDiff ℝ 1 f := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ Ω
    · exact (hu1.contDiffAt (hΩ.mem_nhds hx)).mul hχ.contDiffAt
    · have h0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with y hy
      simp [hf, hy]
  have hfc : HasCompactSupport f := hc.of_isClosed_subset (isClosed_tsupport _) hfs
  have hz := int_fderiv_zero hf1 hfc e
  have hK := hc.isCompact
  have Iu : IntegrableOn u (tsupport χ) :=
    (hu1.continuousOn.mono hs).integrableOn_compact hK
  have Id : IntegrableOn (fun x => du x e) (tsupport χ) :=
    ((hcont.clm_apply continuousOn_const).mono hs).integrableOn_compact hK
  have J1 : Integrable (fun x => du x e * χ x) :=
    integrable_mul hK Id hχ.continuous fun x hx => (zero_off subset_rfl hx).1
  have J2 : Integrable (fun x => u x * fderiv ℝ χ x e) :=
    integrable_mul hK Iu ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      fun x hx => (zero_off subset_rfl hx).2 e
  have hsum : ∫ x in Ω, (du x e * χ x + u x * fderiv ℝ χ x e) = 0 := by
    rw [← hz, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (fun x hx => (zero_off (hfs.trans hs) hx).2 e)]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    have h1 : HasFDerivAt f (u x • fderiv ℝ χ x + χ x • du x) x :=
      (hd x hx).mul ((hχ.differentiable one_ne_zero x).hasFDerivAt)
    simp only [h1.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    ring
  rw [integral_add J1.integrableOn J2.integrableOn] at hsum
  linarith

/-- The weak second derivative tested against a `C¹` function. -/
theorem weak_C1 {n : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {Ω : Set (Eucl n)} (hΩ : IsOpen Ω)
    {U : LpOn p Ω} {D : Fin n → LpOn p Ω} {H : Fin n → Fin n → LpOn p Ω} (hW : IsW2 Ω U D H)
    {u : Eucl n → ℝ} {du : Eucl n → (Eucl n →L[ℝ] ℝ)} (hu : IsC1Rep Ω U u du) (i : Fin n)
    {φ : Eucl n → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    Integrable (fun x => H i i x * φ x) (volume.restrict Ω) ∧
    Integrable (fun x => du x (basisVec i) * fderiv ℝ φ x (basisVec i)) (volume.restrict Ω) ∧
    ∫ x in Ω, H i i x * φ x =
      -∫ x in Ω, du x (basisVec i) * fderiv ℝ φ x (basisVec i) := by
  have hd : ∀ x ∈ Ω, HasFDerivAt u (du x) x := fun x hx =>
    (hu.hasDeriv x (subset_closure hx)).hasFDerivAt
      (mem_of_superset (hΩ.mem_nhds hx) subset_closure)
  have hcont : ContinuousOn du Ω := hu.deriv_cont.mono subset_closure
  have I1 : ∀ K, IsCompact K → K ⊆ Ω → IntegrableOn (fun x => H i i x) K := by
    intro K hK hKΩ
    have := ((Lp.memLp (H i i)).locallyIntegrable hp.out).integrableOn_isCompact hK
    rwa [IntegrableOn, Measure.restrict_restrict_of_subset hKΩ] at this
  have I2 : ∀ K, IsCompact K → K ⊆ Ω → IntegrableOn (fun x => du x (basisVec i)) K :=
    fun K hK hKΩ =>
      ((hcont.clm_apply continuousOn_const).mono hKΩ).integrableOn_compact hK
  have J : ∀ χ : Eucl n → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
      Integrable (fun x => H i i x * χ x) (volume.restrict Ω) ∧
      Integrable (fun x => du x (basisVec i) * fderiv ℝ χ x (basisVec i))
        (volume.restrict Ω) := by
    intro χ h1 h2 h3
    refine ⟨(integrable_mul h2.isCompact (I1 _ h2.isCompact h3) h1.continuous
      fun x hx => (zero_off subset_rfl hx).1).integrableOn, ?_⟩
    exact (integrable_mul h2.isCompact (I2 _ h2.isCompact h3)
      ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      fun x hx => (zero_off subset_rfl hx).2 _).integrableOn
  refine ⟨(J φ hφ hc hs).1, (J φ hφ hc hs).2, ?_⟩
  have main := density hΩ (h₁ := fun x => H i i x) (h₂ := fun x => du x (basisVec i))
    (basisVec i) I1 I2 ?_ hφ hc hs
  · rw [integral_add (J φ hφ hc hs).1 (J φ hφ hc hs).2] at main
    linarith
  · intro ψ hψ hψc hψs
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    have hχ : ContDiff ℝ ∞ (fun x => fderiv ℝ ψ x (basisVec i)) :=
      ((contDiff_infty_iff_fderiv.1 hψ).2).clm_apply contDiff_const
    have hχc : HasCompactSupport (fun x => fderiv ℝ ψ x (basisVec i)) :=
      hψc.fderiv_apply ℝ _
    have hχs : tsupport (fun x => fderiv ℝ ψ x (basisVec i)) ⊆ Ω :=
      (tsupport_fderiv_apply_subset ℝ _).trans hψs
    have h2 := hW.second i i ψ hψ hψc hψs
    have h1 := hW.first i _ hχ hχc hχs
    have h3 := ibp hΩ hd hcont (hχ.of_le (by exact_mod_cast le_top)) hχc hχs (basisVec i)
    have h4 : ∫ x in Ω, U x * fderiv ℝ (fun x => fderiv ℝ ψ x (basisVec i)) x (basisVec i) =
        ∫ x in Ω, u x * fderiv ℝ (fun x => fderiv ℝ ψ x (basisVec i)) x (basisVec i) :=
      integral_congr_ae (hu.ae_eq.mono fun x hx => by simp only [hx])
    rw [integral_add (J ψ hψ1 hψc hψs).1 (J ψ hψ1 hψc hψs).2]
    linarith

/-! ### The truncation -/

theorem hasDerivAt_q (s : ℝ) : HasDerivAt (fun s : ℝ => (min s 0) ^ 2) (2 * min s 0) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · have e : (fun s : ℝ => (min s 0) ^ 2) =ᶠ[𝓝 s] fun s => s ^ 2 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [min_eq_left (le_of_lt ht)]
    rw [min_eq_left h.le]
    have := (hasDerivAt_pow 2 s).congr_of_eventuallyEq e
    simpa using this
  · subst h
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_pow_id one_lt_two)
    refine Asymptotics.isBigO_of_le _ fun t => ?_
    simp only [zero_add, min_self, mul_zero, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rcases le_total t 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, norm_zero]
      exact norm_nonneg _
  · have e : (fun s : ℝ => (min s 0) ^ 2) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      rw [min_eq_right (le_of_lt ht)]
      norm_num
    rw [min_eq_right h.le, mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq e

theorem contDiff_q : ContDiff ℝ 1 (fun s : ℝ => (min s 0) ^ 2) := by
  refine contDiff_one_iff_deriv.2 ⟨fun s => (hasDerivAt_q s).differentiableAt, ?_⟩
  have : deriv (fun s : ℝ => (min s 0) ^ 2) = fun s => 2 * min s 0 :=
    funext fun s => (hasDerivAt_q s).deriv
  rw [this]
  exact continuous_const.mul (continuous_id.min continuous_const)

theorem conv (a b : ℝ) :
    -(min b 0) ^ 3 + (min a 0) ^ 3 ≤ -3 * (min b 0) ^ 2 * (b - a) := by
  have h1 : (min b 0) ^ 2 * b = (min b 0) ^ 3 := by
    rcases le_total b 0 with h | h
    · rw [min_eq_left h]
      ring
    · rw [min_eq_right h]
      ring
  have hA : min a 0 ≤ a := min_le_left _ _
  have hA0 : min a 0 ≤ 0 := min_le_right _ _
  have hB0 : min b 0 ≤ 0 := min_le_right _ _
  generalize min a 0 = A at *
  generalize min b 0 = B at *
  have h2 := mul_nonneg (sq_nonneg B) (sub_nonneg.2 hA)
  have h3 := mul_nonneg (sq_nonneg (A - B)) (by linarith : 0 ≤ -(A + 2 * B))
  nlinarith

theorem testfun {n : ℕ} {A : Set (Eucl n)} (hA : IsOpen A) (hAc : IsCompact (closure A))
    {w : Eucl n → ℝ} (hw1 : ContDiffOn ℝ 1 w A) (hwc : ContinuousOn w (closure A))
    (hbd : ∀ x ∈ closure A, x ∉ A → 0 ≤ w x) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (A.indicator fun x => -3 * (min (w x + δ) 0) ^ 2) ∧
    HasCompactSupport (A.indicator fun x => -3 * (min (w x + δ) 0) ^ 2) ∧
    tsupport (A.indicator fun x => -3 * (min (w x + δ) 0) ^ 2) ⊆ A ∧
    ∀ x ∈ A, ∀ v, fderiv ℝ (A.indicator fun x => -3 * (min (w x + δ) 0) ^ 2) x v =
      -6 * min (w x + δ) 0 * fderiv ℝ w x v := by
  set φ : Eucl n → ℝ := A.indicator fun x => -3 * (min (w x + δ) 0) ^ 2 with hφ
  have ev : ∀ x, x ∉ A → φ =ᶠ[𝓝 x] 0 := by
    intro x hxA
    by_cases hx : x ∈ closure A
    · have h1 : ∀ᶠ z in 𝓝[closure A] x, -δ < w z :=
        Filter.Tendsto.eventually_const_lt (by linarith [hbd x hx hxA]) (hwc x hx)
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with z hz
      by_cases hzA : z ∈ A
      · have h2 : 0 ≤ w z + δ := by linarith [hz (subset_closure hzA)]
        simp [hφ, indicator_of_mem hzA, min_eq_right h2]
      · simp [hφ, indicator_of_notMem hzA]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with z hz
      have hzA : z ∉ A := fun h => hz (subset_closure h)
      simp [hφ, indicator_of_notMem hzA]
  have near : ∀ x ∈ A, φ =ᶠ[𝓝 x] fun x => -3 * (min (w x + δ) 0) ^ 2 := by
    intro x hx
    filter_upwards [hA.mem_nhds hx] with z hz
    simp only [hφ, indicator_of_mem hz]
  have ts : tsupport φ ⊆ A := fun x hx => by
    by_contra h
    exact (notMem_tsupport_iff_eventuallyEq.2 (ev x h)) hx
  refine ⟨?_, hAc.of_isClosed_subset (isClosed_tsupport _) (ts.trans subset_closure), ts, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ A
    · have h1 : ContDiffAt ℝ 1 (fun x => w x + δ) x :=
        (hw1.contDiffAt (hA.mem_nhds hx)).add contDiffAt_const
      have h2 : ContDiffAt ℝ 1 (fun x => (min (w x + δ) 0) ^ 2) x :=
        ContDiffAt.comp (g := fun s : ℝ => (min s 0) ^ 2) x contDiff_q.contDiffAt h1
      exact (contDiffAt_const.mul h2).congr_of_eventuallyEq (near x hx)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (ev x hx)
  · intro x hx v
    have h1 : HasFDerivAt (fun x => w x + δ) (fderiv ℝ w x) x :=
      (((hw1.contDiffAt (hA.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt).add_const δ
    have h2 : HasFDerivAt (fun x => (min (w x + δ) 0) ^ 2)
        ((2 * min (w x + δ) 0) • fderiv ℝ w x) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ => (min s 0) ^ 2) x (hasDerivAt_q (w x + δ)) h1
    have h3 := (h2.const_mul (-3)).congr_of_eventuallyEq (near x hx)
    rw [h3.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

theorem mono_back {F : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀) (hF : ContinuousOn F (Icc 0 t₀))
    (h : ∀ t ∈ Ioc 0 t₀, ∀ r > 0, ∀ᶠ s in 𝓝[<] t, F t - F s ≤ r * (t - s)) : F t₀ ≤ F 0 := by
  have hm : MapsTo (fun τ : ℝ => t₀ - τ) (Icc 0 t₀) (Icc 0 t₀) := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hc : ContinuousOn (fun τ => -F (t₀ - τ)) (Icc 0 t₀) :=
    (hF.comp (continuous_const.sub continuous_id).continuousOn hm).neg
  have key := image_le_of_liminf_slope_right_le_deriv_boundary (f := fun τ => -F (t₀ - τ))
    (a := 0) (b := t₀) hc (B := fun _ => -F t₀) (B' := fun _ => 0) (by simp)
    continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) ?_
    (right_mem_Icc.2 ht₀.le)
  · simp only [sub_self] at key
    linarith
  · intro x hx r hr
    have ht : t₀ - x ∈ Ioc 0 t₀ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 := h _ ht (r / 2) (half_pos hr)
    have h2 : Tendsto (fun z : ℝ => t₀ - z) (𝓝[>] x) (𝓝[<] (t₀ - x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.sub continuous_id).tendsto x).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have : x < z := hz
        simp only [mem_Iio]
        linarith
    refine Eventually.frequently ?_
    filter_upwards [h2.eventually h1, self_mem_nhdsWithin] with z hz hzx
    have hzx' : 0 < z - x := sub_pos.2 hzx
    rw [slope_def_field, div_lt_iff₀ hzx']
    have : t₀ - x - (t₀ - z) = z - x := by ring
    rw [this] at hz
    nlinarith

theorem pairing {n : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {Ω : Set (Eucl n)} {φ : Eucl n → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ l : LpOn p Ω →L[ℝ] ℝ, ∀ f, l f = ∫ x in Ω, f x * φ x := by
  haveI h1 : ENNReal.HolderConjugate p (1 - p⁻¹)⁻¹ := by
    rw [ENNReal.holderConjugate_iff, inv_inv]
    exact add_tsub_cancel_of_le (ENNReal.inv_le_one.2 hp.out)
  haveI h2 : Fact (1 ≤ (1 - p⁻¹)⁻¹) := ⟨ENNReal.one_le_inv.2 tsub_le_self⟩
  have hm : MemLp φ (1 - p⁻¹)⁻¹ (volume.restrict Ω) := hφ.memLp_of_hasCompactSupport hc
  refine ⟨((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict Ω) p
    (1 - p⁻¹)⁻¹).flip (hm.toLp φ), fun f => ?_⟩
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae (hm.coeFn_toLp.mono fun x hx => ?_)
  simp only [ContinuousLinearMap.mul_apply', hx]

/-! ### The comparison principle -/

theorem core {n : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {Ω A : Set (Eucl n)} (hΩ : IsOpen Ω)
    (hA : IsOpen A) (hAΩ : A ⊆ Ω) (hAc : IsCompact (closure A)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {U Ut : ℝ → LpOn p Ω} (hU : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt U (Ut t) (Icc 0 t₀) t)
    {u : ℝ → Eucl n → ℝ} (hrep : ∀ t ∈ Icc 0 t₀, ∀ᵐ x ∂(volume.restrict Ω), U t x = u t x)
    {a a' : ℝ → ℝ} {b : Eucl n → ℝ} {k : ℝ} (ha : ∀ t, HasDerivAt a (a' t) t)
    (hb : ContDiff ℝ 1 b)
    (huc : ContinuousOn (fun q : ℝ × Eucl n => u q.1 q.2) (Icc 0 t₀ ×ˢ closure A))
    (hu1 : ∀ t ∈ Icc 0 t₀, ContDiffOn ℝ 1 (u t) A)
    (h0 : ∀ x ∈ A, a 0 * b x - k ≤ u 0 x)
    (hbd : ∀ t ∈ Icc 0 t₀, ∀ x ∈ closure A, x ∉ A → a t * b x - k ≤ u t x)
    (hineq : ∀ t ∈ Ioc 0 t₀, ∀ φ : Eucl n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ A → (∀ x, φ x ≤ 0) →
      (∀ x ∈ A, 0 ≤ (u t x - (a t * b x - k)) * φ x) →
      (∀ x ∈ A, ∀ v, 0 ≤ (fderiv ℝ (u t) x v - a t * fderiv ℝ b x v) * fderiv ℝ φ x v) →
      (∫ x in Ω, Ut t x * φ x) - a' t * ∫ x in Ω, b x * φ x ≤ 0) :
    ∀ x ∈ A, a t₀ * b x - k ≤ u t₀ x := by
  set w : ℝ → Eucl n → ℝ := fun t x => u t x - (a t * b x - k) with hw
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  have hwC : ContinuousOn (fun q : ℝ × Eucl n => w q.1 q.2) (Icc 0 t₀ ×ˢ closure A) :=
    huc.sub (((hac.comp continuous_fst).mul (hb.continuous.comp continuous_snd)).sub
      continuous_const).continuousOn
  have slice : ∀ f : ℝ → Eucl n → ℝ,
      ContinuousOn (fun q : ℝ × Eucl n => f q.1 q.2) (Icc 0 t₀ ×ˢ closure A) →
      (∀ t ∈ Icc 0 t₀, ContinuousOn (f t) (closure A)) ∧
      ∀ x ∈ closure A, ContinuousOn (fun t => f t x) (Icc 0 t₀) := by
    intro f hf
    refine ⟨fun t ht => ?_, fun x hx => ?_⟩
    · have hc : ContinuousOn (fun x : Eucl n => (t, x)) (closure A) :=
        (continuous_const.prodMk continuous_id).continuousOn
      exact hf.comp hc fun x hx => ⟨ht, hx⟩
    · have hc : ContinuousOn (fun t : ℝ => (t, x)) (Icc 0 t₀) :=
        (continuous_id.prodMk continuous_const).continuousOn
      exact hf.comp hc fun t ht => ⟨ht, hx⟩
  have hwt := (slice w hwC).1
  have hut := (slice u huc).1
  have h0m : (0 : ℝ) ∈ Icc 0 t₀ := ⟨le_rfl, ht₀.le⟩
  have h1m : t₀ ∈ Icc 0 t₀ := ⟨ht₀.le, le_rfl⟩
  haveI hfin : IsFiniteMeasure ((volume : Measure (Eucl n)).restrict A) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hAc.measure_lt_top
  suffices H : ∀ δ > 0, ∀ x ∈ A, -δ ≤ w t₀ x by
    intro x hx
    have h1 : 0 ≤ w t₀ x := by
      by_contra h
      push Not at h
      have := H (-(w t₀ x) / 2) (by linarith) x hx
      linarith
    simp only [hw] at h1
    linarith
  intro δ hδ
  set g : ℝ → Eucl n → ℝ := fun t x => -(min (w t x + δ) 0) ^ 3 with hg
  have hgC : ContinuousOn (fun q : ℝ × Eucl n => g q.1 q.2) (Icc 0 t₀ ×ˢ closure A) := by
    have h1 : ContinuousOn (fun q : ℝ × Eucl n => min (w q.1 q.2 + δ) 0)
        (Icc 0 t₀ ×ˢ closure A) := by
      have h2 : ContinuousOn (fun q : ℝ × Eucl n => w q.1 q.2 + δ) (Icc 0 t₀ ×ˢ closure A) :=
        hwC.add continuousOn_const
      exact ContinuousOn.inf h2 continuousOn_const
    exact (h1.pow 3).neg
  have hgt := (slice g hgC).1
  have hgx := (slice g hgC).2
  have hg0 : ∀ t x, 0 ≤ g t x := by
    intro t x
    have h1 : min (w t x + δ) 0 ≤ 0 := min_le_right _ _
    have h2 := pow_nonneg (neg_nonneg.2 h1) 3
    have h3 : (-min (w t x + δ) 0) ^ 3 = -(min (w t x + δ) 0) ^ 3 := by ring
    rw [h3] at h2
    exact h2
  have Ig : ∀ t ∈ Icc 0 t₀, IntegrableOn (g t) A := fun t ht =>
    ((hgt t ht).integrableOn_compact hAc).mono_set subset_closure
  set F : ℝ → ℝ := fun t => ∫ x in A, g t x with hF
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hAc).exists_bound_of_continuousOn hgC
  have hFc : ContinuousOn F (Icc 0 t₀) := by
    refine continuousOn_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
    · intro t ht
      exact ((hgt t ht).mono subset_closure).aestronglyMeasurable hA.measurableSet
    · intro t ht
      exact (ae_restrict_iff' hA.measurableSet).2
        (ae_of_all _ fun x hx => hC (t, x) ⟨ht, subset_closure hx⟩)
    · exact (ae_restrict_iff' hA.measurableSet).2
        (ae_of_all _ fun x hx => hgx x (subset_closure hx))
  have hF0 : F 0 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have h1 : 0 ≤ w 0 x + δ := by
      have := h0 x hx
      simp only [hw]
      linarith
    simp only [hg, min_eq_right h1]
    norm_num
  have hFt : F t₀ ≤ F 0 := by
    refine mono_back ht₀ hFc ?_
    intro t ht r hr
    have ht' : t ∈ Icc 0 t₀ := ⟨ht.1.le, ht.2⟩
    have hw1 : ContDiffOn ℝ 1 (w t) A :=
      (hu1 t ht').sub ((contDiffOn_const.mul hb.contDiffOn).sub contDiffOn_const)
    obtain ⟨c1, cc, cs, cd⟩ := testfun hA hAc hw1 (hwt t ht')
      (fun x hx hxA => by
        have := hbd t ht' x hx hxA
        simp only [hw]
        linarith) hδ
    set φ : Eucl n → ℝ := A.indicator fun x => -3 * (min (w t x + δ) 0) ^ 2 with hφ
    have hφ0 : ∀ x, φ x ≤ 0 := by
      intro x
      by_cases hx : x ∈ A
      · rw [hφ, indicator_of_mem hx]
        nlinarith [sq_nonneg (min (w t x + δ) 0)]
      · rw [hφ, indicator_of_notMem hx]
    have hle := hineq t ht φ c1 cc cs hφ0 ?_ ?_
    rotate_left
    · intro x hx
      change 0 ≤ w t x * φ x
      rcases le_total 0 (w t x + δ) with h | h
      · rw [hφ, indicator_of_mem hx]
        simp only [min_eq_right h]
        norm_num
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (hφ0 x)
    · intro x hx v
      have hud : DifferentiableAt ℝ (u t) x :=
        ((hu1 t ht').contDiffAt (hA.mem_nhds hx)).differentiableAt one_ne_zero
      have hbdf : DifferentiableAt ℝ b x := hb.differentiable one_ne_zero x
      have hwd : HasFDerivAt (w t) (fderiv ℝ (u t) x - a t • fderiv ℝ b x) x :=
        hud.hasFDerivAt.sub ((hbdf.hasFDerivAt.const_mul (a t)).sub_const k)
      rw [cd x hx v, hwd.fderiv]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      have h1 : min (w t x + δ) 0 ≤ 0 := min_le_right _ _
      have h2 := mul_nonneg (neg_nonneg.2 h1)
        (sq_nonneg (fderiv ℝ (u t) x v - a t * fderiv ℝ b x v))
      nlinarith
    set β := ∫ x in Ω, b x * φ x with hβ
    obtain ⟨l, hl⟩ := pairing (p := p) (Ω := Ω) c1.continuous cc
    have hder : HasDerivWithinAt (fun s => l (U s) - a s * β) (l (Ut t) - a' t * β)
        (Icc 0 t₀) t :=
      (l.hasFDerivAt.comp_hasDerivWithinAt t (hU t ht')).sub
        ((ha t).hasDerivWithinAt.mul_const β)
    have hsub : 𝓝[<] t ≤ 𝓝[Icc 0 t₀ \ {t}] t := by
      refine nhdsWithin_le_of_mem ?_
      filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, hs.2.ne⟩
    have hlim : l (Ut t) - a' t * β < r := by
      rw [hl]
      linarith
    have hev : ∀ᶠ s in 𝓝[<] t, slope (fun s => l (U s) - a s * β) t s < r :=
      Filter.Tendsto.eventually_lt_const hlim
        ((hasDerivWithinAt_iff_tendsto_slope.1 hder).mono_left hsub)
    filter_upwards [hev, Ioo_mem_nhdsLT ht.1] with s hs hst
    have hs' : s ∈ Icc 0 t₀ := ⟨hst.1.le, hst.2.le.trans ht.2⟩
    have conv0 : ∀ h : Eucl n → ℝ, ∫ x in Ω, h x * φ x = ∫ x in A, h x * φ x := fun h =>
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hAΩ fun x hx => by
        rw [hφ, indicator_of_notMem hx.2, mul_zero]
    have eU : ∀ s ∈ Icc 0 t₀, l (U s) = ∫ x in A, u s x * φ x := by
      intro s hs
      rw [hl, ← conv0]
      exact integral_congr_ae ((hrep s hs).mono fun x hx => by simp only [hx])
    have Iu : ∀ s ∈ Icc 0 t₀, IntegrableOn (fun x => u s x * φ x) A := fun s hs =>
      (((hut s hs).mul c1.continuous.continuousOn).integrableOn_compact hAc).mono_set
        subset_closure
    have Iw : ∀ s ∈ Icc 0 t₀, IntegrableOn (fun x => w s x * φ x) A := fun s hs =>
      (((hwt s hs).mul c1.continuous.continuousOn).integrableOn_compact hAc).mono_set
        subset_closure
    have Ib : IntegrableOn (fun x => b x * φ x) A :=
      ((hb.continuous.mul c1.continuous).continuousOn.integrableOn_compact hAc).mono_set
        subset_closure
    have e1 : l (U t) - l (U s) - (a t - a s) * β =
        ∫ x in A, (w t x * φ x - w s x * φ x) := by
      have J1 : IntegrableOn (fun x => u t x * φ x - u s x * φ x) A :=
        (Iu t ht').sub (Iu s hs')
      have J2 : IntegrableOn (fun x => (a t - a s) * (b x * φ x)) A := Ib.const_mul _
      rw [eU t ht', eU s hs', hβ, conv0 b, ← integral_sub (Iu t ht') (Iu s hs'),
        ← integral_const_mul, ← integral_sub J1 J2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hw]
      ring
    have e2 : F t - F s ≤ ∫ x in A, (w t x * φ x - w s x * φ x) := by
      simp only [hF]
      rw [← integral_sub (Ig t ht') (Ig s hs')]
      refine setIntegral_mono_on ((Ig t ht').sub (Ig s hs')) ((Iw t ht').sub (Iw s hs'))
        hA.measurableSet fun x hx => ?_
      have h1 := conv (w s x + δ) (w t x + δ)
      have h2 : φ x = -3 * (min (w t x + δ) 0) ^ 2 := by rw [hφ, indicator_of_mem hx]
      rw [h2]
      simp only [hg]
      have h3 : w t x * (-3 * (min (w t x + δ) 0) ^ 2) - w s x * (-3 * (min (w t x + δ) 0) ^ 2)
          = -3 * (min (w t x + δ) 0) ^ 2 * (w t x + δ - (w s x + δ)) := by ring
      rw [h3]
      linarith
    have hneg : s - t < 0 := by linarith [hst.2]
    rw [slope_def_field, div_lt_iff_of_neg hneg] at hs
    linarith
  have hz : F t₀ = 0 :=
    le_antisymm (hFt.trans hF0.le) (setIntegral_nonneg hA.measurableSet fun x _ => hg0 t₀ x)
  have hae : g t₀ =ᵐ[volume.restrict A] fun _ => (0 : ℝ) :=
    (integral_eq_zero_iff_of_nonneg (hg0 t₀) (Ig t₀ h1m)).1 hz
  have heq := Measure.eqOn_open_of_ae_eq hae hA ((hgt t₀ h1m).mono subset_closure)
    continuousOn_const
  intro x hx
  have h1 : -(min (w t₀ x + δ) 0) ^ 3 = 0 := heq hx
  have h2 : min (w t₀ x + δ) 0 = 0 := by
    have h3 : (min (w t₀ x + δ) 0) ^ 3 = 0 := by linarith
    exact (pow_eq_zero_iff (by norm_num)).1 h3
  have h3 : 0 ≤ w t₀ x + δ := min_eq_right_iff.1 h2
  linarith

/-! ### The barrier -/

/-- The Gaussian `exp (-α |x - y|²)`. -/
noncomputable def bar {n : ℕ} (α : ℝ) (y x : Eucl n) : ℝ := Real.exp (-α * ‖x - y‖ ^ 2)

theorem bar_pos {n : ℕ} (α : ℝ) (y x : Eucl n) : 0 < bar α y x := Real.exp_pos _

theorem bar_contDiff {n : ℕ} (α : ℝ) (y : Eucl n) : ContDiff ℝ 1 (bar α y) := by
  unfold bar
  exact (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp

theorem bar_hasFDerivAt {n : ℕ} (α : ℝ) (y x : Eucl n) :
    HasFDerivAt (bar α y) ((-2 * α * bar α y x) • innerSL ℝ (x - y)) x := by
  have h0 : HasFDerivAt (fun z : Eucl n => z - y) (ContinuousLinearMap.id ℝ (Eucl n)) x :=
    (hasFDerivAt_id x).sub_const y
  have h1 : HasFDerivAt (fun z : Eucl n => ‖z - y‖ ^ 2)
      (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ (Eucl n))) x := h0.norm_sq
  have h2 : HasFDerivAt (bar α y) (Real.exp (-α * ‖x - y‖ ^ 2) •
      ((-α) • (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ (Eucl n))))) x :=
    (h1.const_mul (-α)).exp
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change Real.exp (-α * ‖x - y‖ ^ 2) * (-α * (2 • inner ℝ (x - y) v)) =
    -2 * α * Real.exp (-α * ‖x - y‖ ^ 2) * inner ℝ (x - y) v
  rw [two_nsmul]
  ring

theorem bar_fderiv {n : ℕ} (α : ℝ) (y x : Eucl n) (i : Fin n) :
    fderiv ℝ (bar α y) x (basisVec i) = -2 * α * bar α y x * (x i - y i) := by
  rw [(bar_hasFDerivAt α y x).fderiv]
  have h : inner ℝ (x - y) (basisVec i) = x i - y i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, h]

/-- Integration by parts for the `i`-th second derivative of the Gaussian. -/
theorem bar_ibp {n : ℕ} {Ω : Set (Eucl n)} (hΩ : IsOpen Ω) (α : ℝ) (y : Eucl n) (i : Fin n)
    {φ : Eucl n → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x in Ω, ((4 * α ^ 2 * (x i - y i) ^ 2 - 2 * α) * bar α y x) * φ x =
      -∫ x in Ω, fderiv ℝ (bar α y) x (basisVec i) * fderiv ℝ φ x (basisVec i) := by
  set P : Eucl n → ℝ := fun x => -2 * α * bar α y x * (x i - y i) with hP
  have hproj : ∀ x : Eucl n, HasFDerivAt (fun x : Eucl n => x i - y i)
      (EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ) x := fun x =>
    ((EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ).hasFDerivAt).sub_const (y i)
  have hd : ∀ x : Eucl n, HasFDerivAt P ((-2 * α * bar α y x) •
      (EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ) + (x i - y i) •
        ((-2 * α) • ((-2 * α * bar α y x) • innerSL ℝ (x - y)))) x := fun x =>
    ((bar_hasFDerivAt α y x).const_mul (-2 * α)).mul (hproj x)
  have hbc : Continuous (bar α y) := (bar_contDiff α y).continuous
  have hcoord : Continuous fun x : Eucl n => x i - y i :=
    ((EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ).continuous).sub continuous_const
  have hcont : Continuous fun x : Eucl n => ((-2 * α * bar α y x) •
      (EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ) + (x i - y i) •
        ((-2 * α) • ((-2 * α * bar α y x) • innerSL ℝ (x - y)))) := by
    have k0 : Continuous fun x : Eucl n => -2 * α * bar α y x := continuous_const.mul hbc
    have k1 : Continuous fun x : Eucl n => innerSL ℝ (x - y) :=
      (innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)
    have k2 : Continuous fun x : Eucl n => (-2 * α * bar α y x) • innerSL ℝ (x - y) :=
      k0.smul k1
    have k3 : Continuous fun x : Eucl n =>
        (-2 * α) • ((-2 * α * bar α y x) • innerSL ℝ (x - y)) :=
      (k2.const_smul (-2 * α)).congr fun x => rfl
    have k4 : Continuous fun x : Eucl n => (-2 * α * bar α y x) •
        (EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ) := k0.smul continuous_const
    exact k4.add (hcoord.smul k3)
  have h := ibp hΩ (fun x _ => hd x) hcont.continuousOn hφ hc hs (basisVec i)
  have e1 : ∀ x : Eucl n, ((-2 * α * bar α y x) •
      (EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ) + (x i - y i) •
        ((-2 * α) • ((-2 * α * bar α y x) • innerSL ℝ (x - y)))) (basisVec i) =
      (4 * α ^ 2 * (x i - y i) ^ 2 - 2 * α) * bar α y x := by
    intro x
    have h1 : inner ℝ (x - y) (basisVec i) = x i - y i := by
      rw [EuclideanSpace.inner_single_right]
      simp
    have h2 : (EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ) (basisVec i) = 1 := by
      simp
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      innerSL_apply_apply, h1, h2]
    ring
  simp only [e1] at h
  rw [h]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [bar_fderiv, hP]

/-! ### The differential inequality tested against a nonpositive function -/

theorem tested {n : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {Ω A : Set (Eucl n)} (hΩ : IsOpen Ω)
    (hAΩ : A ⊆ Ω) {U Ut : LpOn p Ω} {D : Fin n → LpOn p Ω}
    {H : Fin n → Fin n → LpOn p Ω} (hW : IsW2 Ω U D H)
    {u : Eucl n → ℝ} {du : Eucl n → (Eucl n →L[ℝ] ℝ)} (hu : IsC1Rep Ω U u du)
    {c : Eucl n → ℝ} {M : ℝ} (hcM : ∀ x ∈ A, -M ≤ c x)
    (hineq : ∀ᵐ x ∂(volume.restrict Ω), (∑ i, H i i x) + c x * u x - Ut x ≤ 0)
    (hpos : ∀ x ∈ Ω, 0 < u x) {α a a' k : ℝ} {y : Eucl n}
    (hbar : ∀ x ∈ A, a' * bar α y x ≤
      a * (∑ i, (4 * α ^ 2 * (x i - y i) ^ 2 - 2 * α) * bar α y x) - M * (a * bar α y x - k))
    (hM : 0 ≤ M)
    {φ : Eucl n → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ A)
    (hφ0 : ∀ x, φ x ≤ 0) (hsign : ∀ x ∈ A, 0 ≤ (u x - (a * bar α y x - k)) * φ x)
    (hgrad : ∀ x ∈ A, ∀ v,
      0 ≤ (fderiv ℝ u x v - a * fderiv ℝ (bar α y) x v) * fderiv ℝ φ x v) :
    (∫ x in Ω, Ut x * φ x) - a' * ∫ x in Ω, bar α y x * φ x ≤ 0 := by
  have hsΩ := hs.trans hAΩ
  have hbc : Continuous (bar α y) := (bar_contDiff α y).continuous
  have hoff : ∀ x, x ∉ A → φ x = 0 := fun x hx => (zero_off hs hx).1
  have hbφ : Integrable (fun x => bar α y x * φ x) (volume.restrict Ω) :=
    ((hbc.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left).integrableOn
  have IUt : Integrable (fun x => Ut x * φ x) (volume.restrict Ω) := by
    have h1 := ((Lp.memLp Ut).locallyIntegrable hp.out).integrableOn_isCompact hc.isCompact
    rw [IntegrableOn, Measure.restrict_restrict_of_subset hsΩ] at h1
    exact (integrable_mul hc.isCompact h1 hφ.continuous
      fun x hx => (zero_off subset_rfl hx).1).integrableOn
  set Q : Fin n → Eucl n → ℝ := fun i x =>
    (4 * α ^ 2 * (x i - y i) ^ 2 - 2 * α) * bar α y x with hQ
  have hQc : ∀ i, Continuous (Q i) := by
    intro i
    have hcoord : Continuous fun x : Eucl n => x i - y i :=
      ((EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ).continuous).sub continuous_const
    exact ((continuous_const.mul (hcoord.pow 2)).sub continuous_const).mul hbc
  have IQ : ∀ i, Integrable (fun x => Q i x * φ x) (volume.restrict Ω) := fun i =>
    (((hQc i).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left).integrableOn
  have wk := fun i => weak_C1 hΩ hW hu i hφ hc hsΩ
  have Igb : ∀ i, Integrable (fun x => fderiv ℝ (bar α y) x (basisVec i) *
      fderiv ℝ φ x (basisVec i)) (volume.restrict Ω) := by
    intro i
    have h1 : Continuous fun x => fderiv ℝ (bar α y) x (basisVec i) :=
      ((bar_contDiff α y).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous fun x => fderiv ℝ φ x (basisVec i) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((h1.mul h2).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (basisVec i)).mul_left).integrableOn
  have IH : ∀ i, Integrable (fun x => H i i x * φ x - a * (Q i x * φ x))
      (volume.restrict Ω) := fun i => (wk i).1.sub ((IQ i).const_mul a)
  have step1 : (∫ x in Ω, Ut x * φ x) - a' * ∫ x in Ω, bar α y x * φ x ≤
      ∫ x in Ω, ∑ i, (H i i x * φ x - a * (Q i x * φ x)) := by
    rw [← integral_const_mul, ← integral_sub IUt (hbφ.const_mul a')]
    refine integral_mono_ae (IUt.sub (hbφ.const_mul a'))
      (integrable_finsetSum _ fun i _ => IH i) ?_
    filter_upwards [hineq, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    by_cases hxA : x ∈ A
    · have h1 : (∑ i, H i i x) - M * u x - Ut x ≤ 0 := by
        have := mul_nonneg (by linarith [hcM x hxA] : 0 ≤ c x + M) (hpos x hxΩ).le
        nlinarith
      have h2 := hbar x hxA
      have h3 := hsign x hxA
      have h4 := mul_nonneg_of_nonpos_of_nonpos h1 (hφ0 x)
      have h5 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h2) (hφ0 x)
      have h6 := mul_nonneg hM h3
      change Ut x * φ x - a' * (bar α y x * φ x) ≤
        (∑ i, H i i x) * φ x - a * ((∑ i, Q i x) * φ x)
      simp only [hQ] at h5 ⊢
      nlinarith
    · simp only [hoff x hxA]
      simp
  have step2 : ∫ x in Ω, ∑ i, (H i i x * φ x - a * (Q i x * φ x)) =
      -∑ i, ∫ x in Ω, (du x (basisVec i) - a * fderiv ℝ (bar α y) x (basisVec i)) *
        fderiv ℝ φ x (basisVec i) := by
    rw [integral_finsetSum _ fun i _ => IH i,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub (wk i).1 ((IQ i).const_mul a), integral_const_mul, (wk i).2.2,
      show ∫ x in Ω, Q i x * φ x = _ from bar_ibp hΩ α y i hφ hc hsΩ]
    have : ∫ x in Ω, (du x (basisVec i) - a * fderiv ℝ (bar α y) x (basisVec i)) *
        fderiv ℝ φ x (basisVec i) =
        (∫ x in Ω, du x (basisVec i) * fderiv ℝ φ x (basisVec i)) -
        a * ∫ x in Ω, fderiv ℝ (bar α y) x (basisVec i) * fderiv ℝ φ x (basisVec i) := by
      rw [← integral_const_mul, ← integral_sub (wk i).2.1 ((Igb i).const_mul a)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      ring
    rw [this]
    ring
  rw [step2] at step1
  refine step1.trans (neg_nonpos.2 (Finset.sum_nonneg fun i _ => ?_))
  refine setIntegral_nonneg hΩ.measurableSet fun x hxΩ => ?_
  by_cases hxA : x ∈ A
  · have hd : HasFDerivAt u (du x) x := (hu.hasDeriv x (subset_closure hxΩ)).hasFDerivAt
      (mem_of_superset (hΩ.mem_nhds hxΩ) subset_closure)
    have := hgrad x hxA (basisVec i)
    rwa [hd.fderiv] at this
  · rw [(zero_off hs hxA).2, mul_zero]

/-! ### The Hopf lemma -/

theorem parabolic : ParabolicHopf := by
  intro n p hp Ω c T U D H u du _ hΩ _ hc hT hUC _ _ hW hrep hucont _ hineq hpos t₀ ht₀ x₀ hx₀
    ν ⟨ρ, hρ, hν⟩
  obtain ⟨R, hR, hball⟩ := interior_ball hρ
  rw [← hν] at hball
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hρ.gradient_ne)]
  set y : Eucl n := x₀ + R • ν with hy
  have ht0 : 0 < t₀ := ht₀.1
  have hsubt : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc_right ht₀.2
  have hdy : ∀ s : ℝ, dist (x₀ + s • ν) y = |R - s| := by
    intro s
    have : x₀ + s • ν - y = (s - R) • ν := by
      rw [hy, sub_smul]
      abel
    rw [dist_eq_norm, this, norm_smul, hν1, mul_one, Real.norm_eq_abs, abs_sub_comm]
  have hx0y : dist x₀ y = R := by
    have := hdy 0
    rwa [zero_smul, add_zero, sub_zero, abs_of_pos hR] at this
  have hin : ∀ x, dist x y ≤ R → x ∈ closure Ω := by
    intro x hx
    by_cases h : x = x₀
    · rw [h]
      exact frontier_subset_closure hx₀
    · exact subset_closure (hball x hx h)
  set A : Set (Eucl n) := {x | R / 2 < dist x y ∧ dist x y < R} with hAdef
  have hdc : Continuous fun x : Eucl n => dist x y := continuous_id.dist continuous_const
  have hAo : IsOpen A :=
    (isOpen_lt continuous_const hdc).inter (isOpen_lt hdc continuous_const)
  have hAcl : closure A ⊆ {x | R / 2 ≤ dist x y ∧ dist x y ≤ R} := by
    refine closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_
    exact (isClosed_le continuous_const hdc).inter (isClosed_le hdc continuous_const)
  have hAΩ : A ⊆ Ω := by
    intro x hx
    refine hball x hx.2.le ?_
    rintro rfl
    exact absurd hx0y hx.2.ne
  have hAc : IsCompact (closure A) :=
    (isCompact_closedBall y R).of_isClosed_subset isClosed_closure fun x hx => (hAcl hx).2
  have hAcΩ : closure A ⊆ closure Ω := fun x hx => hin x (hAcl hx).2
  -- constants
  obtain ⟨M, hMb⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn
    (hc.mono fun x hx => hin x hx)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMb y (mem_closedBall_self hR.le))
  have hcM : ∀ x ∈ A, -M ≤ c x := fun x hx => (abs_le.1 (hMb x hx.2.le)).1
  obtain ⟨m, hm0, hm⟩ := (isCompact_Icc.prod (isCompact_sphere y (R / 2))).exists_forall_le'
    (f := fun q : ℝ × Eucl n => u q.1 q.2) (s := Icc 0 t₀ ×ˢ sphere y (R / 2)) (a := (0 : ℝ))
    (hucont.mono (prod_mono hsubt fun x hx => hin x (by
      have : dist x y = R / 2 := hx
      linarith)))
    (fun q hq => hpos q.1 (hsubt hq.1) q.2 (by
      have h1 : dist q.2 y = R / 2 := hq.2
      refine hball q.2 (by linarith) ?_
      intro h
      rw [h, hx0y] at h1
      linarith))
  set K := R ^ 2 / t₀ with hK
  have hK0 : 0 < K := by positivity
  have hKt : K * t₀ = R ^ 2 := div_mul_cancel₀ _ ht0.ne'
  set α := (2 * n + K + M) / R ^ 2 + 1 with hα
  have hα1 : 1 ≤ α := by
    have : 0 ≤ (2 * n + K + M) / R ^ 2 := by positivity
    linarith
  have hα0 : 0 < α := by linarith
  have hαR : 2 * n + K + M ≤ α * R ^ 2 := by
    rw [hα, add_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith [sq_nonneg R]
  set κ := Real.exp (-α * R ^ 2) with hκ
  have hκ0 : 0 < κ := Real.exp_pos _
  set a : ℝ → ℝ := fun t => m * Real.exp (-(α * K) * (t₀ - t)) with ha
  have ha0 : ∀ t, 0 < a t := fun t => mul_pos hm0 (Real.exp_pos _)
  have ham : ∀ t ≤ t₀, a t ≤ m := by
    intro t ht
    have : Real.exp (-(α * K) * (t₀ - t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_nonneg (mul_pos hα0 hK0).le (sub_nonneg.2 ht)
      linarith
    calc a t ≤ m * 1 := mul_le_mul_of_nonneg_left this hm0.le
      _ = m := mul_one m
  have hader : ∀ t, HasDerivAt a (α * K * a t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -(α * K) * (t₀ - t)) (-(α * K) * (-1)) t :=
      ((hasDerivAt_id t).const_sub t₀).const_mul _
    have h2 := (h1.exp).const_mul m
    refine HasDerivAt.congr_deriv (f := a) h2 ?_
    change m * (Real.exp (-(α * K) * (t₀ - t)) * (-(α * K) * (-1))) =
      α * K * (m * Real.exp (-(α * K) * (t₀ - t)))
    ring
  have hu0 : ∀ t ∈ Icc 0 t₀, ∀ x ∈ closure Ω, 0 ≤ u t x := by
    intro t ht x hx
    by_cases h : x ∈ Ω
    · exact (hpos t (hsubt ht) x h).le
    · refine ((hrep t (hsubt ht)).boundary x ?_).ge
      rw [hΩ.frontier_eq]
      exact ⟨hx, h⟩
  have hb1 : ∀ x : Eucl n, bar α y x ≤ 1 := by
    intro x
    unfold bar
    rw [Real.exp_le_one_iff]
    have := mul_nonneg hα0.le (sq_nonneg ‖x - y‖)
    linarith
  have hu1 : ∀ t ∈ Icc 0 t₀, ContDiffOn ℝ 1 (u t) A := by
    intro t ht
    have h1 := hrep t (hsubt ht)
    refine (contDiffOn_of hΩ (fun x hx => (h1.hasDeriv x (subset_closure hx)).hasFDerivAt
      (mem_of_superset (hΩ.mem_nhds hx) subset_closure))
      (h1.deriv_cont.mono subset_closure)).mono hAΩ
  have cmp := core (p := p) hΩ hAo hAΩ hAc ht0 (U := U)
    (Ut := fun t => derivWithin U (Icc 0 T) t)
    (fun t ht => ((hUC.differentiableOn one_ne_zero t (hsubt ht)).hasDerivWithinAt).mono hsubt)
    (u := u) (fun t ht => (hrep t (hsubt ht)).ae_eq) (a := a) (a' := fun t => α * K * a t)
    (b := bar α y) (k := m * κ) hader (bar_contDiff α y)
    (hucont.mono (prod_mono hsubt hAcΩ)) hu1 ?_ ?_ ?_
  · -- the boundary derivative
    set h : ℝ → ℝ := fun s => m * (Real.exp (-α * (R - s) ^ 2) - κ) with hh
    have hcmp : ∀ s ∈ Ioo 0 (R / 2), h s ≤ u t₀ (x₀ + s • ν) := by
      intro s hs
      have hds : dist (x₀ + s • ν) y = R - s := by
        rw [hdy, abs_of_pos (by linarith [hs.2])]
      have hsA : x₀ + s • ν ∈ A := by
        refine ⟨?_, ?_⟩
        · rw [hds]
          linarith [hs.2]
        · rw [hds]
          linarith [hs.1]
      have := cmp _ hsA
      have e1 : a t₀ = m := by simp [ha]
      have e2 : bar α y (x₀ + s • ν) = Real.exp (-α * (R - s) ^ 2) := by
        unfold bar
        rw [← dist_eq_norm, hds]
      rw [e1, e2] at this
      simp only [hh]
      linarith
    have hγ : HasDerivWithinAt (fun s : ℝ => x₀ + s • ν) ν (Ioo 0 (R / 2)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x₀ + s • ν) ((1 : ℝ) • ν) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x₀
      rw [one_smul] at h1
      exact h1.hasDerivWithinAt
    have hcl0 : x₀ ∈ closure Ω := frontier_subset_closure hx₀
    have ht0m : t₀ ∈ Icc 0 T := ⟨ht0.le, ht₀.2⟩
    have hux : HasFDerivWithinAt (u t₀) (du t₀ x₀) (closure Ω) (x₀ + (0 : ℝ) • ν) := by
      rw [zero_smul, add_zero]
      exact (hrep t₀ ht0m).hasDeriv x₀ hcl0
    have hmaps : MapsTo (fun s : ℝ => x₀ + s • ν) (Ioo 0 (R / 2)) (closure Ω) := by
      intro s hs
      refine hin _ ?_
      rw [hdy, abs_of_pos (by linarith [hs.2])]
      linarith [hs.1]
    have hcomp : HasDerivWithinAt (fun s : ℝ => u t₀ (x₀ + s • ν)) (du t₀ x₀ ν)
        (Ioo 0 (R / 2)) 0 := hux.comp_hasDerivWithinAt 0 hγ hmaps
    have hhd : HasDerivAt h (m * (Real.exp (-α * (R - 0) ^ 2) * (2 * α * R))) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => R - s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub R
      have h3 : HasDerivAt (fun s : ℝ => (R - s) ^ 2) (-2 * R) 0 := by
        have h2 : HasDerivAt (fun s : ℝ => (R - s) * (R - s))
            ((-1) * (R - 0) + (R - 0) * (-1)) 0 := h1.mul h1
        have e : (fun s : ℝ => (R - s) ^ 2) = fun s => (R - s) * (R - s) :=
          funext fun s => pow_two _
        rw [e]
        exact h2.congr_deriv (by ring)
      have h4 : HasDerivAt (fun s : ℝ => Real.exp (-α * (R - s) ^ 2))
          (Real.exp (-α * (R - 0) ^ 2) * (-α * (-2 * R))) 0 := (h3.const_mul (-α)).exp
      have h5 : HasDerivAt h (m * (Real.exp (-α * (R - 0) ^ 2) * (-α * (-2 * R)))) 0 :=
        (h4.sub_const κ).const_mul m
      exact h5.congr_deriv (by ring)
    have hdiff := hcomp.sub hhd.hasDerivWithinAt
    have hn0 : (0 : ℝ) ∉ Ioo 0 (R / 2) := fun h => lt_irrefl _ h.1
    have hts := (hasDerivWithinAt_iff_tendsto_slope' hn0).1 hdiff
    haveI : NeBot (𝓝[Ioo 0 (R / 2)] (0 : ℝ)) := by
      rw [nhdsWithin_Ioo_eq_nhdsGT (by positivity)]
      infer_instance
    have hge : 0 ≤ du t₀ x₀ ν - m * (Real.exp (-α * (R - 0) ^ 2) * (2 * α * R)) := by
      refine ge_of_tendsto hts ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [slope_def_field]
      refine div_nonneg ?_ (by linarith [hs.1])
      have h1 := hcmp s hs
      have h2 : h 0 = 0 := by simp [hh, hκ]
      have h3 : u t₀ (x₀ + (0 : ℝ) • ν) = 0 := by
        rw [zero_smul, add_zero]
        exact (hrep t₀ ht0m).boundary x₀ hx₀
      simp only [Pi.sub_apply, h2, h3]
      linarith
    have : 0 < m * (Real.exp (-α * (R - 0) ^ 2) * (2 * α * R)) := by positivity
    linarith
  · -- the initial time
    intro x hx
    have h1 := hu0 0 ⟨le_rfl, ht0.le⟩ x (subset_closure (hAΩ hx))
    have h2 : a 0 = m * κ := by
      simp only [ha, hκ, sub_zero]
      congr 2
      rw [neg_mul, neg_mul, mul_assoc, hKt]
    have h3 : a 0 * bar α y x ≤ a 0 * 1 := mul_le_mul_of_nonneg_left (hb1 x) (ha0 0).le
    linarith
  · -- the lateral boundary
    intro t ht x hx hxA
    have h1 := hAcl hx
    have h0 := hu0 t ht x (hAcΩ hx)
    rcases eq_or_lt_of_le h1.1 with h2 | h2
    · have h3 : m ≤ u t x := hm (t, x) ⟨ht, h2.symm⟩
      have h4 : a t * bar α y x ≤ m * 1 :=
        mul_le_mul (ham t ht.2) (hb1 x) (bar_pos α y x).le hm0.le
      have h5 := mul_pos hm0 hκ0
      linarith
    · have h3 : dist x y = R := by
        rcases eq_or_lt_of_le h1.2 with h | h
        · exact h
        · exact absurd ⟨h2, h⟩ hxA
      have h4 : bar α y x = κ := by
        unfold bar
        rw [← dist_eq_norm, h3]
      rw [h4]
      have := mul_le_mul_of_nonneg_right (ham t ht.2) hκ0.le
      linarith
  · -- the differential inequality
    intro t ht φ hφ hφc hφs hφ0 hsign hgrad
    have ht' : t ∈ Icc 0 T := hsubt ⟨ht.1.le, ht.2⟩
    refine tested hΩ hAΩ (hW t ht') (hrep t ht') hcM (hineq t ht') (hpos t ht') ?_ hM0
      hφ hφc hφs hφ0 hsign hgrad
    intro x hx
    have hsum : ∑ i, (4 * α ^ 2 * (x i - y i) ^ 2 - 2 * α) * bar α y x =
        (4 * α ^ 2 * ‖x - y‖ ^ 2 - 2 * α * n) * bar α y x := by
      have h1 : ‖x - y‖ ^ 2 = ∑ i, (x i - y i) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        rfl
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    have hr : R ^ 2 ≤ 4 * ‖x - y‖ ^ 2 := by
      have h1 : R / 2 < ‖x - y‖ := by
        rw [← dist_eq_norm]
        exact hx.1
      nlinarith
    have h2 : α * K + 2 * α * n + M ≤ 4 * α ^ 2 * ‖x - y‖ ^ 2 := by
      have h3 : α * (2 * n + K + M) ≤ α * (α * R ^ 2) := mul_le_mul_of_nonneg_left hαR hα0.le
      have h4 : α ^ 2 * R ^ 2 ≤ α ^ 2 * (4 * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hr (sq_nonneg α)
      have h5 : M ≤ α * M := by nlinarith
      nlinarith
    have h3 : 0 < a t * bar α y x := mul_pos (ha0 t) (bar_pos α y x)
    have h4 := mul_le_mul_of_nonneg_right h2 h3.le
    have h5 : 0 ≤ M * (m * κ) := by positivity
    nlinarith

theorem elliptic : EllipticHopf := by
  intro n p hp Ω c U D H u du hnp hΩ hbdry hc hW hrep hineq hpos x₀ hx₀ ν hν
  have hrc : ContinuousOn u (closure Ω) := fun x hx => (hrep.hasDeriv x hx).continuousWithinAt
  refine parabolic n p Ω c 1 (fun _ => U) (fun _ => D) (fun _ => H) (fun _ => u) (fun _ => du)
    hnp hΩ hbdry hc one_pos contDiffOn_const (fun i => continuousOn_const)
    (fun i j => continuousOn_const) (fun t _ => hW) (fun t _ => hrep)
    (hrc.comp continuousOn_snd fun q hq => hq.2)
    (hrep.deriv_cont.comp continuousOn_snd fun q hq => hq.2) ?_ (fun t _ => hpos) 1
    ⟨one_pos, le_rfl⟩ x₀ hx₀ ν hν
  intro t _
  have h0 : derivWithin (fun _ : ℝ => U) (Icc 0 1) t = 0 := by simp
  rw [h0]
  filter_upwards [hineq, Lp.coeFn_zero ℝ p (volume.restrict Ω)] with x hx hx0
  rw [hx0, Pi.zero_apply, sub_zero]
  exact hx

theorem solve : EllipticHopf ∧ ParabolicHopf := ⟨elliptic, parabolic⟩

end OMA.mo_163495_proof

theorem OMA.solution : type_of% @OMA.S_mo_163495.main := OMA.mo_163495_proof.solve
