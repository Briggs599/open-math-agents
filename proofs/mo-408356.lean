import OMAStatements.S_mo_408356
import Mathlib

/-!
# Disproof of mo-408356

We exhibit a leaf, in the sense of `OMA.S_mo_408356.IsGraphLeaf`, which is the whole upper
half-plane `ℍ`, so the bounded harmonic function `z ↦ -Im z` is a non-constant counterexample.

The system is the Chazy equation `y''' = 2 y y'' - 3 y'^2` written as a first order system in
`(y, y', y'')`, and the solution is `y = π i E₂`. The Chazy equation for `E₂` follows from the
fact that `φ := D E₂ - E₂² / 12` is invariant of weight `4`, so that
`Ω := ∂₆ ∂₄ φ + 2 φ²` is a cusp form of weight `8`, hence zero. The half-plane is a leaf since
`φ` is unbounded when approaching any rational point vertically (`φ (γ τ) = denom ^ 4 φ τ`), so
the solution has the real line as natural boundary.
-/

namespace OMA.mo_408356_proof

open UpperHalfPlane hiding I
open Complex Filter Metric Set Topology
open scoped Real Manifold MatrixGroups ModularForm

noncomputable section


/-! ### The function `E₂` on `ℂ` and its derivatives -/

def e0 : ℂ → ℂ := EisensteinSeries.E2 ∘ ofComplex
def e1 : ℂ → ℂ := deriv e0
def e2 : ℂ → ℂ := deriv e1
def e3 : ℂ → ℂ := deriv e2

lemma coe_ofComplex' {w : ℂ} (hw : 0 < w.im) : ((ofComplex w : ℍ) : ℂ) = w :=
  congrArg (fun x : ℍ => (x : ℂ)) (ofComplex_apply_of_im_pos hw)

lemma e0_an : AnalyticOnNhd ℂ e0 {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).analyticOnNhd
    isOpen_upperHalfPlaneSet

lemma e1_an : AnalyticOnNhd ℂ e1 {z : ℂ | 0 < z.im} := e0_an.deriv

lemma e2_an : AnalyticOnNhd ℂ e2 {z : ℂ | 0 < z.im} := e1_an.deriv

lemma hd0 {w : ℂ} (hw : 0 < w.im) : HasDerivAt e0 (e1 w) w :=
  (e0_an w hw).differentiableAt.hasDerivAt

lemma hd1 {w : ℂ} (hw : 0 < w.im) : HasDerivAt e1 (e2 w) w :=
  (e1_an w hw).differentiableAt.hasDerivAt

lemma hd2 {w : ℂ} (hw : 0 < w.im) : HasDerivAt e2 (e3 w) w :=
  (e2_an w hw).differentiableAt.hasDerivAt

/-- Computing the normalized derivative through a representative on `ℂ`. -/
lemma D_rep {F : ℍ → ℂ} {G : ℂ → ℂ} (h : ∀ w : ℂ, 0 < w.im → F (ofComplex w) = G w)
    {w : ℂ} (hw : 0 < w.im) : Derivative.normalizedDerivOfComplex F (ofComplex w) = (2 * π * I)⁻¹ * deriv G w := by
  have hev : (F ∘ ofComplex) =ᶠ[𝓝 w] G := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with v hv
    exact h v hv
  rw [Derivative.normalizedDerivOfComplex, coe_ofComplex' hw, hev.deriv_eq]

lemma D_rep' {F : ℍ → ℂ} {G : ℂ → ℂ} (h : ∀ w : ℂ, 0 < w.im → F (ofComplex w) = G w)
    (z : ℍ) : Derivative.normalizedDerivOfComplex F z = (2 * π * I)⁻¹ * deriv G (z : ℂ) := by
  have := D_rep h (w := (z : ℂ)) z.im_pos
  rwa [ofComplex_apply] at this

/-! ### Behaviour at `i∞` -/

lemma E2_periodic : Function.Periodic (EisensteinSeries.E2 ∘ ofComplex) ((1 : ℝ) : ℂ) := by
  intro w
  rw [Complex.ofReal_one]
  show EisensteinSeries.E2 (ofComplex (w + 1)) = EisensteinSeries.E2 (ofComplex w)
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    have hq : cexp (2 * π * I * (w + 1)) = cexp (2 * π * I * w) := by
      rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]
    rw [EisensteinSeries.E2_eq_tsum_cexp, EisensteinSeries.E2_eq_tsum_cexp, coe_ofComplex' hw,
      coe_ofComplex' hw1, hq]
  · have hw1 : ¬ 0 < (w + 1).im := by simpa using hw
    rw [ofComplex_apply_eq_ite, ofComplex_apply_eq_ite, dif_neg hw, dif_neg hw1]

lemma E2_tendsto : Tendsto EisensteinSeries.E2 atImInfty (𝓝 1) := by
  have hana := analyticAt_cuspFunction_zero one_pos E2_periodic E2_mdifferentiable
    EisensteinSeries.isBoundedAtImInfty_E2
  have hps := hasFPowerSeriesOnBall_cuspFunction one_pos hana fun τ ↦ by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  have h0 : cuspFunction 1 EisensteinSeries.E2 0 = 1 := by
    rw [← hps.coeff_zero (fun _ => 0), FormalMultilinearSeries.ofScalars_apply_eq]
    simp
  have hlim := hana.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
  rw [h0] at hlim
  exact hlim.congr fun τ => eq_cuspFunction τ one_ne_zero E2_periodic

lemma norm_twoPiI_inv_le : ‖(2 * (π : ℂ) * I)⁻¹‖ ≤ 1 := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two]
  exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])

lemma tendsto_DD_zero {F : ℍ → ℂ} (hF : MDiff F) {L : ℂ} (hL : Tendsto F atImInfty (𝓝 L)) :
    Tendsto (Derivative.normalizedDerivOfComplex F) atImInfty (𝓝 0) := by
  have hF' := UpperHalfPlane.mdifferentiable_iff.mp hF
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp ((Metric.tendsto_nhds.mp hL) (ε / 4) (by positivity))
  rw [Filter.Eventually, atImInfty_mem]
  refine ⟨max A 0 + 1, fun z hz => ?_⟩
  show dist (Derivative.normalizedDerivOfComplex F z) 0 < ε
  have hzA : max A 0 + 1 ≤ (z : ℂ).im := hz
  have hball : closedBall (z : ℂ) (1 / 2) ⊆ {w : ℂ | 0 < w.im} ∩ {w : ℂ | A ≤ w.im} := by
    intro w hw
    have h1 : |(w - z).im| ≤ ‖w - z‖ := Complex.abs_im_le_norm _
    have h2 : ‖w - z‖ ≤ 1 / 2 := by rw [← dist_eq_norm]; exact hw
    have h3 : (w - z).im = w.im - (z : ℂ).im := Complex.sub_im _ _
    have h4 := (abs_le.mp (h1.trans h2)).1
    refine ⟨?_, ?_⟩
    · show 0 < w.im
      linarith [le_max_right A 0]
    · show A ≤ w.im
      linarith [le_max_left A 0]
  have hdiff : DifferentiableOn ℂ (fun w => (F ∘ ofComplex) w - L) {w : ℂ | 0 < w.im} :=
    hF'.sub_const L
  have hcl : DiffContOnCl ℂ (fun w => (F ∘ ofComplex) w - L) (ball (z : ℂ) (1 / 2)) :=
    hdiff.diffContOnCl_ball (fun w hw => (hball hw).1)
  have hbd : ∀ w ∈ sphere (z : ℂ) (1 / 2), ‖(fun w => (F ∘ ofComplex) w - L) w‖ ≤ ε / 4 := by
    intro w hw
    have hw' := hball (sphere_subset_closedBall hw)
    have hw1 : 0 < w.im := hw'.1
    have hw2 : A ≤ w.im := hw'.2
    have him : A ≤ UpperHalfPlane.im (ofComplex w) := by
      show A ≤ ((ofComplex w : ℍ) : ℂ).im
      rw [coe_ofComplex' hw1]
      exact hw2
    have h5 : dist (F (ofComplex w)) L < ε / 4 := hA (ofComplex w) him
    rw [dist_eq_norm] at h5
    exact h5.le
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 2)
    hcl hbd
  rw [deriv_sub_const] at hder
  rw [dist_zero_right, Derivative.normalizedDerivOfComplex, norm_mul]
  calc ‖(2 * (π : ℂ) * I)⁻¹‖ * ‖deriv (F ∘ ofComplex) (z : ℂ)‖ ≤ 1 * (ε / 4 / (1 / 2)) :=
        mul_le_mul norm_twoPiI_inv_le hder (norm_nonneg _) zero_le_one
    _ < ε := by linarith

/-! ### The weight four form `φ` and its Serre derivatives -/

def phiF : ℍ → ℂ := fun z => Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z - 12⁻¹ * (EisensteinSeries.E2 z * EisensteinSeries.E2 z)

def psiF : ℍ → ℂ := Derivative.serreDerivative ((4 : ℤ) : ℂ) phiF

def chiF : ℍ → ℂ := Derivative.serreDerivative ((6 : ℤ) : ℂ) psiF

def omF : ℍ → ℂ := fun z => chiF z + 2 * (phiF z * phiF z)

lemma phiF_md : MDiff phiF := by
  have h1 := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable)
  have h2 := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  exact UpperHalfPlane.mdifferentiable_iff.mpr (h1.sub ((h2.mul h2).const_mul 12⁻¹))

lemma psiF_md : MDiff psiF := Derivative.serreDerivative_mdifferentiable _ phiF_md

lemma chiF_md : MDiff chiF := Derivative.serreDerivative_mdifferentiable _ psiF_md

lemma omF_md : MDiff omF := by
  have h1 := UpperHalfPlane.mdifferentiable_iff.mp chiF_md
  have h2 := UpperHalfPlane.mdifferentiable_iff.mp phiF_md
  exact UpperHalfPlane.mdifferentiable_iff.mpr (h1.add ((h2.mul h2).const_mul 2))

lemma DE_tendsto : Tendsto (Derivative.normalizedDerivOfComplex EisensteinSeries.E2) atImInfty (𝓝 0) :=
  tendsto_DD_zero E2_mdifferentiable E2_tendsto

lemma phiF_tendsto : Tendsto phiF atImInfty (𝓝 (0 - 12⁻¹ * (1 * 1))) :=
  DE_tendsto.sub ((E2_tendsto.mul E2_tendsto).const_mul 12⁻¹)

lemma psiF_tendsto : Tendsto psiF atImInfty
    (𝓝 (0 - ((4 : ℤ) : ℂ) * 12⁻¹ * 1 * (0 - 12⁻¹ * (1 * 1)))) :=
  (tendsto_DD_zero phiF_md phiF_tendsto).sub
    ((E2_tendsto.const_mul (((4 : ℤ) : ℂ) * 12⁻¹)).mul phiF_tendsto)

lemma chiF_tendsto : Tendsto chiF atImInfty
    (𝓝 (0 - ((6 : ℤ) : ℂ) * 12⁻¹ * 1 *
      (0 - ((4 : ℤ) : ℂ) * 12⁻¹ * 1 * (0 - 12⁻¹ * (1 * 1))))) :=
  (tendsto_DD_zero psiF_md psiF_tendsto).sub
    ((E2_tendsto.const_mul (((6 : ℤ) : ℂ) * 12⁻¹)).mul psiF_tendsto)

lemma omF_tendsto : Tendsto omF atImInfty (𝓝 0) := by
  have h := chiF_tendsto.add ((phiF_tendsto.mul phiF_tendsto).const_mul 2)
  have h0 : (0 - ((6 : ℤ) : ℂ) * 12⁻¹ * 1 *
      (0 - ((4 : ℤ) : ℂ) * 12⁻¹ * 1 * (0 - 12⁻¹ * (1 * 1)))) +
      2 * ((0 - 12⁻¹ * (1 * 1)) * (0 - 12⁻¹ * (1 * 1))) = (0 : ℂ) := by
    norm_num
  rw [h0] at h
  exact h

/-! ### Invariance of `φ` -/

def Gd (γ : SL(2, ℤ)) (w : ℂ) : ℂ :=
  2 * π * I * ((γ 1 0 : ℤ) : ℂ) * (((γ 1 0 : ℤ) : ℂ) * w + ((γ 1 1 : ℤ) : ℂ))⁻¹

lemma denom_eq (γ : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    denom γ (ofComplex w) = ((γ 1 0 : ℤ) : ℂ) * w + ((γ 1 1 : ℤ) : ℂ) := by
  rw [ModularGroup.denom_apply, coe_ofComplex' hw]

lemma rep_D2 (γ : SL(2, ℤ)) :
    ∀ w : ℂ, 0 < w.im → EisensteinSeries.D2 γ (ofComplex w) = Gd γ w := by
  intro w hw
  simp only [EisensteinSeries.D2, Gd, div_eq_mul_inv, denom_eq γ hw]

lemma Gd_hasDeriv (γ : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (Gd γ) (2 * π * I * ((γ 1 0 : ℤ) : ℂ) *
      (-(((γ 1 0 : ℤ) : ℂ) * 1) / (((γ 1 0 : ℤ) : ℂ) * w + ((γ 1 1 : ℤ) : ℂ)) ^ 2)) w := by
  have hne : ((γ 1 0 : ℤ) : ℂ) * w + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    rw [← denom_eq γ hw]
    exact UpperHalfPlane.denom_ne_zero _ _
  exact ((((hasDerivAt_id' (x := w)).const_mul ((γ 1 0 : ℤ) : ℂ)).add_const
    ((γ 1 1 : ℤ) : ℂ)).inv hne).const_mul (2 * π * I * ((γ 1 0 : ℤ) : ℂ))

lemma phiF_slash (γ : SL(2, ℤ)) : phiF ∣[(4 : ℤ)] γ = phiF := by
  ext z
  have h1 := congrFun (EisensteinSeries.E2_slash_action γ) z
  simp only [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    EisensteinSeries.D2, zpow_neg, zpow_ofNat] at h1
  have h2 := congrFun
    (Derivative.normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable (γ := γ)) z
  rw [show (2 : ℤ) + 2 = 4 by norm_num] at h2
  simp only [Pi.sub_apply, ModularForm.SL_slash_apply, zpow_neg, zpow_ofNat,
    Int.cast_ofNat] at h2
  have h3 : Derivative.normalizedDerivOfComplex (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) z = (2 * π * I)⁻¹ * (e1 z - 1 / (2 * riemannZeta 2) *
      (2 * π * I * ((γ 1 0 : ℤ) : ℂ) * (-(((γ 1 0 : ℤ) : ℂ) * 1) / (denom γ z) ^ 2))) := by
    rw [EisensteinSeries.E2_slash_action γ]
    have hrep : ∀ w : ℂ, 0 < w.im →
        (EisensteinSeries.E2 - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ) (ofComplex w) =
          e0 w - 1 / (2 * riemannZeta 2) * Gd γ w := by
      intro w hw
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rep_D2 γ w hw] <;> rfl
    have hD : HasDerivAt (fun w => e0 w - 1 / (2 * riemannZeta 2) * Gd γ w)
        (e1 z - 1 / (2 * riemannZeta 2) * (2 * π * I * ((γ 1 0 : ℤ) : ℂ) *
          (-(((γ 1 0 : ℤ) : ℂ) * 1) / (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 2)))
        (z : ℂ) :=
      (hd0 (w := (z : ℂ)) z.im_pos).sub
        ((Gd_hasDeriv γ (w := (z : ℂ)) z.im_pos).const_mul (1 / (2 * riemannZeta 2)))
    rw [D_rep' hrep z, hD.deriv, ModularGroup.denom_apply] <;> rfl
  have hDE : Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z = (2 * π * I)⁻¹ * e1 z := rfl
  have hc : (2 * (π : ℂ) * I)⁻¹ * (2 * π * I) = 1 := inv_mul_cancel₀ two_pi_I_ne_zero
  have hζ0 : 2 * riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact mul_ne_zero two_ne_zero
      (div_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num))
  have hα : 1 / (2 * riemannZeta 2) * (2 * riemannZeta 2) = 1 := one_div_mul_cancel hζ0
  have hζ : riemannZeta 2 * 6 = (π : ℂ) ^ 2 := by
    rw [riemannZeta_two]
    ring
  have hI : I ^ 2 = -1 := I_sq
  rw [ModularForm.SL_slash_apply]
  simp only [phiF, zpow_neg, zpow_ofNat]
  linear_combination (-1 : ℂ) * h2 + h3 - hDE
    + (2 * (2 * (π : ℂ) * I)⁻¹ * ((γ 1 0 : ℤ) : ℂ) * (denom γ z)⁻¹
        - (EisensteinSeries.E2 (γ • z) * (denom γ z)⁻¹ ^ 2 + EisensteinSeries.E2 z
          - 1 / (2 * riemannZeta 2) * 2 * π * I * ((γ 1 0 : ℤ) : ℂ) * (denom γ z)⁻¹) / 12) * h1
    + (-(((γ 1 0 : ℤ) : ℂ) * (denom γ z)⁻¹ * EisensteinSeries.E2 z * (1 / (2 * riemannZeta 2)) * π * I) / 3
        - ((γ 1 0 : ℤ) : ℂ) ^ 2 * (denom γ z)⁻¹ ^ 2 * (1 / (2 * riemannZeta 2))) * hc
    + (2 * ((γ 1 0 : ℤ) : ℂ) * (denom γ z)⁻¹ * EisensteinSeries.E2 z * I ^ 2 * (2 * (π : ℂ) * I)⁻¹
        + ((γ 1 0 : ℤ) : ℂ) ^ 2 * (denom γ z)⁻¹ ^ 2 * (1 / (2 * riemannZeta 2))) * hα
    + (-(2 / 3) * ((γ 1 0 : ℤ) : ℂ) * (denom γ z)⁻¹ * EisensteinSeries.E2 z * I ^ 2 * (2 * (π : ℂ) * I)⁻¹
          * (1 / (2 * riemannZeta 2))
        - ((γ 1 0 : ℤ) : ℂ) ^ 2 * (denom γ z)⁻¹ ^ 2 * (1 / (2 * riemannZeta 2)) ^ 2 / 3) * hζ
    + (2 * ((γ 1 0 : ℤ) : ℂ) * (denom γ z)⁻¹ * EisensteinSeries.E2 z * (2 * (π : ℂ) * I)⁻¹
        - ((γ 1 0 : ℤ) : ℂ) ^ 2 * (denom γ z)⁻¹ ^ 2 * (1 / (2 * riemannZeta 2)) ^ 2 * π ^ 2 / 3)
        * hI

lemma psiF_slash (γ : SL(2, ℤ)) : psiF ∣[(6 : ℤ)] γ = psiF := by
  have h := Derivative.serreDerivative_slash_invariant (k := 4) phiF_md (phiF_slash γ)
  rw [show (4 : ℤ) + 2 = 6 by norm_num] at h
  exact h

lemma chiF_slash (γ : SL(2, ℤ)) : chiF ∣[(8 : ℤ)] γ = chiF := by
  have h := Derivative.serreDerivative_slash_invariant (k := 6) psiF_md (psiF_slash γ)
  rw [show (6 : ℤ) + 2 = 8 by norm_num] at h
  exact h

lemma omF_slash (γ : SL(2, ℤ)) : omF ∣[(8 : ℤ)] γ = omF := by
  ext z
  have hχ := congrFun (chiF_slash γ) z
  have hφ := congrFun (phiF_slash γ) z
  rw [ModularForm.SL_slash_apply] at hχ hφ ⊢
  have h8 : denom γ z ^ (-8 : ℤ) = denom γ z ^ (-4 : ℤ) * denom γ z ^ (-4 : ℤ) := by
    rw [← zpow_add₀ (UpperHalfPlane.denom_ne_zero _ _)]
    norm_num
  show (chiF (γ • z) + 2 * (phiF (γ • z) * phiF (γ • z))) * denom γ z ^ (-8 : ℤ) =
    chiF z + 2 * (phiF z * phiF z)
  linear_combination hχ + 2 * phiF (γ • z) * phiF (γ • z) * h8
    + 2 * (phiF (γ • z) * denom γ z ^ (-4 : ℤ) + phiF z) * hφ

/-- `Ω` as a cusp form of weight `8`. -/
def omCusp : CuspForm 𝒮ℒ 8 where
  toFun := omF
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact omF_slash A
  holo' := omF_md
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [omF_slash γ]
    exact omF_tendsto

lemma omF_zero (z : ℍ) : omF z = 0 := by
  have hr := CuspForm.rank_eq_zero_of_weight_lt_twelve (k := 8) (by norm_num)
  have h0 : omCusp = 0 := (rank_zero_iff_forall_zero.mp hr) omCusp
  have := DFunLike.congr_fun h0 z
  exact this

/-! ### The Chazy equation -/

def Gphi (w : ℂ) : ℂ := (2 * π * I)⁻¹ * e1 w - 12⁻¹ * (e0 w * e0 w)

def Dphi1 (w : ℂ) : ℂ := (2 * π * I)⁻¹ * e2 w - 12⁻¹ * (e1 w * e0 w + e0 w * e1 w)

def Gpsi (w : ℂ) : ℂ := (2 * π * I)⁻¹ * Dphi1 w - ((4 : ℤ) : ℂ) * 12⁻¹ * e0 w * Gphi w

def Dphi2 (w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * e3 w - 12⁻¹ * (e2 w * e0 w + e1 w * e1 w + (e1 w * e1 w + e0 w * e2 w))

def Dpsi1 (w : ℂ) : ℂ := (2 * π * I)⁻¹ * Dphi2 w -
  (((4 : ℤ) : ℂ) * 12⁻¹ * e1 w * Gphi w + ((4 : ℤ) : ℂ) * 12⁻¹ * e0 w * Dphi1 w)

def Gchi (w : ℂ) : ℂ := (2 * π * I)⁻¹ * Dpsi1 w - ((6 : ℤ) : ℂ) * 12⁻¹ * e0 w * Gpsi w

lemma Gphi_deriv {w : ℂ} (hw : 0 < w.im) : HasDerivAt Gphi (Dphi1 w) w :=
  ((hd1 hw).const_mul ((2 * π * I)⁻¹)).sub (((hd0 hw).mul (hd0 hw)).const_mul 12⁻¹)

lemma Dphi1_deriv {w : ℂ} (hw : 0 < w.im) : HasDerivAt Dphi1 (Dphi2 w) w :=
  ((hd2 hw).const_mul ((2 * π * I)⁻¹)).sub
    ((((hd1 hw).mul (hd0 hw)).add ((hd0 hw).mul (hd1 hw))).const_mul 12⁻¹)

lemma Gpsi_deriv {w : ℂ} (hw : 0 < w.im) : HasDerivAt Gpsi (Dpsi1 w) w :=
  ((Dphi1_deriv hw).const_mul ((2 * π * I)⁻¹)).sub
    (((hd0 hw).const_mul (((4 : ℤ) : ℂ) * 12⁻¹)).mul (Gphi_deriv hw))

lemma rep_phi : ∀ w : ℂ, 0 < w.im → phiF (ofComplex w) = Gphi w := by
  intro w hw
  show Derivative.normalizedDerivOfComplex EisensteinSeries.E2 (ofComplex w) - 12⁻¹ * (EisensteinSeries.E2 (ofComplex w) * EisensteinSeries.E2 (ofComplex w)) = Gphi w
  rw [D_rep (F := EisensteinSeries.E2) (G := e0) (fun _ _ => rfl) hw]
  rfl

lemma rep_psi : ∀ w : ℂ, 0 < w.im → psiF (ofComplex w) = Gpsi w := by
  intro w hw
  show Derivative.normalizedDerivOfComplex phiF (ofComplex w) - ((4 : ℤ) : ℂ) * 12⁻¹ * EisensteinSeries.E2 (ofComplex w) * phiF (ofComplex w) =
    Gpsi w
  rw [D_rep rep_phi hw, (Gphi_deriv hw).deriv, rep_phi w hw]
  rfl

lemma rep_chi : ∀ w : ℂ, 0 < w.im → chiF (ofComplex w) = Gchi w := by
  intro w hw
  show Derivative.normalizedDerivOfComplex psiF (ofComplex w) - ((6 : ℤ) : ℂ) * 12⁻¹ * EisensteinSeries.E2 (ofComplex w) * psiF (ofComplex w) =
    Gchi w
  rw [D_rep rep_psi hw, (Gpsi_deriv hw).deriv, rep_psi w hw]
  rfl

lemma chazy {w : ℂ} (hw : 0 < w.im) :
    π * I * e3 w = 2 * (π * I * e0 w) * (π * I * e2 w) - 3 * (π * I * e1 w) * (π * I * e1 w) := by
  have h0 := omF_zero (ofComplex w)
  have h1 : omF (ofComplex w) = Gchi w + 2 * (Gphi w * Gphi w) := by
    show chiF (ofComplex w) + 2 * (phiF (ofComplex w) * phiF (ofComplex w)) = _
    rw [rep_chi w hw, rep_phi w hw]
  rw [h1] at h0
  simp only [Gchi, Dpsi1, Gpsi, Dphi2, Dphi1, Gphi] at h0
  push_cast at h0
  have hc : (2 * (π : ℂ) * I)⁻¹ * (2 * π * I) = 1 := inv_mul_cancel₀ two_pi_I_ne_zero
  linear_combination (π * I * (2 * π * I) ^ 3) * h0
    - (π * I * ((((2 * (π : ℂ) * I)⁻¹ * (2 * π * I)) ^ 2 + (2 * (π : ℂ) * I)⁻¹ * (2 * π * I) + 1)
        * e3 w - ((2 * (π : ℂ) * I)⁻¹ * (2 * π * I) + 1)
          * (2 * π * I * e0 w * e2 w - 3 * π * I * e1 w * e1 w))) * hc

/-! ### The polynomial system and its solution -/

def Psys : OMA.S_mo_408356.Field :=
  ![MvPolynomial.X 1, MvPolynomial.X 2,
    MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 2 -
      MvPolynomial.C 3 * MvPolynomial.X 1 * MvPolynomial.X 1]

lemma vel0 (x : Fin 3 → ℂ) : OMA.S_mo_408356.velocity Psys x 0 = x 1 := by
  simp [OMA.S_mo_408356.velocity, Psys]

lemma vel1 (x : Fin 3 → ℂ) : OMA.S_mo_408356.velocity Psys x 1 = x 2 := by
  simp [OMA.S_mo_408356.velocity, Psys]

lemma vel2 (x : Fin 3 → ℂ) :
    OMA.S_mo_408356.velocity Psys x 2 = 2 * x 0 * x 2 - 3 * x 1 * x 1 := by
  simp [OMA.S_mo_408356.velocity, Psys] <;> ring

def fsol (w : ℂ) : Fin 3 → ℂ := ![π * I * e0 w, π * I * e1 w, π * I * e2 w]

lemma solves : OMA.S_mo_408356.Solves Psys {z : ℂ | 0 < z.im} fsol := by
  intro z hz i
  have hz' : 0 < z.im := hz
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl
  · rw [vel0]
    exact (hd0 hz').const_mul (π * I)
  · rw [vel1]
    exact (hd1 hz').const_mul (π * I)
  · rw [vel2]
    exact ((hd2 hz').const_mul (π * I)).congr_deriv (chazy hz')

/-! ### Natural boundary -/

lemma phi_large : ∃ A : ℝ, ∀ w : ℍ, A ≤ UpperHalfPlane.im w → (1 : ℝ) / 24 < ‖phiF w‖ := by
  have h := (Metric.tendsto_nhds.mp phiF_tendsto) (1 / 24) (by norm_num)
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp h
  refine ⟨A, fun w hw => ?_⟩
  have h1 : dist (phiF w) (0 - 12⁻¹ * (1 * 1)) < 1 / 24 := hA w hw
  have h2 : ‖(0 - 12⁻¹ * (1 * 1) : ℂ)‖ = 1 / 12 := by norm_num
  have h3 := norm_sub_norm_le (0 - 12⁻¹ * (1 * 1) : ℂ) (phiF w)
  rw [dist_eq_norm, norm_sub_rev] at h1
  linarith

lemma blowup (q : ℚ) (M δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ M < ‖phiF (ofComplex ((q : ℂ) + (t : ℂ) * I))‖ := by
  obtain ⟨A, hA⟩ := phi_large
  have hcop : Int.gcd q.num (q.den : ℤ) = 1 := by
    first
    | exact q.reduced
    | simpa [Int.gcd, Nat.coprime_iff_gcd_eq_one] using q.reduced
  have hbez := Int.gcd_eq_gcd_ab q.num (q.den : ℤ)
  rw [hcop] at hbez
  push_cast at hbez
  obtain ⟨γ, hγ0, hγ1⟩ : ∃ γ : SL(2, ℤ), γ 1 0 = (q.den : ℤ) ∧ γ 1 1 = -q.num :=
    ⟨⟨!![-(Int.gcdA q.num (q.den : ℤ)), -(Int.gcdB q.num (q.den : ℤ)); (q.den : ℤ), -q.num],
      by rw [Matrix.det_fin_two_of]; linear_combination -hbez⟩, rfl, rfl⟩
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hK : (0 : ℝ) < max A 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨t, ht0, htδ, ht1, htA, htM⟩ : ∃ t : ℝ, 0 < t ∧ t < δ ∧ t ≤ 1 ∧
      t ≤ 1 / ((q.den : ℝ) ^ 2 * max A 1) ∧ t ≤ 1 / (48 * (q.den : ℝ) ^ 4 * (|M| + 1)) := by
    have e1 : 0 < 1 / ((q.den : ℝ) ^ 2 * max A 1) := div_pos one_pos (mul_pos (pow_pos hd 2) hK)
    have e2 : 0 < 1 / (48 * (q.den : ℝ) ^ 4 * (|M| + 1)) :=
      div_pos one_pos (mul_pos (mul_pos (by norm_num) (pow_pos hd 4)) (by positivity))
    refine ⟨min (δ / 2) (min (1 / 2) (min (1 / ((q.den : ℝ) ^ 2 * max A 1))
      (1 / (48 * (q.den : ℝ) ^ 4 * (|M| + 1))))),
      lt_min (half_pos hδ) (lt_min (by norm_num) (lt_min e1 e2)), ?_, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t, ht0, htδ, ?_⟩
  have hτ : 0 < ((q : ℂ) + (t : ℂ) * I).im := by simpa using ht0
  obtain ⟨τ, hτc⟩ : ∃ τ : ℍ, (τ : ℂ) = (q : ℂ) + (t : ℂ) * I := ⟨⟨_, hτ⟩, rfl⟩
  rw [← hτc, ofComplex_apply]
  have hτim : UpperHalfPlane.im τ = t := by
    show (τ : ℂ).im = t
    rw [hτc]
    simp
  have hrel := congrFun (phiF_slash γ) τ
  rw [ModularForm.SL_slash_apply] at hrel
  have hden : denom γ τ = (((q.den : ℝ) * t : ℝ) : ℂ) * I := by
    rw [ModularGroup.denom_apply, hγ0, hγ1, hτc]
    have hq : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by exact_mod_cast Rat.mul_den_eq_num q
    push_cast
    linear_combination hq
  have hpos : (0 : ℝ) < (q.den : ℝ) * t := mul_pos hd ht0
  have hnormD : ‖denom γ τ‖ = (q.den : ℝ) * t := by
    rw [hden, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos]
  have him : UpperHalfPlane.im (γ • τ) = t / ((q.den : ℝ) * t * ((q.den : ℝ) * t)) := by
    rw [ModularGroup.im_smul_eq_div_normSq, hden, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_I, mul_one, hτim]
  have hAle : A ≤ UpperHalfPlane.im (γ • τ) := by
    rw [him, le_div_iff₀ (mul_pos hpos hpos)]
    have h1 : t * ((q.den : ℝ) ^ 2 * max A 1) ≤ 1 := by
      rwa [le_div_iff₀ (mul_pos (pow_pos hd 2) hK)] at htA
    have h2 : A * ((q.den : ℝ) ^ 2 * t ^ 2) ≤ max A 1 * ((q.den : ℝ) ^ 2 * t ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h3 : t * (t * ((q.den : ℝ) ^ 2 * max A 1)) ≤ t * 1 :=
      mul_le_mul_of_nonneg_left h1 ht0.le
    nlinarith [h2, h3]
  have hbig := hA (γ • τ) hAle
  have hn : ‖phiF τ‖ = ‖phiF (γ • τ)‖ / ((q.den : ℝ) * t) ^ 4 := by
    rw [← hrel, norm_mul, norm_zpow, hnormD, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  rw [hn, lt_div_iff₀ (pow_pos hpos 4)]
  have h4 : t ^ 4 ≤ t := pow_le_of_le_one ht0.le ht1 (by norm_num)
  have h5 : t * (48 * (q.den : ℝ) ^ 4 * (|M| + 1)) ≤ 1 := by
    rwa [le_div_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos hd 4)) (by positivity))] at htM
  have h6 : M ≤ |M| + 1 := by linarith [le_abs_self M]
  have h8 : M * ((q.den : ℝ) * t) ^ 4 ≤ (|M| + 1) * ((q.den : ℝ) * t) ^ 4 :=
    mul_le_mul_of_nonneg_right h6 (by positivity)
  have h9 : (|M| + 1) * ((q.den : ℝ) ^ 4 * t ^ 4) ≤ (|M| + 1) * ((q.den : ℝ) ^ 4 * t) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
  nlinarith [h8, h9, h5, hbig]

/-! ### The leaf -/

def PhiMap (x : Fin 3 → ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ((π * I)⁻¹ * x 1) - 12⁻¹ * (((π * I)⁻¹ * x 0) * ((π * I)⁻¹ * x 0))

lemma PhiMap_cont : Continuous PhiMap := by
  unfold PhiMap
  fun_prop

lemma PhiMap_fsol {w : ℂ} (hw : 0 < w.im) : PhiMap (fsol w) = phiF (ofComplex w) := by
  rw [rep_phi w hw]
  have hπI : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  show (2 * π * I)⁻¹ * ((π * I)⁻¹ * (π * I * e1 w)) -
    12⁻¹ * (((π * I)⁻¹ * (π * I * e0 w)) * ((π * I)⁻¹ * (π * I * e0 w))) = Gphi w
  rw [inv_mul_cancel_left₀ hπI, inv_mul_cancel_left₀ hπI]
  rfl

lemma leaf : OMA.S_mo_408356.IsGraphLeaf Psys {z : ℂ | 0 < z.im} fsol := by
  have hUo : IsOpen {z : ℂ | 0 < z.im} := isOpen_upperHalfPlaneSet
  have hUc : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
  refine ⟨hUo, hUc.isConnected ⟨I, by simp⟩, solves, ?_⟩
  rintro c r g hg ⟨z0, ⟨hz0U, hz0B⟩, hfg⟩
  have hfa : ∀ i, AnalyticOnNhd ℂ (fun t => fsol t i) {z : ℂ | 0 < z.im} := fun i =>
    DifferentiableOn.analyticOnNhd
      (fun w hw => (solves w hw i).differentiableAt.differentiableWithinAt) hUo
  have hga : ∀ i, AnalyticOnNhd ℂ (fun t => g t i) (ball c r) := fun i =>
    DifferentiableOn.analyticOnNhd
      (fun w hw => (hg w hw i).differentiableAt.differentiableWithinAt) isOpen_ball
  have hfgi : ∀ i, (fun t => fsol t i) =ᶠ[𝓝 z0] (fun t => g t i) := fun i =>
    hfg.mono fun x hx => congrFun hx i
  have hEqV : ∀ i, EqOn (fun t => fsol t i) (fun t => g t i)
      (ball c r ∩ {z : ℂ | 0 < z.im}) := fun i =>
    ((hfa i).mono inter_subset_right).eqOn_of_preconnected_of_eventuallyEq
      ((hga i).mono inter_subset_left) ((convex_ball c r).inter hUc).isPreconnected
      ⟨hz0B, hz0U⟩ (hfgi i)
  by_cases hsub : ball c r ⊆ {z : ℂ | 0 < z.im}
  · refine ⟨hsub, fun w hw => funext fun i => ?_⟩
    exact hEqV i ⟨hw, hsub hw⟩
  · exfalso
    obtain ⟨w1, hw1B, hw1U⟩ := Set.not_subset.mp hsub
    have hw1 : w1.im ≤ 0 := by simpa using hw1U
    have hz0 : 0 < z0.im := hz0U
    have hden : 0 < z0.im - w1.im := by linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = z0.im / (z0.im - w1.im) := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg hz0.le hden.le
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hden]; linarith
    have hsm : s * (z0.im - w1.im) = z0.im := by rw [hs]; exact div_mul_cancel₀ _ hden.ne'
    have hp0B : z0 + s • (w1 - z0) ∈ ball c r :=
      (convex_ball c r).add_smul_sub_mem hz0B hw1B ⟨hs0, hs1⟩
    have hp0im : (z0 + s • (w1 - z0)).im = 0 := by
      rw [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]
      linear_combination (-1 : ℝ) * hsm
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hp0B)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show (z0 + s • (w1 - z0)).re - ε < (z0 + s • (w1 - z0)).re + ε by linarith)
    have hqB : (q : ℂ) ∈ ball (z0 + s • (w1 - z0)) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖(q : ℂ) - (z0 + s • (w1 - z0))‖
          ≤ |((q : ℂ) - (z0 + s • (w1 - z0))).re| + |((q : ℂ) - (z0 + s • (w1 - z0))).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |(q : ℝ) - (z0 + s • (w1 - z0)).re| := by
            rw [Complex.sub_im, hp0im, Complex.sub_re, Complex.ratCast_re, Complex.ratCast_im,
              sub_zero, abs_zero, add_zero]
        _ < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hqC : (q : ℂ) ∈ ball c r := hεB hqB
    obtain ⟨ε', hε', hε'B⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hqC)
    have hgc : ContinuousAt g (q : ℂ) :=
      continuousAt_pi.mpr fun i => (hg _ hqC i).continuousAt
    have hΦg : ContinuousAt (fun w => PhiMap (g w)) (q : ℂ) := PhiMap_cont.continuousAt.comp hgc
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp hΦg 1 one_pos
    obtain ⟨t, ht0, htlt, hbig⟩ := blowup q (‖PhiMap (g q)‖ + 1) (min ε' δ) (lt_min hε' hδ)
    have hwq : dist ((q : ℂ) + (t : ℂ) * I) (q : ℂ) = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have hwB : (q : ℂ) + (t : ℂ) * I ∈ ball c r := by
      apply hε'B
      rw [Metric.mem_ball, hwq]
      exact lt_of_lt_of_le htlt (min_le_left _ _)
    have hwU : 0 < ((q : ℂ) + (t : ℂ) * I).im := by simpa using ht0
    have hfgw : fsol ((q : ℂ) + (t : ℂ) * I) = g ((q : ℂ) + (t : ℂ) * I) :=
      funext fun i => hEqV i ⟨hwB, hwU⟩
    have hlt : dist (PhiMap (g ((q : ℂ) + (t : ℂ) * I))) (PhiMap (g q)) < 1 := by
      apply hδc
      rw [hwq]
      exact lt_of_lt_of_le htlt (min_le_right _ _)
    have hn : ‖PhiMap (g ((q : ℂ) + (t : ℂ) * I))‖ < ‖PhiMap (g q)‖ + 1 := by
      have := norm_sub_norm_le (PhiMap (g ((q : ℂ) + (t : ℂ) * I))) (PhiMap (g q))
      rw [dist_eq_norm] at hlt
      linarith
    rw [← hfgw, PhiMap_fsol hwU] at hn
    linarith

/-! ### The subharmonic function -/

lemma circAvg (z : ℂ) (r : ℝ) : Real.circleAverage (fun w : ℂ => -w.im) z r = -z.im := by
  have h1 : (fun w : ℂ => -w.im) = (Complex.reCLM : ℂ →L[ℝ] ℝ) ∘ (fun w : ℂ => I * w) := by
    funext w
    simp
  have hd : Differentiable ℂ (fun w : ℂ => I * w) := by fun_prop
  rw [h1, ContinuousLinearMap.circleAverage_comp_comm _
      (hd.continuous.continuousOn.circleIntegrable'),
    DiffContOnCl.circleAverage hd.diffContOnCl]
  simp

lemma subh : OMA.S_mo_408356.Subharmonic {z : ℂ | 0 < z.im} (fun z => -z.im) := by
  refine ⟨Complex.continuous_im.neg.continuousOn.upperSemicontinuousOn, fun z r _ _ => ?_⟩
  rw [circAvg] <;> exact le_rfl

lemma bdd : BddAbove ((fun z : ℂ => -z.im) '' {z : ℂ | 0 < z.im}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact neg_nonpos.mpr (le_of_lt (show 0 < w.im from hw))

end

end OMA.mo_408356_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408356.main) := by
  intro h
  obtain ⟨a, ha⟩ := h OMA.mo_408356_proof.Psys {z : ℂ | 0 < z.im} OMA.mo_408356_proof.fsol
    OMA.mo_408356_proof.leaf (fun z => -z.im) OMA.mo_408356_proof.subh OMA.mo_408356_proof.bdd
  have h1 := ha Complex.I (by simp)
  have h2 := ha (2 * Complex.I) (by simp)
  simp at h1 h2
  linarith
