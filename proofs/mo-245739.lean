import OMAStatements.S_mo_245739
import Mathlib

namespace OMA.BandLim
open MeasureTheory FourierTransform Set Filter
open OMA.S_mo_245739

/-! ### a nonnegative band-limited kernel -/

theorem translate_fourier (φ : SchwartzMap ℝ ℂ) (t x : ℝ) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ (-t) φ)) x =
      Complex.exp (((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I) * (𝓕 φ) x := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  have h1 : ∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I) •
        (SchwartzMap.compSubConstCLM ℂ (-t) φ) v =
      ∫ v : ℝ, (fun w : ℝ => Complex.exp (((-2 * Real.pi * (w + -t) * x : ℝ) : ℂ) * Complex.I) •
        φ w) (v - -t) := by
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    show Complex.exp (((-2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I) • φ (v - -t) =
      Complex.exp (((-2 * Real.pi * (v - -t + -t) * x : ℝ) : ℂ) * Complex.I) • φ (v - -t)
    rw [show v - -t + -t = v by ring]
  have h2 : ∫ v : ℝ, (fun w : ℝ =>
        Complex.exp (((-2 * Real.pi * (w + -t) * x : ℝ) : ℂ) * Complex.I) • φ w) (v - -t) =
      ∫ v : ℝ, Complex.exp (((-2 * Real.pi * (v + -t) * x : ℝ) : ℂ) * Complex.I) • φ v :=
    integral_sub_right_eq_self (fun w : ℝ =>
      Complex.exp (((-2 * Real.pi * (w + -t) * x : ℝ) : ℂ) * Complex.I) • φ w) (-t)
  have h3 : ∫ v : ℝ, Complex.exp (((-2 * Real.pi * (v + -t) * x : ℝ) : ℂ) * Complex.I) • φ v =
      ∫ v : ℝ, Complex.exp (((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I) • φ v) := by
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    show Complex.exp (((-2 * Real.pi * (v + -t) * x : ℝ) : ℂ) * Complex.I) * φ v =
      Complex.exp (((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I) * φ v)
    have e : -2 * Real.pi * (v + -t) * x = 2 * Real.pi * t * x + -2 * Real.pi * v * x := by ring
    rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, e]
  rw [h1, h2, h3]
  exact integral_const_mul _ _

theorem base_kernel : ∃ k : ℝ → ℝ, Continuous k ∧ (∀ x, 0 ≤ k x) ∧ Integrable k ∧
    0 < ∫ x, k x ∧ (∃ C, ∀ x, x ^ 2 * k x ≤ C) ∧
    ∀ t : ℝ, 2 ≤ |t| → 𝓕 (fun x : ℝ => (k x : ℂ)) t = 0 := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φf : ℝ → ℂ := fun x => ((ψ x : ℝ) : ℂ)
  have hsm : ContDiff ℝ (⊤ : ℕ∞) φf := Complex.ofRealCLM.contDiff.comp ψ.contDiff
  have hz : ∀ x : ℝ, 1 ≤ |x| → φf x = 0 := by
    intro x hx
    have h1 : ψ x = 0 := ψ.zero_of_le_dist (by
      show (1 : ℝ) ≤ dist x 0
      rw [Real.dist_eq, sub_zero]
      exact hx)
    show ((ψ x : ℝ) : ℂ) = 0
    rw [h1, Complex.ofReal_zero]
  have hcs : HasCompactSupport φf := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 1) fun x hx => hz x ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx
    exact hx.le
  have h0 : φf 0 = 1 := by
    have h1 : ψ 0 = 1 := ψ.one_of_mem_closedBall (by
      show (0 : ℝ) ∈ Metric.closedBall 0 (1 / 2)
      rw [Metric.mem_closedBall, dist_self]
      norm_num)
    show ((ψ 0 : ℝ) : ℂ) = 1
    rw [h1, Complex.ofReal_one]
  let φ : SchwartzMap ℝ ℂ := hcs.toSchwartzMap hsm
  have hφ : ∀ x, φ x = φf x := fun x => rfl
  let H : SchwartzMap ℝ ℂ := 𝓕 φ
  have hHc : Continuous fun x => ‖H x‖ ^ 2 := H.continuous.norm.pow 2
  refine ⟨fun x => ‖H x‖ ^ 2, hHc, fun x => sq_nonneg _, ?_, ?_, ?_, ?_⟩
  · obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ x, ‖H x‖ ≤ D :=
      ⟨_, fun x => SchwartzMap.norm_le_seminorm ℝ H x⟩
    refine Integrable.mono' (H.integrable.norm.const_mul D) hHc.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _)
  · have h1 : ∫ x, ‖H x‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 := SchwartzMap.integral_norm_sq_fourier φ
    rw [h1]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (φ.continuous.norm.pow 2) ?_ (fun x => sq_nonneg _) ?_
    · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 1) fun x hx => ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx
      show ‖φf x‖ ^ 2 = 0
      rw [hz x hx.le, norm_zero]
      norm_num
    · show ‖φf 0‖ ^ 2 ≠ 0
      rw [h0, norm_one]
      norm_num
  · refine ⟨(SchwartzMap.seminorm ℝ 1 0 H) ^ 2, fun x => ?_⟩
    have h1 : ‖x‖ ^ 1 * ‖H x‖ ≤ SchwartzMap.seminorm ℝ 1 0 H :=
      SchwartzMap.norm_pow_mul_le_seminorm ℝ H 1 x
    rw [pow_one] at h1
    have h2 : x ^ 2 * ‖H x‖ ^ 2 = (‖x‖ * ‖H x‖) ^ 2 := by
      rw [mul_pow, Real.norm_eq_abs, sq_abs]
    show x ^ 2 * ‖H x‖ ^ 2 ≤ _
    rw [h2]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1 2
  · intro t ht
    have h1 := SchwartzMap.integral_inner_fourier_fourier (SchwartzMap.compSubConstCLM ℂ (-t) φ) φ
    have h2 : ∫ x, inner ℂ ((SchwartzMap.compSubConstCLM ℂ (-t) φ) x) (φ x) = 0 := by
      have h3 : ∀ x, inner ℂ ((SchwartzMap.compSubConstCLM ℂ (-t) φ) x) (φ x) = 0 := by
        intro x
        by_cases hx : 1 ≤ |x|
        · rw [hφ x, hz x hx, inner_zero_right]
        · have h4 : (SchwartzMap.compSubConstCLM ℂ (-t) φ) x = φf (x - -t) := rfl
          have h5 : 1 ≤ |x - -t| := by
            rw [sub_neg_eq_add]
            have h6 : |t| ≤ |x + t| + |x| := by
              have h6' := norm_add_le (x + t) (-x)
              rw [show x + t + -x = t by ring, norm_neg] at h6'
              exact h6'
            have h7 := not_le.1 hx
            linarith
          rw [h4, hz _ h5, inner_zero_left]
      rw [integral_congr_ae (ae_of_all _ h3), integral_zero]
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h1.trans h2)
    show Complex.exp (((-2 * Real.pi * x * t : ℝ) : ℂ) * Complex.I) * ((‖H x‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ ((𝓕 (SchwartzMap.compSubConstCLM ℂ (-t) φ)) x) ((𝓕 φ) x)
    have key : ∀ z E : ℂ, inner ℂ (E * z) z = (starRingEnd ℂ) E * ((‖z‖ : ℝ) : ℂ) ^ 2 :=
      fun z E => (inner_smul_left z z E).trans
        (congrArg (fun w : ℂ => (starRingEnd ℂ) E * w) (inner_self_eq_norm_sq_to_K z))
    have e2 : (starRingEnd ℂ) (Complex.exp (((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((-2 * Real.pi * x * t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      push_cast
      ring
    rw [translate_fourier φ t x]
    refine Eq.trans ?_ (key _ _).symm
    rw [e2]
    exact congrArg (fun w : ℂ => Complex.exp (((-2 * Real.pi * x * t : ℝ) : ℂ) * Complex.I) * w)
      (Complex.ofReal_pow ‖H x‖ 2)

theorem kernel {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) : ∃ (κ : ℝ → ℝ) (T : ℝ), Continuous κ ∧
    (∀ y, 0 ≤ κ y) ∧ Integrable κ ∧ ∫ y, κ y = 1 ∧
    (∀ y, δ < |y| → κ y ≤ M * (1 + y ^ 2)⁻¹) ∧
    ∀ t : ℝ, T ≤ |t| → 𝓕 (fun x : ℝ => (κ x : ℂ)) t = 0 := by
  obtain ⟨k, kc, k0, ki, kp, ⟨C, hC⟩, kf⟩ := base_kernel
  have hC0 : 0 ≤ C := by
    have := hC 0
    simpa using this
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x, k x := ⟨_, rfl⟩
  rw [← hI] at kp
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + 1 / δ ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = C * q / (I * M) + 1 := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    have : 0 ≤ C * q / (I * M) := by positivity
    linarith
  have hSM : C * q ≤ S * (I * M) := by
    have h1 : C * q / (I * M) * (I * M) = C * q := div_mul_cancel₀ _ (by positivity)
    have h2 : 0 < I * M := by positivity
    rw [hS, add_mul, h1]
    linarith
  refine ⟨fun y => S / I * k (S * y), 2 * S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (kc.comp (continuous_const.mul continuous_id))
  · intro y
    exact mul_nonneg (div_nonneg hS0.le kp.le) (k0 _)
  · exact (ki.comp_mul_left' hS0.ne').const_mul _
  · show ∫ y, S / I * k (S * y) = 1
    rw [integral_const_mul, Measure.integral_comp_mul_left, ← hI, abs_of_pos (inv_pos.2 hS0),
      smul_eq_mul]
    field_simp
  · intro y hy
    show S / I * k (S * y) ≤ M * (1 + y ^ 2)⁻¹
    have hp : 0 < 1 + y ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hp]
    have h1 : δ ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ hδ.le hy.le 2
    have h2 : 1 + y ^ 2 ≤ y ^ 2 * q := by
      have h3 : 1 ≤ y ^ 2 * (1 / δ ^ 2) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        linarith
      rw [hq]
      linarith
    have h4 : (S * y) ^ 2 * k (S * y) ≤ C := hC (S * y)
    have hkn := k0 (S * y)
    have hSI : 0 < S / I := div_pos hS0 kp
    calc S / I * k (S * y) * (1 + y ^ 2) ≤ S / I * k (S * y) * (y ^ 2 * q) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hSI.le hkn)
      _ = ((S * y) ^ 2 * k (S * y)) * (q / (S * I)) := by
          field_simp
      _ ≤ C * (q / (S * I)) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = C * q / (S * I) := by ring
      _ ≤ M := by
          rw [div_le_iff₀ (by positivity)]
          linarith
  · intro t ht
    have h1 := kf (t / S) (by
      rw [abs_div, abs_of_pos hS0, le_div_iff₀ hS0]
      exact ht)
    show 𝓕 (fun x : ℝ => ((S / I * k (S * x) : ℝ) : ℂ)) t = 0
    rw [Real.fourier_real_eq_integral_exp_smul] at h1 ⊢
    have h2 : ∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I) •
          ((S / I * k (S * v) : ℝ) : ℂ) =
        ∫ v : ℝ, (fun w : ℝ => ((S / I : ℝ) : ℂ) *
          (Complex.exp (((-2 * Real.pi * w * (t / S) : ℝ) : ℂ) * Complex.I) • (k w : ℂ)))
            (S * v) := by
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      show Complex.exp (((-2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I) *
          ((S / I * k (S * v) : ℝ) : ℂ) = ((S / I : ℝ) : ℂ) *
        (Complex.exp (((-2 * Real.pi * (S * v) * (t / S) : ℝ) : ℂ) * Complex.I) * (k (S * v) : ℂ))
      have h3 : -2 * Real.pi * (S * v) * (t / S) = -2 * Real.pi * v * t := by
        field_simp
      rw [h3]
      push_cast
      ring
    rw [h2, Measure.integral_comp_mul_left (fun w : ℝ => ((S / I : ℝ) : ℂ) *
      (Complex.exp (((-2 * Real.pi * w * (t / S) : ℝ) : ℂ) * Complex.I) • (k w : ℂ))) S, integral_const_mul, h1, mul_zero, smul_zero]

/-! ### convolution -/

noncomputable def cv (κ G : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, κ y * G (x - y)

theorem cv_integrable {κ G : ℝ → ℝ} (hκ : Integrable κ) (hG : Integrable G) :
    Integrable (cv κ G) :=
  hκ.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hG

theorem cv_integral {κ G : ℝ → ℝ} (hκ : Integrable κ) (hG : Integrable G) :
    ∫ x, cv κ G x = (∫ y, κ y) * ∫ x, G x :=
  integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hκ hG

theorem cv_fourier {κ G : ℝ → ℝ} (hκ : Integrable κ) (hG : Integrable G) (t : ℝ) :
    𝓕 (fun x : ℝ => (cv κ G x : ℂ)) t =
      𝓕 (fun x : ℝ => (κ x : ℂ)) t * 𝓕 (fun x : ℝ => (G x : ℂ)) t := by
  refine Eq.trans ?_ (Real.fourier_mul_convolution_eq (R := ℂ) (f₁ := fun x : ℝ => (κ x : ℂ))
    (f₂ := fun x : ℝ => (G x : ℂ)) hκ.ofReal hG.ofReal t)
  refine congrArg (fun F : ℝ → ℂ => 𝓕 F t) ?_
  funext x
  show ((∫ y, κ y * G (x - y) : ℝ) : ℂ) = ∫ y, (κ y : ℂ) * (G (x - y) : ℂ)
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show ((κ y * G (x - y) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul]

theorem prod_int {κ G : ℝ → ℝ} (hκ : Integrable κ) (h0 : ∀ y, 0 ≤ κ y) (hG : Measurable G)
    {B : ℝ} (hG0 : ∀ u, 0 ≤ G u) (hB : ∀ u, G u ≤ B) (x : ℝ) :
    Integrable fun y => κ y * G (x - y) := by
  refine Integrable.mono' (hκ.mul_const B) ?_ (ae_of_all _ fun y => ?_)
  · exact hκ.aestronglyMeasurable.mul
      (hG.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (h0 y) (hG0 _))]
    exact mul_le_mul_of_nonneg_left (hB _) (h0 y)

theorem cv_lower {κ G : ℝ → ℝ} {δ M B m : ℝ} (hκ : Integrable κ) (h0 : ∀ y, 0 ≤ κ y)
    (h1 : ∫ y, κ y = 1) (hb : ∀ y, δ < |y| → κ y ≤ M * (1 + y ^ 2)⁻¹) (hM : 0 ≤ M)
    (hG : Measurable G) (hG0 : ∀ u, 0 ≤ G u) (hB : ∀ u, G u ≤ B) (hm : 0 ≤ m) (x : ℝ)
    (h : ∀ y, |y| ≤ δ → m ≤ G (x - y)) : m * (1 - M * Real.pi) ≤ cv κ G x := by
  have hi : Integrable fun y : ℝ => M * (1 + y ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul M
  have e : ∫ y, m * (κ y - M * (1 + y ^ 2)⁻¹) = m * (1 - M * Real.pi) := by
    rw [integral_const_mul, integral_sub hκ hi, h1, integral_const_mul,
      integral_univ_inv_one_add_sq]
  rw [← e]
  refine integral_mono ((hκ.sub hi).const_mul m) (prod_int hκ h0 hG hG0 hB x) fun y => ?_
  show m * (κ y - M * (1 + y ^ 2)⁻¹) ≤ κ y * G (x - y)
  have hq : 0 ≤ M * (1 + y ^ 2)⁻¹ := by positivity
  by_cases hy : |y| ≤ δ
  · have h2 := mul_le_mul_of_nonneg_left (h y hy) (h0 y)
    have h3 := mul_nonneg hm hq
    linarith
  · have h2 := hb y (not_le.1 hy)
    have h3 := mul_nonneg hm (sub_nonneg.2 h2)
    have h4 := mul_nonneg (h0 y) (hG0 (x - y))
    linarith

theorem peetre (y u : ℝ) : (1 + y ^ 2)⁻¹ ≤ 2 * (1 + u ^ 2) * (1 + (y + u) ^ 2)⁻¹ := by
  have hp : 0 < 1 + y ^ 2 := by positivity
  have hr : 0 < 1 + (y + u) ^ 2 := by positivity
  rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hp hr]
  nlinarith [sq_nonneg (y - u), sq_nonneg (y * u)]

theorem cv_upper {κ G W : ℝ → ℝ} {δ M B m : ℝ} (hκ : Integrable κ) (h0 : ∀ y, 0 ≤ κ y)
    (h1 : ∫ y, κ y = 1) (hb : ∀ y, δ < |y| → κ y ≤ M * (1 + y ^ 2)⁻¹) (hM : 0 ≤ M)
    (hG : Measurable G) (hG0 : ∀ u, 0 ≤ G u) (hB : ∀ u, G u ≤ B) (hW : Integrable W)
    (hGW : ∀ u, (1 + u ^ 2) * G u ≤ W u) (hm : 0 ≤ m) (x : ℝ)
    (h : ∀ y, |y| ≤ δ → G (x - y) ≤ m) :
    cv κ G x ≤ m + 2 * M * (1 + x ^ 2)⁻¹ * ∫ u, W u := by
  have hW' : Integrable fun y => 2 * M * (1 + x ^ 2)⁻¹ * W (x - y) :=
    (hW.comp_sub_left x).const_mul _
  have e : ∫ y, (m * κ y + 2 * M * (1 + x ^ 2)⁻¹ * W (x - y)) =
      m + 2 * M * (1 + x ^ 2)⁻¹ * ∫ u, W u := by
    rw [integral_add (hκ.const_mul m) hW', integral_const_mul, integral_const_mul, h1, mul_one,
      integral_sub_left_eq_self W volume x]
  rw [← e]
  refine integral_mono (prod_int hκ h0 hG hG0 hB x) ((hκ.const_mul m).add hW') fun y => ?_
  show κ y * G (x - y) ≤ m * κ y + 2 * M * (1 + x ^ 2)⁻¹ * W (x - y)
  have hq : 0 ≤ 2 * M * (1 + x ^ 2)⁻¹ := by positivity
  have hW0 : 0 ≤ W (x - y) := le_trans (mul_nonneg (by positivity) (hG0 _)) (hGW _)
  by_cases hy : |y| ≤ δ
  · have h2 := mul_le_mul_of_nonneg_left (h y hy) (h0 y)
    have h3 := mul_nonneg hq hW0
    linarith
  · have h2 := mul_le_mul_of_nonneg_right (hb y (not_le.1 hy)) (hG0 (x - y))
    have h3 := peetre y (x - y)
    rw [add_sub_cancel] at h3
    have h4 : (1 + y ^ 2)⁻¹ * G (x - y) ≤ 2 * (1 + x ^ 2)⁻¹ * W (x - y) := by
      calc (1 + y ^ 2)⁻¹ * G (x - y)
          ≤ 2 * (1 + (x - y) ^ 2) * (1 + x ^ 2)⁻¹ * G (x - y) :=
            mul_le_mul_of_nonneg_right h3 (hG0 _)
        _ = 2 * (1 + x ^ 2)⁻¹ * ((1 + (x - y) ^ 2) * G (x - y)) := by ring
        _ ≤ 2 * (1 + x ^ 2)⁻¹ * W (x - y) :=
            mul_le_mul_of_nonneg_left (hGW _) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 hM
    have h6 := mul_nonneg hm (h0 y)
    linarith

/-! ### truncated exponentials -/

noncomputable def ex (a : ℝ) : ℝ → ℝ := indicator (Ioi a) fun y => Real.exp (-y)

theorem ex_integrable (a : ℝ) : Integrable (ex a) :=
  (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_exp_neg_Ioi a)

theorem ex_integral (a : ℝ) : ∫ x, ex a x = Real.exp (-a) := by
  unfold ex
  rw [integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi]

theorem ex_measurable (a : ℝ) : Measurable (ex a) :=
  (Real.measurable_exp.comp measurable_neg).indicator measurableSet_Ioi

theorem ex_nonneg (a x : ℝ) : 0 ≤ ex a x :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x

theorem ex_of_lt {a x : ℝ} (h : a < x) : ex a x = Real.exp (-x) :=
  indicator_of_mem (show x ∈ Ioi a from h) _

theorem ex_of_le {a x : ℝ} (h : x ≤ a) : ex a x = 0 :=
  indicator_of_notMem (show x ∉ Ioi a from not_lt.2 h) _

theorem ex_le (a x : ℝ) : ex a x ≤ Real.exp (-a) := by
  rcases le_or_gt x a with h | h
  · rw [ex_of_le h]
    exact (Real.exp_pos _).le
  · rw [ex_of_lt h]
    exact Real.exp_le_exp.2 (by linarith)

noncomputable def W : ℝ → ℝ := indicator (Ioi 0) fun y => 8 * Real.exp (-(1 / 2) * y)

theorem W_integrable : Integrable W :=
  (integrable_indicator_iff measurableSet_Ioi).2
    (Integrable.const_mul (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)) 8)

theorem W_nonneg (x : ℝ) : 0 ≤ W x :=
  indicator_nonneg (fun _ _ => mul_nonneg (by norm_num) (Real.exp_pos _).le) x

theorem ex_W {a : ℝ} (ha : 0 ≤ a) (u : ℝ) : (1 + u ^ 2) * ex a u ≤ W u := by
  rcases le_or_gt u a with h | h
  · rw [ex_of_le h, mul_zero]
    exact W_nonneg u
  · have hu : 0 < u := lt_of_le_of_lt ha h
    have hW : W u = 8 * Real.exp (-(1 / 2) * u) := indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu) _
    rw [ex_of_lt h, hW]
    have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ u / 2)
    have h2 : 1 + u ^ 2 ≤ 8 * Real.exp (u / 2) := by
      have h3 : (u / 2) ^ 2 = u ^ 2 / 4 := by ring
      rw [h3] at h1
      linarith
    calc (1 + u ^ 2) * Real.exp (-u) ≤ 8 * Real.exp (u / 2) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 8 * Real.exp (-(1 / 2) * u) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-! ### the sandwich -/

theorem half (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, ∃ fm fp : ℝ → ℝ, IsBandLimitedSandwich expNegOpen expNegClosed ε T fm fp := by
  obtain ⟨e, he0, he1, heε⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ ε :=
    ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ u, W u := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by
    rw [hJ]
    exact integral_nonneg W_nonneg
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = e / 32 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδe]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδe]; linarith
  obtain ⟨M, hMe⟩ : ∃ M, M = e / (16 * Real.pi * (1 + 16 * J)) := ⟨_, rfl⟩
  have hpi := Real.pi_pos
  have hd : 0 < 16 * Real.pi * (1 + 16 * J) := by positivity
  have hM : 0 < M := by rw [hMe]; positivity
  have hMd : 16 * (M * Real.pi) + 16 * (16 * (M * Real.pi * J)) = e := by
    have h1 : M * (16 * Real.pi * (1 + 16 * J)) = e := by
      rw [hMe]
      exact div_mul_cancel₀ _ hd.ne'
    linarith
  have hMp : 0 < M * Real.pi := mul_pos hM hpi
  have hMJ : 0 ≤ M * Real.pi * J := mul_nonneg hMp.le hJ0
  obtain ⟨κ, T, κc, κ0, κi, κ1, κb, κf⟩ := kernel hδ hM
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - M * Real.pi := ⟨_, rfl⟩
  have hr0 : 1 / 2 < r := by rw [hr]; linarith
  have hr1 : 0 < r := by linarith
  -- the majorant
  have hGp : ∃ G : ℝ → ℝ, Integrable G ∧ ∫ x, G x = Real.exp (3 * δ) / r ∧
      ∀ x, expNegClosed x ≤ cv κ G x := by
    refine ⟨fun x => Real.exp δ / r * ex (-2 * δ) x, (ex_integrable _).const_mul _, ?_, ?_⟩
    · rw [integral_const_mul, ex_integral, div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      ring
    · intro x
      have ha : 0 < Real.exp δ / r := div_pos (Real.exp_pos _) hr1
      have hlow := fun (m : ℝ) (hm : 0 ≤ m) h => cv_lower (G := fun x =>
        Real.exp δ / r * ex (-2 * δ) x) (B := Real.exp δ / r * Real.exp (-(-2 * δ))) (m := m)
        κi κ0 κ1 κb hM.le (measurable_const.mul (ex_measurable _))
        (fun u => mul_nonneg ha.le (ex_nonneg _ _))
        (fun u => mul_le_mul_of_nonneg_left (ex_le _ _) ha.le) hm x h
      rw [← hr] at hlow
      by_cases hx : 0 ≤ x
      · have h1 : expNegClosed x = Real.exp (-x) :=
          indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx) _
        have h2 := hlow (Real.exp (-x) / r) (div_nonneg (Real.exp_pos _).le hr1.le) (by
          intro y hy
          have hy' := abs_le.1 hy
          show Real.exp (-x) / r ≤ Real.exp δ / r * ex (-2 * δ) (x - y)
          rw [ex_of_lt (by linarith [hy'.2]), div_mul_eq_mul_div, ← Real.exp_add]
          exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hy'.1])) hr1.le)
        rw [div_mul_cancel₀ _ hr1.ne'] at h2
        rw [h1]
        exact h2
      · have h1 : expNegClosed x = 0 := indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx) _
        have h2 := hlow 0 le_rfl (fun y _ => mul_nonneg ha.le (ex_nonneg _ _))
        rw [zero_mul] at h2
        rw [h1]
        exact h2
  -- the minorant
  have hGm : ∃ G : ℝ → ℝ, Integrable G ∧
      ∫ x, G x = Real.exp (-(2 * δ)) - 16 * (M * Real.pi * J) ∧
      ∀ x, cv κ G x ≤ expNegOpen x := by
    have i1 : Integrable fun x => Real.exp (-δ) * ex δ x := (ex_integrable _).const_mul _
    have i2 : Integrable fun x : ℝ => 16 * M * J * (1 + x ^ 2)⁻¹ :=
      integrable_inv_one_add_sq.const_mul _
    have hc : 0 ≤ 16 * M * J := by positivity
    have m1 : Measurable fun x => Real.exp (-δ) * ex δ x :=
      measurable_const.mul (ex_measurable _)
    have m2 : Measurable fun x : ℝ => 16 * M * J * (1 + x ^ 2)⁻¹ :=
      measurable_const.mul ((measurable_const.add (measurable_id.pow_const 2)).inv)
    have n1 : ∀ u, 0 ≤ Real.exp (-δ) * ex δ u :=
      fun u => mul_nonneg (Real.exp_pos _).le (ex_nonneg _ _)
    have n2 : ∀ u : ℝ, 0 ≤ 16 * M * J * (1 + u ^ 2)⁻¹ :=
      fun u => mul_nonneg hc (by positivity)
    have b1 : ∀ u, Real.exp (-δ) * ex δ u ≤ Real.exp (-δ) * Real.exp (-δ) :=
      fun u => mul_le_mul_of_nonneg_left (ex_le _ _) (Real.exp_pos _).le
    have b2 : ∀ u : ℝ, 16 * M * J * (1 + u ^ 2)⁻¹ ≤ 16 * M * J * 1 :=
      fun u => mul_le_mul_of_nonneg_left
        (inv_le_one_of_one_le₀ (by linarith [sq_nonneg u])) hc
    refine ⟨fun x => Real.exp (-δ) * ex δ x - 16 * M * J * (1 + x ^ 2)⁻¹, i1.sub i2, ?_, ?_⟩
    · rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, ex_integral,
        integral_univ_inv_one_add_sq, ← Real.exp_add]
      have h1 : -δ + -δ = -(2 * δ) := by ring
      rw [h1]
      ring
    · intro x
      have hsplit : cv κ (fun x => Real.exp (-δ) * ex δ x - 16 * M * J * (1 + x ^ 2)⁻¹) x =
          cv κ (fun x => Real.exp (-δ) * ex δ x) x -
            cv κ (fun x => 16 * M * J * (1 + x ^ 2)⁻¹) x := by
        unfold cv
        rw [← integral_sub (prod_int κi κ0 m1 n1 b1 x) (prod_int κi κ0 m2 n2 b2 x)]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        exact mul_sub _ _ _
      have hx0 : 0 < 1 + x ^ 2 := by positivity
      have hlow := cv_lower (G := fun x => 16 * M * J * (1 + x ^ 2)⁻¹)
        (m := 4 * M * J * (1 + x ^ 2)⁻¹) κi κ0 κ1 κb hM.le m2 n2 b2 (by positivity) x (by
          intro y hy
          have h1 := peetre (x - y) y
          rw [sub_add_cancel] at h1
          show 4 * M * J * (1 + x ^ 2)⁻¹ ≤ 16 * M * J * (1 + (x - y) ^ 2)⁻¹
          have h2 := peetre x (-y)
          rw [← sub_eq_add_neg, neg_sq] at h2
          have h3 : y ^ 2 ≤ 1 := by
            rw [← sq_abs y]
            exact pow_le_one₀ (abs_nonneg y) (hy.trans hδ1)
          have h4 : 0 < (1 + (x - y) ^ 2)⁻¹ := by positivity
          have h5 : 2 * (1 + y ^ 2) * (1 + (x - y) ^ 2)⁻¹ ≤ 4 * (1 + (x - y) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) h4.le
          have h6 : 0 ≤ 4 * M * J := by positivity
          have h7 := mul_le_mul_of_nonneg_left (h2.trans h5) h6
          linarith)
      rw [← hr] at hlow
      have hlow' : 2 * M * (1 + x ^ 2)⁻¹ * J ≤ cv κ (fun x => 16 * M * J * (1 + x ^ 2)⁻¹) x := by
        refine le_trans ?_ hlow
        have h1 : 0 ≤ 4 * M * J * (1 + x ^ 2)⁻¹ := by positivity
        have h2 := mul_le_mul_of_nonneg_left hr0.le h1
        linarith
      have hup := fun (m : ℝ) (hm : 0 ≤ m) h => cv_upper (G := fun x => Real.exp (-δ) * ex δ x)
        (W := W) (m := m) κi κ0 κ1 κb hM.le m1 n1 b1 W_integrable (by
          intro u
          have h1 := ex_W hδ.le u
          have h2 : Real.exp (-δ) ≤ 1 := by
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.2 (by linarith)
          have h3 : 0 ≤ (1 + u ^ 2) * ex δ u := mul_nonneg (by positivity) (ex_nonneg _ _)
          have h4 := mul_le_mul_of_nonneg_right h2 h3
          linarith) hm x h
      rw [← hJ] at hup
      rw [hsplit]
      by_cases hx : 0 < x
      · have h1 : expNegOpen x = Real.exp (-x) :=
          indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx) _
        have h2 := hup (Real.exp (-x)) (Real.exp_pos _).le (by
          intro y hy
          have hy' := abs_le.1 hy
          show Real.exp (-δ) * ex δ (x - y) ≤ Real.exp (-x)
          rcases le_or_gt (x - y) δ with h | h
          · rw [ex_of_le h, mul_zero]
            exact (Real.exp_pos _).le
          · rw [ex_of_lt h, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith [hy'.2]))
        rw [h1]
        linarith
      · have h1 : expNegOpen x = 0 := indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx) _
        have h2 := hup 0 le_rfl (by
          intro y hy
          have hy' := abs_le.1 hy
          show Real.exp (-δ) * ex δ (x - y) ≤ 0
          rw [ex_of_le (by linarith [hy'.1, not_lt.1 hx]), mul_zero])
        rw [h1]
        linarith
  obtain ⟨Gp, ip, sp, hp⟩ := hGp
  obtain ⟨Gm, im, sm, hm⟩ := hGm
  have h2δ : 1 - 2 * δ ≤ Real.exp (-(2 * δ)) := by
    have := Real.add_one_le_exp (-(2 * δ))
    linarith
  have h3δ : 1 - 3 * δ ≤ Real.exp (-(3 * δ)) := by
    have := Real.add_one_le_exp (-(3 * δ))
    linarith
  have hsp : Real.exp (3 * δ) / r < 1 + ε := by
    have hE : Real.exp (3 * δ) * Real.exp (-(3 * δ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hEp := Real.exp_pos (3 * δ)
    have h1 : Real.exp (3 * δ) * (1 - 3 * δ) ≤ 1 := by
      have h0 := mul_le_mul_of_nonneg_left h3δ hEp.le
      rwa [hE] at h0
    have h2 : 1 < (1 - 3 * δ) * ((1 + e) * r) := by
      have h3 : M * Real.pi ≤ e / 16 := by linarith
      have h4 : 1 - e / 16 ≤ r := by rw [hr]; linarith
      have h5 : (1 + e) * (1 - e / 16) ≤ (1 + e) * r :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have h6 : 1 - 3 * δ = 1 - 3 * e / 32 := by rw [hδe]; ring
      have h7 : 0 ≤ 1 - 3 * e / 32 := by linarith
      have h8 := mul_le_mul_of_nonneg_left h5 h7
      rw [h6]
      refine lt_of_lt_of_le ?_ h8
      nlinarith [mul_nonneg he0.le (sub_nonneg.2 he1), mul_pos he0 (mul_pos he0 he0)]
    have h9 : 0 < (1 + e) * r := by positivity
    have h10 : Real.exp (3 * δ) < (1 + e) * r := by
      by_contra hn
      have h11 := not_lt.1 hn
      have h12 : 0 ≤ 1 - 3 * δ := by rw [hδe]; linarith
      have h13 := mul_le_mul_of_nonneg_left h11 h12
      linarith
    rw [div_lt_iff₀ hr1]
    have h14 : (1 + e) * r ≤ (1 + ε) * r := mul_le_mul_of_nonneg_right (by linarith) hr1.le
    linarith
  have hsm : 1 - ε < Real.exp (-(2 * δ)) - 16 * (M * Real.pi * J) := by
    have h1 : 2 * δ = e / 16 := by rw [hδe]; ring
    linarith
  have hgap : Real.exp (-(2 * δ)) - 16 * (M * Real.pi * J) < Real.exp (3 * δ) / r := by
    have h1 : Real.exp (-(2 * δ)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    have h2 : 1 ≤ Real.exp (3 * δ) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 : 1 ≤ Real.exp (3 * δ) / r := by
      rw [le_div_iff₀ hr1]
      have : r ≤ 1 := by rw [hr]; linarith
      linarith
    linarith
  refine ⟨T, cv κ Gm, cv κ Gp, cv_integrable κi im, cv_integrable κi ip, ?_, ?_, hm, hp, ?_, ?_, ?_⟩
  · intro t ht
    rw [cv_fourier κi im, κf t ht, zero_mul]
  · intro t ht
    rw [cv_fourier κi ip, κf t ht, zero_mul]
  · rw [cv_integral κi im, κ1, one_mul, sm]
    exact hsm
  · rw [cv_integral κi im, cv_integral κi ip, κ1, one_mul, one_mul, sm, sp]
    exact hgap
  · rw [cv_integral κi ip, κ1, one_mul, sp]
    exact hsp

theorem mirror_fourier (f : ℝ → ℝ) (t : ℝ) :
    𝓕 (fun x : ℝ => (f (-x) : ℂ)) t = 𝓕 (fun x : ℝ => (f x : ℂ)) (-t) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_neg_eq_self (fun v : ℝ =>
      Complex.exp (((-2 * Real.pi * v * -t : ℝ) : ℂ) * Complex.I) • (f v : ℂ)) volume]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  show Complex.exp (((-2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I) • (f (-v) : ℂ) =
    Complex.exp (((-2 * Real.pi * -v * -t : ℝ) : ℂ) * Complex.I) • (f (-v) : ℂ)
  rw [show -2 * Real.pi * -v * -t = -2 * Real.pi * v * t by ring]

theorem mirror {ε T : ℝ} {fm fp : ℝ → ℝ}
    (h : IsBandLimitedSandwich expNegOpen expNegClosed ε T fm fp) :
    IsBandLimitedSandwich expOpenNeg expClosedNeg ε T (fun x => fm (-x)) (fun x => fp (-x)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1.comp_neg, h2.comp_neg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [mirror_fourier fm t]
    exact h3 _ (by rw [abs_neg]; exact ht)
  · intro t ht
    rw [mirror_fourier fp t]
    exact h4 _ (by rw [abs_neg]; exact ht)
  · intro x
    refine (h5 (-x)).trans (le_of_eq ?_)
    by_cases hx : x < 0
    · have e1 : expNegOpen (-x) = Real.exp (- -x) :=
        indicator_of_mem (show -x ∈ Ioi (0 : ℝ) from neg_pos.2 hx) _
      have e2 : expOpenNeg x = Real.exp x := indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx) _
      rw [e1, e2, neg_neg]
    · have e1 : expNegOpen (-x) = 0 :=
        indicator_of_notMem (show -x ∉ Ioi (0 : ℝ) from fun h' => hx (neg_pos.1 h')) _
      have e2 : expOpenNeg x = 0 := indicator_of_notMem (show x ∉ Iio (0 : ℝ) from hx) _
      rw [e1, e2]
  · intro x
    refine (le_of_eq ?_).trans (h6 (-x))
    by_cases hx : x ≤ 0
    · have e1 : expNegClosed (-x) = Real.exp (- -x) :=
        indicator_of_mem (show -x ∈ Ici (0 : ℝ) from neg_nonneg.2 hx) _
      have e2 : expClosedNeg x = Real.exp x := indicator_of_mem (show x ∈ Iic (0 : ℝ) from hx) _
      rw [e1, e2, neg_neg]
    · have e1 : expNegClosed (-x) = 0 :=
        indicator_of_notMem (show -x ∉ Ici (0 : ℝ) from fun h' => hx (neg_nonneg.1 h')) _
      have e2 : expClosedNeg x = 0 := indicator_of_notMem (show x ∉ Iic (0 : ℝ) from hx) _
      rw [e1, e2]
  · rw [integral_neg_eq_self fm volume]
    exact h7
  · rw [integral_neg_eq_self fm volume, integral_neg_eq_self fp volume]
    exact h8
  · rw [integral_neg_eq_self fp volume]
    exact h9

end OMA.BandLim

theorem OMA.solution : type_of% @OMA.S_mo_245739.main := by
  intro ε hε
  obtain ⟨T, fm, fp, h⟩ := OMA.BandLim.half ε hε
  exact ⟨⟨T, fm, fp, h⟩, ⟨T, _, _, OMA.BandLim.mirror h⟩⟩
