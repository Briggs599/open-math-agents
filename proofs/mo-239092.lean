import OMAStatements.S_mo_239092
import Mathlib

namespace OMA.Wright
open MeasureTheory Filter Topology Set Complex
open OMA.S_mo_239092

/-! ### rotating a ray, in logarithmic coordinates -/

theorem vert {A : ℂ → ℂ} {a b : ℝ} {l : Filter ℝ} (u : ℝ → ℝ) (B : ℝ → ℝ)
    (hB : Tendsto B l (𝓝 0)) (h : ∀ᶠ X in l, ∀ φ : ℝ, a ≤ φ → φ ≤ b →
      ‖A ((u X : ℂ) + (φ : ℂ) * I)‖ ≤ B X) (hab : a ≤ b) :
    Tendsto (fun X : ℝ => ∫ φ in a..b, A ((u X : ℂ) + (φ : ℂ) * I)) l (𝓝 0) := by
  have h2 : Tendsto (fun X => B X * |b - a|) l (𝓝 0) := by
    simpa using hB.mul_const |b - a|
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [h] with X hX
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ => ?_
  rw [uIoc_of_le hab] at hφ
  exact hX φ hφ.1.le hφ.2

theorem rot {A : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → DifferentiableAt ℂ A z)
    (hp : Tendsto (fun X : ℝ => ∫ φ in a..b, A ((X : ℂ) + (φ : ℂ) * I)) atTop (𝓝 0))
    (hm : Tendsto (fun X : ℝ => ∫ φ in a..b, A (((-X : ℝ) : ℂ) + (φ : ℂ) * I)) atTop (𝓝 0))
    (hi : Integrable fun x : ℝ => A ((x : ℂ) + (b : ℂ) * I)) :
    Tendsto (fun X : ℝ => ∫ x in (-X)..X, A ((x : ℂ) + (a : ℂ) * I)) atTop
      (𝓝 (∫ x : ℝ, A ((x : ℂ) + (b : ℂ) * I))) := by
  have h1 := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have h2 : ∀ X : ℝ, ∫ x in (-X)..X, A ((x : ℂ) + (a : ℂ) * I) =
      (∫ x in (-X)..X, A ((x : ℂ) + (b : ℂ) * I)) - I • (∫ φ in a..b, A ((X : ℂ) + (φ : ℂ) * I)) +
        I • (∫ φ in a..b, A (((-X : ℝ) : ℂ) + (φ : ℂ) * I)) := by
    intro X
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn A
      (⟨-X, a⟩ : ℂ) (⟨X, b⟩ : ℂ) (by
        intro z hz
        have hz2 : z.im ∈ uIcc a b := hz.2
        rw [uIcc_of_le hab] at hz2
        exact (hA z hz2.1 hz2.2).differentiableWithinAt)
    have h' : (∫ x in (-X)..X, A ((x : ℂ) + (a : ℂ) * I)) -
        (∫ x in (-X)..X, A ((x : ℂ) + (b : ℂ) * I)) +
        I • (∫ φ in a..b, A ((X : ℂ) + (φ : ℂ) * I)) -
        I • (∫ φ in a..b, A (((-X : ℝ) : ℂ) + (φ : ℂ) * I)) = 0 := h
    linear_combination h'
  have h3 := (h1.sub (hp.const_smul I)).add (hm.const_smul I)
  rw [smul_zero, sub_zero, add_zero] at h3
  exact h3.congr fun X => (h2 X).symm

theorem exp_image : Real.exp '' (univ : Set ℝ) = Ioi 0 := by
  rw [image_univ, Real.range_exp]

theorem ray_int (g : ℝ → ℂ) :
    ∫ r in Ioi (0 : ℝ), g r = ∫ x : ℝ, ((Real.exp x : ℝ) : ℂ) * g (Real.exp x) := by
  have h := integral_image_eq_integral_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [exp_image, setIntegral_univ] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show |Real.exp x| • g (Real.exp x) = _
  rw [abs_of_pos (Real.exp_pos x), Complex.real_smul]

theorem ray_integrable (g : ℝ → ℂ) :
    IntegrableOn g (Ioi (0 : ℝ)) ↔
      Integrable fun x : ℝ => ((Real.exp x : ℝ) : ℂ) * g (Real.exp x) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [exp_image, integrableOn_univ] at h
  rw [h]
  refine integrable_congr (ae_of_all _ fun x => ?_)
  show |Real.exp x| • g (Real.exp x) = _
  rw [abs_of_pos (Real.exp_pos x), Complex.real_smul]

/-- A function on a ray whose logarithmic form extends to the sector down to the real axis,
where it is real, has a real integral. -/
theorem rot_im {A : ℂ → ℂ} {θ : ℝ} (h0 : 0 ≤ θ)
    (hA : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ θ → DifferentiableAt ℂ A z)
    (hp : Tendsto (fun X : ℝ => ∫ φ in (0 : ℝ)..θ, A ((X : ℂ) + (φ : ℂ) * I)) atTop (𝓝 0))
    (hm : Tendsto (fun X : ℝ => ∫ φ in (0 : ℝ)..θ, A (((-X : ℝ) : ℂ) + (φ : ℂ) * I)) atTop (𝓝 0))
    (hr : ∀ x : ℝ, (A (x : ℂ)).im = 0) (g : ℝ → ℂ)
    (hg : ∀ x : ℝ, ((Real.exp x : ℝ) : ℂ) * g (Real.exp x) = A ((x : ℂ) + (θ : ℂ) * I))
    (hi : IntegrableOn g (Ioi (0 : ℝ))) : (∫ r in Ioi (0 : ℝ), g r).im = 0 := by
  rw [ray_int]
  rw [ray_integrable] at hi
  simp only [hg] at hi ⊢
  have h1 := rot h0 hA hp hm hi
  have h2 := (Complex.continuous_im.tendsto _).comp h1
  have h3 : ∀ X : ℝ, (∫ x in (-X)..X, A ((x : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by
    intro X
    have h4 : ∫ x in (-X)..X, A ((x : ℂ) + ((0 : ℝ) : ℂ) * I) =
        ∫ x in (-X)..X, (((A (x : ℂ)).re : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      show A ((x : ℂ) + ((0 : ℝ) : ℂ) * I) = _
      rw [Complex.ofReal_zero, zero_mul, add_zero]
      apply Complex.ext
      · rw [Complex.ofReal_re]
      · rw [Complex.ofReal_im, hr]
    rw [h4, intervalIntegral.integral_ofReal, Complex.ofReal_im]
  have h5 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop
      (𝓝 (∫ x : ℝ, A ((x : ℂ) + (θ : ℂ) * I)).im) :=
    h2.congr h3
  exact (tendsto_nhds_unique h5 tendsto_const_nhds)

/-! ### Laplace transforms of test functions -/

noncomputable def Fl (g : ℝ → ℝ) (x : ℝ) (μ : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), cexp (-(μ * (y : ℂ))) * ((g (x - y) : ℝ) : ℂ)

section Fl
variable {g : ℝ → ℝ}

theorem cs_sub (hc : HasCompactSupport g) (x : ℝ) : HasCompactSupport fun y => g (x - y) :=
  hc.comp_isClosedEmbedding (Homeomorph.subLeft x).isClosedEmbedding

theorem cs_subC (hc : HasCompactSupport g) (x : ℝ) :
    HasCompactSupport fun y => ((g (x - y) : ℝ) : ℂ) :=
  (cs_sub hc x).comp_left (g := fun a : ℝ => (a : ℂ)) Complex.ofReal_zero

theorem int_sub (hg : Continuous g) (hc : HasCompactSupport g) (x : ℝ) :
    Integrable fun y => |g (x - y)| :=
  ((by fun_prop : Continuous fun y => g (x - y)).integrable_of_hasCompactSupport
    (cs_sub hc x)).abs

theorem int_mul (hg : Continuous g) (hc : HasCompactSupport g) (x : ℝ) (k : ℝ → ℂ)
    (hk : Continuous k) : Integrable fun y => k y * ((g (x - y) : ℝ) : ℂ) :=
  (by fun_prop : Continuous fun y => k y * ((g (x - y) : ℝ) : ℂ)).integrable_of_hasCompactSupport
    ((cs_subC hc x).mul_left)

theorem Fl_bound (hg : Continuous g) (hc : HasCompactSupport g) (x : ℝ) (μ : ℂ) (hμ : 0 ≤ μ.re) :
    ‖Fl g x μ‖ ≤ ∫ y in Ioi (0 : ℝ), |g (x - y)| := by
  refine norm_integral_le_of_norm_le (int_sub hg hc x).integrableOn ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
  rw [Complex.neg_re, Complex.re_mul_ofReal]
  exact neg_nonpos.2 (mul_nonneg hμ (le_of_lt hy))

theorem Fl_ibp (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : ℝ) (μ : ℂ) :
    μ * Fl g x μ = ((g x : ℝ) : ℂ) - Fl (deriv g) x μ := by
  have hg0 : Continuous g := hg.continuous
  have hg1 : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hc1 : HasCompactSupport (deriv g) := hc.deriv
  have i1 := (int_mul hg0 hc x (fun y => cexp (-(μ * (y : ℂ)))) (by fun_prop)).integrableOn
    (s := Ioi (0 : ℝ))
  have i2 := (int_mul hg1 hc1 x (fun y => cexp (-(μ * (y : ℂ)))) (by fun_prop)).integrableOn
    (s := Ioi (0 : ℝ))
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt
      (fun y : ℝ => -(cexp (-(μ * (y : ℂ))) * ((g (x - y) : ℝ) : ℂ)))
      (μ * (cexp (-(μ * (y : ℂ))) * ((g (x - y) : ℝ) : ℂ)) +
        cexp (-(μ * (y : ℂ))) * ((deriv g (x - y) : ℝ) : ℂ)) y := by
    intro y _
    have e1 : HasDerivAt (fun y : ℝ => cexp (-(μ * (y : ℂ)))) (cexp (-(μ * (y : ℂ))) * -(μ * 1)) y :=
      (((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul μ).neg).cexp
    have e2 : HasDerivAt (fun y : ℝ => g (x - y)) (deriv g (x - y) * (0 - 1)) y :=
      HasDerivAt.comp y ((hg.differentiable one_ne_zero (x - y)).hasDerivAt)
        ((hasDerivAt_const y x).sub (hasDerivAt_id y))
    have e3 := (e1.mul e2.ofReal_comp).neg
    refine e3.congr_deriv ?_
    push_cast
    ring
  have ht : Tendsto (fun y : ℝ => -(cexp (-(μ * (y : ℂ))) * ((g (x - y) : ℝ) : ℂ))) atTop (𝓝 0) := by
    have h1 : HasCompactSupport fun y : ℝ => -(cexp (-(μ * (y : ℂ))) * ((g (x - y) : ℝ) : ℂ)) :=
      (cs_subC hc x).mul_left.neg
    exact h1.is_zero_at_infty.mono_left atTop_le_cocompact
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((i1.const_mul μ).add i2) ht
  rw [integral_add (i1.const_mul μ) i2, integral_const_mul] at h
  have h' : μ * Fl g x μ + Fl (deriv g) x μ =
      0 - -(cexp (-(μ * ((0 : ℝ) : ℂ))) * ((g (x - 0) : ℝ) : ℂ)) := h
  rw [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul, sub_zero] at h'
  linear_combination h'

theorem lap_diff {ν : Measure ℝ} {k : ℝ → ℂ} (hk : Integrable k ν) (M : ℝ)
    (hM : ∀ᵐ y ∂ν, k y ≠ 0 → |y| ≤ M) :
    Differentiable ℂ fun μ : ℂ => ∫ y, cexp (μ * (y : ℂ)) * k y ∂ν := by
  intro μ₀
  have hc : ∀ μ : ℂ, Continuous fun y : ℝ => cexp (μ * (y : ℂ)) := fun μ => by fun_prop
  have hle : ∀ (μ : ℂ) (y : ℝ), ‖μ‖ ≤ ‖μ₀‖ + 1 → (k y ≠ 0 → |y| ≤ M) →
      ‖cexp (μ * (y : ℂ)) * k y‖ ≤ Real.exp ((‖μ₀‖ + 1) * M) * ‖k y‖ := by
    intro μ y hμ hy
    by_cases h : k y = 0
    · rw [h, mul_zero, norm_zero, mul_zero]
    · rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      calc (μ * (y : ℂ)).re ≤ ‖μ * (y : ℂ)‖ := Complex.re_le_norm _
        _ = ‖μ‖ * |y| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ _ := mul_le_mul hμ (hy h) (abs_nonneg _) (by positivity)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun (μ : ℂ) (y : ℝ) => cexp (μ * (y : ℂ)) * k y)
    (F' := fun (μ : ℂ) (y : ℝ) => (cexp (μ * (y : ℂ)) * (1 * (y : ℂ))) * k y)
    (x₀ := μ₀) (s := Metric.ball μ₀ 1)
    (bound := fun y : ℝ => |M| * (Real.exp ((‖μ₀‖ + 1) * M) * ‖k y‖))
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun μ => (hc μ).aestronglyMeasurable.mul hk.aestronglyMeasurable)
    ((hk.norm.const_mul (Real.exp ((‖μ₀‖ + 1) * M))).mono'
      ((hc μ₀).aestronglyMeasurable.mul hk.aestronglyMeasurable)
      (hM.mono fun y hy => hle μ₀ y (by linarith) hy))
    ((by fun_prop : Continuous fun y : ℝ => cexp (μ₀ * (y : ℂ)) * (1 * (y : ℂ))).aestronglyMeasurable.mul
      hk.aestronglyMeasurable)
    (hM.mono fun y hy μ hμ => ?_) ((hk.norm.const_mul _).const_mul _)
    (ae_of_all _ fun y μ _ => (((hasDerivAt_id μ).mul_const (y : ℂ)).cexp).mul_const _)
  · exact h.2.differentiableAt
  · have h1 : ‖μ‖ ≤ ‖μ₀‖ + 1 := by
      have h2 : ‖μ - μ₀‖ < 1 := mem_ball_iff_norm.1 hμ
      have h3 : ‖μ‖ ≤ ‖μ₀‖ + ‖μ - μ₀‖ := by
        simpa using norm_add_le μ₀ (μ - μ₀)
      linarith
    by_cases h0 : k y = 0
    · simp [h0]
    · rw [mul_right_comm, mul_comm, norm_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((hy h0).trans (le_abs_self _)) (hle μ y h1 hy) (norm_nonneg _)
        (abs_nonneg _)

theorem Fl_diff (hg : Continuous g) (hc : HasCompactSupport g) (x : ℝ) :
    Differentiable ℂ (Fl g x) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have h := lap_diff (ν := volume.restrict (Ioi (0 : ℝ))) (k := fun y => ((g (x - y) : ℝ) : ℂ))
    ((int_mul hg hc x (fun _ => 1) continuous_const).congr
      (ae_of_all _ fun y => one_mul _)).integrableOn (|x| + R)
    (ae_of_all _ fun y hy => by
      have h1 : x - y ∈ Metric.closedBall (0 : ℝ) R :=
        hR (subset_tsupport _ fun h => hy (by rw [h, Complex.ofReal_zero]))
      have h2 : |x - y| ≤ R := by simpa using h1
      have h3 : |y| ≤ |x| + |x - y| := by simpa using abs_sub x (x - y)
      linarith)
  have h4 : Fl g x = fun μ => (fun μ : ℂ => ∫ y in Ioi (0 : ℝ), cexp (μ * (y : ℂ)) *
      ((g (x - y) : ℝ) : ℂ)) (-μ) := by
    funext μ
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show cexp (-(μ * (y : ℂ))) * _ = cexp (-μ * (y : ℂ)) * _
    rw [neg_mul]
  rw [h4]
  exact h.comp differentiable_neg

theorem Fl_real (x m : ℝ) : (Fl g x (m : ℂ)).im = 0 := by
  have h : Fl g x (m : ℂ) = ((∫ y in Ioi (0 : ℝ), Real.exp (-(m * y)) * g (x - y) : ℝ) : ℂ) := by
    unfold Fl
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    push_cast
    rfl
  rw [h, Complex.ofReal_im]

end Fl

/-! ### powers and exponentials on a ray -/

noncomputable def e (θ : ℝ) : ℂ := cexp ((θ : ℂ) * I)

theorem e_norm (θ : ℝ) : ‖e θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem e_re (θ : ℝ) : (e θ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ

theorem e_im (θ : ℝ) : (e θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ

theorem e_ne (θ : ℝ) : e θ ≠ 0 := Complex.exp_ne_zero _

theorem e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_pow (a : ℝ) (n : ℕ) : e a ^ n = e ((n : ℝ) * a) := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem elog (β θ x : ℝ) : e (β * θ) * (((Real.exp x) ^ β : ℝ) : ℂ) =
    cexp ((β : ℂ) * ((x : ℂ) + (θ : ℂ) * I)) := by
  unfold e
  rw [← Real.exp_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_E (θ t r : ℝ) :
    ‖cexp (e θ * ((t * r : ℝ) : ℂ))‖ = Real.exp (Real.cos θ * (t * r)) := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal, e_re]

theorem gI {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => r ^ (a - 1) * Real.exp (-(b * r))) (Ioi 0) := by
  by_contra h
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb
  rw [integral_undef h] at h1
  have h2 : 0 < (1 / b) ^ a * Real.Gamma a :=
    mul_pos (Real.rpow_pos_of_pos (one_div_pos.2 hb) _) (Real.Gamma_pos_of_pos ha)
  exact absurd h1 h2.ne

theorem ray_gI {a θ t : ℝ} (ha : 0 < a) (hθ : Real.cos θ < 0) (ht : 0 < t) :
    IntegrableOn (fun r : ℝ => ((r ^ (a - 1) : ℝ) : ℂ) * cexp (e θ * ((t * r : ℝ) : ℂ)))
      (Ioi 0) := by
  have hb : 0 < -(Real.cos θ * t) := neg_pos.2 (mul_neg_of_neg_of_pos hθ ht)
  refine (gI ha hb).mono' ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by unfold e; fun_prop))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
    rw [norm_mul, norm_E, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hr) _)]
    refine le_of_eq ?_
    congr 2
    ring

/-- The Gamma integral along a ray in the left half plane. -/
theorem ray_gamma {a θ t : ℝ} (ha : 0 < a) (h1 : Real.pi / 2 < θ) (h2 : θ ≤ Real.pi)
    (ht : 0 < t) :
    ∫ r in Ioi (0 : ℝ), ((r ^ (a - 1) : ℝ) : ℂ) * cexp (e θ * ((t * r : ℝ) : ℂ)) =
      e (a * (Real.pi - θ)) * ((t ^ (-a) * Real.Gamma a : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hcos : ∀ φ : ℝ, θ ≤ φ → φ ≤ Real.pi → Real.cos φ ≤ Real.cos θ := fun φ h h' =>
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h' h
  have hθ : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
  have hκ : 0 < -(Real.cos θ * t) := neg_pos.2 (mul_neg_of_neg_of_pos hθ ht)
  let A : ℂ → ℂ := fun z => cexp ((a : ℂ) * z + (t : ℂ) * cexp z)
  have hAd : Differentiable ℂ A := by
    show Differentiable ℂ fun z => cexp ((a : ℂ) * z + (t : ℂ) * cexp z)
    fun_prop
  have hAn : ∀ X φ : ℝ, ‖A ((X : ℂ) + (φ : ℂ) * I)‖ =
      Real.exp (a * X + t * (Real.exp X * Real.cos φ)) := by
    intro X φ
    show ‖cexp ((a : ℂ) * ((X : ℂ) + (φ : ℂ) * I) + (t : ℂ) * cexp ((X : ℂ) + (φ : ℂ) * I))‖ = _
    rw [Complex.norm_exp, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.exp_re]
    simp
  have hAg : ∀ φ : ℝ, ∀ x : ℝ, ((Real.exp x : ℝ) : ℂ) *
      (e (a * φ) * ((((Real.exp x) ^ (a - 1) : ℝ) : ℂ) *
        cexp (e φ * ((t * Real.exp x : ℝ) : ℂ)))) = A ((x : ℂ) + (φ : ℂ) * I) := by
    intro φ x
    have e1 : ((Real.exp x : ℝ) : ℂ) * (((Real.exp x) ^ (a - 1) : ℝ) : ℂ) =
        (((Real.exp x) ^ a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [Real.rpow_sub_one (Real.exp_pos x).ne']
      field_simp
    have e2 : e φ * ((t * Real.exp x : ℝ) : ℂ) = (t : ℂ) * cexp ((x : ℂ) + (φ : ℂ) * I) := by
      unfold e
      rw [Complex.exp_add]
      push_cast
      ring
    show _ = cexp ((a : ℂ) * ((x : ℂ) + (φ : ℂ) * I) + (t : ℂ) * cexp ((x : ℂ) + (φ : ℂ) * I))
    rw [Complex.exp_add, ← elog a φ x, ← e2, ← e1]
    ring
  have hint : ∀ φ : ℝ, Real.cos φ < 0 → Integrable fun x : ℝ => A ((x : ℂ) + (φ : ℂ) * I) := by
    intro φ hφ
    have h3 := (ray_integrable _).1 (Integrable.const_mul (ray_gI ha hφ ht) (e (a * φ)))
    exact h3.congr (ae_of_all _ fun x => hAg φ x)
  have hval : ∀ φ : ℝ, ∫ x : ℝ, A ((x : ℂ) + (φ : ℂ) * I) = e (a * φ) *
      ∫ r in Ioi (0 : ℝ), ((r ^ (a - 1) : ℝ) : ℂ) * cexp (e φ * ((t * r : ℝ) : ℂ)) := by
    intro φ
    rw [← integral_const_mul, ray_int]
    exact integral_congr_ae (ae_of_all _ fun x => (hAg φ x).symm)
  have vp : Tendsto (fun X : ℝ => ∫ φ in θ..Real.pi, A ((X : ℂ) + (φ : ℂ) * I)) atTop (𝓝 0) := by
    refine vert (fun X => X) (fun X => (Real.exp X) ^ a *
      Real.exp (-(-(Real.cos θ * t)) * Real.exp X)) ?_ (Eventually.of_forall fun X φ h3 h4 => ?_) h2
    · exact (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a _ hκ).comp Real.tendsto_exp_atTop
    · rw [hAn, ← Real.exp_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h5 := mul_le_mul_of_nonneg_left (hcos φ h3 h4)
        (mul_nonneg ht.le (Real.exp_pos X).le)
      nlinarith
  have vm : Tendsto (fun X : ℝ => ∫ φ in θ..Real.pi, A (((-X : ℝ) : ℂ) + (φ : ℂ) * I)) atTop
      (𝓝 0) := by
    refine vert (fun X => -X) (fun X => Real.exp (-(a * X))) ?_
      (Eventually.of_forall fun X φ h3 h4 => ?_) h2
    · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
    · rw [hAn]
      refine Real.exp_le_exp.2 ?_
      have h5 : Real.cos φ ≤ 0 := (hcos φ h3 h4).trans hθ.le
      have h6 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le (Real.exp_pos (-X)).le) h5
      nlinarith
  have hcp : Real.cos Real.pi < 0 := by rw [Real.cos_pi]; norm_num
  have h3 := rot h2 (fun z _ _ => hAd z) vp vm (hint Real.pi hcp)
  have h4 := intervalIntegral_tendsto_integral (hint θ hθ) tendsto_neg_atTop_atBot tendsto_id
  have h5 := tendsto_nhds_unique h4 h3
  rw [hval, hval] at h5
  have h6 : ∫ r in Ioi (0 : ℝ), ((r ^ (a - 1) : ℝ) : ℂ) *
      cexp (e Real.pi * ((t * r : ℝ) : ℂ)) = ((t ^ (-a) * Real.Gamma a : ℝ) : ℂ) := by
    have h7 := Real.integral_rpow_mul_exp_neg_mul_Ioi ha ht
    rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at h7
    rw [← h7, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    show _ = ((r ^ (a - 1) * Real.exp (-(t * r)) : ℝ) : ℂ)
    rw [show e Real.pi = -1 from Complex.exp_pi_mul_I]
    push_cast
    ring_nf
  rw [h6] at h5
  have h8 : e (a * Real.pi) = e (a * θ) * e (a * (Real.pi - θ)) := by
    rw [← e_add]
    congr 1
    ring
  rw [h8, mul_assoc] at h5
  exact mul_left_cancel₀ (e_ne _) h5

/-! ### the Wright kernel as a ray integral -/

theorem growth {α y δ : ℝ} (h1 : α < 1) (h0 : 0 < α) (hy : 0 ≤ y) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → y * r ^ α ≤ δ * r + C := by
  have h2 : Tendsto (fun r : ℝ => y * r ^ (-(1 - α))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.2 h1)).const_mul y
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 (h2.eventually (gt_mem_nhds hδ))
  have hM : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨y * (max R 1) ^ α, fun r hr => ?_⟩
  by_cases h : r ≤ max R 1
  · have h3 : y * r ^ α ≤ y * (max R 1) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le h h0.le) hy
    have h4 : 0 ≤ δ * r := (mul_pos hδ hr).le
    linarith
  · have h3 : R ≤ r := (le_max_left _ _).trans (not_le.1 h).le
    have h4 := (hR r h3).le
    have h5 : r ^ α = r ^ (-(1 - α)) * r := by
      calc r ^ α = r ^ (-(1 - α) + 1) := by congr 1; ring
        _ = _ := Real.rpow_add_one hr.ne' _
    have h6 := mul_le_mul_of_nonneg_right h4 hr.le
    have h7 : 0 ≤ y * (max R 1) ^ α := mul_nonneg hy (Real.rpow_nonneg hM.le _)
    rw [h5]
    nlinarith

noncomputable def Ker (α θ t y r : ℝ) : ℂ :=
  e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) * cexp (e θ * ((t * r : ℝ) : ℂ))) *
    cexp (-(((y : ℝ) : ℂ) * (e (α * θ) * ((r ^ α : ℝ) : ℂ))))

theorem term_int {α θ t : ℝ} (h0 : 0 < α) (t1 : Real.pi / 2 < θ) (t2 : θ ≤ Real.pi) (ht : 0 < t)
    (y : ℝ) (k : ℕ) :
    ∫ r in Ioi (0 : ℝ), e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) * cexp (e θ * ((t * r : ℝ) : ℂ))) *
        ((-(((y : ℝ) : ℂ) * (e (α * θ) * ((r ^ α : ℝ) : ℂ)))) ^ k / (k.factorial : ℂ)) =
      e (Real.pi * (α * ((k : ℝ) + 1))) *
        (((-y) ^ k / (k.factorial : ℝ) * (t ^ (-(α * ((k : ℝ) + 1))) *
          Real.Gamma (α * ((k : ℝ) + 1))) : ℝ) : ℂ) := by
  have ha : 0 < α * ((k : ℝ) + 1) := mul_pos h0 (by positivity)
  have h := ray_gamma ha t1 t2 ht
  have h1 : ∀ r ∈ Ioi (0 : ℝ),
      e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) * cexp (e θ * ((t * r : ℝ) : ℂ))) *
        ((-(((y : ℝ) : ℂ) * (e (α * θ) * ((r ^ α : ℝ) : ℂ)))) ^ k / (k.factorial : ℂ)) =
      (e (α * θ) ^ (k + 1) * (((-y) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) *
        (((r ^ (α * ((k : ℝ) + 1) - 1) : ℝ) : ℂ) * cexp (e θ * ((t * r : ℝ) : ℂ))) := by
    intro r hr
    have hr' : 0 < r := hr
    have h2 : r ^ (α * ((k : ℝ) + 1) - 1) = r ^ (α - 1) * (r ^ α) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr'.le, ← Real.rpow_add hr']
      congr 1
      ring
    rw [h2, neg_pow, neg_pow y]
    push_cast
    rw [mul_pow, mul_pow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul, h, e_pow]
  have h3 : e (Real.pi * (α * ((k : ℝ) + 1))) =
      e (((k + 1 : ℕ) : ℝ) * (α * θ)) * e (α * ((k : ℝ) + 1) * (Real.pi - θ)) := by
    rw [← e_add]
    congr 1
    push_cast
    ring
  rw [h3]
  push_cast
  ring

theorem Ker_sum {α θ t y : ℝ} (h0 : 0 < α) (h1 : α < 1) (t1 : Real.pi / 2 < θ) (t2 : θ ≤ Real.pi)
    (ht : 0 < t) (hy : 0 ≤ y) :
    HasSum (fun k : ℕ => e (Real.pi * (α * ((k : ℝ) + 1))) *
        (((-y) ^ k / (k.factorial : ℝ) * (t ^ (-(α * ((k : ℝ) + 1))) *
          Real.Gamma (α * ((k : ℝ) + 1))) : ℝ) : ℂ))
      (∫ r in Ioi (0 : ℝ), Ker α θ t y r) := by
  have hpi := Real.pi_pos
  have hθ : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt t1 (by linarith)
  have hκ : 0 < -(Real.cos θ * t) := neg_pos.2 (mul_neg_of_neg_of_pos hθ ht)
  obtain ⟨C, hC⟩ := growth h1 h0 hy (half_pos hκ)
  have hexp : ∀ r : ℝ, HasSum (fun k : ℕ => (y * r ^ α) ^ k / (k.factorial : ℝ))
      (Real.exp (y * r ^ α)) := by
    intro r
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (y * r ^ α)
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (k : ℕ) (r : ℝ) =>
      e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) * cexp (e θ * ((t * r : ℝ) : ℂ))) *
        ((-(((y : ℝ) : ℂ) * (e (α * θ) * ((r ^ α : ℝ) : ℂ)))) ^ k / (k.factorial : ℂ)))
    (f := fun r => Ker α θ t y r)
    (fun (k : ℕ) (r : ℝ) => r ^ (α - 1) * Real.exp (Real.cos θ * (t * r)) *
      ((y * r ^ α) ^ k / (k.factorial : ℝ)))
    (fun k => Measurable.aestronglyMeasurable (by unfold e; fun_prop))
    (fun k => (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_))
    (ae_of_all _ fun r => (hexp r).summable.mul_left _) ?_
    (ae_of_all _ fun r => ?_)
  · simpa only [term_int h0 t1 t2 ht y] using key
  · have hr' : (0 : ℝ) < r := hr
    refine le_of_eq ?_
    rw [norm_mul, norm_mul, norm_mul, norm_E, e_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hr'.le _), norm_div, norm_pow, norm_neg, norm_mul,
      norm_mul, e_norm, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hr'.le _), Real.norm_of_nonneg hy, Complex.norm_natCast]
  · have h3 : ∀ r : ℝ, ∑' k : ℕ, r ^ (α - 1) * Real.exp (Real.cos θ * (t * r)) *
        ((y * r ^ α) ^ k / (k.factorial : ℝ)) =
        r ^ (α - 1) * Real.exp (Real.cos θ * (t * r)) * Real.exp (y * r ^ α) := fun r =>
      ((hexp r).mul_left _).tsum_eq
    simp only [h3]
    refine ((gI h0 (half_pos hκ)).const_mul (Real.exp C)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
    have hr' : (0 : ℝ) < r := hr
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr'.le _)
      (Real.exp_pos _).le) (Real.exp_pos _).le), mul_assoc, ← Real.exp_add]
    calc r ^ (α - 1) * Real.exp (Real.cos θ * (t * r) + y * r ^ α)
        ≤ r ^ (α - 1) * Real.exp (C + -(-(Real.cos θ * t) / 2 * r)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hr'.le _)
          have := hC r hr'
          linarith
      _ = _ := by rw [Real.exp_add]; ring
  · have h4 : HasSum (fun k : ℕ => (-(((y : ℝ) : ℂ) * (e (α * θ) * ((r ^ α : ℝ) : ℂ)))) ^ k /
        (k.factorial : ℂ)) (cexp (-(((y : ℝ) : ℂ) * (e (α * θ) * ((r ^ α : ℝ) : ℂ))))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    exact h4.mul_left _

theorem refl (s : ℝ) (hs : 0 < s) :
    Real.pi / Real.Gamma (1 - s) = Real.Gamma s * Real.sin (Real.pi * s) := by
  have h := Real.Gamma_mul_Gamma_one_sub s
  have hG : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  by_cases h1 : Real.sin (Real.pi * s) = 0
  · rw [h1, div_zero] at h
    rw [h1, (mul_eq_zero.1 h).resolve_left hG, div_zero, mul_zero]
  · have h2 : Real.Gamma (1 - s) ≠ 0 := by
      intro h3
      rw [h3, mul_zero] at h
      exact div_ne_zero Real.pi_pos.ne' h1 h.symm
    rw [div_eq_iff h2]
    rw [eq_div_iff h1] at h
    linarith

theorem kernel_eq {α θ t y : ℝ} (h0 : 0 < α) (h1 : α < 1) (t1 : Real.pi / 2 < θ)
    (t2 : θ ≤ Real.pi) (ht : 0 < t) (hy : 0 ≤ y) :
    1 / t ^ α * wright (-α) (1 - α) (-(y / t ^ α)) =
      (∫ r in Ioi (0 : ℝ), Ker α θ t y r).im / Real.pi := by
  have hpi := Real.pi_pos
  have h := (Complex.hasSum_im (Ker_sum h0 h1 t1 t2 ht hy)).tsum_eq
  rw [← h, eq_div_iff hpi.ne']
  unfold wright
  rw [← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  have hs : 0 < α * ((k : ℝ) + 1) := mul_pos h0 (by positivity)
  have h2 := refl _ hs
  have h3 : -α * (k : ℝ) + (1 - α) = 1 - α * ((k : ℝ) + 1) := by ring
  have h4 : t ^ (-(α * ((k : ℝ) + 1))) = 1 / t ^ α * (1 / t ^ α) ^ k := by
    rw [← pow_succ', Real.rpow_neg ht.le, Real.rpow_mul ht.le, one_div, inv_pow]
    congr 1
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have h5 : (-(y / t ^ α)) ^ k = (-y) ^ k * (1 / t ^ α) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [Complex.im_mul_ofReal, e_im, h3, h4, h5]
  have h6 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  calc 1 / t ^ α * ((-y) ^ k * (1 / t ^ α) ^ k /
        ((k.factorial : ℝ) * Real.Gamma (1 - α * ((k : ℝ) + 1)))) * Real.pi
      = 1 / t ^ α * ((-y) ^ k * (1 / t ^ α) ^ k / (k.factorial : ℝ)) *
          (Real.pi / Real.Gamma (1 - α * ((k : ℝ) + 1))) := by
        rw [div_mul_eq_div_div]
        ring
    _ = _ := by
        rw [h2]
        ring

/-! ### the function `u` as a ray integral, and its derivatives -/

structure Par (α θ : ℝ) : Prop where
  h0 : 0 < α
  h1 : α < 1
  t1 : Real.pi / 2 < θ
  t3 : θ < Real.pi
  t2 : α * θ < Real.pi / 2

theorem par_exists {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : ∃ θ, Par α θ := by
  have hpi := Real.pi_pos
  have h2 : 0 < 1 + α := by linarith
  refine ⟨Real.pi / (1 + α), h0, h1, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ two_pos h2]
    nlinarith
  · rw [div_lt_iff₀ h2]
    nlinarith
  · rw [mul_div_assoc', div_lt_div_iff₀ h2 two_pos]
    nlinarith

section Par
variable {α θ : ℝ}

theorem Par.t2' (P : Par α θ) : θ ≤ Real.pi := P.t3.le

theorem Par.pos (P : Par α θ) : 0 < θ := lt_trans (half_pos Real.pi_pos) P.t1

theorem Par.hc (P : Par α θ) : Real.cos θ < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt P.t1 (by linarith [P.t3, Real.pi_pos])

theorem Par.hw (P : Par α θ) : 0 < Real.cos (α * θ) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos P.h0 P.pos, Real.pi_pos], P.t2⟩

theorem Par.hk (P : Par α θ) {t : ℝ} (ht : 0 < t) : 0 < -(Real.cos θ * t) :=
  neg_pos.2 (mul_neg_of_neg_of_pos P.hc ht)

theorem Par.mu_re (P : Par α θ) {r : ℝ} (hr : 0 < r) :
    0 ≤ (e (α * θ) * ((r ^ α : ℝ) : ℂ)).re := by
  rw [Complex.re_mul_ofReal, e_re]
  exact mul_nonneg P.hw.le (Real.rpow_nonneg hr.le _)

theorem mu_norm {r : ℝ} (hr : 0 < r) : ‖e (α * θ) * ((r ^ α : ℝ) : ℂ)‖ = r ^ α := by
  rw [norm_mul, e_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]

theorem Ker_norm (P : Par α θ) (t : ℝ) {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) :
    ‖Ker α θ t y r‖ ≤ r ^ (α - 1) * Real.exp (-(-(Real.cos θ * t) * r)) := by
  unfold Ker
  rw [norm_mul, norm_mul, norm_mul, e_norm, one_mul, norm_E, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), Complex.norm_exp]
  have h1 : (-(((y : ℝ) : ℂ) * (e (α * θ) * ((r ^ α : ℝ) : ℂ)))).re ≤ 0 := by
    rw [Complex.neg_re, Complex.re_ofReal_mul]
    exact neg_nonpos.2 (mul_nonneg hy (P.mu_re hr))
  have h2 : Real.cos θ * (t * r) = -(-(Real.cos θ * t) * r) := by ring
  rw [h2]
  exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le)
    (Real.exp_le_one_iff.2 h1)

theorem Ker_meas (t : ℝ) : Measurable fun z : ℝ × ℝ => Ker α θ t z.1 z.2 := by
  unfold Ker e
  fun_prop

theorem u_eq (P : Par α θ) {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    u α g t x = (∫ r in Ioi (0 : ℝ), e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) *
      cexp (e θ * ((t * r : ℝ) : ℂ))) * Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ))).im / Real.pi := by
  have hint : Integrable (Function.uncurry fun y r : ℝ => Ker α θ t y r * ((g (x - y) : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 := (int_sub hg hc x).integrableOn (s := Ioi (0 : ℝ))
    refine (Integrable.mul_prod h1 (gI P.h0 (P.hk ht))).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have h2 : Measurable fun z : ℝ × ℝ => ((g (x - z.1) : ℝ) : ℂ) :=
        (by fun_prop : Continuous fun z : ℝ × ℝ => ((g (x - z.1) : ℝ) : ℂ)).measurable
      exact (Ker_meas t).mul h2
    · rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).2
        (ae_of_all _ fun z hz => ?_)
      have hz1 : (0 : ℝ) < z.1 := hz.1
      have hz2 : (0 : ℝ) < z.2 := hz.2
      show ‖Ker α θ t z.1 z.2 * ((g (x - z.1) : ℝ) : ℂ)‖ ≤ |g (x - z.1)| * _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm |g (x - z.1)|]
      exact mul_le_mul_of_nonneg_right (Ker_norm P t hz1.le hz2) (abs_nonneg _)
  have h1 : u α g t x = ∫ y in Ioi (0 : ℝ),
      (∫ r in Ioi (0 : ℝ), Ker α θ t y r * ((g (x - y) : ℝ) : ℂ)).im / Real.pi := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    show 1 / t ^ α * wright (-α) (1 - α) (-(y / t ^ α)) * g (x - y) = _
    rw [kernel_eq P.h0 P.h1 P.t1 P.t2' ht (le_of_lt hy), integral_mul_const, Complex.im_mul_ofReal]
    ring
  have h2 := Complex.imCLM.integral_comp_comm hint.integral_prod_left
  have h3 : ∫ y in Ioi (0 : ℝ), (∫ r in Ioi (0 : ℝ), Ker α θ t y r * ((g (x - y) : ℝ) : ℂ)).im =
      (∫ y in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), Ker α θ t y r * ((g (x - y) : ℝ) : ℂ)).im := h2
  rw [h1, integral_div, h3, integral_integral_swap hint]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  show ∫ y in Ioi (0 : ℝ), Ker α θ t y r * ((g (x - y) : ℝ) : ℂ) =
    e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) * cexp (e θ * ((t * r : ℝ) : ℂ))) *
      ∫ y in Ioi (0 : ℝ), cexp (-(e (α * θ) * ((r ^ α : ℝ) : ℂ) * (y : ℂ))) *
        ((g (x - y) : ℝ) : ℂ)
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show Ker α θ t y r * ((g (x - y) : ℝ) : ℂ) = _
  unfold Ker
  rw [mul_comm ((y : ℝ) : ℂ)]
  ring

theorem u_x (P : Par α θ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z => u α f t z) (u α (deriv f) t x) x := by
  let K : ℝ → ℝ := (Ioi (0 : ℝ)).indicator
    fun y => (∫ r in Ioi (0 : ℝ), Ker α θ t y r).im / Real.pi
  have hK : LocallyIntegrable K volume := by
    refine (locallyIntegrable_const (μ := (volume : Measure ℝ))
      ((∫ r in Ioi (0 : ℝ), r ^ (α - 1) * Real.exp (-(-(Real.cos θ * t) * r))) / Real.pi)).mono
      ?_ (ae_of_all _ fun y => ?_)
    · refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioi
      have h1 : StronglyMeasurable fun y : ℝ => ∫ r in Ioi (0 : ℝ), Ker α θ t y r :=
        StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
          (Ker_meas t).stronglyMeasurable
      have h3 : StronglyMeasurable fun y : ℝ => (∫ r in Ioi (0 : ℝ), Ker α θ t y r).im :=
        Complex.continuous_im.comp_stronglyMeasurable h1
      exact (h3.measurable.div_const _).aestronglyMeasurable
    · have h2 : 0 ≤ (∫ r in Ioi (0 : ℝ), r ^ (α - 1) *
          Real.exp (-(-(Real.cos θ * t) * r))) / Real.pi := by
        refine div_nonneg (setIntegral_nonneg measurableSet_Ioi fun r hr => ?_) Real.pi_pos.le
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg h2]
      by_cases hy : y ∈ Ioi (0 : ℝ)
      · show ‖(Ioi (0 : ℝ)).indicator _ y‖ ≤ _
        rw [indicator_of_mem hy, norm_div, Real.norm_of_nonneg Real.pi_pos.le]
        refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
        rw [Real.norm_eq_abs]
        refine (Complex.abs_im_le_norm _).trans ?_
        refine norm_integral_le_of_norm_le (gI P.h0 (P.hk ht)) ?_
        exact (ae_restrict_iff' measurableSet_Ioi).2
          (ae_of_all _ fun r hr => Ker_norm P t (le_of_lt hy) hr)
      · show ‖(Ioi (0 : ℝ)).indicator _ y‖ ≤ _
        rw [indicator_of_notMem hy, norm_zero]
        exact h2
  have hu : ∀ (g : ℝ → ℝ) (z : ℝ), u α g t z =
      convolution K g (ContinuousLinearMap.mul ℝ ℝ) volume z := by
    intro g z
    have h1 : convolution K g (ContinuousLinearMap.mul ℝ ℝ) volume z =
        ∫ y, (Ioi (0 : ℝ)).indicator (fun y => 1 / t ^ α *
          wright (-α) (1 - α) (-(y / t ^ α)) * g (z - y)) y := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      show K y * g (z - y) = _
      by_cases hy : y ∈ Ioi (0 : ℝ)
      · show (Ioi (0 : ℝ)).indicator _ y * _ = _
        rw [indicator_of_mem hy, indicator_of_mem hy,
          kernel_eq P.h0 P.h1 P.t1 P.t2' ht (le_of_lt hy)]
      · show (Ioi (0 : ℝ)).indicator _ y * _ = _
        rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
    rw [h1, integral_indicator measurableSet_Ioi]
    rfl
  have h := hc.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK hf x
  rw [← hu] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => hu f z)

/-- Decay of the Laplace transform. -/
theorem Fl_decay {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : ℝ) :
    ∃ C : ℝ, 0 < C ∧ (∀ μ : ℂ, 0 ≤ μ.re → ‖Fl g x μ‖ ≤ C) ∧
      ∀ μ : ℂ, 0 ≤ μ.re → ‖μ‖ * ‖Fl g x μ‖ ≤ C := by
  have b1 : 0 ≤ ∫ y in Ioi (0 : ℝ), |g (x - y)| :=
    setIntegral_nonneg measurableSet_Ioi fun y _ => abs_nonneg _
  have b2 : 0 ≤ ∫ y in Ioi (0 : ℝ), |deriv g (x - y)| :=
    setIntegral_nonneg measurableSet_Ioi fun y _ => abs_nonneg _
  refine ⟨(∫ y in Ioi (0 : ℝ), |g (x - y)|) + (∫ y in Ioi (0 : ℝ), |deriv g (x - y)|) +
    |g x| + 1, by positivity, fun μ hμ => ?_, fun μ hμ => ?_⟩
  · have h := Fl_bound hg.continuous hc x μ hμ
    linarith [abs_nonneg (g x)]
  · have h := Fl_bound (hg.continuous_deriv le_rfl) hc.deriv x μ hμ
    rw [← norm_mul, Fl_ibp hg hc]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith

theorem Fl_ray {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (x : ℝ) :
    Measurable fun r : ℝ => Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ)) :=
  (Fl_diff hg hc x).continuous.measurable.comp (by unfold e; fun_prop)

noncomputable def V (α θ : ℝ) (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (∫ r in Ioi (0 : ℝ), e θ * (cexp (e θ * ((t * r : ℝ) : ℂ)) *
    Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ)))).im / Real.pi

theorem Fl_ray_bound (P : Par α θ) {g : ℝ → ℝ} {x C : ℝ}
    (h2 : ∀ μ : ℂ, 0 ≤ μ.re → ‖μ‖ * ‖Fl g x μ‖ ≤ C) {r : ℝ} (hr : 0 < r) :
    ‖Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ))‖ ≤ C * r ^ ((1 - α) - 1) := by
  have h3 := h2 _ (P.mu_re hr)
  rw [mu_norm hr] at h3
  have h4 : r ^ ((1 - α) - 1) = (r ^ α)⁻¹ := by
    rw [← Real.rpow_neg hr.le]
    congr 1
    ring
  rw [h4, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr _)]
  linarith

theorem V_int (P : Par α θ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r : ℝ => e θ * (cexp (e θ * ((t * r : ℝ) : ℂ)) *
      Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ)))) (Ioi 0) := by
  obtain ⟨C, hC, h1, h2⟩ := Fl_decay hg hc x
  refine ((gI one_pos (P.hk ht)).const_mul C).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact ((by unfold e; fun_prop : Measurable fun r : ℝ => cexp (e θ * ((t * r : ℝ) : ℂ))).mul
      (Fl_ray hg.continuous hc x)).const_mul _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
    rw [norm_mul, norm_mul, e_norm, one_mul, norm_E, sub_self, Real.rpow_zero, one_mul, mul_comm C]
    refine mul_le_mul (le_of_eq ?_) (h1 _ (P.mu_re hr)) (norm_nonneg _) (Real.exp_pos _).le
    congr 1
    ring

theorem V_bound (P : Par α θ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      (∫ r in Ioi (0 : ℝ), ‖e θ * (cexp (e θ * ((t * r : ℝ) : ℂ)) *
        Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ)))‖) ≤ C * t ^ (α - 1) := by
  obtain ⟨C, hC, h1, h2⟩ := Fl_decay hg hc x
  have hc' : 0 < -Real.cos θ := neg_pos.2 P.hc
  have h1' : 0 < 1 - α := sub_pos.2 P.h1
  refine ⟨C * ((-Real.cos θ) ^ (α - 1) * Real.Gamma (1 - α)), by
    have := Real.Gamma_pos_of_pos h1'
    positivity, fun t ht => ?_⟩
  have hk := P.hk ht
  have h3 : ∫ r in Ioi (0 : ℝ), ‖e θ * (cexp (e θ * ((t * r : ℝ) : ℂ)) *
        Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ)))‖ ≤
      ∫ r in Ioi (0 : ℝ), C * (r ^ ((1 - α) - 1) * Real.exp (-(-(Real.cos θ * t) * r))) := by
    refine setIntegral_mono_on (V_int P hg hc x ht).norm ((gI h1' hk).const_mul C)
      measurableSet_Ioi fun r hr => ?_
    show ‖e θ * (cexp (e θ * ((t * r : ℝ) : ℂ)) *
      Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ)))‖ ≤ _
    rw [norm_mul, norm_mul, e_norm, one_mul, norm_E]
    calc Real.exp (Real.cos θ * (t * r)) * ‖Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ))‖
        ≤ Real.exp (Real.cos θ * (t * r)) * (C * r ^ ((1 - α) - 1)) :=
          mul_le_mul_of_nonneg_left (Fl_ray_bound P h2 hr) (Real.exp_pos _).le
      _ = C * (r ^ ((1 - α) - 1) * Real.exp (-(-(Real.cos θ * t) * r))) := by
          rw [show Real.cos θ * (t * r) = -(-(Real.cos θ * t) * r) by ring]
          ring
  refine h3.trans (le_of_eq ?_)
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi h1' hk]
  have h4 : (1 / -(Real.cos θ * t)) ^ (1 - α) = (-Real.cos θ) ^ (α - 1) * t ^ (α - 1) := by
    rw [← Real.mul_rpow hc'.le ht.le, one_div, Real.inv_rpow hk.le, ← Real.rpow_neg hk.le]
    congr 1 <;> ring
  rw [h4]
  ring

theorem u_t (P : Par α θ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hf' : ContDiff ℝ 1 (deriv f)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => u α f s x) (-V α θ (deriv f) x t) t := by
  obtain ⟨C, hC, h1, h2⟩ := Fl_decay hf hc x
  have hh : 0 < t / 2 := half_pos ht
  have mE : ∀ s : ℝ, Measurable fun r : ℝ => cexp (e θ * ((s * r : ℝ) : ℂ)) := fun s => by
    unfold e; fun_prop
  have mr : Measurable fun r : ℝ => ((r ^ (α - 1) : ℝ) : ℂ) := by fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (s r : ℝ) => e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) *
      cexp (e θ * ((s * r : ℝ) : ℂ))) * Fl f x (e (α * θ) * ((r ^ α : ℝ) : ℂ)))
    (F' := fun (s r : ℝ) => e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) *
      (cexp (e θ * ((s * r : ℝ) : ℂ)) * (e θ * ((1 * r : ℝ) : ℂ)))) *
        Fl f x (e (α * θ) * ((r ^ α : ℝ) : ℂ)))
    (x₀ := t) (s := Metric.ball t (t / 2))
    (bound := fun r : ℝ => C * (r ^ ((α + 1) - 1) * Real.exp (-(-(Real.cos θ * (t / 2)) * r))))
    (Metric.ball_mem_nhds _ hh)
    (Eventually.of_forall fun s => ((((mr.mul (mE s)).const_mul _).mul
      (Fl_ray hf.continuous hc x))).aestronglyMeasurable) ?_
    ((((mr.mul ((mE t).mul (by fun_prop))).const_mul _).mul
      (Fl_ray hf.continuous hc x))).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr s hs => ?_))
    ((gI (by linarith [P.h0]) (P.hk hh)).const_mul C)
    (ae_of_all _ fun r s _ => ?_)
  · have h3 : (fun s => u α f s x) =ᶠ[𝓝 t] fun s => (∫ r in Ioi (0 : ℝ), e (α * θ) *
        (((r ^ (α - 1) : ℝ) : ℂ) * cexp (e θ * ((s * r : ℝ) : ℂ))) *
          Fl f x (e (α * θ) * ((r ^ α : ℝ) : ℂ))).im / Real.pi := by
      filter_upwards [lt_mem_nhds ht] with s hs
      exact u_eq P hf.continuous hc hs x
    refine HasDerivAt.congr_of_eventuallyEq ?_ h3
    have h4 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h.2).div_const Real.pi
    refine h4.congr_deriv ?_
    have i0 := ray_gI (θ := θ) one_pos P.hc ht
    have h5 : ∫ r in Ioi (0 : ℝ), e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) *
        (cexp (e θ * ((t * r : ℝ) : ℂ)) * (e θ * ((1 * r : ℝ) : ℂ)))) *
        Fl f x (e (α * θ) * ((r ^ α : ℝ) : ℂ)) =
        (∫ r in Ioi (0 : ℝ), (e θ * ((f x : ℝ) : ℂ)) * (((r ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
          cexp (e θ * ((t * r : ℝ) : ℂ)))) -
        ∫ r in Ioi (0 : ℝ), e θ * (cexp (e θ * ((t * r : ℝ) : ℂ)) *
          Fl (deriv f) x (e (α * θ) * ((r ^ α : ℝ) : ℂ))) := by
      rw [← integral_sub (i0.const_mul _) (V_int P hf' hc.deriv x ht)]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr' : (0 : ℝ) < r := hr
      have h6 := Fl_ibp hf hc x (e (α * θ) * ((r ^ α : ℝ) : ℂ))
      have h7 : ((r ^ (α - 1) : ℝ) : ℂ) * ((1 * r : ℝ) : ℂ) = ((r ^ α : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [one_mul, ← Real.rpow_add_one hr'.ne', sub_add_cancel]
      show e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) *
        (cexp (e θ * ((t * r : ℝ) : ℂ)) * (e θ * ((1 * r : ℝ) : ℂ)))) *
        Fl f x (e (α * θ) * ((r ^ α : ℝ) : ℂ)) = _
      rw [sub_self, Real.rpow_zero, Complex.ofReal_one]
      calc _ = e θ * cexp (e θ * ((t * r : ℝ) : ℂ)) * ((e (α * θ) *
            (((r ^ (α - 1) : ℝ) : ℂ) * ((1 * r : ℝ) : ℂ))) *
              Fl f x (e (α * θ) * ((r ^ α : ℝ) : ℂ))) := by ring
        _ = _ := by
            rw [h7, h6]
            ring
    have h8 : (∫ r in Ioi (0 : ℝ), (e θ * ((f x : ℝ) : ℂ)) * (((r ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
          cexp (e θ * ((t * r : ℝ) : ℂ)))).im = 0 := by
      rw [integral_const_mul, ray_gamma one_pos P.t1 P.t2' ht]
      have h9 : e θ * e (1 * (Real.pi - θ)) = -1 := by
        rw [← e_add, one_mul, add_sub_cancel]
        exact Complex.exp_pi_mul_I
      calc _ = ((e θ * e (1 * (Real.pi - θ))) *
            ((f x * (t ^ (-(1 : ℝ)) * Real.Gamma 1) : ℝ) : ℂ)).im := by
            congr 1
            push_cast
            ring
        _ = 0 := by
            rw [h9, Complex.im_mul_ofReal]
            simp
    show (∫ r in Ioi (0 : ℝ), e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) *
        (cexp (e θ * ((t * r : ℝ) : ℂ)) * (e θ * ((1 * r : ℝ) : ℂ)))) *
        Fl f x (e (α * θ) * ((r ^ α : ℝ) : ℂ))).im / Real.pi = _
    rw [h5, Complex.sub_im, h8, zero_sub, neg_div]
    rfl
  · refine ((ray_gI P.h0 P.hc ht).norm.const_mul C).mono' ((((mr.mul (mE t)).const_mul _).mul
      (Fl_ray hf.continuous hc x))).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
    rw [norm_mul, norm_mul, e_norm, one_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (h1 _ (P.mu_re hr)) (norm_nonneg _)
  · have hr' : (0 : ℝ) < r := hr
    have hs' : t / 2 < s := by
      have := (abs_lt.1 (by simpa [Real.dist_eq] using hs : |s - t| < t / 2)).1
      linarith
    have h3 : r ^ ((α + 1) - 1) = r ^ (α - 1) * r := by
      rw [← Real.rpow_add_one hr'.ne']
      congr 1
      ring
    rw [norm_mul, norm_mul, e_norm, one_mul, norm_mul, norm_mul, norm_mul, e_norm, one_mul, norm_E,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr'.le _),
      one_mul, Real.norm_of_nonneg hr'.le, h3, mul_comm C]
    refine mul_le_mul ?_ (h1 _ (P.mu_re hr)) (norm_nonneg _) (by positivity)
    rw [mul_assoc, mul_comm r]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hr'.le)
      (Real.rpow_nonneg hr'.le _)
    have h4 := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hs'.le hr'.le) P.hc.le
    linarith
  · have h3 : HasDerivAt (fun s : ℝ => ((s * r : ℝ) : ℂ)) ((1 * r : ℝ) : ℂ) s :=
      ((hasDerivAt_id s).mul_const r).ofReal_comp
    exact ((((h3.const_mul (e θ)).cexp).const_mul _).const_mul _).mul_const _

end Par

/-! ### the incomplete Gamma kernel -/

noncomputable def wK (α t : ℝ) (s : ℝ) : ℂ := (((t - s) ^ (-α) : ℝ) : ℂ)

noncomputable def KK (α t : ℝ) (q : ℂ) : ℂ :=
  ∫ s in Ioc (0 : ℝ) t, cexp (q * (s : ℂ)) * wK α t s

theorem wI {α t : ℝ} (h1 : α < 1) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (t - s) ^ (-α)) (Ioc 0 t) := by
  have h2 : IntervalIntegrable (fun s : ℝ => s ^ (-α)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h3 := h2.comp_sub_left t
  rw [sub_zero, sub_self] at h3
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1 h3.symm

theorem wKI {α t : ℝ} (h1 : α < 1) (ht : 0 < t) : IntegrableOn (wK α t) (Ioc 0 t) :=
  (wI h1 ht).ofReal

theorem KK_diff {α t : ℝ} (h1 : α < 1) (ht : 0 < t) : Differentiable ℂ (KK α t) :=
  lap_diff (wKI h1 ht) t ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs _ => by
    rw [abs_of_pos hs.1]; exact hs.2))

theorem KKI {α t : ℝ} (h1 : α < 1) (ht : 0 < t) (q : ℂ) :
    IntegrableOn (fun s : ℝ => cexp (q * (s : ℂ)) * wK α t s) (Ioc 0 t) := by
  refine ((wKI h1 ht).norm.const_mul (Real.exp (‖q‖ * t))).mono'
    ((by fun_prop : Continuous fun s : ℝ => cexp (q * (s : ℂ))).aestronglyMeasurable.mul
      (wKI h1 ht).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
  rw [norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  calc (q * (s : ℂ)).re ≤ ‖q * (s : ℂ)‖ := Complex.re_le_norm _
    _ = ‖q‖ * |s| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [abs_of_pos hs.1]; exact hs.2) (norm_nonneg _)

theorem KK_crude {α t : ℝ} (h1 : α < 1) (ht : 0 < t) {q : ℂ} (hq : ‖q‖ ≤ 1) :
    ‖KK α t q‖ ≤ Real.exp t * ∫ s in Ioc (0 : ℝ) t, ‖wK α t s‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((wKI h1 ht).norm.const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
  rw [norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  calc (q * (s : ℂ)).re ≤ ‖q * (s : ℂ)‖ := Complex.re_le_norm _
    _ = ‖q‖ * |s| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 * t := mul_le_mul hq (by rw [abs_of_pos hs.1]; exact hs.2) (abs_nonneg _) zero_le_one
    _ = t := one_mul t

/-- The kernel in the left half plane. -/
theorem KK_left {α t : ℝ} (h0 : 0 < α) (h1 : α < 1) {q : ℂ} (hq : q.re ≤ 0) {δ : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) :
    ‖q * KK α t q‖ ≤ ‖q‖ * (Real.exp (q.re * (t - δ)) * (δ ^ (1 - α) / (1 - α))) +
      2 * δ ^ (-α) := by
  have ht : 0 < t := hδ.trans_le hδt
  have ha : 0 ≤ t - δ := sub_nonneg.2 hδt
  have hI := KKI h1 ht q
  have hsplit : KK α t q = (∫ s in (0 : ℝ)..(t - δ), cexp (q * (s : ℂ)) * wK α t s) +
      ∫ s in (t - δ)..t, cexp (q * (s : ℂ)) * wK α t s := by
    have hI' := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 hI
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hI'.mono_set (by rw [uIcc_of_le ha, uIcc_of_le ht.le]; exact Icc_subset_Icc le_rfl (by linarith)))
      (hI'.mono_set (by
        rw [uIcc_of_le (by linarith : t - δ ≤ t), uIcc_of_le ht.le]
        exact Icc_subset_Icc ha le_rfl)), intervalIntegral.integral_of_le ht.le]
    rfl
  -- the part near the singularity
  have p2 : ‖∫ s in (t - δ)..t, cexp (q * (s : ℂ)) * wK α t s‖ ≤
      Real.exp (q.re * (t - δ)) * (δ ^ (1 - α) / (1 - α)) := by
    have hv : ∫ s in (t - δ)..t, (t - s) ^ (-α) = δ ^ (1 - α) / (1 - α) := by
      rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-α)) t, sub_self,
        sub_sub_cancel, integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring,
        Real.zero_rpow (by linarith), sub_zero]
    rw [← hv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ fun s hs => ?_) ?_
    · have h3 : 0 ≤ t - s := by linarith [hs.2]
      rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
      show _ * ‖(((t - s) ^ (-α) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h3 _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonpos_left hs.1.le hq)) (Real.rpow_nonneg h3 _)
    · refine IntervalIntegrable.const_mul ?_ _
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 ?_
      exact (wI h1 ht).mono_set (Ioc_subset_Ioc_left ha)
  -- integration by parts on the rest
  have hd : ∀ s ∈ uIcc 0 (t - δ), HasDerivAt (fun s : ℝ => cexp (q * (s : ℂ)) * wK α t s)
      (q * (cexp (q * (s : ℂ)) * wK α t s) +
        cexp (q * (s : ℂ)) * ((α * (t - s) ^ (-α - 1) : ℝ) : ℂ)) s := by
    intro s hs
    rw [uIcc_of_le ha] at hs
    have h3 : 0 < t - s := by linarith [hs.2]
    have e1 : HasDerivAt (fun s : ℝ => cexp (q * (s : ℂ))) (cexp (q * (s : ℂ)) * (q * 1)) s :=
      ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul q).cexp
    have e2 : HasDerivAt (fun s : ℝ => (t - s) ^ (-α)) ((0 - 1) * -α * (t - s) ^ (-α - 1)) s :=
      ((hasDerivAt_const s t).sub (hasDerivAt_id s)).rpow_const (Or.inl h3.ne')
    refine (e1.mul e2.ofReal_comp).congr_deriv ?_
    unfold wK
    push_cast
    ring
  have c1 : ContinuousOn (fun s : ℝ => cexp (q * (s : ℂ)) * wK α t s) (uIcc 0 (t - δ)) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have c3 : ContinuousOn (fun s : ℝ => α * (t - s) ^ (-α - 1)) (uIcc 0 (t - δ)) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun s hs => Or.inl ?_)
    rw [uIcc_of_le ha] at hs
    linarith [hs.2]
  have c2 : ContinuousOn (fun s : ℝ => cexp (q * (s : ℂ)) * ((α * (t - s) ^ (-α - 1) : ℝ) : ℂ))
      (uIcc 0 (t - δ)) :=
    (by fun_prop : Continuous fun s : ℝ => cexp (q * (s : ℂ))).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn c3)
  have ibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((c1.intervalIntegrable.const_mul q).add c2.intervalIntegrable)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable.const_mul q) c2.intervalIntegrable,
    intervalIntegral.integral_const_mul] at ibp
  have hrest : ∫ s in (0 : ℝ)..(t - δ), α * (t - s) ^ (-α - 1) = δ ^ (-α) - t ^ (-α) := by
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t - δ)
      (f := fun s : ℝ => (t - s) ^ (-α)) (f' := fun s : ℝ => α * (t - s) ^ (-α - 1))
      (fun s hs => by
        rw [uIcc_of_le ha] at hs
        refine (((hasDerivAt_const s t).sub (hasDerivAt_id s)).rpow_const
          (Or.inl (by linarith [hs.2] : (0 : ℝ) < t - s).ne')).congr_deriv ?_
        simp only [Pi.sub_apply, id_eq]
        ring) c3.intervalIntegrable
    rw [h3, sub_sub_cancel, sub_zero]
  have p3 : ‖∫ s in (0 : ℝ)..(t - δ), cexp (q * (s : ℂ)) * ((α * (t - s) ^ (-α - 1) : ℝ) : ℂ)‖ ≤
      δ ^ (-α) - t ^ (-α) := by
    rw [← hrest]
    refine intervalIntegral.norm_integral_le_of_norm_le ha (ae_of_all _ fun s hs => ?_)
      c3.intervalIntegrable
    have h3 : 0 < t - s := by linarith [hs.2]
    have h4 : 0 ≤ α * (t - s) ^ (-α - 1) := mul_nonneg h0.le (Real.rpow_nonneg h3.le _)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.norm_real,
      Real.norm_of_nonneg h4]
    exact mul_le_of_le_one_left h4 (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg hq hs.1.le))
  have p1 : ‖q * ∫ s in (0 : ℝ)..(t - δ), cexp (q * (s : ℂ)) * wK α t s‖ ≤ 2 * δ ^ (-α) := by
    have h3 : q * ∫ s in (0 : ℝ)..(t - δ), cexp (q * (s : ℂ)) * wK α t s =
        cexp (q * ((t - δ : ℝ) : ℂ)) * ((δ ^ (-α) : ℝ) : ℂ) - ((t ^ (-α) : ℝ) : ℂ) -
        ∫ s in (0 : ℝ)..(t - δ), cexp (q * (s : ℂ)) * ((α * (t - s) ^ (-α - 1) : ℝ) : ℂ) := by
      rw [eq_sub_iff_add_eq, ibp]
      unfold wK
      rw [sub_sub_cancel, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [h3]
    have h4 : ‖cexp (q * ((t - δ : ℝ) : ℂ)) * ((δ ^ (-α) : ℝ) : ℂ)‖ ≤ δ ^ (-α) := by
      rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hδ.le _) (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg hq ha))
    have h5 : ‖((t ^ (-α) : ℝ) : ℂ)‖ = t ^ (-α) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    have h6 := norm_sub_le (cexp (q * ((t - δ : ℝ) : ℂ)) * ((δ ^ (-α) : ℝ) : ℂ))
      ((t ^ (-α) : ℝ) : ℂ)
    refine (norm_sub_le _ _).trans ?_
    linarith
  rw [hsplit, mul_add, add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ p1)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left p2 (norm_nonneg _)

theorem shiftI (F : ℝ → ℂ) (t : ℝ) : ∫ s in Ioi (0 : ℝ), F (s + t) = ∫ r in Ioi t, F r := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) ((Ioi t).indicator F) t]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  show (Ioi (0 : ℝ)).indicator (fun s => F (s + t)) s = (Ioi t).indicator F (s + t)
  by_cases h : 0 < s
  · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from h),
      indicator_of_mem (show s + t ∈ Ioi t from lt_add_of_pos_left t h)]
  · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from h),
      indicator_of_notMem (show s + t ∉ Ioi t from fun h' => h (by simpa using h'))]

/-- The kernel in the right half plane: up to a bounded error it is a Gamma integral. -/
theorem KK_right {α t : ℝ} (h0 : 0 < α) (h1 : α < 1) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X φ : ℝ), 0 ≤ φ → φ < Real.pi / 2 →
      ‖cexp ((X : ℂ) + (φ : ℂ) * I) * KK α t (cexp ((X : ℂ) + (φ : ℂ) * I)) -
        (Real.Gamma (1 - α) : ℂ) * (cexp ((α : ℂ) * ((X : ℂ) + (φ : ℂ) * I)) *
          cexp ((t : ℂ) * cexp ((X : ℂ) + (φ : ℂ) * I)))‖ ≤ C := by
  have hpi := Real.pi_pos
  have h1' : 0 < 1 - α := sub_pos.2 h1
  have iw : IntegrableOn (fun s : ℝ => (s + t) ^ (-α - 1)) (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)
  refine ⟨t ^ (-α) + ∫ s in Ioi (0 : ℝ), α * (s + t) ^ (-α - 1),
    add_nonneg (Real.rpow_nonneg ht.le _) (setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg h0.le (Real.rpow_nonneg (by linarith [show (0 : ℝ) < s from hs]) _)),
    fun X φ hφ0 hφ1 => ?_⟩
  have hqe : cexp ((X : ℂ) + (φ : ℂ) * I) = ((Real.exp X : ℝ) : ℂ) * e φ := by
    unfold e
    rw [Complex.exp_add, Complex.ofReal_exp]
  obtain ⟨q, hq⟩ : ∃ q, q = cexp ((X : ℂ) + (φ : ℂ) * I) := ⟨_, rfl⟩
  have hR := Real.exp_pos X
  have hre : 0 < q.re := by
    rw [hq, hqe, Complex.re_ofReal_mul, e_re]
    exact mul_pos hR (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩)
  have hqE : ∀ s : ℝ, ‖cexp (-(q * (s : ℂ)))‖ = Real.exp (-(q.re * s)) := fun s => by
    rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]
  -- the complete Gamma integral
  have gam : ∫ r in Ioi (0 : ℝ), cexp (-(q * (r : ℂ))) * ((r ^ (-α) : ℝ) : ℂ) =
      e (-((1 - α) * φ)) * (((Real.exp X) ^ (-(1 - α)) * Real.Gamma (1 - α) : ℝ) : ℂ) := by
    have h2 := ray_gamma (θ := Real.pi - φ) h1' (by linarith) (by linarith) hR
    have h3 := congrArg (starRingEnd ℂ) h2
    rw [← integral_conj] at h3
    have h4 : ∀ a : ℝ, (starRingEnd ℂ) (e a) = e (-a) := by
      intro a
      unfold e
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      push_cast
      ring
    rw [map_mul, h4, Complex.conj_ofReal, sub_sub_cancel] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    show _ = (starRingEnd ℂ) (((r ^ (1 - α - 1) : ℝ) : ℂ) *
      cexp (e (Real.pi - φ) * ((Real.exp X * r : ℝ) : ℂ)))
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, h4, Complex.conj_ofReal,
      mul_comm, hq, hqe]
    have h5 : e (-(Real.pi - φ)) = -e φ := by
      rw [show -(Real.pi - φ) = φ + -Real.pi by ring, e_add, ← h4,
        show e Real.pi = -1 from Complex.exp_pi_mul_I, map_neg, map_one]
      ring
    rw [h5, show 1 - α - 1 = -α by ring]
    congr 2
    push_cast
    ring
  have gi : IntegrableOn (fun r : ℝ => cexp (-(q * (r : ℂ))) * ((r ^ (-α) : ℝ) : ℂ)) (Ioi 0) := by
    refine (gI h1' hre).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
    rw [norm_mul, hqE, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hr) _),
      show 1 - α - 1 = -α by ring, mul_comm]
  -- the tail
  have tl : ∫ r in Ioi t, cexp (-(q * (r : ℂ))) * ((r ^ (-α) : ℝ) : ℂ) =
      cexp (-(q * (t : ℂ))) * ∫ s in Ioi (0 : ℝ), cexp (-(q * (s : ℂ))) *
        (((s + t) ^ (-α) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    rw [← shiftI (fun r : ℝ => cexp (-(q * (r : ℂ))) * ((r ^ (-α) : ℝ) : ℂ)) t]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    show cexp (-(q * ((s + t : ℝ) : ℂ))) * _ =
      cexp (-(q * (t : ℂ))) * (cexp (-(q * (s : ℂ))) * _)
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hd : ∫ r in Ioc 0 t, cexp (-(q * (r : ℂ))) * ((r ^ (-α) : ℝ) : ℂ) =
      cexp (-(q * (t : ℂ))) * KK α t q := by
    unfold KK
    rw [← integral_const_mul, ← intervalIntegral.integral_of_le ht.le,
      ← intervalIntegral.integral_of_le ht.le]
    have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
      (fun r : ℝ => cexp (-(q * (r : ℂ))) * ((r ^ (-α) : ℝ) : ℂ)) t
    rw [sub_zero, sub_self] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show cexp (-(q * ((t - s : ℝ) : ℂ))) * _ = cexp (-(q * (t : ℂ))) * (cexp (q * (s : ℂ)) * wK α t s)
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  -- integration by parts in the tail
  have it : IntegrableOn (fun s : ℝ => cexp (-(q * (s : ℂ))) * (((s + t) ^ (-α) : ℝ) : ℂ))
      (Ioi 0) := by
    refine ((gI one_pos hre).const_mul (t ^ (-α))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_)
    have hs' : (0 : ℝ) < s := hs
    rw [norm_mul, hqE, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      sub_self, Real.rpow_zero, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith))
      (Real.exp_pos _).le
  have it2 : IntegrableOn (fun s : ℝ => cexp (-(q * (s : ℂ))) *
      ((α * (s + t) ^ (-α - 1) : ℝ) : ℂ)) (Ioi 0) ∧
      ‖∫ s in Ioi (0 : ℝ), cexp (-(q * (s : ℂ))) * ((α * (s + t) ^ (-α - 1) : ℝ) : ℂ)‖ ≤
        ∫ s in Ioi (0 : ℝ), α * (s + t) ^ (-α - 1) := by
    have hb : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖cexp (-(q * (s : ℂ))) *
        ((α * (s + t) ^ (-α - 1) : ℝ) : ℂ)‖ ≤ α * (s + t) ^ (-α - 1) := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_)
      have hs' : (0 : ℝ) < s := hs
      have h4 : 0 ≤ α * (s + t) ^ (-α - 1) := mul_nonneg h0.le (Real.rpow_nonneg (by linarith) _)
      rw [norm_mul, hqE, Complex.norm_real, Real.norm_of_nonneg h4]
      exact mul_le_of_le_one_left h4 (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_pos hre hs').le))
    exact ⟨(iw.const_mul α).mono' (Measurable.aestronglyMeasurable (by fun_prop)) hb,
      norm_integral_le_of_norm_le (iw.const_mul α) hb⟩
  have hder : ∀ s ∈ Ici (0 : ℝ), HasDerivAt
      (fun s : ℝ => -(cexp (-(q * (s : ℂ))) * (((s + t) ^ (-α) : ℝ) : ℂ)))
      (q * (cexp (-(q * (s : ℂ))) * (((s + t) ^ (-α) : ℝ) : ℂ)) +
        cexp (-(q * (s : ℂ))) * ((α * (s + t) ^ (-α - 1) : ℝ) : ℂ)) s := by
    intro s hs
    have hs' : 0 < s + t := by linarith [show (0 : ℝ) ≤ s from hs]
    have e1 : HasDerivAt (fun s : ℝ => cexp (-(q * (s : ℂ)))) (cexp (-(q * (s : ℂ))) * -(q * 1)) s :=
      (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul q).neg).cexp
    have e2 : HasDerivAt (fun s : ℝ => (s + t) ^ (-α)) (1 * -α * (s + t) ^ (-α - 1)) s :=
      ((hasDerivAt_id s).add_const t).rpow_const (Or.inl hs'.ne')
    refine ((e1.mul e2.ofReal_comp).neg).congr_deriv ?_
    push_cast
    ring
  have hlim : Tendsto (fun s : ℝ => -(cexp (-(q * (s : ℂ))) * (((s + t) ^ (-α) : ℝ) : ℂ))) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => t ^ (-α) * Real.exp (-(q.re * s))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hre)).const_mul (t ^ (-α))
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [norm_neg, norm_mul, hqE, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith))
      (Real.exp_pos _).le
  have ibp := integral_Ioi_of_hasDerivAt_of_tendsto' hder ((it.const_mul q).add it2.1) hlim
  rw [integral_add (it.const_mul q) it2.1, integral_const_mul] at ibp
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul, zero_add,
    sub_neg_eq_add] at ibp
  -- assembling
  have hsum := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (gi.mono_set Ioc_subset_Ioi_self) (gi.mono_set (Ioi_subset_Ioi ht.le))
  rw [Ioc_union_Ioi_eq_Ioi ht.le, gam, hd, tl] at hsum
  have hE : cexp (q * (t : ℂ)) * cexp (-(q * (t : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hpow : q * (e (-((1 - α) * φ)) * (((Real.exp X) ^ (-(1 - α)) : ℝ) : ℂ)) =
      cexp ((α : ℂ) * ((X : ℂ) + (φ : ℂ) * I)) := by
    rw [← elog, hq, hqe]
    have h2 : Real.exp X * (Real.exp X) ^ (-(1 - α)) = (Real.exp X) ^ α := by
      rw [mul_comm, ← Real.rpow_add_one hR.ne']
      congr 1
      ring
    have h3 : e φ * e (-((1 - α) * φ)) = e (α * φ) := by
      rw [← e_add]
      congr 1
      ring
    rw [← h2, ← h3]
    push_cast
    ring
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ s in Ioi (0 : ℝ), cexp (-(q * (s : ℂ))) *
    (((s + t) ^ (-α) : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hS] at hsum ibp
  have hfin : q * KK α t q - (Real.Gamma (1 - α) : ℂ) *
      (cexp ((α : ℂ) * ((X : ℂ) + (φ : ℂ) * I)) * cexp ((t : ℂ) * q)) = -(q * S) := by
    rw [← hpow, mul_comm (t : ℂ) q]
    rw [Complex.ofReal_mul] at hsum
    linear_combination (-(q * cexp (q * (t : ℂ)))) * hsum - (q * KK α t q + q * S) * hE
  rw [← hq, hfin, norm_neg, eq_sub_of_add_eq ibp]
  refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) it2.2)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]

/-! ### the Caputo derivative -/

section Cap
variable {α θ : ℝ}

theorem ez_norm (X φ : ℝ) : ‖cexp ((X : ℂ) + (φ : ℂ) * I)‖ = Real.exp X := by
  rw [Complex.norm_exp]
  simp

theorem eaz (α X φ : ℝ) : cexp ((α : ℂ) * ((X : ℂ) + (φ : ℂ) * I)) =
    ((Real.exp (α * X) : ℝ) : ℂ) * e (α * φ) := by
  rw [← elog, ← Real.exp_mul, mul_comm X, mul_comm]

theorem eaz_norm (α X φ : ℝ) : ‖cexp ((α : ℂ) * ((X : ℂ) + (φ : ℂ) * I))‖ = Real.exp (α * X) := by
  rw [eaz, norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem Par.eaz_re (P : Par α θ) (X : ℝ) {φ : ℝ} (h : 0 ≤ φ) (h' : φ ≤ θ) :
    0 ≤ (cexp ((α : ℂ) * ((X : ℂ) + (φ : ℂ) * I))).re := by
  rw [eaz, Complex.re_ofReal_mul, e_re]
  have h1 := mul_le_mul_of_nonneg_left h' P.h0.le
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [mul_nonneg P.h0.le h, Real.pi_pos]) (by linarith [P.t2]))

theorem im0 {z w : ℂ} (h : z.im = 0) (h' : w.im = 0) : (z * w).im = 0 := by
  rw [Complex.mul_im, h, h', mul_zero, zero_mul, add_zero]

theorem im_e (x : ℝ) {y : ℂ} (h : y = (x : ℂ)) : (cexp y).im = 0 := by
  rw [h, Complex.exp_ofReal_im]

noncomputable def Bk (α t : ℝ) (z : ℂ) : ℂ :=
  cexp z * KK α t (cexp z) -
    (Real.Gamma (1 - α) : ℂ) * (cexp ((α : ℂ) * z) * cexp ((t : ℂ) * cexp z))

theorem Bk_real (α t x : ℝ) : (Bk α t (x : ℂ)).im = 0 := by
  have h1 : (KK α t ((Real.exp x : ℝ) : ℂ)).im = 0 := by
    have h : KK α t ((Real.exp x : ℝ) : ℂ) =
        ((∫ s in Ioc (0 : ℝ) t, Real.exp (Real.exp x * s) * (t - s) ^ (-α) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      show cexp (((Real.exp x : ℝ) : ℂ) * (s : ℂ)) * (((t - s) ^ (-α) : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [h, Complex.ofReal_im]
  unfold Bk
  rw [Complex.sub_im, ← Complex.ofReal_exp, im0 (Complex.ofReal_im _) h1,
    im0 (Complex.ofReal_im _) (im0 (im_e (α * x) (by push_cast; rfl))
      (im_e (t * Real.exp x) (by push_cast; rfl))), sub_zero]

theorem Bk_low (P : Par α θ) {t : ℝ} (ht : 0 < t) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X φ : ℝ, X ≤ 0 →
    ‖Bk α t ((X : ℂ) + (φ : ℂ) * I)‖ ≤ C * Real.exp (α * X) := by
  have hG := Real.Gamma_pos_of_pos (sub_pos.2 P.h1)
  have hJ : 0 ≤ ∫ s in Ioc (0 : ℝ) t, ‖wK α t s‖ :=
    setIntegral_nonneg measurableSet_Ioc fun s _ => norm_nonneg _
  refine ⟨Real.exp t * (∫ s in Ioc (0 : ℝ) t, ‖wK α t s‖) + Real.Gamma (1 - α) * Real.exp t,
    by positivity, fun X φ hX => ?_⟩
  have hq : ‖cexp ((X : ℂ) + (φ : ℂ) * I)‖ ≤ 1 := by
    rw [ez_norm]; exact Real.exp_le_one_iff.2 hX
  have h1 : Real.exp X ≤ Real.exp (α * X) :=
    Real.exp_le_exp.2 (by nlinarith [P.h1])
  have h2 : ‖cexp ((t : ℂ) * cexp ((X : ℂ) + (φ : ℂ) * I))‖ ≤ Real.exp t := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le hq
  unfold Bk
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, ez_norm, eaz_norm, Complex.norm_real,
    Real.norm_of_nonneg hG.le, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_comm]
    exact mul_le_mul (KK_crude P.h1 ht hq) h1 (Real.exp_pos _).le (by positivity)
  · calc _ ≤ Real.Gamma (1 - α) * (Real.exp (α * X) * Real.exp t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hG.le
      _ = _ := by ring

theorem Bk_left (P : Par α θ) {t : ℝ} (ht : 0 < t) {X φ δ : ℝ} (h1 : Real.cos φ ≤ 0)
    (hδ : 0 < δ) (hδt : δ ≤ t) :
    ‖Bk α t ((X : ℂ) + (φ : ℂ) * I)‖ ≤ Real.exp X * (Real.exp (Real.exp X * Real.cos φ * (t - δ)) *
      (δ ^ (1 - α) / (1 - α))) + 2 * δ ^ (-α) +
      Real.Gamma (1 - α) * (Real.exp (α * X) * Real.exp (Real.exp X * Real.cos φ * t)) := by
  have hG := Real.Gamma_pos_of_pos (sub_pos.2 P.h1)
  have hre : (cexp ((X : ℂ) + (φ : ℂ) * I)).re = Real.exp X * Real.cos φ := by
    rw [Complex.exp_re]
    simp
  have h2 := KK_left (t := t) P.h0 P.h1 (q := cexp ((X : ℂ) + (φ : ℂ) * I))
    (by rw [hre]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h1) hδ hδt
  rw [hre, ez_norm] at h2
  unfold Bk
  refine (norm_sub_le _ _).trans (add_le_add h2 (le_of_eq ?_))
  rw [norm_mul, norm_mul, eaz_norm, Complex.norm_real, Real.norm_of_nonneg hG.le, Complex.norm_exp,
    Complex.re_ofReal_mul, hre, mul_comm t]

theorem vtop (P : Par α θ) {t : ℝ} (ht : 0 < t) {F : ℂ → ℂ} (hF : Continuous F) {C : ℝ}
    (hC : 0 < C) (h2 : ∀ X φ : ℝ, 0 ≤ φ → φ ≤ θ →
      ‖F ((X : ℂ) + (φ : ℂ) * I)‖ ≤ C * Real.exp (-(α * X)))
    (hB : Continuous (Bk α t)) :
    Tendsto (fun X : ℝ => ∫ φ in (0 : ℝ)..θ, F ((X : ℂ) + (φ : ℂ) * I) *
      Bk α t ((X : ℂ) + (φ : ℂ) * I)) atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  have hG := Real.Gamma_pos_of_pos (sub_pos.2 P.h1)
  have h1' : 0 < 1 - α := sub_pos.2 P.h1
  obtain ⟨C1, hC1, hr⟩ := KK_right P.h0 P.h1 ht
  have hEa : ∀ X : ℝ, Real.exp (-(α * X)) * Real.exp (α * X) = 1 := fun X => by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hz : Tendsto (fun X : ℝ => Real.exp (-(α * X))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop P.h0)
  have key := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := θ) (l := atTop) (F := fun (X φ : ℝ) => F ((X : ℂ) + (φ : ℂ) * I) *
      Bk α t ((X : ℂ) + (φ : ℂ) * I)) (f := fun _ => (0 : ℂ))
    (fun _ => C * (C1 + (1 / (1 - α) + 2 + Real.Gamma (1 - α))))
    (Eventually.of_forall fun X => (by fun_prop : Continuous fun φ : ℝ =>
      F ((X : ℂ) + (φ : ℂ) * I) * Bk α t ((X : ℂ) + (φ : ℂ) * I)).aestronglyMeasurable) ?_
    intervalIntegrable_const ?_
  · simpa using key
  · filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (-Real.log t)] with X hX0 hXt
    refine ae_of_all _ fun φ hφ => ?_
    rw [uIoc_of_le P.pos.le] at hφ
    rw [norm_mul]
    have hE1 : Real.exp (-(α * X)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg P.h0.le hX0))
    have a1 : 0 ≤ 1 / (1 - α) + 2 + Real.Gamma (1 - α) := by positivity
    by_cases h : φ < Real.pi / 2
    · refine mul_le_mul ((h2 X φ hφ.1.le hφ.2).trans (mul_le_of_le_one_right hC.le hE1))
        ((hr X φ hφ.1.le h).trans (by linarith)) (norm_nonneg _) hC.le
    · have hcos : Real.cos φ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h)
        (by linarith [hφ.2, P.t3])
      have hδt : Real.exp (-X) ≤ t := by
        rw [← Real.exp_log ht]
        exact Real.exp_le_exp.2 (by linarith)
      have b := Bk_left P ht (X := X) hcos (Real.exp_pos (-X)) hδt
      have e1 : Real.exp (Real.exp X * Real.cos φ * (t - Real.exp (-X))) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcos) (sub_nonneg.2 hδt))
      have e2 : Real.exp (Real.exp X * Real.cos φ * t) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcos) ht.le)
      have e3 : Real.exp X * (Real.exp (-X)) ^ (1 - α) = Real.exp (α * X) := by
        rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
      have e4 : (Real.exp (-X)) ^ (-α) = Real.exp (α * X) := by
        rw [← Real.exp_mul]; congr 1; ring
      have b' : ‖Bk α t ((X : ℂ) + (φ : ℂ) * I)‖ ≤
          Real.exp (α * X) * (1 / (1 - α) + 2 + Real.Gamma (1 - α)) := by
        refine b.trans ?_
        have c1 : Real.exp X * (Real.exp (Real.exp X * Real.cos φ * (t - Real.exp (-X))) *
            ((Real.exp (-X)) ^ (1 - α) / (1 - α))) ≤ Real.exp (α * X) * (1 / (1 - α)) := by
          calc _ = Real.exp (Real.exp X * Real.cos φ * (t - Real.exp (-X))) *
                ((Real.exp X * (Real.exp (-X)) ^ (1 - α)) * (1 / (1 - α))) := by ring
            _ ≤ 1 * (Real.exp (α * X) * (1 / (1 - α))) := by
                rw [e3]
                exact mul_le_mul_of_nonneg_right e1 (by positivity)
            _ = _ := one_mul _
        have c2 : Real.Gamma (1 - α) * (Real.exp (α * X) * Real.exp (Real.exp X * Real.cos φ * t))
            ≤ Real.Gamma (1 - α) * (Real.exp (α * X) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le) hG.le
        rw [e4]
        linarith
      calc _ ≤ (C * Real.exp (-(α * X))) *
            (Real.exp (α * X) * (1 / (1 - α) + 2 + Real.Gamma (1 - α))) :=
            mul_le_mul (h2 X φ hφ.1.le hφ.2) b' (norm_nonneg _) (by positivity)
        _ = C * (Real.exp (-(α * X)) * Real.exp (α * X)) *
            (1 / (1 - α) + 2 + Real.Gamma (1 - α)) := by ring
        _ ≤ _ := by
            rw [hEa, mul_one]
            exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  · have hne : ∀ᵐ φ : ℝ ∂volume, φ ≠ Real.pi / 2 := by
      refine compl_mem_ae_iff.2 ?_
      exact measure_singleton _
    filter_upwards [hne] with φ hφne hφ
    rw [uIoc_of_le P.pos.le] at hφ
    by_cases h : φ < Real.pi / 2
    · refine squeeze_zero_norm (a := fun X : ℝ => C * Real.exp (-(α * X)) * C1) (fun X => ?_) ?_
      · rw [norm_mul]
        exact mul_le_mul (h2 X φ hφ.1.le hφ.2) (hr X φ hφ.1.le h) (norm_nonneg _) (by positivity)
      · simpa using (hz.const_mul C).mul_const C1
    · have h' : Real.pi / 2 < φ := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hφne)
      have hcos : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt h'
        (by linarith [hφ.2, P.t3])
      have hh : 0 < t / 2 := half_pos ht
      have hk : 0 < -(Real.cos φ * (t / 2)) := neg_pos.2 (mul_neg_of_neg_of_pos hcos hh)
      have hk2 : 0 < -(Real.cos φ * t) := neg_pos.2 (mul_neg_of_neg_of_pos hcos ht)
      let c := (t / 2) ^ (1 - α) / (1 - α)
      have l1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 - α) _ hk).comp
        Real.tendsto_exp_atTop
      have l2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 _ hk2).comp
        Real.tendsto_exp_atTop
      have l3 := (((l1.mul_const c).add (hz.mul_const (2 * (t / 2) ^ (-α)))).add
        (l2.const_mul (Real.Gamma (1 - α)))).const_mul C
      simp only [zero_mul, add_zero, mul_zero] at l3
      refine squeeze_zero_norm (fun X => ?_) l3
      rw [norm_mul]
      have b := Bk_left P ht (X := X) hcos.le hh (by linarith : t / 2 ≤ t)
      refine (mul_le_mul (h2 X φ hφ.1.le hφ.2) b (norm_nonneg _) (by positivity)).trans
        (le_of_eq ?_)
      have e1 : Real.exp (-(α * X)) * Real.exp X = (Real.exp X) ^ (1 - α) := by
        rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
      have e5 : Real.exp X * Real.cos φ * (t - t / 2) =
          -(-(Real.cos φ * (t / 2))) * Real.exp X := by ring
      have e6 : Real.exp X * Real.cos φ * t = -(-(Real.cos φ * t)) * Real.exp X := by ring
      show _ = C * ((Real.exp X) ^ (1 - α) * Real.exp (-(-(Real.cos φ * (t / 2))) * Real.exp X) * c +
        Real.exp (-(α * X)) * (2 * (t / 2) ^ (-α)) + Real.Gamma (1 - α) *
          ((Real.exp X) ^ (0 : ℝ) * Real.exp (-(-(Real.cos φ * t)) * Real.exp X)))
      rw [Real.rpow_zero, one_mul, ← e1, e5, e6]
      calc _ = C * (Real.exp (-(α * X)) * Real.exp X *
              Real.exp (-(-(Real.cos φ * (t / 2))) * Real.exp X) * c +
            Real.exp (-(α * X)) * (2 * (t / 2) ^ (-α)) + Real.Gamma (1 - α) *
              ((Real.exp (-(α * X)) * Real.exp (α * X)) *
                Real.exp (-(-(Real.cos φ * t)) * Real.exp X))) := by ring
        _ = _ := by rw [hEa, one_mul]

theorem Bk_diff (P : Par α θ) {t : ℝ} (ht : 0 < t) : Differentiable ℂ (Bk α t) := by
  have h := KK_diff P.h1 ht
  exact (Complex.differentiable_exp.mul (h.comp Complex.differentiable_exp)).sub
    ((by fun_prop : Differentiable ℂ fun z : ℂ => cexp ((α : ℂ) * z) *
      cexp ((t : ℂ) * cexp z)).const_mul _)

theorem uI (P : Par α θ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r : ℝ => e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) *
      cexp (e θ * ((t * r : ℝ) : ℂ))) * Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ))) (Ioi 0) := by
  obtain ⟨C, hC, b1, b2⟩ := Fl_decay hg hc x
  refine ((ray_gI P.h0 P.hc ht).norm.const_mul C).mono' ?_ ?_
  · exact ((by unfold e; fun_prop : Measurable fun r : ℝ => e (α * θ) *
      (((r ^ (α - 1) : ℝ) : ℂ) * cexp (e θ * ((t * r : ℝ) : ℂ)))).mul
        (Fl_ray hg.continuous hc x)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
    rw [norm_mul, norm_mul, e_norm, one_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (b1 _ (P.mu_re hr)) (norm_nonneg _)

noncomputable def Fe (α : ℝ) (g : ℝ → ℝ) (x : ℝ) (z : ℂ) : ℂ := Fl g x (cexp ((α : ℂ) * z))

theorem Fe_diff (α : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : ℝ) :
    Differentiable ℂ (Fe α g x) :=
  (Fl_diff hg.continuous hc x).comp (by fun_prop : Differentiable ℂ fun z : ℂ => cexp ((α : ℂ) * z))

theorem Fe_real (α : ℝ) {g : ℝ → ℝ} (x y : ℝ) : (Fe α g x (y : ℂ)).im = 0 := by
  unfold Fe
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  exact Fl_real x _

theorem Fe_dec (P : Par α θ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X φ : ℝ, 0 ≤ φ → φ ≤ θ → ‖Fe α g x ((X : ℂ) + (φ : ℂ) * I)‖ ≤ C ∧
      ‖Fe α g x ((X : ℂ) + (φ : ℂ) * I)‖ ≤ C * Real.exp (-(α * X)) := by
  obtain ⟨C, hC, b1, b2⟩ := Fl_decay hg hc x
  refine ⟨C, hC, fun X φ h1 h2 => ⟨b1 _ (P.eaz_re X h1 h2), ?_⟩⟩
  have h3 := b2 _ (P.eaz_re X h1 h2)
  rw [eaz_norm] at h3
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h3

theorem ident_vm (P : Par α θ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun X : ℝ => ∫ φ in (0 : ℝ)..θ, (fun z => Fe α g x z * Bk α t z)
      (((-X : ℝ) : ℂ) + (φ : ℂ) * I)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := Fe_dec P hg hc x
  obtain ⟨C2, hC2, bl⟩ := Bk_low P ht
  have hz : Tendsto (fun X : ℝ => C * (C2 * Real.exp (-(α * X)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop P.h0)).const_mul C2).const_mul C
  refine vert (A := fun z => Fe α g x z * Bk α t z) (fun X => -X) _ hz ?_ P.pos.le
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX φ h1 h2
  have h3 := bl (-X) φ (by linarith)
  rw [mul_neg] at h3
  show ‖Fe α g x _ * Bk α t _‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (hb (-X) φ h1 h2).1 h3 (norm_nonneg _) hC.le

noncomputable def gK (α θ t : ℝ) (g : ℝ → ℝ) (x r : ℝ) : ℂ :=
  Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ)) * (e θ * KK α t (e θ * (r : ℂ)))

theorem ident_log (α θ t : ℝ) (g : ℝ → ℝ) (x y : ℝ) :
    ((Real.exp y : ℝ) : ℂ) * (gK α θ t g x (Real.exp y) - (Real.Gamma (1 - α) : ℂ) *
      (e (α * θ) * ((((Real.exp y) ^ (α - 1) : ℝ) : ℂ) *
        cexp (e θ * ((t * Real.exp y : ℝ) : ℂ))) *
          Fl g x (e (α * θ) * (((Real.exp y) ^ α : ℝ) : ℂ)))) =
      Fe α g x ((y : ℂ) + (θ : ℂ) * I) * Bk α t ((y : ℂ) + (θ : ℂ) * I) := by
  have h1 : ((Real.exp y : ℝ) : ℂ) * e θ = cexp ((y : ℂ) + (θ : ℂ) * I) := by
    unfold e
    rw [Complex.exp_add, Complex.ofReal_exp]
  have h2 : ((Real.exp y : ℝ) : ℂ) * (((Real.exp y) ^ (α - 1) : ℝ) : ℂ) =
      (((Real.exp y) ^ α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [mul_comm, ← Real.rpow_add_one (Real.exp_pos y).ne', sub_add_cancel]
  have h3 : e θ * ((t * Real.exp y : ℝ) : ℂ) = (t : ℂ) * cexp ((y : ℂ) + (θ : ℂ) * I) := by
    rw [← h1]
    push_cast
    ring
  unfold Fe gK Bk
  rw [h3, mul_comm (e θ) ((Real.exp y : ℝ) : ℂ), h1, ← elog α θ y]
  generalize Fl g x (e (α * θ) * (((Real.exp y) ^ α : ℝ) : ℂ)) = L
  generalize cexp ((t : ℂ) * cexp ((y : ℂ) + (θ : ℂ) * I)) = N
  generalize KK α t (cexp ((y : ℂ) + (θ : ℂ) * I)) = K
  rw [← h1, ← h2]
  ring

/-- The fractional integral of the ray integral `V` is again a ray integral. -/
theorem ident (P : Par α θ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : ℝ)
    {t : ℝ} (ht : 0 < t) (hi : IntegrableOn (gK α θ t g x) (Ioi 0)) :
    (∫ r in Ioi (0 : ℝ), gK α θ t g x r).im = Real.Gamma (1 - α) * (Real.pi * u α g t x) := by
  obtain ⟨C, hC, hb⟩ := Fe_dec P hg hc x
  have i2 := (uI P hg hc x ht).const_mul (Real.Gamma (1 - α) : ℂ)
  have h := rot_im (A := fun z => Fe α g x z * Bk α t z) P.pos.le
    (fun z _ _ => (Fe_diff α hg hc x z).mul (Bk_diff P ht z))
    (vtop P ht (Fe_diff α hg hc x).continuous hC (fun X φ h h' => (hb X φ h h').2)
      (Bk_diff P ht).continuous)
    (ident_vm P hg hc x ht) (fun y => im0 (Fe_real α x y) (Bk_real α t y)) _
    (fun y => ident_log α θ t g x y) (hi.sub i2)
  have h4 := integral_sub hi i2
  rw [integral_const_mul] at h4
  have h5 := congrArg Complex.im h4
  rw [Complex.sub_im, Complex.im_ofReal_mul] at h5
  have h6 := u_eq P hg.continuous hc ht x
  have h7 := Real.pi_pos.ne'
  rw [h6, mul_div_cancel₀ _ h7]
  have h8 := h5.symm.trans h
  linarith

theorem caputo_V (P : Par α θ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => V α θ g x s / (t - s) ^ α) (Ioc 0 t) ∧
      ∫ s in Ioc (0 : ℝ) t, V α θ g x s / (t - s) ^ α = Real.Gamma (1 - α) * u α g t x := by
  obtain ⟨C, hC, hV⟩ := V_bound P hg hc x
  have hh : 0 < t / 2 := half_pos ht
  let f : ℝ × ℝ → ℂ := fun z => wK α t z.1 * (e θ * (cexp (e θ * ((z.1 * z.2 : ℝ) : ℂ)) *
    Fl g x (e (α * θ) * ((z.2 ^ α : ℝ) : ℂ))))
  have hm : Measurable f := by
    refine Measurable.mul (by unfold wK; fun_prop) (Measurable.const_mul (Measurable.mul
      (by unfold e; fun_prop) ((Fl_ray hg.continuous hc x).comp measurable_snd)) _)
  have hint : Integrable f ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs =>
        ((V_int P hg hc x hs.1).const_mul (wK α t s)).congr (ae_of_all _ fun _ => rfl))
    · have i1 : IntegrableOn (fun s : ℝ => s ^ (α - 1)) (Ioc 0 t) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith [P.h0]))
      refine (((i1.const_mul ((t / 2) ^ (-α))).add
        ((wI P.h1 ht).const_mul ((t / 2) ^ (α - 1)))).const_mul C).mono'
        hm.aestronglyMeasurable.norm.integral_prod_right' ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
      have hs0 : 0 < s := hs.1
      have ht0 : 0 ≤ t - s := sub_nonneg.2 hs.2
      have w0 : 0 ≤ (t - s) ^ (-α) := Real.rpow_nonneg ht0 _
      have s0 : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs0.le _
      have h1 : ∫ r in Ioi (0 : ℝ), ‖f (s, r)‖ = (t - s) ^ (-α) *
          ∫ r in Ioi (0 : ℝ), ‖e θ * (cexp (e θ * ((s * r : ℝ) : ℂ)) *
            Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ)))‖ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun r => ?_)
        show ‖(((t - s) ^ (-α) : ℝ) : ℂ) * _‖ = _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg w0]
      rw [Real.norm_of_nonneg (integral_nonneg fun r => norm_nonneg _), h1]
      have h2 : (t - s) ^ (-α) * s ^ (α - 1) ≤
          (t / 2) ^ (-α) * s ^ (α - 1) + (t / 2) ^ (α - 1) * (t - s) ^ (-α) := by
        by_cases h : s ≤ t / 2
        · have h3 : (t - s) ^ (-α) ≤ (t / 2) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos hh (by linarith) (by linarith [P.h0])
          have h4 := mul_le_mul_of_nonneg_right h3 s0
          have h5 : 0 ≤ (t / 2) ^ (α - 1) * (t - s) ^ (-α) := by positivity
          linarith
        · have h3 : s ^ (α - 1) ≤ (t / 2) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos hh (not_le.1 h).le (by linarith [P.h1])
          have h4 := mul_le_mul_of_nonneg_left h3 w0
          have h5 : 0 ≤ (t / 2) ^ (-α) * s ^ (α - 1) := by positivity
          linarith
      calc _ ≤ (t - s) ^ (-α) * (C * s ^ (α - 1)) := mul_le_mul_of_nonneg_left (hV s hs0) w0
        _ = C * ((t - s) ^ (-α) * s ^ (α - 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hC
  have hs : ∀ s ∈ Ioc (0 : ℝ) t, V α θ g x s / (t - s) ^ α =
      (∫ r in Ioi (0 : ℝ), f (s, r)).im / Real.pi := by
    intro s hs
    show _ = (∫ r in Ioi (0 : ℝ), wK α t s * _).im / Real.pi
    rw [integral_const_mul]
    unfold wK V
    rw [Complex.im_ofReal_mul, Real.rpow_neg (sub_nonneg.2 hs.2)]
    ring
  have hr : ∀ r : ℝ, ∫ s in Ioc (0 : ℝ) t, f (s, r) = gK α θ t g x r := by
    intro r
    unfold gK KK
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    show wK α t s * (e θ * (cexp (e θ * ((s * r : ℝ) : ℂ)) * _)) =
      Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ)) * e θ * (cexp (e θ * (r : ℂ) * (s : ℂ)) * wK α t s)
    rw [show e θ * (r : ℂ) * (s : ℂ) = e θ * ((s * r : ℝ) : ℂ) by push_cast; ring]
    ring
  have il := hint.integral_prod_left
  have ir := hint.integral_prod_right
  simp only [hr] at ir
  constructor
  · refine IntegrableOn.congr_fun (il.im.div_const Real.pi) (fun s h => (hs s h).symm)
      measurableSet_Ioc
  · have h2 : ∫ s in Ioc (0 : ℝ) t, (∫ r in Ioi (0 : ℝ), f (s, r)).im =
        (∫ s in Ioc (0 : ℝ) t, ∫ r in Ioi (0 : ℝ), f (s, r)).im :=
      Complex.imCLM.integral_comp_comm il
    rw [setIntegral_congr_fun measurableSet_Ioc hs, integral_div, h2,
      integral_integral_swap (f := fun s r => f (s, r)) hint]
    simp only [hr]
    rw [ident P hg hc x ht ir]
    have := Real.pi_pos.ne'
    field_simp

end Cap

/-! ### the initial value -/

section Lim
variable {α θ : ℝ}

theorem Par.s0 (P : Par α θ) : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi P.pos P.t3

theorem D_low (P : Par α θ) {R φ : ℝ} (hR : 0 ≤ R) (h : 0 ≤ φ) (h' : φ ≤ θ) :
    Real.sin θ ≤ ‖1 + (R : ℂ) * e φ‖ ∧ Real.sin θ * R ≤ ‖1 + (R : ℂ) * e φ‖ := by
  have h1 : ‖1 + (R : ℂ) * e φ‖ ^ 2 = 1 + 2 * (R * Real.cos φ) + R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, e_re, e_im, Complex.one_re, Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have h2 : R * Real.cos θ ≤ R * Real.cos φ := mul_le_mul_of_nonneg_left
    (Real.cos_le_cos_of_nonneg_of_le_pi h P.t2' h') hR
  have h3 := Real.sin_sq_add_cos_sq θ
  constructor
  · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [h1]
    nlinarith [sq_nonneg (R + Real.cos θ)]
  · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [h1]
    nlinarith [sq_nonneg (1 + R * Real.cos θ), sq_nonneg R]

theorem D_ne (P : Par α θ) {R φ : ℝ} (hR : 0 ≤ R) (h : 0 ≤ φ) (h' : φ ≤ θ) :
    1 + (R : ℂ) * e φ ≠ 0 :=
  norm_pos_iff.1 (P.s0.trans_le (D_low P hR h h').1)

theorem ez (X φ : ℝ) : cexp ((X : ℂ) + (φ : ℂ) * I) = ((Real.exp X : ℝ) : ℂ) * e φ := by
  unfold e
  rw [Complex.exp_add, Complex.ofReal_exp]

theorem maxI {a : ℝ} (ha : a < -1) :
    IntegrableOn (fun r : ℝ => (max 1 r) ^ a) (Ioi 0) := by
  have h1 : IntegrableOn (fun r : ℝ => (r + 1) ^ a) (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt ha (by norm_num)
  refine (h1.const_mul ((1 / 2 : ℝ) ^ a)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
  have hr' : (0 : ℝ) < r := hr
  have h2 : 0 < max 1 r := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h2.le _), ← Real.mul_rpow (by norm_num) (by linarith)]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by
    linarith [le_max_left (1 : ℝ) r, le_max_right (1 : ℝ) r]) (by linarith)

theorem exp1 {z : ℂ} (hz : z.re ≤ 0) : ‖1 - cexp z‖ ≤ 2 * ‖z‖ ∧ ‖1 - cexp z‖ ≤ 2 := by
  have h2 : ‖1 - cexp z‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp]
    linarith [Real.exp_le_one_iff.2 hz]
  refine ⟨?_, h2⟩
  by_cases h : ‖z‖ ≤ 1
  · rw [norm_sub_rev]
    exact Complex.norm_exp_sub_one_le h
  · linarith [not_le.1 h]

theorem E_re (P : Par α θ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    (e θ * ((t * r : ℝ) : ℂ)).re ≤ 0 := by
  rw [Complex.re_mul_ofReal, e_re]
  exact mul_nonpos_of_nonpos_of_nonneg P.hc.le (mul_pos ht hr).le

theorem E_n {t r : ℝ} (ht : 0 < t) (hr : 0 < r) : ‖e θ * ((t * r : ℝ) : ℂ)‖ = t * r := by
  rw [norm_mul, e_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos ht hr).le]

noncomputable def MM (θ t r : ℝ) : ℂ :=
  cexp (e θ * ((t * r : ℝ) : ℂ)) - (1 + (r : ℂ) * e θ)⁻¹

theorem MM_meas (t : ℝ) : Measurable (MM θ t) := by
  unfold MM e
  fun_prop

theorem MM_bound (P : Par α θ) {t : ℝ} (ht : 0 < t) : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε →
    ε ≤ 1 / 2 → ∀ r : ℝ, 0 < r → r ^ (ε - 1) * ‖MM θ t r‖ ≤ C * (max 1 r) ^ (-(3 / 2) : ℝ) := by
  have hs := P.s0
  have hk := P.hk ht
  refine ⟨2 * t + (Real.sin θ)⁻¹ + (-(Real.cos θ * t))⁻¹, by positivity, fun ε h0 h1 r hr => ?_⟩
  have hD := D_low P hr.le P.pos.le le_rfl
  have hDn := D_ne P hr.le P.pos.le le_rfl
  have hDp : 0 < ‖1 + (r : ℂ) * e θ‖ := norm_pos_iff.2 hDn
  have i1 := inv_pos.2 hs
  have i2 := inv_pos.2 hk
  have hrp : 0 < r ^ (ε - 1) := Real.rpow_pos_of_pos hr _
  by_cases h : r ≤ 1
  · have a1 : ‖MM θ t r‖ ≤ (2 * t + (Real.sin θ)⁻¹) * r := by
      have e1 : MM θ t r = (r : ℂ) * e θ * (1 + (r : ℂ) * e θ)⁻¹ -
          (1 - cexp (e θ * ((t * r : ℝ) : ℂ))) := by
        unfold MM
        linear_combination -(mul_inv_cancel₀ hDn)
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      have h3 := (exp1 (E_re P ht hr)).1
      rw [E_n ht hr] at h3
      have h4 : ‖(r : ℂ) * e θ * (1 + (r : ℂ) * e θ)⁻¹‖ ≤ r * (Real.sin θ)⁻¹ := by
        rw [norm_mul, norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
          norm_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hs hD.1) hr.le
      linarith
    have a2 : r ^ (ε - 1) * r ≤ 1 := by
      rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
      exact Real.rpow_le_one hr.le h h0
    rw [max_eq_left h, Real.one_rpow, mul_one]
    calc _ ≤ r ^ (ε - 1) * ((2 * t + (Real.sin θ)⁻¹) * r) := mul_le_mul_of_nonneg_left a1 hrp.le
      _ = (2 * t + (Real.sin θ)⁻¹) * (r ^ (ε - 1) * r) := by ring
      _ ≤ (2 * t + (Real.sin θ)⁻¹) * 1 := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ ≤ _ := by linarith
  · have h' : 1 < r := not_le.1 h
    have a1 : ‖MM θ t r‖ ≤ ((Real.sin θ)⁻¹ + (-(Real.cos θ * t))⁻¹) * r⁻¹ := by
      unfold MM
      refine (norm_sub_le _ _).trans ?_
      have h3 : ‖cexp (e θ * ((t * r : ℝ) : ℂ))‖ ≤ (-(Real.cos θ * t) * r)⁻¹ := by
        rw [norm_E, show Real.cos θ * (t * r) = -(-(Real.cos θ * t) * r) by ring, Real.exp_neg]
        refine inv_anti₀ (mul_pos hk hr) ?_
        linarith [Real.add_one_le_exp (-(Real.cos θ * t) * r)]
      have h4 : ‖(1 + (r : ℂ) * e θ)⁻¹‖ ≤ (Real.sin θ * r)⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ (mul_pos hs hr) hD.2
      rw [mul_inv] at h3 h4
      linarith
    have a2 : r ^ (ε - 1) * r⁻¹ ≤ r ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]
      exact Real.rpow_le_rpow_of_exponent_le h'.le (by linarith)
    rw [max_eq_right h'.le]
    calc _ ≤ r ^ (ε - 1) * (((Real.sin θ)⁻¹ + (-(Real.cos θ * t))⁻¹) * r⁻¹) :=
          mul_le_mul_of_nonneg_left a1 hrp.le
      _ = ((Real.sin θ)⁻¹ + (-(Real.cos θ * t))⁻¹) * (r ^ (ε - 1) * r⁻¹) := by ring
      _ ≤ _ := mul_le_mul (by linarith) a2 (by positivity) (by positivity)

theorem MM_int (P : Par α θ) {t : ℝ} (ht : 0 < t) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    IntegrableOn (fun r : ℝ => ((r ^ (ε - 1) : ℝ) : ℂ) * MM θ t r) (Ioi 0) := by
  obtain ⟨C, hC, hb⟩ := MM_bound P ht
  refine ((maxI (by norm_num : (-(3 / 2) : ℝ) < -1)).const_mul C).mono'
    ((by fun_prop : Measurable fun r : ℝ => ((r ^ (ε - 1) : ℝ) : ℂ)).mul
      (MM_meas t)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hr) _)]
  exact hb ε h0 h1 r hr

theorem D_diff (P : Par α θ) (z : ℂ) (h : 0 ≤ z.im) (h' : z.im ≤ θ) :
    DifferentiableAt ℂ (fun z => (1 + cexp z)⁻¹) z := by
  refine DifferentiableAt.inv (by fun_prop) ?_
  have h1 := D_ne P (Real.exp_pos z.re).le h h'
  rwa [← ez, Complex.re_add_im] at h1

theorem D_real (y : ℝ) : ((1 + cexp (y : ℂ))⁻¹).im = 0 := by
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_inv,
    Complex.ofReal_im]

theorem D_inv (P : Par α θ) (X : ℝ) {φ : ℝ} (h : 0 ≤ φ) (h' : φ ≤ θ) :
    ‖(1 + cexp ((X : ℂ) + (φ : ℂ) * I))⁻¹‖ ≤ (Real.sin θ)⁻¹ ∧
      ‖(1 + cexp ((X : ℂ) + (φ : ℂ) * I))⁻¹‖ ≤ (Real.sin θ)⁻¹ * Real.exp (-X) := by
  have hD := D_low P (Real.exp_pos X).le h h'
  rw [ez, norm_inv, Real.exp_neg, ← mul_inv]
  exact ⟨inv_anti₀ P.s0 hD.1, inv_anti₀ (mul_pos P.s0 (Real.exp_pos X)) hD.2⟩

theorem ten {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun X : ℝ => c * Real.exp (-(a * X))) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).const_mul c

theorem rot_b {A : ℂ → ℂ} {θ : ℝ} (h0 : 0 ≤ θ)
    (hA : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ θ → DifferentiableAt ℂ A z)
    (hr : ∀ x : ℝ, (A (x : ℂ)).im = 0) {Bp Bm : ℝ → ℝ} (tp : Tendsto Bp atTop (𝓝 0))
    (tm : Tendsto Bm atTop (𝓝 0))
    (hp : ∀ X φ : ℝ, 0 ≤ φ → φ ≤ θ → ‖A ((X : ℂ) + (φ : ℂ) * I)‖ ≤ Bp X)
    (hm : ∀ X φ : ℝ, 0 ≤ φ → φ ≤ θ → ‖A (((-X : ℝ) : ℂ) + (φ : ℂ) * I)‖ ≤ Bm X) (g : ℝ → ℂ)
    (hg : ∀ x : ℝ, ((Real.exp x : ℝ) : ℂ) * g (Real.exp x) = A ((x : ℂ) + (θ : ℂ) * I))
    (hi : IntegrableOn g (Ioi (0 : ℝ))) : (∫ r in Ioi (0 : ℝ), g r).im = 0 :=
  rot_im h0 hA (vert (fun X => X) Bp tp (Eventually.of_forall hp) h0)
    (vert (fun X => -X) Bm tm (Eventually.of_forall hm) h0) hr g hg hi

noncomputable def A3 (ε : ℝ) (z : ℂ) : ℂ := cexp ((ε : ℂ) * z) * (1 + cexp z)⁻¹

theorem A3_p (P : Par α θ) (ε X φ : ℝ) (h : 0 ≤ φ) (h' : φ ≤ θ) :
    ‖A3 ε ((X : ℂ) + (φ : ℂ) * I)‖ ≤ (Real.sin θ)⁻¹ * Real.exp (-((1 - ε) * X)) := by
  unfold A3
  rw [norm_mul, eaz_norm, mul_comm]
  calc _ ≤ (Real.sin θ)⁻¹ * Real.exp (-X) * Real.exp (ε * X) :=
        mul_le_mul_of_nonneg_right (D_inv P X h h').2 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem A3_m (P : Par α θ) (ε X φ : ℝ) (h : 0 ≤ φ) (h' : φ ≤ θ) :
    ‖A3 ε (((-X : ℝ) : ℂ) + (φ : ℂ) * I)‖ ≤ (Real.sin θ)⁻¹ * Real.exp (-(ε * X)) := by
  unfold A3
  rw [norm_mul, eaz_norm, mul_comm, mul_neg]
  exact mul_le_mul_of_nonneg_right (D_inv P (-X) h h').1 (Real.exp_pos _).le

noncomputable def g3 (θ ε r : ℝ) : ℂ :=
  e (ε * θ) * (((r ^ (ε - 1) : ℝ) : ℂ) * (1 + (r : ℂ) * e θ)⁻¹)

theorem rpc (ε y : ℝ) : ((Real.exp y : ℝ) : ℂ) * (((Real.exp y) ^ (ε - 1) : ℝ) : ℂ) =
    (((Real.exp y) ^ ε : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  rw [mul_comm, ← Real.rpow_add_one (Real.exp_pos y).ne', sub_add_cancel]

theorem g3_log (θ ε y : ℝ) : ((Real.exp y : ℝ) : ℂ) * g3 θ ε (Real.exp y) =
    A3 ε ((y : ℂ) + (θ : ℂ) * I) := by
  unfold g3 A3
  rw [← elog ε θ y, ez, ← rpc ε y]
  ring

theorem g3_im (P : Par α θ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2)
    (hi : IntegrableOn (g3 θ ε) (Ioi 0)) : (∫ r in Ioi (0 : ℝ), g3 θ ε r).im = 0 :=
  rot_b P.pos.le (A := A3 ε)
    (fun z h h' => (by fun_prop : DifferentiableAt ℂ (fun z => cexp ((ε : ℂ) * z)) z).mul
      (D_diff P z h h'))
    (fun y => im0 (im_e (ε * y) (by push_cast; rfl)) (D_real y))
    (ten (by linarith) _) (ten h0 _) (A3_p P ε) (A3_m P ε) (g3 θ ε) (g3_log θ ε) hi

theorem J_eps (P : Par α θ) {t : ℝ} (ht : 0 < t) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    (∫ r in Ioi (0 : ℝ), e (ε * θ) * (((r ^ (ε - 1) : ℝ) : ℂ) * MM θ t r)).im =
      t ^ (-ε) * (Real.pi / Real.Gamma (1 - ε)) := by
  have i1 := (ray_gI h0 P.hc ht).const_mul (e (ε * θ))
  have i2 := (MM_int P ht h0.le h1).const_mul (e (ε * θ))
  have e1 : ∀ r : ℝ, g3 θ ε r =
      e (ε * θ) * (((r ^ (ε - 1) : ℝ) : ℂ) * cexp (e θ * ((t * r : ℝ) : ℂ))) -
        e (ε * θ) * (((r ^ (ε - 1) : ℝ) : ℂ) * MM θ t r) := fun r => by
    unfold g3 MM
    ring
  have h := g3_im P h0 h1 ((i1.sub i2).congr (ae_of_all _ fun r => (e1 r).symm))
  rw [integral_congr_ae (ae_of_all _ e1), integral_sub i1 i2, Complex.sub_im] at h
  rw [← sub_eq_zero.1 h, integral_const_mul, ray_gamma h0 P.t1 P.t2' ht, ← mul_assoc, ← e_add,
    show ε * θ + ε * (Real.pi - θ) = Real.pi * ε by ring, Complex.im_mul_ofReal, e_im, refl ε h0]
  ring

theorem J1 (P : Par α θ) {t : ℝ} (ht : 0 < t) :
    (∫ r in Ioi (0 : ℝ), ((r ^ ((0 : ℝ) - 1) : ℝ) : ℂ) * MM θ t r).im = Real.pi := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 / 2 := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε using hε
  obtain ⟨C, hC, hb⟩ := MM_bound P ht
  have hlim := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (ε r : ℝ) => e (ε * θ) * (((r ^ (ε - 1) : ℝ) : ℂ) * MM θ t r))
    (f := fun r : ℝ => e (0 * θ) * (((r ^ ((0 : ℝ) - 1) : ℝ) : ℂ) * MM θ t r))
    (fun r => C * (max 1 r) ^ (-(3 / 2) : ℝ))
    (Eventually.of_forall fun ε => (((by fun_prop : Measurable fun r : ℝ =>
      ((r ^ (ε - 1) : ℝ) : ℂ)).mul (MM_meas t)).const_mul _).aestronglyMeasurable)
    (hev.mono fun ε hε => (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => by
      rw [norm_mul, e_norm, one_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hr) _)]
      exact hb ε hε.1.le hε.2 r hr))
    ((maxI (by norm_num)).const_mul C)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => by
      have hr' : (0 : ℝ) < r := hr
      have c2 : Continuous fun ε : ℝ => r ^ (ε - 1) :=
        (Real.continuous_const_rpow hr'.ne').comp (continuous_id.sub continuous_const)
      have c3 : Continuous fun ε : ℝ => e (ε * θ) := by
        unfold e
        fun_prop
      exact ((c3.mul ((Complex.continuous_ofReal.comp c2).mul continuous_const)).tendsto
        0).mono_left nhdsWithin_le_nhds))
  have h2 := (Complex.continuous_im.tendsto _).comp hlim
  have h3 : Tendsto (fun ε : ℝ => t ^ (-ε) * (Real.pi / Real.Gamma (1 - ε))) (𝓝[>] 0)
      (𝓝 (t ^ (-(0 : ℝ)) * (Real.pi / Real.Gamma (1 - 0)))) := by
    have hG : ContinuousAt (fun ε : ℝ => Real.Gamma (1 - ε)) 0 := by
      refine ContinuousAt.comp (g := Real.Gamma) ?_ (by fun_prop)
      refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have c1 : ContinuousAt (fun ε : ℝ => t ^ (-ε) * (Real.pi / Real.Gamma (1 - ε))) 0 := by
      refine ContinuousAt.mul ?_ (continuousAt_const.div hG ?_)
      · exact ((Real.continuous_const_rpow ht.ne').comp continuous_neg).continuousAt
      · rw [sub_zero, Real.Gamma_one]
        exact one_ne_zero
    exact c1.tendsto.mono_left nhdsWithin_le_nhds
  have h4 := tendsto_nhds_unique (h2.congr' (hev.mono fun ε hε => J_eps P ht hε.1 hε.2)) h3
  have e0 : e (0 * θ) = 1 := by
    unfold e
    simp
  simp only [e0, one_mul] at h4
  rw [h4, neg_zero, Real.rpow_zero, one_mul, sub_zero, Real.Gamma_one, div_one]

noncomputable def T (α θ : ℝ) (g : ℝ → ℝ) (x t r : ℝ) : ℂ := ((r ^ ((0 : ℝ) - 1) : ℝ) : ℂ) *
  ((1 - cexp (e θ * ((t * r : ℝ) : ℂ))) * Fl g x (e (α * θ) * ((r ^ α : ℝ) : ℂ)))

theorem T_meas (α θ : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x t : ℝ) :
    AEStronglyMeasurable (T α θ g x t) (volume.restrict (Ioi 0)) :=
  ((by fun_prop : Measurable fun r : ℝ => ((r ^ ((0 : ℝ) - 1) : ℝ) : ℂ)).mul
    ((by unfold e; fun_prop : Measurable fun r : ℝ =>
      1 - cexp (e θ * ((t * r : ℝ) : ℂ))).mul (Fl_ray hg.continuous hc x))).aestronglyMeasurable

theorem T_bound (P : Par α θ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ r : ℝ, 0 < r →
      ‖T α θ g x t r‖ ≤ (2 * (t + 1) * C) * (max 1 r) ^ (-1 - α) := by
  obtain ⟨C, hC, b1, b2⟩ := Fl_decay hg hc x
  refine ⟨C, hC, fun t ht r hr => ?_⟩
  have h1 := exp1 (E_re P ht hr)
  rw [E_n ht hr] at h1
  have hr1 : r ^ ((0 : ℝ) - 1) = r⁻¹ := by rw [zero_sub, Real.rpow_neg_one]
  unfold T
  rw [norm_mul, norm_mul, hr1, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hr).le]
  by_cases h : r ≤ 1
  · rw [max_eq_left h, Real.one_rpow, mul_one]
    calc _ ≤ r⁻¹ * (2 * (t * r) * C) := mul_le_mul_of_nonneg_left
          (mul_le_mul h1.1 (b1 _ (P.mu_re hr)) (norm_nonneg _) (by positivity)) (inv_pos.2 hr).le
      _ = 2 * t * C := by field_simp
      _ ≤ _ := by nlinarith
  · have h' : 1 < r := not_le.1 h
    rw [max_eq_right h'.le]
    calc _ ≤ r⁻¹ * (2 * (C * r ^ ((1 - α) - 1))) := mul_le_mul_of_nonneg_left
          (mul_le_mul h1.2 (Fl_ray_bound P b2 hr) (norm_nonneg _) two_pos.le) (inv_pos.2 hr).le
      _ = 2 * C * r ^ (-1 - α) := by
          rw [← Real.rpow_neg_one r, show (-1 : ℝ) - α = -1 + ((1 - α) - 1) by ring,
            Real.rpow_add hr]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
          nlinarith

theorem T_int (P : Par α θ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x : ℝ) {t : ℝ} (ht : 0 < t) : IntegrableOn (T α θ g x t) (Ioi 0) := by
  obtain ⟨C, hC, hb⟩ := T_bound P hg hc x
  exact ((maxI (by linarith [P.h0] : -1 - α < -1)).const_mul _).mono' (T_meas α θ hg hc x t)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => hb t ht r hr))

theorem T_lim (P : Par α θ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x : ℝ) : Tendsto (fun t => ∫ r in Ioi (0 : ℝ), T α θ g x t r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := T_bound P hg hc x
  have h := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := T α θ g x) (f := fun _ => (0 : ℂ))
    (fun r => (2 * (1 + 1) * C) * (max 1 r) ^ (-1 - α))
    (Eventually.of_forall (T_meas α θ hg hc x))
    (by
      filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
      refine (hb t ht.1 r hr).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
        (zero_le_one.trans (le_max_left _ _)) _))
      nlinarith [ht.2])
    ((maxI (by linarith [P.h0])).const_mul _)
    (ae_of_all _ fun r => by
      have c1 : Continuous fun t : ℝ => T α θ g x t r := by
        unfold T
        fun_prop
      have h1 := (c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have h2 : T α θ g x 0 r = 0 := by
        unfold T
        rw [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_mul, mul_zero]
      rwa [h2] at h1)
  rwa [integral_zero] at h

noncomputable def A2 (α : ℝ) (f : ℝ → ℝ) (x : ℝ) (z : ℂ) : ℂ :=
  ((f x : ℝ) : ℂ) * (1 + cexp z)⁻¹ - Fe α (deriv f) x z

noncomputable def g2 (α θ : ℝ) (f : ℝ → ℝ) (x r : ℝ) : ℂ := ((r ^ ((0 : ℝ) - 1) : ℝ) : ℂ) *
  (((f x : ℝ) : ℂ) * (1 + (r : ℂ) * e θ)⁻¹ -
    Fl (deriv f) x (e (α * θ) * ((r ^ α : ℝ) : ℂ)))

theorem g2_log (α θ : ℝ) (f : ℝ → ℝ) (x y : ℝ) : ((Real.exp y : ℝ) : ℂ) *
    g2 α θ f x (Real.exp y) = A2 α f x ((y : ℂ) + (θ : ℂ) * I) := by
  unfold g2 A2 Fe
  rw [← elog α θ y, ez, ← mul_assoc, rpc, Real.rpow_zero, Complex.ofReal_one, one_mul]

theorem g2_im (P : Par α θ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hf' : ContDiff ℝ 1 (deriv f)) (x : ℝ) (hi : IntegrableOn (g2 α θ f x) (Ioi 0)) :
    (∫ r in Ioi (0 : ℝ), g2 α θ f x r).im = 0 := by
  obtain ⟨C0, hC0, a⟩ := Fe_dec P hf hc x
  obtain ⟨C, hC, b⟩ := Fe_dec P hf' hc.deriv x
  have tn : ∀ C : ℝ, Tendsto (fun X : ℝ => |f x| * (Real.sin θ)⁻¹ * Real.exp (-(1 * X)) +
      C * Real.exp (-(α * X))) atTop (𝓝 0) := fun C => by
    simpa using (ten one_pos (|f x| * (Real.sin θ)⁻¹)).add (ten P.h0 C)
  refine rot_b P.pos.le (A := A2 α f x)
    (fun z h h' => ((D_diff P z h h').const_mul _).sub (Fe_diff α hf' hc.deriv x z))
    (fun y => ?_) (tn C) (tn C0) (fun X φ h h' => ?_) (fun X φ h h' => ?_) (g2 α θ f x)
    (g2_log α θ f x) hi
  · unfold A2
    rw [Complex.sub_im, im0 (Complex.ofReal_im _) (D_real y), Fe_real, sub_zero]
  · unfold A2
    refine (norm_sub_le _ _).trans (add_le_add ?_ (b X φ h h').2)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc, one_mul]
    exact mul_le_mul_of_nonneg_left (D_inv P X h h').2 (abs_nonneg _)
  · have h6 := Fl_ibp hf hc x (cexp ((α : ℂ) * (((-X : ℝ) : ℂ) + (φ : ℂ) * I)))
    have hne := D_ne P (Real.exp_pos (-X)).le h h'
    rw [← ez] at hne
    have h7 : A2 α f x (((-X : ℝ) : ℂ) + (φ : ℂ) * I) =
        -(((f x : ℝ) : ℂ) * (cexp (((-X : ℝ) : ℂ) + (φ : ℂ) * I) *
          (1 + cexp (((-X : ℝ) : ℂ) + (φ : ℂ) * I))⁻¹)) +
        cexp ((α : ℂ) * (((-X : ℝ) : ℂ) + (φ : ℂ) * I)) *
          Fe α f x (((-X : ℝ) : ℂ) + (φ : ℂ) * I) := by
      unfold A2 Fe
      linear_combination ((f x : ℝ) : ℂ) * (mul_inv_cancel₀ hne) - h6
    rw [h7]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg, norm_mul, norm_mul, ez_norm, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc, one_mul, mul_comm (Real.sin θ)⁻¹]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (D_inv P (-X) h h').1
        (Real.exp_pos _).le) (abs_nonneg _)
    · rw [norm_mul, eaz_norm, mul_neg, mul_comm C0]
      exact mul_le_mul_of_nonneg_left (a (-X) φ h h').1 (Real.exp_pos _).le

theorem u_split (P : Par α θ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hf' : ContDiff ℝ 1 (deriv f)) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    u α f t x = f x + (∫ r in Ioi (0 : ℝ), T α θ (deriv f) x t r).im / Real.pi := by
  have i0 := uI P hf hc x ht
  have i1 := (MM_int P ht le_rfl (by norm_num)).const_mul ((f x : ℝ) : ℂ)
  have iT := T_int P hf' hc.deriv x ht
  have i2 : IntegrableOn (fun r : ℝ => ((f x : ℝ) : ℂ) * (((r ^ ((0 : ℝ) - 1) : ℝ) : ℂ) *
      MM θ t r) + T α θ (deriv f) x t r) (Ioi 0) := i1.add iT
  have key : ∀ r ∈ Ioi (0 : ℝ), g2 α θ f x r = e (α * θ) * (((r ^ (α - 1) : ℝ) : ℂ) *
      cexp (e θ * ((t * r : ℝ) : ℂ))) * Fl f x (e (α * θ) * ((r ^ α : ℝ) : ℂ)) -
      (((f x : ℝ) : ℂ) * (((r ^ ((0 : ℝ) - 1) : ℝ) : ℂ) * MM θ t r) +
        T α θ (deriv f) x t r) := by
    intro r hr
    have h6 := Fl_ibp hf hc x (e (α * θ) * ((r ^ α : ℝ) : ℂ))
    have h7 : ((r ^ (α - 1) : ℝ) : ℂ) = ((r ^ ((0 : ℝ) - 1) : ℝ) : ℂ) * ((r ^ α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← Real.rpow_add hr]
      congr 1
      ring
    unfold g2 T MM
    rw [h7]
    linear_combination -(((r ^ ((0 : ℝ) - 1) : ℝ) : ℂ) *
      cexp (e θ * ((t * r : ℝ) : ℂ))) * h6
  have h := g2_im P hf hc hf' x
    (IntegrableOn.congr_fun (i0.sub i2) (fun r hr => (key r hr).symm) measurableSet_Ioi)
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_sub i0 i2, integral_add i1 iT,
    integral_const_mul, Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, J1 P ht] at h
  rw [u_eq P hf.continuous hc ht, sub_eq_zero.1 h, add_div,
    mul_div_cancel_right₀ _ Real.pi_pos.ne']

theorem u_lim (P : Par α θ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hf' : ContDiff ℝ 1 (deriv f)) (x : ℝ) :
    Tendsto (fun t => u α f t x) (𝓝[>] 0) (𝓝 (f x)) := by
  have h1 := (((Complex.continuous_im.tendsto _).comp
    (T_lim P hf' hc.deriv x)).div_const Real.pi).const_add (f x)
  simp only [Complex.zero_im, zero_div, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (u_split P hf hc hf' x ht).symm

end Lim

theorem final (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) :
    (∀ x : ℝ, Tendsto (fun t => u α f t x) (𝓝[>] 0) (𝓝 (f x))) ∧
      ∀ t : ℝ, 0 < t → ∀ x : ℝ,
        (∀ s ∈ Set.Ioc 0 t, DifferentiableAt ℝ (fun s => u α f s x) s) ∧
        DifferentiableAt ℝ (fun y => u α f t y) x ∧
        IntegrableOn (fun s => deriv (fun s => u α f s x) s / (t - s) ^ α) (Set.Ioo 0 t) ∧
        caputo α (fun s => u α f s x) t + deriv (fun y => u α f t y) x = 0 := by
  obtain ⟨θ, P⟩ := par_exists h0 h1
  have f1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  have f2 : ContDiff ℝ 1 (deriv f) :=
    (ContDiff.iterate_deriv 1 hf).of_le (by exact_mod_cast le_top)
  refine ⟨u_lim P f1 hc f2, fun t ht x => ?_⟩
  have ht' : ∀ s ∈ Ioc 0 t, HasDerivAt (fun s => u α f s x) (-V α θ (deriv f) x s) s :=
    fun s hs => u_t P f1 hc f2 hs.1 x
  have hx := u_x P f1 hc ht x
  obtain ⟨i1, e1⟩ := caputo_V P f2 hc.deriv x ht
  have h2 : ∀ s ∈ Ioc 0 t, deriv (fun s => u α f s x) s / (t - s) ^ α =
      -(V α θ (deriv f) x s / (t - s) ^ α) := fun s hs => by
    rw [(ht' s hs).deriv, neg_div]
  refine ⟨fun s hs => (ht' s hs).differentiableAt, hx.differentiableAt,
    (IntegrableOn.congr_fun i1.neg (fun s hs => (h2 s hs).symm) measurableSet_Ioc).mono_set
      Ioo_subset_Ioc_self, ?_⟩
  have hG := (Real.Gamma_pos_of_pos (sub_pos.2 h1)).ne'
  rw [hx.deriv]
  unfold caputo
  rw [intervalIntegral.integral_of_le ht.le, setIntegral_congr_fun measurableSet_Ioc h2,
    integral_neg, e1]
  field_simp
  ring

end OMA.Wright

theorem OMA.solution : type_of% @OMA.S_mo_239092.main := OMA.Wright.final
