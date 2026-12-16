import OMAStatements.S_mo_434791
import Mathlib

/-!
# Proof of mo-434791

Let `g x = w x * exp (2 π x)`; it is smooth with compact support, hence a Schwartz function, and
Fourier inversion gives `w (n / B) = exp (-2 π n / B) * ∫ ĝ ξ e (ξ n / B) dξ`. Inserting this into
the smoothed sum and exchanging sum and integral (absolute convergence of the `q`-expansion
inside the disc) gives

  `∑ c n e (-a n / q) w (n / B) = ∫ ĝ ξ f (-a / q + ξ / B + i / B) dξ`.

The cusp form bound `‖f τ‖ ≤ C (Im τ) ^ (-1 / 2)` at height `1 / B` then bounds the sum by
`C * ‖ĝ‖₁ * √B`, uniformly in `a / q`.
-/

namespace OMA.mo_434791_proof

open Complex MeasureTheory Filter Topology
open scoped Real ContDiff FourierTransform

noncomputable section

/-- The smooth compactly supported function `w x * exp (2 π x)`. -/
def gfun (w : ℝ → ℂ) (x : ℝ) : ℂ := w x * ((Real.exp (2 * π * x) : ℝ) : ℂ)

/-- The point `-a / q + v / B + i / B` of the upper half-plane. -/
def zz (a : ℤ) (q : ℕ) (B v : ℝ) : ℂ :=
  (((-(a : ℝ) / (q : ℝ) + v / B : ℝ)) : ℂ) + ((1 / B : ℝ) : ℂ) * Complex.I

lemma norm_e (z : ℂ) : ‖OMA.S_mo_434791.e z‖ = Real.exp (-2 * π * z.im) := by
  rw [OMA.S_mo_434791.e, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

lemma zz_im (a : ℤ) (q : ℕ) (B v : ℝ) : (zz a q B v).im = 1 / B := by
  simp only [zz, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma zz_im_pos (a : ℤ) (q : ℕ) {B : ℝ} (hB : 0 < B) (v : ℝ) : 0 < (zz a q B v).im := by
  rw [zz_im]
  positivity

lemma im_mul_zz (a : ℤ) (q : ℕ) (B v : ℝ) (n : ℕ) :
    (((n : ℂ) + 1) * zz a q B v).im = ((n : ℝ) + 1) / B := by
  simp only [zz, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re,
    Complex.natCast_im, Complex.one_re, Complex.one_im]
  ring

lemma e_split (a : ℤ) (q : ℕ) (B v : ℝ) (n : ℕ) :
    OMA.S_mo_434791.e (((n : ℂ) + 1) * zz a q B v) =
      OMA.S_mo_434791.e (- (a : ℂ) / (q : ℂ) * ((n : ℂ) + 1)) *
        ((Real.exp (-2 * π * (((n : ℝ) + 1) / B)) : ℝ) : ℂ) *
        Complex.exp (((-2 * π * v * -(((n : ℝ) + 1) / B) : ℝ) : ℂ) * Complex.I) := by
  simp only [OMA.S_mo_434791.e, zz]
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * (π : ℂ) * ((n : ℂ) + 1) / (B : ℂ)) * Complex.I_sq

lemma norm_F (g : ℝ → ℂ) (c : ℕ → ℂ) (a : ℤ) (q : ℕ) (B v : ℝ) (n : ℕ) :
    ‖g v * (c (n + 1) * OMA.S_mo_434791.e (((n : ℂ) + 1) * zz a q B v))‖ =
      ‖g v‖ * (‖c (n + 1)‖ * Real.exp (-2 * π * (((n : ℝ) + 1) / B))) := by
  rw [norm_mul, norm_mul, norm_e, im_mul_zz]

lemma cont_term (c : ℕ → ℂ) (a : ℤ) (q : ℕ) (B : ℝ) (n : ℕ) :
    Continuous (fun v : ℝ => c (n + 1) * OMA.S_mo_434791.e (((n : ℂ) + 1) * zz a q B v)) := by
  simp only [OMA.S_mo_434791.e, zz]
  first
  | fun_prop
  | continuity

lemma gfun_smooth {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (gfun w) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (2 * π * x)) := by
    first
    | fun_prop
    | exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => ((Real.exp (2 * π * x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h1
  show ContDiff ℝ ∞ (fun x : ℝ => w x * ((Real.exp (2 * π * x) : ℝ) : ℂ))
  exact hw.mul h2

lemma gfun_supp {w : ℝ → ℂ} (hws : HasCompactSupport w) : HasCompactSupport (gfun w) := by
  refine hws.mono ?_
  intro x hx
  rw [Function.mem_support] at hx ⊢
  intro h0
  apply hx
  simp only [gfun, h0, zero_mul]

/-- Absolute convergence of the `q`-expansion strictly inside the disc. -/
lemma summable_coeff {f : UpperHalfPlane → ℂ} {c : ℕ → ℂ}
    (hc : ∀ z : UpperHalfPlane, HasSum (fun n : ℕ =>
      c (n + 1) * OMA.S_mo_434791.e (((n : ℂ) + 1) * (z : ℂ))) (f z))
    {B : ℝ} (hB : 0 < B) :
    Summable (fun n : ℕ => ‖c (n + 1)‖ * Real.exp (-2 * π * (((n : ℝ) + 1) / B))) := by
  have hpos : 0 < 1 / (2 * B) := by positivity
  have h0 : 0 < (((1 / (2 * B) : ℝ) : ℂ) * Complex.I).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    linarith
  set τ0 : UpperHalfPlane := UpperHalfPlane.mk _ h0 with hτ0
  have hs := (hc τ0).summable
  have ht0 := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at ht0
  have hev := ht0.eventually (ge_mem_nhds zero_lt_one)
  have hg : Summable (fun n : ℕ => Real.exp (-π * (((n : ℝ) + 1) / B))) := by
    have hneg : -π / B < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hB
    have h1 := (Real.summable_exp_nat_mul_iff.mpr hneg).mul_left (Real.exp (-π / B))
    refine h1.congr (fun n => ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [hev] with n hn
  rw [norm_mul, norm_e] at hn
  have him : (((n : ℂ) + 1) * (τ0 : ℂ)).im = ((n : ℝ) + 1) / (2 * B) := by
    rw [hτ0, UpperHalfPlane.coe_mk]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re,
      Complex.natCast_im, Complex.one_re, Complex.one_im]
    ring
  rw [him] at hn
  have hsplit : Real.exp (-2 * π * (((n : ℝ) + 1) / B)) =
      Real.exp (-2 * π * (((n : ℝ) + 1) / (2 * B))) * Real.exp (-π * (((n : ℝ) + 1) / B)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le), hsplit,
    ← mul_assoc]
  calc ‖c (n + 1)‖ * Real.exp (-2 * π * (((n : ℝ) + 1) / (2 * B))) *
        Real.exp (-π * (((n : ℝ) + 1) / B))
      ≤ 1 * Real.exp (-π * (((n : ℝ) + 1) / B)) :=
        mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = Real.exp (-π * (((n : ℝ) + 1) / B)) := one_mul _

/-- The main estimate, for an abstract function with a convergent `q`-expansion and the
cusp form growth bound. -/
theorem key (f : UpperHalfPlane → ℂ) (c : ℕ → ℂ)
    (hc : ∀ z : UpperHalfPlane, HasSum (fun n : ℕ =>
      c (n + 1) * OMA.S_mo_434791.e (((n : ℂ) + 1) * (z : ℂ))) (f z))
    (C0 : ℝ) (hC0 : ∀ τ : UpperHalfPlane, ‖f τ‖ ≤ C0 / τ.im ^ ((((1 : ℤ) : ℝ)) / 2))
    (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w) (hws : HasCompactSupport w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℝ), 1 ≤ B → ∀ (a : ℤ) (q : ℕ), 0 < q →
      ‖∑' n : ℕ, c (n + 1) * OMA.S_mo_434791.e (- (a : ℂ) / (q : ℂ) * ((n : ℂ) + 1)) *
        w (((n : ℝ) + 1) / B)‖ ≤ C * Real.sqrt B := by
  -- the Schwartz function and Fourier inversion
  let G : SchwartzMap ℝ ℂ := (gfun_supp hws).toSchwartzMap (gfun_smooth hw)
  have hcoe : ((𝓕 G : SchwartzMap ℝ ℂ) : ℝ → ℂ) = 𝓕 (gfun w) := by
    first
    | rfl
    | exact SchwartzMap.fourier_coe G
  have hĝint : Integrable (𝓕 (gfun w)) := by
    have h0 : Integrable ((𝓕 G : SchwartzMap ℝ ℂ) : ℝ → ℂ) := (𝓕 G).integrable
    rwa [hcoe] at h0
  have hĝcont : Continuous (𝓕 (gfun w)) := by
    have h0 : Continuous ((𝓕 G : SchwartzMap ℝ ℂ) : ℝ → ℂ) := (𝓕 G).continuous
    rwa [hcoe] at h0
  have hgint : Integrable (gfun w) :=
    (gfun_smooth hw).continuous.integrable_of_hasCompactSupport (gfun_supp hws)
  have hinv0 : 𝓕⁻ (𝓕 (gfun w)) = gfun w :=
    Continuous.fourierInv_fourier_eq (gfun_smooth hw).continuous hgint hĝint
  have hinv : ∀ x : ℝ, ∫ v : ℝ, Complex.exp (((-2 * π * v * -x : ℝ) : ℂ) * Complex.I) •
      𝓕 (gfun w) v = gfun w x := by
    intro x
    have hx := congrFun hinv0 x
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hx
    exact hx
  refine ⟨(∫ v : ℝ, ‖𝓕 (gfun w) v‖) * max C0 0,
    mul_nonneg (integral_nonneg (fun v => norm_nonneg _)) (le_max_right _ _), ?_⟩
  intro B hB a q _hq
  have hB0 : 0 < B := by linarith
  -- each term of the smoothed sum as an integral
  have hterm : ∀ n : ℕ, ∫ v : ℝ, 𝓕 (gfun w) v *
      (c (n + 1) * OMA.S_mo_434791.e (((n : ℂ) + 1) * zz a q B v)) =
      c (n + 1) * OMA.S_mo_434791.e (- (a : ℂ) / (q : ℂ) * ((n : ℂ) + 1)) *
        w (((n : ℝ) + 1) / B) := by
    intro n
    have h1 := hinv (((n : ℝ) + 1) / B)
    have h2 : (fun v : ℝ => 𝓕 (gfun w) v *
        (c (n + 1) * OMA.S_mo_434791.e (((n : ℂ) + 1) * zz a q B v))) =
        fun v : ℝ => (c (n + 1) * OMA.S_mo_434791.e (- (a : ℂ) / (q : ℂ) * ((n : ℂ) + 1)) *
          ((Real.exp (-2 * π * (((n : ℝ) + 1) / B)) : ℝ) : ℂ)) *
          (Complex.exp (((-2 * π * v * -(((n : ℝ) + 1) / B) : ℝ) : ℂ) * Complex.I) •
            𝓕 (gfun w) v) := by
      funext v
      rw [e_split, smul_eq_mul]
      ring
    rw [h2, integral_const_mul, h1]
    simp only [gfun]
    have hx1 : ((Real.exp (-2 * π * (((n : ℝ) + 1) / B)) : ℝ) : ℂ) *
        ((Real.exp (2 * π * (((n : ℝ) + 1) / B)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add,
        show -2 * π * (((n : ℝ) + 1) / B) + 2 * π * (((n : ℝ) + 1) / B) = 0 by ring,
        Real.exp_zero, Complex.ofReal_one]
    linear_combination (c (n + 1) * OMA.S_mo_434791.e (- (a : ℂ) / (q : ℂ) * ((n : ℂ) + 1)) *
      w (((n : ℝ) + 1) / B)) * hx1
  -- integrability and summability for exchanging sum and integral
  have hF_int : ∀ n : ℕ, Integrable (fun v : ℝ => 𝓕 (gfun w) v *
      (c (n + 1) * OMA.S_mo_434791.e (((n : ℂ) + 1) * zz a q B v))) := by
    intro n
    refine Integrable.mono'
      (hĝint.norm.mul_const (‖c (n + 1)‖ * Real.exp (-2 * π * (((n : ℝ) + 1) / B)))) ?_
      (Filter.Eventually.of_forall (fun v => (norm_F _ _ _ _ _ _ _).le))
    exact (hĝcont.mul (cont_term c a q B n)).aestronglyMeasurable
  have hF_sum : Summable (fun n : ℕ => ∫ v : ℝ, ‖𝓕 (gfun w) v *
      (c (n + 1) * OMA.S_mo_434791.e (((n : ℂ) + 1) * zz a q B v))‖) := by
    have hfun : (fun n : ℕ => ∫ v : ℝ, ‖𝓕 (gfun w) v *
        (c (n + 1) * OMA.S_mo_434791.e (((n : ℂ) + 1) * zz a q B v))‖) =
        fun n : ℕ => (∫ v : ℝ, ‖𝓕 (gfun w) v‖) *
          (‖c (n + 1)‖ * Real.exp (-2 * π * (((n : ℝ) + 1) / B))) := by
      funext n
      simp_rw [norm_F]
      exact integral_mul_const _ _
    rw [hfun]
    exact (summable_coeff hc hB0).mul_left _
  have hHS : ∀ v : ℝ, HasSum (fun n : ℕ => 𝓕 (gfun w) v *
      (c (n + 1) * OMA.S_mo_434791.e (((n : ℂ) + 1) * zz a q B v)))
      (𝓕 (gfun w) v * f (UpperHalfPlane.mk (zz a q B v) (zz_im_pos a q hB0 v))) := by
    intro v
    exact (hc (UpperHalfPlane.mk (zz a q B v) (zz_im_pos a q hB0 v))).mul_left _
  have hsum_eq : (∑' n : ℕ, c (n + 1) * OMA.S_mo_434791.e (- (a : ℂ) / (q : ℂ) * ((n : ℂ) + 1)) *
      w (((n : ℝ) + 1) / B)) =
      ∫ v : ℝ, 𝓕 (gfun w) v * f (UpperHalfPlane.mk (zz a q B v) (zz_im_pos a q hB0 v)) := by
    calc (∑' n : ℕ, c (n + 1) * OMA.S_mo_434791.e (- (a : ℂ) / (q : ℂ) * ((n : ℂ) + 1)) *
          w (((n : ℝ) + 1) / B))
        = ∑' n : ℕ, ∫ v : ℝ, 𝓕 (gfun w) v *
            (c (n + 1) * OMA.S_mo_434791.e (((n : ℂ) + 1) * zz a q B v)) :=
          tsum_congr (fun n => (hterm n).symm)
      _ = ∫ v : ℝ, ∑' n : ℕ, 𝓕 (gfun w) v *
            (c (n + 1) * OMA.S_mo_434791.e (((n : ℂ) + 1) * zz a q B v)) :=
          integral_tsum_of_summable_integral_norm hF_int hF_sum
      _ = ∫ v : ℝ, 𝓕 (gfun w) v *
            f (UpperHalfPlane.mk (zz a q B v) (zz_im_pos a q hB0 v)) :=
          integral_congr_ae (Filter.Eventually.of_forall (fun v => (hHS v).tsum_eq))
  -- the cusp form bound at height 1 / B
  have hfb : ∀ v : ℝ, ‖f (UpperHalfPlane.mk (zz a q B v) (zz_im_pos a q hB0 v))‖ ≤
      max C0 0 * Real.sqrt B := by
    intro v
    have h := hC0 (UpperHalfPlane.mk (zz a q B v) (zz_im_pos a q hB0 v))
    have him : (UpperHalfPlane.mk (zz a q B v) (zz_im_pos a q hB0 v)).im = 1 / B :=
      zz_im a q B v
    rw [him, Int.cast_one, Real.div_rpow zero_le_one hB0.le, Real.one_rpow,
      div_div_eq_mul_div, div_one, ← Real.sqrt_eq_rpow] at h
    calc _ ≤ C0 * Real.sqrt B := h
      _ ≤ max C0 0 * Real.sqrt B :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  rw [hsum_eq]
  calc ‖∫ v : ℝ, 𝓕 (gfun w) v * f (UpperHalfPlane.mk (zz a q B v) (zz_im_pos a q hB0 v))‖
      ≤ ∫ v : ℝ, ‖𝓕 (gfun w) v‖ * (max C0 0 * Real.sqrt B) :=
        norm_integral_le_of_norm_le (hĝint.norm.mul_const _)
          (Filter.Eventually.of_forall (fun v => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hfb v) (norm_nonneg _)))
    _ = (∫ v : ℝ, ‖𝓕 (gfun w) v‖) * max C0 0 * Real.sqrt B := by
        rw [integral_mul_const]
        ring

end

end OMA.mo_434791_proof


theorem OMA.solution : type_of% @OMA.S_mo_434791.main := by
  intro N hN χ f _hχ c hc w hw hws
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨C0, hC0⟩ := CuspFormClass.exists_bound f
  exact OMA.mo_434791_proof.key f c hc C0 hC0 w hw hws
