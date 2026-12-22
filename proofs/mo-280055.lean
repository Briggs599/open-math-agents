import OMAStatements.S_mo_280055
import Mathlib

namespace OMA.D264_280055

open MeasureTheory Set Filter Real
open scoped ENNReal

theorem cont_h {p q : ℝ} : ContinuousOn (fun s : ℝ => Real.exp (-(p * s - q / s) ^ 2)) (Ioi 0) := by
  have h1 : ContinuousOn (fun s : ℝ => q / s) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt hx)
  have h2 : ContinuousOn (fun s : ℝ => p * s - q / s) (Ioi 0) :=
    ((continuous_const.mul continuous_id).continuousOn).sub h1
  exact Real.continuous_exp.comp_continuousOn (h2.pow 2).neg

theorem glasser_core {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(p * s - q / s) ^ 2) = √π / (2 * p) := by
  have hmeas : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  -- the map `s ↦ p s - q / s`
  have hf' : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s => p * s - q / s) (p + q / x ^ 2)
      (Ioi 0) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h1 := ((hasDerivAt_id x).const_mul p).sub ((hasDerivAt_inv hx0).const_mul q)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
      |>.hasDerivWithinAt
    · show p * s - q / s = p * id s - q * s⁻¹
      simp [div_eq_mul_inv]
    · ring
  have hinj : InjOn (fun s => p * s - q / s) (Ioi 0) := by
    intro x hx y hy hxy
    have hxy' : p * x - q / x = p * y - q / y := hxy
    have hx0 : (0 : ℝ) < x := hx
    have hy0 : (0 : ℝ) < y := hy
    by_contra hne
    have key : ∀ a b : ℝ, 0 < a → 0 < b → a < b → p * a - q / a < p * b - q / b := by
      intro a b ha hb hab
      have e : q / a - q / b = q * (b - a) / (a * b) := by
        rw [div_sub_div _ _ ha.ne' hb.ne']
        ring
      have h3 : 0 < q * (b - a) / (a * b) := div_pos (mul_pos hq (by linarith)) (mul_pos ha hb)
      nlinarith
    rcases lt_or_gt_of_ne hne with h | h
    · have := key x y hx0 hy0 h
      linarith
    · have := key y x hy0 hx0 h
      linarith
  have himage : (fun s => p * s - q / s) '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun u => ?_
    set r := √(u ^ 2 + 4 * p * q) with hrdef
    have hr : r ^ 2 = u ^ 2 + 4 * p * q := Real.sq_sqrt (by positivity)
    have hur : 0 < u + r := by
      have h1 : |u| < r := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hp hq])
      linarith [neg_abs_le u]
    set k := (2 * p)⁻¹ with hkdef
    have hk : 2 * p * k = 1 := mul_inv_cancel₀ (by positivity)
    have hk0 : 0 < k := inv_pos.2 (by positivity : (0 : ℝ) < 2 * p)
    refine ⟨(u + r) * k, mul_pos hur hk0, ?_⟩
    have hs0 : (u + r) * k ≠ 0 := (mul_pos hur hk0).ne'
    have e : p * ((u + r) * k) ^ 2 - u * ((u + r) * k) - q = 0 := by
      linear_combination (p * k ^ 2) * hr + (k * u ^ 2 + k * u * r + q * (1 + 2 * p * k)) * hk
    have e2 : q / ((u + r) * k) = p * ((u + r) * k) - u := by
      rw [div_eq_iff hs0]
      linear_combination (-1 : ℝ) * e
    show p * ((u + r) * k) - q / ((u + r) * k) = u
    rw [e2]
    ring
  have hgi : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (one_pos : (0 : ℝ) < 1)
  have hG : ∫ u : ℝ, Real.exp (-u ^ 2) = √π := by
    simpa using integral_gaussian (1 : ℝ)
  have key1 : ∫ u in (fun s => p * s - q / s) '' Ioi 0, Real.exp (-u ^ 2) =
      ∫ x in Ioi (0 : ℝ), |p + q / x ^ 2| • Real.exp (-(p * x - q / x) ^ 2) :=
    integral_image_eq_integral_abs_deriv_smul hmeas hf' hinj (fun u => Real.exp (-u ^ 2))
  have hint1 : IntegrableOn (fun x => |p + q / x ^ 2| • Real.exp (-(p * x - q / x) ^ 2))
      (Ioi 0) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul hmeas hf' hinj
      (fun u => Real.exp (-u ^ 2))).1 (by rw [himage]; exact hgi.integrableOn)
  have habs : EqOn (fun x => |p + q / x ^ 2| • Real.exp (-(p * x - q / x) ^ 2))
      (fun x => (p + q / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2)) (Ioi 0) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have : 0 < p + q / x ^ 2 := by
      have : 0 < q / x ^ 2 := div_pos hq (pow_pos hx0 2)
      linarith
    show |p + q / x ^ 2| • Real.exp (-(p * x - q / x) ^ 2) =
      (p + q / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2)
    rw [smul_eq_mul, abs_of_pos this]
  have K1 : √π = ∫ x in Ioi (0 : ℝ), (p + q / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2) := by
    calc √π = ∫ u : ℝ, Real.exp (-u ^ 2) := hG.symm
      _ = ∫ u in (fun s => p * s - q / s) '' Ioi 0, Real.exp (-u ^ 2) := by
          rw [himage, Measure.restrict_univ]
      _ = _ := key1
      _ = _ := setIntegral_congr_fun hmeas habs
  have hw : IntegrableOn (fun x => (p + q / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2)) (Ioi 0) :=
    hint1.congr_fun habs hmeas
  have hh : IntegrableOn (fun x => Real.exp (-(p * x - q / x) ^ 2)) (Ioi 0) := by
    refine Integrable.mono' (hw.div_const p) (cont_h.aestronglyMeasurable hmeas) ?_
    rw [ae_restrict_iff' hmeas]
    refine Filter.Eventually.of_forall fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    have hpos := Real.exp_pos (-(p * x - q / x) ^ 2)
    have hq2 : 0 ≤ q / x ^ 2 := (div_pos hq (pow_pos hx0 2)).le
    show ‖Real.exp (-(p * x - q / x) ^ 2)‖ ≤
      (p + q / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2) / p
    rw [Real.norm_eq_abs, abs_of_pos hpos, le_div_iff₀ hp]
    nlinarith
  have hh2 : IntegrableOn (fun x => q / x ^ 2 * Real.exp (-(p * x - q / x) ^ 2)) (Ioi 0) := by
    refine (hw.sub (hh.const_mul p)).congr_fun (fun x _ => ?_) hmeas
    show (p + q / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2) -
      p * Real.exp (-(p * x - q / x) ^ 2) = q / x ^ 2 * Real.exp (-(p * x - q / x) ^ 2)
    ring
  -- inversion `x ↦ q / (p x)`
  have hφ' : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s => q / (p * s)) (-(q / (p * x ^ 2)))
      (Ioi 0) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h1 := (hasDerivAt_inv hx0).const_mul (q / p)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
      |>.hasDerivWithinAt
    · show q / (p * s) = q / p * s⁻¹
      rw [div_mul_eq_div_div, div_eq_mul_inv (q / p)]
    · ring
  have hφinj : InjOn (fun s => q / (p * s)) (Ioi 0) := by
    intro x hx y hy hxy
    have hxy' : q / (p * x) = q / (p * y) := hxy
    have hx0 : (0 : ℝ) < x := hx
    have hy0 : (0 : ℝ) < y := hy
    rw [div_eq_div_iff (by positivity) (by positivity)] at hxy'
    have h3 : q * p * (y - x) = 0 := by linear_combination hxy'
    have hqp : q * p ≠ 0 := by positivity
    have := (mul_eq_zero.1 h3).resolve_left hqp
    linarith
  have hφimage : (fun s => q / (p * s)) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx0 : (0 : ℝ) < x := hx
      show 0 < q / (p * x)
      positivity
    · intro ht
      have ht0 : (0 : ℝ) < t := ht
      refine ⟨q / (p * t), by show 0 < q / (p * t); positivity, ?_⟩
      show q / (p * (q / (p * t))) = t
      have hp0 := hp.ne'
      have hq0 := hq.ne'
      have ht1 := ht0.ne'
      field_simp
  have key2 : ∫ t in (fun s => q / (p * s)) '' Ioi 0, Real.exp (-(p * t - q / t) ^ 2) =
      ∫ x in Ioi (0 : ℝ), |-(q / (p * x ^ 2))| •
        Real.exp (-(p * (q / (p * x)) - q / (q / (p * x))) ^ 2) :=
    integral_image_eq_integral_abs_deriv_smul hmeas hφ' hφinj
      (fun t => Real.exp (-(p * t - q / t) ^ 2))
  have hinv : EqOn (fun x => |-(q / (p * x ^ 2))| •
        Real.exp (-(p * (q / (p * x)) - q / (q / (p * x))) ^ 2))
      (fun x => q / (p * x ^ 2) * Real.exp (-(p * x - q / x) ^ 2)) (Ioi 0) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hp0 := hp.ne'
    have hq0 := hq.ne'
    have hx1 := hx0.ne'
    have e1 : |-(q / (p * x ^ 2))| = q / (p * x ^ 2) := by
      rw [abs_neg, abs_of_pos (by positivity)]
    have e2 : p * (q / (p * x)) - q / (q / (p * x)) = -(p * x - q / x) := by
      field_simp
      ring
    show |-(q / (p * x ^ 2))| • Real.exp (-(p * (q / (p * x)) - q / (q / (p * x))) ^ 2) =
      q / (p * x ^ 2) * Real.exp (-(p * x - q / x) ^ 2)
    rw [smul_eq_mul, e1, e2, neg_sq]
  have K2 : ∫ s in Ioi (0 : ℝ), Real.exp (-(p * s - q / s) ^ 2) =
      ∫ x in Ioi (0 : ℝ), q / (p * x ^ 2) * Real.exp (-(p * x - q / x) ^ 2) := by
    calc ∫ s in Ioi (0 : ℝ), Real.exp (-(p * s - q / s) ^ 2)
        = ∫ t in (fun s => q / (p * s)) '' Ioi 0, Real.exp (-(p * t - q / t) ^ 2) := by
          rw [hφimage]
      _ = _ := key2
      _ = _ := setIntegral_congr_fun hmeas hinv
  have hsplit : ∫ x in Ioi (0 : ℝ), (p + q / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2) =
      p * (∫ s in Ioi (0 : ℝ), Real.exp (-(p * s - q / s) ^ 2)) +
        ∫ x in Ioi (0 : ℝ), q / x ^ 2 * Real.exp (-(p * x - q / x) ^ 2) := by
    rw [← integral_const_mul, ← integral_add (hh.const_mul p) hh2]
    refine setIntegral_congr_fun hmeas (fun x _ => ?_)
    show (p + q / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2) =
      p * Real.exp (-(p * x - q / x) ^ 2) + q / x ^ 2 * Real.exp (-(p * x - q / x) ^ 2)
    ring
  have hsec : ∫ x in Ioi (0 : ℝ), q / x ^ 2 * Real.exp (-(p * x - q / x) ^ 2) =
      p * ∫ x in Ioi (0 : ℝ), q / (p * x ^ 2) * Real.exp (-(p * x - q / x) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hmeas (fun x hx => ?_)
    show q / x ^ 2 * Real.exp (-(p * x - q / x) ^ 2) =
      p * (q / (p * x ^ 2) * Real.exp (-(p * x - q / x) ^ 2))
    rw [← mul_assoc, mul_div_assoc', mul_div_mul_left q (x ^ 2) hp.ne']
  rw [← K2] at hsec
  rw [eq_div_iff (by positivity)]
  linarith [K1, hsplit, hsec]

theorem glasser {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-α * s ^ 2 - β / s ^ 2) =
      √π / (2 * √α) * Real.exp (-2 * √(α * β)) := by
  rcases hβ.lt_or_eq with hβ | hβ
  · have hp : 0 < √α := Real.sqrt_pos.2 hα
    have hq : 0 < √β := Real.sqrt_pos.2 hβ
    have e : EqOn (fun s : ℝ => Real.exp (-α * s ^ 2 - β / s ^ 2))
        (fun s => Real.exp (-2 * √(α * β)) * Real.exp (-(√α * s - √β / s) ^ 2)) (Ioi 0) := by
      intro s hs
      have hs0 : (0 : ℝ) < s := hs
      simp only
      rw [← Real.exp_add]
      congr 1
      have ha2 : √α ^ 2 = α := Real.sq_sqrt hα.le
      have hb2 : √β ^ 2 = β := Real.sq_sqrt hβ.le
      have hs' : s ≠ 0 := hs0.ne'
      have hmid : 2 * (√α * s) * (√β / s) = 2 * (√α * √β) := by
        rw [mul_assoc, mul_assoc, mul_div_assoc', mul_comm s (√β), ← mul_div_assoc',
          div_self hs', mul_one]
      rw [Real.sqrt_mul hα.le, sub_sq, mul_pow, div_pow, ha2, hb2, hmid]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, glasser_core hp hq]
    ring
  · subst hβ
    have e : EqOn (fun s : ℝ => Real.exp (-α * s ^ 2 - 0 / s ^ 2))
        (fun s => Real.exp (-α * s ^ 2)) (Ioi 0) := by
      intro s _
      simp
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_gaussian_Ioi, mul_zero,
      Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one, Real.sqrt_div' π hα.le]
    ring

end OMA.D264_280055

namespace OMA.D264_280055

open MeasureTheory Set Filter Real
open scoped ENNReal

theorem summ_int_exp {c : ℝ} (hc : 0 < c) : Summable (fun k : ℤ => Real.exp (-c * |(k : ℝ)|)) := by
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.2 (by linarith))
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hg.congr (fun n => ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [Int.cast_natCast, Nat.abs_cast]
    ring
  · refine hg.congr (fun n => ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    ring

theorem summ_int_gauss {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_) (summ_int_exp hc)
  apply Real.exp_le_exp.2
  have h : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
    rcases eq_or_ne k 0 with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs h
      nlinarith [sq_abs (k : ℝ), mul_le_mul_of_nonneg_left h1 (abs_nonneg (k : ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left h hc.le]

theorem summ_norm {f : ℤ → ℝ} (hf : Summable f) (h0 : ∀ k, 0 ≤ f k) :
    Summable (fun k => ‖f k‖) :=
  hf.congr (fun k => (Real.norm_of_nonneg (h0 k)).symm)

theorem theta {s : ℝ} (hs : 0 < s) :
    ∑' k : ℤ, Real.exp (-(s ^ 2) * (k : ℝ) ^ 2) =
      √π / s * ∑' m : ℤ, Real.exp (-(π ^ 2 / s ^ 2) * (m : ℝ) ^ 2) := by
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  have hs' : s ≠ 0 := hs.ne'
  have hA : 0 < s ^ 2 / π := by positivity
  have h := Real.tsum_exp_neg_mul_int_sq hA
  have e1 : ∀ n : ℤ, -π * (s ^ 2 / π) * (n : ℝ) ^ 2 = -(s ^ 2) * (n : ℝ) ^ 2 := fun n => by
    first | (field_simp; done) | (field_simp; ring)
  have e2 : ∀ n : ℤ, -π / (s ^ 2 / π) * (n : ℝ) ^ 2 = -(π ^ 2 / s ^ 2) * (n : ℝ) ^ 2 :=
    fun n => by first | (field_simp; done) | (field_simp; ring)
  have e3 : (1 : ℝ) / (s ^ 2 / π) ^ (1 / 2 : ℝ) = √π / s := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ Real.pi_pos.le, Real.sqrt_sq hs.le, one_div_div]
  simp_rw [e1, e2] at h
  rw [e3] at h
  exact h

theorem lattice_theta {a s : ℝ} (hs : 0 < s) :
    ∑' n : ℤ × ℤ, Real.exp (-(a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) * s ^ 2) =
      Real.exp (-a ^ 2 * s ^ 2) * (π / s ^ 2) *
        ∑' m : ℤ × ℤ, Real.exp (-(π ^ 2 / s ^ 2) * (m.1 : ℝ) ^ 2) *
          Real.exp (-(π ^ 2 / s ^ 2) * (m.2 : ℝ) ^ 2) := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hc : 0 < π ^ 2 / s ^ 2 := by positivity
  have hG := summ_norm (summ_int_gauss hs2) (fun k => (Real.exp_pos _).le)
  have hH := summ_norm (summ_int_gauss hc) (fun k => (Real.exp_pos _).le)
  have e : ∀ n : ℤ × ℤ, Real.exp (-(a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) * s ^ 2) =
      Real.exp (-a ^ 2 * s ^ 2) * (Real.exp (-(s ^ 2) * (n.1 : ℝ) ^ 2) *
        Real.exp (-(s ^ 2) * (n.2 : ℝ) ^ 2)) := fun n => by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [e]
  rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hG hG, theta hs,
    ← tsum_mul_tsum_of_summable_norm hH hH]
  have hpi : (√π / s) * (√π / s) = π / s ^ 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt Real.pi_pos.le, sq]
  calc Real.exp (-a ^ 2 * s ^ 2) *
        ((√π / s * ∑' m : ℤ, Real.exp (-(π ^ 2 / s ^ 2) * (m : ℝ) ^ 2)) *
          (√π / s * ∑' m : ℤ, Real.exp (-(π ^ 2 / s ^ 2) * (m : ℝ) ^ 2)))
      = Real.exp (-a ^ 2 * s ^ 2) * ((√π / s) * (√π / s)) *
          ((∑' m : ℤ, Real.exp (-(π ^ 2 / s ^ 2) * (m : ℝ) ^ 2)) *
            (∑' m : ℤ, Real.exp (-(π ^ 2 / s ^ 2) * (m : ℝ) ^ 2))) := by ring
    _ = _ := by rw [hpi]

theorem moment {c : ℝ} (hc : 0 < c) :
    ∫ s in Ioi (0 : ℝ), s ^ 2 * Real.exp (-c * s ^ 2) = √π / 4 * (c ^ (3 / 2 : ℝ))⁻¹ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := c) two_pos
    (by norm_num) hc
  simp only [Real.rpow_two] at h
  rw [h]
  have hg : Real.Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [hg, show (-(2 + 1) / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg hc.le]
  ring

theorem integrable_moment {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => s ^ 2 * Real.exp (-c * s ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hc (s := 2) (by norm_num)
  simpa only [Real.rpow_two] using h

theorem lsum_ofReal {f : ℤ × ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n)
    (h : ∑' n, ENNReal.ofReal (f n) ≠ ⊤) : Summable f := by
  have h1 : Summable (fun n => (f n).toNNReal) := ENNReal.tsum_coe_ne_top_iff_summable.1 h
  have h2 := NNReal.summable_coe.2 h1
  exact h2.congr (fun n => Real.coe_toNNReal _ (h0 n))

theorem summable_rhs {a : ℝ} (ha : 0 < a) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-(2 * π * a * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))) := by
  have hc : 0 < π * a := mul_pos Real.pi_pos ha
  have h1 := summ_norm (summ_int_exp hc) (fun k => (Real.exp_pos _).le)
  have hprod := summable_mul_of_summable_norm h1 h1
  refine Summable.of_nonneg_of_le (fun p => (Real.exp_pos _).le) (fun p => ?_) hprod
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hsq : (|(p.1 : ℝ)| + |(p.2 : ℝ)|) / 2 ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (|(p.1 : ℝ)| + |(p.2 : ℝ)|) / 2)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_abs (p.1 : ℝ), sq_abs (p.2 : ℝ), abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ),
      sq_nonneg (|(p.1 : ℝ)| - |(p.2 : ℝ)|)]
  nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]

theorem key_identity {a : ℝ} (ha : 0 < a) :
    ∑' n : ℤ × ℤ, ENNReal.ofReal (((a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹) =
      ∑' m : ℤ × ℤ, ENNReal.ofReal (2 * π / a *
        Real.exp (-(2 * π * a * Real.sqrt ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)))) := by
  have hsπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hsπ' : √π ≠ 0 := hsπ.ne'
  have hpi : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hmeas : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  -- step 1: each lattice term as an integral
  have step1 : ∀ n : ℤ × ℤ,
      ENNReal.ofReal (((a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (4 / √π *
          (s ^ 2 * Real.exp (-(a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) * s ^ 2))) := by
    intro n
    have hc : 0 < a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2 := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_moment hc).const_mul _)]
    · rw [integral_const_mul, moment hc]
      congr 1
      first | (field_simp; done) | (field_simp; ring)
    · rw [Filter.EventuallyLE, ae_restrict_iff' hmeas]
      exact Filter.Eventually.of_forall fun s _ => by
        show (0 : ℝ) ≤ 4 / √π * (s ^ 2 * Real.exp (-(a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) * s ^ 2))
        positivity
  -- step 3: pointwise resummation
  have step3 : ∀ s ∈ Ioi (0 : ℝ),
      ∑' n : ℤ × ℤ, ENNReal.ofReal (4 / √π *
          (s ^ 2 * Real.exp (-(a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) * s ^ 2))) =
        ∑' m : ℤ × ℤ, ENNReal.ofReal (4 * √π *
          Real.exp (-a ^ 2 * s ^ 2 - π ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) / s ^ 2)) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    have hs2 : 0 < s ^ 2 := by positivity
    have hc : 0 < π ^ 2 / s ^ 2 := by positivity
    have hG := summ_norm (summ_int_gauss hs2) (fun k => (Real.exp_pos _).le)
    have hH := summ_norm (summ_int_gauss hc) (fun k => (Real.exp_pos _).le)
    have hsumN : Summable (fun n : ℤ × ℤ =>
        Real.exp (-(a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) * s ^ 2)) := by
      refine ((summable_mul_of_summable_norm hG hG).mul_left (Real.exp (-a ^ 2 * s ^ 2))).congr
        (fun n => ?_)
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hsumM : Summable (fun m : ℤ × ℤ =>
        Real.exp (-(π ^ 2 / s ^ 2) * (m.1 : ℝ) ^ 2) * Real.exp (-(π ^ 2 / s ^ 2) * (m.2 : ℝ) ^ 2)) :=
      summable_mul_of_summable_norm hH hH
    have hsumM' : Summable (fun m : ℤ × ℤ => 4 * √π *
        Real.exp (-a ^ 2 * s ^ 2 - π ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) / s ^ 2)) := by
      refine (hsumM.mul_left (4 * √π * Real.exp (-a ^ 2 * s ^ 2))).congr (fun m => ?_)
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((hsumN.mul_left (s ^ 2)).mul_left (4 / √π))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsumM']
    · congr 1
      rw [tsum_mul_left, tsum_mul_left, lattice_theta hs0]
      have hpi4 : 4 / √π * s ^ 2 * (π / s ^ 2) = 4 * √π := by
        have hs' : s ≠ 0 := hs0.ne'
        have e : π / √π = √π := by rw [div_eq_iff hsπ', hpi]
        calc 4 / √π * s ^ 2 * (π / s ^ 2) = 4 * (π / √π) * (s ^ 2 / s ^ 2) := by ring
          _ = 4 * √π := by rw [e, div_self (pow_ne_zero 2 hs'), mul_one]
      calc 4 / √π * (s ^ 2 * (Real.exp (-a ^ 2 * s ^ 2) * (π / s ^ 2) *
            ∑' m : ℤ × ℤ, Real.exp (-(π ^ 2 / s ^ 2) * (m.1 : ℝ) ^ 2) *
              Real.exp (-(π ^ 2 / s ^ 2) * (m.2 : ℝ) ^ 2)))
          = (4 / √π * s ^ 2 * (π / s ^ 2)) * Real.exp (-a ^ 2 * s ^ 2) *
            ∑' m : ℤ × ℤ, Real.exp (-(π ^ 2 / s ^ 2) * (m.1 : ℝ) ^ 2) *
              Real.exp (-(π ^ 2 / s ^ 2) * (m.2 : ℝ) ^ 2) := by ring
        _ = ∑' m : ℤ × ℤ, 4 * √π * Real.exp (-a ^ 2 * s ^ 2) *
              (Real.exp (-(π ^ 2 / s ^ 2) * (m.1 : ℝ) ^ 2) *
                Real.exp (-(π ^ 2 / s ^ 2) * (m.2 : ℝ) ^ 2)) := by
            rw [hpi4, tsum_mul_left]
        _ = _ := by
            congr 1
            funext m
            rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
            congr 2
            ring
  -- step 5: each dual term
  have step5 : ∀ m : ℤ × ℤ,
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (4 * √π *
          Real.exp (-a ^ 2 * s ^ 2 - π ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) / s ^ 2)) =
        ENNReal.ofReal (2 * π / a *
          Real.exp (-(2 * π * a * Real.sqrt ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)))) := by
    intro m
    have ha2 : 0 < a ^ 2 := by positivity
    have hβ : 0 ≤ π ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) := by positivity
    have hint : IntegrableOn (fun s : ℝ =>
        Real.exp (-a ^ 2 * s ^ 2 - π ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) / s ^ 2)) (Ioi 0) := by
      refine Integrable.mono' (integrable_exp_neg_mul_sq ha2).integrableOn ?_ ?_
      · exact (by first | fun_prop | measurability : Measurable fun s : ℝ =>
          Real.exp (-a ^ 2 * s ^ 2 - π ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) / s ^ 2)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun s => ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.2
        have : 0 ≤ π ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) / s ^ 2 := by positivity
        linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
    · rw [integral_const_mul, glasser ha2 hβ]
      congr 1
      have hsq : √(a ^ 2 * (π ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2))) =
          a * π * Real.sqrt ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) := by
        rw [← mul_assoc, Real.sqrt_mul (by positivity), ← mul_pow,
          Real.sqrt_sq (by positivity)]
      rw [hsq, Real.sqrt_sq ha.le]
      have e3 : -2 * (a * π * Real.sqrt ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)) =
          -(2 * π * a * Real.sqrt ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)) := by ring
      rw [e3]
      calc 4 * √π * (√π / (2 * a) *
            Real.exp (-(2 * π * a * Real.sqrt ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2))))
          = 4 * (√π * √π) / (2 * a) *
            Real.exp (-(2 * π * a * Real.sqrt ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2))) := by ring
        _ = _ := by rw [hpi]; ring
    · rw [Filter.EventuallyLE, ae_restrict_iff' hmeas]
      exact Filter.Eventually.of_forall fun s _ => by
        show (0 : ℝ) ≤ 4 * √π *
          Real.exp (-a ^ 2 * s ^ 2 - π ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) / s ^ 2)
        positivity
  -- assemble
  calc ∑' n : ℤ × ℤ, ENNReal.ofReal (((a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹)
      = ∑' n : ℤ × ℤ, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (4 / √π *
          (s ^ 2 * Real.exp (-(a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) * s ^ 2))) :=
        tsum_congr step1
    _ = ∫⁻ s in Ioi (0 : ℝ), ∑' n : ℤ × ℤ, ENNReal.ofReal (4 / √π *
          (s ^ 2 * Real.exp (-(a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) * s ^ 2))) := by
        rw [lintegral_tsum]
        intro n
        exact (by first | fun_prop | measurability : Measurable fun s : ℝ => ENNReal.ofReal (4 / √π *
          (s ^ 2 * Real.exp (-(a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) * s ^ 2)))).aemeasurable
    _ = ∫⁻ s in Ioi (0 : ℝ), ∑' m : ℤ × ℤ, ENNReal.ofReal (4 * √π *
          Real.exp (-a ^ 2 * s ^ 2 - π ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) / s ^ 2)) :=
        setLIntegral_congr_fun hmeas step3
    _ = ∑' m : ℤ × ℤ, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (4 * √π *
          Real.exp (-a ^ 2 * s ^ 2 - π ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) / s ^ 2)) := by
        rw [lintegral_tsum]
        intro m
        exact (by first | fun_prop | measurability : Measurable fun s : ℝ => ENNReal.ofReal (4 * √π *
          Real.exp (-a ^ 2 * s ^ 2 - π ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) / s ^ 2))).aemeasurable
    _ = _ := tsum_congr step5

theorem solution_main : ∀ a : ℝ, 0 < a →
    Summable (fun p : ℤ × ℤ => ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹) ∧
    Summable (fun p : ℤ × ℤ => Real.exp (-(2 * Real.pi * a * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))) ∧
    ∑' p : ℤ × ℤ, ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹ =
      (2 * Real.pi / a) *
        ∑' p : ℤ × ℤ, Real.exp (-(2 * Real.pi * a * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
  intro a ha
  have hR := summable_rhs ha
  have hR' := hR.mul_left (2 * π / a)
  have hx0 : ∀ n : ℤ × ℤ, 0 ≤ ((a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹ :=
    fun n => by positivity
  have hy0 : ∀ m : ℤ × ℤ, 0 ≤ 2 * π / a *
      Real.exp (-(2 * π * a * Real.sqrt ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2))) :=
    fun m => by positivity
  have hK := key_identity ha
  rw [← ENNReal.ofReal_tsum_of_nonneg hy0 hR'] at hK
  have hL : Summable (fun n : ℤ × ℤ => ((a ^ 2 + (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹) :=
    lsum_ofReal hx0 (by rw [hK]; exact ENNReal.ofReal_ne_top)
  refine ⟨hL, hR, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hx0 hL, ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg hx0) (tsum_nonneg hy0)] at hK
  rw [hK, tsum_mul_left]

end OMA.D264_280055

theorem OMA.solution : type_of% @OMA.S_mo_280055.main := OMA.D264_280055.solution_main
