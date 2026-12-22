import OMAStatements.S_mo_370727
import Mathlib

namespace OMA.Wheel
open Real MeasureTheory Set
open OMA.S_mo_370727
open scoped ContDiff

/-! ### The region under a parametrized graph -/

theorem area (X Y : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hX : ∀ t, HasDerivAt X (Y t) t)
    (hYc : Continuous Y) (h0 : ∀ t ∈ Icc a b, 0 ≤ Y t) (hpos : ∀ t ∈ Ioo a b, 0 < Y t) :
    (volume {p : ℝ × ℝ | ∃ t ∈ Icc a b, p.1 = X t ∧ 0 ≤ p.2 ∧ p.2 ≤ Y t}).toReal =
      ∫ t in a..b, Y t ^ 2 := by
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun t => (hX t).continuousAt
  have hmono : StrictMonoOn X (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hXc.continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hX t).deriv]
    exact hpos t ht
  have hinj : InjOn X (Icc a b) := hmono.injOn
  set R : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ t ∈ Icc a b, p.1 = X t ∧ 0 ≤ p.2 ∧ p.2 ≤ Y t} with hR
  have hRimg : R = (fun q : ℝ × ℝ => (X q.1, q.2 * Y q.1)) '' (Icc a b ×ˢ Icc (0 : ℝ) 1) := by
    ext p
    constructor
    · rintro ⟨t, ht, h1, h2, h3⟩
      by_cases hy : Y t = 0
      · refine ⟨(t, 0), ⟨ht, ⟨le_refl _, zero_le_one⟩⟩, ?_⟩
        have h4 : p.2 = 0 := le_antisymm (h3.trans hy.le) h2
        refine Prod.ext h1.symm ?_
        show (0 : ℝ) * Y t = p.2
        rw [h4, zero_mul]
      · have hy' : 0 < Y t := lt_of_le_of_ne (h0 t ht) (Ne.symm hy)
        refine ⟨(t, p.2 / Y t), ⟨ht, ⟨div_nonneg h2 hy'.le, (div_le_one hy').2 h3⟩⟩, ?_⟩
        refine Prod.ext h1.symm ?_
        show p.2 / Y t * Y t = p.2
        exact div_mul_cancel₀ _ hy
    · rintro ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩
      have hr0 : (0 : ℝ) ≤ r := hr.1
      have hr1 : r ≤ (1 : ℝ) := hr.2
      refine ⟨t, ht, rfl, ?_, ?_⟩
      · show 0 ≤ r * Y t
        exact mul_nonneg hr0 (h0 t ht)
      · show r * Y t ≤ Y t
        exact mul_le_of_le_one_left (h0 t ht) hr1
  have hcont : Continuous (fun q : ℝ × ℝ => (X q.1, q.2 * Y q.1)) :=
    (hXc.comp continuous_fst).prodMk (continuous_snd.mul (hYc.comp continuous_fst))
  have hRm : MeasurableSet R := by
    rw [hRimg]
    exact ((isCompact_Icc.prod isCompact_Icc).image hcont).isClosed.measurableSet
  have hIm : MeasurableSet (X '' Icc a b) :=
    (isCompact_Icc.image hXc).isClosed.measurableSet
  have hslice : ∀ t ∈ Icc a b, volume (Prod.mk (X t) ⁻¹' R) = ENNReal.ofReal (Y t) := by
    intro t ht
    have : Prod.mk (X t) ⁻¹' R = Icc 0 (Y t) := by
      ext y
      constructor
      · rintro ⟨s, hs, h1, h2, h3⟩
        have hst : t = s := hinj ht hs h1
        rw [hst]
        exact ⟨h2, h3⟩
      · intro hy
        exact ⟨t, ht, rfl, hy.1, hy.2⟩
    rw [this, Real.volume_Icc, sub_zero]
  have hout : ∀ x, x ∉ X '' Icc a b → volume (Prod.mk x ⁻¹' R) = 0 := by
    intro x hx
    have : Prod.mk x ⁻¹' R = ∅ := by
      ext y
      constructor
      · rintro ⟨s, hs, h1, _⟩
        exact hx ⟨s, hs, h1.symm⟩
      · intro hy
        exact absurd hy (notMem_empty y)
    rw [this, measure_empty]
  have hvol : volume R = ∫⁻ t in Icc a b, ENNReal.ofReal (Y t ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hRm]
    have h1 : ∫⁻ x, volume (Prod.mk x ⁻¹' R) = ∫⁻ x in X '' Icc a b, volume (Prod.mk x ⁻¹' R) := by
      rw [← lintegral_indicator hIm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ X '' Icc a b
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hout x hx]
    rw [h1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun t _ => (hX t).hasDerivWithinAt) hinj]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    show ENNReal.ofReal |Y t| * volume (Prod.mk (X t) ⁻¹' R) = ENNReal.ofReal (Y t ^ 2)
    rw [hslice t ht, abs_of_nonneg (h0 t ht), ← ENNReal.ofReal_mul (h0 t ht), sq]
  have hint : IntegrableOn (fun t => Y t ^ 2) (Icc a b) volume :=
    (hYc.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  rw [hvol, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => sq_nonneg (Y t)),
    ENNReal.toReal_ofReal (integral_nonneg fun t => sq_nonneg (Y t)),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-! ### The wheels `h(θ) = 1 + e cos(kθ)` -/

noncomputable def W (k : ℕ) (e : ℝ) (t : ℝ) : ℝ := 1 + e * cos ((k : ℝ) * t)

/-- radius of curvature -/
noncomputable def rho (k : ℕ) (e : ℝ) (t : ℝ) : ℝ := 1 + e * (1 - (k : ℝ) ^ 2) * cos ((k : ℝ) * t)

theorem hcos (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cos ((k : ℝ) * s)) (-((k : ℝ) * sin ((k : ℝ) * t))) t := by
  have h : HasDerivAt (fun s : ℝ => cos ((k : ℝ) * s)) (-sin ((k : ℝ) * t) * (k : ℝ)) t :=
    (hasDerivAt_const_mul (k : ℝ)).cos
  exact h.congr_deriv (by ring)

theorem hsin (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => sin ((k : ℝ) * s)) ((k : ℝ) * cos ((k : ℝ) * t)) t := by
  have h : HasDerivAt (fun s : ℝ => sin ((k : ℝ) * s)) (cos ((k : ℝ) * t) * (k : ℝ)) t :=
    (hasDerivAt_const_mul (k : ℝ)).sin
  exact h.congr_deriv (by ring)

theorem hW (k : ℕ) (e t : ℝ) :
    HasDerivAt (W k e) (-(e * (k : ℝ) * sin ((k : ℝ) * t))) t := by
  have h : HasDerivAt (W k e) (e * (-((k : ℝ) * sin ((k : ℝ) * t)))) t :=
    ((hcos k t).const_mul e).const_add 1
  exact h.congr_deriv (by ring)

theorem dW (k : ℕ) (e : ℝ) : deriv (W k e) = fun t => -(e * (k : ℝ) * sin ((k : ℝ) * t)) :=
  funext fun t => (hW k e t).deriv

theorem ddW (k : ℕ) (e t : ℝ) :
    deriv (deriv (W k e)) t = -(e * (k : ℝ) ^ 2 * cos ((k : ℝ) * t)) := by
  rw [dW]
  have h : HasDerivAt (fun s => -(e * (k : ℝ) * sin ((k : ℝ) * s)))
      (-(e * (k : ℝ) * ((k : ℝ) * cos ((k : ℝ) * t)))) t :=
    ((hsin k t).const_mul (e * (k : ℝ))).neg
  rw [h.deriv]
  ring

theorem W_add (k : ℕ) (e t : ℝ) : W k e t + deriv (deriv (W k e)) t = rho k e t := by
  rw [ddW, W, rho]
  ring

theorem sin_k2pi (k : ℕ) : sin ((k : ℝ) * (2 * π)) = 0 := by
  rw [show (k : ℝ) * (2 * π) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring]
  exact Real.sin_nat_mul_pi _

theorem cos_per (k : ℕ) (t : ℝ) : cos ((k : ℝ) * (t + 2 * π)) = cos ((k : ℝ) * t) := by
  rw [mul_add]
  exact Real.cos_add_nat_mul_two_pi _ _

theorem sin_per (k : ℕ) (t : ℝ) : sin ((k : ℝ) * (t + 2 * π)) = sin ((k : ℝ) * t) := by
  rw [mul_add]
  exact Real.sin_add_nat_mul_two_pi _ _

theorem W_wheel (k : ℕ) (e : ℝ) (hr : ∀ t, 0 < rho k e t) : IsWheel (W k e) := by
  refine ⟨?_, ?_, ?_⟩
  · show ContDiff ℝ ∞ (fun t : ℝ => 1 + e * cos ((k : ℝ) * t))
    exact contDiff_const.add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  · intro t
    show 1 + e * cos ((k : ℝ) * (t + 2 * π)) = 1 + e * cos ((k : ℝ) * t)
    rw [cos_per]
  · intro t
    rw [W_add]
    exact hr t

theorem rimX_eq (k : ℕ) (e : ℝ) : rimX (W k e) = fun t =>
    (1 + e * cos ((k : ℝ) * t)) * cos t + e * (k : ℝ) * sin ((k : ℝ) * t) * sin t := by
  funext t
  rw [rimX, dW, W]
  ring

theorem rimY_eq (k : ℕ) (e : ℝ) : rimY (W k e) = fun t =>
    (1 + e * cos ((k : ℝ) * t)) * sin t - e * (k : ℝ) * sin ((k : ℝ) * t) * cos t := by
  funext t
  rw [rimY, dW, W]
  ring

theorem drimX (k : ℕ) (e t : ℝ) : deriv (rimX (W k e)) t = -(rho k e t * sin t) := by
  rw [rimX_eq]
  have h1 : HasDerivAt (fun s => 1 + e * cos ((k : ℝ) * s))
      (e * (-((k : ℝ) * sin ((k : ℝ) * t)))) t := ((hcos k t).const_mul e).const_add 1
  have h2 : HasDerivAt (fun s => e * (k : ℝ) * sin ((k : ℝ) * s))
      (e * (k : ℝ) * ((k : ℝ) * cos ((k : ℝ) * t))) t := (hsin k t).const_mul (e * (k : ℝ))
  have h : HasDerivAt (fun s => (1 + e * cos ((k : ℝ) * s)) * cos s +
      e * (k : ℝ) * sin ((k : ℝ) * s) * sin s)
      ((e * (-((k : ℝ) * sin ((k : ℝ) * t))) * cos t +
        (1 + e * cos ((k : ℝ) * t)) * (-sin t)) +
      (e * (k : ℝ) * ((k : ℝ) * cos ((k : ℝ) * t)) * sin t +
        e * (k : ℝ) * sin ((k : ℝ) * t) * cos t)) t :=
    (h1.mul (Real.hasDerivAt_cos t)).add (h2.mul (Real.hasDerivAt_sin t))
  rw [h.deriv, rho]
  ring

theorem drimY (k : ℕ) (e t : ℝ) : deriv (rimY (W k e)) t = rho k e t * cos t := by
  rw [rimY_eq]
  have h1 : HasDerivAt (fun s => 1 + e * cos ((k : ℝ) * s))
      (e * (-((k : ℝ) * sin ((k : ℝ) * t)))) t := ((hcos k t).const_mul e).const_add 1
  have h2 : HasDerivAt (fun s => e * (k : ℝ) * sin ((k : ℝ) * s))
      (e * (k : ℝ) * ((k : ℝ) * cos ((k : ℝ) * t))) t := (hsin k t).const_mul (e * (k : ℝ))
  have h : HasDerivAt (fun s => (1 + e * cos ((k : ℝ) * s)) * sin s -
      e * (k : ℝ) * sin ((k : ℝ) * s) * cos s)
      ((e * (-((k : ℝ) * sin ((k : ℝ) * t))) * sin t +
        (1 + e * cos ((k : ℝ) * t)) * cos t) -
      (e * (k : ℝ) * ((k : ℝ) * cos ((k : ℝ) * t)) * cos t +
        e * (k : ℝ) * sin ((k : ℝ) * t) * (-sin t))) t :=
    (h1.mul (Real.hasDerivAt_sin t)).sub (h2.mul (Real.hasDerivAt_cos t))
  rw [h.deriv, rho]
  ring

theorem speed_eq (k : ℕ) (e : ℝ) (hr : ∀ t, 0 < rho k e t) : speed (W k e) = rho k e := by
  funext t
  rw [speed, drimX, drimY]
  have h : (-(rho k e t * sin t)) ^ 2 + (rho k e t * cos t) ^ 2 = rho k e t ^ 2 := by
    linear_combination rho k e t ^ 2 * Real.sin_sq_add_cos_sq t
  rw [h, Real.sqrt_sq (hr t).le]

theorem rho_cont (k : ℕ) (e : ℝ) : Continuous (rho k e) := by
  show Continuous (fun t : ℝ => 1 + e * (1 - (k : ℝ) ^ 2) * cos ((k : ℝ) * t))
  exact continuous_const.add
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

theorem arc_eq (k : ℕ) (hk : (k : ℝ) ≠ 0) (e : ℝ) (hr : ∀ t, 0 < rho k e t) (t : ℝ) :
    arcLength (W k e) t = t + (e / k - e * k) * sin ((k : ℝ) * t) := by
  rw [arcLength, speed_eq k e hr]
  have h : ∀ s ∈ uIcc 0 t, HasDerivAt
      (fun s : ℝ => s + (e / k - e * k) * sin ((k : ℝ) * s)) (rho k e s) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => s + (e / k - e * k) * sin ((k : ℝ) * s))
        (1 + (e / k - e * k) * ((k : ℝ) * cos ((k : ℝ) * s))) s :=
      (hasDerivAt_id' s).add ((hsin k s).const_mul _)
    refine h1.congr_deriv ?_
    have h2 : e / k * k = e := div_mul_cancel₀ e hk
    rw [rho]
    linear_combination cos ((k : ℝ) * s) * h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((rho_cont k e).intervalIntegrable _ _),
    mul_zero, Real.sin_zero]
  ring

theorem perim_eq (k : ℕ) (hk : (k : ℝ) ≠ 0) (e : ℝ) (hr : ∀ t, 0 < rho k e t) :
    perimeter (W k e) = 2 * π := by
  rw [perimeter, arc_eq k hk e hr, sin_k2pi]
  ring

theorem tanX_eq (k : ℕ) (e : ℝ) (hr : ∀ t, 0 < rho k e t) (t : ℝ) :
    tanX (W k e) t = -sin t := by
  rw [tanX, drimX, speed_eq k e hr, div_eq_iff (hr t).ne']
  ring

theorem tanY_eq (k : ℕ) (e : ℝ) (hr : ∀ t, 0 < rho k e t) (t : ℝ) :
    tanY (W k e) t = cos t := by
  rw [tanY, drimY, speed_eq k e hr, div_eq_iff (hr t).ne']
  ring

/-- explicit roulette; `a`, `b` are the coordinates of the rim point -/
noncomputable def Xf (k : ℕ) (e a b t : ℝ) : ℝ := t + e / k * sin ((k : ℝ) * t) - a * sin t + b * cos t
noncomputable def Yf (k : ℕ) (e a b t : ℝ) : ℝ := 1 + e * cos ((k : ℝ) * t) - a * cos t - b * sin t

theorem roulX (k : ℕ) (hk : (k : ℝ) ≠ 0) (e : ℝ) (hr : ∀ t, 0 < rho k e t) (s : ℝ) :
    rouletteX (W k e) s = Xf k e (rimX (W k e) s) (rimY (W k e) s) := by
  funext t
  rw [rouletteX, arc_eq k hk e hr, tanX_eq k e hr, tanY_eq k e hr, Xf]
  generalize rimX (W k e) s = a
  generalize rimY (W k e) s = b
  rw [rimX_eq, rimY_eq]
  show t + (e / k - e * k) * sin ((k : ℝ) * t) +
      (a - ((1 + e * cos ((k : ℝ) * t)) * cos t + e * (k : ℝ) * sin ((k : ℝ) * t) * sin t)) *
        (-sin t) +
      (b - ((1 + e * cos ((k : ℝ) * t)) * sin t - e * (k : ℝ) * sin ((k : ℝ) * t) * cos t)) *
        cos t = _
  linear_combination (e * k * sin ((k : ℝ) * t)) * Real.sin_sq_add_cos_sq t

theorem roulY (k : ℕ) (e : ℝ) (hr : ∀ t, 0 < rho k e t) (s : ℝ) :
    rouletteY (W k e) s = Yf k e (rimX (W k e) s) (rimY (W k e) s) := by
  funext t
  rw [rouletteY, tanX_eq k e hr, tanY_eq k e hr, Yf]
  generalize rimX (W k e) s = a
  generalize rimY (W k e) s = b
  rw [rimX_eq, rimY_eq]
  show (a - ((1 + e * cos ((k : ℝ) * t)) * cos t + e * (k : ℝ) * sin ((k : ℝ) * t) * sin t)) *
        (-cos t) +
      (b - ((1 + e * cos ((k : ℝ) * t)) * sin t - e * (k : ℝ) * sin ((k : ℝ) * t) * cos t)) *
        (-sin t) = _
  linear_combination (1 + e * cos ((k : ℝ) * t)) * Real.sin_sq_add_cos_sq t

theorem hXf (k : ℕ) (hk : (k : ℝ) ≠ 0) (e a b t : ℝ) :
    HasDerivAt (Xf k e a b) (Yf k e a b t) t := by
  have h1 : HasDerivAt (Xf k e a b)
      (1 + e / k * ((k : ℝ) * cos ((k : ℝ) * t)) - a * cos t + b * (-sin t)) t :=
    (((hasDerivAt_id' t).add ((hsin k t).const_mul (e / k))).sub
      ((Real.hasDerivAt_sin t).const_mul a)).add ((Real.hasDerivAt_cos t).const_mul b)
  refine h1.congr_deriv ?_
  have h2 : e / k * k = e := div_mul_cancel₀ e hk
  rw [Yf]
  linear_combination cos ((k : ℝ) * t) * h2

theorem Yf_cont (k : ℕ) (e a b : ℝ) : Continuous (Yf k e a b) := by
  show Continuous (fun t : ℝ => 1 + e * cos ((k : ℝ) * t) - a * cos t - b * sin t)
  exact ((continuous_const.add
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).sub
    (continuous_const.mul Real.continuous_cos)).sub (continuous_const.mul Real.continuous_sin)

/-! ### A derivative table -/

theorem table (k : ℕ) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 t : ℝ) :
    HasDerivAt (fun s : ℝ => c0 * s + c1 * (sin ((k : ℝ) * s) * cos ((k : ℝ) * s)) +
      c2 * (sin s * cos s) + c3 * sin ((k : ℝ) * s) + c4 * sin s + c5 * cos s +
      c6 * (sin ((k : ℝ) * s) * cos s) + c7 * (cos ((k : ℝ) * s) * sin s) +
      c8 * (sin ((k : ℝ) * s) * sin s) + c9 * (cos ((k : ℝ) * s) * cos s) +
      c10 * (sin s * sin s))
    (c0 * 1 + c1 * ((k : ℝ) * cos ((k : ℝ) * t) * cos ((k : ℝ) * t) +
        sin ((k : ℝ) * t) * (-((k : ℝ) * sin ((k : ℝ) * t)))) +
      c2 * (cos t * cos t + sin t * (-sin t)) + c3 * ((k : ℝ) * cos ((k : ℝ) * t)) +
      c4 * cos t + c5 * (-sin t) +
      c6 * ((k : ℝ) * cos ((k : ℝ) * t) * cos t + sin ((k : ℝ) * t) * (-sin t)) +
      c7 * (-((k : ℝ) * sin ((k : ℝ) * t)) * sin t + cos ((k : ℝ) * t) * cos t) +
      c8 * ((k : ℝ) * cos ((k : ℝ) * t) * sin t + sin ((k : ℝ) * t) * cos t) +
      c9 * (-((k : ℝ) * sin ((k : ℝ) * t)) * cos t + cos ((k : ℝ) * t) * (-sin t)) +
      c10 * (cos t * sin t + sin t * cos t)) t := by
  have S := Real.hasDerivAt_sin t
  have C := Real.hasDerivAt_cos t
  have Sk := hsin k t
  have Ck := hcos k t
  have m1 : HasDerivAt (fun s : ℝ => sin ((k : ℝ) * s) * cos ((k : ℝ) * s))
      ((k : ℝ) * cos ((k : ℝ) * t) * cos ((k : ℝ) * t) +
        sin ((k : ℝ) * t) * (-((k : ℝ) * sin ((k : ℝ) * t)))) t := Sk.mul Ck
  have m2 : HasDerivAt (fun s : ℝ => sin s * cos s)
      (cos t * cos t + sin t * (-sin t)) t := S.mul C
  have m6 : HasDerivAt (fun s : ℝ => sin ((k : ℝ) * s) * cos s)
      ((k : ℝ) * cos ((k : ℝ) * t) * cos t + sin ((k : ℝ) * t) * (-sin t)) t := Sk.mul C
  have m7 : HasDerivAt (fun s : ℝ => cos ((k : ℝ) * s) * sin s)
      (-((k : ℝ) * sin ((k : ℝ) * t)) * sin t + cos ((k : ℝ) * t) * cos t) t := Ck.mul S
  have m8 : HasDerivAt (fun s : ℝ => sin ((k : ℝ) * s) * sin s)
      ((k : ℝ) * cos ((k : ℝ) * t) * sin t + sin ((k : ℝ) * t) * cos t) t := Sk.mul S
  have m9 : HasDerivAt (fun s : ℝ => cos ((k : ℝ) * s) * cos s)
      (-((k : ℝ) * sin ((k : ℝ) * t)) * cos t + cos ((k : ℝ) * t) * (-sin t)) t := Ck.mul C
  have m10 : HasDerivAt (fun s : ℝ => sin s * sin s)
      (cos t * sin t + sin t * cos t) t := S.mul S
  exact (((((((((((hasDerivAt_id' t).const_mul c0).add (m1.const_mul c1)).add
    (m2.const_mul c2)).add (Sk.const_mul c3)).add (S.const_mul c4)).add (C.const_mul c5)).add
    (m6.const_mul c6)).add (m7.const_mul c7)).add (m8.const_mul c8)).add
    (m9.const_mul c9)).add (m10.const_mul c10)

theorem int_sq (k : ℕ) (hk : (k : ℝ) ≠ 0) (hk1 : (k : ℝ) ^ 2 - 1 ≠ 0) (e a b s : ℝ) :
    ∫ t in s..(s + 2 * π), Yf k e a b t ^ 2 = 2 * π + π * (e ^ 2 + a ^ 2 + b ^ 2) := by
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i * k = 1 := ⟨(k : ℝ)⁻¹, inv_mul_cancel₀ hk⟩
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j * ((k : ℝ) ^ 2 - 1) = 1 := ⟨((k : ℝ) ^ 2 - 1)⁻¹, inv_mul_cancel₀ hk1⟩
  have h : ∀ t ∈ uIcc s (s + 2 * π), HasDerivAt
      (fun s : ℝ => (1 + (e ^ 2 + a ^ 2 + b ^ 2) / 2) * s +
      (e ^ 2 * i / 2) * (sin ((k : ℝ) * s) * cos ((k : ℝ) * s)) +
      ((a ^ 2 - b ^ 2) / 2) * (sin s * cos s) + (2 * e * i) * sin ((k : ℝ) * s) +
      (-(2 * a)) * sin s + (2 * b) * cos s +
      (-(2 * e * a * j * k)) * (sin ((k : ℝ) * s) * cos s) +
      (2 * e * a * j) * (cos ((k : ℝ) * s) * sin s) +
      (-(2 * e * b * j * k)) * (sin ((k : ℝ) * s) * sin s) +
      (-(2 * e * b * j)) * (cos ((k : ℝ) * s) * cos s) +
      (a * b) * (sin s * sin s)) (Yf k e a b t ^ 2) t := by
    intro t _
    refine (table k _ _ _ _ _ _ _ _ _ _ _ t).congr_deriv ?_
    have q1 := Real.sin_sq_add_cos_sq t
    have q2 := Real.sin_sq_add_cos_sq ((k : ℝ) * t)
    rw [Yf]
    generalize sin ((k : ℝ) * t) = Sk at *
    generalize cos ((k : ℝ) * t) = Ck at *
    generalize sin t = S at *
    generalize cos t = C at *
    linear_combination (e ^ 2 / 2 * (Ck ^ 2 - Sk ^ 2) + 2 * e * Ck) * hi +
      (-(2 * e * a * Ck * C) - 2 * e * b * Ck * S) * hj - e ^ 2 / 2 * q2 -
      (a ^ 2 + b ^ 2) / 2 * q1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (((Yf_cont k e a b).pow 2).intervalIntegrable _ _), cos_per, sin_per,
    Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

/-! ### Average arch area -/

theorem r_sq (k : ℕ) (e s : ℝ) : rimX (W k e) s ^ 2 + rimY (W k e) s ^ 2 =
    (1 + e * cos ((k : ℝ) * s)) ^ 2 + e ^ 2 * (k : ℝ) ^ 2 * sin ((k : ℝ) * s) ^ 2 := by
  rw [rimX_eq, rimY_eq]
  show ((1 + e * cos ((k : ℝ) * s)) * cos s + e * (k : ℝ) * sin ((k : ℝ) * s) * sin s) ^ 2 +
    ((1 + e * cos ((k : ℝ) * s)) * sin s - e * (k : ℝ) * sin ((k : ℝ) * s) * cos s) ^ 2 = _
  linear_combination ((1 + e * cos ((k : ℝ) * s)) ^ 2 +
    e ^ 2 * (k : ℝ) ^ 2 * sin ((k : ℝ) * s) ^ 2) * Real.sin_sq_add_cos_sq s

/-- The rim touches the line only at the ends of an arch. -/
def Good (k : ℕ) (e : ℝ) : Prop :=
  ∀ s u : ℝ, ∃ G : ℝ, 0 < G ∧
    Yf k e (rimX (W k e) s) (rimY (W k e) s) (s + u) = (1 - cos u) * G

theorem arch_eq (k : ℕ) (hk : (k : ℝ) ≠ 0) (hk1 : (k : ℝ) ^ 2 - 1 ≠ 0) (e : ℝ)
    (hr : ∀ t, 0 < rho k e t) (hg : Good k e) (s : ℝ) :
    archArea (W k e) s =
      2 * π + π * (e ^ 2 + rimX (W k e) s ^ 2 + rimY (W k e) s ^ 2) := by
  have h2 : 0 < 2 * π := Real.two_pi_pos
  rw [archArea, archRegion, roulX k hk e hr, roulY k e hr]
  rw [area _ _ s (s + 2 * π) (by linarith) (hXf k hk e _ _) (Yf_cont k e _ _), int_sq k hk hk1]
  · intro t _
    obtain ⟨G, hG, h⟩ := hg s (t - s)
    rw [add_sub_cancel] at h
    rw [h]
    exact mul_nonneg (by linarith [Real.cos_le_one (t - s)]) hG.le
  · intro t ht
    obtain ⟨G, hG, h⟩ := hg s (t - s)
    rw [add_sub_cancel] at h
    rw [h]
    refine mul_pos ?_ hG
    have hne : cos (t - s) ≠ 1 := by
      intro hc
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])).1 hc
      linarith [ht.1]
    have := lt_of_le_of_ne (Real.cos_le_one (t - s)) hne
    linarith

theorem avg_eq (k : ℕ) (hk : (k : ℝ) ≠ 0) (hk1 : (k : ℝ) ^ 2 - 1 ≠ 0) (e : ℝ)
    (hr : ∀ t, 0 < rho k e t) (hg : Good k e) :
    avgArchArea (W k e) = π * (3 + e ^ 2 * (5 - (k : ℝ) ^ 2) / 2) := by
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i * k = 1 := ⟨(k : ℝ)⁻¹, inv_mul_cancel₀ hk⟩
  have h2 : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  rw [avgArchArea, perim_eq k hk e hr, div_eq_iff h2]
  have h1 : (∫ s in (0 : ℝ)..2 * π, archArea (W k e) s * speed (W k e) s) =
      ∫ s in (0 : ℝ)..2 * π, (2 * π + π * (e ^ 2 + (1 + e * cos ((k : ℝ) * s)) ^ 2 +
        e ^ 2 * (k : ℝ) ^ 2 * sin ((k : ℝ) * s) ^ 2)) *
        (1 + e * (1 - (k : ℝ) ^ 2) * cos ((k : ℝ) * s)) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    show archArea (W k e) s * speed (W k e) s = _
    rw [arch_eq k hk hk1 e hr hg, speed_eq k e hr, rho]
    linear_combination (1 + e * (1 - (k : ℝ) ^ 2) * cos ((k : ℝ) * s)) * π * r_sq k e s
  rw [h1]
  have h : ∀ t ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt
      (fun s : ℝ => π * (3 + e ^ 2 * (5 - (k : ℝ) ^ 2) / 2) * s +
        π * (3 * e ^ 2 * (1 - (k : ℝ) ^ 2) / 2 * i) * (sin ((k : ℝ) * s) * cos ((k : ℝ) * s)) +
        π * ((2 * e + (3 + e ^ 2 * (1 + (k : ℝ) ^ 2)) * (e * (1 - (k : ℝ) ^ 2)) +
          e ^ 2 * (1 - (k : ℝ) ^ 2) * (e * (1 - (k : ℝ) ^ 2))) * i) * sin ((k : ℝ) * s) +
        (-(π * (e ^ 2 * (1 - (k : ℝ) ^ 2) * (e * (1 - (k : ℝ) ^ 2)) * i / 3))) *
          (sin ((k : ℝ) * s) * (sin ((k : ℝ) * s) * sin ((k : ℝ) * s))))
      ((2 * π + π * (e ^ 2 + (1 + e * cos ((k : ℝ) * t)) ^ 2 +
        e ^ 2 * (k : ℝ) ^ 2 * sin ((k : ℝ) * t) ^ 2)) *
        (1 + e * (1 - (k : ℝ) ^ 2) * cos ((k : ℝ) * t))) t := by
    intro t _
    have Sk := hsin k t
    have Ck := hcos k t
    have m1 : HasDerivAt (fun s : ℝ => sin ((k : ℝ) * s) * cos ((k : ℝ) * s))
        ((k : ℝ) * cos ((k : ℝ) * t) * cos ((k : ℝ) * t) +
          sin ((k : ℝ) * t) * (-((k : ℝ) * sin ((k : ℝ) * t)))) t := Sk.mul Ck
    have m2 : HasDerivAt (fun s : ℝ => sin ((k : ℝ) * s) * sin ((k : ℝ) * s))
        ((k : ℝ) * cos ((k : ℝ) * t) * sin ((k : ℝ) * t) +
          sin ((k : ℝ) * t) * ((k : ℝ) * cos ((k : ℝ) * t))) t := Sk.mul Sk
    have m3 : HasDerivAt (fun s : ℝ => sin ((k : ℝ) * s) * (sin ((k : ℝ) * s) * sin ((k : ℝ) * s)))
        ((k : ℝ) * cos ((k : ℝ) * t) * (sin ((k : ℝ) * t) * sin ((k : ℝ) * t)) +
          sin ((k : ℝ) * t) * ((k : ℝ) * cos ((k : ℝ) * t) * sin ((k : ℝ) * t) +
          sin ((k : ℝ) * t) * ((k : ℝ) * cos ((k : ℝ) * t)))) t := Sk.mul m2
    refine ((((((hasDerivAt_id' t).const_mul _).add (m1.const_mul _)).add
      (Sk.const_mul _)).add (m3.const_mul _))).congr_deriv ?_
    have q2 := Real.sin_sq_add_cos_sq ((k : ℝ) * t)
    generalize sin ((k : ℝ) * t) = Q at *
    generalize cos ((k : ℝ) * t) = P at *
    linear_combination π * (3 * e ^ 2 * (1 - (k : ℝ) ^ 2) / 2 * (P ^ 2 - Q ^ 2) +
        (2 * e + (3 + e ^ 2 * (1 + (k : ℝ) ^ 2)) * (e * (1 - (k : ℝ) ^ 2))) * P +
        e ^ 2 * (1 - (k : ℝ) ^ 2) * (e * (1 - (k : ℝ) ^ 2)) * P * (1 - Q ^ 2)) * hi -
      π * (3 * e ^ 2 * (1 - (k : ℝ) ^ 2) / 2 +
        e ^ 2 * (1 - (k : ℝ) ^ 2) * (e * (1 - (k : ℝ) ^ 2)) * P +
        e ^ 2 * (k : ℝ) ^ 2 * (1 + e * (1 - (k : ℝ) ^ 2) * P)) * q2
  have hc : Continuous (fun s : ℝ => (2 * π + π * (e ^ 2 + (1 + e * cos ((k : ℝ) * s)) ^ 2 +
        e ^ 2 * (k : ℝ) ^ 2 * sin ((k : ℝ) * s) ^ 2)) *
        (1 + e * (1 - (k : ℝ) ^ 2) * cos ((k : ℝ) * s))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _),
    sin_k2pi, mul_zero (k : ℝ), Real.sin_zero]
  ring

/-! ### The two perturbations of the circle -/

theorem mb {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hx (abs_nonneg y) hy

theorem good2 (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 20) : Good 2 e := by
  intro s u
  rw [rimX_eq, rimY_eq, Yf, Nat.cast_ofNat]
  refine ⟨1 + e * (-((2 * cos u + 1) * cos (2 * s)) + 2 * sin u * sin (2 * s)), ?_, ?_⟩
  · have a1 := (abs_le.1 (mb (Real.abs_cos_le_one u) (Real.abs_cos_le_one (2 * s)))).2
    have a2 := (abs_le.1 (mb (Real.abs_sin_le_one u) (Real.abs_sin_le_one (2 * s)))).1
    have a3 := Real.cos_le_one (2 * s)
    have hb : -5 ≤ -((2 * cos u + 1) * cos (2 * s)) + 2 * sin u * sin (2 * s) := by linarith
    have := mul_le_mul_of_nonneg_left hb h0
    linarith
  · show 1 + e * cos (2 * (s + u)) -
      ((1 + e * cos (2 * s)) * cos s + e * 2 * sin (2 * s) * sin s) * cos (s + u) -
      ((1 + e * cos (2 * s)) * sin s - e * 2 * sin (2 * s) * cos s) * sin (s + u) = _
    rw [show 2 * (s + u) = 2 * s + 2 * u by ring, Real.cos_add (2 * s) (2 * u),
      Real.cos_add s u, Real.sin_add s u, Real.cos_two_mul u, Real.sin_two_mul u]
    linear_combination (-((1 + e * cos (2 * s)) * cos u - 2 * e * sin (2 * s) * sin u)) *
      Real.sin_sq_add_cos_sq s

theorem good3 (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 20) : Good 3 e := by
  intro s u
  rw [rimX_eq, rimY_eq, Yf, Nat.cast_ofNat]
  refine ⟨1 + e * (-(4 * cos u * (1 + cos u) * cos (3 * s)) +
    4 * sin u * (1 + cos u) * sin (3 * s)), ?_, ?_⟩
  · have b1 := mb (Real.abs_cos_le_one u) (Real.abs_cos_le_one (3 * s))
    have b2 := mb (Real.abs_sin_le_one u) (Real.abs_sin_le_one (3 * s))
    have a1 := (abs_le.1 b1).2
    have a2 := (abs_le.1 b2).1
    have a3 := (abs_le.1 (mb (Real.abs_cos_le_one u) b1)).2
    have a4 := (abs_le.1 (mb (Real.abs_cos_le_one u) b2)).1
    have hb : -16 ≤ -(4 * cos u * (1 + cos u) * cos (3 * s)) +
        4 * sin u * (1 + cos u) * sin (3 * s) := by linarith
    have := mul_le_mul_of_nonneg_left hb h0
    linarith
  · show 1 + e * cos (3 * (s + u)) -
      ((1 + e * cos (3 * s)) * cos s + e * 3 * sin (3 * s) * sin s) * cos (s + u) -
      ((1 + e * cos (3 * s)) * sin s - e * 3 * sin (3 * s) * cos s) * sin (s + u) = _
    rw [show 3 * (s + u) = 3 * s + 3 * u by ring, Real.cos_add (3 * s) (3 * u),
      Real.cos_add s u, Real.sin_add s u, Real.cos_three_mul u, Real.sin_three_mul u]
    linear_combination (-((1 + e * cos (3 * s)) * cos u - 3 * e * sin (3 * s) * sin u)) *
      Real.sin_sq_add_cos_sq s + (4 * e * sin (3 * s) * sin u) * Real.sin_sq_add_cos_sq u

theorem rho2 (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 20) (t : ℝ) : 0 < rho 2 e t := by
  rw [rho, Nat.cast_ofNat]
  have := mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * t)) h0
  linarith

theorem rho3 (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 20) (t : ℝ) : 0 < rho 3 e t := by
  rw [rho, Nat.cast_ofNat]
  have := mul_le_mul_of_nonneg_left (Real.cos_le_one (3 * t)) h0
  linarith

theorem two_ne : ((2 : ℕ) : ℝ) ≠ 0 := by norm_num
theorem two_ne' : ((2 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by norm_num
theorem three_ne : ((3 : ℕ) : ℝ) ≠ 0 := by norm_num
theorem three_ne' : ((3 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by norm_num

theorem circle : (fun _ : ℝ => 2 * π / (2 * π)) = W 2 0 := by
  funext t
  rw [W, zero_mul, add_zero, div_self Real.two_pi_pos.ne']

theorem avg_circle : avgArchArea (fun _ : ℝ => 2 * π / (2 * π)) = π * 3 := by
  rw [circle, avg_eq 2 two_ne two_ne' 0 (rho2 0 le_rfl (by norm_num))
    (good2 0 le_rfl (by norm_num))]
  ring

theorem avg2 : avgArchArea (W 2 (1 / 20)) = π * (3 + 1 / 800) := by
  rw [avg_eq 2 two_ne two_ne' (1 / 20) (rho2 _ (by norm_num) le_rfl)
    (good2 _ (by norm_num) le_rfl)]
  norm_num

theorem avg3 : avgArchArea (W 3 (1 / 20)) = π * (3 - 1 / 200) := by
  rw [avg_eq 3 three_ne three_ne' (1 / 20) (rho3 _ (by norm_num) le_rfl)
    (good3 _ (by norm_num) le_rfl)]
  norm_num

end OMA.Wheel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370727.main) := by
  intro h
  have hp := Real.pi_pos
  rcases h (2 * Real.pi) Real.two_pi_pos with h1 | h1
  · have h2 := h1 (OMA.Wheel.W 2 (1 / 20))
      (OMA.Wheel.W_wheel 2 _ (OMA.Wheel.rho2 _ (by norm_num) le_rfl))
      (OMA.Wheel.perim_eq 2 OMA.Wheel.two_ne _ (OMA.Wheel.rho2 _ (by norm_num) le_rfl))
    rw [OMA.Wheel.avg_circle, OMA.Wheel.avg2] at h2
    linarith
  · have h2 := h1 (OMA.Wheel.W 3 (1 / 20))
      (OMA.Wheel.W_wheel 3 _ (OMA.Wheel.rho3 _ (by norm_num) le_rfl))
      (OMA.Wheel.perim_eq 3 OMA.Wheel.three_ne _ (OMA.Wheel.rho3 _ (by norm_num) le_rfl))
    rw [OMA.Wheel.avg_circle, OMA.Wheel.avg3] at h2
    linarith
