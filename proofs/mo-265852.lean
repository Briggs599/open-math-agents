import OMAStatements.S_mo_265852
import Mathlib

namespace OMA.D264_265852

open OMA.S_mo_265852 MeasureTheory Set Filter
open scoped ContDiff Topology

/-! ### Smooth parametric integrals over `[0,1]` -/

noncomputable def Dp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : (ℝ × ℝ) × ℝ → F) (z : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) →L[ℝ] F :=
  (fderiv ℝ G z).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)

theorem Dp_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : (ℝ × ℝ) × ℝ → F} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (Dp G) :=
  (contDiff_infty_iff_fderiv.1 hG).2.clm_comp contDiff_const

theorem pint_hasFDerivAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : (ℝ × ℝ) × ℝ → F} (hG : ContDiff ℝ ∞ G) (p0 : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, G (p, t))
      (∫ t in (0 : ℝ)..1, Dp G (p0, t)) p0 := by
  have hGc : Continuous G := hG.continuous
  have hD : Continuous (Dp G) := (Dp_smooth hG).continuous
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p0 1).prod
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_bound_of_continuousOn hD.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun p t => Dp G (p, t)) (bound := fun _ => C) (s := Metric.closedBall p0 1)
    (Metric.closedBall_mem_nhds p0 one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun p => ?_
    have : Continuous fun t : ℝ => G (p, t) := hGc.comp (continuous_const.prodMk continuous_id)
    exact this.aestronglyMeasurable
  · have : Continuous fun t : ℝ => G (p0, t) := hGc.comp (continuous_const.prodMk continuous_id)
    exact this.intervalIntegrable _ _
  · have : Continuous fun t : ℝ => Dp G (p0, t) := hD.comp (continuous_const.prodMk continuous_id)
    exact this.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht p hp => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact hC (p, t) ⟨hp, ht'⟩
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t _ p _ => ?_
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q, t))
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
    exact (hGd (p, t)).hasFDerivAt.comp p h1

theorem pint (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : (ℝ × ℝ) × ℝ → F), ContDiff ℝ ∞ G →
    ContDiff ℝ n (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, G (p, t)) := by
  induction n with
  | zero =>
    intro F _ _ _ G hG
    have h0 : ContDiff ℝ 0 (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, G (p, t)) := contDiff_zero.2
      (continuous_iff_continuousAt.2 fun p => (pint_hasFDerivAt hG p).continuousAt)
    exact_mod_cast h0
  | succ n ih =>
    intro F _ _ _ G hG
    have h1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1)
        (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, G (p, t)) :=
      contDiff_succ_iff_hasFDerivAt.2 ⟨fun p => ∫ t in (0 : ℝ)..1, Dp G (p, t),
        ih (Dp G) (Dp_smooth hG), fun p => pint_hasFDerivAt hG p⟩
    exact_mod_cast h1

theorem pint_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : (ℝ × ℝ) × ℝ → F} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, G (p, t)) :=
  contDiff_infty.2 fun n => pint n G hG

/-! ### Partial derivatives via slices -/

abbrev Sm (f : Coeff) : Prop := ContDiff ℝ ∞ f

theorem Sm.diff {f : Coeff} (hf : Sm f) : Differentiable ℝ f := ContDiff.differentiable hf (by simp)

theorem sx {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x, y)) :
    HasDerivAt (fun s : ℝ => f (s, y)) (fderiv ℝ f (x, y) (1, 0)) x := by
  have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hf.hasFDerivAt.comp_hasDerivAt x h1

theorem sy {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x, y)) :
    HasDerivAt (fun t : ℝ => f (x, t)) (fderiv ℝ f (x, y) (0, 1)) y := by
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hf.hasFDerivAt.comp_hasDerivAt y h1

theorem dx_eq {f : Coeff} (hf : Differentiable ℝ f) {x y : ℝ} {c : ℂ}
    (h : HasDerivAt (fun s => f (s, y)) c x) : dx f (x, y) = c :=
  (sx (hf (x, y))).unique h

theorem dy_eq {f : Coeff} (hf : Differentiable ℝ f) {x y : ℝ} {c : ℂ}
    (h : HasDerivAt (fun t => f (x, t)) c y) : dy f (x, y) = c :=
  (sy (hf (x, y))).unique h

theorem dx_smooth {f : Coeff} (hf : Sm f) : Sm (dx f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

theorem dy_smooth {f : Coeff} (hf : Sm f) : Sm (dy f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

theorem dx_add {f g : Coeff} (hf : Sm f) (hg : Sm g) : dx (f + g) = dx f + dx g :=
  funext fun ⟨_, _⟩ => dx_eq (hf.diff.add hg.diff) ((sx (hf.diff _)).add (sx (hg.diff _)))

theorem dy_add {f g : Coeff} (hf : Sm f) (hg : Sm g) : dy (f + g) = dy f + dy g :=
  funext fun ⟨_, _⟩ => dy_eq (hf.diff.add hg.diff) ((sy (hf.diff _)).add (sy (hg.diff _)))

theorem dx_sub {f g : Coeff} (hf : Sm f) (hg : Sm g) : dx (f - g) = dx f - dx g :=
  funext fun ⟨_, _⟩ => dx_eq (hf.diff.sub hg.diff) ((sx (hf.diff _)).sub (sx (hg.diff _)))

theorem dy_sub {f g : Coeff} (hf : Sm f) (hg : Sm g) : dy (f - g) = dy f - dy g :=
  funext fun ⟨_, _⟩ => dy_eq (hf.diff.sub hg.diff) ((sy (hf.diff _)).sub (sy (hg.diff _)))

theorem dy_neg {f : Coeff} (hf : Sm f) : dy (-f) = -dy f :=
  funext fun ⟨_, _⟩ => dy_eq hf.diff.neg (sy (hf.diff _)).neg

theorem dx_neg {f : Coeff} (hf : Sm f) : dx (-f) = -dx f :=
  funext fun ⟨_, _⟩ => dx_eq hf.diff.neg (sx (hf.diff _)).neg

theorem dx_zero : dx (0 : Coeff) = 0 :=
  funext fun ⟨x, _⟩ => dx_eq (differentiable_const (0 : ℂ)) (hasDerivAt_const x (0 : ℂ))

theorem dy_zero : dy (0 : Coeff) = 0 :=
  funext fun ⟨_, y⟩ => dy_eq (differentiable_const (0 : ℂ)) (hasDerivAt_const y (0 : ℂ))

theorem comm {g : Coeff} (hg : Sm g) : dx (dy g) = dy (dx g) := by
  funext p
  obtain ⟨x, y⟩ := p
  have hg2 : ContDiff ℝ (2 : ℕ) g := contDiff_infty.1 hg 2
  have hsym := (hg2.contDiffAt (x := (x, y))).isSymmSndFDerivAt (by simp)
  have hfd : Differentiable ℝ (fderiv ℝ g) :=
    (contDiff_infty_iff_fderiv.1 hg).2.differentiable (by simp)
  have e1 : dx (dy g) (x, y) = fderiv ℝ (fderiv ℝ g) (x, y) (1, 0) (0, 1) := by
    apply dx_eq (dy_smooth hg).diff
    have h1 := (sx (hfd (x, y))).clm_apply (hasDerivAt_const x ((0 : ℝ), (1 : ℝ)))
    rw [map_zero, add_zero] at h1
    exact h1
  have e2 : dy (dx g) (x, y) = fderiv ℝ (fderiv ℝ g) (x, y) (0, 1) (1, 0) := by
    apply dy_eq (dx_smooth hg).diff
    have h1 := (sy (hfd (x, y))).clm_apply (hasDerivAt_const y ((1 : ℝ), (0 : ℝ)))
    rw [map_zero, add_zero] at h1
    exact h1
  rw [e1, e2]
  exact hsym _ _

theorem A_smooth {f : Coeff} (hf : Sm f) : Sm (A f) :=
  ContDiff.sub (dx_smooth (dx_smooth hf)) (dy_smooth (dy_smooth hf))

theorem B_smooth {f : Coeff} (hf : Sm f) : Sm (B f) := dx_smooth (dy_smooth hf)

theorem AB_comm {g : Coeff} (hg : Sm g) : B (A g) = A (B g) := by
  have hxx := dx_smooth (dx_smooth hg)
  have hyy := dy_smooth (dy_smooth hg)
  show dx (dy (dx (dx g) - dy (dy g))) = dx (dx (dx (dy g))) - dy (dy (dx (dy g)))
  rw [dy_sub hxx hyy, dx_sub (dy_smooth hxx) (dy_smooth hyy)]
  have e1 : dy (dx (dx g)) = dx (dx (dy g)) := by
    rw [← comm (dx_smooth hg), ← comm hg]
  have e2 : dx (dy (dy (dy g))) = dy (dy (dx (dy g))) := by
    rw [comm (dy_smooth (dy_smooth hg)), comm (dy_smooth hg)]
  rw [e1, e2]

/-! ### Separation of variables when `B R = 0` -/

theorem sep {R : Coeff} (hR : Sm R) (hB : B R = 0) (x y : ℝ) :
    R (x, y) = R (x, 0) + R (0, y) - R (0, 0) := by
  have hc : ∀ t s : ℝ, dy R (s, t) = dy R (0, t) := by
    intro t
    have hd : ∀ s, HasDerivAt (fun s => dy R (s, t)) 0 s := by
      intro s
      have h := sx ((dy_smooth hR).diff (s, t))
      have h0 : fderiv ℝ (dy R) (s, t) (1, 0) = 0 := congrFun hB (s, t)
      rw [h0] at h
      exact h
    intro s
    exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) s 0
  have hphi : ∀ t, HasDerivAt (fun t => R (x, t) - R (0, t)) 0 t := by
    intro t
    have h := (sy (hR.diff (x, t))).sub (sy (hR.diff (0, t)))
    have e : fderiv ℝ R (x, t) (0, 1) - fderiv ℝ R (0, t) (0, 1) = 0 := by
      have := hc t x
      exact sub_eq_zero.2 this
    rw [e] at h
    exact h
  have hk : R (x, y) - R (0, y) = R (x, 0) - R (0, 0) :=
    is_const_of_deriv_eq_zero (fun t => (hphi t).differentiableAt) (fun t => (hphi t).deriv) y 0
  linear_combination hk

/-! ### One-variable quadratic recovery -/

theorem hofReal (s : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
  simpa using (hasDerivAt_id s).ofReal_comp

theorem quad {g g' : ℝ → ℂ} {c : ℂ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : ∀ s, HasDerivAt g' c s) (s : ℝ) :
    g s = g 0 + g' 0 * s + c / 2 * ((s : ℂ) * s) := by
  have h1 : ∀ s : ℝ, g' s = g' 0 + c * s := by
    have hk : ∀ s, HasDerivAt (fun s : ℝ => g' s - c * s) 0 s := by
      intro s
      have := (hg' s).sub ((hofReal s).const_mul c)
      rw [mul_one, sub_self] at this
      exact this
    intro s
    have := is_const_of_deriv_eq_zero (fun s => (hk s).differentiableAt)
      (fun s => (hk s).deriv) s 0
    simp only [Complex.ofReal_zero, mul_zero, sub_zero] at this
    linear_combination this
  have hm : ∀ s, HasDerivAt (fun s : ℝ => g s - g' 0 * s - c / 2 * ((s : ℂ) * s)) 0 s := by
    intro s
    have := ((hg s).sub ((hofReal s).const_mul (g' 0))).sub
      (((hofReal s).mul (hofReal s)).const_mul (c / 2))
    refine this.congr_deriv ?_
    rw [h1 s]
    ring
  have := is_const_of_deriv_eq_zero (fun s => (hm s).differentiableAt)
    (fun s => (hm s).deriv) s 0
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at this
  linear_combination this

/-! ### Primitives -/

noncomputable def Px (g : Coeff) : Coeff :=
  fun p => (p.1 : ℂ) * ∫ t in (0 : ℝ)..1, g (p.1 * t, p.2)

noncomputable def Py (g : Coeff) : Coeff :=
  fun p => (p.2 : ℂ) * ∫ t in (0 : ℝ)..1, g (p.1, p.2 * t)

theorem Px_smooth {g : Coeff} (hg : Sm g) : Sm (Px g) := by
  have hG : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => g (z.1.1 * z.2, z.1.2)) :=
    ContDiff.comp hg ((contDiff_fst.comp contDiff_fst).mul contDiff_snd |>.prodMk
      (contDiff_snd.comp contDiff_fst))
  have h1 := pint_smooth hG
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact h2.mul h1

theorem Py_smooth {g : Coeff} (hg : Sm g) : Sm (Py g) := by
  have hG : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => g (z.1.1, z.1.2 * z.2)) :=
    ContDiff.comp hg ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))
  have h1 := pint_smooth hG
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact h2.mul h1

theorem Px_eq (g : Coeff) (x y : ℝ) : Px g (x, y) = ∫ s in (0 : ℝ)..x, g (s, y) := by
  have := intervalIntegral.smul_integral_comp_mul_left (f := fun s => g (s, y)) (a := 0) (b := 1) x
  rw [mul_zero, mul_one, Complex.real_smul] at this
  exact this

theorem Py_eq (g : Coeff) (x y : ℝ) : Py g (x, y) = ∫ s in (0 : ℝ)..y, g (x, s) := by
  have := intervalIntegral.smul_integral_comp_mul_left (f := fun s => g (x, s)) (a := 0) (b := 1) y
  rw [mul_zero, mul_one, Complex.real_smul] at this
  exact this

theorem dx_Px {g : Coeff} (hg : Sm g) : dx (Px g) = g := by
  funext p
  obtain ⟨x, y⟩ := p
  apply dx_eq (Px_smooth hg).diff
  have hc : Continuous (fun s : ℝ => g (s, y)) :=
    (ContDiff.continuous hg).comp (continuous_id.prodMk continuous_const)
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => Px_eq g s y)

theorem dy_Py {g : Coeff} (hg : Sm g) : dy (Py g) = g := by
  funext p
  obtain ⟨x, y⟩ := p
  apply dy_eq (Py_smooth hg).diff
  have hc : Continuous (fun s : ℝ => g (x, s)) :=
    (ContDiff.continuous hg).comp (continuous_const.prodMk continuous_id)
  exact (hc.integral_hasStrictDerivAt 0 y).hasDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => Py_eq g x s)

/-- a function not depending on `y` has `dy = 0` -/
theorem dy_of_const {f : Coeff} (hf : Sm f) (h : ∀ x y, f (x, y) = f (x, 0)) : dy f = 0 := by
  funext p
  obtain ⟨x, y⟩ := p
  apply dy_eq hf.diff
  exact (hasDerivAt_const y (f (x, 0))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => h x t)

theorem dx_of_const {f : Coeff} (hf : Sm f) (h : ∀ x y, f (x, y) = f (0, y)) : dx f = 0 := by
  funext p
  obtain ⟨x, y⟩ := p
  apply dx_eq hf.diff
  exact (hasDerivAt_const x (f (0, y))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => h s y)

/-! ### The three parts -/

theorem part1 : ∀ u v : Coeff, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
    (degreeTwo u v = 0 ↔ ∃ f : Coeff, ContDiff ℝ ∞ f ∧ A f = u ∧ B f = v) := by
  intro u v hu hv
  constructor
  · intro h0
    have hAB : A v = B u := sub_eq_zero.1 h0
    -- first approximation
    have hF0 : Sm (Py (Px v)) := Py_smooth (Px_smooth hv)
    have hBF0 : B (Py (Px v)) = v := by
      show dx (dy (Py (Px v))) = v
      rw [dy_Py (Px_smooth hv), dx_Px hv]
    have hR : Sm (u - A (Py (Px v))) := ContDiff.sub hu (A_smooth hF0)
    have hBR : B (u - A (Py (Px v))) = 0 := by
      show dx (dy (u - A (Py (Px v)))) = 0
      rw [dy_sub hu (A_smooth hF0), dx_sub (dy_smooth hu) (dy_smooth (A_smooth hF0))]
      have e : dx (dy (A (Py (Px v)))) = A v := by
        have := AB_comm hF0
        rw [hBF0] at this
        exact this
      rw [e]
      show B u - A v = 0
      rw [hAB, sub_self]
    set R := u - A (Py (Px v)) with hRdef
    -- correction terms
    set a2 : Coeff := fun p => R (p.1, 0) - R (0, 0) with ha2
    set b2 : Coeff := fun p => -R (0, p.2) with hb2
    have ha2s : Sm a2 := by
      have : ContDiff ℝ ∞ (fun p : ℝ × ℝ => R (p.1, 0)) :=
        ContDiff.comp hR (contDiff_fst.prodMk contDiff_const)
      exact this.sub contDiff_const
    have hb2s : Sm b2 := by
      have : ContDiff ℝ ∞ (fun p : ℝ × ℝ => R (0, p.2)) :=
        ContDiff.comp hR (contDiff_const.prodMk contDiff_snd)
      exact this.neg
    have hG : Sm (Px (Px a2)) := Px_smooth (Px_smooth ha2s)
    have hH : Sm (Py (Py b2)) := Py_smooth (Py_smooth hb2s)
    have hGy : dy (Px (Px a2)) = 0 := dy_of_const hG (fun x y => rfl)
    have hHx : dx (Py (Py b2)) = 0 := dx_of_const hH (fun x y => rfl)
    have hGxx : dx (dx (Px (Px a2))) = a2 := by rw [dx_Px (Px_smooth ha2s), dx_Px ha2s]
    have hHyy : dy (dy (Py (Py b2))) = b2 := by rw [dy_Py (Py_smooth hb2s), dy_Py hb2s]
    have hFG : Sm (Py (Px v) + Px (Px a2)) := ContDiff.add hF0 hG
    refine ⟨Py (Px v) + Px (Px a2) + Py (Py b2), ContDiff.add hFG hH, ?_, ?_⟩
    · show dx (dx (Py (Px v) + Px (Px a2) + Py (Py b2))) -
        dy (dy (Py (Px v) + Px (Px a2) + Py (Py b2))) = u
      rw [dx_add hFG hH, dx_add hF0 hG, hHx,
        dx_add (f := dx (Py (Px v)) + dx (Px (Px a2))) (g := 0)
          (ContDiff.add (dx_smooth hF0) (dx_smooth hG)) contDiff_zero_fun,
        dx_add (dx_smooth hF0) (dx_smooth hG), hGxx, dx_zero,
        dy_add hFG hH, dy_add hF0 hG, hGy,
        dy_add (f := dy (Py (Px v)) + 0) (g := dy (Py (Py b2)))
          (ContDiff.add (dy_smooth hF0) contDiff_zero_fun) (dy_smooth hH),
        dy_add (f := dy (Py (Px v))) (g := 0) (dy_smooth hF0) contDiff_zero_fun, dy_zero, hHyy]
      funext p
      obtain ⟨x, y⟩ := p
      have hs := sep hR hBR x y
      have hRx : R (x, y) = u (x, y) - A (Py (Px v)) (x, y) := rfl
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, add_zero, ha2, hb2]
      show dx (dx (Py (Px v))) (x, y) + (R (x, 0) - R (0, 0)) -
          (dy (dy (Py (Px v))) (x, y) + -R (0, y)) = u (x, y)
      have hA : A (Py (Px v)) (x, y) =
          dx (dx (Py (Px v))) (x, y) - dy (dy (Py (Px v))) (x, y) := rfl
      linear_combination hRx - hs - hA
    · show dx (dy (Py (Px v) + Px (Px a2) + Py (Py b2))) = v
      rw [dy_add hFG hH, dy_add hF0 hG, hGy,
        dx_add (f := dy (Py (Px v)) + 0) (g := dy (Py (Py b2)))
          (ContDiff.add (dy_smooth hF0) contDiff_zero_fun) (dy_smooth hH),
        dx_add (f := dy (Py (Px v))) (g := 0) (dy_smooth hF0) contDiff_zero_fun, dx_zero,
        comm hH, hHx, dy_zero]
      have : dx (dy (Py (Px v))) = v := hBF0
      rw [this]
      simp
  · rintro ⟨f, hf, rfl, rfl⟩
    show A (B f) - B (A f) = 0
    rw [AB_comm hf, sub_self]

theorem part2 : ∀ w : Coeff, ContDiff ℝ ∞ w →
    ∃ u v : Coeff, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ degreeTwo u v = w := by
  intro w hw
  refine ⟨-(Py (Px w)), 0, ContDiff.neg (Py_smooth (Px_smooth hw)), contDiff_zero_fun, ?_⟩
  show dx (dx 0) - dy (dy 0) - dx (dy (-(Py (Px w)))) = w
  rw [dx_zero, dx_zero, dy_zero, dy_zero, dy_neg (Py_smooth (Px_smooth hw)),
    dy_Py (Px_smooth hw), dx_neg (Px_smooth hw), dx_Px hw]
  simp

theorem part3 : ∀ f : Coeff, ContDiff ℝ ∞ f →
    (A f = 0 ∧ B f = 0 ↔ ∃ a b c d : ℂ, ∀ x y : ℝ,
      f (x, y) = a + b * x + c * y + d * ((x : ℂ)^2 + (y : ℂ)^2)) := by
  intro f hf
  have hfs : Sm f := hf
  constructor
  · rintro ⟨hA, hB⟩
    have hs := sep hfs hB
    -- x-derivatives do not depend on y
    have hdx : ∀ x y, dx f (x, y) = dx f (x, 0) := by
      intro x y
      apply dx_eq hfs.diff
      exact ((sx (hfs.diff (x, 0))).add_const (f (0, y) - f (0, 0))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by
          show f (s, y) = f (s, 0) + (f (0, y) - f (0, 0))
          rw [hs s y]; ring)
    have hdxx : ∀ x y, dx (dx f) (x, y) = dx (dx f) (x, 0) := by
      intro x y
      apply dx_eq (dx_smooth hfs).diff
      exact (sx ((dx_smooth hfs).diff (x, 0))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => hdx s y)
    have hdy : ∀ x y, dy f (x, y) = dy f (0, y) := by
      intro x y
      apply dy_eq hfs.diff
      exact ((sy (hfs.diff (0, y))).add_const (f (x, 0) - f (0, 0))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by
          show f (x, t) = f (0, t) + (f (x, 0) - f (0, 0))
          rw [hs x t]; ring)
    have hdyy : ∀ x y, dy (dy f) (x, y) = dy (dy f) (0, y) := by
      intro x y
      apply dy_eq (dy_smooth hfs).diff
      exact (sy ((dy_smooth hfs).diff (0, y))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => hdy x t)
    have hAeq : ∀ x y, dx (dx f) (x, y) = dy (dy f) (x, y) := fun x y =>
      sub_eq_zero.1 (congrFun hA (x, y))
    obtain ⟨c, hcdef⟩ : ∃ c : ℂ, c = dx (dx f) (0, 0) := ⟨_, rfl⟩
    have hcx : ∀ x, dx (dx f) (x, 0) = c := by
      intro x
      rw [hAeq, hdyy, ← hAeq]
      exact hcdef.symm
    have hcy : ∀ y, dy (dy f) (0, y) = c := by
      intro y
      rw [← hAeq, hdxx]
      exact hcdef.symm
    have hα := quad (g := fun s => f (s, 0)) (g' := fun s => dx f (s, 0)) (c := c)
      (fun s => sx (hfs.diff (s, 0)))
      (fun s => by
        have := sx ((dx_smooth hfs).diff (s, 0))
        rw [show fderiv ℝ (dx f) (s, 0) (1, 0) = dx (dx f) (s, 0) from rfl, hcx] at this
        exact this)
    have hβ := quad (g := fun t => f (0, t)) (g' := fun t => dy f (0, t)) (c := c)
      (fun t => sy (hfs.diff (0, t)))
      (fun t => by
        have := sy ((dy_smooth hfs).diff (0, t))
        rw [show fderiv ℝ (dy f) (0, t) (0, 1) = dy (dy f) (0, t) from rfl, hcy] at this
        exact this)
    refine ⟨f (0, 0), dx f (0, 0), dy f (0, 0), c / 2, fun x y => ?_⟩
    have e1 : f (x, 0) = f (0, 0) + dx f (0, 0) * x + c / 2 * ((x : ℂ) * x) := hα x
    have e2 : f (0, y) = f (0, 0) + dy f (0, 0) * y + c / 2 * ((y : ℂ) * y) := hβ y
    rw [hs x y, e1, e2]
    ring
  · rintro ⟨a, b, c, d, hfe⟩
    have hdx : ∀ x y, dx f (x, y) = b + 2 * d * x := by
      intro x y
      apply dx_eq hfs.diff
      have h := ((((hofReal x).const_mul b).const_add a).add_const (c * y)).add
        (((hofReal x).mul (hofReal x)).add_const ((y : ℂ) ^ 2) |>.const_mul d)
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · show f (s, y) = a + b * s + c * y + d * ((s : ℂ) * s + (y : ℂ) ^ 2)
        rw [hfe]
        ring
      · ring
    have hdy : ∀ x y, dy f (x, y) = c + 2 * d * y := by
      intro x y
      apply dy_eq hfs.diff
      have h := ((((hofReal y).const_mul c).const_add (a + b * x))).add
        (((hofReal y).mul (hofReal y)).const_add ((x : ℂ) ^ 2) |>.const_mul d)
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
      · show f (x, t) = a + b * x + c * t + d * ((x : ℂ) ^ 2 + (t : ℂ) * t)
        rw [hfe]
        ring
      · ring
    have hdxx : ∀ x y, dx (dx f) (x, y) = 2 * d := by
      intro x y
      apply dx_eq (dx_smooth hfs).diff
      have h := ((hofReal x).const_mul (2 * d)).const_add b
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hdx s y)).congr_deriv ?_
      ring
    have hdyy : ∀ x y, dy (dy f) (x, y) = 2 * d := by
      intro x y
      apply dy_eq (dy_smooth hfs).diff
      have h := ((hofReal y).const_mul (2 * d)).const_add c
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hdy x t)).congr_deriv ?_
      ring
    have hdxy : ∀ x y, dx (dy f) (x, y) = 0 := by
      intro x y
      apply dx_eq (dy_smooth hfs).diff
      exact (hasDerivAt_const x (c + 2 * d * y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => hdy s y)
    constructor
    · funext p
      obtain ⟨x, y⟩ := p
      show dx (dx f) (x, y) - dy (dy f) (x, y) = 0
      rw [hdxx, hdyy, sub_self]
    · funext p
      obtain ⟨x, y⟩ := p
      exact hdxy x y

theorem solution_main :
    (∀ u v : Coeff, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      (degreeTwo u v = 0 ↔ ∃ f : Coeff, ContDiff ℝ ∞ f ∧ A f = u ∧ B f = v)) ∧
    (∀ w : Coeff, ContDiff ℝ ∞ w →
      ∃ u v : Coeff, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ degreeTwo u v = w) ∧
    (∀ f : Coeff, ContDiff ℝ ∞ f →
      (A f = 0 ∧ B f = 0 ↔ ∃ a b c d : ℂ, ∀ x y : ℝ,
        f (x, y) = a + b * x + c * y + d * ((x : ℂ)^2 + (y : ℂ)^2))) :=
  ⟨part1, part2, part3⟩

end OMA.D264_265852

theorem OMA.solution : type_of% @OMA.S_mo_265852.main := OMA.D264_265852.solution_main
