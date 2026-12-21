import OMAStatements.S_mo_427459

noncomputable section

namespace P427459
open OMA.S_mo_427459 MeasureTheory Filter Topology

/-! ## Basic sets and functions -/

theorem D_open : IsOpen D := Metric.isOpen_ball

theorem mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff

theorem D_meas : MeasurableSet D := D_open.measurableSet

theorem D_nhds {z : ℂ} (hz : z ∈ D) : D ∈ 𝓝 z := D_open.mem_nhds hz

def dens (z : ℂ) : ℝ := 4 / (1 - ‖z‖ ^ 2) ^ 2

def E (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem norm_E (θ : ℝ) : ‖E θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem E_pi : E Real.pi = E (-Real.pi) := by
  simp [E, Complex.exp_mul_I]

theorem hasDerivAt_E (θ : ℝ) : HasDerivAt E (E θ * Complex.I) θ := by
  have := (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).cexp
  simp only [id_eq, id, Complex.ofReal_one, one_mul] at this
  exact this

theorem continuous_E : Continuous E := by
  unfold E; fun_prop

theorem hline (x θ : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ) * E θ) (E θ) x := by
  simpa using ((hasDerivAt_id x).ofReal_comp).mul_const (E θ)

theorem mem_line {x : ℝ} (hx : |x| < 1) (θ : ℝ) : (x : ℂ) * E θ ∈ D := by
  rw [mem_D, norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hx

theorem norm_line (x θ : ℝ) : ‖(x : ℂ) * E θ‖ = |x| := by
  rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-! ## Second derivatives and the Laplacian -/

theorem lap2 (f : ℂ → ℝ) (p : ℂ) :
    Laplacian.laplacian f p = fderiv ℝ (fderiv ℝ f) p 1 1
      + fderiv ℝ (fderiv ℝ f) p Complex.I Complex.I := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

theorem laprot (f : ℂ → ℝ) (p : ℂ) (θ : ℝ) :
    Laplacian.laplacian f p = fderiv ℝ (fderiv ℝ f) p (E θ) (E θ)
      + fderiv ℝ (fderiv ℝ f) p (E θ * Complex.I) (E θ * Complex.I) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (Complex.orthonormalBasisOneI.map (rotation (Circle.exp θ)))]
  simp [Fin.sum_univ_two, OrthonormalBasis.map_apply, Complex.coe_orthonormalBasisOneI,
    iteratedFDeriv_two_apply, rotation_apply, Circle.coe_exp, E]

theorem scal (L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (r : ℝ) (x y : ℂ) :
    L ((r : ℂ) * x) ((r : ℂ) * y) = r ^ 2 * L x y := by
  rw [← Complex.real_smul, ← Complex.real_smul, map_smul, map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem rotlap (f : ℂ → ℝ) (p c : ℂ) :
    fderiv ℝ (fderiv ℝ f) p (c * 1) (c * 1)
      + fderiv ℝ (fderiv ℝ f) p (c * Complex.I) (c * Complex.I)
      = ‖c‖ ^ 2 * Laplacian.laplacian f p := by
  have hc : c = (‖c‖ : ℂ) * E (Complex.arg c) := (Complex.norm_mul_exp_arg_mul_I c).symm
  rw [laprot f p (Complex.arg c)]
  conv_lhs => rw [hc]
  rw [mul_assoc, mul_assoc, scal, scal, mul_one]
  ring

/-- Conformal chain rule for the Laplacian. -/
theorem ccr {u : ℂ → ℝ} {φ φ1 : ℂ → ℂ} {z : ℂ} {S : Set ℂ} (hS : S ∈ 𝓝 z)
    (hu : ∀ w ∈ S, DifferentiableAt ℝ u (φ w)) (hu2 : DifferentiableAt ℝ (fderiv ℝ u) (φ z))
    (hφ : ∀ w ∈ S, HasDerivAt φ (φ1 w) w) (hφ1 : DifferentiableAt ℂ φ1 z) :
    Laplacian.laplacian (fun w => u (φ w)) z
      = ‖φ1 z‖ ^ 2 * Laplacian.laplacian u (φ z) := by
  have hR : ∀ w ∈ S, HasFDerivAt φ (φ1 w • ContinuousLinearMap.id ℝ ℂ) w := by
    intro w hw
    have := (hφ w hw).hasFDerivAt.restrictScalars ℝ
    refine this.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun x => ?_
    simp [mul_comm]
  have hfd : fderiv ℝ (fun w => u (φ w)) =ᶠ[𝓝 z]
      fun w => (fderiv ℝ u (φ w)).comp (φ1 w • ContinuousLinearMap.id ℝ ℂ) := by
    filter_upwards [hS] with w hw
    exact ((hu w hw).hasFDerivAt.comp w (hR w hw)).fderiv
  have hc : HasFDerivAt (fun w => fderiv ℝ u (φ w))
      ((fderiv ℝ (fderiv ℝ u) (φ z)).comp (φ1 z • ContinuousLinearMap.id ℝ ℂ)) z :=
    hu2.hasFDerivAt.comp z (hR z (mem_of_mem_nhds hS))
  have hd := (hφ1.hasDerivAt.hasFDerivAt.restrictScalars ℝ).smul_const
    (ContinuousLinearMap.id ℝ ℂ)
  have h2 := (hc.clm_comp hd).congr_of_eventuallyEq hfd
  have e1 : ∀ e : ℂ, fderiv ℝ (fderiv ℝ (fun w => u (φ w))) z e e
      = fderiv ℝ (fderiv ℝ u) (φ z) (φ1 z * e) (φ1 z * e)
        + fderiv ℝ u (φ z) (e * deriv φ1 z * e) := by
    intro e
    rw [h2.fderiv]
    simp [add_comm]
    try ring_nf
  rw [lap2 (fun w => u (φ w)), e1, e1, ← rotlap u (φ z) (φ1 z)]
  have hsum : (1 : ℂ) * deriv φ1 z * 1 + Complex.I * deriv φ1 z * Complex.I = 0 := by
    linear_combination (deriv φ1 z) * Complex.I_sq
  have hz := congrArg (fderiv ℝ u (φ z)) hsum
  rw [map_add, map_zero] at hz
  linarith

/-- Laplacian of a square. -/
theorem sqlap {U : ℂ → ℝ} {z : ℂ} {S : Set ℂ} (hS : S ∈ 𝓝 z)
    (hU : ∀ w ∈ S, DifferentiableAt ℝ U w) (hU2 : DifferentiableAt ℝ (fderiv ℝ U) z) :
    Laplacian.laplacian (fun w => U w * U w) z
      = 2 * (U z * Laplacian.laplacian U z)
        + 2 * (fderiv ℝ U z 1 ^ 2 + fderiv ℝ U z Complex.I ^ 2) := by
  have hfd : fderiv ℝ (fun w => U w * U w) =ᶠ[𝓝 z]
      fun w => U w • fderiv ℝ U w + U w • fderiv ℝ U w := by
    filter_upwards [hS] with w hw
    exact ((hU w hw).hasFDerivAt.mul (hU w hw).hasFDerivAt).fderiv
  have hz := (hU z (mem_of_mem_nhds hS)).hasFDerivAt
  have h2 := ((hz.smul hU2.hasFDerivAt).add (hz.smul hU2.hasFDerivAt)).congr_of_eventuallyEq hfd
  have e1 : ∀ e : ℂ, fderiv ℝ (fderiv ℝ (fun w => U w * U w)) z e e
      = 2 * (U z * fderiv ℝ (fderiv ℝ U) z e e) + 2 * (fderiv ℝ U z e) ^ 2 := by
    intro e
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  rw [lap2 (fun w => U w * U w), e1, e1, lap2 U]
  ring

/-! ## Differentiation under the integral sign -/

theorem pdi {Φ Φ' : ℝ → ℝ → ℝ} {r ρ C : ℝ} (hr : |r| < ρ)
    (hcont : ∀ x, |x| < ρ → Continuous (Φ x)) (hcont' : Continuous (Φ' r))
    (hb : ∀ x, |x| < ρ → ∀ θ, |Φ' x θ| ≤ C)
    (hd : ∀ x, |x| < ρ → ∀ θ, HasDerivAt (fun y => Φ y θ) (Φ' x θ) x) :
    HasDerivAt (fun x => ∫ θ in (-Real.pi)..Real.pi, Φ x θ)
      (∫ θ in (-Real.pi)..Real.pi, Φ' r θ) r := by
  have hs : {x : ℝ | |x| < ρ} ∈ 𝓝 r :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hr
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) hs
    (Filter.eventually_of_mem hs fun x hx => (hcont x hx).aestronglyMeasurable)
    ((hcont r hr).intervalIntegrable _ _)
    hcont'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ x hx => by
      rw [Real.norm_eq_abs]; exact hb x hx θ)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ x hx => hd x hx θ)).2

/-! ## Mean value inequality for subharmonic functions -/

section MV
variable {W : ℂ → ℝ}

theorem mv_h1 (hW : ContDiffOn ℝ 2 W D) : ContDiffOn ℝ 1 (fderiv ℝ W) D :=
  hW.fderiv_of_isOpen D_open one_add_one_eq_two.le

theorem mv_c1 (hW : ContDiffOn ℝ 2 W D) : ContinuousOn (fderiv ℝ W) D :=
  (mv_h1 hW).continuousOn

theorem mv_c2 (hW : ContDiffOn ℝ 2 W D) : ContinuousOn (fderiv ℝ (fderiv ℝ W)) D :=
  (mv_h1 hW).continuousOn_fderiv_of_isOpen D_open le_rfl

theorem mv_dW (hW : ContDiffOn ℝ 2 W D) {p : ℂ} (hp : p ∈ D) :
    HasFDerivAt W (fderiv ℝ W p) p :=
  ((hW.contDiffAt (D_nhds hp)).differentiableAt two_ne_zero).hasFDerivAt

theorem mv_d1 (hW : ContDiffOn ℝ 2 W D) {p : ℂ} (hp : p ∈ D) :
    HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) p) p :=
  (((mv_h1 hW).contDiffAt (D_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt

theorem ccomp {V : Type} [TopologicalSpace V] {g : ℂ → V} (hg : ContinuousOn g D)
    {x : ℝ} (hx : |x| < 1) : Continuous (fun θ : ℝ => g ((x : ℂ) * E θ)) :=
  hg.comp_continuous (continuous_const.mul continuous_E) (fun θ => mem_line hx θ)

theorem cl0 (hW : ContDiffOn ℝ 2 W D) {x : ℝ} (hx : |x| < 1) :
    Continuous (fun θ : ℝ => W ((x : ℂ) * E θ)) :=
  ccomp hW.continuousOn hx

theorem cl1 (hW : ContDiffOn ℝ 2 W D) {x : ℝ} (hx : |x| < 1) :
    Continuous (fun θ : ℝ => fderiv ℝ W ((x : ℂ) * E θ) (E θ)) :=
  (ccomp (mv_c1 hW) hx).clm_apply continuous_E

theorem cl2 (hW : ContDiffOn ℝ 2 W D) {x : ℝ} (hx : |x| < 1) :
    Continuous (fun θ : ℝ => fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ) (E θ)) :=
  ((ccomp (mv_c2 hW) hx).clm_apply continuous_E).clm_apply continuous_E

theorem cl3 (hW : ContDiffOn ℝ 2 W D) {x : ℝ} (hx : |x| < 1) :
    Continuous (fun θ : ℝ =>
      fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ * Complex.I) (E θ * Complex.I)) :=
  ((ccomp (mv_c2 hW) hx).clm_apply (continuous_E.mul continuous_const)).clm_apply
    (continuous_E.mul continuous_const)

theorem inK {ρ : ℝ} {x : ℝ} (hx : |x| < ρ) (θ : ℝ) :
    (x : ℂ) * E θ ∈ Metric.closedBall (0 : ℂ) ρ := by
  rw [mem_closedBall_zero_iff, norm_line]; exact hx.le

theorem K_sub {ρ : ℝ} (hρ1 : ρ < 1) : Metric.closedBall (0 : ℂ) ρ ⊆ D := fun p hp => by
  rw [mem_D]; rw [mem_closedBall_zero_iff] at hp; linarith

theorem mv_F (hW : ContDiffOn ℝ 2 W D) {ρ : ℝ} (hρ1 : ρ < 1) {x : ℝ} (hx : |x| < ρ) :
    HasDerivAt (fun y : ℝ => ∫ θ in (-Real.pi)..Real.pi, W ((y : ℂ) * E θ))
      (∫ θ in (-Real.pi)..Real.pi, fderiv ℝ W ((x : ℂ) * E θ) (E θ)) x := by
  have hlt : ∀ y : ℝ, |y| < ρ → |y| < 1 := fun y hy => by linarith
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    ((mv_c1 hW).mono (K_sub hρ1))
  refine pdi (Φ := fun y θ => W ((y : ℂ) * E θ))
    (Φ' := fun y θ => fderiv ℝ W ((y : ℂ) * E θ) (E θ)) (C := C1) hx
    (fun y hy => cl0 hW (hlt y hy)) (cl1 hW (hlt x hx)) ?_ ?_
  · intro y hy θ
    show |fderiv ℝ W ((y : ℂ) * E θ) (E θ)| ≤ C1
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_E, mul_one]
    exact hC1 _ (inK hy θ)
  · intro y hy θ
    exact (mv_dW hW (mem_line (hlt y hy) θ)).comp_hasDerivAt y (hline y θ)

theorem mv_F1 (hW : ContDiffOn ℝ 2 W D) {ρ : ℝ} (hρ1 : ρ < 1) {x : ℝ} (hx : |x| < ρ) :
    HasDerivAt (fun y : ℝ => ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ W ((y : ℂ) * E θ) (E θ))
      (∫ θ in (-Real.pi)..Real.pi, fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ) (E θ)) x := by
  have hlt : ∀ y : ℝ, |y| < ρ → |y| < 1 := fun y hy => by linarith
  have hK2 : IsCompact (Metric.closedBall (0 : ℂ) ρ ×ˢ Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hg2 : ContinuousOn (fun q : ℂ × ℂ => fderiv ℝ (fderiv ℝ W) q.1 q.2 q.2)
      (Metric.closedBall (0 : ℂ) ρ ×ˢ Metric.closedBall (0 : ℂ) 1) :=
    ((((mv_c2 hW).mono (K_sub hρ1)).comp continuousOn_fst (fun q hq => hq.1)).clm_apply
      continuousOn_snd).clm_apply continuousOn_snd
  obtain ⟨C2, hC2⟩ := hK2.exists_bound_of_continuousOn hg2
  refine pdi (Φ := fun y θ => fderiv ℝ W ((y : ℂ) * E θ) (E θ))
    (Φ' := fun y θ => fderiv ℝ (fderiv ℝ W) ((y : ℂ) * E θ) (E θ) (E θ)) (C := C2) hx
    (fun y hy => cl1 hW (hlt y hy)) (cl2 hW (hlt x hx)) ?_ ?_
  · intro y hy θ
    show |fderiv ℝ (fderiv ℝ W) ((y : ℂ) * E θ) (E θ) (E θ)| ≤ C2
    rw [← Real.norm_eq_abs]
    have hE1 : E θ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_E]
    exact hC2 ((y : ℂ) * E θ, E θ) ⟨inK hy θ, hE1⟩
  · intro y hy θ
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ W ((s : ℂ) * E θ))
        (fderiv ℝ (fderiv ℝ W) ((y : ℂ) * E θ) (E θ)) y :=
      (mv_d1 hW (mem_line (hlt y hy) θ)).comp_hasDerivAt y (hline y θ)
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ W ((s : ℂ) * E θ) (E θ))
        (fderiv ℝ (fderiv ℝ W) ((y : ℂ) * E θ) (E θ) (E θ)
          + fderiv ℝ W ((y : ℂ) * E θ) 0) y :=
      h1.clm_apply (hasDerivAt_const y (E θ))
    rw [map_zero, add_zero] at h2
    exact h2

theorem mv_T (hW : ContDiffOn ℝ 2 W D) {x : ℝ} (hx : |x| < 1) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ W ((x : ℂ) * E s) ((x : ℂ) * (E s * Complex.I)))
      (x ^ 2 * fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ * Complex.I) (E θ * Complex.I)
        - x * fderiv ℝ W ((x : ℂ) * E θ) (E θ)) θ := by
  have hp : HasDerivAt (fun s : ℝ => (x : ℂ) * E s) ((x : ℂ) * (E θ * Complex.I)) θ :=
    (hasDerivAt_E θ).const_mul (x : ℂ)
  have hv : HasDerivAt (fun s : ℝ => (x : ℂ) * (E s * Complex.I))
      ((x : ℂ) * (E θ * Complex.I * Complex.I)) θ :=
    ((hasDerivAt_E θ).mul_const Complex.I).const_mul (x : ℂ)
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ W ((x : ℂ) * E s))
      (fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) ((x : ℂ) * (E θ * Complex.I))) θ :=
    (mv_d1 hW (mem_line hx θ)).comp_hasDerivAt θ hp
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ W ((x : ℂ) * E s) ((x : ℂ) * (E s * Complex.I)))
      (fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) ((x : ℂ) * (E θ * Complex.I))
          ((x : ℂ) * (E θ * Complex.I))
        + fderiv ℝ W ((x : ℂ) * E θ) ((x : ℂ) * (E θ * Complex.I * Complex.I))) θ :=
    h1.clm_apply hv
  refine h2.congr_deriv ?_
  have e2 : (x : ℂ) * (E θ * Complex.I * Complex.I) = -((x : ℂ) * E θ) := by
    rw [mul_assoc (E θ), Complex.I_mul_I]; ring
  have e3 : ∀ L : ℂ →L[ℝ] ℝ, L (-((x : ℂ) * E θ)) = -(x * L (E θ)) := by
    intro L; rw [map_neg, ← Complex.real_smul, map_smul, smul_eq_mul]
  rw [e2, e3, scal]
  ring

theorem mv_Tint (hW : ContDiffOn ℝ 2 W D) {x : ℝ} (hx : |x| < 1) :
    ∫ θ in (-Real.pi)..Real.pi,
      (x ^ 2 * fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ * Complex.I) (E θ * Complex.I)
        - x * fderiv ℝ W ((x : ℂ) * E θ) (E θ)) = 0 := by
  have hc : Continuous (fun θ : ℝ =>
      x ^ 2 * fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ * Complex.I) (E θ * Complex.I)
        - x * fderiv ℝ W ((x : ℂ) * E θ) (E θ)) :=
    (continuous_const.mul (cl3 hW hx)).sub (continuous_const.mul (cl1 hW hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => mv_T hW hx θ)
    (hc.intervalIntegrable _ _), E_pi, sub_self]

theorem mv_pos (hW : ContDiffOn ℝ 2 W D) (hL : ∀ z ∈ D, 0 ≤ Laplacian.laplacian W z)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ 1 * (∫ θ in (-Real.pi)..Real.pi, fderiv ℝ W ((x : ℂ) * E θ) (E θ))
      + x * (∫ θ in (-Real.pi)..Real.pi, fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ) (E θ)) := by
  have hx : |x| < 1 := by rw [abs_of_pos hx0]; exact hx1
  have cA1 := cl1 hW hx
  have cA2 := cl2 hW hx
  have cT : Continuous (fun θ : ℝ =>
      x ^ 2 * fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ * Complex.I) (E θ * Complex.I)
        - x * fderiv ℝ W ((x : ℂ) * E θ) (E θ)) :=
    (continuous_const.mul (cl3 hW hx)).sub (continuous_const.mul (cl1 hW hx))
  have cA : Continuous (fun θ : ℝ => x * fderiv ℝ W ((x : ℂ) * E θ) (E θ)
      + x ^ 2 * fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ) (E θ)) :=
    (continuous_const.mul cA1).add (continuous_const.mul cA2)
  have cB1 : Continuous (fun θ : ℝ => x * fderiv ℝ W ((x : ℂ) * E θ) (E θ)) :=
    continuous_const.mul cA1
  have cB2 : Continuous (fun θ : ℝ =>
      x ^ 2 * fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ) (E θ)) :=
    continuous_const.mul cA2
  have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi,
      ((x * fderiv ℝ W ((x : ℂ) * E θ) (E θ)
        + x ^ 2 * fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ) (E θ))
      + (x ^ 2 * fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ * Complex.I) (E θ * Complex.I)
        - x * fderiv ℝ W ((x : ℂ) * E θ) (E θ))) := by
    apply intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    intro θ _
    have e : (x * fderiv ℝ W ((x : ℂ) * E θ) (E θ)
        + x ^ 2 * fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ) (E θ))
      + (x ^ 2 * fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ * Complex.I) (E θ * Complex.I)
        - x * fderiv ℝ W ((x : ℂ) * E θ) (E θ))
        = x ^ 2 * Laplacian.laplacian W ((x : ℂ) * E θ) := by
      rw [laprot W _ θ]; ring
    rw [e]
    exact mul_nonneg (sq_nonneg x) (hL _ (mem_line hx θ))
  rw [intervalIntegral.integral_add (cA.intervalIntegrable _ _) (cT.intervalIntegrable _ _),
    mv_Tint hW hx, add_zero,
    intervalIntegral.integral_add (cB1.intervalIntegrable _ _) (cB2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
  have h3 : 0 ≤ x * (1 * (∫ θ in (-Real.pi)..Real.pi, fderiv ℝ W ((x : ℂ) * E θ) (E θ))
      + x * (∫ θ in (-Real.pi)..Real.pi,
        fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ) (E θ))) := by
    have e : x * (1 * (∫ θ in (-Real.pi)..Real.pi, fderiv ℝ W ((x : ℂ) * E θ) (E θ))
      + x * (∫ θ in (-Real.pi)..Real.pi,
        fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ) (E θ)))
        = x * (∫ θ in (-Real.pi)..Real.pi, fderiv ℝ W ((x : ℂ) * E θ) (E θ))
          + x ^ 2 * (∫ θ in (-Real.pi)..Real.pi,
            fderiv ℝ (fderiv ℝ W) ((x : ℂ) * E θ) (E θ) (E θ)) := by ring
    rw [e]; exact hnn
  exact (mul_nonneg_iff_of_pos_left hx0).1 h3

/-- Mean value inequality for subharmonic functions. -/
theorem mvi (hW : ContDiffOn ℝ 2 W D)
    (hL : ∀ z ∈ D, 0 ≤ Laplacian.laplacian W z) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    2 * Real.pi * W 0 ≤ ∫ θ in (-Real.pi)..Real.pi, W ((r : ℂ) * E θ) := by
  set ρ : ℝ := (1 + r) / 2 with hρ
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hrρ : r < ρ := by rw [hρ]; linarith
  have hrange : ∀ y ∈ Set.Icc (0 : ℝ) r, |y| < ρ := fun y hy => by
    rw [abs_of_nonneg hy.1]; linarith [hy.2]
  have hH : ∀ y ∈ Set.Icc (0 : ℝ) r, HasDerivAt
      (fun y : ℝ => y * ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ W ((y : ℂ) * E θ) (E θ))
      (1 * (∫ θ in (-Real.pi)..Real.pi, fderiv ℝ W ((y : ℂ) * E θ) (E θ))
        + y * (∫ θ in (-Real.pi)..Real.pi,
          fderiv ℝ (fderiv ℝ W) ((y : ℂ) * E θ) (E θ) (E θ))) y :=
    fun y hy => (hasDerivAt_id' y).mul (mv_F1 hW hρ1 (hrange y hy))
  have hHmono : MonotoneOn
      (fun y : ℝ => y * ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ W ((y : ℂ) * E θ) (E θ))
      (Set.Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
    · intro y hy
      exact (hH y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hH y (Set.Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hH y (Set.Ioo_subset_Icc_self hy)).deriv]
      exact mv_pos hW hL hy.1 (by linarith [hy.2])
  have hF1nn : ∀ y ∈ Set.Ioo (0 : ℝ) r,
      0 ≤ ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ W ((y : ℂ) * E θ) (E θ) := by
    intro y hy
    have := hHmono (Set.left_mem_Icc.2 hr0) (Set.Ioo_subset_Icc_self hy) hy.1.le
    simp only [zero_mul] at this
    exact (mul_nonneg_iff_of_pos_left hy.1).1 this
  have hFmono : MonotoneOn (fun y : ℝ => ∫ θ in (-Real.pi)..Real.pi, W ((y : ℂ) * E θ))
      (Set.Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
    · intro y hy
      exact (mv_F hW hρ1 (hrange y hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (mv_F hW hρ1 (hrange y (Set.Ioo_subset_Icc_self hy))).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(mv_F hW hρ1 (hrange y (Set.Ioo_subset_Icc_self hy))).deriv]
      exact hF1nn y hy
  have hmono := hFmono (Set.left_mem_Icc.2 hr0) (Set.right_mem_Icc.2 hr0) hr0
  have h0 : (∫ θ in (-Real.pi)..Real.pi, W (((0 : ℝ) : ℂ) * E θ)) = 2 * Real.pi * W 0 := by
    simp only [Complex.ofReal_zero, zero_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only at hmono
  linarith

end MV

/-! ## The Möbius automorphisms of the disk -/

def mob (a z : ℂ) : ℂ := (z + a) / (1 + (starRingEnd ℂ) a * z)

def mob1 (a z : ℂ) : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + (starRingEnd ℂ) a * z) ^ 2

theorem q_ne {a z : ℂ} (ha : a ∈ D) (hz : z ∈ D) : 1 + (starRingEnd ℂ) a * z ≠ 0 := by
  rw [mem_D] at ha hz
  intro h
  have h1 : (starRingEnd ℂ) a * z = -1 := by linear_combination h
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_conj, norm_neg, norm_one] at h2
  nlinarith [norm_nonneg a, norm_nonneg z]

theorem mob_poly (a z : ℂ) :
    ‖1 + (starRingEnd ℂ) a * z‖ ^ 2 - ‖z + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

theorem mob_id {a z : ℂ} (ha : a ∈ D) (hz : z ∈ D) :
    1 - ‖mob a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + (starRingEnd ℂ) a * z‖ ^ 2 := by
  have hq := q_ne ha hz
  rw [mob, norm_div, div_pow, one_sub_div (pow_ne_zero 2 (norm_ne_zero_iff.2 hq)), mob_poly]

theorem mob_mem {a z : ℂ} (ha : a ∈ D) (hz : z ∈ D) : mob a z ∈ D := by
  have hq := q_ne ha hz
  have h := mob_id ha hz
  rw [mem_D] at ha hz ⊢
  have hA : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hZ : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hQ : 0 < ‖1 + (starRingEnd ℂ) a * z‖ ^ 2 := by positivity
  have : 0 < 1 - ‖mob a z‖ ^ 2 := by rw [h]; positivity
  nlinarith [norm_nonneg (mob a z)]

theorem mob_zero (a : ℂ) : mob a 0 = a := by simp [mob]

theorem hasDerivAt_mob {a w : ℂ} (ha : a ∈ D) (hw : w ∈ D) :
    HasDerivAt (mob a) (mob1 a w) w := by
  have hq := q_ne ha hw
  have h := ((hasDerivAt_id' w).add_const a).div
    (((hasDerivAt_id' w).const_mul ((starRingEnd ℂ) a)).const_add 1) hq
  have hm : a * (starRingEnd ℂ) a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine h.congr_deriv ?_
  rw [mob1]
  congr 1
  push_cast at hm ⊢
  linear_combination (-1 : ℂ) * hm

theorem mob1_diff {a z : ℂ} (ha : a ∈ D) (hz : z ∈ D) : DifferentiableAt ℂ (mob1 a) z := by
  have hq := q_ne ha hz
  unfold mob1
  exact DifferentiableAt.div (differentiableAt_const _) (by fun_prop) (pow_ne_zero 2 hq)

theorem mob_diffOn {a : ℂ} (ha : a ∈ D) : DifferentiableOn ℂ (mob a) D :=
  fun z hz => (hasDerivAt_mob ha hz).differentiableAt.differentiableWithinAt

theorem mob_contDiffOn {a : ℂ} (ha : a ∈ D) (n : WithTop ℕ∞) : ContDiffOn ℝ n (mob a) D :=
  ((mob_diffOn ha).contDiffOn D_open).restrict_scalars ℝ

theorem mob_inj {a : ℂ} (ha : a ∈ D) : Set.InjOn (mob a) D := by
  intro z1 hz1 z2 hz2 h
  have hq1 := q_ne ha hz1
  have hq2 := q_ne ha hz2
  unfold mob at h
  rw [div_eq_div_iff hq1 hq2] at h
  have hm : a * (starRingEnd ℂ) a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : (z1 - z2) * (1 - a * (starRingEnd ℂ) a) = 0 := by linear_combination h
  rw [hm] at h3
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exfalso
    rw [mem_D] at ha
    have : (1 : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := sub_eq_zero.1 h4
    have h5 : (1 : ℝ) = ‖a‖ ^ 2 := by exact_mod_cast this
    nlinarith [norm_nonneg a]

theorem det_smul_id (c : ℂ) : (c • ContinuousLinearMap.id ℝ ℂ).det = Complex.normSq c := by
  rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
  show LinearMap.det ((c • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = _
  congr 1

theorem dens_mob {a z : ℂ} (ha : a ∈ D) (hz : z ∈ D) :
    |(mob1 a z • ContinuousLinearMap.id ℝ ℂ).det| * dens (mob a z) = dens z := by
  have hq := q_ne ha hz
  have hid := mob_id ha hz
  rw [mem_D] at ha hz
  have hA : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hZ : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hQ : 0 < ‖1 + (starRingEnd ℂ) a * z‖ := norm_pos_iff.2 hq
  have hn : ‖mob1 a z‖ = (1 - ‖a‖ ^ 2) / ‖1 + (starRingEnd ℂ) a * z‖ ^ 2 := by
    rw [mob1, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hA.le]
  rw [det_smul_id, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _), hn, dens, dens, hid]
  have hA' : (1 - ‖a‖ ^ 2) ≠ 0 := hA.ne'
  have hZ' : (1 - ‖z‖ ^ 2) ≠ 0 := hZ.ne'
  have hQ' : ‖1 + (starRingEnd ℂ) a * z‖ ≠ 0 := hQ.ne'
  field_simp

/-- Möbius invariance of the hyperbolic integral (one inequality). -/
theorem cov {a : ℂ} (ha : a ∈ D) (v : ℂ → ℝ) :
    ∫⁻ z in D, ENNReal.ofReal (dens z) * ENNReal.ofReal (v (mob a z))
      ≤ ∫⁻ z in D, ENNReal.ofReal (dens z) * ENNReal.ofReal (v z) := by
  have hf' : ∀ z ∈ D, HasFDerivWithinAt (mob a) (mob1 a z • ContinuousLinearMap.id ℝ ℂ) D z := by
    intro z hz
    have := (hasDerivAt_mob ha hz).hasFDerivAt.restrictScalars ℝ
    refine (this.congr_fderiv ?_).hasFDerivWithinAt
    refine ContinuousLinearMap.ext fun x => ?_
    simp [mul_comm]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume D_meas hf' (mob_inj ha)
    (fun w => ENNReal.ofReal (dens w) * ENNReal.ofReal (v w))
  calc ∫⁻ z in D, ENNReal.ofReal (dens z) * ENNReal.ofReal (v (mob a z))
      = ∫⁻ z in D, ENNReal.ofReal |(mob1 a z • ContinuousLinearMap.id ℝ ℂ).det|
          * (ENNReal.ofReal (dens (mob a z)) * ENNReal.ofReal (v (mob a z))) := by
        apply setLIntegral_congr_fun D_meas
        intro z hz
        beta_reduce
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), dens_mob ha hz]
    _ = ∫⁻ z in mob a '' D, ENNReal.ofReal (dens z) * ENNReal.ofReal (v z) := h.symm
    _ ≤ ∫⁻ z in D, ENNReal.ofReal (dens z) * ENNReal.ofReal (v z) :=
        lintegral_mono_set (fun _ ⟨z, hz, e⟩ => e ▸ mob_mem ha hz)

/-! ## Radial integrals -/

theorem lint_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have hint : IntegrableOn f (Set.Ioo a b) :=
    (hf.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo a b)] f :=
    (ae_restrict_iff' measurableSet_Ioo).2
      (Filter.Eventually.of_forall fun x hx => h0 x (Set.Ioo_subset_Icc_self hx))
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hint hnn]

theorem rad_top {K : ℝ} (hK : 0 < K) :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (K * (2 * r / (1 - r ^ 2) ^ 2)) = ⊤ := by
  by_contra hne
  set L := ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (K * (2 * r / (1 - r ^ 2) ^ 2))
  have hsq : ∀ r : ℝ, |r| < 1 → 1 - r ^ 2 ≠ 0 := by
    intro r hr
    have : r ^ 2 < 1 := by
      have := abs_nonneg r
      rw [← sq_abs]; nlinarith
    linarith
  have hder : ∀ r : ℝ, |r| < 1 →
      HasDerivAt (fun r => K * (1 - r ^ 2)⁻¹) (K * (2 * r / (1 - r ^ 2) ^ 2)) r := by
    intro r hr
    have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_sub 1
    have := (h1.inv (hsq r hr)).const_mul K
    refine this.congr_deriv ?_
    ring
  have hbound : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → K * (1 - ρ ^ 2)⁻¹ - K ≤ L.toReal := by
    intro ρ h0 h1
    have hab : ∀ x ∈ Set.Icc (0 : ℝ) ρ, |x| < 1 := fun x hx => by
      rw [abs_of_nonneg hx.1]; linarith [hx.2]
    have hcont : ContinuousOn (fun r : ℝ => K * (2 * r / (1 - r ^ 2) ^ 2)) (Set.Icc 0 ρ) :=
      fun x hx => by
        apply ContinuousAt.continuousWithinAt
        apply ContinuousAt.mul continuousAt_const
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        exact pow_ne_zero 2 (hsq x (hab x hx))
    have hI := lint_Ioo h0.le hcont (fun x hx =>
      mul_nonneg hK.le (div_nonneg (by linarith [hx.1]) (sq_nonneg _)))
    have hval : ∫ x in (0 : ℝ)..ρ, K * (2 * x / (1 - x ^ 2) ^ 2) = K * (1 - ρ ^ 2)⁻¹ - K := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => K * (1 - r ^ 2)⁻¹)
        (fun x hx => hder x (by
          rw [Set.uIcc_of_le h0.le] at hx; exact hab x hx))
        (hcont.intervalIntegrable_of_Icc h0.le)]
      simp
    have hle : ∫⁻ r in Set.Ioo (0 : ℝ) ρ, ENNReal.ofReal (K * (2 * r / (1 - r ^ 2) ^ 2)) ≤ L :=
      lintegral_mono_set (Set.Ioo_subset_Ioo_right h1.le)
    rw [hI, hval] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal hne).1 hle
  set M : ℝ := 2 * L.toReal / K + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 2 * L.toReal / K := by positivity
    linarith
  set ρ : ℝ := Real.sqrt (1 - 1 / (M + 1)) with hρ
  have hin : 0 < 1 - 1 / (M + 1) := by
    have : 1 / (M + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hin
  have hρsq : ρ ^ 2 = 1 - 1 / (M + 1) := Real.sq_sqrt hin.le
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.sqrt_lt' one_pos]
    have : 0 < 1 / (M + 1) := by positivity
    linarith
  have hb := hbound ρ hρ0 hρ1
  rw [hρsq] at hb
  have e : (1 - (1 - 1 / (M + 1)))⁻¹ = M + 1 := by
    rw [sub_sub_cancel, one_div, inv_inv]
  rw [e, hM] at hb
  have hK' : K ≠ 0 := hK.ne'
  have : K * (2 * L.toReal / K + 1 + 1) - K = 2 * L.toReal + K := by
    field_simp
    ring
  rw [this] at hb
  have := ENNReal.toReal_nonneg (a := L)
  linarith

/-- The hyperbolic integral of a function whose circle averages are bounded below
by a positive constant is infinite. -/
theorem polar_top {G : ℂ → ℝ} (hG : ContinuousOn G D) (hG0 : ∀ z ∈ D, 0 ≤ G z) {c : ℝ}
    (hc : 0 < c)
    (hmv : ∀ r : ℝ, 0 ≤ r → r < 1 → 2 * Real.pi * c ≤ ∫ θ in (-Real.pi)..Real.pi, G (r * E θ)) :
    ∫⁻ z in D, ENNReal.ofReal (dens z) * ENNReal.ofReal (G z) = ⊤ := by
  classical
  set g : ℂ → ENNReal := D.indicator (fun z => ENNReal.ofReal (dens z) * ENNReal.ofReal (G z))
    with hg
  have hdm : Measurable dens :=
    measurable_const.div (by fun_prop : Continuous fun z : ℂ => (1 - ‖z‖ ^ 2) ^ 2).measurable
  have hGm : Measurable (D.piecewise G 0) :=
    ContinuousOn.measurable_piecewise hG continuousOn_const D_meas
  have hgm : Measurable g := by
    have h2 : Measurable (fun z => ENNReal.ofReal (dens z) * ENNReal.ofReal (D.piecewise G 0 z)) :=
      (ENNReal.measurable_ofReal.comp hdm).mul (ENNReal.measurable_ofReal.comp hGm)
    convert h2.indicator D_meas using 1
    ext z
    by_cases hz : z ∈ D
    · simp [hg, Set.indicator_apply, Set.piecewise, hz]
    · simp [hg, Set.indicator_apply, hz]
  rw [← lintegral_indicator D_meas, ← Complex.lintegral_comp_polarCoord_symm]
  apply eq_top_iff.2
  have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    intro p hp
    rw [polarCoord_target]
    exact ⟨Set.Ioo_subset_Ioi_self hp.1, hp.2⟩
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p)) := by
    have hc : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      have : (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
          = fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) := by
        funext p; exact Complex.polarCoord_symm_apply p
      rw [this]
      fun_prop
    exact (ENNReal.measurable_ofReal.comp measurable_fst).smul (hgm.comp hc.measurable)
  calc (⊤ : ENNReal)
      = ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * Real.pi * c * (2 * r / (1 - r ^ 2) ^ 2)) :=
        (rad_top (mul_pos (mul_pos four_pos Real.pi_pos) hc)).symm
    _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r, θ).1 • g (Complex.polarCoord.symm (r, θ)) := by
        apply lintegral_mono_ae
        refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall ?_)
        intro r hr
        have hr1 : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
        have hpt : ∀ θ : ℝ, ENNReal.ofReal (r, θ).1 • g (Complex.polarCoord.symm (r, θ))
            = ENNReal.ofReal (r * dens (r : ℂ)) * ENNReal.ofReal (G ((r : ℂ) * E θ)) := by
          intro θ
          have hp : Complex.polarCoord.symm (r, θ) = (r : ℂ) * E θ := by
            simp [Complex.polarCoord_symm_apply, E, Complex.exp_mul_I]
          have hd : dens ((r : ℂ) * E θ) = dens (r : ℂ) := by
            simp only [dens, norm_line, Complex.norm_real, Real.norm_eq_abs]
          rw [hp, hg, Set.indicator_of_mem (mem_line hr1 θ)]
          beta_reduce
          rw [hd, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hr.1.le]
        have hcg : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (r, θ).1 • g (Complex.polarCoord.symm (r, θ))
            = ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (r * dens (r : ℂ)) * ENNReal.ofReal (G ((r : ℂ) * E θ)) :=
          lintegral_congr (fun θ => hpt θ)
        rw [hcg]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hcont : Continuous (fun θ => G ((r : ℂ) * E θ)) :=
          hG.comp_continuous (continuous_const.mul continuous_E) (fun θ => mem_line hr1 θ)
        have hdpos : 0 < dens (r : ℂ) := by
          unfold dens
          have : 0 < 1 - ‖(r : ℂ)‖ ^ 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith [hr.1, hr.2]
          positivity
        have hnn : 0 ≤ r * dens (r : ℂ) := mul_nonneg hr.1.le hdpos.le
        rw [lint_Ioo (by linarith [Real.pi_pos]) hcont.continuousOn
          (fun θ _ => hG0 _ (mem_line hr1 θ)), ← ENNReal.ofReal_mul hnn]
        apply ENNReal.ofReal_le_ofReal
        have hm := hmv r hr.1.le hr.2
        have hdr : dens (r : ℂ) = 4 / (1 - r ^ 2) ^ 2 := by
          simp only [dens, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [hdr]
        have hpos : 0 ≤ r * (4 / (1 - r ^ 2) ^ 2) := mul_nonneg hr.1.le (by positivity)
        have e : 4 * Real.pi * c * (2 * r / (1 - r ^ 2) ^ 2)
            = r * (4 / (1 - r ^ 2) ^ 2) * (2 * Real.pi * c) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left hm hpos
    _ = ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p) := by
        rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas.aemeasurable]
    _ ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p) :=
        lintegral_mono_set hsub

/-! ## Uniqueness of square-integrable solutions -/

theorem key (μ : ℝ) (u : ℂ → ℝ) (hu : ContDiffOn ℝ 2 u D) (hL : MemLp u 2 hypVol)
    (he : ∀ z ∈ D, hypLap u z = μ ^ 2 * u z) : ∀ a ∈ D, u a = 0 := by
  intro a ha
  by_contra hne
  have hdm : Measurable dens :=
    measurable_const.div (by fun_prop : Continuous fun z : ℂ => (1 - ‖z‖ ^ 2) ^ 2).measurable
  have hfin : ∫⁻ z in D, ENNReal.ofReal (dens z) * ENNReal.ofReal (u z * u z) < ⊤ := by
    have h1 := hL.integrable_sq.lintegral_lt_top
    unfold hypVol at h1
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (f := fun z : ℂ => ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2)) (ENNReal.measurable_ofReal.comp hdm)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    simpa [dens, sq, Pi.mul_apply] using h1
  have hφD : ∀ z ∈ D, mob a z ∈ D := fun z hz => mob_mem ha hz
  have hUc : ContDiffOn ℝ 2 (fun z => u (mob a z)) D :=
    hu.comp (mob_contDiffOn ha 2) (fun z hz => hφD z hz)
  have hWc : ContDiffOn ℝ 2 (fun z => u (mob a z) * u (mob a z)) D := hUc.mul hUc
  have hUΔ : ∀ z ∈ D,
      0 ≤ u (mob a z) * Laplacian.laplacian (fun w => u (mob a w)) z := by
    intro z hz
    have hz' := hφD z hz
    have hcu : ContDiffAt ℝ 2 u (mob a z) := hu.contDiffAt (D_nhds hz')
    rw [ccr (S := D) (D_nhds hz)
      (fun w hw => (hu.contDiffAt (D_nhds (hφD w hw))).differentiableAt two_ne_zero)
      ((hcu.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero)
      (fun w hw => hasDerivAt_mob ha hw) (mob1_diff ha hz)]
    have h3 := he _ hz'
    unfold hypLap at h3
    have hp := mem_D.1 hz'
    have hpos : 0 < (1 - ‖mob a z‖ ^ 2) ^ 2 / 4 := by
      have : 0 < 1 - ‖mob a z‖ ^ 2 := by nlinarith [norm_nonneg (mob a z)]
      positivity
    have h4 : (1 - ‖mob a z‖ ^ 2) ^ 2 / 4 * (u (mob a z) * Laplacian.laplacian u (mob a z))
        = μ ^ 2 * (u (mob a z)) ^ 2 := by
      linear_combination (u (mob a z)) * h3
    have h5 : 0 ≤ u (mob a z) * Laplacian.laplacian u (mob a z) := by
      by_contra hneg
      push_neg at hneg
      have := mul_neg_of_pos_of_neg hpos hneg
      nlinarith [mul_nonneg (sq_nonneg μ) (sq_nonneg (u (mob a z)))]
    have e : u (mob a z) * (‖mob1 a z‖ ^ 2 * Laplacian.laplacian u (mob a z))
        = ‖mob1 a z‖ ^ 2 * (u (mob a z) * Laplacian.laplacian u (mob a z)) := by ring
    rw [e]
    exact mul_nonneg (sq_nonneg _) h5
  have hWΔ : ∀ z ∈ D,
      0 ≤ Laplacian.laplacian (fun w => u (mob a w) * u (mob a w)) z := by
    intro z hz
    have hcU : ContDiffAt ℝ 2 (fun w => u (mob a w)) z := hUc.contDiffAt (D_nhds hz)
    have hs := sqlap (U := fun w => u (mob a w)) (S := D) (D_nhds hz)
      (fun w hw => (hUc.contDiffAt (D_nhds hw)).differentiableAt two_ne_zero)
      ((hcU.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero)
    beta_reduce at hs
    rw [hs]
    have := hUΔ z hz
    nlinarith [sq_nonneg (fderiv ℝ (fun w => u (mob a w)) z 1),
      sq_nonneg (fderiv ℝ (fun w => u (mob a w)) z Complex.I)]
  have hmv : ∀ r : ℝ, 0 ≤ r → r < 1 → 2 * Real.pi * (u a * u a)
      ≤ ∫ θ in (-Real.pi)..Real.pi, u (mob a (r * E θ)) * u (mob a (r * E θ)) := by
    intro r h0 h1
    have := mvi hWc hWΔ h0 h1
    rw [mob_zero] at this
    exact this
  have htop := polar_top (G := fun w => u (mob a w) * u (mob a w)) hWc.continuousOn
    (fun z _ => mul_self_nonneg _) (mul_self_pos.2 hne) hmv
  have hle := cov ha (fun w => u w * u w)
  beta_reduce at htop hle
  have h6 := hle.trans_lt hfin
  rw [htop] at h6
  exact lt_irrefl _ h6

/-! ## The non-square-integrable eigenfunction -/

def cay (z : ℂ) : ℂ := (1 + z) / (1 - z)

theorem one_sub_ne {z : ℂ} (hz : z ∈ D) : 1 - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  rw [mem_D, this, norm_one] at hz
  exact lt_irrefl _ hz

theorem cay_re (z : ℂ) : (cay z).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  rw [cay, Complex.div_re, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im]
  rw [← add_div, Complex.normSq_apply z]
  congr 1
  ring

theorem cay_re_pos {z : ℂ} (hz : z ∈ D) : 0 < (cay z).re := by
  rw [cay_re]
  have h1 := one_sub_ne hz
  rw [mem_D] at hz
  have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have : 0 < ‖1 - z‖ := norm_pos_iff.2 h1
  positivity

theorem hasDerivAt_cay {w : ℂ} (hw : w ∈ D) :
    HasDerivAt cay (2 / (1 - w) ^ 2) w := by
  have h := ((hasDerivAt_id' w).const_add 1).div ((hasDerivAt_id' w).const_sub 1) (one_sub_ne hw)
  refine h.congr_deriv ?_
  ring

theorem cay1_diff {z : ℂ} (hz : z ∈ D) :
    DifferentiableAt ℂ (fun w : ℂ => 2 / (1 - w) ^ 2) z :=
  DifferentiableAt.div (differentiableAt_const _) (by fun_prop) (pow_ne_zero 2 (one_sub_ne hz))

theorem cay_diffOn : DifferentiableOn ℂ cay D :=
  fun z hz => (hasDerivAt_cay hz).differentiableAt.differentiableWithinAt

theorem cay_contDiffOn (n : WithTop ℕ∞) : ContDiffOn ℝ n cay D :=
  (cay_diffOn.contDiffOn D_open).restrict_scalars ℝ

theorem hasFDerivAt_rpow_re (t : ℝ) {v : ℂ} (hv : 0 < v.re) :
    HasFDerivAt (fun v : ℂ => v.re ^ t) ((t * v.re ^ (t - 1)) • Complex.reCLM) v :=
  (Real.hasDerivAt_rpow_const (Or.inl hv.ne')).comp_hasFDerivAt v Complex.reCLM.hasFDerivAt

theorem rpow_re_d2 (t : ℝ) {w : ℂ} (hw : 0 < w.re) :
    HasFDerivAt (fderiv ℝ (fun v : ℂ => v.re ^ t))
      (((t * ((t - 1) * w.re ^ (t - 1 - 1))) • Complex.reCLM).smulRight Complex.reCLM) w := by
  have hfd : fderiv ℝ (fun v : ℂ => v.re ^ t) =ᶠ[𝓝 w]
      fun v => (t * v.re ^ (t - 1)) • Complex.reCLM := by
    filter_upwards [(Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hw] with v hv
    exact (hasFDerivAt_rpow_re t hv).fderiv
  have h2 := ((((Real.hasDerivAt_rpow_const (p := t - 1) (Or.inl hw.ne')).const_mul t).comp_hasFDerivAt
    w Complex.reCLM.hasFDerivAt).smul_const Complex.reCLM)
  exact h2.congr_of_eventuallyEq hfd

theorem lapk (t : ℝ) {w : ℂ} (hw : 0 < w.re) :
    Laplacian.laplacian (fun v : ℂ => v.re ^ t) w = t * (t - 1) * w.re ^ (t - 2) := by
  rw [lap2, (rpow_re_d2 t hw).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    Complex.reCLM_apply, Complex.one_re, Complex.I_re, smul_eq_mul]
  rw [show t - 1 - 1 = t - 2 by ring]
  ring

theorem h_contDiffOn (t : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun z => (cay z).re ^ t) D := by
  intro z hz
  have hk : ContDiffAt ℝ n (fun v : ℂ => v.re ^ t) (cay z) :=
    (Real.contDiffAt_rpow_const_of_ne (cay_re_pos hz).ne').comp (cay z)
      Complex.reCLM.contDiff.contDiffAt
  exact hk.comp_contDiffWithinAt z (cay_contDiffOn n z hz)

theorem h_eig (μ t : ℝ) (hts : t * (t - 1) = μ ^ 2) {z : ℂ} (hz : z ∈ D) :
    hypLap (fun z => (cay z).re ^ t) z = μ ^ 2 * (cay z).re ^ t := by
  unfold hypLap
  have hc := ccr (u := fun v : ℂ => v.re ^ t) (φ := cay) (S := D) (D_nhds hz)
    (fun w hw => (hasFDerivAt_rpow_re t (cay_re_pos hw)).differentiableAt)
    (rpow_re_d2 t (cay_re_pos hz)).differentiableAt
    (fun w hw => hasDerivAt_cay hw) (cay1_diff hz)
  beta_reduce at hc
  rw [hc, lapk t (cay_re_pos hz)]
  have hP := cay_re_pos hz
  have h1 := one_sub_ne hz
  have hn : ‖(2 : ℂ) / (1 - z) ^ 2‖ = 2 / ‖1 - z‖ ^ 2 := by
    rw [norm_div, norm_pow]; norm_num
  have hPt : (cay z).re ^ t = (cay z).re ^ (2 : ℕ) * (cay z).re ^ (t - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hP]
    congr 1
    push_cast
    ring
  rw [hn, hPt, ← hts, cay_re]
  have hN : ‖1 - z‖ ≠ 0 := norm_ne_zero_iff.2 h1
  field_simp
  ring

end P427459

open OMA.S_mo_427459 P427459 in
theorem OMA.solution : type_of% @OMA.S_mo_427459.main := by
  intro μ κ
  refine ⟨fun f₁ f₂ h1 h2 m1 m2 e1 e2 z hz => ?_, ?_⟩
  · have heq : ∀ w ∈ D, hypLap (fun w => f₁ w - f₂ w) w = μ ^ 2 * (f₁ w - f₂ w) := by
      intro w hw
      have c1 := h1.contDiffAt (D_nhds hw)
      have c2 := h2.contDiffAt (D_nhds hw)
      have q1 := e1 w hw
      have q2 := e2 w hw
      unfold hypLap at q1 q2 ⊢
      show (1 - ‖w‖ ^ 2) ^ 2 / 4 * Laplacian.laplacian (f₁ - f₂) w = μ ^ 2 * (f₁ w - f₂ w)
      rw [c1.laplacian_sub c2]
      linear_combination q1 - q2
    have hk : f₁ z - f₂ z = 0 := key μ (fun w => f₁ w - f₂ w) (h1.sub h2) (m1.sub m2) heq z hz
    linarith
  · obtain ⟨t, hts⟩ : ∃ t : ℝ, t * (t - 1) = μ ^ 2 := ⟨(1 + Real.sqrt (1 + 4 * μ ^ 2)) / 2, by
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 4 * μ ^ 2 by positivity)
      linear_combination hs / 4⟩
    have h0 : (cay 0).re ^ t = 1 := by simp [cay]
    refine ⟨fun z => (cay z).re ^ t, h_contDiffOn t _, ⟨0, mem_D.2 (by simp), by
      show (cay 0).re ^ t ≠ 0
      rw [h0]; exact one_ne_zero⟩, ?_, fun z hz => h_eig μ t hts hz, ?_⟩
    · intro hm
      have h7 : (cay 0).re ^ t = 0 :=
        key μ _ (h_contDiffOn t 2) hm (fun z hz => h_eig μ t hts hz) 0 (mem_D.2 (by simp))
      rw [h0] at h7
      exact one_ne_zero h7
    · intro f hf hfe s z hz
      have c1 := hf.contDiffAt (D_nhds hz)
      have c2 : ContDiffAt ℝ 2 (fun z => (cay z).re ^ t) z :=
        (h_contDiffOn t 2).contDiffAt (D_nhds hz)
      have c3 : ContDiffAt ℝ 2 (s • (fun z => (cay z).re ^ t)) z := c2.const_smul s
      have q1 := hfe z hz
      have q2 := h_eig μ t hts hz
      unfold hypLap at q1 q2 ⊢
      show (1 - ‖z‖ ^ 2) ^ 2 / 4 * Laplacian.laplacian
        (f + s • (fun z => (cay z).re ^ t)) z = _
      rw [c1.laplacian_add c3, InnerProductSpace.laplacian_smul s c2]
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at *
      linear_combination q1 + s * q2
