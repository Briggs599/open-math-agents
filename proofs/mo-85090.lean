import OMAStatements.S_mo_85090
import Mathlib

/-! ## No retraction of a ball onto its boundary sphere

The proof compares volumes. For a smooth map `s` into the unit sphere that is radial near the
boundary, the maps `x + t (s x - x)` are bijections of the ball for small `t`, so the integral of
their Jacobian determinant is the volume of the ball. This integral is a polynomial in `t`, and at
`t = 1` the determinant vanishes identically. -/

namespace NoRetract

open MeasureTheory Metric Set Filter Topology Polynomial
open scoped ContDiff NNReal RealInnerProductSpace

section interpolation

theorem lag (N : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ c t : Fin (N + 1) → ℝ,
    (∀ i, 0 ≤ t i ∧ t i ≤ ε) ∧
    ∀ P : ℝ[X], P.natDegree ≤ N → P.eval 1 = ∑ i, c i * P.eval (t i) := by
  classical
  let v : Fin (N + 1) → ℝ := fun i => ε * ((i : ℕ) : ℝ) / ((N : ℝ) + 1)
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinj : Function.Injective v := by
    intro i j h
    have h1 : ε * ((i : ℕ) : ℝ) / ((N : ℝ) + 1) = ε * ((j : ℕ) : ℝ) / ((N : ℝ) + 1) := h
    have h2 : ε * ((i : ℕ) : ℝ) = ε * ((j : ℕ) : ℝ) := by
      have h3 := congrArg (fun z => z * ((N : ℝ) + 1)) h1
      simpa only [div_mul_cancel₀ _ hN.ne'] using h3
    have h4 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := mul_left_cancel₀ hε.ne' h2
    exact Fin.ext (Nat.cast_injective h4)
  refine ⟨fun i => (Lagrange.basis Finset.univ v i).eval 1, v, fun i => ⟨?_, ?_⟩, fun P hP => ?_⟩
  · have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (mul_nonneg hε.le this) hN.le
  · have h5 : ((i : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
    show ε * ((i : ℕ) : ℝ) / ((N : ℝ) + 1) ≤ ε
    rw [div_le_iff₀ hN]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  · have hd : P.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      refine lt_of_le_of_lt degree_le_natDegree ?_
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP)
    have h := congrArg (fun p : ℝ[X] => p.eval 1)
      (Lagrange.eq_interpolate (s := Finset.univ) (v := v) (f := P) hinj.injOn hd)
    rw [Lagrange.interpolate_apply] at h
    refine h.trans ?_
    show Polynomial.eval 1 (∑ i, C (P.eval (v i)) * Lagrange.basis Finset.univ v i) = _
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_poly (A : E →L[ℝ] E) : ∃ P : ℝ[X], P.natDegree ≤ Module.finrank ℝ E ∧
    ∀ t : ℝ, P.eval t = (ContinuousLinearMap.id ℝ E + t • A).det := by
  classical
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  let M₀ := LinearMap.toMatrix b b (LinearMap.id : E →ₗ[ℝ] E)
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + M₀.map C), ?_, fun t => ?_⟩
  · have h := natDegree_det_X_add_C_le M M₀
    rwa [Fintype.card_fin] at h
  · have h1 : Polynomial.eval t (Matrix.det ((X : ℝ[X]) • M.map C + M₀.map C)) =
        Matrix.det (t • M + M₀) := by
      have h2 := RingHom.map_det (Polynomial.evalRingHom t) ((X : ℝ[X]) • M.map C + M₀.map C)
      refine h2.trans (congrArg Matrix.det ?_)
      ext i j
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]
      exact mul_comm _ _
    have h3 : t • M + M₀ = LinearMap.toMatrix b b (t • (A : E →ₗ[ℝ] E) + LinearMap.id) := by
      rw [map_add, map_smul]
    rw [h1, h3, LinearMap.det_toMatrix]
    show _ = LinearMap.det ((ContinuousLinearMap.id ℝ E + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E)
    refine congrArg LinearMap.det ?_
    ext x
    simp [add_comm]

theorem det_pos (A : E →L[ℝ] E) (t : ℝ) (ht : 0 ≤ t) (h : t * ‖A‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ E + t • A).det := by
  by_contra hc
  obtain ⟨P, -, hP⟩ := det_poly A
  have h0 : P.eval 0 = 1 := by
    rw [hP, zero_smul, add_zero]
    show LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
    exact LinearMap.det_id
  have h1 : (0 : ℝ) ∈ Icc (P.eval t) (P.eval 0) := by
    refine ⟨?_, by rw [h0]; exact zero_le_one⟩
    rw [hP]
    exact not_lt.mp hc
  obtain ⟨τ, hτ, hz⟩ := intermediate_value_Icc' ht P.continuous.continuousOn h1
  have hz' : LinearMap.det ((ContinuousLinearMap.id ℝ E + τ • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 := by
    rw [← hz]; exact (hP τ).symm
  have hk := LinearMap.bot_lt_ker_of_det_eq_zero hz'
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hk.ne'
  have h2 : x + τ • A x = 0 := LinearMap.mem_ker.mp hx
  have h3 : ‖x‖ ≤ τ * ‖A‖ * ‖x‖ := by
    have h4 : x = -(τ • A x) := eq_neg_of_add_eq_zero_left h2
    calc ‖x‖ = ‖-(τ • A x)‖ := congrArg norm h4
      _ = τ * ‖A x‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hτ.1]
      _ ≤ τ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) hτ.1
      _ = τ * ‖A‖ * ‖x‖ := by ring
  have h5 : τ * ‖A‖ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)) h
  have h6 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  nlinarith

end interpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The bijection part: for small times the ball is mapped onto itself. -/
theorem image_ball (k s : E → E) (K : ℝ≥0) (hK : LipschitzWith K k) (β : E → ℝ)
    (hβ : ∀ x, 0 ≤ β x ∧ β x ≤ 1) (hk : ∀ x, k x = β x • (s x - x))
    (hs1 : ∀ x, ‖s x‖ = 1) (hs2 : ∀ x : E, 1 ≤ ‖x‖ → s x = ‖x‖⁻¹ • x)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) (htK : t * K < 1) :
    InjOn (fun x => x + t • k x) (closedBall (0 : E) 1) ∧
      (fun x => x + t • k x) '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
  have hu : ∀ x, 0 ≤ t * β x ∧ t * β x < 1 := fun x =>
    ⟨mul_nonneg ht (hβ x).1, lt_of_le_of_lt (mul_le_of_le_one_right ht (hβ x).2) ht1⟩
  have hform : ∀ x, x + t • k x = (1 - t * β x) • x + (t * β x) • s x := fun x => by
    rw [hk, smul_smul, smul_sub, sub_smul, one_smul]; abel
  have hin : ∀ x : E, ‖x‖ ≤ 1 → ‖x + t • k x‖ ≤ 1 := fun x hx => by
    rw [hform]
    calc ‖(1 - t * β x) • x + (t * β x) • s x‖ ≤ ‖(1 - t * β x) • x‖ + ‖(t * β x) • s x‖ :=
          norm_add_le _ _
      _ = (1 - t * β x) * ‖x‖ + t * β x := by
          rw [norm_smul, norm_smul, hs1, mul_one, Real.norm_of_nonneg (hu x).1,
            Real.norm_of_nonneg (by linarith [(hu x).2])]
      _ ≤ 1 := by nlinarith [(hu x).1, (hu x).2]
  have hout : ∀ x : E, 1 < ‖x‖ → 1 < ‖x + t • k x‖ := fun x hx => by
    have h0 : 0 < ‖x‖ := by linarith
    have e : x + t • k x = ((1 - t * β x) + t * β x * ‖x‖⁻¹) • x := by
      rw [hform, hs2 x hx.le, smul_smul, ← add_smul]
    have hp : 0 ≤ (1 - t * β x) + t * β x * ‖x‖⁻¹ :=
      add_nonneg (by linarith [(hu x).2]) (mul_nonneg (hu x).1 (inv_nonneg.mpr h0.le))
    rw [e, norm_smul, Real.norm_of_nonneg hp, add_mul, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
    nlinarith [(hu x).1, (hu x).2]
  refine ⟨fun x _ y _ hxy => ?_, Subset.antisymm ?_ ?_⟩
  · have hxy' : x + t • k x = y + t • k y := hxy
    have h1 : x - y = t • (k y - k x) := by
      rw [smul_sub]
      calc x - y = (x + t • k x) - t • k x - y := by abel
        _ = t • k y - t • k x := by rw [hxy']; abel
    have h2 : ‖x - y‖ ≤ t * K * ‖x - y‖ := by
      calc ‖x - y‖ = t * ‖k y - k x‖ := by rw [h1, norm_smul, Real.norm_of_nonneg ht]
        _ ≤ t * (K * ‖y - x‖) := mul_le_mul_of_nonneg_left (hK.norm_sub_le y x) ht
        _ = t * K * ‖x - y‖ := by rw [norm_sub_rev, mul_assoc]
    have h3 : ‖x - y‖ = 0 := by
      by_contra h4
      have h5 : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h4)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hin x (mem_closedBall_zero_iff.mp hx))
  · intro y hy
    -- solve by the contraction principle
    have hc : ContractingWith (Real.toNNReal t * K) (fun x => y - t • k x) := by
      refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal t ht, NNReal.coe_one]
        exact htK
      · rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal t ht]
        have h1 : y - t • k a - (y - t • k b) = t • (k b - k a) := by rw [smul_sub]; abel
        rw [h1, norm_smul, Real.norm_of_nonneg ht, mul_assoc, norm_sub_rev a b]
        exact mul_le_mul_of_nonneg_left (hK.norm_sub_le b a) ht
    let x := ContractingWith.fixedPoint _ hc
    have hx : y - t • k x = x := hc.fixedPoint_isFixedPt
    have hx' : x + t • k x = y := by
      calc x + t • k x = (y - t • k x) + t • k x := by rw [hx]
        _ = y := by abel
    refine ⟨x, ?_, hx'⟩
    by_contra hn
    have h1 : 1 < ‖x‖ := by
      rw [mem_closedBall_zero_iff] at hn; exact not_le.mp hn
    have h2 := hout x h1
    rw [hx'] at h2
    exact absurd (mem_closedBall_zero_iff.mp hy) (not_le.mpr h2)

/-- A smooth map into the sphere cannot be radial outside of the ball. -/
theorem smooth_case (s : E → E) (hs : ContDiff ℝ ∞ s) (hs1 : ∀ x, ‖s x‖ = 1)
    (hs2 : ∀ x : E, 1 ≤ ‖x‖ → s x = ‖x‖⁻¹ • x) : False := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let β : ContDiffBump (0 : E) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let k : E → E := fun x => β x • (s x - x)
  have hk : ContDiff ℝ ∞ k := β.contDiff.smul (hs.sub contDiff_id)
  have hkc : HasCompactSupport k := HasCompactSupport.smul_right β.hasCompactSupport
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hkc hk (by simp)
  have hkd : ∀ x, HasFDerivAt k (fderiv ℝ k x) x := fun x =>
    ((hk.differentiable (by simp)) x).hasFDerivAt
  have hcont : Continuous (fderiv ℝ k) := hk.continuous_fderiv (by simp)
  let ε : ℝ := 1 / ((K : ℝ) + 2)
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hε : 0 < ε := by positivity
  have hε2 : ε * ((K : ℝ) + 2) = 1 := by
    show 1 / ((K : ℝ) + 2) * ((K : ℝ) + 2) = 1
    exact one_div_mul_cancel (by positivity)
  have hint : ∀ t : ℝ, Continuous fun x => (ContinuousLinearMap.id ℝ E + t • fderiv ℝ k x).det :=
    fun t => ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (hcont.const_smul t))
  have hvol : ∀ t : ℝ, 0 ≤ t → t ≤ ε →
      ∫ x in closedBall (0 : E) 1, (ContinuousLinearMap.id ℝ E + t • fderiv ℝ k x).det ∂μ =
        μ.real (closedBall (0 : E) 1) := by
    intro t ht hte
    have htK : t * K < 1 := by nlinarith
    have ht1 : t < 1 := by nlinarith
    obtain ⟨h1, h2⟩ := image_ball k s K hK β (fun x => ⟨β.nonneg, β.le_one⟩) (fun x => rfl)
      hs1 hs2 t ht ht1 htK
    have h3 : ∀ x ∈ closedBall (0 : E) 1, HasFDerivWithinAt (fun x => x + t • k x)
        (ContinuousLinearMap.id ℝ E + t • fderiv ℝ k x) (closedBall (0 : E) 1) x := fun x _ =>
      ((hasFDerivAt_id x).add ((hkd x).const_smul t)).hasFDerivWithinAt
    have h4 := integral_image_eq_integral_abs_det_fderiv_smul μ
      (measurableSet_closedBall (x := (0 : E)) (ε := 1)) h3 h1 (fun _ => (1 : ℝ))
    rw [h2, setIntegral_const, smul_eq_mul, mul_one] at h4
    rw [h4]
    refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
    have h5 : 0 < (ContinuousLinearMap.id ℝ E + t • fderiv ℝ k x).det := by
      refine det_pos _ t ht (lt_of_le_of_lt ?_ htK)
      exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hK) ht
    show (ContinuousLinearMap.id ℝ E + t • fderiv ℝ k x).det =
      |(ContinuousLinearMap.id ℝ E + t • fderiv ℝ k x).det| • (1 : ℝ)
    rw [abs_of_pos h5, smul_eq_mul, mul_one]
  -- at time one the determinant vanishes
  have hone : ∀ x ∈ closedBall (0 : E) 1,
      (ContinuousLinearMap.id ℝ E + (1 : ℝ) • fderiv ℝ k x).det = 0 := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hx' : x ∈ ball (0 : E) (3 / 2) := by
      rw [mem_ball_zero_iff]; linarith
    have h1 : HasFDerivAt s (ContinuousLinearMap.id ℝ E + (1 : ℝ) • fderiv ℝ k x) x := by
      refine ((hasFDerivAt_id x).add ((hkd x).const_smul (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [β.eventuallyEq_one_of_mem_ball hx'] with y hy
      have hy' : β y = 1 := hy
      show s y = y + (1 : ℝ) • (β y • (s y - y))
      rw [hy', one_smul, one_smul]; abel
    by_contra hd
    generalize (ContinuousLinearMap.id ℝ E + (1 : ℝ) • fderiv ℝ k x) = L at h1 hd
    have h2 : HasFDerivAt (fun y => ‖s y‖ ^ 2) (2 • (innerSL ℝ (s x)).comp L) x := h1.norm_sq
    have h3 : HasFDerivAt (fun y => ‖s y‖ ^ 2) (0 : E →L[ℝ] ℝ) x := by
      have : (fun y => ‖s y‖ ^ 2) = fun _ => (1 : ℝ) := by
        funext y; rw [hs1, one_pow]
      rw [this]; exact hasFDerivAt_const _ _
    have h4 := h2.unique h3
    have hd' : LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0 := hd
    obtain ⟨v, hv⟩ := (LinearMap.equivOfDetNeZero (L : E →ₗ[ℝ] E) hd').surjective (s x)
    have hv' : L v = s x := hv
    have h5 : (2 • (innerSL ℝ (s x)).comp L) v = 0 := by rw [h4]; rfl
    have h6 : (2 • (innerSL ℝ (s x)).comp L) v = 2 * ⟪s x, L v⟫ := by
      simp [two_mul, two_smul]
    rw [h6, hv', real_inner_self_eq_norm_sq, hs1] at h5
    norm_num at h5
  obtain ⟨c, τ, hτ, hP⟩ := lag (Module.finrank ℝ E) ε hε
  have hpt : ∀ x ∈ closedBall (0 : E) 1,
      ∑ i, c i * (ContinuousLinearMap.id ℝ E + τ i • fderiv ℝ k x).det = 0 := by
    intro x hx
    obtain ⟨P, hPd, hPe⟩ := det_poly (fderiv ℝ k x)
    have h := hP P hPd
    rw [hPe, hone x hx] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [hPe]
  have hsum : ∑ i, c i = 1 := by
    have h := hP 1 (by rw [natDegree_one]; exact Nat.zero_le _)
    simp only [eval_one, mul_one] at h
    exact h.symm
  have hI : ∫ x in closedBall (0 : E) 1,
      ∑ i, c i * (ContinuousLinearMap.id ℝ E + τ i • fderiv ℝ k x).det ∂μ =
        μ.real (closedBall (0 : E) 1) := by
    rw [integral_finsetSum _ fun i _ => ?_]
    · calc ∑ i, ∫ x in closedBall (0 : E) 1,
            c i * (ContinuousLinearMap.id ℝ E + τ i • fderiv ℝ k x).det ∂μ
          = ∑ i, c i * μ.real (closedBall (0 : E) 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_const_mul, hvol (τ i) (hτ i).1 (hτ i).2]
        _ = μ.real (closedBall (0 : E) 1) := by rw [← Finset.sum_mul, hsum, one_mul]
    · exact ((hint (τ i)).const_mul (c i)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) 1)
  have hZ : ∫ x in closedBall (0 : E) 1,
      ∑ i, c i * (ContinuousLinearMap.id ℝ E + τ i • fderiv ℝ k x).det ∂μ = 0 := by
    rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => (0 : ℝ)) hpt]
    simp
  have hpos : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ (0 : E) one_pos).ne'
      (isCompact_closedBall (0 : E) 1).measure_ne_top
  rw [hZ] at hI
  exact hpos.ne hI

/-- There is no continuous map from the closed ball to the unit sphere fixing the sphere. -/
theorem no_retraction (r : E → E) (hr : ContinuousOn r (closedBall (0 : E) 1))
    (h1 : ∀ x : E, ‖x‖ ≤ 1 → ‖r x‖ = 1) (h2 : ∀ x : E, ‖x‖ = 1 → r x = x) : False := by
  -- the radial projection to the ball
  let P : E → E := fun x => (max 1 ‖x‖)⁻¹ • x
  have hmax : ∀ x : E, 0 < max 1 ‖x‖ := fun x => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hPc : Continuous P :=
    ((continuous_const.max continuous_norm).inv₀ fun x => (hmax x).ne').smul continuous_id
  have hPn : ∀ x, ‖P x‖ ≤ 1 := fun x => by
    show ‖(max 1 ‖x‖)⁻¹ • x‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hmax x).le, inv_mul_le_iff₀ (hmax x), mul_one]
    exact le_max_right _ _
  let R : E → E := fun x => r (P ((2 : ℝ) • x))
  have hRc : Continuous R := by
    refine hr.comp_continuous (hPc.comp (continuous_const_smul (2 : ℝ))) fun x => ?_
    exact mem_closedBall_zero_iff.mpr (hPn _)
  have hR1 : ∀ x, ‖R x‖ = 1 := fun x => h1 _ (hPn _)
  have hR2 : ∀ x : E, 1 / 2 ≤ ‖x‖ → R x = ‖x‖⁻¹ • x := fun x hx => by
    have hx0 : 0 < ‖x‖ := by linarith
    have hn : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have e : P ((2 : ℝ) • x) = ‖x‖⁻¹ • x := by
      show (max 1 ‖(2 : ℝ) • x‖)⁻¹ • (2 : ℝ) • x = ‖x‖⁻¹ • x
      rw [hn, max_eq_right (by linarith), smul_smul]
      congr 1
      field_simp
    show r (P ((2 : ℝ) • x)) = _
    rw [e]
    refine h2 _ ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  -- a smooth approximation on the unit ball
  let ψ : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let χ : ContDiffBump (0 : E) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
  have hfc : Continuous fun x => ψ x • R x := ψ.continuous.smul hRc
  have hfs : HasCompactSupport fun x => ψ x • R x :=
    HasCompactSupport.smul_right ψ.hasCompactSupport
  obtain ⟨p, hp, hpd⟩ := (hfs.uniformContinuous_of_continuous hfc).exists_contDiff_dist_le
    (ε := 1 / 2) (by norm_num)
  have hpR : ∀ x : E, ‖x‖ ≤ 1 → ‖p x - R x‖ < 1 / 2 := fun x hx => by
    have h := hpd x
    have hψ : ψ x = 1 := ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
    rw [dist_eq_norm, hψ, one_smul] at h
    exact h
  let Q : E → E := fun x => χ x • p x + (1 - χ x) • (‖x‖⁻¹ • x)
  have hχ0 : ∀ x : E, 3 / 4 ≤ ‖x‖ → χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
  have hQ2 : ∀ x : E, 3 / 4 ≤ ‖x‖ → Q x = ‖x‖⁻¹ • x := fun x hx => by
    show χ x • p x + (1 - χ x) • (‖x‖⁻¹ • x) = _
    rw [hχ0 x hx, zero_smul, zero_add, sub_zero, one_smul]
  have hQ0 : ∀ x, Q x ≠ 0 := by
    intro x h0
    rcases le_or_gt (3 / 4) ‖x‖ with hx | hx
    · rw [hQ2 x hx] at h0
      have hx0 : x ≠ 0 := fun e => by rw [e, norm_zero] at hx; norm_num at hx
      rcases smul_eq_zero.mp h0 with h | h
      · exact hx0 (norm_eq_zero.mp (inv_eq_zero.mp h))
      · exact hx0 h
    · have hle : ‖x‖ ≤ 1 := by linarith
      have hc : (1 - χ x) • (‖x‖⁻¹ • x) = (1 - χ x) • R x := by
        rcases le_or_gt (1 / 2) ‖x‖ with hy | hy
        · rw [hR2 x hy]
        · have : χ x = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by
            show ‖x‖ ≤ 5 / 8
            linarith))
          rw [this, sub_self, zero_smul, zero_smul]
      have h3 : R x = -(χ x • (p x - R x)) := by
        have h4 : χ x • p x + (1 - χ x) • R x = 0 := by rw [← hc]; exact h0
        rw [smul_sub]
        rw [sub_smul, one_smul] at h4
        calc R x = (χ x • p x + (R x - χ x • R x)) - (χ x • p x - χ x • R x) := by abel
          _ = -(χ x • p x - χ x • R x) := by rw [h4, zero_sub]
      have h5 : ‖R x‖ ≤ 1 / 2 := by
        rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg χ.nonneg]
        have h6 : χ x ≤ 1 := χ.le_one
        have h7 : 0 ≤ χ x := χ.nonneg
        nlinarith [hpR x hle, norm_nonneg (p x - R x)]
      rw [hR1] at h5
      norm_num at h5
  have hQs : ContDiff ℝ ∞ Q := by
    refine (χ.contDiff.smul hp).add (contDiff_iff_contDiffAt.mpr fun x => ?_)
    by_cases hx : x = 0
    · have hx' : x ∈ ball (0 : E) (5 / 8) := by rw [hx]; exact mem_ball_self (by norm_num)
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hx'] with y hy
      have hy' : χ y = 1 := hy
      show (1 - χ y) • (‖y‖⁻¹ • y) = 0
      rw [hy', sub_self, zero_smul]
    · have hn : ContDiffAt ℝ ∞ (fun y : E => ‖y‖⁻¹) x :=
        (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)
      exact (contDiffAt_const.sub χ.contDiffAt).smul (hn.smul contDiffAt_id)
  -- normalise
  refine smooth_case (fun x => ‖Q x‖⁻¹ • Q x) ?_ ?_ ?_
  · exact ((hQs.norm ℝ hQ0).inv fun x => norm_ne_zero_iff.mpr (hQ0 x)).smul hQs
  · intro x
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hQ0 x))]
  · intro x hx
    have hx0 : ‖x‖ ≠ 0 := by linarith
    have hq := hQ2 x (by linarith)
    have hn : ‖Q x‖ = 1 := by rw [hq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
    show ‖Q x‖⁻¹ • Q x = _
    rw [hn, inv_one, one_smul, hq]

end NoRetract


namespace OMA.HexBrouwer
open OMA.S_mo_85090

/-! ### Brouwer's theorem on the cube -/

abbrev V := EuclideanSpace ℝ (Fin 16)

theorem no_fixed_free (F : V → V) (hF : Continuous F) (R : ℝ) (hR : 0 < R)
    (hb : ∀ x, ‖F x‖ ≤ R) : ∃ x, F x = x := by
  by_contra hne
  have hne' : ∀ x, x - F x ≠ 0 := fun x h => hne ⟨x, (sub_eq_zero.1 h).symm⟩
  let l : V → ℝ := fun x => min 1 (2 - 2 * ‖x‖)
  let v : V → V := fun x => ((2 * R) • x) - (l x) • F ((2 * R) • x)
  have hlc : Continuous l :=
    continuous_const.min (continuous_const.sub (continuous_const.mul continuous_norm))
  have hvc : Continuous v :=
    (continuous_id.const_smul (2 * R)).sub (hlc.smul (hF.comp (continuous_id.const_smul (2 * R))))
  have hv0 : ∀ x, ‖x‖ ≤ 1 → v x ≠ 0 := by
    intro x hx h0
    by_cases h : ‖x‖ ≤ 1 / 2
    · have hl : l x = 1 := min_eq_left (by linarith)
      have h1 : v x = (2 * R) • x - F ((2 * R) • x) := by
        show ((2 * R) • x) - (l x) • F ((2 * R) • x) = _
        rw [hl, one_smul]
      exact hne' _ (h1 ▸ h0)
    · have h' : 1 / 2 < ‖x‖ := not_le.1 h
      have h1 : (2 * R) • x = (l x) • F ((2 * R) • x) := sub_eq_zero.1 h0
      have h2 : ‖(2 * R) • x‖ = 2 * R * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      have hl0 : 0 ≤ l x := le_min zero_le_one (by linarith)
      have hl1 : l x ≤ 1 := min_le_left _ _
      have h3 : ‖(l x) • F ((2 * R) • x)‖ ≤ R := by
        rw [norm_smul, Real.norm_of_nonneg hl0]
        calc l x * ‖F ((2 * R) • x)‖ ≤ 1 * R :=
              mul_le_mul hl1 (hb _) (norm_nonneg _) zero_le_one
          _ = R := one_mul R
      rw [← h1, h2] at h3
      nlinarith
  refine NoRetract.no_retraction (fun x => ‖v x‖⁻¹ • v x) ?_ ?_ ?_
  · refine ContinuousOn.smul (ContinuousOn.inv₀ hvc.norm.continuousOn ?_) hvc.continuousOn
    intro x hx
    exact norm_ne_zero_iff.2 (hv0 x (mem_closedBall_zero_iff.1 hx))
  · intro x hx
    show ‖‖v x‖⁻¹ • v x‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv0 x hx))]
  · intro x hx
    show ‖v x‖⁻¹ • v x = x
    have hl : l x = 0 := by
      show min 1 (2 - 2 * ‖x‖) = 0
      rw [hx]
      norm_num
    have h1 : v x = (2 * R) • x := by
      show ((2 * R) • x) - (l x) • F ((2 * R) • x) = _
      rw [hl, zero_smul, sub_zero]
    have h2 : (2 * R) ≠ 0 := by linarith
    rw [h1, norm_smul, hx, mul_one, Real.norm_of_nonneg (by linarith), smul_smul,
      inv_mul_cancel₀ h2, one_smul]

/-- Coordinatewise projection of the space onto the cube. -/
noncomputable def clamp (y : V) : Cube 16 :=
  ⟨fun i => max 0 (min 1 (y i)), fun _ => le_max_left _ _,
    fun _ => max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_cont : Continuous clamp := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact continuous_const.max (continuous_const.min (by fun_prop))

theorem fpp : FixedPointProperty 16 := by
  intro f hf
  let g : Cube 16 → V := fun c => WithLp.toLp 2 (f c).val
  have hg : Continuous g :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 16 => ℝ)).comp (continuous_subtype_val.comp hf)
  haveI : CompactSpace (Cube 16) := isCompact_iff_compactSpace.1 isCompact_Icc
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨y, hy⟩ := no_fixed_free (fun y => g (clamp y)) (hg.comp clamp_cont) (max C 1)
    (lt_of_lt_of_le one_pos (le_max_right _ _))
    (fun x => (hC _ (Set.mem_univ _)).trans (le_max_left _ _))
  refine ⟨clamp y, ?_⟩
  have h1 : ∀ i, (f (clamp y)).val i = y i := fun i => congrArg (fun z : V => z i) hy
  apply Subtype.ext
  funext i
  have h2 : 0 ≤ (f (clamp y)).val i := (f (clamp y)).property.1 i
  have h3 : (f (clamp y)).val i ≤ 1 := (f (clamp y)).property.2 i
  show (f (clamp y)).val i = max 0 (min 1 (y i))
  rw [← h1 i, min_eq_right h3, max_eq_right h2]

/-! ### a colouring of `ℤ ^ 16` with 16 colours and bounded monochromatic paths -/

/-- The Hadamard matrix of order 16. -/
def H (i j : Fin 16) : ℤ :=
  if ((i.val &&& j.val) + (i.val &&& j.val) / 2 + (i.val &&& j.val) / 4 +
    (i.val &&& j.val) / 8) % 2 = 0 then 1 else -1

theorem H_abs (i j : Fin 16) : |H i j| = 1 := by
  unfold H
  split_ifs
  · rfl
  · rfl

theorem H_symm : ∀ i j : Fin 16, H i j = H j i := by decide +kernel

theorem H_zero : ∀ i : Fin 16, H i 0 = 1 := by decide +kernel

theorem H_orth : ∀ i j : Fin 16, ∑ l, H i l * H l j = if i = j then 16 else 0 := by
  decide +kernel

theorem H_sq (e : Fin 16 → ℤ) (i : Fin 16) :
    ∑ l, H i l * ∑ j, H l j * e j = 16 * e i := by
  calc ∑ l, H i l * ∑ j, H l j * e j = ∑ l, ∑ j, H i l * H l j * e j := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ l, H i l * H l j * e j := Finset.sum_comm
    _ = ∑ j, (if i = j then 16 else 0) * e j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, H_orth]
    _ = 16 * e i := by
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl]
        · intro j _ hj
          rw [if_neg (Ne.symm hj), zero_mul]
        · intro h
          exact absurd (Finset.mem_univ i) h

theorem parseval (e : Fin 16 → ℤ) :
    ∑ l, (∑ j, H l j * e j) ^ 2 = 16 * ∑ i, e i ^ 2 := by
  calc ∑ l, (∑ j, H l j * e j) ^ 2
      = ∑ l, ∑ i, e i * (H i l * ∑ j, H l j * e j) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [pow_two]
        nth_rewrite 1 [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [H_symm i l]
        ring
    _ = ∑ i, ∑ l, e i * (H i l * ∑ j, H l j * e j) := Finset.sum_comm
    _ = ∑ i, 16 * e i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, H_sq]
        ring
    _ = 16 * ∑ i, e i ^ 2 := by rw [Finset.mul_sum]

/-- The rotated coordinates. -/
def L (x : Lattice 16) (j : Fin 16) : ℤ := ∑ i, H j i * x i

/-- The base point of the walls. -/
def o (j : Fin 16) : ℤ := if j = 0 then 8 else 0

theorem deep (x a : Fin 16 → ℤ) (h : ∀ j, |L x j - o j - 16 * a j| ≤ 1) : False := by
  let e : Fin 16 → ℤ := fun j => L x j - o j - 16 * a j
  have h1 : ∀ l, ∑ j, H l j * e j = 16 * x l - 8 - 16 * ∑ j, H l j * a j := by
    intro l
    have e1 : ∑ j, H l j * o j = 8 := by
      rw [Finset.sum_eq_single 0]
      · show H l 0 * (if (0 : Fin 16) = 0 then 8 else 0) = 8
        rw [H_zero, if_pos rfl, one_mul]
      · intro j _ hj
        show H l j * (if j = 0 then 8 else 0) = 0
        rw [if_neg hj, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ 0) h
    have e2 : ∑ j, H l j * L x j = 16 * x l := H_sq x l
    calc ∑ j, H l j * e j
        = ∑ j, (H l j * L x j - H l j * o j - 16 * (H l j * a j)) :=
          Finset.sum_congr rfl fun j _ => by
            show H l j * (L x j - o j - 16 * a j) = _
            ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1, e2, ← Finset.mul_sum]
  have h2 : ∀ l, 64 ≤ (∑ j, H l j * e j) ^ 2 := by
    intro l
    rw [h1]
    generalize ∑ j, H l j * a j = s
    have h3 : 16 * x l - 8 - 16 * s = 8 * (2 * (x l - s) - 1) := by ring
    have h4 : 1 ≤ (2 * (x l - s) - 1) ^ 2 := by
      have h5 : 2 * (x l - s) - 1 ≠ 0 := by omega
      have h6 : 0 < (2 * (x l - s) - 1) ^ 2 := by positivity
      linarith
    rw [h3, mul_pow]
    linarith
  have h3 : ∀ j, e j ^ 2 ≤ 1 := by
    intro j
    have h4 := abs_le.1 (h j)
    have h5 : -1 ≤ e j := h4.1
    have h6 : e j ≤ 1 := h4.2
    nlinarith
  have h4 : ∑ _l : Fin 16, (64 : ℤ) ≤ ∑ l, (∑ j, H l j * e j) ^ 2 :=
    Finset.sum_le_sum fun l _ => h2 l
  have h5 : ∑ j, e j ^ 2 ≤ ∑ _j : Fin 16, (1 : ℤ) := Finset.sum_le_sum fun j _ => h3 j
  rw [parseval] at h4
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4 h5
  push_cast at h4 h5
  linarith

/-- Colour `i` is allowed at `x` if `x` is away from the walls of colour `i`. -/
def Ok (i : Fin 16) (x : Lattice 16) : Prop :=
  ∀ (j : Fin 16) (a : ℤ), 1 < |L x j - o j - 16 * (i.val : ℤ) - 256 * a|

theorem exists_ok (x : Lattice 16) : ∃ i, Ok i x := by
  by_contra hne
  have h1 : ∀ i : Fin 16, ∃ (j : Fin 16) (a : ℤ),
      |L x j - o j - 16 * (i.val : ℤ) - 256 * a| ≤ 1 := by
    intro i
    by_contra h
    refine hne ⟨i, fun j a => ?_⟩
    by_contra h'
    exact h ⟨j, a, not_lt.1 h'⟩
  choose J a hJ using h1
  have hinj : Function.Injective J := by
    intro i i' hii
    have h2 := abs_le.1 (hJ i)
    have h3 := abs_le.1 (hJ i')
    rw [← hii] at h3
    apply Fin.ext
    have h4 := i.isLt
    have h5 := i'.isLt
    omega
  have hsurj : Function.Surjective J := Finite.injective_iff_surjective.1 hinj
  choose I hI using hsurj
  refine deep x (fun j => ((I j).val : ℤ) + 16 * a (I j)) fun j => ?_
  have h2 := hJ (I j)
  rw [hI j] at h2
  have h3 : L x j - o j - 16 * (((I j).val : ℤ) + 16 * a (I j)) =
      L x j - o j - 16 * ((I j).val : ℤ) - 256 * a (I j) := by ring
  rw [h3]
  exact h2

theorem L_step (x y : Lattice 16) (h : l1Distance x y ≤ 3) (j : Fin 16) :
    |L x j - L y j| ≤ 3 := by
  have h1 : L x j - L y j = ∑ i, H j i * (x i - y i) := by
    show ∑ i, H j i * x i - ∑ i, H j i * y i = _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ((l1Distance x y : ℕ) : ℤ) = ∑ i, |x i - y i| := by
    show ((∑ i, (x i - y i).natAbs : ℕ) : ℤ) = _
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => Int.natCast_natAbs _
  calc |L x j - L y j| ≤ ∑ i, |H j i * (x i - y i)| := by
        rw [h1]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |x i - y i| :=
        Finset.sum_congr rfl fun i _ => by rw [abs_mul, H_abs, one_mul]
    _ = ((l1Distance x y : ℕ) : ℤ) := h2.symm
    _ ≤ 3 := by exact_mod_cast h

theorem L_inj (x y : Lattice 16) (h : ∀ j, L x j = L y j) : x = y := by
  funext i
  have h1 : ∑ l, H i l * L x l = 16 * x i := H_sq x i
  have h2 : ∑ l, H i l * L y l = 16 * y i := H_sq y i
  have h3 : ∑ l, H i l * L x l = ∑ l, H i l * L y l :=
    Finset.sum_congr rfl fun l _ => by rw [h l]
  omega

theorem window (u u' : ℤ) (h : |u - u'| ≤ 3) (hu : ∀ a : ℤ, 1 < |u - 256 * a|)
    (hu' : ∀ a : ℤ, 1 < |u' - 256 * a|) : u / 256 = u' / 256 := by
  have h0 := abs_le.1 h
  have h1 := lt_abs.1 (hu (u / 256))
  have h2 := lt_abs.1 (hu (u / 256 + 1))
  have h3 := lt_abs.1 (hu' (u' / 256))
  have h4 := lt_abs.1 (hu' (u' / 256 + 1))
  omega

theorem not_long : ¬ LongMonochromaticPaths 16 := by
  intro hlong
  choose color hcolor using exists_ok
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (Fin 16 → Fin 256) := ⟨_, rfl⟩
  obtain ⟨p, hp, hstep, hmono⟩ := hlong color N
  let w : Fin (N + 1) → Fin 16 → ℤ := fun t j =>
    L (p t) j - o j - 16 * ((color (p 0)).val : ℤ)
  have hok : ∀ t j (a : ℤ), 1 < |w t j - 256 * a| := by
    intro t j a
    have h := hcolor (p t) j a
    rw [hmono t] at h
    exact h
  have hwin : ∀ t j, w t j / 256 = w 0 j / 256 := by
    intro t
    induction t using Fin.induction with
    | zero => intro j; rfl
    | succ t ih =>
      intro j
      rw [← ih j]
      refine (window _ _ ?_ (hok _ j) (hok _ j)).symm
      have h := L_step _ _ (hstep t) j
      have h' : w t.castSucc j - w t.succ j = L (p t.castSucc) j - L (p t.succ) j := by
        show (L (p t.castSucc) j - o j - 16 * ((color (p 0)).val : ℤ)) -
          (L (p t.succ) j - o j - 16 * ((color (p 0)).val : ℤ)) = _
        ring
      rw [h']
      exact h
  let q : Fin (N + 1) → (Fin 16 → Fin 256) := fun t j =>
    ⟨(w t j % 256).toNat, by omega⟩
  have hq : Function.Injective q := by
    intro t t' h
    apply hp
    apply L_inj
    intro j
    have h1 : (w t j % 256).toNat = (w t' j % 256).toNat :=
      congrArg Fin.val (congrFun h j)
    have h2 := hwin t j
    have h3 := hwin t' j
    have h4 : w t j = w t' j := by omega
    have h5 : L (p t) j - o j - 16 * ((color (p 0)).val : ℤ) =
      L (p t') j - o j - 16 * ((color (p 0)).val : ℤ) := h4
    linarith
  have hc := Fintype.card_le_of_injective q hq
  rw [Fintype.card_fin, ← hN] at hc
  omega

end OMA.HexBrouwer

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85090.main) := by
  intro h
  exact OMA.HexBrouwer.not_long ((h 16 (by norm_num)).2 OMA.HexBrouwer.fpp)
