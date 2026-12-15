import OMAStatements.S_mo_411941
import Mathlib

/-! Own proof. The body is the unit ball cut by the elliptic cylinder `x² + (b y)² ≤ 1`; it is
compact, convex, has `0` in its interior, and is not invariant under the quarter turn about the
`y`-axis (the point `(0, 1/b, 1/2)`). Its `y = 0` cross-section is the unit disc, so it rolls like
a unit wheel: take `x = θ = A t²/2` with `A = m g / (m + I)`, friction `f = -I A`, and contact
point `(sin θ, 0, -cos θ)` (the unique lowest point, by `|p| ≤ 1`). The contact velocity is
`v - ω = 0`. The first moments and the products `∫ x y`, `∫ z y` vanish by the reflections
`p ↦ -p` and `y ↦ -y`, which preserve volume and the body. -/

namespace OMA.P_mo_411941
open OMA.S_mo_411941 Set MeasureTheory

/-! ### Coordinates -/

lemma vec0 (a b c : ℝ) : vec a b c 0 = a := rfl
lemma vec1 (a b c : ℝ) : vec a b c 1 = b := rfl
lemma vec2 (a b c : ℝ) : vec a b c 2 = c := rfl

lemma V_ext3 {p q : V} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  funext i
  fin_cases i
  exacts [h0, h1, h2]

lemma vec_eq {a b c a' b' c' : ℝ} (h0 : a = a') (h1 : b = b') (h2 : c = c') :
    vec a b c = vec a' b' c' := by
  rw [h0, h1, h2]

lemma place0 (x θ : ℝ) (p : V) :
    place x θ p 0 = x + (Real.cos θ * p 0 + Real.sin θ * p 2) := rfl
lemma place1 (x θ : ℝ) (p : V) : place x θ p 1 = 0 + p 1 := rfl
lemma place2 (x θ : ℝ) (p : V) :
    place x θ p 2 = 1 + (-Real.sin θ * p 0 + Real.cos θ * p 2) := rfl

/-! ### Coordinate reflections preserve volume -/

def sgnF (S : Finset (Fin 3)) (i : Fin 3) : ℝ → ℝ := if i ∈ S then Neg.neg else id

def flp (S : Finset (Fin 3)) (p : V) : V := fun i => sgnF S i (p i)

lemma sgnF_sgnF (S : Finset (Fin 3)) (i : Fin 3) (t : ℝ) : sgnF S i (sgnF S i t) = t := by
  unfold sgnF
  split_ifs <;> simp

lemma sgnF_meas (S : Finset (Fin 3)) (i : Fin 3) : Measurable (sgnF S i) := by
  unfold sgnF
  split_ifs
  · exact measurable_neg
  · exact measurable_id

lemma sgnF_mp (S : Finset (Fin 3)) (i : Fin 3) :
    MeasurePreserving (sgnF S i) (volume : Measure ℝ) volume := by
  unfold sgnF
  split_ifs
  · exact Measure.measurePreserving_neg volume
  · exact MeasurePreserving.id volume

def flpE (S : Finset (Fin 3)) : V ≃ᵐ V where
  toFun := flp S
  invFun := flp S
  left_inv p := funext fun i => sgnF_sgnF S i (p i)
  right_inv p := funext fun i => sgnF_sgnF S i (p i)
  measurable_toFun := measurable_pi_lambda _ fun i => (sgnF_meas S i).comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_lambda _ fun i => (sgnF_meas S i).comp (measurable_pi_apply i)

lemma flp_mp (S : Finset (Fin 3)) : MeasurePreserving (flp S) (volume : Measure V) volume :=
  volume_preserving_pi (fun i => sgnF_mp S i)

lemma flp_emb (S : Finset (Fin 3)) : MeasurableEmbedding (flp S) :=
  (flpE S).measurableEmbedding

lemma int_odd (S : Finset (Fin 3)) (K : Set V) (hK : flp S ⁻¹' K = K) (g : V → ℝ)
    (hg : ∀ p, g (flp S p) = -g p) : ∫ p in K, g p = 0 := by
  have h := (flp_mp S).setIntegral_preimage_emb (flp_emb S) g K
  rw [hK] at h
  simp only [hg, integral_neg] at h
  linarith

lemma body_flp (β : ℝ) (S : Finset (Fin 3)) : flp S ⁻¹' body β = body β := by
  ext p
  simp only [Set.mem_preimage, body, Set.mem_setOf_eq, radialSq, cylinderSq, flp, sgnF]
  split_ifs <;> simp [neg_sq, mul_neg]

lemma centered (β : ℝ) : CenteredPrincipal (body β) := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · refine int_odd Finset.univ _ (body_flp β _) (fun p => p i) (fun p => ?_)
    simp [flp, sgnF]
  · refine int_odd {1} _ (body_flp β _) (fun p => p 0 * p 1) (fun p => ?_)
    simp [flp, sgnF]
  · refine int_odd {1} _ (body_flp β _) (fun p => p 2 * p 1) (fun p => ?_)
    simp [flp, sgnF]

/-! ### Geometry of the body -/

lemma radial_cont : Continuous radialSq := by
  unfold radialSq
  fun_prop

lemma cyl_cont (β : ℝ) : Continuous (cylinderSq β) := by
  unfold cylinderSq
  fun_prop

lemma body_closed (β : ℝ) : IsClosed (body β) := by
  show IsClosed ({p : V | radialSq p ≤ 1} ∩ {p : V | cylinderSq β p ≤ 1})
  exact (isClosed_le radial_cont continuous_const).inter
    (isClosed_le (cyl_cont β) continuous_const)

lemma body_sub_ball (β : ℝ) : body β ⊆ Metric.closedBall (0 : V) 1 := by
  intro p hp
  have hr : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ 1 := hp.1
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  have h0 := sq_nonneg (p 0)
  have h1 := sq_nonneg (p 1)
  have h2 := sq_nonneg (p 2)
  have a0 : ‖p 0‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have a1 : ‖p 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have a2 : ‖p 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  intro i
  fin_cases i
  exacts [a0, a1, a2]

lemma body_compact (β : ℝ) : IsCompact (body β) :=
  Metric.isCompact_of_isClosed_isBounded (body_closed β)
    (Metric.isBounded_closedBall.subset (body_sub_ball β))

lemma body_convex (β : ℝ) : Convex ℝ (body β) := by
  intro x hx y hy a c ha hc hac
  obtain rfl : c = 1 - a := by linarith
  have hx1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 := hx.1
  have hx2 : x 0 ^ 2 + (β * x 1) ^ 2 ≤ 1 := hx.2
  have hy1 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ 1 := hy.1
  have hy2 : y 0 ^ 2 + (β * y 1) ^ 2 ≤ 1 := hy.2
  have hac' := mul_nonneg ha hc
  refine ⟨?_, ?_⟩
  · show (a * x 0 + (1 - a) * y 0) ^ 2 + (a * x 1 + (1 - a) * y 1) ^ 2
        + (a * x 2 + (1 - a) * y 2) ^ 2 ≤ 1
    nlinarith [mul_nonneg ha (sub_nonneg.2 hx1), mul_nonneg hc (sub_nonneg.2 hy1),
      mul_nonneg hac' (sq_nonneg (x 0 - y 0)), mul_nonneg hac' (sq_nonneg (x 1 - y 1)),
      mul_nonneg hac' (sq_nonneg (x 2 - y 2))]
  · show (a * x 0 + (1 - a) * y 0) ^ 2 + (β * (a * x 1 + (1 - a) * y 1)) ^ 2 ≤ 1
    nlinarith [mul_nonneg ha (sub_nonneg.2 hx2), mul_nonneg hc (sub_nonneg.2 hy2),
      mul_nonneg hac' (sq_nonneg (x 0 - y 0)), mul_nonneg hac' (sq_nonneg (β * x 1 - β * y 1))]

def openCore (β : ℝ) : Set V := {p : V | radialSq p < 1} ∩ {p : V | cylinderSq β p < 1}

lemma openCore_open (β : ℝ) : IsOpen (openCore β) :=
  (isOpen_lt radial_cont continuous_const).inter (isOpen_lt (cyl_cont β) continuous_const)

lemma openCore_sub (β : ℝ) : openCore β ⊆ body β := fun p hp =>
  ⟨le_of_lt (show radialSq p < 1 from hp.1), le_of_lt (show cylinderSq β p < 1 from hp.2)⟩

lemma zero_mem_openCore (β : ℝ) : (0 : V) ∈ openCore β := by
  refine ⟨?_, ?_⟩
  · show radialSq 0 < 1
    simp [radialSq]
  · show cylinderSq β 0 < 1
    simp [cylinderSq]

lemma body_interior (β : ℝ) : (interior (body β)).Nonempty :=
  ⟨0, ((openCore_open β).subset_interior_iff.mpr (openCore_sub β)) (zero_mem_openCore β)⟩

lemma mass_pos (β : ℝ) : 0 < mass (body β) := by
  unfold mass
  have hpos : 0 < volume (body β) :=
    lt_of_lt_of_le ((openCore_open β).measure_pos volume ⟨0, zero_mem_openCore β⟩)
      (measure_mono (openCore_sub β))
  exact ENNReal.toReal_pos hpos.ne' (body_compact β).measure_lt_top.ne

lemma inertia_nonneg (β : ℝ) : 0 ≤ inertiaY (body β) := by
  unfold inertiaY
  exact integral_nonneg fun p => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-! ### The rolling motion -/

lemma contact_mem (β θ : ℝ) : vec (Real.sin θ) 0 (-Real.cos θ) ∈ body β := by
  have h := Real.sin_sq_add_cos_sq θ
  have hc := sq_nonneg (Real.cos θ)
  refine ⟨?_, ?_⟩
  · show (vec (Real.sin θ) 0 (-Real.cos θ)) 0 ^ 2 + (vec (Real.sin θ) 0 (-Real.cos θ)) 1 ^ 2
        + (vec (Real.sin θ) 0 (-Real.cos θ)) 2 ^ 2 ≤ 1
    simp only [vec0, vec1, vec2]
    nlinarith
  · show (vec (Real.sin θ) 0 (-Real.cos θ)) 0 ^ 2 + (β * (vec (Real.sin θ) 0 (-Real.cos θ)) 1) ^ 2
        ≤ 1
    simp only [vec0, vec1]
    nlinarith

lemma rot_contact (θ : ℝ) : rotateY θ (vec (Real.sin θ) 0 (-Real.cos θ)) = vec 0 0 (-1) := by
  unfold rotateY
  simp only [vec0, vec1, vec2]
  apply vec_eq
  · ring
  · rfl
  · linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq θ

lemma place_contact (x θ : ℝ) :
    place x θ (vec (Real.sin θ) 0 (-Real.cos θ)) = vec x 0 0 := by
  apply V_ext3
  · simp only [place0, vec0, vec2]
    ring
  · simp only [place1, vec1]
    ring
  · simp only [place2, vec0, vec2]
    linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq θ

lemma place_ground (β x θ : ℝ) (p : V) (hp : p ∈ body β) :
    0 ≤ place x θ p 2 ∧ (place x θ p 2 = 0 ↔ p = vec (Real.sin θ) 0 (-Real.cos θ)) := by
  have hr : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ 1 := hp.1
  have h := Real.sin_sq_add_cos_sq θ
  rw [place2]
  refine ⟨?_, ⟨fun h0 => ?_, fun hpc => ?_⟩⟩
  · nlinarith [sq_nonneg (p 0 - Real.sin θ), sq_nonneg (p 1), sq_nonneg (p 2 + Real.cos θ)]
  · have hs : (p 0 - Real.sin θ) ^ 2 + p 1 ^ 2 + (p 2 + Real.cos θ) ^ 2 ≤ 0 := by nlinarith
    have e0 : (p 0 - Real.sin θ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (p 0 - Real.sin θ), sq_nonneg (p 1), sq_nonneg (p 2 + Real.cos θ)]
    have e1 : p 1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (p 0 - Real.sin θ), sq_nonneg (p 1), sq_nonneg (p 2 + Real.cos θ)]
    have e2 : (p 2 + Real.cos θ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (p 0 - Real.sin θ), sq_nonneg (p 1), sq_nonneg (p 2 + Real.cos θ)]
    apply V_ext3
    · rw [vec0]
      have := (pow_eq_zero_iff two_ne_zero).mp e0
      linarith
    · rw [vec1]
      exact (pow_eq_zero_iff two_ne_zero).mp e1
    · rw [vec2]
      have := (pow_eq_zero_iff two_ne_zero).mp e2
      linarith
  · rw [hpc]
    simp only [vec0, vec2]
    linear_combination (-1 : ℝ) * h

end OMA.P_mo_411941

open OMA.S_mo_411941 OMA.P_mo_411941 Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_411941.main := by
  intro β hβ
  refine ⟨body_compact β, body_convex β, body_interior β, ?_, ?_⟩
  · have hβ0 : (0 : ℝ) < β := by linarith
    refine ⟨vec 0 (1 / β) (1 / 2), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · show (vec 0 (1 / β) (1 / 2)) 0 ^ 2 + (vec 0 (1 / β) (1 / 2)) 1 ^ 2
            + (vec 0 (1 / β) (1 / 2)) 2 ^ 2 ≤ 1
        simp only [vec0, vec1, vec2]
        have h1 : 1 / β ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hβ
        have h2 : 0 < 1 / β := by positivity
        nlinarith
      · show (vec 0 (1 / β) (1 / 2)) 0 ^ 2 + (β * (vec 0 (1 / β) (1 / 2)) 1) ^ 2 ≤ 1
        simp only [vec0, vec1]
        rw [mul_one_div_cancel hβ0.ne']
        norm_num
    · intro hmem
      have h2 : cylinderSq β (rotateY (Real.pi / 2) (vec 0 (1 / β) (1 / 2))) ≤ 1 := hmem.2
      unfold cylinderSq rotateY at h2
      simp only [vec0, vec1, vec2] at h2
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one_div_cancel hβ0.ne'] at h2
      norm_num at h2
  · intro g n hg hn
    refine ⟨centered β, ?_⟩
    set m := mass (body β) with hm
    set I := inertiaY (body β) with hI
    have hm0 : 0 < m := mass_pos β
    have hI0 : 0 ≤ I := inertia_nonneg β
    have hmI : 0 < m + I := by linarith
    set A := m * g / (m + I) with hA
    have hA0 : 0 < A := div_pos (mul_pos hm0 hg) hmI
    have hAeq : A * (m + I) = m * g := div_mul_cancel₀ _ hmI.ne'
    set X : ℝ → ℝ := fun s => A * (s * s) / 2 with hX
    have hXd : ∀ t, HasDerivAt X (A * t) t := fun t => by
      have h := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul A).div_const 2
      exact h.congr_deriv (by ring)
    have hVd : ∀ t, HasDerivAt (fun s : ℝ => A * s) A t := fun t => by
      have h := (hasDerivAt_id' t).const_mul A
      exact h.congr_deriv (by ring)
    have hmn : 0 < m * n := mul_pos hm0 hn
    refine ⟨X, X, fun s => A * s, fun s => A * s, fun _ => A, fun _ => A,
      fun t => vec (Real.sin (X t)) 0 (-Real.cos (X t)), -(I * A), |-(I * A)| / (m * n),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hX]
    · simp [hX]
    · simp
    · simp
    · intro s hs t ht hst
      have hs' : 0 ≤ s := hs
      show A * (s * s) / 2 < A * (t * t) / 2
      nlinarith [mul_pos (mul_pos hA0 (sub_pos.2 hst)) (by linarith : (0 : ℝ) < t + s)]
    · exact div_nonneg (abs_nonneg _) hmn.le
    · exact le_of_eq (div_mul_cancel₀ _ hmn.ne').symm
    · intro t _
      refine ⟨hXd t, hXd t, hVd t, hVd t, ?_, ?_, contact_mem β (X t), rot_contact (X t),
        place_contact (X t) (X t), fun p hp => place_ground β (X t) (X t) p hp, fun i => ?_⟩
      · show m * A = m * g + -(I * A)
        linear_combination hAeq
      · show I * A = -(-(I * A))
        ring
      · set c : V := vec (Real.sin (X t)) 0 (-Real.cos (X t)) with hc
        have hc0 : c 0 = Real.sin (X t) := rfl
        have hc1 : c 1 = 0 := rfl
        have hc2 : c 2 = -Real.cos (X t) := rfl
        fin_cases i
        · have hfun : (fun s => place (X s) (X s) c 0)
              = fun s => X s + (Real.cos (X s) * c 0 + Real.sin (X s) * c 2) := rfl
          show HasDerivAt (fun s => place (X s) (X s) c 0) 0 t
          rw [hfun]
          refine ((hXd t).add ((((hXd t).cos).mul_const (c 0)).add
            (((hXd t).sin).mul_const (c 2)))).congr_deriv ?_
          rw [hc0, hc2]
          linear_combination (-(A * t)) * Real.sin_sq_add_cos_sq (X t)
        · have hfun : (fun s => place (X s) (X s) c 1) = fun _ => (0 : ℝ) + c 1 := rfl
          show HasDerivAt (fun s => place (X s) (X s) c 1) 0 t
          rw [hfun]
          exact hasDerivAt_const t _
        · have hfun : (fun s => place (X s) (X s) c 2)
              = fun s => 1 + (-Real.sin (X s) * c 0 + Real.cos (X s) * c 2) := rfl
          show HasDerivAt (fun s => place (X s) (X s) c 2) 0 t
          rw [hfun]
          refine ((((((hXd t).sin).neg).mul_const (c 0)).add
            (((hXd t).cos).mul_const (c 2))).const_add 1).congr_deriv ?_
          rw [hc0, hc2]
          ring
