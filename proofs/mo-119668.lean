import OMAStatements.S_mo_119668
import Mathlib

/-! Own proof. The angular kernel `k_A(w) = ‖Aw‖ |sin ∠(Ax, Aw)| / ‖Ax‖` is invariant under
`A ↦ cA` (`c > 0`), so the Lagrangian is the integral of `k(w)` against the nonnegative
measure `ν = ray_*(positive) - ray_*(negative)`, which is nonzero by hypothesis. Pointwise,
`‖w‖ |sin ∠(a, w)| = ‖w - (⟪a,w⟫/‖a‖²) a‖`, so `k_A` is a seminorm in `w` (triangle inequality,
absolute homogeneity), and it is positive for `v ⊥ x`, `v ≠ 0`, because an SPD operator is
injective and `Av` is not parallel to `Ax`. Integrability: `k_A(w) ≤ ‖w‖ · ratio A x`. -/

namespace OMA.P_mo_119668
open OMA.S_mo_119668 MeasureTheory InnerProductGeometry
open scoped InnerProductSpace

lemma sin_mul_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a w : F)
    (ha : a ≠ 0) :
    ‖w‖ * |Real.sin (angle a w)| = ‖w - (⟪a, w⟫_ℝ / ‖a‖ ^ 2) • a‖ := by
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hsq : (‖w‖ * |Real.sin (angle a w)|) ^ 2 = ‖w - (⟪a, w⟫_ℝ / ‖a‖ ^ 2) • a‖ ^ 2 := by
    simp only [mul_pow, sq_abs, Real.sin_sq, cos_angle, norm_sub_sq_real, norm_smul,
      real_inner_smul_right, Real.norm_eq_abs, real_inner_comm a w]
    by_cases hw : w = 0
    · subst hw
      simp
    · have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      field_simp
      try ring
  exact (pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

variable {n : ℕ}

lemma spd_inj (A : SPD n) {u : E n} (hu : A.val u = 0) : u = 0 := by
  by_contra h
  have h2 := A.property.2 u h
  rw [hu, inner_zero_right] at h2
  exact lt_irrefl 0 h2

lemma spd_ne_zero (A : SPD n) : A.val ≠ 0 := by
  intro h
  have hu : (EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) : E n) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : E n => z 0) h0
    simp at h1
  have h2 := A.property.2 _ hu
  rw [h, ContinuousLinearMap.zero_apply, inner_zero_right] at h2
  exact lt_irrefl 0 h2

lemma ker_ray (A : SPD n) (x w : E n) :
    angularKernel (rayRepresentative A) x w = angularKernel A x w := by
  have hc : ‖A.val‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (spd_ne_zero A))
  unfold angularKernel
  show (‖(‖A.val‖⁻¹ • A.val) w‖ / ‖(‖A.val‖⁻¹ • A.val) x‖) *
      |Real.sin (angle ((‖A.val‖⁻¹ • A.val) x) ((‖A.val‖⁻¹ • A.val) w))| = _
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, angle_smul_smul hc,
    norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

lemma ker_nonneg (A : SPD n) (x w : E n) : 0 ≤ angularKernel A x w := by
  unfold angularKernel
  positivity

lemma ker_le (A : SPD n) (x w : E n) : angularKernel A x w ≤ ‖w‖ * ratio A x := by
  unfold angularKernel ratio
  have h1 : |Real.sin (angle (A.val x) (A.val w))| ≤ 1 := Real.abs_sin_le_one _
  have h2 : ‖A.val w‖ ≤ ‖A.val‖ * ‖w‖ := A.val.le_opNorm w
  have h3 : 0 ≤ ‖A.val w‖ / ‖A.val x‖ := by positivity
  calc ‖A.val w‖ / ‖A.val x‖ * |Real.sin (angle (A.val x) (A.val w))|
      ≤ ‖A.val w‖ / ‖A.val x‖ * 1 := mul_le_mul_of_nonneg_left h1 h3
    _ = ‖A.val w‖ / ‖A.val x‖ := mul_one _
    _ ≤ (‖A.val‖ * ‖w‖) / ‖A.val x‖ := div_le_div_of_nonneg_right h2 (norm_nonneg _)
    _ = ‖w‖ * (‖A.val‖ / ‖A.val x‖) := by ring

lemma meas_apply (v : E n) : Measurable fun A : SPD n => A.val v :=
  (ContinuousLinearMap.measurable_apply v).comp measurable_subtype_coe

lemma ker_meas (x w : E n) : Measurable fun A : SPD n => angularKernel A x w := by
  unfold angularKernel InnerProductGeometry.angle
  have h1 := meas_apply (n := n) x
  have h2 := meas_apply (n := n) w
  exact (h2.norm.div h1.norm).mul (continuous_abs.measurable.comp
    (Real.continuous_sin.measurable.comp (Real.continuous_arccos.measurable.comp
      ((h1.inner (𝕜 := ℝ) h2).div (h1.norm.mul h2.norm)))))

lemma ray_meas : Measurable (rayRepresentative (n := n)) := by
  have hc : Continuous fun A : SPD n =>
      (⟨‖A.val‖⁻¹ • A.val, (rayRepresentative A).2⟩ : SPD n) :=
    Continuous.subtype_mk ((continuous_subtype_val.norm.inv₀
      fun A => norm_ne_zero_iff.mpr (spd_ne_zero A)).smul continuous_subtype_val) _
  exact hc.measurable

lemma ker_int (μ : Measure (SPD n)) (x w : E n) (hr : Integrable (fun A => ratio A x) μ) :
    Integrable (fun A => angularKernel A x w) μ := by
  refine (hr.const_mul ‖w‖).mono' (ker_meas x w).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun A => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ker_nonneg A x w)]
    exact ker_le A x w

lemma ker_pos (A : SPD n) {x v : E n} (hx : ‖x‖ = 1) (hxv : ⟪x, v⟫_ℝ = 0) (hv : v ≠ 0) :
    0 < angularKernel A x v := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    exact zero_ne_one hx
  have hAx : A.val x ≠ 0 := fun h => hx0 (spd_inj A h)
  have hAv : A.val v ≠ 0 := fun h => hv (spd_inj A h)
  have hnot : ∀ r : ℝ, r ≠ 0 → A.val v ≠ r • A.val x := by
    intro r hr h
    have h2 : A.val (v - r • x) = 0 := by rw [map_sub, map_smul, h, sub_self]
    have h3 : v = r • x := sub_eq_zero.mp (spd_inj A h2)
    have h4 : ⟪x, v⟫_ℝ = r := by
      rw [h3, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
      ring
    exact hr (h4.symm.trans hxv)
  have hθ0 : angle (A.val x) (A.val v) ≠ 0 := by
    intro h
    obtain ⟨-, r, hr, hrv⟩ := angle_eq_zero_iff.mp h
    exact hnot r hr.ne' hrv
  have hθπ : angle (A.val x) (A.val v) ≠ Real.pi := by
    intro h
    obtain ⟨-, r, hr, hrv⟩ := angle_eq_pi_iff.mp h
    exact hnot r hr.ne hrv
  have hs : 0 < Real.sin (angle (A.val x) (A.val v)) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (angle_nonneg _ _) (Ne.symm hθ0))
      (lt_of_le_of_ne (angle_le_pi _ _) hθπ)
  unfold angularKernel
  rw [abs_of_pos hs]
  exact mul_pos (div_pos (norm_pos_iff.mpr hAv) (norm_pos_iff.mpr hAx)) hs

lemma ker_smul (A : SPD n) (x v : E n) (c : ℝ) :
    angularKernel A x (c • v) = |c| * angularKernel A x v := by
  unfold angularKernel
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  rcases lt_trichotomy c 0 with hc | hc | hc
  · rw [angle_smul_right_of_neg _ _ hc, angle_neg_right, Real.sin_pi_sub]
    ring
  · subst hc
    simp
  · rw [angle_smul_right_of_pos _ _ hc]
    ring

noncomputable def proj (A : SPD n) (x w : E n) : E n :=
  A.val w - (⟪A.val x, A.val w⟫_ℝ / ‖A.val x‖ ^ 2) • A.val x

lemma proj_add (A : SPD n) (x u v : E n) : proj A x (u + v) = proj A x u + proj A x v := by
  unfold proj
  rw [map_add, inner_add_right, add_div, add_smul]
  abel

lemma ker_eq (A : SPD n) (x w : E n) (hAx : A.val x ≠ 0) :
    angularKernel A x w = ‖proj A x w‖ / ‖A.val x‖ := by
  unfold angularKernel proj
  rw [← sin_mul_norm (A.val x) (A.val w) hAx]
  ring

lemma ker_add (A : SPD n) {x : E n} (hx : ‖x‖ = 1) (u v : E n) :
    angularKernel A x (u + v) ≤ angularKernel A x u + angularKernel A x v := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    exact zero_ne_one hx
  have hAx : A.val x ≠ 0 := fun h => hx0 (spd_inj A h)
  rw [ker_eq A x (u + v) hAx, ker_eq A x u hAx, ker_eq A x v hAx, ← add_div, proj_add]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)

end OMA.P_mo_119668

open OMA.S_mo_119668 OMA.P_mo_119668 MeasureTheory
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_119668.main := by
  intro n pos neg _ _ hle hne hipos _ x hx
  have hray := ray_meas (n := n)
  have hmap : ∀ (μ : Measure (SPD n)) (w : E n),
      ∫ A, angularKernel A x w ∂(Measure.map rayRepresentative μ) =
        ∫ A, angularKernel A x w ∂μ := by
    intro μ w
    rw [integral_map hray.aemeasurable (ker_meas x w).aestronglyMeasurable]
    simp only [ker_ray]
  have hi₁ : ∀ w : E n,
      Integrable (fun A => angularKernel A x w) (Measure.map rayRepresentative pos) := by
    intro w
    rw [integrable_map_measure (ker_meas x w).aestronglyMeasurable hray.aemeasurable]
    have hcomp : ((fun A => angularKernel A x w) ∘ rayRepresentative) =
        fun A => angularKernel A x w := funext fun A => ker_ray A x w
    rw [hcomp]
    exact ker_int pos x w (hipos x hx)
  have hsuble : Measure.map rayRepresentative pos - Measure.map rayRepresentative neg ≤
      Measure.map rayRepresentative pos := Measure.sub_le
  have hrep : ∀ w : E n, lagrangian pos neg x w =
      ∫ A, angularKernel A x w ∂(Measure.map rayRepresentative pos -
        Measure.map rayRepresentative neg) := by
    intro w
    unfold lagrangian
    rw [← hmap pos w, ← hmap neg w]
    have h := integral_add_measure ((hi₁ w).mono_measure hsuble) ((hi₁ w).mono_measure hle)
    rw [Measure.sub_add_cancel_of_le hle] at h
    rw [h]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lagrangian
    have h0 : ∀ A : SPD n, angularKernel A x 0 = 0 := fun A => by
      unfold angularKernel
      simp
    simp only [h0, integral_zero, sub_zero]
  · intro v hxv hv
    rw [hrep v]
    have hpos : ∀ A : SPD n, 0 < angularKernel A x v := fun A => ker_pos A hx hxv hv
    have hint := (hi₁ v).mono_measure hsuble
    rw [integral_pos_iff_support_of_nonneg (fun A => (hpos A).le) hint]
    have hsupp : Function.support (fun A => angularKernel A x v) = Set.univ :=
      Set.eq_univ_of_forall fun A => (hpos A).ne'
    rw [hsupp, Measure.measure_univ_pos]
    intro h0
    apply hne
    have h := Measure.sub_add_cancel_of_le hle
    rw [h0, zero_add] at h
    exact h
  · intro c v _
    unfold lagrangian
    simp only [ker_smul]
    rw [integral_const_mul, integral_const_mul]
    ring
  · intro u v _ _
    rw [hrep (u + v), hrep u, hrep v,
      ← integral_add ((hi₁ u).mono_measure hsuble) ((hi₁ v).mono_measure hsuble)]
    exact integral_mono ((hi₁ (u + v)).mono_measure hsuble)
      (((hi₁ u).mono_measure hsuble).add ((hi₁ v).mono_measure hsuble))
      (fun A => ker_add A hx u v)
