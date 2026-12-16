import OMAStatements.S_mo_36108
import Mathlib

namespace OMA.mo_36108_proof

open OMA.S_mo_36108

/-- the standard basis vectors of the plane -/
noncomputable def e1 (i : Fin 2) : Euc 1 := EuclideanSpace.single i 1

/-- the unit circle parametrized by angle -/
noncomputable def circ (a : ℝ) : Euc 1 := Real.cos a • e1 0 + Real.sin a • e1 1

lemma circ_zero (a : ℝ) : circ a 0 = Real.cos a := by
  simp [circ, e1]

lemma circ_one (a : ℝ) : circ a 1 = Real.sin a := by
  simp [circ, e1]

lemma norm_circ (a : ℝ) : ‖circ a‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, circ_zero, circ_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]

lemma contDiff_circ : ContDiff ℝ 1 circ := by
  show ContDiff ℝ 1 (fun a : ℝ => Real.cos a • e1 0 + Real.sin a • e1 1)
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- the first coordinate of a point of `ℝ³` -/
noncomputable def θ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)

lemma θ_single (a : ℝ) : θ (EuclideanSpace.single 0 a) = a := by
  simp [θ]

/-- the ambient map `x ↦ circ (x₀)` -/
noncomputable def Hf (x : Euc 2) : Euc 1 := circ (θ x)

lemma contDiff_Hf : ContDiff ℝ 1 Hf :=
  contDiff_circ.comp θ.contDiff

lemma mem_circ (a : ℝ) : circ a ∈ Metric.sphere (0 : Euc 1) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_circ a)

/-- the circle map into the sphere -/
noncomputable def gS (a : ℝ) : Sphere 1 := ⟨circ a, mem_circ a⟩

lemma continuous_gS : Continuous gS :=
  (contDiff_circ.continuous).subtype_mk mem_circ

/-- the map `S² → S¹` -/
noncomputable def gmap : SphereMap 2 1 :=
  ⟨fun x => gS (θ (x : Euc 2)), continuous_gS.comp (θ.continuous.comp continuous_subtype_val)⟩

/-- the base point -/
noncomputable def pt (a : ℝ) (ha : ‖a‖ = 1) : Sphere 2 :=
  ⟨EuclideanSpace.single 0 a, mem_sphere_zero_iff_norm.2 (by rw [EuclideanSpace.norm_single, ha])⟩

end OMA.mo_36108_proof

open OMA.S_mo_36108 OMA.mo_36108_proof in
theorem OMA.solution : type_of% @OMA.S_mo_36108.main := by
  refine ⟨2, 1, 1, by norm_num, by norm_num, ?_⟩
  try intro _
  let p : Sphere 2 := pt 1 (by simp)
  let f : SphereMap 2 1 := ContinuousMap.const _ (gmap p)
  have hSB : SphereBound f 0 := by
    refine ⟨le_rfl, fun _ => (gmap p : Euc 1), fun x => rfl, contDiffOn_const, fun x => ?_⟩
    exact ⟨0, hasFDerivWithinAt_const _ _ _, fun v _ => by simp⟩
  have hcs : classStretch f ≤ 0 := by
    unfold classStretch
    refine csInf_le ⟨0, ?_⟩ ⟨f, ContinuousMap.Homotopic.refl f, hSB⟩
    rintro L ⟨g', -, hL, -⟩
    exact hL
  refine ⟨f, gmap, ⟨0, hSB⟩, ⟨p, rfl, fun q _ _ hq => ?_⟩, ⟨Hf, contDiff_Hf.contDiffOn,
    fun x _ => mem_circ _, fun x => rfl⟩, ?_⟩
  · refine Eq.trans ?_ (pow_one (M := HomotopyGroup.Pi 2 (Sphere 1) (f p)) _).symm
    refine Quotient.sound ?_
    show Nonempty (ContinuousMap.HomotopyRel _ _ _)
    refine ⟨{ toFun := fun tx => gS ((1 - (tx.1 : ℝ)) * θ (q tx.2 : Euc 2) + (tx.1 : ℝ) * θ (p : Euc 2)),
              continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · exact continuous_gS.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (θ.continuous.comp (continuous_subtype_val.comp (q.continuous.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
    · intro y
      show gS _ = gS (θ (q y : Euc 2))
      congr 1
      simp [Set.Icc.coe_zero, Set.Icc.coe_one]
    · intro y
      show gS _ = gS (θ (p : Euc 2))
      congr 1
      simp [Set.Icc.coe_zero, Set.Icc.coe_one]
    · intro t y hy
      show gS ((1 - (t : ℝ)) * θ (q y : Euc 2) + (t : ℝ) * θ (p : Euc 2)) = gS (θ (q y : Euc 2))
      rw [hq y hy]
      congr 1
      ring
  · rintro H ⟨hC, -, hHg⟩ hB
    have hD : DifferentiableOn ℝ H (disk 2) := hC.differentiableOn (by simp)
    have hbd : ∀ x ∈ disk 2, ‖fderivWithin ℝ H (disk 2) x‖ ≤ 0 := fun x hx =>
      le_trans (hB x hx) (by rw [Nat.cast_one, one_mul]; exact hcs)
    let p' : Sphere 2 := pt (-1) (by simp)
    have hpd : ∀ z : Sphere 2, (z : Euc 2) ∈ disk 2 := fun z => by
      show (z : Euc 2) ∈ Metric.closedBall 0 1
      exact mem_closedBall_zero_iff.2 (le_of_eq (mem_sphere_zero_iff_norm.1 z.2))
    have h1 := Convex.norm_image_sub_le_of_norm_fderivWithin_le hD hbd
      (convex_closedBall (0 : Euc 2) 1) (hpd p) (hpd p')
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hHg p', hHg p] at h1
    have h2 : circ (θ (EuclideanSpace.single 0 (-1))) = circ (θ (EuclideanSpace.single 0 1)) := h1
    rw [θ_single, θ_single] at h2
    have h3 := congrArg (fun v : Euc 1 => v 1) h2
    simp only [circ_one, Real.sin_neg] at h3
    have h4 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
    linarith
