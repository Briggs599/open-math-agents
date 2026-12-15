import OMAStatements.S_mo_155439
import Mathlib

namespace OMA.mo_155439_proof

open Polynomial WeierstrassCurve OMA.S_mo_155439

lemma key {L : Type} [Field L] [CharZero L] (z w : L) (h5 : z - 5 ≠ 0) (h16 : z - 16 ≠ 0)
    (hw : w ^ 2 - w = z ^ 3 - z ^ 2 - 10 * z - 20) :
    (((2 * w - 1) * mapXDerivative z - 1) / 2) ^ 2 + ((2 * w - 1) * mapXDerivative z - 1) / 2
      = mapX z ^ 3 - mapX z ^ 2 - 7820 * mapX z - 263580 := by
  have e : (((2 * w - 1) * mapXDerivative z - 1) / 2) ^ 2 +
      ((2 * w - 1) * mapXDerivative z - 1) / 2
      = ((4 * (w ^ 2 - w) + 1) * mapXDerivative z ^ 2 - 1) / 4 := by ring
  rw [e, hw]
  unfold mapX mapXDerivative
  field_simp
  ring

lemma X_ne_algebraMap (c : ℚ[X]) (hc : c.natDegree = 0) :
    (RatFunc.X : RatFunc ℚ) ≠ algebraMap ℚ[X] (RatFunc ℚ) c := by
  intro h
  rw [← RatFunc.algebraMap_X] at h
  have h2 := RatFunc.algebraMap_injective ℚ h
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X, hc] at h3
  exact one_ne_zero h3

lemma X_sub5 : (RatFunc.X : RatFunc ℚ) - 5 ≠ 0 := by
  refine sub_ne_zero.mpr ?_
  have h := X_ne_algebraMap (5 : ℚ[X]) (by simp)
  rwa [map_ofNat] at h

lemma X_sub16 : (RatFunc.X : RatFunc ℚ) - 16 ≠ 0 := by
  refine sub_ne_zero.mpr ?_
  have h := X_ne_algebraMap (16 : ℚ[X]) (by simp)
  rwa [map_ofNat] at h

lemma four_subX : (4 : RatFunc ℚ) - RatFunc.X ≠ 0 := by
  refine sub_ne_zero.mpr ?_
  have h := X_ne_algebraMap (4 : ℚ[X]) (by simp)
  rw [map_ofNat] at h
  exact fun e => h e.symm

lemma z_sub5 : xCoord model - 5 ≠ 0 := by
  have h : xCoord model - 5 =
      algebraMap (RatFunc ℚ) (CurveField model) ((RatFunc.X : RatFunc ℚ) - 5) := by
    unfold xCoord
    rw [map_sub, map_ofNat]
  rw [h]
  exact (_root_.map_ne_zero _).mpr X_sub5

lemma z_sub16 : xCoord model - 16 ≠ 0 := by
  have h : xCoord model - 16 =
      algebraMap (RatFunc ℚ) (CurveField model) ((RatFunc.X : RatFunc ℚ) - 16) := by
    unfold xCoord
    rw [map_sub, map_ofNat]
  rw [h]
  exact (_root_.map_ne_zero _).mpr X_sub16

lemma eval_weier (W : Affine ℚ) {L : Type} [CommRing L] (φ : ℚ[X] →+* L) (y : L) :
    W.polynomial.eval₂ φ y = y ^ 2 + φ (C W.a₁ * X + C W.a₃) * y -
      φ (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  unfold WeierstrassCurve.Affine.polynomial
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]

lemma hw_model : yCoord model ^ 2 - yCoord model =
    xCoord model ^ 3 - xCoord model ^ 2 - 10 * xCoord model - 20 := by
  have h : (model.polynomial.map (algebraMap ℚ[X] (RatFunc ℚ))).eval₂
      (AdjoinRoot.of (equation model)) (AdjoinRoot.root (equation model)) = 0 :=
    AdjoinRoot.eval₂_root (equation model)
  rw [Polynomial.eval₂_map, eval_weier] at h
  have ha1 : model.a₁ = 0 := rfl
  have ha2 : model.a₂ = -1 := rfl
  have ha3 : model.a₃ = -1 := rfl
  have ha4 : model.a₄ = -10 := rfl
  have ha6 : model.a₆ = -20 := rfl
  simp only [ha1, ha2, ha3, ha4, ha6, RingHom.comp_apply, map_add, map_mul, map_pow, map_neg, map_zero,
    map_one, map_ofNat, RatFunc.algebraMap_X, ← AdjoinRoot.algebraMap_eq] at h
  simp only [xCoord, yCoord]
  linear_combination h

lemma R_not_const : ¬ ∃ c : ℚ, mapX (RatFunc.X : RatFunc ℚ) = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have hX5 := X_sub5
  have hX16 := X_sub16
  have hND : algebraMap ℚ[X] (RatFunc ℚ)
      (Polynomial.X * ((Polynomial.X - 5) ^ 2 * (Polynomial.X - 16) ^ 2) +
        110 * (Polynomial.X - 5) * (Polynomial.X - 16) ^ 2 + 121 * (Polynomial.X - 16) ^ 2 +
        1452 * (Polynomial.X - 5) ^ 2 * (Polynomial.X - 16) + 14641 * (Polynomial.X - 5) ^ 2) =
      mapX (RatFunc.X : RatFunc ℚ) *
        algebraMap ℚ[X] (RatFunc ℚ) ((Polynomial.X - 5) ^ 2 * (Polynomial.X - 16) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_X]
    unfold mapX
    field_simp
  rw [hc, ← RatFunc.algebraMap_C, ← map_mul] at hND
  have h2 := RatFunc.algebraMap_injective ℚ hND
  have e0 := congrArg (Polynomial.eval 0) h2
  have e1 := congrArg (Polynomial.eval 1) h2
  norm_num at e0 e1
  linarith

lemma R_transcendental : Transcendental ℚ (mapX (RatFunc.X : RatFunc ℚ)) := by
  convert RatFunc.transcendental_of_ne_C (f := mapX (RatFunc.X : RatFunc ℚ)) R_not_const
  all_goals first | rfl | exact Subsingleton.elim _ _

noncomputable def g : ℚ[X] →+* CurveField model :=
  Polynomial.eval₂RingHom (algebraMap ℚ (CurveField model)) (mapX (xCoord model))

lemma mapX_xCoord : mapX (xCoord model) =
    algebraMap (RatFunc ℚ) (CurveField model) (mapX (RatFunc.X : RatFunc ℚ)) := by
  unfold mapX
  simp only [map_add, map_div₀, map_pow, map_sub, map_ofNat, xCoord]

lemma hφ : nonZeroDivisors ℚ[X] ≤ (nonZeroDivisors (CurveField model)).comap g := by
  intro p hp
  rw [Submonoid.mem_comap]
  apply mem_nonZeroDivisors_of_ne_zero
  have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
  show Polynomial.eval₂ (algebraMap ℚ (CurveField model)) (mapX (xCoord model)) p ≠ 0
  rw [← Polynomial.aeval_def, mapX_xCoord, Polynomial.aeval_algebraMap_apply]
  exact (_root_.map_ne_zero _).mpr (fun h => R_transcendental ⟨p, hp0, h⟩)

noncomputable def ψ : RatFunc ℚ →+* CurveField model := RatFunc.liftRingHom g hφ

lemma hroot : (equation target).eval₂ ψ (mapY (xCoord model) (yCoord model)) = 0 := by
  show (target.polynomial.map (algebraMap ℚ[X] (RatFunc ℚ))).eval₂ ψ
    (mapY (xCoord model) (yCoord model)) = 0
  rw [Polynomial.eval₂_map, ψ, RatFunc.liftRingHom_comp_algebraMap, eval_weier]
  haveI : CharZero (CurveField model) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (CurveField model)).injective
  have hk := key (xCoord model) (yCoord model) z_sub5 z_sub16 hw_model
  simp only [target, g, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    map_neg, map_zero, map_one, map_ofNat, mapY]
  simp only [Polynomial.eval₂_zero, Polynomial.eval₂_one, Polynomial.eval₂_neg,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_C, map_ofNat, map_neg, map_one, map_zero]
  linear_combination hk

noncomputable def F : CurveField target →+* CurveField model :=
  AdjoinRoot.lift ψ (mapY (xCoord model) (yCoord model)) hroot

lemma lin_ne (a b : RatFunc ℚ) (hb : b ≠ 0) :
    algebraMap (RatFunc ℚ) (CurveField model) a +
      algebraMap (RatFunc ℚ) (CurveField model) b * yCoord model ≠ 0 := by
  intro h
  have hmk : AdjoinRoot.mk (equation model) (Polynomial.C a + Polynomial.C b * Polynomial.X) = 0 := by
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rw [AdjoinRoot.algebraMap_eq] at h
    exact h
  rw [AdjoinRoot.mk_eq_zero] at hmk
  have hdeg : (equation model).natDegree = 2 := by
    unfold equation
    rw [Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℚ)]
    exact model.natDegree_polynomial
  have hg0 : Polynomial.C a + Polynomial.C b * Polynomial.X ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : (RatFunc ℚ)[X] => p.coeff 1) h0
    simp at h1
    exact hb h1
  have hle := Polynomial.natDegree_le_of_dvd hmk hg0
  have h1 : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  omega

lemma jden_ne : jDenominator (xCoord model) (yCoord model) ≠ 0 := by
  have e1 : -5 * xCoord model + yCoord model + 19 =
      algebraMap (RatFunc ℚ) (CurveField model) (-5 * RatFunc.X + 19) +
        algebraMap (RatFunc ℚ) (CurveField model) 1 * yCoord model := by
    simp only [xCoord, map_add, map_mul, map_neg, map_one, map_ofNat]
    ring
  have e2 : 4 * xCoord model ^ 2 - xCoord model * yCoord model - 29 * xCoord model +
      4 * yCoord model + 51 =
      algebraMap (RatFunc ℚ) (CurveField model) (4 * RatFunc.X ^ 2 - 29 * RatFunc.X + 51) +
        algebraMap (RatFunc ℚ) (CurveField model) (4 - RatFunc.X) * yCoord model := by
    simp only [xCoord, map_add, map_mul, map_sub, map_pow, map_ofNat]
    ring
  unfold jDenominator
  rw [e1, e2]
  exact mul_ne_zero (lin_ne _ _ one_ne_zero) (pow_ne_zero _ (lin_ne _ _ four_subX))

end OMA.mo_155439_proof

open OMA.mo_155439_proof

theorem OMA.solution : type_of% @OMA.S_mo_155439.main := by
  refine ⟨jden_ne, F.toRatAlgHom, ?_, ?_⟩
  · rw [RingHom.toRatAlgHom_apply]
    show F (algebraMap (RatFunc ℚ) _ RatFunc.X) = _
    rw [AdjoinRoot.algebraMap_eq, F, AdjoinRoot.lift_of, ψ, RatFunc.liftRingHom_X, g,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  · rw [RingHom.toRatAlgHom_apply]
    show F (AdjoinRoot.root _) = _
    rw [F, AdjoinRoot.lift_root]
