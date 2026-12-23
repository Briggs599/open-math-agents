import OMAStatements.S_mo_447358
import Mathlib

namespace OMA.mo_447358_proof

open scoped TensorProduct
open OMA.S_mo_447358

universe u v w

section Slices

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Left multiplication by `c ⊗ 1`. -/
noncomputable def lm (B : Type v) [NonUnitalCStarAlgebra B] (c : A) :
    A ⊗[ℂ] B →ₗ[ℂ] A ⊗[ℂ] B :=
  LinearMap.rTensor B (LinearMap.mulLeft ℂ c)

/-- Right multiplication by `c ⊗ 1`. -/
noncomputable def rm (B : Type v) [NonUnitalCStarAlgebra B] (c : A) :
    A ⊗[ℂ] B →ₗ[ℂ] A ⊗[ℂ] B :=
  LinearMap.rTensor B (LinearMap.mulRight ℂ c)

theorem lm_tmul (c x : A) (y : B) : lm B c (x ⊗ₜ[ℂ] y) = (c * x) ⊗ₜ[ℂ] y := rfl

theorem rm_tmul (c x : A) (y : B) : rm B c (x ⊗ₜ[ℂ] y) = (x * c) ⊗ₜ[ℂ] y := rfl

theorem star_lm_mul (c : A) (s t : A ⊗[ℂ] B) :
    star (lm B c s) * lm B c t = star (lm B (star c * c) s) * t := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, star_zero, zero_mul]
  | add x y hx hy => simp only [map_add, star_add, add_mul, hx, hy]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul p q =>
      simp only [lm_tmul, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul, star_mul,
        star_star, mul_assoc]

theorem rm_mul_star (c : A) (s t : A ⊗[ℂ] B) :
    rm B c s * star (rm B c t) = s * star (rm B (c * star c) t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, star_zero, mul_zero]
    | add p q hp hq => simp only [map_add, star_add, mul_add, hp, hq]
    | tmul p q =>
      simp only [rm_tmul, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul, star_mul,
        star_star, mul_assoc]

variable {D : Type w} [NonUnitalCStarAlgebra D] (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D)

theorem ker_lm {t : A ⊗[ℂ] B} (ht : π t = 0) (c : A) : π (lm B c t) = 0 := by
  rw [← CStarRing.star_mul_self_eq_zero_iff, ← map_star, ← map_mul, star_lm_mul, map_mul, ht,
    mul_zero]

theorem ker_rm {t : A ⊗[ℂ] B} (ht : π t = 0) (c : A) : π (rm B c t) = 0 := by
  rw [← CStarRing.mul_star_self_eq_zero_iff, ← map_star, ← map_mul, rm_mul_star, map_mul, ht,
    zero_mul]

variable {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ B)

theorem coord_lm (c : A) (t : A ⊗[ℂ] B) (i : κ) :
    TensorProduct.equivFinsuppOfBasisRight b (lm B c t) i =
      c * TensorProduct.equivFinsuppOfBasisRight b t i := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finsupp.zero_apply, mul_zero]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, mul_add]
  | tmul x y => rw [lm_tmul, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, mul_smul_comm]

theorem coord_rm (c : A) (t : A ⊗[ℂ] B) (i : κ) :
    TensorProduct.equivFinsuppOfBasisRight b (rm B c t) i =
      TensorProduct.equivFinsuppOfBasisRight b t i * c := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finsupp.zero_apply, zero_mul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, add_mul]
  | tmul x y => rw [rm_tmul, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, smul_mul_assoc]

theorem eq_sum_coord (t : A ⊗[ℂ] B) (F : Finset κ)
    (h : ∀ i, i ∉ F → TensorProduct.equivFinsuppOfBasisRight b t i = 0) :
    t = ∑ i ∈ F, TensorProduct.equivFinsuppOfBasisRight b t i ⊗ₜ[ℂ] b i := by
  have h1 := TensorProduct.equivFinsuppOfBasisRight_symm_apply b
    (TensorProduct.equivFinsuppOfBasisRight b t)
  rw [LinearEquiv.symm_apply_apply] at h1
  refine h1.trans (Finsupp.sum_of_support_subset _ (fun i hi => ?_) _ fun i _ => ?_)
  · by_contra hF
    exact Finsupp.mem_support_iff.1 hi (h i hF)
  · exact TensorProduct.zero_tmul _ _

/-- In a shortest nonzero element of the kernel, the coefficients satisfy a commutation
relation. -/
theorem coord_comm {t : A ⊗[ℂ] B} (ht : π t = 0)
    (hmin : ∀ s : A ⊗[ℂ] B, s ≠ 0 → π s = 0 →
      (TensorProduct.equivFinsuppOfBasisRight b t).support.card ≤
        (TensorProduct.equivFinsuppOfBasisRight b s).support.card) (i j : κ) (a : A) :
    TensorProduct.equivFinsuppOfBasisRight b t j * a *
        TensorProduct.equivFinsuppOfBasisRight b t i =
      TensorProduct.equivFinsuppOfBasisRight b t i * a *
        TensorProduct.equivFinsuppOfBasisRight b t j := by
  obtain ⟨x, hx⟩ : ∃ x, x = TensorProduct.equivFinsuppOfBasisRight b t := ⟨_, rfl⟩
  rw [← hx]
  rw [← hx] at hmin
  by_cases hj : x j = 0
  · rw [hj, zero_mul, zero_mul, mul_zero]
  obtain ⟨s, hs⟩ : ∃ s, s = lm B (x j * a) t - rm B (a * x j) t := ⟨_, rfl⟩
  have hcs : ∀ k, TensorProduct.equivFinsuppOfBasisRight b s k =
      x j * a * x k - x k * (a * x j) := by
    intro k
    rw [hs, map_sub, Finsupp.sub_apply, coord_lm, coord_rm, ← hx]
  have hπs : π s = 0 := by
    rw [hs, map_sub, ker_lm π ht, ker_rm π ht, sub_zero]
  have hs0 : s = 0 := by
    by_contra hne
    have h1 := hmin s hne hπs
    have h2 : (TensorProduct.equivFinsuppOfBasisRight b s).support ⊂ x.support := by
      refine (Finset.ssubset_iff_of_subset fun k hk => ?_).2
        ⟨j, Finsupp.mem_support_iff.2 hj, fun hk => ?_⟩
      · rw [Finsupp.mem_support_iff] at hk ⊢
        intro h0
        apply hk
        rw [hcs, h0, mul_zero, zero_mul, sub_zero]
      · rw [Finsupp.mem_support_iff] at hk
        apply hk
        rw [hcs, mul_assoc, sub_self]
    exact absurd (Finset.card_lt_card h2) (not_lt.2 h1)
  have h3 := hcs i
  rw [hs0, map_zero, Finsupp.zero_apply] at h3
  rw [mul_assoc (x i)]
  exact sub_eq_zero.1 h3.symm

end Slices

/-! ### A bump near a character -/

section Bump

/-- In a commutative C⋆-algebra there are elements, not too small, on which finitely many given
elements act almost as scalars. -/
theorem bump_comm {S : Type u} [NonUnitalCommCStarAlgebra S] {κ : Type*} (F : Finset κ)
    (z : κ → S) (j : κ) (hz : z j ≠ 0) :
    ∃ (l : κ → ℂ) (c : ℝ), l j ≠ 0 ∧ 0 < c ∧ ∀ δ : ℝ, 0 < δ →
      ∃ w : S, c ≤ ‖w‖ ∧ ∀ i ∈ F, ‖w * z i - l i • w‖ ≤ δ := by
  obtain ⟨G, hG⟩ : ∃ G : Unitization ℂ S →ₐ[ℂ]
      C(WeakDual.characterSpace ℂ (Unitization ℂ S), ℂ),
      G = WeakDual.gelfandTransform ℂ (Unitization ℂ S) := ⟨_, rfl⟩
  have hiso : ∀ a, ‖G a‖ = ‖a‖ := by
    intro a
    rw [hG]
    have h := (gelfandTransform_isometry (Unitization ℂ S)).dist_eq a 0
    rwa [map_zero, dist_zero_right, dist_zero_right] at h
  have hsurj : Function.Surjective G := by
    rw [hG]
    exact (gelfandTransform_bijective (Unitization ℂ S)).2
  have hzj : G (z j : Unitization ℂ S) ≠ 0 := by
    intro h0
    have h1 := hiso (z j : Unitization ℂ S)
    rw [h0, norm_zero, Unitization.norm_inr] at h1
    exact hz (norm_eq_zero.1 h1.symm)
  obtain ⟨χ, hχ⟩ : ∃ χ, G (z j : Unitization ℂ S) χ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hzj (ContinuousMap.ext hcon)
  refine ⟨fun i => G (z i : Unitization ℂ S) χ, ‖G (z j : Unitization ℂ S) χ‖, hχ,
    norm_pos_iff.2 hχ, fun δ hδ => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖G (z j : Unitization ℂ S)‖ + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = δ / M := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  obtain ⟨g, hg⟩ : ∃ g : C(WeakDual.characterSpace ℂ (Unitization ℂ S), ℂ), ∀ x, g x =
      ((max 0 (1 - (∑ i ∈ F, ‖G (z i : Unitization ℂ S) x - G (z i : Unitization ℂ S) χ‖) / η) :
        ℝ) : ℂ) := by
    refine ⟨⟨fun x => ((max 0 (1 - (∑ i ∈ F, ‖G (z i : Unitization ℂ S) x -
      G (z i : Unitization ℂ S) χ‖) / η) : ℝ) : ℂ), ?_⟩, fun x => rfl⟩
    refine Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub
      (Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _)))
    exact ((G (z i : Unitization ℂ S)).continuous.sub continuous_const).norm
  obtain ⟨q, hq⟩ := hsurj g
  obtain ⟨w, hw⟩ : ∃ w : S, (w : Unitization ℂ S) = q * (z j : Unitization ℂ S) := by
    refine ⟨(q * (z j : Unitization ℂ S)).snd, Unitization.ext ?_ ?_⟩
    · rw [Unitization.fst_inr, Unitization.fst_mul, Unitization.fst_inr, mul_zero]
    · rw [Unitization.snd_inr]
  have hGw : ∀ x, G (w : Unitization ℂ S) x = g x * G (z j : Unitization ℂ S) x := by
    intro x
    rw [hw, map_mul, hq]
    rfl
  refine ⟨w, ?_, fun i hi => ?_⟩
  · rw [← Unitization.norm_inr (𝕜 := ℂ) w, ← hiso]
    refine le_trans (le_of_eq ?_) (ContinuousMap.norm_coe_le_norm _ χ)
    rw [hGw, hg]
    simp
  · rw [← Unitization.norm_inr (𝕜 := ℂ), ← hiso]
    refine (ContinuousMap.norm_le _ hδ.le).2 fun x => ?_
    have h1 : G ((w * z i - G (z i : Unitization ℂ S) χ • w : S) : Unitization ℂ S) x =
        g x * G (z j : Unitization ℂ S) x *
          (G (z i : Unitization ℂ S) x - G (z i : Unitization ℂ S) χ) := by
      rw [Unitization.inr_sub, Unitization.inr_mul, Unitization.inr_smul, map_sub, map_mul,
        map_smul, ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
        hGw, smul_eq_mul]
      ring
    rw [h1, norm_mul, norm_mul, hg]
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ i ∈ F, ‖G (z i : Unitization ℂ S) x -
      G (z i : Unitization ℂ S) χ‖ := ⟨_, rfl⟩
    rw [← hs]
    have hts : ‖G (z i : Unitization ℂ S) x - G (z i : Unitization ℂ S) χ‖ ≤ s := by
      rw [hs]
      exact Finset.single_le_sum
        (f := fun i => ‖G (z i : Unitization ℂ S) x - G (z i : Unitization ℂ S) χ‖)
        (fun _ _ => norm_nonneg _) hi
    have ht0 := norm_nonneg (G (z i : Unitization ℂ S) x - G (z i : Unitization ℂ S) χ)
    have hs0 : 0 ≤ s := ht0.trans hts
    have hzM : ‖G (z j : Unitization ℂ S) x‖ ≤ M := by
      rw [hM]
      exact (ContinuousMap.norm_coe_le_norm _ x).trans (le_add_of_nonneg_right zero_le_one)
    rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    have h2 : max 0 (1 - s / η) *
        ‖G (z i : Unitization ℂ S) x - G (z i : Unitization ℂ S) χ‖ ≤ η := by
      rcases le_total η s with h | h
      · have h3 : 1 - s / η ≤ 0 := sub_nonpos.2 ((one_le_div hη0).2 h)
        rw [max_eq_left h3, zero_mul]
        exact hη0.le
      · have h3 : max 0 (1 - s / η) ≤ 1 :=
          max_le zero_le_one (sub_le_self _ (div_nonneg hs0 hη0.le))
        calc max 0 (1 - s / η) * ‖G (z i : Unitization ℂ S) x - G (z i : Unitization ℂ S) χ‖
            ≤ 1 * η := mul_le_mul h3 (hts.trans h) ht0 zero_le_one
          _ = η := one_mul η
    calc max 0 (1 - s / η) * ‖G (z j : Unitization ℂ S) x‖ *
          ‖G (z i : Unitization ℂ S) x - G (z i : Unitization ℂ S) χ‖
        = ‖G (z j : Unitization ℂ S) x‖ * (max 0 (1 - s / η) *
          ‖G (z i : Unitization ℂ S) x - G (z i : Unitization ℂ S) χ‖) := by ring
      _ ≤ M * η := mul_le_mul hzM h2 (mul_nonneg (le_max_left _ _) ht0) hM0.le
      _ = δ := by
        rw [hη]
        field_simp

/-- The same for commuting normal elements of any C⋆-algebra. -/
theorem bump {A : Type u} [NonUnitalCStarAlgebra A] {κ : Type*} (F : Finset κ)
    (z : κ → A) (j : κ) (hz : z j ≠ 0) (h1 : ∀ i k, z i * z k = z k * z i)
    (h2 : ∀ i k, z i * star (z k) = star (z k) * z i) :
    ∃ (l : κ → ℂ) (c : ℝ), l j ≠ 0 ∧ 0 < c ∧ ∀ δ : ℝ, 0 < δ →
      ∃ w : A, c ≤ ‖w‖ ∧ ∀ i ∈ F, ‖w * z i - l i • w‖ ≤ δ := by
  have hc : IsMulCommutative (NonUnitalStarAlgebra.adjoin ℂ (Set.range z)) := by
    refine NonUnitalStarAlgebra.isMulCommutative_adjoin ℂ ?_ ?_
    · rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
      exact h1 i k
    · rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
      exact h2 i k
  have hcomm := (NonUnitalStarSubalgebra.nonUnitalCommRingTopologicalClosure
    (NonUnitalStarAlgebra.adjoin ℂ (Set.range z)) fun x y => hc.is_comm.comm x y).mul_comm
  haveI hcl : IsClosed ((NonUnitalStarAlgebra.adjoin ℂ (Set.range z)).topologicalClosure :
      Set A) := NonUnitalStarSubalgebra.isClosed_topologicalClosure _
  letI : NonUnitalCommCStarAlgebra
      (NonUnitalStarAlgebra.adjoin ℂ (Set.range z)).topologicalClosure :=
    { NonUnitalStarSubalgebra.nonUnitalCStarAlgebra
        (NonUnitalStarAlgebra.adjoin ℂ (Set.range z)).topologicalClosure with
      mul_comm := hcomm }
  have hmem : ∀ i, z i ∈ (NonUnitalStarAlgebra.adjoin ℂ (Set.range z)).topologicalClosure :=
    fun i => NonUnitalStarSubalgebra.le_topologicalClosure _
      (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)
  obtain ⟨l, c, hl, hc0, h⟩ := bump_comm F (fun i => (⟨z i, hmem i⟩ :
    (NonUnitalStarAlgebra.adjoin ℂ (Set.range z)).topologicalClosure)) j
    (fun h0 => hz (congrArg Subtype.val h0))
  refine ⟨l, c, hl, hc0, fun δ hδ => ?_⟩
  obtain ⟨w, hw, hw2⟩ := h δ hδ
  exact ⟨w.1, hw, fun i hi => hw2 i hi⟩

end Bump

/-! ### Norms of elementary tensors -/

section Norms

variable {A : Type u} {B : Type v} {D : Type w} [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D] (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D)

theorem map_star_mul_self (a : A) (y : B) :
    ‖π ((star a * a) ⊗ₜ[ℂ] (star y * y))‖ = ‖π (a ⊗ₜ[ℂ] y)‖ ^ 2 := by
  rw [← Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.star_tmul, map_mul, map_star,
    CStarRing.norm_star_mul_self, sq]

section Order

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
  [PartialOrder D] [StarOrderedRing D]

theorem map_nonneg_tmul {a : A} {y : B} (ha : 0 ≤ a) (hy : 0 ≤ y) : 0 ≤ π (a ⊗ₜ[ℂ] y) := by
  obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 ha
  obtain ⟨t, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hy
  rw [← Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.star_tmul, map_mul, map_star]
  exact star_mul_self_nonneg _

theorem bound_order (y : B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : A, ‖π (a ⊗ₜ[ℂ] y)‖ ≤ C * ‖a‖ := by
  let f : A →ₗ[ℂ] D :=
    { toFun := fun a => π (a ⊗ₜ[ℂ] (star y * y))
      map_add' := fun a a' => by rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun r a => by
        rw [← TensorProduct.smul_tmul', map_smul]
        rfl }
  obtain ⟨C, hC⟩ := PositiveLinearMap.exists_norm_apply_le
    (PositiveLinearMap.mk₀ f fun a ha => map_nonneg_tmul π ha (star_mul_self_nonneg y))
  refine ⟨C + 1, by positivity, fun a => ?_⟩
  have h1 : ‖π ((star a * a) ⊗ₜ[ℂ] (star y * y))‖ ≤ C * ‖star a * a‖ := hC (star a * a)
  rw [map_star_mul_self, CStarRing.norm_star_mul_self] at h1
  have hC0 : (0 : ℝ) ≤ C := C.2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans ?_)
  have h2 : 0 ≤ ‖a‖ * ‖a‖ := mul_self_nonneg _
  have h3 : 0 ≤ ((C : ℝ) ^ 2 + C + 1) * (‖a‖ * ‖a‖) := mul_nonneg (by positivity) h2
  linarith [show ((C + 1) * ‖a‖ : ℝ) ^ 2 - C * (‖a‖ * ‖a‖) =
    ((C : ℝ) ^ 2 + C + 1) * (‖a‖ * ‖a‖) by ring]

/-- Cutting a positive element at half of its norm. -/
theorem cut {p : A} (hp : 0 ≤ p) (hp0 : p ≠ 0) : ∃ q r : A, 0 ≤ q ∧ q ≠ 0 ∧ 0 ≤ r ∧
    0 ≤ ((‖p‖ / 2 : ℝ) : ℂ) • (q * q) ∧
    q * p * q = r + ((‖p‖ / 2 : ℝ) : ℂ) • (q * q) := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = ‖p‖ / 2 := ⟨_, rfl⟩
  have hpos : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hα0 : 0 < α := by
    rw [hα]
    positivity
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ x, f x = max (x - α) 0 := ⟨_, fun _ => rfl⟩
  have hfc : Continuous f := by
    have h : f = fun x => max (x - α) 0 := funext hf
    rw [h]
    exact (continuous_id.sub continuous_const).max continuous_const
  have hf0 : f 0 = 0 := by
    rw [hf, zero_sub]
    exact max_eq_right (neg_nonpos.2 hα0.le)
  have hfn : ∀ x, 0 ≤ f x := fun x => by
    rw [hf]
    exact le_max_right _ _
  have hpsa : IsSelfAdjoint p := IsSelfAdjoint.of_nonneg hp
  have hid : cfcₙ (fun x : ℝ => x) p = p := cfcₙ_id' ℝ p hpsa
  have hff : cfcₙ (fun x => f x * f x) p = cfcₙ f p * cfcₙ f p :=
    cfcₙ_mul f f p hfc.continuousOn hf0 hfc.continuousOn hf0
  have hffc : Continuous fun x => f x * f x := hfc.mul hfc
  have hff0 : f 0 * f 0 = 0 := by rw [hf0, zero_mul]
  have hα2 : cfcₙ (fun x => α * (f x * f x)) p = (α : ℂ) • (cfcₙ f p * cfcₙ f p) := by
    rw [cfcₙ_const_mul α (fun x => f x * f x) p hffc.continuousOn hff0, hff]
    exact (Complex.coe_smul α _).symm
  have h4 : cfcₙ f p * p * cfcₙ f p = cfcₙ (fun x => f x * x * f x) p := by
    rw [cfcₙ_mul (fun x => f x * x) f p (hfc.mul continuous_id).continuousOn
      (mul_zero _) hfc.continuousOn hf0,
      cfcₙ_mul f (fun x => x) p hfc.continuousOn hf0 continuous_id.continuousOn rfl, hid]
  rw [← hα]
  refine ⟨cfcₙ f p, cfcₙ (fun x => f x * f x * f x) p, cfcₙ_nonneg fun x _ => hfn x, ?_,
    cfcₙ_nonneg fun x _ => mul_nonneg (mul_nonneg (hfn x) (hfn x)) (hfn x), ?_, ?_⟩
  · intro h0
    have h5 : ‖p‖ ≤ α := by
      rw [← hid]
      refine norm_cfcₙ_le fun x hx => ?_
      have h6 := norm_apply_le_norm_cfcₙ f p hx hfc.continuousOn hf0 hpsa
      rw [h0, norm_zero] at h6
      have h7 : f x = 0 := norm_le_zero_iff.1 h6
      have h8 : x - α ≤ f x := by
        rw [hf]
        exact le_max_left _ _
      have h9 : 0 ≤ x := quasispectrum_nonneg_of_nonneg p hp x hx
      rw [Real.norm_of_nonneg h9]
      linarith
    linarith
  · rw [← hα2]
    exact cfcₙ_nonneg fun x _ => mul_nonneg hα0.le (mul_nonneg (hfn x) (hfn x))
  · rw [h4, ← hα2, ← cfcₙ_add (fun x => f x * f x * f x) (fun x => α * (f x * f x)) p
      (hffc.mul hfc).continuousOn (by simp only [hf0, mul_zero])
      (continuous_const.mul hffc).continuousOn (by simp only [hf0, mul_zero])]
    refine cfcₙ_congr fun x _ => ?_
    change f x * x * f x = f x * f x * f x + α * (f x * f x)
    rcases le_total x α with h | h
    · have h5 : f x = 0 := by
        rw [hf]
        exact max_eq_right (sub_nonpos.2 h)
      rw [h5]
      ring
    · have h5 : f x = x - α := by
        rw [hf]
        exact max_eq_left (sub_nonneg.2 h)
      rw [h5]
      ring

theorem lower_order (hπ : ∀ (a : A) (y : B), a ≠ 0 → y ≠ 0 → π (a ⊗ₜ[ℂ] y) ≠ 0)
    {p : A} {q : B} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    ‖p‖ / 2 * (‖q‖ / 2) ≤ ‖π (p ⊗ₜ[ℂ] q)‖ := by
  obtain ⟨p', r, hp', hp'0, hr, hpp, hpe⟩ := cut hp hp0
  obtain ⟨q', s, hq', hq'0, hs, hqq, hqe⟩ := cut hq hq0
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = π (p' ⊗ₜ[ℂ] q') := ⟨_, rfl⟩
  have hZ0 : 0 < ‖Z‖ := by
    rw [hZ]
    exact norm_pos_iff.2 (hπ p' q' hp'0 hq'0)
  have hZs : star Z = Z := by
    rw [hZ]
    exact (IsSelfAdjoint.of_nonneg (map_nonneg_tmul π hp' hq')).star_eq
  have h1 : Z * π (p ⊗ₜ[ℂ] q) * Z = π ((p' * p * p') ⊗ₜ[ℂ] (q' * q * q')) := by
    rw [hZ, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
  have h2 : π ((((‖p‖ / 2 : ℝ) : ℂ) • (p' * p')) ⊗ₜ[ℂ] (((‖q‖ / 2 : ℝ) : ℂ) • (q' * q'))) =
      (((‖p‖ / 2 : ℝ) : ℂ) * ((‖q‖ / 2 : ℝ) : ℂ)) • (Z * Z) := by
    rw [TensorProduct.smul_tmul_smul, map_smul, hZ, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul]
  have h3 : π ((((‖p‖ / 2 : ℝ) : ℂ) • (p' * p')) ⊗ₜ[ℂ] (((‖q‖ / 2 : ℝ) : ℂ) • (q' * q'))) ≤
      Z * π (p ⊗ₜ[ℂ] q) * Z := by
    rw [h1, hpe, hqe, TensorProduct.add_tmul, map_add]
    refine le_add_of_nonneg_of_le (map_nonneg_tmul π hr (add_nonneg hs hqq)) ?_
    rw [TensorProduct.tmul_add, map_add]
    exact le_add_of_nonneg_left (map_nonneg_tmul π hpp hs)
  have h4 := CStarAlgebra.norm_le_norm_of_nonneg_of_le (map_nonneg_tmul π hpp hqq) h3
  have h5 : ‖Z * Z‖ = ‖Z‖ * ‖Z‖ := by
    have h6 := CStarRing.norm_star_mul_self (x := Z)
    rwa [hZs] at h6
  rw [h2, norm_smul, h5, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (half_pos (norm_pos_iff.2 hp0)).le,
    Real.norm_of_nonneg (half_pos (norm_pos_iff.2 hq0)).le] at h4
  have h6 : ‖Z * π (p ⊗ₜ[ℂ] q) * Z‖ ≤ ‖π (p ⊗ₜ[ℂ] q)‖ * (‖Z‖ * ‖Z‖) := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans (le_of_eq ?_)
    ring
  exact le_of_mul_le_mul_right (h4.trans h6) (mul_pos hZ0 hZ0)

end Order

theorem bound (y : B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : A, ‖π (a ⊗ₜ[ℂ] y)‖ ≤ C * ‖a‖ := by
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  letI := CStarAlgebra.spectralOrder B
  haveI := CStarAlgebra.spectralOrderedRing B
  letI := CStarAlgebra.spectralOrder D
  haveI := CStarAlgebra.spectralOrderedRing D
  exact bound_order π y

theorem lower (hπ : ∀ (a : A) (y : B), a ≠ 0 → y ≠ 0 → π (a ⊗ₜ[ℂ] y) ≠ 0) (a : A) (y : B) :
    ‖a‖ * ‖y‖ ≤ 2 * ‖π (a ⊗ₜ[ℂ] y)‖ := by
  by_cases ha : a = 0
  · rw [ha, norm_zero, zero_mul]
    positivity
  by_cases hy : y = 0
  · rw [hy, norm_zero, mul_zero]
    positivity
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  letI := CStarAlgebra.spectralOrder B
  haveI := CStarAlgebra.spectralOrderedRing B
  letI := CStarAlgebra.spectralOrder D
  haveI := CStarAlgebra.spectralOrderedRing D
  have h1 := lower_order π hπ (star_mul_self_nonneg a) (star_mul_self_nonneg y)
    ((CStarRing.star_mul_self_ne_zero_iff a).2 ha) ((CStarRing.star_mul_self_ne_zero_iff y).2 hy)
  rw [map_star_mul_self, CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at h1
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  linarith [show (‖a‖ * ‖y‖) ^ 2 = 4 * (‖a‖ * ‖a‖ / 2 * (‖y‖ * ‖y‖ / 2)) by ring,
    show (2 * ‖π (a ⊗ₜ[ℂ] y)‖) ^ 2 = 4 * ‖π (a ⊗ₜ[ℂ] y)‖ ^ 2 by ring]

end Norms

/-! ### The theorem on the algebraic tensor product -/

theorem algebraic {A : Type u} {B : Type v} {D : Type w} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D] (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D)
    (hπ : ∀ (a : A) (y : B), a ≠ 0 → y ≠ 0 → π (a ⊗ₜ[ℂ] y) ≠ 0)
    (t : A ⊗[ℂ] B) (ht : π t = 0) : t = 0 := by
  classical
  by_contra hne
  let b := Module.Basis.ofVectorSpace ℂ B
  have hex : ∃ n : ℕ, ∃ s : A ⊗[ℂ] B, s ≠ 0 ∧ π s = 0 ∧
      (TensorProduct.equivFinsuppOfBasisRight b s).support.card = n := ⟨_, t, hne, ht, rfl⟩
  obtain ⟨s, hs0, hs, hsn⟩ := Nat.find_spec hex
  have hmin : ∀ s' : A ⊗[ℂ] B, s' ≠ 0 → π s' = 0 →
      (TensorProduct.equivFinsuppOfBasisRight b s).support.card ≤
        (TensorProduct.equivFinsuppOfBasisRight b s').support.card := by
    intro s' h1 h2
    rw [hsn]
    exact Nat.find_min' hex ⟨s', h1, h2, rfl⟩
  have hcomm := coord_comm π b hs hmin
  obtain ⟨x, hx⟩ : ∃ x, x = TensorProduct.equivFinsuppOfBasisRight b s := ⟨_, rfl⟩
  rw [← hx] at hcomm
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hs0
    apply (TensorProduct.equivFinsuppOfBasisRight b).injective
    rw [map_zero, ← hx]
    exact Finsupp.ext hcon
  have hcs : ∀ i k a, star (x i) * a * star (x k) = star (x k) * a * star (x i) := by
    intro i k a
    have h := congrArg star (hcomm i k (star a))
    simp only [star_mul, star_star, ← mul_assoc] at h
    exact h
  have hz1 : ∀ i k, x i * star (x j) * (x k * star (x j)) =
      x k * star (x j) * (x i * star (x j)) := by
    intro i k
    rw [← mul_assoc, hcomm k i, mul_assoc]
  have hz2 : ∀ i k, x i * star (x j) * star (x k * star (x j)) =
      star (x k * star (x j)) * (x i * star (x j)) := by
    intro i k
    have h1 : x i * star (x j) * x j = x j * star (x j) * x i := hcomm j i _
    have h2 : star (x k) * x i * star (x j) = star (x j) * x i * star (x k) := hcs k j _
    rw [star_mul, star_star, ← mul_assoc, h1, mul_assoc (x j) (star (x k)),
      ← mul_assoc (star (x k)), h2]
    simp only [mul_assoc]
  have hzj : x j * star (x j) ≠ 0 := (CStarRing.mul_star_self_ne_zero_iff _).2 hj
  obtain ⟨l, c, hl, hc, hbump⟩ := bump x.support (fun i => x i * star (x j)) j hzj hz1 hz2
  choose C hC0 hC using fun i => bound π (b i)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ i ∈ x.support, C i := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact Finset.sum_nonneg fun i _ => hC0 i
  obtain ⟨y, hy⟩ : ∃ y : B, y = ∑ i ∈ x.support, l i • b i := ⟨_, rfl⟩
  have hy0 : y ≠ 0 := by
    intro h0
    exact hl (linearIndependent_iff'.1 b.linearIndependent x.support l (hy.symm.trans h0) j
      (Finsupp.mem_support_iff.2 hj))
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = c * ‖y‖ / (4 * (K + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  obtain ⟨w, hw, hwz⟩ := hbump δ hδ0
  have hker : π (lm B w (rm B (star (x j)) s)) = 0 := ker_lm π (ker_rm π hs _) w
  have hsum : lm B w (rm B (star (x j)) s) =
      ∑ i ∈ x.support, (w * (x i * star (x j))) ⊗ₜ[ℂ] b i := by
    have hco : ∀ i, TensorProduct.equivFinsuppOfBasisRight b (lm B w (rm B (star (x j)) s)) i =
        w * (x i * star (x j)) := by
      intro i
      rw [coord_lm, coord_rm, ← hx]
    refine (eq_sum_coord b _ x.support fun i hi => ?_).trans
      (Finset.sum_congr rfl fun i _ => by rw [hco])
    rw [hco, Finsupp.notMem_support_iff.1 hi, zero_mul, mul_zero]
  have hwy : π (w ⊗ₜ[ℂ] y) =
      -∑ i ∈ x.support, π ((w * (x i * star (x j)) - l i • w) ⊗ₜ[ℂ] b i) := by
    have h1 : ∑ i ∈ x.support, π ((w * (x i * star (x j)) - l i • w) ⊗ₜ[ℂ] b i) =
        ∑ i ∈ x.support, π ((w * (x i * star (x j))) ⊗ₜ[ℂ] b i) -
          ∑ i ∈ x.support, π (w ⊗ₜ[ℂ] (l i • b i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.sub_tmul, map_sub, TensorProduct.smul_tmul]
    rw [h1, ← map_sum, ← map_sum, ← hsum, hker, ← TensorProduct.tmul_sum, ← hy, zero_sub, neg_neg]
  have hup : ‖π (w ⊗ₜ[ℂ] y)‖ ≤ K * δ := by
    rw [hwy, norm_neg, hK, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    exact (hC i _).trans (mul_le_mul_of_nonneg_left (hwz i hi) (hC0 i))
  have hlow := lower π hπ w y
  have h1 : c * ‖y‖ ≤ ‖w‖ * ‖y‖ := mul_le_mul_of_nonneg_right hw hyn.le
  have h2 : (K + 1) * δ = c * ‖y‖ / 4 := by
    rw [hδ]
    field_simp
  have h3 : 0 < c * ‖y‖ := mul_pos hc hyn
  linarith [show (K + 1) * δ = K * δ + δ by ring]

/-! ### The minimal tensor product -/

theorem minimal : ∀ (A B T D : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra T] [NonUnitalCStarAlgebra D] (ι : A ⊗[ℂ] B →⋆ₙₐ[ℂ] T),
    IsMinTensor ι → ∀ π : T →⋆ₙₐ[ℂ] D,
    ((∀ (a : A) (b : B), a ≠ 0 → b ≠ 0 → 0 < ‖π (ι (a ⊗ₜ[ℂ] b))‖) →
      (∀ x : A ⊗[ℂ] B, ‖π (ι x)‖ = 0 → x = 0) ∧
      (∀ t : T, ‖t‖ ≤ ‖π t‖) ∧
      (∀ t : T, ‖π t‖ = 0 → t = 0)) ∧
    (¬ Function.Injective π →
      ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧ π (ι (a ⊗ₜ[ℂ] b)) = 0) := by
  intro A B T D _ _ _ _ ι hι π
  have key : (∀ (a : A) (b : B), a ≠ 0 → b ≠ 0 → 0 < ‖π (ι (a ⊗ₜ[ℂ] b))‖) →
      (∀ x : A ⊗[ℂ] B, ‖π (ι x)‖ = 0 → x = 0) ∧ (∀ t : T, ‖t‖ ≤ ‖π t‖) ∧
      (∀ t : T, ‖π t‖ = 0 → t = 0) := by
    intro h
    have h1 : ∀ x : A ⊗[ℂ] B, ‖π (ι x)‖ = 0 → x = 0 := fun x hx =>
      algebraic (π.comp ι) (fun a y ha hy => norm_pos_iff.1 (h a y ha hy)) x
        (norm_eq_zero.1 hx)
    have hinj : Function.Injective (π.comp ι) := by
      intro x y hxy
      refine sub_eq_zero.1 (h1 (x - y) ?_)
      have h2 : π (ι x) = π (ι y) := hxy
      rw [map_sub, map_sub, h2, sub_self, norm_zero]
    have hcont : Continuous fun t : T => ‖π t‖ :=
      (AddMonoidHomClass.continuous_of_bound π 1 fun t => by
        rw [one_mul]
        exact NonUnitalStarAlgHom.norm_apply_le π t).norm
    have h2 : ∀ t : T, ‖t‖ ≤ ‖π t‖ := by
      intro t
      refine hι.denseRange.induction_on t (isClosed_le continuous_norm hcont) fun x => ?_
      exact hι.least D (π.comp ι) hinj x
    refine ⟨h1, h2, fun t ht => ?_⟩
    exact norm_le_zero_iff.1 ((h2 t).trans ht.le)
  refine ⟨key, fun hni => ?_⟩
  by_contra hcon
  push Not at hcon
  have h3 := (key fun a b ha hb => norm_pos_iff.2 (hcon a b ha hb)).2.2
  refine hni fun s t hst => sub_eq_zero.1 (h3 (s - t) ?_)
  rw [map_sub, hst, sub_self, norm_zero]

end OMA.mo_447358_proof

theorem OMA.solution : type_of% @OMA.S_mo_447358.main :=
  OMA.mo_447358_proof.minimal
