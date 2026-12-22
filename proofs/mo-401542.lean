import OMAStatements.S_mo_401542

namespace OMA.S_mo_401542

section d260gen
variable {A : Type*} [AddCommGroup A] [Module ℝ A]

theorem dq_ml_add (𝒜 : RealAlg A) (x y z : A) :
    𝒜.mul (x + y) z = 𝒜.mul x z + 𝒜.mul y z := by
  rw [map_add, LinearMap.add_apply]

theorem dq_mr_add (𝒜 : RealAlg A) (x y z : A) :
    𝒜.mul x (y + z) = 𝒜.mul x y + 𝒜.mul x z := map_add _ _ _

theorem dq_ml_smul (𝒜 : RealAlg A) (a : ℝ) (x z : A) :
    𝒜.mul (a • x) z = a • 𝒜.mul x z := by
  rw [map_smul, LinearMap.smul_apply]

theorem dq_mr_smul (𝒜 : RealAlg A) (a : ℝ) (x z : A) :
    𝒜.mul x (a • z) = a • 𝒜.mul x z := map_smul _ _ _

theorem dq_ml_neg (𝒜 : RealAlg A) (x z : A) :
    𝒜.mul (-x) z = -𝒜.mul x z := by
  rw [map_neg, LinearMap.neg_apply]

theorem dq_mr_neg (𝒜 : RealAlg A) (x z : A) :
    𝒜.mul x (-z) = -𝒜.mul x z := map_neg _ _

theorem dq_ml_sub (𝒜 : RealAlg A) (x y z : A) :
    𝒜.mul (x - y) z = 𝒜.mul x z - 𝒜.mul y z := by
  rw [map_sub, LinearMap.sub_apply]

theorem dq_mr_sub (𝒜 : RealAlg A) (x y z : A) :
    𝒜.mul x (y - z) = 𝒜.mul x y - 𝒜.mul x z := map_sub _ _ _

theorem dq_ml_zero (𝒜 : RealAlg A) (z : A) : 𝒜.mul 0 z = 0 := by
  rw [map_zero, LinearMap.zero_apply]

theorem dq_mr_zero (𝒜 : RealAlg A) (x : A) : 𝒜.mul x 0 = 0 := map_zero _

theorem dq_div_of_norm (𝒜 : RealAlg A) (N : A → ℝ)
    (hm : ∀ x y, N (𝒜.mul x y) = N x * N y) (hz : ∀ x, N x = 0 → x = 0)
    (h0 : N 0 = 0) : IsDivision 𝒜 := by
  intro x y h
  have h1 : N x * N y = 0 := by rw [← hm, h, h0]
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl (hz x h2)
  · exact Or.inr (hz y h2)

theorem dq_ns_nonneg (N : A → ℝ) (h : ∀ a, 0 ≤ N a) (p : A × A) :
    0 ≤ cdNormSq N p := add_nonneg (h _) (h _)

theorem dq_ns_zero (N : A → ℝ) (h0 : ∀ a, 0 ≤ N a) (hz : ∀ a, N a = 0 → a = 0)
    (p : A × A) (hp : cdNormSq N p = 0) : p = 0 := by
  have h1 := h0 p.1
  have h2 := h0 p.2
  unfold cdNormSq at hp
  exact Prod.ext (hz _ (by linarith)) (hz _ (by linarith))

end d260gen

theorem dq_R_mul (x y : ℝ) : algR.mul x y = x * y := rfl

theorem dq_C_mul (p q : ℝ × ℝ) :
    algC.mul p q = (p.1 * q.1 - q.2 * p.2, q.2 * p.1 + p.2 * q.1) := rfl

theorem dq_conjC (p : ℝ × ℝ) : conjC p = (p.1, -p.2) := rfl

theorem dq_H_mul (p q : (ℝ × ℝ) × (ℝ × ℝ)) :
    algH.mul p q = (algC.mul p.1 q.1 - algC.mul (conjC q.2) p.2,
      algC.mul q.2 p.1 + algC.mul p.2 (conjC q.1)) := rfl

theorem dq_conjH (p : (ℝ × ℝ) × (ℝ × ℝ)) : conjH p = (conjC p.1, -p.2) := rfl

theorem dq_O_mul (p q : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :
    algO.mul p q = (algH.mul p.1 q.1 - algH.mul (conjH q.2) p.2,
      algH.mul q.2 p.1 + algH.mul p.2 (conjH q.1)) := rfl

theorem dq_conjO (p : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :
    conjO p = (conjH p.1, -p.2) := rfl

theorem dq_S_mul (p q : (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) ×
    (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)))) :
    algS.mul p q = (algO.mul p.1 q.1 - algO.mul (conjO q.2) p.2,
      algO.mul q.2 p.1 + algO.mul p.2 (conjO q.1)) := rfl

theorem dq_nR (x : ℝ) : normSqR x = x ^ 2 := rfl
theorem dq_nC (x : ℝ × ℝ) : normSqC x = normSqR x.1 + normSqR x.2 := rfl
theorem dq_nH (x : (ℝ × ℝ) × (ℝ × ℝ)) : normSqH x = normSqC x.1 + normSqC x.2 := rfl
theorem dq_nO (x : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :
    normSqO x = normSqH x.1 + normSqH x.2 := rfl

theorem dq_nR_nonneg (x : ℝ) : 0 ≤ normSqR x := by rw [dq_nR]; positivity
theorem dq_nR_zero (x : ℝ) (h : normSqR x = 0) : x = 0 := by
  rw [dq_nR] at h; exact sq_eq_zero_iff.mp h
theorem dq_nC_nonneg (x : ℝ × ℝ) : 0 ≤ normSqC x := dq_ns_nonneg _ dq_nR_nonneg x
theorem dq_nC_zero (x : ℝ × ℝ) (h : normSqC x = 0) : x = 0 :=
  dq_ns_zero _ dq_nR_nonneg dq_nR_zero x h
theorem dq_nH_nonneg (x : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ normSqH x :=
  dq_ns_nonneg _ dq_nC_nonneg x
theorem dq_nH_zero (x : (ℝ × ℝ) × (ℝ × ℝ)) (h : normSqH x = 0) : x = 0 :=
  dq_ns_zero _ dq_nC_nonneg dq_nC_zero x h
theorem dq_nO_zero (x : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)))
    (h : normSqO x = 0) : x = 0 :=
  dq_ns_zero _ dq_nH_nonneg dq_nH_zero x h
theorem dq_nC0 : normSqC 0 = 0 := by
  rw [dq_nC, Prod.fst_zero, Prod.snd_zero, dq_nR]; norm_num
theorem dq_nH0 : normSqH 0 = 0 := by
  rw [dq_nH, Prod.fst_zero, Prod.snd_zero, dq_nC0, add_zero]
theorem dq_nO0 : normSqO 0 = 0 := by
  rw [dq_nO, Prod.fst_zero, Prod.snd_zero, dq_nH0, add_zero]

theorem dq_p1R : HasUnit algR 1 ∧ IsDivision algR ∧ IsCommutative algR ∧ IsAssociative algR ∧
      IsAlternative algR ∧ (∀ x y, normSqR (algR.mul x y) = normSqR x * normSqR y) := by
  refine ⟨⟨one_ne_zero, fun x => ?_, fun x => ?_⟩, fun x y h => ?_, fun x y => ?_,
    fun x y z => ?_, ⟨fun x y => ?_, fun x y => ?_⟩, fun x y => ?_⟩
  · rw [dq_R_mul, one_mul]
  · rw [dq_R_mul, mul_one]
  · rw [dq_R_mul] at h; exact mul_eq_zero.mp h
  · rw [dq_R_mul, dq_R_mul, mul_comm]
  · simp only [dq_R_mul]; ring
  · simp only [dq_R_mul]; ring
  · simp only [dq_R_mul]; ring
  · simp only [dq_R_mul, dq_nR]; ring

theorem dq_C_norm (x y : ℝ × ℝ) : normSqC (algC.mul x y) = normSqC x * normSqC y := by
  simp only [dq_nC, dq_nR, dq_C_mul]; ring

theorem dq_p1C : HasUnit algC (1, 0) ∧ IsDivision algC ∧ IsCommutative algC ∧
      IsAssociative algC ∧ IsAlternative algC ∧
      (∀ x y, normSqC (algC.mul x y) = normSqC x * normSqC y) := by
  refine ⟨⟨fun h => ?_, fun x => ?_, fun x => ?_⟩,
    dq_div_of_norm algC normSqC dq_C_norm dq_nC_zero dq_nC0,
    fun x y => ?_, fun x y z => ?_, ⟨fun x y => ?_, fun x y => ?_⟩, dq_C_norm⟩
  · exact one_ne_zero (congrArg Prod.fst h)
  all_goals refine Prod.ext ?_ ?_ <;> simp only [dq_C_mul] <;> ring

theorem dq_H_norm (x y : (ℝ × ℝ) × (ℝ × ℝ)) :
    normSqH (algH.mul x y) = normSqH x * normSqH y := by
  simp only [dq_nH, dq_nC, dq_nR, dq_H_mul, dq_C_mul, dq_conjC,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  ring

theorem dq_H_alt : IsAlternative algH := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩ <;>
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
  simp only [dq_H_mul, dq_C_mul, dq_conjC,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem dq_p1H : HasUnit algH ((1, 0), (0, 0)) ∧ IsDivision algH ∧ ¬ IsCommutative algH ∧
      IsAssociative algH ∧ IsAlternative algH ∧
      (∀ x y, normSqH (algH.mul x y) = normSqH x * normSqH y) := by
  refine ⟨⟨fun h => ?_, fun x => ?_, fun x => ?_⟩,
    dq_div_of_norm algH normSqH dq_H_norm dq_nH_zero dq_nH0,
    fun h => ?_, fun x y z => ?_, dq_H_alt, dq_H_norm⟩
  · exact one_ne_zero (congrArg (fun p => p.1.1) h)
  · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [dq_H_mul, dq_C_mul, dq_conjC,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring
  · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [dq_H_mul, dq_C_mul, dq_conjC,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring
  · have h1 := congrArg (fun p => p.2.2) (h ((0, 1), (0, 0)) ((0, 0), (1, 0)))
    simp only [dq_H_mul, dq_C_mul, dq_conjC,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h1
    norm_num at h1
  · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [dq_H_mul, dq_C_mul, dq_conjC,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem dq_O_norm (x y : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :
    normSqO (algO.mul x y) = normSqO x * normSqO y := by
  simp only [dq_nO, dq_nH, dq_nC, dq_nR, dq_O_mul, dq_conjH, dq_H_mul,
    dq_C_mul, dq_conjC,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  ring

theorem dq_p1O : HasUnit algO (((1, 0), (0, 0)), ((0, 0), (0, 0))) ∧ IsDivision algO ∧
      ¬ IsAssociative algO ∧ IsAlternative algO ∧
      (∀ x y, normSqO (algO.mul x y) = normSqO x * normSqO y) := by
  refine ⟨⟨fun h => ?_, fun x => ?_, fun x => ?_⟩,
    dq_div_of_norm algO normSqO dq_O_norm dq_nO_zero dq_nO0,
    fun h => ?_, ⟨fun x y => ?_, fun x y => ?_⟩, dq_O_norm⟩
  · exact one_ne_zero (congrArg (fun p => p.1.1.1) h)
  rotate_left 2
  · have h1 := congrArg (fun p => p.2.2.2)
      (h (((0, 1), (0, 0)), ((0, 0), (0, 0))) (((0, 0), (1, 0)), ((0, 0), (0, 0)))
        (((0, 0), (0, 0)), ((1, 0), (0, 0))))
    simp only [dq_O_mul, dq_conjH, dq_H_mul, dq_C_mul, dq_conjC,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h1
    norm_num at h1
  all_goals
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
      (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;>
    simp only [dq_O_mul, dq_conjH, dq_H_mul, dq_C_mul, dq_conjC,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem dq_p1S : ¬ IsDivision algS := by
  intro h
  rcases h ((((0, 1), (0, 0)), ((0, 0), (0, 0))), (((0, 0), (1, 0)), ((0, 0), (0, 0))))
      ((((0, 0), (0, 0)), ((1, 0), (0, 0))), (((0, 0), (0, 0)), ((0, 0), (0, -1)))) (by
    refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
      (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)))
      (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
      (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))) <;>
    simp only [dq_S_mul, dq_conjO, dq_O_mul, dq_conjH, dq_H_mul, dq_C_mul,
      dq_conjC, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg, Prod.fst_zero,
      Prod.snd_zero] <;> norm_num) with h1 | h1
  · exact one_ne_zero (congrArg (fun p => p.1.1.1.2) h1)
  · exact one_ne_zero (congrArg (fun p => p.1.2.1.1) h1)

theorem dq_CC_mul (p q : ℝ × ℝ) :
    algCConj.mul p q = (p.1 * q.1 - p.2 * q.2, -(p.1 * q.2 + p.2 * q.1)) := rfl

theorem dq_p3 : IsDivision algCConj ∧ IsCommutative algCConj ∧
      (∀ x y, normSqC (algCConj.mul x y) = normSqC x * normSqC y) ∧
      (∀ e, ¬ HasUnit algCConj e) ∧ ¬ RealAlgIso algCConj algC := by
  have hn : ∀ x y, normSqC (algCConj.mul x y) = normSqC x * normSqC y := by
    intro x y
    simp only [dq_nC, dq_nR, dq_CC_mul]
    ring
  have hu : ∀ e, ¬ HasUnit algCConj e := by
    rintro e ⟨-, h1, -⟩
    have a := congrArg Prod.fst (h1 (1, 0))
    have b := congrArg Prod.snd (h1 (0, 1))
    simp only [dq_CC_mul] at a b
    linarith
  obtain ⟨-, hCl, hCr⟩ := dq_p1C.1
  refine ⟨dq_div_of_norm _ normSqC hn dq_nC_zero dq_nC0, fun x y => ?_, hn, hu, ?_⟩
  · refine Prod.ext ?_ ?_ <;> simp only [dq_CC_mul] <;> ring
  · rintro ⟨f, hf⟩
    apply hu (f.symm (1, 0))
    refine ⟨fun h0 => ?_, fun x => ?_, fun x => ?_⟩
    · have h2 := congrArg f h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at h2
      exact one_ne_zero (congrArg Prod.fst h2)
    · apply f.injective
      rw [hf, LinearEquiv.apply_symm_apply]
      exact hCl (f x)
    · apply f.injective
      rw [hf, LinearEquiv.apply_symm_apply]
      exact hCr (f x)

theorem dq_D_mul (lam : ℝ) (p q : ℝ × ℝ × ℝ × ℝ) :
    (algHDeform lam).mul p q =
      (p.1 * q.1 - (p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2),
       p.1 * q.2.1 + q.1 * p.2.1 + lam * (p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1),
       p.1 * q.2.2.1 + q.1 * p.2.2.1 + lam * (p.2.2.2 * q.2.1 - p.2.1 * q.2.2.2),
       p.1 * q.2.2.2 + q.1 * p.2.2.2 + lam * (p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1)) := rfl

theorem dq_D_unit (lam : ℝ) : HasUnit (algHDeform lam) (1, 0, 0, 0) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.fst h), fun x => ?_, fun x => ?_⟩ <;>
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [dq_D_mul] <;> ring

theorem dq_D_div (lam : ℝ) (hl : lam ≠ 0) : IsDivision (algHDeform lam) := by
  rintro ⟨a, u1, u2, u3⟩ ⟨b, v1, v2, v3⟩ h
  have h1 : a * b - (u1 * v1 + u2 * v2 + u3 * v3) = 0 := congrArg (fun p => p.1) h
  have h2 : a * v1 + b * u1 + lam * (u2 * v3 - u3 * v2) = 0 := congrArg (fun p => p.2.1) h
  have h3 : a * v2 + b * u2 + lam * (u3 * v1 - u1 * v3) = 0 := congrArg (fun p => p.2.2.1) h
  have h4 : a * v3 + b * u3 + lam * (u1 * v2 - u2 * v1) = 0 := congrArg (fun p => p.2.2.2) h
  have key : (a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (b ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) +
      (lam ^ 2 - 1) * ((u2 * v3 - u3 * v2) ^ 2 + (u3 * v1 - u1 * v3) ^ 2 +
        (u1 * v2 - u2 * v1) ^ 2) = 0 := by
    have e : (a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (b ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) +
        (lam ^ 2 - 1) * ((u2 * v3 - u3 * v2) ^ 2 + (u3 * v1 - u1 * v3) ^ 2 +
          (u1 * v2 - u2 * v1) ^ 2) =
        (a * b - (u1 * v1 + u2 * v2 + u3 * v3)) ^ 2 +
        (a * v1 + b * u1 + lam * (u2 * v3 - u3 * v2)) ^ 2 +
        (a * v2 + b * u2 + lam * (u3 * v1 - u1 * v3)) ^ 2 +
        (a * v3 + b * u3 + lam * (u1 * v2 - u2 * v1)) ^ 2 := by ring
    rw [e, h1, h2, h3, h4]
    norm_num
  have hC : 0 ≤ (u2 * v3 - u3 * v2) ^ 2 + (u3 * v1 - u1 * v3) ^ 2 + (u1 * v2 - u2 * v1) ^ 2 := by
    positivity
  have hD : 0 ≤ (a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (b ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) -
      ((u2 * v3 - u3 * v2) ^ 2 + (u3 * v1 - u1 * v3) ^ 2 + (u1 * v2 - u2 * v1) ^ 2) := by
    have e : (a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (b ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) -
        ((u2 * v3 - u3 * v2) ^ 2 + (u3 * v1 - u1 * v3) ^ 2 + (u1 * v2 - u2 * v1) ^ 2) =
        (a * b) ^ 2 + a ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) + b ^ 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) +
        (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 := by ring
    rw [e]
    positivity
  have hP : 0 ≤ a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 := by positivity
  have hQ : 0 ≤ b ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 := by positivity
  have hPQ : (a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (b ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ≤ 0 := by
    by_cases hl1 : 1 ≤ lam ^ 2
    · have := mul_nonneg (sub_nonneg.mpr hl1) hC
      linarith
    · have hl0 : 0 < lam ^ 2 := lt_of_le_of_ne (sq_nonneg lam) (Ne.symm (pow_ne_zero 2 hl))
      have hl2 : 0 ≤ 1 - lam ^ 2 := by linarith [not_le.mp hl1]
      have h6 := mul_nonneg hl2 hD
      have h5 : lam ^ 2 * ((a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) *
          (b ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2)) ≤ 0 := by linarith
      by_contra hcon
      push_neg at hcon
      linarith [mul_pos hl0 hcon]
  have hPQ0 := le_antisymm hPQ (mul_nonneg hP hQ)
  rcases mul_eq_zero.mp hPQ0 with hp | hq
  · left
    have ha : a = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg u1, sq_nonneg u2, sq_nonneg u3]) (sq_nonneg a))
    have hu1 : u1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a, sq_nonneg u2, sq_nonneg u3]) (sq_nonneg u1))
    have hu2 : u2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a, sq_nonneg u1, sq_nonneg u3]) (sq_nonneg u2))
    have hu3 : u3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a, sq_nonneg u1, sq_nonneg u2]) (sq_nonneg u3))
    subst ha hu1 hu2 hu3
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))
  · right
    have ha : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]) (sq_nonneg b))
    have hu1 : v1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg b, sq_nonneg v2, sq_nonneg v3]) (sq_nonneg v1))
    have hu2 : v2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg b, sq_nonneg v1, sq_nonneg v3]) (sq_nonneg v2))
    have hu3 : v3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg b, sq_nonneg v1, sq_nonneg v2]) (sq_nonneg v3))
    subst ha hu1 hu2 hu3
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))

theorem dq_D_quad (lam : ℝ) : IsQuadratic (algHDeform lam) (1, 0, 0, 0) := by
  intro x
  refine ⟨2 * x.1, -(x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2), ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
  simp only [dq_D_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.smul_mk, smul_eq_mul] <;> ring

theorem dq_D_flex (lam : ℝ) : IsFlexible (algHDeform lam) := by
  intro x y
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [dq_D_mul] <;> ring

noncomputable def dq_phi : (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun p := ((p.1, p.2.1), (p.2.2.1, p.2.2.2))
  invFun q := (q.1.1, q.1.2, q.2.1, q.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem dq_phi_apply (p : ℝ × ℝ × ℝ × ℝ) :
    dq_phi p = ((p.1, p.2.1), (p.2.2.1, p.2.2.2)) := rfl

theorem dq_D_iso1 : RealAlgIso (algHDeform 1) algH := by
  refine ⟨dq_phi, fun x y => ?_⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
  simp only [dq_phi_apply, dq_D_mul, dq_H_mul, dq_C_mul, dq_conjC,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem dq_D_nalt (lam : ℝ) (h1 : lam ≠ 1) (h2 : lam ≠ -1) :
    ¬ IsAlternative (algHDeform lam) := by
  rintro ⟨hA, -⟩
  have h := congrArg (fun p => p.2.2.1) (hA (0, 1, 0, 0) (0, 0, 1, 0))
  simp only [dq_D_mul] at h
  have key : (lam - 1) * (lam + 1) = 0 := by nlinarith [h]
  rcases mul_eq_zero.mp key with h' | h'
  · exact h1 (by linarith)
  · exact h2 (by linarith)

theorem dq_D_niso (lam : ℝ) (h1 : lam ≠ 1) (h2 : lam ≠ -1) :
    ¬ RealAlgIso (algHDeform lam) algH := by
  rintro ⟨f, hf⟩
  apply dq_D_nalt lam h1 h2
  obtain ⟨hA1, hA2⟩ := dq_H_alt
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · apply f.injective
    simp only [hf]
    exact hA1 (f x) (f y)
  · apply f.injective
    simp only [hf]
    exact hA2 (f x) (f y)

theorem dq_D_inv (l : ℝ) (X Y : ℝ × ℝ × ℝ × ℝ)
    (HX : (algHDeform l).mul X X = (-1 : ℝ) • ((1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ))
    (HY : (algHDeform l).mul Y Y = (-1 : ℝ) • ((1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ))
    (HXY : (algHDeform l).mul X Y + (algHDeform l).mul Y X = 0) :
    (algHDeform l).mul ((algHDeform l).mul X Y) ((algHDeform l).mul X Y) =
      (-(l ^ 2)) • ((1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) := by
  obtain ⟨a, p, q, r⟩ := X
  obtain ⟨b, s, t, w⟩ := Y
  have hx1 : a * a - (p * p + q * q + r * r) = (-1 : ℝ) * 1 := congrArg (fun z => z.1) HX
  have hx2 : a * p + a * p + l * (q * r - r * q) = (-1 : ℝ) * 0 := congrArg (fun z => z.2.1) HX
  have hx3 : a * q + a * q + l * (r * p - p * r) = (-1 : ℝ) * 0 :=
    congrArg (fun z => z.2.2.1) HX
  have hx4 : a * r + a * r + l * (p * q - q * p) = (-1 : ℝ) * 0 :=
    congrArg (fun z => z.2.2.2) HX
  have hy1 : b * b - (s * s + t * t + w * w) = (-1 : ℝ) * 1 := congrArg (fun z => z.1) HY
  have hy2 : b * s + b * s + l * (t * w - w * t) = (-1 : ℝ) * 0 := congrArg (fun z => z.2.1) HY
  have hy3 : b * t + b * t + l * (w * s - s * w) = (-1 : ℝ) * 0 :=
    congrArg (fun z => z.2.2.1) HY
  have hy4 : b * w + b * w + l * (s * t - t * s) = (-1 : ℝ) * 0 :=
    congrArg (fun z => z.2.2.2) HY
  have hxy : a * b - (p * s + q * t + r * w) + (b * a - (s * p + t * q + w * r)) = 0 :=
    congrArg (fun z => z.1) HXY
  have ha : a = 0 := by
    by_contra ha
    have hp : p = 0 := (mul_eq_zero.mp (show a * p = 0 by linarith)).resolve_left ha
    have hq : q = 0 := (mul_eq_zero.mp (show a * q = 0 by linarith)).resolve_left ha
    have hr : r = 0 := (mul_eq_zero.mp (show a * r = 0 by linarith)).resolve_left ha
    subst hp hq hr
    nlinarith [sq_nonneg a]
  have hb : b = 0 := by
    by_contra hb
    have hp : s = 0 := (mul_eq_zero.mp (show b * s = 0 by linarith)).resolve_left hb
    have hq : t = 0 := (mul_eq_zero.mp (show b * t = 0 by linarith)).resolve_left hb
    have hr : w = 0 := (mul_eq_zero.mp (show b * w = 0 by linarith)).resolve_left hb
    subst hp hq hr
    nlinarith [sq_nonneg b]
  subst ha hb
  have hU : p * p + q * q + r * r = 1 := by linarith
  have hV : s * s + t * t + w * w = 1 := by linarith
  have hd : p * s + q * t + r * w = 0 := by linarith
  have hd' : ∀ z : ℝ, (p * s + q * t + r * w) * z = 0 := fun z => by rw [hd, zero_mul]
  have hN : l ^ 2 * ((p * p + q * q + r * r) * (s * s + t * t + w * w) - 1) = 0 := by
    rw [hU, hV]; ring
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
  simp only [dq_D_mul, Prod.smul_mk, smul_eq_mul]
  · linarith [hd' ((p * s + q * t + r * w) * (1 + l ^ 2)), hN]
  · linarith [hd' (2 * l * (q * w - r * t))]
  · linarith [hd' (2 * l * (r * s - p * w))]
  · linarith [hd' (2 * l * (p * t - q * s))]

theorem dq_D_niso2 (l1 l2 : ℝ) (h1 : 0 < l1) (h2 : 0 < l2) (h12 : l1 ≠ l2) :
    ¬ RealAlgIso (algHDeform l1) (algHDeform l2) := by
  rintro ⟨f, hf⟩
  obtain ⟨-, hU1, -⟩ := dq_D_unit l1
  obtain ⟨-, -, hU2r⟩ := dq_D_unit l2
  have hE : f (1, 0, 0, 0) = (1, 0, 0, 0) := by
    have h := hf (1, 0, 0, 0) (f.symm (1, 0, 0, 0))
    rw [hU1, LinearEquiv.apply_symm_apply, hU2r] at h
    exact h.symm
  have hxx : (algHDeform l1).mul (0, 1, 0, 0) (0, 1, 0, 0) =
      (-1 : ℝ) • ((1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [dq_D_mul, Prod.smul_mk, smul_eq_mul] <;> norm_num
  have hyy : (algHDeform l1).mul (0, 0, 1, 0) (0, 0, 1, 0) =
      (-1 : ℝ) • ((1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [dq_D_mul, Prod.smul_mk, smul_eq_mul] <;> norm_num
  have hxy : (algHDeform l1).mul (0, 1, 0, 0) (0, 0, 1, 0) +
      (algHDeform l1).mul (0, 0, 1, 0) (0, 1, 0, 0) = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [dq_D_mul, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> norm_num
  have hzz : (algHDeform l1).mul ((algHDeform l1).mul (0, 1, 0, 0) (0, 0, 1, 0))
      ((algHDeform l1).mul (0, 1, 0, 0) (0, 0, 1, 0)) =
      (-(l1 ^ 2)) • ((1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [dq_D_mul, Prod.smul_mk, smul_eq_mul] <;> ring
  have HX : (algHDeform l2).mul (f (0, 1, 0, 0)) (f (0, 1, 0, 0)) =
      (-1 : ℝ) • ((1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) := by
    rw [← hf, hxx, map_smul, hE]
  have HY : (algHDeform l2).mul (f (0, 0, 1, 0)) (f (0, 0, 1, 0)) =
      (-1 : ℝ) • ((1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) := by
    rw [← hf, hyy, map_smul, hE]
  have HXY : (algHDeform l2).mul (f (0, 1, 0, 0)) (f (0, 0, 1, 0)) +
      (algHDeform l2).mul (f (0, 0, 1, 0)) (f (0, 1, 0, 0)) = 0 := by
    rw [← hf, ← hf, ← map_add, hxy, map_zero]
  have H := dq_D_inv l2 _ _ HX HY HXY
  rw [← hf, ← hf, hzz, map_smul, hE] at H
  have H1 : -(l1 ^ 2) * 1 = -(l2 ^ 2) * 1 := congrArg (fun z => z.1) H
  have key : (l1 - l2) * (l1 + l2) = 0 := by nlinarith [H1]
  rcases mul_eq_zero.mp key with h' | h'
  · exact h12 (by linarith)
  · linarith

theorem dq_p4 :
    ((∀ lam : ℝ, lam ≠ 0 →
      HasUnit (algHDeform lam) (1, 0, 0, 0) ∧
      IsDivision (algHDeform lam) ∧
      IsQuadratic (algHDeform lam) (1, 0, 0, 0) ∧
      IsFlexible (algHDeform lam)) ∧
     RealAlgIso (algHDeform 1) algH ∧
     (∀ lam : ℝ, lam ≠ 1 → lam ≠ -1 →
      ¬ IsAlternative (algHDeform lam) ∧ ¬ RealAlgIso (algHDeform lam) algH) ∧
     (∀ lam1 lam2 : ℝ, 0 < lam1 → 0 < lam2 → lam1 ≠ lam2 →
      ¬ RealAlgIso (algHDeform lam1) (algHDeform lam2))) :=
  ⟨fun lam hl => ⟨dq_D_unit lam, dq_D_div lam hl, dq_D_quad lam, dq_D_flex lam⟩,
   dq_D_iso1, fun lam h1 h2 => ⟨dq_D_nalt lam h1 h2, dq_D_niso lam h1 h2⟩,
   dq_D_niso2⟩

section d260iso
variable {A : Type*} [AddCommGroup A] [Module ℝ A]

theorem dq_smul_e {e : A} (hne : e ≠ 0) {a : ℝ} (h : a • e = 0) : a = 0 := by
  by_contra ha
  apply hne
  have h2 := congrArg (fun z => a⁻¹ • z) h
  simp only [smul_smul, inv_mul_cancel₀ ha, one_smul, smul_zero] at h2
  exact h2

theorem dq_isoR (𝒜 : RealAlg A) (e : A) (he : HasUnit 𝒜 e)
    (hs : ∀ x : A, ∃ a : ℝ, x = a • e) : RealAlgIso 𝒜 algR := by
  obtain ⟨hne, hl, -⟩ := he
  let g : ℝ →ₗ[ℝ] A :=
    { toFun := fun a => a • e
      map_add' := fun a b => add_smul a b e
      map_smul' := fun r a => by simp only [smul_eq_mul, mul_smul, RingHom.id_apply] }
  have hbij : Function.Bijective g := by
    refine ⟨fun a b h => ?_, fun x => ?_⟩
    · have h1 : a • e = b • e := h
      have h2 : (a - b) • e = 0 := by rw [sub_smul, h1, sub_self]
      exact sub_eq_zero.mp (dq_smul_e hne h2)
    · obtain ⟨a, ha⟩ := hs x
      exact ⟨a, ha.symm⟩
  let E : ℝ ≃ₗ[ℝ] A :=
    { g with
      invFun := Function.surjInv hbij.2
      left_inv := Function.leftInverse_surjInv hbij
      right_inv := Function.rightInverse_surjInv hbij.2 }
  have hE : ∀ a : ℝ, E.symm (a • e) = a := fun a => by
    exact (LinearEquiv.symm_apply_eq E).mpr rfl
  refine ⟨E.symm, fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  rw [hE a, hE b, dq_R_mul, dq_ml_smul, dq_mr_smul, hl, smul_smul]
  exact hE (a * b)

theorem dq_isoC (𝒜 : RealAlg A) (e u : A) (he : HasUnit 𝒜 e) (hu : 𝒜.mul u u = -e)
    (hinj : ∀ a b : ℝ, a • e + b • u = 0 → a = 0 ∧ b = 0)
    (hsurj : ∀ x : A, ∃ a b : ℝ, x = a • e + b • u) : RealAlgIso 𝒜 algC := by
  obtain ⟨-, hl, hr⟩ := he
  let g : (ℝ × ℝ) →ₗ[ℝ] A :=
    { toFun := fun p => p.1 • e + p.2 • u
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add,
          RingHom.id_apply] }
  have hbij : Function.Bijective g := by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · have h1 : p.1 • e + p.2 • u = q.1 • e + q.2 • u := h
      have h2 : (p.1 - q.1) • e + (p.2 - q.2) • u = 0 := by
        rw [sub_smul, sub_smul, sub_add_sub_comm, h1, sub_self]
      obtain ⟨h3, h4⟩ := hinj _ _ h2
      exact Prod.ext (sub_eq_zero.mp h3) (sub_eq_zero.mp h4)
    · obtain ⟨a, b, hx⟩ := hsurj x
      exact ⟨(a, b), hx.symm⟩
  let E : (ℝ × ℝ) ≃ₗ[ℝ] A :=
    { g with
      invFun := Function.surjInv hbij.2
      left_inv := Function.leftInverse_surjInv hbij
      right_inv := Function.rightInverse_surjInv hbij.2 }
  have hE : ∀ a b : ℝ, E.symm (a • e + b • u) = (a, b) := fun a b => by
    exact (LinearEquiv.symm_apply_eq E).mpr rfl
  have hm : ∀ a b c d : ℝ, 𝒜.mul (a • e + b • u) (c • e + d • u) =
      (a * c - b * d) • e + (a * d + b * c) • u := by
    intro a b c d
    first
      | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, hu, smul_neg, smul_smul, sub_smul, add_smul, smul_add]; abel1)
      | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, hu, smul_neg, smul_smul, sub_smul, add_smul, smul_add]; abel1!)
      | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, hu, smul_neg, smul_smul, sub_smul, add_smul, smul_add, mul_comm, mul_left_comm, mul_assoc]; abel1!)
      | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, hu, smul_neg, smul_smul, sub_smul, add_smul, smul_add]; ring_nf; abel1!)
  refine ⟨E.symm, fun x y => ?_⟩
  obtain ⟨a, b, rfl⟩ := hsurj x
  obtain ⟨c, d, rfl⟩ := hsurj y
  rw [hm, hE, hE, hE]
  refine Prod.ext ?_ ?_ <;> simp only [dq_C_mul] <;> ring

theorem dq_isoH (𝒜 : RealAlg A) (e i j k : A) (he : HasUnit 𝒜 e)
    (hii : 𝒜.mul i i = -e) (hjj : 𝒜.mul j j = -e) (hkk : 𝒜.mul k k = -e)
    (hij : 𝒜.mul i j = k) (hji : 𝒜.mul j i = -k) (hjk : 𝒜.mul j k = i)
    (hkj : 𝒜.mul k j = -i) (hki : 𝒜.mul k i = j) (hik : 𝒜.mul i k = -j)
    (hinj : ∀ a b c d : ℝ, a • e + b • i + c • j + d • k = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (hsurj : ∀ x : A, ∃ a b c d : ℝ, x = a • e + b • i + c • j + d • k) :
    RealAlgIso 𝒜 algH := by
  obtain ⟨-, hl, hr⟩ := he
  let g : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] A :=
    { toFun := fun p => p.1.1 • e + p.1.2 • i + p.2.1 • j + p.2.2 • k
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add,
          RingHom.id_apply] }
  have hbij : Function.Bijective g := by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · have h1 : p.1.1 • e + p.1.2 • i + p.2.1 • j + p.2.2 • k =
          q.1.1 • e + q.1.2 • i + q.2.1 • j + q.2.2 • k := h
      have h2 : (p.1.1 - q.1.1) • e + (p.1.2 - q.1.2) • i + (p.2.1 - q.2.1) • j +
          (p.2.2 - q.2.2) • k = 0 := by
        rw [← sub_eq_zero] at h1
        rw [← h1]
        simp only [sub_smul]
        abel
      obtain ⟨h3, h4, h5, h6⟩ := hinj _ _ _ _ h2
      exact Prod.ext (Prod.ext (sub_eq_zero.mp h3) (sub_eq_zero.mp h4))
        (Prod.ext (sub_eq_zero.mp h5) (sub_eq_zero.mp h6))
    · obtain ⟨a, b, c, d, hx⟩ := hsurj x
      exact ⟨((a, b), (c, d)), hx.symm⟩
  let E : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₗ[ℝ] A :=
    { g with
      invFun := Function.surjInv hbij.2
      left_inv := Function.leftInverse_surjInv hbij
      right_inv := Function.rightInverse_surjInv hbij.2 }
  have hE : ∀ a b c d : ℝ, E.symm (a • e + b • i + c • j + d • k) = ((a, b), (c, d)) :=
    fun a b c d => by
      exact (LinearEquiv.symm_apply_eq E).mpr rfl
  have hm : ∀ a b c d a' b' c' d' : ℝ,
      𝒜.mul (a • e + b • i + c • j + d • k) (a' • e + b' • i + c' • j + d' • k) =
      (a * a' - b * b' - c * c' - d * d') • e + (a * b' + b * a' + c * d' - d * c') • i +
      (a * c' - b * d' + c * a' + d * b') • j + (a * d' + b * c' - c * b' + d * a') • k := by
    intro a b c d a' b' c' d'
    first
      | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, hii, hjj, hkk, hij, hji, hjk, hkj, hki, hik, smul_neg, smul_smul, sub_smul, add_smul, smul_add]; abel1)
      | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, hii, hjj, hkk, hij, hji, hjk, hkj, hki, hik, smul_neg, smul_smul, sub_smul, add_smul, smul_add]; abel1!)
      | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, hii, hjj, hkk, hij, hji, hjk, hkj, hki, hik, smul_neg, smul_smul, sub_smul, add_smul, smul_add, mul_comm, mul_left_comm, mul_assoc]; abel1!)
      | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, hii, hjj, hkk, hij, hji, hjk, hkj, hki, hik, smul_neg, smul_smul, sub_smul, add_smul, smul_add]; ring_nf; abel1!)
  refine ⟨E.symm, fun x y => ?_⟩
  obtain ⟨a, b, c, d, rfl⟩ := hsurj x
  obtain ⟨a', b', c', d', rfl⟩ := hsurj y
  rw [hm, hE, hE, hE]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
  simp only [dq_H_mul, dq_C_mul, dq_conjC,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring

end d260iso

theorem dq_p2 : ∀ (A : Type) [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e v : A),
      HasUnit 𝒜 e → IsDivision 𝒜 →
      (∀ x : A, ∃! p : ℝ × ℝ, x = p.1 • e + p.2 • v) →
      RealAlgIso 𝒜 algC := by
  intro A _ _ 𝒜 e v he hd hc
  obtain ⟨hne, hl, hr⟩ := id he
  have huniq : ∀ a b a' b' : ℝ, a • e + b • v = a' • e + b' • v → a = a' ∧ b = b' := by
    intro a b a' b' h
    obtain ⟨p, -, hp⟩ := hc (a • e + b • v)
    have h1 := hp (a, b) rfl
    have h2 := hp (a', b') h
    have h3 := h1.trans h2.symm
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  obtain ⟨⟨α, β⟩, hvv, -⟩ := hc (𝒜.mul v v)
  have hvv' : 𝒜.mul v v = α • e + β • v := hvv
  have hm : ∀ a b c d : ℝ, 𝒜.mul (a • e + b • v) (c • e + d • v) =
      (a * c + b * d * α) • e + (a * d + b * c + b * d * β) • v := by
    intro a b c d
    first
      | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, hvv', smul_add, smul_smul, add_smul, mul_assoc]; abel1)
      | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, hvv', smul_add, smul_smul, add_smul, mul_assoc]; abel1!)
      | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, hvv', smul_add, smul_smul, add_smul, mul_assoc, mul_comm, mul_left_comm]; abel1!)
      | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, hvv', smul_add, smul_smul, add_smul, mul_assoc]; ring_nf; abel1!)
  have hD : α + β ^ 2 / 4 < 0 := by
    by_contra hpos
    push_neg at hpos
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = α + β ^ 2 / 4 := ⟨_, Real.sq_sqrt hpos⟩
    have h0 := hm (-(β / 2) - s) 1 (-(β / 2) + s) 1
    have hc1 : (-(β / 2) - s) * (-(β / 2) + s) + 1 * 1 * α = 0 := by nlinarith [hs]
    have hc2 : (-(β / 2) - s) * 1 + 1 * (-(β / 2) + s) + 1 * 1 * β = 0 := by ring
    rw [hc1, hc2, zero_smul, zero_smul, add_zero] at h0
    rcases hd _ _ h0 with h5 | h5
    · have h6 := huniq _ _ 0 0 (by rw [h5, zero_smul, zero_smul, add_zero])
      exact one_ne_zero h6.2
    · have h6 := huniq _ _ 0 0 (by rw [h5, zero_smul, zero_smul, add_zero])
      exact one_ne_zero h6.2
  obtain ⟨c, hcpos, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = -(α + β ^ 2 / 4) :=
    ⟨_, Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  have hc0 : c ≠ 0 := ne_of_gt hcpos
  have huu : 𝒜.mul ((-(β / (2 * c))) • e + (1 / c) • v) ((-(β / (2 * c))) • e + (1 / c) • v)
      = -e := by
    rw [hm]
    have k1 : -(β / (2 * c)) * -(β / (2 * c)) + 1 / c * (1 / c) * α = -1 := by
      field_simp
      nlinarith [hc2]
    have k2 : -(β / (2 * c)) * (1 / c) + 1 / c * -(β / (2 * c)) + 1 / c * (1 / c) * β = 0 := by
      field_simp
      ring
    rw [k1, k2, zero_smul, add_zero, neg_one_smul]
  refine dq_isoC 𝒜 e _ he huu (fun a b h => ?_) (fun x => ?_)
  · rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul] at h
    have h6 := huniq _ _ 0 0 (by rw [h, zero_smul, zero_smul, add_zero])
    have hb : b = 0 := by
      rcases mul_eq_zero.mp h6.2 with h7 | h7
      · exact h7
      · exact absurd h7 (one_div_ne_zero hc0)
    subst hb
    refine ⟨?_, rfl⟩
    have h8 := h6.1
    simp only [zero_mul, add_zero] at h8
    exact h8
  · obtain ⟨⟨p1, p2⟩, hx, -⟩ := hc x
    refine ⟨p1 + p2 * β / 2, p2 * c, ?_⟩
    rw [hx]
    have comb : ∀ a b a' b' : ℝ, a = a' → b = b' → a • e + b • v = a' • e + b' • v := by
      rintro a b _ _ rfl rfl
      rfl
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    refine comb _ _ _ _ ?_ ?_
    · field_simp
      try ring
    · field_simp
      try ring

section d260frob
variable {A : Type*} [AddCommGroup A] [Module ℝ A]

theorem dq_me (𝒜 : RealAlg A) (e : A) (he : HasUnit 𝒜 e) (x y : A) (a b : ℝ) :
    𝒜.mul (x + a • e) (y + b • e) = 𝒜.mul x y + b • x + a • y + (a * b) • e := by
  obtain ⟨-, hl, hr⟩ := he
  first
    | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, smul_add, smul_smul]; abel1)
    | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, smul_add, smul_smul]; abel1!)
    | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, smul_add, smul_smul, mul_comm, mul_left_comm, mul_assoc]; abel1!)
    | (simp only [dq_ml_add, dq_mr_add, dq_ml_smul, dq_mr_smul, hl, hr, smul_add, smul_smul]; ring_nf; abel1!)

theorem dq_real_of_sq (𝒜 : RealAlg A) (e : A) (he : HasUnit 𝒜 e) (hd : IsDivision 𝒜)
    (w : A) (r : ℝ) (h : 𝒜.mul w w = r • e) (hr0 : 0 ≤ r) : ∃ s : ℝ, w = s • e := by
  obtain ⟨-, hl, hr⟩ := he
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, s * s = r := ⟨_, Real.mul_self_sqrt hr0⟩
  have h3 : 𝒜.mul (w - s • e) (w + s • e) = 𝒜.mul w w - s • s • e := by
    rw [dq_ml_sub, dq_mr_add, dq_mr_add, dq_mr_smul 𝒜 s w e, hr w, dq_ml_smul 𝒜 s e w, hl w,
      dq_ml_smul 𝒜 s e (s • e), hl (s • e)]
    first
      | abel1
      | abel1!
  have h2 : 𝒜.mul (w - s • e) (w + s • e) = 0 := by
    rw [h3, h]
    exact sub_eq_zero.mpr (mul_smul s s e)
  rcases hd _ _ h2 with h3 | h3
  · exact ⟨s, sub_eq_zero.mp h3⟩
  · exact ⟨-s, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h3⟩

theorem dq_normalize (𝒜 : RealAlg A) (e : A) (w : A) (r : ℝ) (h : 𝒜.mul w w = r • e)
    (hr0 : r < 0) : ∃ c : ℝ, c ≠ 0 ∧ 𝒜.mul (c • w) (c • w) = -e := by
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 2 = -r :=
    ⟨_, Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  have ht1 : t ≠ 0 := ne_of_gt ht0
  refine ⟨1 / t, one_div_ne_zero ht1, ?_⟩
  simp only [dq_ml_smul, dq_mr_smul, h, smul_smul]
  have k : 1 / t * (1 / t * r) = -1 := by
    field_simp
    linarith [ht]
  rw [k, neg_one_smul]

theorem dq_pure (𝒜 : RealAlg A) (e : A) (he : HasUnit 𝒜 e) (hq : IsQuadratic 𝒜 e) (x : A) :
    ∃ t r : ℝ, 𝒜.mul (x + t • e) (x + t • e) = r • e := by
  obtain ⟨t0, n, h⟩ := hq x
  refine ⟨-(t0 / 2), n + -(t0 / 2) * -(t0 / 2), ?_⟩
  rw [dq_me 𝒜 e he, h, add_smul, neg_smul]
  rw [show t0 • x = (t0 / 2) • x + (t0 / 2) • x by rw [← add_smul, add_halves]]
  abel

theorem dq_indep2 (e i : A) (hne : e ≠ 0) (hiR : ∀ s : ℝ, i ≠ s • e) :
    ∀ a b : ℝ, a • e + b • i = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  by_cases hb : b = 0
  · subst hb
    rw [zero_smul, add_zero] at h
    exact ⟨dq_smul_e hne h, rfl⟩
  · exfalso
    apply hiR (-(b⁻¹ * a))
    have h2 := congrArg (fun z => b⁻¹ • z) (eq_neg_of_add_eq_zero_right h)
    simp only [smul_smul, inv_mul_cancel₀ hb, one_smul, smul_neg] at h2
    rw [neg_smul]
    exact h2

theorem dq_anti (𝒜 : RealAlg A) (e : A) (hq : IsQuadratic 𝒜 e)
    (i : A) (hii : 𝒜.mul i i = -e) (hiR : ∀ s : ℝ, i ≠ s • e)
    (w : A) (r : ℝ) (hww : 𝒜.mul w w = r • e) (hw : ∀ a b : ℝ, w ≠ a • e + b • i) :
    ∃ c : ℝ, 𝒜.mul i w + 𝒜.mul w i = c • e := by
  obtain ⟨s1, n1, h1⟩ := hq (i + w)
  obtain ⟨s2, n2, h2⟩ := hq (i - w)
  have e1 : 𝒜.mul (i + w) (i + w) = -e + (𝒜.mul i w + 𝒜.mul w i) + r • e := by
    simp only [dq_ml_add, dq_mr_add, hii, hww]
    abel
  have e2 : 𝒜.mul (i - w) (i - w) = -e - (𝒜.mul i w + 𝒜.mul w i) + r • e := by
    simp only [dq_ml_sub, dq_mr_sub, hii, hww]
    abel
  have h3 : (-e + (𝒜.mul i w + 𝒜.mul w i) + r • e) + (-e - (𝒜.mul i w + 𝒜.mul w i) + r • e) =
      (s1 • (i + w) + n1 • e) + (s2 • (i - w) + n2 • e) := by
    rw [← e1, ← e2, h1, h2]
  have key : (s1 - s2) • w = (r + r - 1 - 1 - n1 - n2) • e - (s1 + s2) • i := by
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at h3
    rw [← neg_eq_zero, ← h3]
    simp only [smul_add, smul_sub, sub_smul, add_smul, one_smul]
    abel
  by_cases hs : s1 - s2 = 0
  · rw [hs, zero_smul] at key
    have key2 : (s1 + s2) • i = (r + r - 1 - 1 - n1 - n2) • e := (sub_eq_zero.mp key.symm).symm
    by_cases ht : s1 + s2 = 0
    · have hs1 : s1 = 0 := by linarith
      have h5 := e1.symm.trans h1
      rw [hs1, zero_smul, zero_add] at h5
      refine ⟨n1 + 1 - r, ?_⟩
      rw [sub_smul, add_smul, one_smul, ← h5]
      abel
    · exfalso
      apply hiR ((s1 + s2)⁻¹ * (r + r - 1 - 1 - n1 - n2))
      have h6 := congrArg (fun z => (s1 + s2)⁻¹ • z) key2
      simp only [smul_smul, inv_mul_cancel₀ ht, one_smul] at h6
      exact h6
  · exfalso
    have h6 := congrArg (fun z => (s1 - s2)⁻¹ • z) key
    simp only [smul_smul, inv_mul_cancel₀ hs, one_smul, smul_sub] at h6
    apply hw ((s1 - s2)⁻¹ * (r + r - 1 - 1 - n1 - n2)) (-((s1 - s2)⁻¹ * (s1 + s2)))
    rw [h6, neg_smul, sub_eq_add_neg]

theorem dq_comb (e : A) (r l c : ℝ) :
    r • e + l • c • e + l • l • -e = (r + l * c - l * l) • e := by
  first
    | (rw [smul_neg, smul_neg, sub_smul, add_smul, mul_smul, mul_smul]; abel1)
    | (rw [smul_neg, smul_neg, sub_smul, add_smul, mul_smul, mul_smul]; abel1!)
    | (simp only [smul_neg, sub_smul, add_smul, smul_smul]; abel1!)
    | (simp only [smul_neg, sub_smul, add_smul, smul_smul, mul_comm]; abel1!)

theorem dq_step (𝒜 : RealAlg A) (e : A) (hq : IsQuadratic 𝒜 e)
    (i : A) (hii : 𝒜.mul i i = -e) (hiR : ∀ s : ℝ, i ≠ s • e)
    (w : A) (r : ℝ) (hww : 𝒜.mul w w = r • e) (hw : ∀ a b : ℝ, w ≠ a • e + b • i) :
    ∃ (l r' : ℝ), 𝒜.mul i (w + l • i) + 𝒜.mul (w + l • i) i = 0 ∧
      𝒜.mul (w + l • i) (w + l • i) = r' • e := by
  obtain ⟨cc, hcc⟩ := dq_anti 𝒜 e hq i hii hiR w r hww hw
  refine ⟨cc / 2, r + cc / 2 * cc - cc / 2 * (cc / 2), ?_, ?_⟩
  · simp only [dq_mr_add, dq_ml_add, dq_mr_smul, dq_ml_smul, hii]
    rw [add_add_add_comm, hcc, ← add_smul, add_halves, smul_neg, add_neg_cancel]
  · have e3 : 𝒜.mul (w + (cc / 2) • i) (w + (cc / 2) • i) = 𝒜.mul w w +
        ((cc / 2) • 𝒜.mul i w + (cc / 2) • 𝒜.mul w i) + (cc / 2) • (cc / 2) • 𝒜.mul i i := by
      rw [dq_ml_add, dq_mr_add, dq_mr_add, dq_mr_smul 𝒜 (cc / 2) w i, dq_ml_smul 𝒜 (cc / 2) i w,
        dq_ml_smul 𝒜 (cc / 2) i ((cc / 2) • i), dq_mr_smul 𝒜 (cc / 2) i i]
      first
        | abel1
        | abel1!
    rw [e3, hww, hii, ← smul_add, hcc]
    exact dq_comb e r (cc / 2) cc

end d260frob

section d260frob2
variable {A : Type*} [AddCommGroup A] [Module ℝ A]

theorem dq_indep4 (𝒜 : RealAlg A) (e i j k : A) (he : HasUnit 𝒜 e)
    (hiR : ∀ s : ℝ, i ≠ s • e)
    (hii : 𝒜.mul i i = -e) (hjj : 𝒜.mul j j = -e) (hkk : 𝒜.mul k k = -e)
    (hij : 𝒜.mul i j = k) (hji : 𝒜.mul j i = -k) (hjk : 𝒜.mul j k = i)
    (hkj : 𝒜.mul k j = -i) (hki : 𝒜.mul k i = j) (hik : 𝒜.mul i k = -j) :
    ∀ a b c d : ℝ, a • e + b • i + c • j + d • k = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨hne, hl, hr⟩ := he
  intro a b c d h
  have t1 : 𝒜.mul i (a • e + b • i + c • j + d • k) + 𝒜.mul (a • e + b • i + c • j + d • k) i =
      (a + a) • i - (b + b) • e := by
    simp only [dq_mr_add, dq_ml_add, dq_mr_smul, dq_ml_smul, hl, hr, hii, hij, hji, hik,
      hki, smul_neg, add_smul]
    abel
  have t2 : 𝒜.mul j (a • e + b • i + c • j + d • k) + 𝒜.mul (a • e + b • i + c • j + d • k) j =
      (a + a) • j - (c + c) • e := by
    simp only [dq_mr_add, dq_ml_add, dq_mr_smul, dq_ml_smul, hl, hr, hjj, hij, hji, hjk,
      hkj, smul_neg, add_smul]
    abel
  have t3 : 𝒜.mul k (a • e + b • i + c • j + d • k) + 𝒜.mul (a • e + b • i + c • j + d • k) k =
      (a + a) • k - (d + d) • e := by
    simp only [dq_mr_add, dq_ml_add, dq_mr_smul, dq_ml_smul, hl, hr, hkk, hki, hik, hkj,
      hjk, smul_neg, add_smul]
    abel
  rw [h, dq_mr_zero, dq_ml_zero, add_zero] at t1 t2 t3
  have ha : a = 0 := by
    by_contra ha0
    have h2 : a + a ≠ 0 := by
      intro h3
      apply ha0
      linarith
    apply hiR ((a + a)⁻¹ * (b + b))
    have h4 := congrArg (fun z => (a + a)⁻¹ • z) (sub_eq_zero.mp t1.symm)
    simp only [smul_smul, inv_mul_cancel₀ h2, one_smul] at h4
    exact h4
  subst ha
  simp only [add_zero, zero_smul, zero_sub] at t1 t2 t3
  have hb := dq_smul_e hne (neg_eq_zero.mp t1.symm)
  have hc := dq_smul_e hne (neg_eq_zero.mp t2.symm)
  have hd := dq_smul_e hne (neg_eq_zero.mp t3.symm)
  exact ⟨rfl, by linarith, by linarith, by linarith⟩

end d260frob2

theorem dq_p5 : ∀ (A : Type) [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A),
      HasUnit 𝒜 e → IsDivision 𝒜 → IsAssociative 𝒜 → IsQuadratic 𝒜 e →
      RealAlgIso 𝒜 algR ∨ RealAlgIso 𝒜 algC ∨ RealAlgIso 𝒜 algH := by
  intro A _ _ 𝒜 e he hd ha hq
  obtain ⟨hne, hl, hr⟩ := id he
  by_cases h1 : ∀ x : A, ∃ a : ℝ, x = a • e
  · exact Or.inl (dq_isoR 𝒜 e he h1)
  push_neg at h1
  obtain ⟨x0, hx0⟩ := h1
  obtain ⟨t0, r0, hw0⟩ := dq_pure 𝒜 e he hq x0
  have hw0n : ∀ s : ℝ, x0 + t0 • e ≠ s • e := by
    intro s h
    apply hx0 (s - t0)
    rw [sub_smul, ← h, add_sub_cancel_right]
  have hr0 : r0 < 0 := by
    by_contra h
    push_neg at h
    obtain ⟨s, hs⟩ := dq_real_of_sq 𝒜 e he hd _ _ hw0 h
    exact hw0n s hs
  obtain ⟨c0, hc0, hi⟩ := dq_normalize 𝒜 e _ _ hw0 hr0
  generalize hid : c0 • (x0 + t0 • e) = i at hi
  have hiR : ∀ s : ℝ, i ≠ s • e := by
    intro s h
    apply hw0n (c0⁻¹ * s)
    rw [← smul_smul, ← h, ← hid, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  by_cases h2 : ∀ x : A, ∃ a b : ℝ, x = a • e + b • i
  · exact Or.inr (Or.inl (dq_isoC 𝒜 e i he hi (dq_indep2 e i hne hiR) h2))
  push_neg at h2
  obtain ⟨y0, hy0⟩ := h2
  obtain ⟨t1, r1, hw1⟩ := dq_pure 𝒜 e he hq y0
  have hw1n : ∀ a b : ℝ, y0 + t1 • e ≠ a • e + b • i := by
    intro a b h
    apply hy0 (a - t1) b
    rw [sub_smul, sub_add_eq_add_sub, ← h, add_sub_cancel_right]
  obtain ⟨l1, r1', hanti1, hj0⟩ := dq_step 𝒜 e hq i hi hiR _ _ hw1 hw1n
  have hj0n : ∀ s : ℝ, y0 + t1 • e + l1 • i ≠ s • e := by
    intro s h
    apply hw1n s (-l1)
    rw [neg_smul, ← sub_eq_add_neg, ← h, add_sub_cancel_right]
  have hr1' : r1' < 0 := by
    by_contra h
    push_neg at h
    obtain ⟨s, hs⟩ := dq_real_of_sq 𝒜 e he hd _ _ hj0 h
    exact hj0n s hs
  obtain ⟨c1, hc1, hj⟩ := dq_normalize 𝒜 e _ _ hj0 hr1'
  generalize hjd : c1 • (y0 + t1 • e + l1 • i) = j at hj
  have hij0 : 𝒜.mul i j + 𝒜.mul j i = 0 := by
    rw [← hjd, dq_mr_smul, dq_ml_smul, ← smul_add, hanti1, smul_zero]
  have hjS : ∀ a b : ℝ, j ≠ a • e + b • i := by
    intro a b h
    have h3 : y0 + t1 • e + l1 • i = (c1⁻¹ * a) • e + (c1⁻¹ * b) • i := by
      rw [← smul_smul, ← smul_smul, ← smul_add, ← h, ← hjd, smul_smul, inv_mul_cancel₀ hc1,
        one_smul]
    apply hw1n (c1⁻¹ * a) (c1⁻¹ * b - l1)
    rw [sub_smul, ← add_sub_assoc, ← h3, add_sub_cancel_right]
  have hjR : ∀ s : ℝ, j ≠ s • e := fun s h => hjS s 0 (by rw [h, zero_smul, add_zero])
  generalize hkd : 𝒜.mul i j = k
  have hji : 𝒜.mul j i = -k := by
    rw [← hkd]
    exact eq_neg_of_add_eq_zero_right hij0
  have hik : 𝒜.mul i k = -j := by
    rw [← hkd, ← ha i i j, hi, dq_ml_neg, hl]
  have hki : 𝒜.mul k i = j := by
    rw [← hkd, ha i j i, hji, dq_mr_neg, hik, neg_neg]
  have hkj : 𝒜.mul k j = -i := by
    rw [← hkd, ha i j j, hj, dq_mr_neg, hr]
  have hjk : 𝒜.mul j k = i := by
    rw [← hkd, ← ha j i j, hji, dq_ml_neg, hkj, neg_neg]
  have hkk : 𝒜.mul k k = -e := by
    rw [← hkd, ha i j (𝒜.mul i j), hkd, hjk, hi]
  by_cases h3 : ∀ x : A, ∃ a b c d : ℝ, x = a • e + b • i + c • j + d • k
  · exact Or.inr (Or.inr (dq_isoH 𝒜 e i j k he hi hj hkk hkd hji hjk hkj hki hik
      (dq_indep4 𝒜 e i j k he hiR hi hj hkk hkd hji hjk hkj hki hik) h3))
  exfalso
  push_neg at h3
  obtain ⟨z0, hz0⟩ := h3
  obtain ⟨t2, r2, hw2⟩ := dq_pure 𝒜 e he hq z0
  have hw2n : ∀ a b c d : ℝ, z0 + t2 • e ≠ a • e + b • i + c • j + d • k := by
    intro a b c d h
    apply hz0 (a - t2) b c d
    rw [← sub_eq_zero] at h
    rw [← sub_eq_zero, ← h, sub_smul]
    abel
  have hwi : ∀ a b : ℝ, z0 + t2 • e ≠ a • e + b • i := fun a b h =>
    hw2n a b 0 0 (by rw [h, zero_smul, zero_smul, add_zero, add_zero])
  obtain ⟨l2, r2', hanti2, hw3⟩ := dq_step 𝒜 e hq i hi hiR _ _ hw2 hwi
  have hw1n4 : ∀ a b c d : ℝ, z0 + t2 • e + l2 • i ≠ a • e + b • i + c • j + d • k := by
    intro a b c d h
    apply hw2n a (b - l2) c d
    rw [← sub_eq_zero] at h
    rw [← sub_eq_zero, ← h, sub_smul]
    abel
  have hwj : ∀ a b : ℝ, z0 + t2 • e + l2 • i ≠ a • e + b • j := fun a b h =>
    hw1n4 a 0 b 0 (by rw [h, zero_smul, zero_smul, add_zero, add_zero])
  obtain ⟨l3, r3, hanti3, hw4⟩ := dq_step 𝒜 e hq j hj hjR _ _ hw3 hwj
  have hWi : 𝒜.mul i (z0 + t2 • e + l2 • i + l3 • j) +
      𝒜.mul (z0 + t2 • e + l2 • i + l3 • j) i = 0 := by
    rw [dq_mr_add, dq_ml_add, dq_mr_smul, dq_ml_smul, add_add_add_comm, hanti2,
      ← smul_add, hkd, hji, add_neg_cancel, smul_zero, add_zero]
  have hWn : ∀ a b c d : ℝ, z0 + t2 • e + l2 • i + l3 • j ≠ a • e + b • i + c • j + d • k := by
    intro a b c d h
    apply hw1n4 a b (c - l3) d
    rw [← sub_eq_zero] at h
    rw [← sub_eq_zero, ← h, sub_smul]
    abel
  generalize hW : z0 + t2 • e + l2 • i + l3 • j = W at hanti3 hw4 hWi hWn
  have hr3 : r3 < 0 := by
    by_contra h
    push_neg at h
    obtain ⟨s, hs⟩ := dq_real_of_sq 𝒜 e he hd _ _ hw4 h
    exact hWn s 0 0 0 (by rw [hs, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero])
  have hWi' : 𝒜.mul W i = -(𝒜.mul i W) := eq_neg_of_add_eq_zero_right hWi
  have hWj' : 𝒜.mul W j = -(𝒜.mul j W) := eq_neg_of_add_eq_zero_right hanti3
  have hWk : 𝒜.mul W k = 𝒜.mul k W := by
    rw [← hkd]
    calc 𝒜.mul W (𝒜.mul i j) = 𝒜.mul (𝒜.mul W i) j := (ha W i j).symm
      _ = 𝒜.mul (-(𝒜.mul i W)) j := by rw [hWi']
      _ = -(𝒜.mul (𝒜.mul i W) j) := dq_ml_neg _ _ _
      _ = -(𝒜.mul i (𝒜.mul W j)) := by rw [ha i W j]
      _ = -(𝒜.mul i (-(𝒜.mul j W))) := by rw [hWj']
      _ = 𝒜.mul i (𝒜.mul j W) := by rw [dq_mr_neg, neg_neg]
      _ = 𝒜.mul (𝒜.mul i j) W := (ha i j W).symm
  have hqq : 𝒜.mul (𝒜.mul W k) (𝒜.mul W k) = (-r3) • e := by
    calc 𝒜.mul (𝒜.mul W k) (𝒜.mul W k) = 𝒜.mul W (𝒜.mul k (𝒜.mul W k)) := ha W k _
      _ = 𝒜.mul W (𝒜.mul (𝒜.mul k W) k) := by rw [ha k W k]
      _ = 𝒜.mul W (𝒜.mul (𝒜.mul W k) k) := by rw [hWk]
      _ = 𝒜.mul W (𝒜.mul W (𝒜.mul k k)) := by rw [ha W k k]
      _ = -(𝒜.mul W W) := by rw [hkk, dq_mr_neg, hr, dq_mr_neg]
      _ = (-r3) • e := by rw [hw4, neg_smul]
  obtain ⟨s, hs⟩ := dq_real_of_sq 𝒜 e he hd _ _ hqq (by linarith)
  have h5 : 𝒜.mul (𝒜.mul W k) k = -W := by
    rw [ha W k k, hkk, dq_mr_neg, hr]
  rw [hs, dq_ml_smul, hl] at h5
  apply hWn 0 0 0 (-s)
  simp only [zero_smul, zero_add, neg_smul]
  rw [h5, neg_neg]

end OMA.S_mo_401542

open OMA.S_mo_401542 in
theorem OMA.solution : type_of% @OMA.S_mo_401542.main :=
  ⟨dq_p1R, dq_p1C, dq_p1H, dq_p1O, dq_p1S, dq_p2, dq_p3, dq_p4, dq_p5⟩
