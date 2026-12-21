import OMAStatements.S_mo_306699

namespace P306
open Matrix OMA.S_mo_306699

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K] [IsOrderedRing K]

theorem doubled_sub_one (H : Matrix ι ι K) :
    doubled H - 1 = fromRows H (-H) * fromCols (1 : Matrix ι ι K) 1 := by
  rw [doubled, add_sub_cancel_left]

theorem sq_zero (H : Matrix ι ι K) : (doubled H - 1) ^ 2 = 0 := by
  rw [doubled_sub_one, sq, Matrix.mul_assoc, ← Matrix.mul_assoc (fromCols 1 1),
    fromCols_mul_fromRows, Matrix.one_mul, Matrix.one_mul, add_neg_cancel, Matrix.zero_mul,
    Matrix.mul_zero]

theorem charpoly_doubled (H : Matrix ι ι K) :
    (doubled H).charpoly = (Polynomial.X - 1) ^ (Fintype.card (ι ⊕ ι)) := by
  have hnil : IsNilpotent (doubled H - 1) := ⟨2, sq_zero H⟩
  have h1 : (doubled H - 1).charpoly = Polynomial.X ^ (Fintype.card (ι ⊕ ι)) :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
  have h2 := Matrix.charpoly_sub_scalar (doubled H) 1
  have h3 : doubled H - scalar (ι ⊕ ι) (1 : K) = doubled H - 1 := by
    rw [map_one]
  rw [h3, h1] at h2
  have h4 := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C (1 : K))) h2
  simp only [Polynomial.comp_assoc, Polynomial.X_pow_comp] at h4
  have h5 : (Polynomial.X + Polynomial.C (1 : K)).comp (Polynomial.X - Polynomial.C 1) =
      Polynomial.X := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel]
  rw [h5, Polynomial.comp_X] at h4
  rw [← h4, Polynomial.C_1]

/-- the signed indicator of a set of doubled indices -/
def dS (S : Finset (ι ⊕ ι)) (i : ι) : K :=
  (if Sum.inl i ∈ S then 1 else 0) - (if Sum.inr i ∈ S then 1 else 0)

theorem sum_sub (S : Finset (ι ⊕ ι)) (f : ι ⊕ ι → K) :
    ∑ x : S, f x = ∑ a : ι, (if Sum.inl a ∈ S then f (Sum.inl a) else 0) +
      ∑ a : ι, (if Sum.inr a ∈ S then f (Sum.inr a) else 0) := by
  rw [Finset.sum_coe_sort S f]
  have h : ∑ x ∈ S, f x = ∑ x, if x ∈ S then f x else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [h, Fintype.sum_sum_type]

theorem minor_doubled (H : Matrix ι ι K) (S : Finset (ι ⊕ ι)) :
    principalMinor (doubled H) S = (1 + diagonal (dS S) * H).det := by
  unfold principalMinor doubled
  have e1 : (1 + fromRows H (-H) * fromCols (1 : Matrix ι ι K) 1).submatrix
      (Subtype.val : S → ι ⊕ ι) (Subtype.val : S → ι ⊕ ι) =
      (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K).submatrix (Subtype.val : S → ι ⊕ ι) Subtype.val +
        (fromRows H (-H) * fromCols (1 : Matrix ι ι K) 1).submatrix
          (Subtype.val : S → ι ⊕ ι) Subtype.val := rfl
  rw [e1, submatrix_one _ Subtype.val_injective,
    submatrix_mul _ _ _ (id : ι → ι) _ Function.bijective_id, det_one_add_mul_comm]
  have key : (fromCols (1 : Matrix ι ι K) 1).submatrix id (Subtype.val : S → ι ⊕ ι) *
      (fromRows H (-H)).submatrix (Subtype.val : S → ι ⊕ ι) id = diagonal (dS S) * H := by
    ext i j
    rw [mul_apply, diagonal_mul]
    refine (sum_sub S (fun y => fromCols (1 : Matrix ι ι K) 1 i y * fromRows H (-H) y j)).trans ?_
    simp only [fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    all_goals first
      | (intro b _ hb; simp [one_apply_ne (Ne.symm hb)])
      | (intro h; exact absurd (Finset.mem_univ _) h)
      | skip
    by_cases h1 : Sum.inl i ∈ S <;> by_cases h2 : Sum.inr i ∈ S <;> simp [h1, h2, dS]
  rw [key]

theorem minor_piecewise (A : Matrix ι ι K) (T : Finset ι) :
    Matrix.detRowAlternating (T.piecewise (fun i => A i) (fun i => (1 : Matrix ι ι K) i)) =
      principalMinor A T := by
  set M : Matrix ι ι K := T.piecewise (fun i => A i) (fun i => (1 : Matrix ι ι K) i) with hM
  have hent : ∀ i j, M i j = if i ∈ T then A i j else (1 : Matrix ι ι K) i j := by
    intro i j
    by_cases hi : i ∈ T <;> simp [hM, hi]
  change M.det = _
  rw [← det_submatrix_equiv_self (Equiv.sumCompl (fun i => i ∈ T)) M,
    ← fromBlocks_toBlocks (M.submatrix (Equiv.sumCompl (fun i => i ∈ T))
      (Equiv.sumCompl (fun i => i ∈ T)))]
  have h21 : (M.submatrix (Equiv.sumCompl (fun i => i ∈ T))
      (Equiv.sumCompl (fun i => i ∈ T))).toBlocks₂₁ = 0 := by
    ext a b
    rw [toBlocks₂₁, of_apply, submatrix_apply, Equiv.sumCompl_apply_inr,
      Equiv.sumCompl_apply_inl, hent, if_neg a.2,
      one_apply_ne (fun h => a.2 (by rw [h]; exact b.2)), Matrix.zero_apply]
  have h22 : (M.submatrix (Equiv.sumCompl (fun i => i ∈ T))
      (Equiv.sumCompl (fun i => i ∈ T))).toBlocks₂₂ = 1 := by
    ext a b
    rw [toBlocks₂₂, of_apply, submatrix_apply, Equiv.sumCompl_apply_inr,
      Equiv.sumCompl_apply_inr, hent, if_neg a.2]
    by_cases hab : a = b
    · subst hab
      rw [one_apply_eq, one_apply_eq]
    · rw [one_apply_ne hab, one_apply_ne (fun h => hab (Subtype.ext h))]
  have h11 : (M.submatrix (Equiv.sumCompl (fun i => i ∈ T))
      (Equiv.sumCompl (fun i => i ∈ T))).toBlocks₁₁ =
      (A.submatrix (↑) (↑) : Matrix T T K) := by
    ext a b
    rw [toBlocks₁₁, of_apply, submatrix_apply, Equiv.sumCompl_apply_inl,
      Equiv.sumCompl_apply_inl, hent, if_pos a.2]
    rfl
  rw [h21, h22, h11, det_fromBlocks_zero₂₁, det_one, mul_one]
  rfl

theorem det_expand (α β : ι → K) (A : Matrix ι ι K) :
    (Matrix.of fun i j => α i * A i j + β i * (1 : Matrix ι ι K) i j).det =
      ∑ T : Finset ι, (∏ i, T.piecewise α β i) * principalMinor A T := by
  have h1 : (Matrix.of fun i j => α i * A i j + β i * (1 : Matrix ι ι K) i j : Matrix ι ι K) =
      ((fun i => α i • A i) + (fun i => β i • (1 : Matrix ι ι K) i) : ι → ι → K) := by
    ext i j
    simp [smul_eq_mul]
  have h2 : ∀ T : Finset ι, T.piecewise (fun i => α i • A i)
      (fun i => β i • (1 : Matrix ι ι K) i) =
      fun i => T.piecewise α β i • T.piecewise (fun i => A i) (fun i => (1 : Matrix ι ι K) i) i := by
    intro T
    funext i
    by_cases hi : i ∈ T <;> simp [hi]
  calc (Matrix.of fun i j => α i * A i j + β i * (1 : Matrix ι ι K) i j).det
      = Matrix.detRowAlternating
          ((fun i => α i • A i) + (fun i => β i • (1 : Matrix ι ι K) i)) := by
        rw [h1]
        rfl
    _ = ∑ T : Finset ι, Matrix.detRowAlternating (T.piecewise (fun i => α i • A i)
          (fun i => β i • (1 : Matrix ι ι K) i)) := by
        rw [AlternatingMap.map_add_univ]
    _ = ∑ T : Finset ι, (∏ i, T.piecewise α β i) * principalMinor A T := by
        refine Finset.sum_congr rfl (fun T _ => ?_)
        rw [h2, AlternatingMap.map_smul_univ, smul_eq_mul, minor_piecewise]

theorem key_formula (A : Matrix ι ι K) (hA : 0 < (A + 1).det) (S : Finset (ι ⊕ ι)) :
    principalMinor (reduction A) S * (A + 1).det =
      ∑ T : Finset ι, (∏ i, T.piecewise (fun i => 1 + dS S i) (fun i => 1 - dS S i) i) *
        principalMinor A T := by
  rw [← det_expand]
  have hu : IsUnit (A + 1).det := hA.ne'.isUnit
  rw [reduction, if_pos hA, minor_doubled, ← det_mul]
  congr 1
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hu,
    Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, diagonal_mul, Matrix.sub_apply, of_apply]
  ring

theorem dS_cases (S : Finset (ι ⊕ ι)) (i : ι) :
    (dS S i : K) = 1 ∨ (dS S i : K) = 0 ∨ (dS S i : K) = -1 := by
  unfold dS
  split_ifs <;> norm_num

theorem dS_lift (s : Finset ι) (i : ι) :
    (dS (liftSet s) i : K) = if i ∈ s then 1 else -1 := by
  by_cases h : i ∈ s <;> simp [dS, liftSet, h]

theorem part4 (A : Matrix ι ι K) (hA : 0 < (A + 1).det) (s : Finset ι) :
    principalMinor (reduction A) (liftSet s) * (A + 1).det =
      2 ^ Fintype.card ι * principalMinor A s := by
  rw [key_formula A hA, Finset.sum_eq_single s]
  · congr 1
    rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases h : i ∈ s <;> norm_num [Finset.piecewise, dS_lift, h]
  · intro T _ hT
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ T ↔ i ∈ s) := by
      by_contra hc
      push_neg at hc
      exact hT (Finset.ext hc)
    have h0 : T.piecewise (fun i => (1 : K) + dS (liftSet s) i) (fun i => (1 : K) - dS (liftSet s) i) i = 0 := by
      by_cases h1 : i ∈ T
      · have h2 : i ∉ s := fun h2 => hi ⟨fun _ => h2, fun _ => h1⟩
        norm_num [Finset.piecewise, dS_lift, h1, h2]
      · have h2 : i ∈ s := by
          by_contra h2
          exact hi ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        norm_num [Finset.piecewise, dS_lift, h1, h2]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ s) h

theorem prod_nn (f : ι → K) (h : ∀ i, 0 ≤ f i) : 0 ≤ ∏ i, f i :=
  Finset.prod_induction f (fun x => 0 ≤ x) (fun _ _ ha hb => mul_nonneg ha hb) zero_le_one
    (fun i _ => h i)

theorem prod_ps (f : ι → K) (h : ∀ i, 0 < f i) : 0 < ∏ i, f i :=
  Finset.prod_induction f (fun x => 0 < x) (fun _ _ ha hb => mul_pos ha hb) one_pos
    (fun i _ => h i)

theorem sum_ps (f : Finset ι → K) (h : ∀ a, 0 ≤ f a) (a0 : Finset ι) (h0 : 0 < f a0) :
    0 < ∑ a, f a := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a0)]
  have h1 : 0 ≤ ∑ a ∈ Finset.univ.erase a0, f a :=
    Finset.sum_induction f (fun x => 0 ≤ x) (fun _ _ ha hb => add_nonneg ha hb) le_rfl
      (fun a _ => h a)
  linarith

theorem det_add_one_pos (A : Matrix ι ι K) (hP : IsP A) : 0 < (A + 1).det := by
  have h : A + 1 = Matrix.of fun i j => (1 : K) * A i j + 1 * (1 : Matrix ι ι K) i j := by
    ext i j
    simp
  rw [h, det_expand]
  refine sum_ps _ (fun T => ?_) ∅ ?_
  · norm_num [Finset.piecewise]
    exact (hP T).le
  · norm_num [Finset.piecewise, hP ∅]

theorem isP_iff (A : Matrix ι ι K) : IsP (reduction A) ↔ IsP A := by
  constructor
  · intro hR
    have hA : 0 < (A + 1).det := by
      by_contra hA
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
      · exact hA (by rw [det_isEmpty]; exact one_pos)
      · haveI : Nonempty ι := ⟨i0⟩
        have hz : (1 : Matrix ι ι K) + diagonal (dS (liftSet ∅)) = 0 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [dS_lift]
          · simp [one_apply_ne hij, hij]
        have h := hR (liftSet ∅)
        rw [reduction, if_neg hA, minor_doubled, Matrix.mul_one, hz, det_zero] at h
        exact lt_irrefl _ h
    intro s
    have h1 := part4 A hA s
    have h2 := hR (liftSet s)
    have h3 : (0 : K) < 2 ^ Fintype.card ι := pow_pos (by norm_num) _
    have h4 : 0 < 2 ^ Fintype.card ι * principalMinor A s := by
      rw [← h1]
      exact mul_pos h2 hA
    by_contra h5
    push_neg at h5
    have h6 := mul_le_mul_of_nonneg_left h5 h3.le
    rw [mul_zero] at h6
    exact lt_irrefl _ (lt_of_lt_of_le h4 h6)
  · intro hP S
    have hA := det_add_one_pos A hP
    have h1 := key_formula A hA S
    have hsum : 0 < ∑ T : Finset ι, (∏ i, T.piecewise (fun i => (1 : K) + dS S i)
        (fun i => (1 : K) - dS S i) i) * principalMinor A T := by
      refine sum_ps _ (fun T => ?_) (Finset.univ.filter (fun i => (dS S i : K) = 1)) ?_
      · refine mul_nonneg (prod_nn _ (fun i => ?_)) (hP T).le
        rcases dS_cases (K := K) S i with h | h | h <;> by_cases hi : i ∈ T <;>
          norm_num [Finset.piecewise, hi, h]
      · refine mul_pos (prod_ps _ (fun i => ?_)) (hP _)
        rcases dS_cases (K := K) S i with h | h | h <;> norm_num [Finset.piecewise, h]
    rw [← h1] at hsum
    by_contra h5
    push_neg at h5
    have h6 := mul_le_mul_of_nonneg_right h5 hA.le
    rw [zero_mul] at h6
    exact lt_irrefl _ (lt_of_lt_of_le hsum h6)

end P306

theorem OMA.solution : type_of% @OMA.S_mo_306699.main := by
  intro K _ _ _ n A
  refine ⟨P306.sq_zero _, ?_, P306.isP_iff A, ?_⟩
  · have h := P306.charpoly_doubled
      (if 0 < (A + 1).det then (A - 1) * (A + 1)⁻¹ else (1 : Matrix (Fin n) (Fin n) K))
    rw [Fintype.card_sum, Fintype.card_fin, ← two_mul] at h
    exact h
  · intro hA s
    have h := P306.part4 A hA s
    rw [Fintype.card_fin] at h
    exact h
