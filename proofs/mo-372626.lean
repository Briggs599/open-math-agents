import OMAStatements.S_mo_372626

open OMA.S_mo_372626 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_372626.main := by
  intro a b _ _
  have hc2 : coord 2 = -(X 0 + X 1) := rfl
  have hsum : ∀ w : Equiv.Perm (Fin 3), coord (w 0) + coord (w 1) + coord (w 2) = 0 := by
    intro w
    have h := Equiv.sum_comp w coord
    simp only [Fin.sum_univ_three] at h
    rw [h, hc2]
    show X 0 + X 1 + -(X 0 + X 1) = (0 : A)
    ring
  have hact : ∀ w j, act w (coord j) = coord (w j) := by
    intro w j
    have h0 : act w (X 0) = coord (w 0) := by simp [act]
    have h1 : act w (X 1) = coord (w 1) := by simp [act]
    fin_cases j
    · exact h0
    · exact h1
    · show act w (coord 2) = coord (w 2)
      rw [hc2, map_neg, map_add, h0, h1]
      linear_combination -(hsum w)
  obtain ⟨φ, hφdef⟩ : ∃ φ : A →ₐ[ℝ] A, φ = aeval (fun i => -X i : Fin 2 → A) := ⟨_, rfl⟩
  have hφ0 : φ (X 0) = -X 0 := by simp [hφdef]
  have hφ1 : φ (X 1) = -X 1 := by simp [hφdef]
  have hφ : ∀ j, φ (coord j) = -coord j := by
    intro j
    fin_cases j
    · exact hφ0
    · exact hφ1
    · show φ (coord 2) = -coord 2
      rw [hc2, map_neg, map_add, hφ0, hφ1]
      ring
  have hφC : ∀ s : ℝ, φ (C s) = C s := by
    intro s
    rw [← MvPolynomial.algebraMap_eq]
    exact φ.commutes s
  have hB : ∀ s i, φ (B s i) = B s i := by
    intro s i
    simp only [B, map_sum, map_pow, map_mul, hφC, hφ, mul_neg, neg_sq]
  refine ⟨∏ j, coord j, ?_, ?_⟩
  · intro w
    rw [map_prod]
    simp only [hact]
    exact Equiv.prod_comp w coord
  · intro hmem
    have hle : Algebra.adjoin ℝ ({B (3*a) 0, B (-3*b) 2} : Set A) ≤ AlgHom.equalizer φ (AlgHom.id ℝ A) := by
      apply Algebra.adjoin_le
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact (AlgHom.mem_equalizer _ _ _).2 (hB _ _)
      · exact (AlgHom.mem_equalizer _ _ _).2 (hB _ _)
    have hfix := (AlgHom.mem_equalizer _ _ _).1 (hle hmem)
    rw [map_prod] at hfix
    simp only [hφ, AlgHom.id_apply, Fin.prod_univ_three] at hfix
    have hc0 : coord 0 = X 0 := rfl
    have hc1 : coord 1 = X 1 := rfl
    rw [hc0, hc1, hc2] at hfix
    have hev := congrArg (MvPolynomial.eval (fun _ => (1:ℝ))) hfix
    simp only [map_mul, map_neg, map_add, MvPolynomial.eval_X] at hev
    norm_num at hev
