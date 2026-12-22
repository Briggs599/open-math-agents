import OMAStatements.S_mo_359009

theorem OMA.solution : type_of% @OMA.S_mo_359009.main := by
  intro H K X _ _ _ _ _ _ p fiber psi h1 h2
  have hA : fiber = 0 ↔ Function.Surjective p.dualMap := by
    constructor
    · intro hf φ
      have h0 : (Module.Dual.eval ℝ H fiber) φ = 0 := by simp [hf]
      exact (h1 φ).1 h0
    · intro hs
      refine (Module.forall_dual_apply_eq_zero_iff ℝ fiber).1 ?_
      intro φ
      obtain ⟨ψ, hψ⟩ := hs φ
      have h0 := (h1 φ).2 ⟨ψ, hψ⟩
      simpa using h0
  have hB : fiber = 0 ↔ psi 1 ≠ 0 := by
    constructor
    · intro hf h0
      obtain ⟨φ, hφ⟩ := (h2 1).1 h0
      simp [hf] at hφ
    · intro hne
      refine (Module.forall_dual_apply_eq_zero_iff ℝ fiber).1 ?_
      intro φ
      have h3 : psi (φ fiber) = 0 := (h2 (φ fiber)).2 ⟨φ, by simp⟩
      by_contra hc
      apply hne
      have h4 : psi 1 = (φ fiber)⁻¹ • psi (φ fiber) := by
        rw [← map_smul, smul_eq_mul, inv_mul_cancel₀ hc]
      rw [h4, h3, smul_zero]
  refine ⟨hA, hA.symm.trans hB, ?_⟩
  rw [hA]
  exact LinearMap.dualMap_surjective_iff
