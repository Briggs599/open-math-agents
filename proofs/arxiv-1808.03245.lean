import OMAStatements.S_arxiv_1808_03245

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03245.main := by
  intro r n _ _ B _ hnd c
  split_ifs with hc
  · subst hc
    simp
  · have hx : ∃ x, B c x ≠ 0 := by
      by_contra h'
      push_neg at h'
      exact hc (hnd.1 c h')
    obtain ⟨x0, hx0⟩ := hx
    let ψ' : AddChar (Fin n → ZMod r) ℂ :=
      (ZMod.stdAddChar).compAddMonoidHom (B c).toAddMonoidHom
    have hψ' : ψ' ≠ 1 := by
      rw [AddChar.ne_one_iff]
      refine ⟨x0, fun h => hx0 ?_⟩
      have h1 : ZMod.stdAddChar (B c x0) = ZMod.stdAddChar (0 : ZMod r) := by
        rw [AddChar.map_zero_eq_one]
        exact h
      exact ZMod.injective_stdAddChar h1
    exact AddChar.sum_eq_zero_of_ne_one hψ'
