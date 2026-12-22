import OMAStatements.S_mo_61950

theorem OMA.solution : type_of% @OMA.S_mo_61950.main := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ⟨AlgHom.id ℝ ℂ⟩⟩
  · intro hs
    obtain ⟨r, hr⟩ := hs Complex.I
    have him := congrArg Complex.im hr
    simp at him
  · refine ⟨fun f => ?_⟩
    have h1 : f Complex.I * f Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    nlinarith [mul_self_nonneg (f Complex.I)]
