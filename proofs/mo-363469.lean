import OMAStatements.S_mo_363469

theorem OMA.solution : type_of% @OMA.S_mo_363469.main := by
  refine ⟨1, 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · haveI : PathConnectedSpace ((Fin (1 + 1) → ℂ) × (Fin (2 + 1) → ℂ)) :=
      IsTopologicalAddGroup.pathConnectedSpace
    unfold OMA.S_mo_363469.cone
    apply isConnected_range
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact ((continuous_apply i).comp continuous_fst).mul
      ((continuous_apply j).comp continuous_snd)
  · intro t p q hpq hpq'
    unfold OMA.S_mo_363469.lineDim
    split_ifs <;> first | omega | simp
  · rintro ⟨h1, -⟩
    obtain ⟨u, -, he⟩ := h1 0 (by norm_num)
      (fun i j => if i = 1 ∧ j = 0 then (1 : ℂ) else 0) (by
        intro i j h
        by_cases hij : i = 1 ∧ j = 0
        · omega
        · exact absurd (if_neg hij) h)
    have e1 := congrFun (congrFun he 1) 0
    have e2 := congrFun (congrFun he 0) 1
    simp [OMA.S_mo_363469.eulerCup] at e1 e2
    rw [e2] at e1
    norm_num at e1
