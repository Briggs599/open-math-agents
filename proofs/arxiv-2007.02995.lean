import OMAStatements.S_arxiv_2007_02995

open OMA.S_arxiv_2007_02995 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_02995.main := by
  intro i
  fin_cases i <;>
  · rintro ⟨c, hc, h⟩
    have e := fun k => congrFun h k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at e0 e1 e2 e3
    simp only [Fin.sum_univ_five] at e0 e1 e2 e3
    have := hc 0
    have := hc 1
    have := hc 2
    have := hc 3
    have := hc 4
    simp [intersectionVector] at e0 e1 e2 e3
    all_goals linarith
