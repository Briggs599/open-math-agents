import OMAStatements.S_arxiv_1806_00267

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_00267.main := by
  intro a b c d
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (funext i; fin_cases i <;> simp [OMA.S_arxiv_1806_00267.quartics] <;> ring)
