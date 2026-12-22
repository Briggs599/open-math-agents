import OMAStatements.S_arxiv_2611_00997

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_00997.main := by
  intro h a b f
  constructor
  · intro x
    simp only [OMA.S_arxiv_2611_00997.shift, OMA.S_arxiv_2611_00997.mulExp]
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  · intro x
    simp only [OMA.S_arxiv_2611_00997.shift, OMA.S_arxiv_2611_00997.mulExp]
    rw [← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    ring_nf
