import OMAStatements.S_arxiv_1806_08731

open OMA.S_arxiv_1806_08731 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08731.main := by
  intro m hm
  dsimp only
  refine ⟨{ toFun := fun p => ⟨(3 * m - 2 - p.1.1 - p.1.2.1 - 1, p.1.1, 1 + p.1.2.1 + p.1.2.2), ?_⟩,
            invFun := fun q => ⟨(q.1.2.1, 3 * m - 2 - 1 - q.1.1 - q.1.2.1,
              q.1.1 + q.1.2.1 + q.1.2.2 - (3 * m - 2)), ?_⟩,
            left_inv := ?_, right_inv := ?_ }, fun p => rfl, fun q => rfl, fun p => ?_⟩
  · have h := p.2
    refine ⟨?_, ?_⟩ <;> dsimp only <;> omega
  · have h := q.2
    dsimp only
    omega
  · intro p
    have h := p.2
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
  · intro q
    have h := q.2
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
  · have h := p.2
    show weight (3 * m - 2 - p.1.1 - p.1.2.1 - 1, p.1.1, 1 + p.1.2.1 + p.1.2.2) =
      weight p.1 + 3 * m
    simp only [weight]
    omega
