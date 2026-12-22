import OMAStatements.S_arxiv_2603_02868

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_02868.main := by
  intro H J hH
  have h0 : ∀ x, (∑ j : Fin 3, ∑ k : Fin 3, (H x j k * J x j k - H x j k * J x k j)) = 0 := by
    intro x
    simp only [Fin.sum_univ_three]
    rw [hH x 0 1, hH x 0 2, hH x 1 2]
    ring
  simp only [h0, MeasureTheory.integral_zero]
