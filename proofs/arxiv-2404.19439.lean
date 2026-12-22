import OMAStatements.S_arxiv_2404_19439

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_19439.main := by
  intro a b
  unfold OMA.S_arxiv_2404_19439.IsIntegral
  constructor
  · rintro ⟨_, _, ⟨m3, h3⟩, ⟨m4, h4⟩⟩
    refine ⟨m3 + 4 * m4, -2 * m3 - 9 * m4, ?_, ?_⟩
    · push_cast
      linear_combination -h3 - 6 * h4
    · push_cast
      linear_combination (-3 : ℂ) * h3 - 12 * h4
  · rintro ⟨x, y, rfl, rfl⟩
    refine ⟨⟨-3 * x, ?_⟩, ⟨3 * x + 3 * y, ?_⟩, ⟨9 * x + 4 * y, ?_⟩, ⟨-2 * x - y, ?_⟩⟩ <;>
      (push_cast; ring)
