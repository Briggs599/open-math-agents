import OMAStatements.S_arxiv_2112_12891

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_12891.main := by
  intro x₀ y y₁ y₂ q₀ q₀₁ q₀₂ q₁ q₁₀ q₁₁ q₁₂ hx hy hy₂ h₁ h₀ hq₁₀ hq₁₁ hq₁₂ hq₀₁ hy₁ hglue
  subst hq₁₀ hq₁₁ hq₁₂ hq₀₁ hy₁
  rw [hglue]
  field_simp
