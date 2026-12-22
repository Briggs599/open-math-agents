import OMAStatements.S_arxiv_2305_12968

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_12968.main := by
  intro r s d
  have hd_def : d = 1 - r * s := rfl
  clear_value s d
  subst hd_def
  refine ⟨?_, fun hd => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · have hd' : 1 - s * r ≠ 0 := by rw [mul_comm]; exact hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hd, hd'] <;> ring
