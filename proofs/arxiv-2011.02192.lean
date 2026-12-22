import OMAStatements.S_arxiv_2011_02192

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_02192.main := by
  intro A _ P b h
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.2 h
  refine ⟨expand A 2 Q, ?_⟩
  rw [hQ, map_mul]
  congr 1
  rw [map_sub, expand_X, expand_C, map_neg, sub_neg_eq_add]
