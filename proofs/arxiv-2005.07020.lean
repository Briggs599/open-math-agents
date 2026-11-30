import OMAStatements.S_arxiv_2005_07020

open OMA.S_arxiv_2005_07020 in
/-- For each of the six families, `2 * squares = 7 * twiceSize + 28` is a polynomial identity. -/
theorem OMA.A2005.key (a b r : ℤ) (k : Fin 6) :
    2 * squares a b r k = 7 * twiceSize (runners a b r k) + 28 := by
  fin_cases k <;> simp [squares, runners, twiceSize, Fin.sum_univ_succ] <;> ring

open OMA.S_arxiv_2005_07020 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07020.main := by
  intro n a b r k _
  have key := OMA.A2005.key (a : ℤ) (b : ℤ) (r : ℤ) k
  constructor <;> intro h <;> omega
