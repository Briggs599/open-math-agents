import OMAStatements.S_arxiv_2202_03361

open OMA.S_arxiv_2202_03361 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_03361.main := by
  intro m c r _ hinv d k l
  unfold mulQSeries
  refine tsum_congr (fun j => ?_)
  congr 1
  have h := hinv (d - (j : ℤ)) k l
  rw [show d - l * k + (m : ℤ) * l ^ 2 - (j : ℤ) = d - (j : ℤ) - l * k + (m : ℤ) * l ^ 2 by ring]
  exact h
