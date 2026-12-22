import OMAStatements.S_arxiv_2007_12119

namespace Rev2007
open OMA.S_arxiv_2007_12119

theorem ps (n : ℕ) {m p : ℕ} (a : Fin m → ℤ) (b : Fin p → ℤ) :
    pairSum n (fun j => -b j.rev) (fun i => -a i.rev) = pairSum n a b := by
  unfold pairSum
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun i => ?_)
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun j => ?_)
  show shiftedChoose n (-b j.rev - -a i.rev) = shiftedChoose n (a i.rev - b j.rev)
  congr 1
  ring

end Rev2007

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_12119.main := by
  intro n m p a b
  unfold OMA.S_arxiv_2007_12119.dimensionInvariant
  rw [Rev2007.ps n a b, Rev2007.ps n b a, Rev2007.ps n b b, Rev2007.ps n a a]
  ring
