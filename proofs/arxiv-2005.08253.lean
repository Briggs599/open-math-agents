import OMAStatements.S_arxiv_2005_08253

open OMA.S_arxiv_2005_08253 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08253.main := by
  intro K _ α
  let P : (Fin 8 → K) ≃ₗ[K] (Fin 8 → K) :=
    { toFun := fun v => ![v 0 - α * v 1, v 1, v 2, v 3 - α * (v 4 - v 0 + α * v 1),
        v 4 - v 0 + α * v 1, v 5, v 6 - α * v 7, v 7]
      map_add' := by
        intro v w
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c v
        funext i
        fin_cases i <;> simp <;> ring
      invFun := fun w => ![w 0 + α * w 1, w 1, w 2, w 3 + α * w 4, w 4 + w 0, w 5,
        w 6 + α * w 7, w 7]
      left_inv := by
        intro v
        funext i
        fin_cases i <;> simp <;> ring
      right_inv := by
        intro w
        funext i
        fin_cases i <;> simp <;> ring }
  refine ⟨P, fun x t v => ?_⟩
  funext r
  fin_cases r <;>
    simp [P, restricted, reduced, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring
