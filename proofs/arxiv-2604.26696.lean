import OMAStatements.S_arxiv_2604_26696
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26696.main := by
  intro lam σ c s h
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [OMA.S_arxiv_2604_26696.metric, OMA.S_arxiv_2604_26696.rotate,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    linear_combination (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) * h
  · intro x
    funext i
    fin_cases i <;>
      simp [OMA.S_arxiv_2604_26696.complexStructure, OMA.S_arxiv_2604_26696.rotate] <;> ring
  · intro x y z w
    simp only [OMA.S_arxiv_2604_26696.curvature, OMA.S_arxiv_2604_26696.wedgeCoord,
      OMA.S_arxiv_2604_26696.rotate,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    linear_combination (c^2*(lam*w 0*x 0*y 1*z 1 - lam*w 0*x 1*y 0*z 1 - lam*w 1*x 0*y 1*z 0 + lam*w 1*x 1*y 0*z 0 - lam*w 2*x 2*y 3*z 3 + lam*w 2*x 3*y 2*z 3 + lam*w 3*x 2*y 3*z 2 - lam*w 3*x 3*y 2*z 2 - σ*w 0*x 0*y 2*z 2 + σ*w 0*x 0*y 3*z 3 - σ*w 0*x 1*y 2*z 3 - σ*w 0*x 1*y 3*z 2 + σ*w 0*x 2*y 0*z 2 + σ*w 0*x 2*y 1*z 3 - σ*w 0*x 3*y 0*z 3 + σ*w 0*x 3*y 1*z 2 - σ*w 1*x 0*y 2*z 3 - σ*w 1*x 0*y 3*z 2 + σ*w 1*x 1*y 2*z 2 - σ*w 1*x 1*y 3*z 3 + σ*w 1*x 2*y 0*z 3 - σ*w 1*x 2*y 1*z 2 + σ*w 1*x 3*y 0*z 2 + σ*w 1*x 3*y 1*z 3 + σ*w 2*x 0*y 2*z 0 + σ*w 2*x 0*y 3*z 1 - σ*w 2*x 1*y 2*z 1 + σ*w 2*x 1*y 3*z 0 - σ*w 2*x 2*y 0*z 0 + σ*w 2*x 2*y 1*z 1 - σ*w 2*x 3*y 0*z 1 - σ*w 2*x 3*y 1*z 0 + σ*w 3*x 0*y 2*z 1 - σ*w 3*x 0*y 3*z 0 + σ*w 3*x 1*y 2*z 0 + σ*w 3*x 1*y 3*z 1 - σ*w 3*x 2*y 0*z 1 - σ*w 3*x 2*y 1*z 0 + σ*w 3*x 3*y 0*z 0 - σ*w 3*x 3*y 1*z 1) + lam*w 0*x 0*y 1*z 1 - lam*w 0*x 1*y 0*z 1 - lam*w 1*x 0*y 1*z 0 + lam*w 1*x 1*y 0*z 0 - lam*w 2*x 2*y 3*z 3 + lam*w 2*x 3*y 2*z 3 + lam*w 3*x 2*y 3*z 2 - lam*w 3*x 3*y 2*z 2 + s^2*(lam*w 0*x 0*y 1*z 1 - lam*w 0*x 1*y 0*z 1 - lam*w 1*x 0*y 1*z 0 + lam*w 1*x 1*y 0*z 0 - lam*w 2*x 2*y 3*z 3 + lam*w 2*x 3*y 2*z 3 + lam*w 3*x 2*y 3*z 2 - lam*w 3*x 3*y 2*z 2 - σ*w 0*x 0*y 2*z 2 + σ*w 0*x 0*y 3*z 3 - σ*w 0*x 1*y 2*z 3 - σ*w 0*x 1*y 3*z 2 + σ*w 0*x 2*y 0*z 2 + σ*w 0*x 2*y 1*z 3 - σ*w 0*x 3*y 0*z 3 + σ*w 0*x 3*y 1*z 2 - σ*w 1*x 0*y 2*z 3 - σ*w 1*x 0*y 3*z 2 + σ*w 1*x 1*y 2*z 2 - σ*w 1*x 1*y 3*z 3 + σ*w 1*x 2*y 0*z 3 - σ*w 1*x 2*y 1*z 2 + σ*w 1*x 3*y 0*z 2 + σ*w 1*x 3*y 1*z 3 + σ*w 2*x 0*y 2*z 0 + σ*w 2*x 0*y 3*z 1 - σ*w 2*x 1*y 2*z 1 + σ*w 2*x 1*y 3*z 0 - σ*w 2*x 2*y 0*z 0 + σ*w 2*x 2*y 1*z 1 - σ*w 2*x 3*y 0*z 1 - σ*w 2*x 3*y 1*z 0 + σ*w 3*x 0*y 2*z 1 - σ*w 3*x 0*y 3*z 0 + σ*w 3*x 1*y 2*z 0 + σ*w 3*x 1*y 3*z 1 - σ*w 3*x 2*y 0*z 1 - σ*w 3*x 2*y 1*z 0 + σ*w 3*x 3*y 0*z 0 - σ*w 3*x 3*y 1*z 1) - σ*w 0*x 0*y 2*z 2 + σ*w 0*x 0*y 3*z 3 - σ*w 0*x 1*y 2*z 3 - σ*w 0*x 1*y 3*z 2 + σ*w 0*x 2*y 0*z 2 + σ*w 0*x 2*y 1*z 3 - σ*w 0*x 3*y 0*z 3 + σ*w 0*x 3*y 1*z 2 - σ*w 1*x 0*y 2*z 3 - σ*w 1*x 0*y 3*z 2 + σ*w 1*x 1*y 2*z 2 - σ*w 1*x 1*y 3*z 3 + σ*w 1*x 2*y 0*z 3 - σ*w 1*x 2*y 1*z 2 + σ*w 1*x 3*y 0*z 2 + σ*w 1*x 3*y 1*z 3 + σ*w 2*x 0*y 2*z 0 + σ*w 2*x 0*y 3*z 1 - σ*w 2*x 1*y 2*z 1 + σ*w 2*x 1*y 3*z 0 - σ*w 2*x 2*y 0*z 0 + σ*w 2*x 2*y 1*z 1 - σ*w 2*x 3*y 0*z 1 - σ*w 2*x 3*y 1*z 0 + σ*w 3*x 0*y 2*z 1 - σ*w 3*x 0*y 3*z 0 + σ*w 3*x 1*y 2*z 0 + σ*w 3*x 1*y 3*z 1 - σ*w 3*x 2*y 0*z 1 - σ*w 3*x 2*y 1*z 0 + σ*w 3*x 3*y 0*z 0 - σ*w 3*x 3*y 1*z 1) * h
