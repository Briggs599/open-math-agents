import OMAStatements.S_arxiv_2207_07559
import Mathlib

theorem OMA.solution.{u_1, u_2} : type_of% @OMA.S_arxiv_2207_07559.main.{u_1, u_2} := by
  intro V N _ _ _ _ s hs x y z w
  simp only [OMA.S_arxiv_2207_07559.symmetrization, OMA.S_arxiv_2207_07559.gaussCurvature,
    OMA.S_arxiv_2207_07559.extrinsic]
  have h1 : inner ℝ (s x w) (s z y) = inner ℝ (s y z) (s x w) := by
    rw [hs z y, real_inner_comm]
  have h2 : inner ℝ (s x y) (s w z) = inner ℝ (s x y) (s z w) := by
    rw [hs w z]
  have h3 : inner ℝ (s x z) (s w y) = inner ℝ (s z x) (s y w) := by
    rw [hs x z, hs w y]
  rw [h1, h2, h3]
  ring
