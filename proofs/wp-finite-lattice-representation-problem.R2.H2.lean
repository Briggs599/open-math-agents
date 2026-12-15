import OMAReductions.R_wp_finite_lattice_representation_problem_R2
import Mathlib

/-! The left-coset space `G ⧸ H` with the base point `1 • H` is a finite transitive `G`-set
whose point stabilizer is `H`. -/

theorem OMA.solution : OMA.R_wp_finite_lattice_representation_problem_R2.H2 := by
  intro G _ _ H
  refine ⟨G ⧸ H, inferInstance, inferInstance, ((1 : G) : G ⧸ H), ?_, ?_⟩
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨g, by simp⟩
  · exact MulAction.stabilizer_quotient H
