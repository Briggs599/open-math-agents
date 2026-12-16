import OMAStatements.S_mo_175940
import Mathlib

/-! Own disproof. Take `R = k` (a field, smooth over itself) and the finitely generated
torsion-free module `M = k × k`. Every ideal of `k` has `k`-dimension at most `1`, while `M` has
dimension `2`, so `M` is isomorphic to no ideal. A field in an arbitrary universe is obtained as
`ULift ℚ`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_175940.main) := by
  intro H
  haveI : Algebra.Smooth (ULift ℚ) (ULift ℚ) := {}
  obtain ⟨I, -, ⟨e⟩⟩ := (H (ULift ℚ) (ULift ℚ)).1 (ULift ℚ × ULift ℚ)
  have h1 := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h1
  have h2 := Submodule.finrank_le I
  rw [Module.finrank_self] at h2
  omega
