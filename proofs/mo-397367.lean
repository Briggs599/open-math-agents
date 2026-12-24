import OMAStatements.S_mo_397367
import Mathlib

open OMA.S_mo_397367 in
theorem OMA.solution : type_of% @OMA.S_mo_397367.main := by
  have h1 : ∀ i j : I, N 0 i j = (if i = j then 1 else 0) ∧ dual (dual i) = i := by
    decide +kernel
  have h2 : ∀ i j k : I, N i j k = N j i k ∧ N i j k = N (dual i) k j ∧
      ((i = 1 ∧ j = 1 ∧ k = 1) ∧ N i j k = 2 ∨ ¬(i = 1 ∧ j = 1 ∧ k = 1) ∧ N i j k ≤ 1) := by
    decide +kernel
  have h3 : ∀ i j k l : I, paths i j k l = paths j k i l ∧ paths i j k l ≤ 8 := by
    decide +kernel
  have h4 : paths 1 1 1 1 = 8 := by decide +kernel
  have h5 : entries = 1218 := by decide +kernel
  refine ⟨h1, fun i j k => ?_, h3, h4, h5⟩
  obtain ⟨a, b, c⟩ := h2 i j k
  exact ⟨a, b, ite_prop_iff_or.mpr c⟩
