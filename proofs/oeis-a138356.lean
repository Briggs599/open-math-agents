import OMAStatements.S_oeis_a138356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a138356.main := by
  have hc : ∀ i, OMA.S_oeis_a138356.c i =
      if i % 2 = 0 then ((Nat.centralBinom (i / 2) / (i / 2 + 1) : ℕ) : ℤ) else 0 := by
    intro i
    simp only [OMA.S_oeis_a138356.c, catalan_eq_centralBinom_div]
  simp only [hc]
  decide +kernel
