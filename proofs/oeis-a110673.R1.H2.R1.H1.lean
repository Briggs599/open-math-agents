import OMAReductions.R_oeis_a110673_R1_H2_R1
import Mathlib

-- Step oeis-a110673.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a110673.R1.H2.R1
-- The only case is n = 503, and 503 = 2 * 251 + 1 is odd.

theorem OMA.solution : OMA.R_oeis_a110673_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a110673_R1_H2_R1.H1
  intro n _ _ h
  subst h
  exact ⟨251, by norm_num⟩
