import OMAReductions.R_mo_365570_R1
import Mathlib

/-!
# mo-365570, R1.H1: the cycle moving coordinate `j` down to `i`

Take `τ = Fin.cycleIcc i j`, the cycle `(i i+1 … j)`: it sends `k ↦ k + 1` on `[i, j)`, `j ↦ i`,
and fixes everything else.  A cycle of length `j - i + 1` has sign `(-1) ^ (j - i)`.
-/

namespace D28mo365570R1H1

theorem shift (l : ℕ) (i j : Fin l) (hij : i ≤ j) :
    ∃ τ : Equiv.Perm (Fin l),
      (∀ k, (τ k).val = if i ≤ k ∧ k < j then k.val + 1 else
        if k = j then i.val else k.val) ∧
      (Equiv.Perm.sign τ : Int) = (-1 : Int) ^ (j.val - i.val) := by
  haveI : NeZero l := ⟨by have := i.isLt; omega⟩
  refine ⟨Fin.cycleIcc i j, fun k => ?_, ?_⟩
  · by_cases hk1 : k < i
    · have hn : ¬ (i ≤ k ∧ k < j) := fun h => absurd h.1 (not_le.mpr hk1)
      have hkj : k ≠ j := by
        intro h
        rw [h] at hk1
        exact absurd hij (not_le.mpr hk1)
      rw [if_neg hn, if_neg hkj, Fin.cycleIcc_of_lt hk1]
    · have hik : i ≤ k := not_lt.mp hk1
      by_cases hk2 : k < j
      · rw [if_pos ⟨hik, hk2⟩, Fin.cycleIcc_of_ge_of_lt hik hk2]
        have h1 := Fin.lt_def.mp hk2
        have h2 := j.isLt
        exact Fin.val_add_one_of_lt' (by omega)
      · by_cases hk3 : k = j
        · rw [if_neg (fun h : i ≤ k ∧ k < j => hk2 h.2), if_pos hk3, hk3, Fin.cycleIcc_of_last hij]
        · have hjk : j < k := lt_of_le_of_ne (not_lt.mp hk2) (Ne.symm hk3)
          rw [if_neg (fun h : i ≤ k ∧ k < j => hk2 h.2), if_neg hk3, Fin.cycleIcc_of_gt hjk]
  · rw [Fin.sign_cycleIcc_of_le hij]
    simp [Fin.sub_val_of_le hij]

end D28mo365570R1H1

theorem OMA.solution : OMA.R_mo_365570_R1.H1 := by
  intro l i j hij
  exact D28mo365570R1H1.shift l i j hij
