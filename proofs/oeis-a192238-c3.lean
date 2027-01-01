import OMAStatements.S_oeis_a192238_c3
import Mathlib

/-!
Own proof (PRE33).
Write `(u, v) = reducedProduct m`. Unfolding two steps gives
`a m = u`, `a (m + 1) = m u + v` and `a (m + 2) = (m + 1) (m u + v) + (u + (m + 1) v)`,
and the recurrence at `n = m + 2` is then a polynomial identity in `m`, `u`, `v`.
-/

namespace PRE33Z192238

theorem mainProof : ∀ n : ℕ, 2 ≤ n →
    OMA.S_oeis_a192238_c3.a n - 2 * ((n : ℤ) - 1) * OMA.S_oeis_a192238_c3.a (n - 1) +
      ((n : ℤ) ^ 2 - 3 * (n : ℤ) + 1) * OMA.S_oeis_a192238_c3.a (n - 2) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2]
  have h1 : OMA.S_oeis_a192238_c3.reducedProduct (m + 1) =
      OMA.S_oeis_a192238_c3.step (m : ℤ) (OMA.S_oeis_a192238_c3.reducedProduct m) := by
    first
      | rfl
      | simp [OMA.S_oeis_a192238_c3.reducedProduct]
  have h2 : OMA.S_oeis_a192238_c3.reducedProduct (m + 2) =
      OMA.S_oeis_a192238_c3.step ((m + 1 : ℕ) : ℤ)
        (OMA.S_oeis_a192238_c3.reducedProduct (m + 1)) := by
    first
      | rfl
      | simp [OMA.S_oeis_a192238_c3.reducedProduct]
  rcases hr : OMA.S_oeis_a192238_c3.reducedProduct m with ⟨u, v⟩
  have E0 : OMA.S_oeis_a192238_c3.a m = u := by
    simp only [OMA.S_oeis_a192238_c3.a, hr]
  have E1 : OMA.S_oeis_a192238_c3.a (m + 1) = (m : ℤ) * u + v := by
    simp only [OMA.S_oeis_a192238_c3.a, h1, hr, OMA.S_oeis_a192238_c3.step]
  have E2 : OMA.S_oeis_a192238_c3.a (m + 2) =
      ((m : ℤ) + 1) * ((m : ℤ) * u + v) + (u + ((m : ℤ) + 1) * v) := by
    simp only [OMA.S_oeis_a192238_c3.a, h2, h1, hr, OMA.S_oeis_a192238_c3.step] <;>
      (try push_cast) <;> ring
  rw [E2, E1, E0]
  push_cast
  ring

end PRE33Z192238

theorem OMA.solution : type_of% @OMA.S_oeis_a192238_c3.main := PRE33Z192238.mainProof
