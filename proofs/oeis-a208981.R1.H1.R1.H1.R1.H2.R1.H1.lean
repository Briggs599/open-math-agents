import OMAReductions.R_oeis_a208981_R1_H1_R1_H1_R1_H2_R1

/-!
Every `n` with `300 < n ≤ 600` and `n % 16 = 7` reaches `1` under the 3x+1 map (checked by a
fuelled search, at most 300 steps, in the kernel). After that the orbit runs `1 → 4 → 2 → 1`,
so the iterate is `≤ 1` at every index `3 * j + t`, an infinite set.
-/

namespace A208981StepH1

open OMA.S_oeis_a208981

/-- `reach f n` : the orbit of `n` hits `1` within `f` steps. -/
def reach : ℕ → ℕ → Bool
  | 0, n => n == 1
  | f + 1, n => n == 1 || reach f (collatz n)

theorem reach_sound : ∀ f n : ℕ, reach f n = true → ∃ t : ℕ, collatz^[t] n = 1
  | 0, n, h => ⟨0, by simpa [reach] using h⟩
  | f + 1, n, h => by
      simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact ⟨0, h⟩
      · obtain ⟨t, ht⟩ := reach_sound f (collatz n) h
        exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

theorem cyc3 : collatz^[3] 1 = 1 := by decide +kernel

theorem cyc : ∀ j : ℕ, collatz^[3 * j] 1 = 1
  | 0 => rfl
  | j + 1 => by
      rw [show 3 * (j + 1) = 3 * j + 3 by ring, Function.iterate_add_apply, cyc3, cyc j]

theorem key : ∀ n < 601, 300 < n → n % 16 = 7 → reach 300 n = true := by
  decide +kernel

end A208981StepH1

theorem OMA.solution : OMA.R_oeis_a208981_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a208981_R1_H1_R1_H1_R1_H2_R1.H1
  intro n h1 h2 h3
  obtain ⟨t, ht⟩ := A208981StepH1.reach_sound 300 n (A208981StepH1.key n (by omega) h1 h3)
  refine ⟨1, Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 3 * j + t) ?_ ?_⟩
  · intro a b hab
    have hab' : 3 * a + t = 3 * b + t := hab
    omega
  · intro j
    show OMA.S_oeis_a208981.collatz^[3 * j + t] n ≤ 1
    refine le_of_eq ?_
    rw [Function.iterate_add_apply, ht, A208981StepH1.cyc j]
