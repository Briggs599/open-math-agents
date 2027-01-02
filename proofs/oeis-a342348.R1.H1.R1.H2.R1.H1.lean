import OMAReductions.R_oeis_a342348_R1_H1_R1_H2_R1

/-!
Finite range. For each even `m` with `11000 < m ≤ 22000` some base `b ∈ [5, 10]` and some
`k < 8` give a digit `(m / b^k) % b > 3`. `chk` searches for such a pair and `loop` runs it over
the range in 11 blocks of 1000, checked by `decide +kernel`.
-/

namespace A342348Step

def chk (m : ℕ) : Bool :=
  (List.range 6).any fun i => (List.range 8).any fun k => decide (3 < (m / (i + 5) ^ k) % (i + 5))

def loop : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => (n % 2 == 1 || chk n) && loop c (n + 1)

theorem loop_spec : ∀ c n : ℕ, loop c n = true →
    ∀ m : ℕ, n ≤ m → m < n + c → m % 2 = 0 → chk m = true := by
  intro c
  induction c with
  | zero => intro n _ m h1 h2 _; omega
  | succ c ih =>
    intro n h m h1 h2 h3
    simp only [loop, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rcases h.1 with h' | h'
      · omega
      · exact h'
    · exact ih (n + 1) h.2 m hlt (by omega) h3

theorem chk_sound (m : ℕ) (h : chk m = true) :
    ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (m / b ^ k) % b ≤ 3 := by
  intro hall
  simp only [chk, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨i, hi, k, _, hk⟩ := h
  exact Nat.not_le.mpr hk (hall (i + 5) (by omega) (by omega) k)

theorem blocks : ∀ j < 11, loop 1000 (11001 + 1000 * j) = true := by
  decide +kernel

end A342348Step

theorem OMA.solution : OMA.R_oeis_a342348_R1_H1_R1_H2_R1.H1 := by
  intro m h1 h2 h3
  apply A342348Step.chk_sound
  have hj : (m - 11001) / 1000 < 11 := by omega
  exact A342348Step.loop_spec 1000 (11001 + 1000 * ((m - 11001) / 1000))
    (A342348Step.blocks _ hj) m (by omega) (by omega) h3
