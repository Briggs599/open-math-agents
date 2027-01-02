import OMAReductions.R_oeis_a088995_R1_H1_R1

/-!
Take `j = log₁₀ q + 1`, the number of decimal digits of `q`: then `10 ^ (j - 1) ≤ q < 10 ^ j`,
and `q ≤ 2·10^(2n) < 10^(2n+1)` gives `log₁₀ q ≤ 2n`.
-/

theorem OMA.solution : OMA.R_oeis_a088995_R1_H1_R1.H2 := by
  intro n q hq hle
  refine ⟨Nat.log 10 q + 1, ?_, Nat.lt_pow_succ_log_self (by norm_num) q, ?_⟩
  · have hlt : q < 10 ^ (2 * n + 1) := by
      rw [pow_succ]
      have : 0 < 10 ^ (2 * n) := by positivity
      omega
    have := Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  · rw [pow_succ]
    have := Nat.pow_log_le_self 10 (show q ≠ 0 by omega)
    rw [mul_comm]
    exact Nat.mul_le_mul_left 10 this
