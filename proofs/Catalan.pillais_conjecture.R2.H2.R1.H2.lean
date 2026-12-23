import OMAReductions.R_Catalan_pillais_conjecture_R2_H2_R1
import Mathlib

-- Step Catalan.pillais_conjecture.R2.H2.R1.H2: if p <= K (1 + log2 p) + d then p <= 16 (K + d + 1)^2.
-- Write s = K + d + 1 and L = log2 p. Since (1 + L)^2 <= 4 * 2^L <= 4 p, a p > 16 s^2 gives
-- (s (1 + L))^2 <= 4 s^2 p < p^2, so K (1 + L) + d < s (1 + L) < p, a contradiction.

namespace PillaiInvert

theorem sq_le_four_pow (L : ℕ) : (1 + L) ^ 2 ≤ 4 * 2 ^ L := by
  induction L with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> norm_num
    · have hsq : 2 * 2 ≤ n * n := Nat.mul_le_mul hn hn
      have h2 : (1 + (n + 1)) ^ 2 ≤ 2 * (1 + n) ^ 2 := by nlinarith
      calc (1 + (n + 1)) ^ 2 ≤ 2 * (1 + n) ^ 2 := h2
        _ ≤ 2 * (4 * 2 ^ n) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (n + 1) := by ring

end PillaiInvert

theorem OMA.solution : OMA.R_Catalan_pillais_conjecture_R2_H2_R1.H2 := by
  intro p K d h
  by_contra hc
  have hlt : 16 * (K + d + 1) ^ 2 < p := not_le.mp hc
  have hp : p ≠ 0 := by
    intro h0
    rw [h0] at hlt
    exact Nat.not_lt_zero _ hlt
  have h2L : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hp
  have hB : (1 + Nat.log 2 p) ^ 2 ≤ 4 * 2 ^ Nat.log 2 p := PillaiInvert.sq_le_four_pow _
  have hA : (1 + Nat.log 2 p) ^ 2 ≤ 4 * p := le_trans hB (Nat.mul_le_mul_left 4 h2L)
  set L := Nat.log 2 p with hL
  set s := K + d + 1 with hs
  have h1 : K * (1 + L) + d < s * (1 + L) := by
    have e : s * (1 + L) = K * (1 + L) + d * (1 + L) + (1 + L) := by rw [hs]; ring
    have hd : d ≤ d * (1 + L) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.le_add_right d (d * L)
    rw [e]
    first | omega | linarith
  have h4s : 4 * s ^ 2 < p := by first | omega | nlinarith [hlt, Nat.zero_le (s ^ 2)]
  have h3 : (s * (1 + L)) ^ 2 < p ^ 2 := by
    have e1 : (s * (1 + L)) ^ 2 = s ^ 2 * (1 + L) ^ 2 := by ring
    have e2 : s ^ 2 * (1 + L) ^ 2 ≤ s ^ 2 * (4 * p) := Nat.mul_le_mul_left _ hA
    have hp0 : 0 < p := Nat.pos_of_ne_zero hp
    have e3 : s ^ 2 * (4 * p) < p ^ 2 := by nlinarith
    rw [e1]
    exact lt_of_le_of_lt e2 e3
  have h4 : s * (1 + L) < p := by
    by_contra h5
    have h6 := Nat.pow_le_pow_left (Nat.le_of_not_lt h5) 2
    exact absurd h3 (not_lt.mpr h6)
  exact lt_irrefl p (lt_of_le_of_lt h (lt_trans h1 h4))
