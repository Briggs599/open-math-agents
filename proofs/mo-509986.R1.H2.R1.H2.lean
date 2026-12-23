import OMAReductions.R_mo_509986_R1_H2_R1
import Mathlib

namespace WiefGrowth

lemma two_pow_gt (n : ℕ) : n < 2 ^ n := by
  first
    | exact Nat.lt_two_pow_self
    | exact Nat.lt_two_pow n
    | exact Nat.lt_pow_self (by norm_num) n
    | exact Nat.lt_pow_self (by norm_num)

lemma core (C L : ℕ) (hL : 2 * C + 10 ≤ L) : 2 * C * (L + 1) ^ 2 ≤ 2 ^ L := by
  set j := L / 4 with hj
  have h1 : j + 1 ≤ 2 ^ j := two_pow_gt j
  have h2 : L + 1 ≤ 2 ^ (j + 2) := by
    have h0 : L + 1 ≤ 4 * (j + 1) := by omega
    calc L + 1 ≤ 4 * (j + 1) := h0
      _ ≤ 4 * 2 ^ j := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (j + 2) := by ring
  have h3 : 2 * C ≤ 2 ^ (C + 1) := by
    have h0 := two_pow_gt C
    calc 2 * C ≤ 2 * 2 ^ C := Nat.mul_le_mul_left 2 h0.le
      _ = 2 ^ (C + 1) := by ring
  have h4 : (L + 1) ^ 2 ≤ 2 ^ (2 * j + 4) := by
    calc (L + 1) ^ 2 ≤ (2 ^ (j + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 2 ^ (2 * j + 4) := by ring
  have h5 : C + 1 + (2 * j + 4) ≤ L := by omega
  calc 2 * C * (L + 1) ^ 2 ≤ 2 ^ (C + 1) * 2 ^ (2 * j + 4) := Nat.mul_le_mul h3 h4
    _ = 2 ^ (C + 1 + (2 * j + 4)) := by rw [← pow_add]
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h5

end WiefGrowth

theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1.H2 := by
  unfold OMA.R_mo_509986_R1_H2_R1.H2
  intro C
  refine ⟨2 ^ (2 * C + 10), fun k hk => ?_⟩
  have hpos : 0 < 2 ^ (2 * C + 10) := by positivity
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le hpos hk)
  have hL : 2 * C + 10 ≤ Nat.log 2 k := by
    first
      | exact Nat.le_log_of_pow_le (by norm_num) hk
      | exact (Nat.pow_le_iff_le_log (by norm_num) hk0).mp hk
  calc 2 * C * (Nat.log 2 k + 1) ^ 2 ≤ 2 ^ Nat.log 2 k := WiefGrowth.core C _ hL
    _ ≤ k := Nat.pow_log_le_self 2 hk0
