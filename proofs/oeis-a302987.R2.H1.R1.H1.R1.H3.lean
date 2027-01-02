import OMAReductions.R_oeis_a302987_R2_H1_R1_H1_R1
import Mathlib

/-!
Step H3 of reduction oeis-a302987.R2.H1.R1.H1.R1. Modulo d we have q = 1, so t = b e + 2 and
t (4 v e + 1) = 2; then (t - 2)(4 v t + b) = b (t r - 2) + 4 v t (t - b e - 2) = 0.
-/

theorem OMA.solution : OMA.R_oeis_a302987_R2_H1_R1_H1_R1.H3 := by
  intro t q r d e v b ht hq hqr hr he hd1 hd2
  rw [← CharP.cast_eq_zero_iff (ZMod d) d] at hd1 hd2 ⊢
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, sub_eq_zero] at hd1
  have h2 : 2 ≤ t * q * r :=
    calc 2 ≤ t * 1 * 1 := by omega
      _ ≤ t * q * r := Nat.mul_le_mul (Nat.mul_le_mul (le_refl t) (by omega)) (by omega)
  rw [Nat.cast_sub h2] at hd2
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ t)]
  have he' := congrArg (Nat.cast : ℕ → ZMod d) he
  have hr' := congrArg (Nat.cast : ℕ → ZMod d) hr
  push_cast at hd2 he' hr' ⊢
  rw [hd1, mul_one] at he'
  rw [hd1, mul_one, hr'] at hd2
  linear_combination (b : ZMod d) * hd2 + 4 * (v : ZMod d) * (t : ZMod d) * he'
