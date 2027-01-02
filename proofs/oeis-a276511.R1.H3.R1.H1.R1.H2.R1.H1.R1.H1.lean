import OMAReductions.R_oeis_a276511_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Step H1 of reduction oeis-a276511.R1.H3.R1.H1.R1.H2.R1.H1.R1: if 2^c - 1 is prime then c is
prime, so primality of catalanMersenne (j+1) gives primality of catalanMersenne j; induct on j >= i.
-/

theorem OMA.solution : OMA.R_oeis_a276511_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact id
  | succ j _ ih =>
    intro hj
    apply ih
    have h2 : (2 ^ OMA.S_oeis_a276511.catalanMersenne j - 1).Prime := by
      rw [OMA.S_oeis_a276511.catalanMersenne.eq_2] at hj
      exact hj
    have h1 : OMA.S_oeis_a276511.catalanMersenne j ≠ 1 := by
      intro h
      rw [h] at h2
      norm_num at h2
    exact (Nat.prime_of_pow_sub_one_prime h1 h2).2
