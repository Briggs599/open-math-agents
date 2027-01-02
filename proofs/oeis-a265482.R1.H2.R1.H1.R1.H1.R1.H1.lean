import OMAReductions.R_oeis_a265482_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Step H1 of reduction oeis-a265482.R1.H2.R1.H1.R1.H1.R1. With y^2 = y + 1 one has
y^(k+1) = fib(k+1) y + fib k for both roots x and 1 - x. Since x (1 - x) = -1, n is odd and
x^n = 1, we get (1 - x)^n = -1; comparing the (n+1)-st powers gives fib(n+1) (2x - 1) = 1, and
(2x - 1)^2 = 5 then yields 5 fib(n+1) + 1 = 2x.
-/

namespace RED1A265482

theorem pow_fib {R : Type*} [CommRing R] (y : R) (hy : y ^ 2 = y + 1) :
    ∀ k : ℕ, y ^ (k + 1) = (Nat.fib (k + 1) : R) * y + (Nat.fib k : R) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two (n := k)
    rw [pow_succ, ih, h2, Nat.cast_add]
    linear_combination (Nat.fib (k + 1) : R) * hy

end RED1A265482

theorem OMA.solution : OMA.R_oeis_a265482_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro p n x hx hodd hn
  have hx' : (1 - x) ^ 2 = (1 - x) + 1 := by linear_combination hx
  have hprod : x * (1 - x) = -1 := by linear_combination -hx
  have hneg : (1 - x) ^ n = -1 := by
    have h1 : (x * (1 - x)) ^ n = -1 := by
      rw [hprod]
      exact hodd.neg_one_pow
    rw [mul_pow, hn, one_mul] at h1
    exact h1
  have a1 := RED1A265482.pow_fib x hx n
  have a2 := RED1A265482.pow_fib (1 - x) hx' n
  rw [pow_succ, hn] at a1
  rw [pow_succ, hneg] at a2
  have hG : (Nat.fib (n + 1) : ZMod p) * (2 * x - 1) = 1 := by
    linear_combination a2 - a1
  linear_combination (2 * x - 1) * hG - 4 * (Nat.fib (n + 1) : ZMod p) * hx
