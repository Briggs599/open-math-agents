import OMAReductions.R_oeis_a046232_R1_H1_R1_H2_R1

/-!
By direct computation no `k` with `301 < k ≤ 602` and `k ≡ 1 (mod 4)` has a base-4 palindromic
cube, so the implication holds on this range. The base-4 digits are computed by the fuel-bounded
function `dg4`, which agrees with `Nat.digits 4` below `4 ^ fuel` (`dg4_eq`); `602 ^ 3 < 4 ^ 14`.
-/

namespace OMA.Step10A046232

/-- Base-4 digits, least significant first, with a fuel bound. -/
def dg4 (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | f + 1 => if n = 0 then [] else n % 4 :: dg4 (n / 4) f

theorem dg4_eq : ∀ f n : ℕ, n < 4 ^ f → dg4 n f = Nat.digits 4 n := by
  intro f
  induction f with
  | zero =>
    intro n h
    have h0 : n = 0 := by simpa using h
    subst h0
    simp [dg4]
  | succ f ih =>
    intro n h
    by_cases hn : n = 0
    · subst hn
      simp [dg4]
    · show (if n = 0 then [] else n % 4 :: dg4 (n / 4) f) = Nat.digits 4 n
      rw [if_neg hn, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn), ih]
      exact Nat.div_lt_of_lt_mul (by rw [pow_succ, mul_comm] at h; exact h)

end OMA.Step10A046232

open OMA.Step10A046232 in
theorem OMA.solution : OMA.R_oeis_a046232_R1_H1_R1_H2_R1.H1 := by
  have key : ∀ k < 603, 301 < k → k % 4 = 1 →
      (dg4 (k ^ 3) 14).reverse ≠ dg4 (k ^ 3) 14 := by
    decide +kernel
  unfold OMA.R_oeis_a046232_R1_H1_R1_H2_R1.H1
  intro k h1 h2 h3 hp
  exfalso
  have hb : k ^ 3 < 4 ^ 14 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left h2 3) (by norm_num)
  rw [← dg4_eq 14 _ hb] at hp
  exact key k (by omega) h1 h3 hp
