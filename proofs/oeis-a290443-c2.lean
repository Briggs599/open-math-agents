import OMAStatements.S_oeis_a290443_c2
import Mathlib

/-!
The terms are `a n = C n * M (n - 1)` with `C` the Catalan numbers and `M` the Motzkin numbers.
Catalan: `(n + 2) C (n + 1) = 2 (2n + 1) C n` (from the central binomial coefficients).
Motzkin: `(k + 4) M (k + 2) = (2k + 5) M (k + 1) + 3 (k + 1) M k` (the definition).
For `n = k + 3` the claimed relation is an explicit linear combination of these three facts;
`n = 2` is a direct check.
-/

namespace HB67A290443

open OMA.S_oeis_a290443_c2

theorem cat_rec (n m : ℕ) (hm : m = n + 1) :
    ((n : ℚ) + 2) * (catalan m : ℚ) = 2 * (2 * (n : ℚ) + 1) * (catalan n : ℚ) := by
  subst hm
  have key : (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
    have e1 : (n + 2) * catalan (n + 1) = (n + 1).centralBinom :=
      succ_mul_catalan_eq_centralBinom (n + 1)
    rw [e1, Nat.succ_mul_centralBinom_succ, ← succ_mul_catalan_eq_centralBinom n]
    ring
  have key2 : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) key
  have key3 : (((n + 2) * catalan (n + 1) : ℕ) : ℚ) = ((2 * (2 * n + 1) * catalan n : ℕ) : ℚ) := by
    rw [key2]
  push_cast at key3
  linarith [key3]

theorem m0 : motzkin 0 = 1 := rfl

theorem m1 : motzkin 1 = 1 := rfl

theorem mrec (k : ℕ) :
    motzkin (k + 2) = ((2 * (k : ℚ) + 5) * motzkin (k + 1) + 3 * ((k : ℚ) + 1) * motzkin k) /
      ((k : ℚ) + 4) := rfl

theorem main' : ∀ n : ℕ, 2 ≤ n →
    (n : ℚ)*((n : ℚ)+1)^2*a n - 2*(n : ℚ)*(2*(n : ℚ)-1)^2*a (n-1)
      - 12*((n : ℚ)-2)*(2*(n : ℚ)-1)*(2*(n : ℚ)-3)*a (n-2) = 0 := by
  intro n hn
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h
  · simp only [a]
    norm_num [catalan_two, catalan_one, catalan_zero, m0, m1]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have e1 : k + 3 - 1 = k + 2 := by omega
    have e2 : k + 3 - 2 = k + 1 := by omega
    have e3 : k + 2 - 1 = k + 1 := by omega
    have e4 : k + 1 - 1 = k := by omega
    simp only [a, e1, e2, e3, e4]
    have hC3 := cat_rec (k + 2) (k + 3) rfl
    have hC2 := cat_rec (k + 1) (k + 2) rfl
    push_cast at hC3 hC2
    have h3 : ((k : ℚ) + 4) * (catalan (k + 3) : ℚ) = 2 * (2 * (k : ℚ) + 5) * (catalan (k + 2) : ℚ) := by
      linarith [hC3]
    have h2 : ((k : ℚ) + 3) * (catalan (k + 2) : ℚ) = 2 * (2 * (k : ℚ) + 3) * (catalan (k + 1) : ℚ) := by
      linarith [hC2]
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have hk : ((k : ℚ) + 4) ≠ 0 := (by linarith : (0 : ℚ) < (k : ℚ) + 4).ne'
    have hM0 := mrec k
    rw [eq_div_iff hk] at hM0
    have hM : motzkin (k + 2) * ((k : ℚ) + 4) =
        (2 * (k : ℚ) + 5) * motzkin (k + 1) + 3 * ((k : ℚ) + 1) * motzkin k := hM0
    have p1 : ((k : ℚ) + 3) * ((k : ℚ) + 4) * motzkin (k + 2) *
        (((k : ℚ) + 4) * (catalan (k + 3) : ℚ)) =
        ((k : ℚ) + 3) * ((k : ℚ) + 4) * motzkin (k + 2) *
        (2 * (2 * (k : ℚ) + 5) * (catalan (k + 2) : ℚ)) := by
      rw [h3]
    have p2 : 2 * ((k : ℚ) + 3) * (2 * (k : ℚ) + 5) * (catalan (k + 2) : ℚ) *
        (motzkin (k + 2) * ((k : ℚ) + 4)) =
        2 * ((k : ℚ) + 3) * (2 * (k : ℚ) + 5) * (catalan (k + 2) : ℚ) *
        ((2 * (k : ℚ) + 5) * motzkin (k + 1) + 3 * ((k : ℚ) + 1) * motzkin k) := by
      rw [hM]
    have p3 : 6 * ((k : ℚ) + 1) * (2 * (k : ℚ) + 5) * motzkin k *
        (((k : ℚ) + 3) * (catalan (k + 2) : ℚ)) =
        6 * ((k : ℚ) + 1) * (2 * (k : ℚ) + 5) * motzkin k *
        (2 * (2 * (k : ℚ) + 3) * (catalan (k + 1) : ℚ)) := by
      rw [h2]
    push_cast
    linarith [p1, p2, p3]

end HB67A290443

theorem OMA.solution : type_of% @OMA.S_oeis_a290443_c2.main := by
  first
    | exact HB67A290443.main'
    | exact fun n hn => HB67A290443.main' n (by omega)
