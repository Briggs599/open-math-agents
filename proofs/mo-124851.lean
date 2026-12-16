import OMAStatements.S_mo_124851
import Mathlib

namespace OMA.P_mo_124851

theorem sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

/-- The doubly exponential orbit of `2` under `X ^ 2`. -/
noncomputable def dblSeq (n : ℕ) : ℝ := 2 ^ (2 ^ n)

theorem dblSeq_rec (n : ℕ) : dblSeq (n + 1) = (Polynomial.X ^ 2 : Polynomial ℝ).eval (dblSeq n) := by
  rw [Polynomial.eval_pow, Polynomial.eval_X, dblSeq, dblSeq, ← pow_mul, ← pow_succ]

end OMA.P_mo_124851

open OMA.P_mo_124851 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124851.main) := by
  intro h
  obtain ⟨r, f, k, F, hr, hf⟩ := h (Polynomial.X ^ 2) dblSeq dblSeq_rec
  have hr2 : 0 < r / 2 := half_pos hr
  have hx : |r / 2| < r := by
    rw [abs_of_pos hr2]
    linarith
  have hsum := (hf (r / 2) hx).1
  have ht := hsum.summable.tendsto_atTop_zero
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr2 (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨n, hnN, hnm, hn4⟩ : ∃ n, N ≤ n ∧ m ≤ n ∧ 4 ≤ n :=
    ⟨max N (max m 4), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have h1 : dblSeq n * (r / 2) ^ n < 1 := hN n hnN
  have hmn : m * n ≤ 2 ^ n := le_trans (Nat.mul_le_mul hnm le_rfl) (sq_le_two_pow n hn4)
  have hpow : ((1 / 2 : ℝ) ^ m) ^ n ≤ (r / 2) ^ n :=
    pow_le_pow_left₀ (pow_nonneg (by norm_num) m) hm.le n
  have h2 : (2 : ℝ) ^ (m * n) ≤ 2 ^ (2 ^ n) := pow_le_pow_right₀ (by norm_num) hmn
  have h3 : (2 : ℝ) ^ (m * n) * ((1 / 2 : ℝ) ^ m) ^ n = 1 := by
    rw [← pow_mul, ← mul_pow]
    norm_num
  have h4 : 1 ≤ dblSeq n * (r / 2) ^ n := by
    rw [dblSeq]
    calc (1 : ℝ) = (2 : ℝ) ^ (m * n) * ((1 / 2 : ℝ) ^ m) ^ n := h3.symm
      _ ≤ 2 ^ (2 ^ n) * (r / 2) ^ n :=
        mul_le_mul h2 hpow (pow_nonneg (pow_nonneg (by norm_num) m) n)
          (pow_nonneg (by norm_num) _)
  linarith
