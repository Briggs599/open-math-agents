import OMAStatements.S_oeis_a301674_c2
import Mathlib

/-!
Own proof (PRE29).
* `A076118 n` is the antidiagonal sum `Y n = ∑_{i + j = n} i (-1)^j C(i, j)`. With
  `F w n = ∑_{i + j = n} w i (-1)^j C(i, j)`, Pascal's rule gives
  `F w (n + 2) = F w' (n + 1) - F w' n` with `w' k = w (k + 1)`. So `W = F 1` satisfies
  `W (n + 2) = W (n + 1) - W n` and `Y (n + 2) = Y (n + 1) + W (n + 1) - Y n - W n`.
  Induction over blocks of six gives closed forms, linear in `j`, for `Y (6 j + r)`.
* The recurrence of `a` gives, by induction over blocks of six, `a (6 j + r)` linear in `j`
  for `2 ≤ r ≤ 8`.
* For `n = 6 j + r`, `2 ≤ r ≤ 7`, both sides of the identity are then the same linear
  function of `j`.
-/

namespace PRE29Z301674

open OMA.S_oeis_a301674_c2

def F (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, w p.1 * (-1 : ℤ) ^ p.2 * ((p.1.choose p.2 : ℕ) : ℤ)

def W (n : ℕ) : ℤ := F (fun _ => 1) n

def Y (n : ℕ) : ℤ := F (fun k => (k : ℤ)) n

theorem F_rec (w : ℕ → ℤ) (n : ℕ) :
    F w (n + 1 + 1) = F (fun k => w (k + 1)) (n + 1) - F (fun k => w (k + 1)) n := by
  have hA : F w (n + 1 + 1) = w (n + 1 + 1) + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      w (p.1 + 1) * (-1 : ℤ) ^ (p.2 + 1) * (((p.1 + 1).choose (p.2 + 1) : ℕ) : ℤ) := by
    unfold F
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp
  have hC : F (fun k => w (k + 1)) (n + 1) = w (n + 1 + 1) + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      w (p.1 + 1) * (-1 : ℤ) ^ (p.2 + 1) * ((p.1.choose (p.2 + 1) : ℕ) : ℤ) := by
    unfold F
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp
  have hD : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      w (p.1 + 1) * (-1 : ℤ) ^ (p.2 + 1) * (((p.1 + 1).choose (p.2 + 1) : ℕ) : ℤ)) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        w (p.1 + 1) * (-1 : ℤ) ^ (p.2 + 1) * ((p.1.choose (p.2 + 1) : ℕ) : ℤ)) -
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, w (p.1 + 1) * (-1 : ℤ) ^ p.2 * ((p.1.choose p.2 : ℕ) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  have hB : F (fun k => w (k + 1)) n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, w (p.1 + 1) * (-1 : ℤ) ^ p.2 * ((p.1.choose p.2 : ℕ) : ℤ) := rfl
  rw [hA, hC, hB, hD]
  ring

theorem W_rec (n : ℕ) : W (n + 1 + 1) = W (n + 1) - W n := F_rec (fun _ => 1) n

theorem F_add (m : ℕ) :
    F (fun k => ((k + 1 : ℕ) : ℤ)) m = F (fun k => (k : ℤ)) m + F (fun _ => 1) m := by
  unfold F
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  push_cast
  ring

theorem Y_rec (n : ℕ) : Y (n + 1 + 1) = Y (n + 1) + W (n + 1) - Y n - W n := by
  have h : F (fun k => (k : ℤ)) (n + 1 + 1) =
      F (fun k => ((k + 1 : ℕ) : ℤ)) (n + 1) - F (fun k => ((k + 1 : ℕ) : ℤ)) n :=
    F_rec (fun k => (k : ℤ)) n
  unfold Y W
  rw [h, F_add, F_add]
  ring

theorem Y_eq (n : ℕ) : A076118 n = Y n := by
  unfold A076118 Y F
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (i : ℤ) * (-1 : ℤ) ^ j * ((i.choose j : ℕ) : ℤ)) n).symm

theorem WY (j : ℕ) :
    W (6 * j) = 1 ∧ W (6 * j + 1) = 1 ∧ Y (6 * j) = 2 * (j : ℤ) ∧ Y (6 * j + 1) = 4 * (j : ℤ) + 1 := by
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · first
      | decide
      | rfl
      | simp [W, F]
    · first
      | decide
      | rfl
      | simp [W, F, Finset.Nat.antidiagonal_succ]
    · first
      | decide
      | rfl
      | simp [Y, F]
    · first
      | decide
      | rfl
      | simp [Y, F, Finset.Nat.antidiagonal_succ]
  | succ j ih =>
    obtain ⟨h0, h1, g0, g1⟩ := ih
    have w2 : W (6 * j + 2) = W (6 * j + 1) - W (6 * j) := W_rec (6 * j)
    have w3 : W (6 * j + 3) = W (6 * j + 2) - W (6 * j + 1) := W_rec (6 * j + 1)
    have w4 : W (6 * j + 4) = W (6 * j + 3) - W (6 * j + 2) := W_rec (6 * j + 2)
    have w5 : W (6 * j + 5) = W (6 * j + 4) - W (6 * j + 3) := W_rec (6 * j + 3)
    have w6 : W (6 * j + 6) = W (6 * j + 5) - W (6 * j + 4) := W_rec (6 * j + 4)
    have w7 : W (6 * j + 7) = W (6 * j + 6) - W (6 * j + 5) := W_rec (6 * j + 5)
    have y2 : Y (6 * j + 2) = Y (6 * j + 1) + W (6 * j + 1) - Y (6 * j) - W (6 * j) :=
      Y_rec (6 * j)
    have y3 : Y (6 * j + 3) = Y (6 * j + 2) + W (6 * j + 2) - Y (6 * j + 1) - W (6 * j + 1) :=
      Y_rec (6 * j + 1)
    have y4 : Y (6 * j + 4) = Y (6 * j + 3) + W (6 * j + 3) - Y (6 * j + 2) - W (6 * j + 2) :=
      Y_rec (6 * j + 2)
    have y5 : Y (6 * j + 5) = Y (6 * j + 4) + W (6 * j + 4) - Y (6 * j + 3) - W (6 * j + 3) :=
      Y_rec (6 * j + 3)
    have y6 : Y (6 * j + 6) = Y (6 * j + 5) + W (6 * j + 5) - Y (6 * j + 4) - W (6 * j + 4) :=
      Y_rec (6 * j + 4)
    have y7 : Y (6 * j + 7) = Y (6 * j + 6) + W (6 * j + 6) - Y (6 * j + 5) - W (6 * j + 5) :=
      Y_rec (6 * j + 5)
    rw [show 6 * (j + 1) + 1 = 6 * j + 7 by ring, show 6 * (j + 1) = 6 * j + 6 by ring]
    push_cast
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Yall (j : ℕ) :
    Y (6 * j) = 2 * (j : ℤ) ∧ Y (6 * j + 1) = 4 * (j : ℤ) + 1 ∧ Y (6 * j + 2) = 2 * (j : ℤ) + 1 ∧
      Y (6 * j + 3) = -(2 * (j : ℤ) + 1) ∧ Y (6 * j + 4) = -(4 * (j : ℤ) + 3) ∧
      Y (6 * j + 5) = -(2 * (j : ℤ) + 2) := by
  obtain ⟨h0, h1, g0, g1⟩ := WY j
  have w2 : W (6 * j + 2) = W (6 * j + 1) - W (6 * j) := W_rec (6 * j)
  have w3 : W (6 * j + 3) = W (6 * j + 2) - W (6 * j + 1) := W_rec (6 * j + 1)
  have w4 : W (6 * j + 4) = W (6 * j + 3) - W (6 * j + 2) := W_rec (6 * j + 2)
  have y2 : Y (6 * j + 2) = Y (6 * j + 1) + W (6 * j + 1) - Y (6 * j) - W (6 * j) :=
    Y_rec (6 * j)
  have y3 : Y (6 * j + 3) = Y (6 * j + 2) + W (6 * j + 2) - Y (6 * j + 1) - W (6 * j + 1) :=
    Y_rec (6 * j + 1)
  have y4 : Y (6 * j + 4) = Y (6 * j + 3) + W (6 * j + 3) - Y (6 * j + 2) - W (6 * j + 2) :=
    Y_rec (6 * j + 2)
  have y5 : Y (6 * j + 5) = Y (6 * j + 4) + W (6 * j + 4) - Y (6 * j + 3) - W (6 * j + 3) :=
    Y_rec (6 * j + 3)
  refine ⟨g0, g1, by linarith, by linarith, by linarith, by linarith⟩

theorem a_rec (n : ℕ) :
    a (n + 9) = -a (n + 8) + 2 * a (n + 6) + 2 * a (n + 5) - a (n + 3) - a (n + 2) := by
  first
  | rfl
  | rw [a]
  | simp only [a]

theorem ablk (j : ℕ) :
    a (6 * j + 2) = 8 + 28 * (j : ℤ) ∧ a (6 * j + 3) = 14 + 24 * (j : ℤ) ∧
      a (6 * j + 4) = 16 + 28 * (j : ℤ) ∧ a (6 * j + 5) = 26 + 28 * (j : ℤ) ∧
      a (6 * j + 6) = 22 + 24 * (j : ℤ) ∧ a (6 * j + 7) = 34 + 28 * (j : ℤ) ∧
      a (6 * j + 8) = 36 + 28 * (j : ℤ) := by
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | decide
    | rfl
    | norm_num [a]
  | succ j ih =>
    obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := ih
    have e9 : a (6 * j + 9) =
        -a (6 * j + 8) + 2 * a (6 * j + 6) + 2 * a (6 * j + 5) - a (6 * j + 3) - a (6 * j + 2) :=
      a_rec (6 * j)
    have e10 : a (6 * j + 10) =
        -a (6 * j + 9) + 2 * a (6 * j + 7) + 2 * a (6 * j + 6) - a (6 * j + 4) - a (6 * j + 3) :=
      a_rec (6 * j + 1)
    have e11 : a (6 * j + 11) =
        -a (6 * j + 10) + 2 * a (6 * j + 8) + 2 * a (6 * j + 7) - a (6 * j + 5) - a (6 * j + 4) :=
      a_rec (6 * j + 2)
    have e12 : a (6 * j + 12) =
        -a (6 * j + 11) + 2 * a (6 * j + 9) + 2 * a (6 * j + 8) - a (6 * j + 6) - a (6 * j + 5) :=
      a_rec (6 * j + 3)
    have e13 : a (6 * j + 13) =
        -a (6 * j + 12) + 2 * a (6 * j + 10) + 2 * a (6 * j + 9) - a (6 * j + 7) - a (6 * j + 6) :=
      a_rec (6 * j + 4)
    have e14 : a (6 * j + 14) =
        -a (6 * j + 13) + 2 * a (6 * j + 11) + 2 * a (6 * j + 10) - a (6 * j + 8) - a (6 * j + 7) :=
      a_rec (6 * j + 5)
    rw [show 6 * (j + 1) + 2 = 6 * j + 8 by ring, show 6 * (j + 1) + 3 = 6 * j + 9 by ring,
      show 6 * (j + 1) + 4 = 6 * j + 10 by ring, show 6 * (j + 1) + 5 = 6 * j + 11 by ring,
      show 6 * (j + 1) + 6 = 6 * j + 12 by ring, show 6 * (j + 1) + 7 = 6 * j + 13 by ring,
      show 6 * (j + 1) + 8 = 6 * j + 14 by ring]
    push_cast
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩

theorem mainProof : ∀ n : ℕ, 2 ≤ n →
    9 * a n = 40 * (n : ℤ) - 18 * (-1) ^ n - 6 * (-1) ^ n * A076118 (n + 1) + 6 * A049347 n -
      4 * A049347 (n - 1) := by
  intro n hn
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n = 6 * j + 2 ∨ n = 6 * j + 3 ∨ n = 6 * j + 4 ∨ n = 6 * j + 5 ∨
      n = 6 * j + 6 ∨ n = 6 * j + 7 := ⟨(n - 2) / 6, by omega⟩
  obtain ⟨a2, a3, a4, a5, a6, a7, -⟩ := ablk j
  obtain ⟨y0, y1, y2, y3, y4, y5⟩ := Yall j
  obtain ⟨z0, z1, z2, -, -, -⟩ := Yall (j + 1)
  rw [Y_eq]
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · have e : Y (6 * j + 2 + 1) = -(2 * (j : ℤ) + 1) := by
      rw [show 6 * j + 2 + 1 = 6 * j + 3 by ring]; exact y3
    have p : (-1 : ℤ) ^ (6 * j + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
    have q1 : A049347 (6 * j + 2) = 0 := by unfold A049347; split_ifs <;> omega
    have q2 : A049347 (6 * j + 2 - 1) = -1 := by unfold A049347; split_ifs <;> omega
    rw [a2, e, p, q1, q2]; push_cast; ring
  · have e : Y (6 * j + 3 + 1) = -(4 * (j : ℤ) + 3) := by
      rw [show 6 * j + 3 + 1 = 6 * j + 4 by ring]; exact y4
    have p : (-1 : ℤ) ^ (6 * j + 3) = -1 := by rw [pow_add, pow_mul]; norm_num
    have q1 : A049347 (6 * j + 3) = 1 := by unfold A049347; split_ifs <;> omega
    have q2 : A049347 (6 * j + 3 - 1) = 0 := by unfold A049347; split_ifs <;> omega
    rw [a3, e, p, q1, q2]; push_cast; ring
  · have e : Y (6 * j + 4 + 1) = -(2 * (j : ℤ) + 2) := by
      rw [show 6 * j + 4 + 1 = 6 * j + 5 by ring]; exact y5
    have p : (-1 : ℤ) ^ (6 * j + 4) = 1 := by rw [pow_add, pow_mul]; norm_num
    have q1 : A049347 (6 * j + 4) = -1 := by unfold A049347; split_ifs <;> omega
    have q2 : A049347 (6 * j + 4 - 1) = 1 := by unfold A049347; split_ifs <;> omega
    rw [a4, e, p, q1, q2]; push_cast; ring
  · have e : Y (6 * j + 5 + 1) = 2 * ((j + 1 : ℕ) : ℤ) := by
      rw [show 6 * j + 5 + 1 = 6 * (j + 1) by ring]; exact z0
    have p : (-1 : ℤ) ^ (6 * j + 5) = -1 := by rw [pow_add, pow_mul]; norm_num
    have q1 : A049347 (6 * j + 5) = 0 := by unfold A049347; split_ifs <;> omega
    have q2 : A049347 (6 * j + 5 - 1) = -1 := by unfold A049347; split_ifs <;> omega
    rw [a5, e, p, q1, q2]; push_cast; ring
  · have e : Y (6 * j + 6 + 1) = 4 * ((j + 1 : ℕ) : ℤ) + 1 := by
      rw [show 6 * j + 6 + 1 = 6 * (j + 1) + 1 by ring]; exact z1
    have p : (-1 : ℤ) ^ (6 * j + 6) = 1 := by rw [pow_add, pow_mul]; norm_num
    have q1 : A049347 (6 * j + 6) = 1 := by unfold A049347; split_ifs <;> omega
    have q2 : A049347 (6 * j + 6 - 1) = 0 := by unfold A049347; split_ifs <;> omega
    rw [a6, e, p, q1, q2]; push_cast; ring
  · have e : Y (6 * j + 7 + 1) = 2 * ((j + 1 : ℕ) : ℤ) + 1 := by
      rw [show 6 * j + 7 + 1 = 6 * (j + 1) + 2 by ring]; exact z2
    have p : (-1 : ℤ) ^ (6 * j + 7) = -1 := by rw [pow_add, pow_mul]; norm_num
    have q1 : A049347 (6 * j + 7) = -1 := by unfold A049347; split_ifs <;> omega
    have q2 : A049347 (6 * j + 7 - 1) = 1 := by unfold A049347; split_ifs <;> omega
    rw [a7, e, p, q1, q2]; push_cast; ring

end PRE29Z301674

theorem OMA.solution : type_of% @OMA.S_oeis_a301674_c2.main := PRE29Z301674.mainProof
