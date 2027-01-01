import OMAStatements.S_oeis_a052736_c2
import Mathlib

namespace REC3A052736

open OMA.S_oeis_a052736_c2 PowerSeries

noncomputable def S : PowerSeries ℚ := PowerSeries.mk (fun n => (largeSchroeder n : ℚ))

theorem s0 : largeSchroeder 0 = 1 := by first | rfl | simp [largeSchroeder]

theorem ssucc (n : ℕ) : largeSchroeder (n + 1) =
    largeSchroeder n + ∑ i : Fin (n + 1), largeSchroeder i * largeSchroeder (n - i) := by
  first | rfl | simp [largeSchroeder]

theorem conv (n : ℕ) :
    ((∑ i : Fin (n + 1), largeSchroeder i * largeSchroeder (n - i) : ℕ) : ℚ) =
      coeff n (S * S) := by
  rw [PowerSeries.coeff_mul]
  first
    | rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    | rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S * coeff j S)]
  simp only [S, PowerSeries.coeff_mk]
  push_cast
  first
    | (rw [Fin.sum_univ_eq_sum_range (fun i => (largeSchroeder i : ℚ) * (largeSchroeder (n - i) : ℚ))
        (n + 1)]; done)
    | (rw [Fin.sum_univ_eq_sum_range (fun i => (largeSchroeder i : ℚ) * (largeSchroeder (n - i) : ℚ))
        (n + 1)]; simp [Nat.succ_eq_add_one])
    | simp [Finset.sum_range, Nat.succ_eq_add_one]

theorem Seq : S = 1 + X * S + X * S ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [S, s0]
  · have h1 : coeff (n + 1) (1 : PowerSeries ℚ) = 0 := by simp [PowerSeries.coeff_one]
    rw [map_add, map_add, h1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, pow_two,
      ← conv n]
    simp only [S, PowerSeries.coeff_mk]
    rw [ssucc n, Nat.cast_add]
    ring

theorem sol : ∃ root : PowerSeries ℚ,
    constantCoeff root = 1 ∧ root ^ 2 = 1 - C 6 * X + X ^ 2 ∧
      ∀ n : ℕ, 2 ≤ n → coeff n (C 2 * X * royalSeries)
        = coeff n (1 - C 3 * X - root - X * (1 - X - root)) := by
  refine ⟨1 - X - 2 * X * S, ?_, ?_, ?_⟩
  · simp
  · have h := Seq
    try simp only [map_ofNat]
    linear_combination (-4 * X) * h
  · intro n hn
    have hid : C 2 * X * royalSeries =
        (1 - C 3 * X - (1 - X - 2 * X * S) - X * (1 - X - (1 - X - 2 * X * S))) + C 2 * X := by
      unfold royalSeries
      try simp only [map_ofNat]
      simp only [S]
      ring
    rw [hid, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (by omega), mul_zero,
      add_zero]

end REC3A052736

theorem OMA.solution : type_of% @OMA.S_oeis_a052736_c2.main := REC3A052736.sol
