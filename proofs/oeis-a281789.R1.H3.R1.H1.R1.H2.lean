import OMAReductions.R_oeis_a281789_R1_H3_R1_H1_R1

/-!
Write `F = d^3 + 3dm^2 - 1` and `Q = m^2 (m^2 + 3d^2)^2`. As polynomials,
`(d^3 - 1)(8d^3 + 1)^2 = (81dm^2 - 27) Q + K F` with an explicit integer polynomial `K`.
The hypotheses give `F = 3nh^2` and `Q = h^2 (3n^2 + h^2)^2`, so `h^2` divides the left side.
-/

theorem OMA.solution : OMA.R_oeis_a281789_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a281789_R1_H3_R1_H1_R1.H2
  intro n h d m hd e1 e2
  have h1 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ (by omega)
  have e1' : (d : ℤ) * (3 * (m : ℤ) ^ 2 + (d : ℤ) ^ 2) = 3 * (n : ℤ) * (h : ℤ) ^ 2 + 1 := by
    exact_mod_cast e1
  have e2' : (m : ℤ) * ((m : ℤ) ^ 2 + 3 * (d : ℤ) ^ 2) = (h : ℤ) * (3 * (n : ℤ) ^ 2 + (h : ℤ) ^ 2) := by
    exact_mod_cast e2
  rw [← Int.natCast_dvd_natCast]
  push_cast [Nat.cast_sub h1]
  refine ⟨(81 * (d : ℤ) * (m : ℤ) ^ 2 - 27) * (3 * (n : ℤ) ^ 2 + (h : ℤ) ^ 2) ^ 2 +
      3 * (n : ℤ) * (64 * (d : ℤ) ^ 6 - 192 * (d : ℤ) ^ 4 * (m : ℤ) ^ 2 + 16 * (d : ℤ) ^ 3 -
        153 * (d : ℤ) ^ 2 * (m : ℤ) ^ 4 + 3 * (d : ℤ) * (m : ℤ) ^ 2 - 27 * (m : ℤ) ^ 6 + 1), ?_⟩
  linear_combination
    (64 * (d : ℤ) ^ 6 - 192 * (d : ℤ) ^ 4 * (m : ℤ) ^ 2 + 16 * (d : ℤ) ^ 3 -
        153 * (d : ℤ) ^ 2 * (m : ℤ) ^ 4 + 3 * (d : ℤ) * (m : ℤ) ^ 2 - 27 * (m : ℤ) ^ 6 + 1) * e1' +
    (81 * (d : ℤ) * (m : ℤ) ^ 2 - 27) *
      ((m : ℤ) * ((m : ℤ) ^ 2 + 3 * (d : ℤ) ^ 2) + (h : ℤ) * (3 * (n : ℤ) ^ 2 + (h : ℤ) ^ 2)) * e2'
