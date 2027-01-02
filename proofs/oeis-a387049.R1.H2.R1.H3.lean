import OMAReductions.R_oeis_a387049_R1_H2_R1

/-!
Multiply by `5`: `5 (5n² + 4n + 4) = (5n + 2)² + 16`. So in `ZMod p` the element
`x = (5n + 2) / 4` (the prime `p > 2` does not divide `4`) satisfies `x² = -1`, hence
`p % 4 ≠ 3`, and `p` is odd.
-/

theorem OMA.solution : OMA.R_oeis_a387049_R1_H2_R1.H3 := by
  intro n p hp h2 hd
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have hle := Nat.le_of_dvd (by norm_num) h'
    interval_cases p
    · norm_num at h'
    · norm_num at hp
  haveI := Fact.mk hp
  have hz : ((5 * n ^ 2 + 4 * n + 4 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hsq : (5 * (n : ZMod p) + 2) ^ 2 = -(4 ^ 2) := by
    linear_combination 5 * hz
  have hx : ((5 * (n : ZMod p) + 2) * 4⁻¹) ^ 2 = -1 := by
    rw [mul_pow, hsq]
    calc -(4 : ZMod p) ^ 2 * (4⁻¹) ^ 2 = -((4 : ZMod p) * 4⁻¹) ^ 2 := by ring
      _ = -1 := by rw [mul_inv_cancel₀ h4]; ring
  have hs : IsSquare (-1 : ZMod p) := ⟨(5 * (n : ZMod p) + 2) * 4⁻¹, by rw [← hx]; ring⟩
  have h3 := ZMod.exists_sq_eq_neg_one_iff.mp hs
  rcases hp.eq_two_or_odd' with h | h
  · omega
  · obtain ⟨k, hk⟩ := h
    omega
