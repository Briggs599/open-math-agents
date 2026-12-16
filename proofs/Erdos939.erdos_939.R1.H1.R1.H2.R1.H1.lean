import OMAReductions.R_Erdos939_erdos_939_R1_H1_R1_H2_R1
import Mathlib

/-! Write `m = c^4 * k`; then `m / c^4 = k`, `k > 0` since `m > 0`, and `c^4 * k ∣ c^4 * c^3`
cancels to `k ∣ c^3`. -/

theorem OMA.solution : OMA.R_Erdos939_erdos_939_R1_H1_R1_H2_R1.H1 := by
  intro c m hc hm hdiv hdvd
  obtain ⟨k, rfl⟩ := hdiv
  have hc4 : 0 < c ^ 4 := pow_pos hc 4
  rw [Nat.mul_div_cancel_left k hc4]
  refine ⟨?_, ?_, rfl⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, Nat.mul_zero] at hm
      exact absurd hm (lt_irrefl 0)
    · exact hk
  · have h7 : c ^ 7 = c ^ 4 * c ^ 3 := by ring
    rw [h7] at hdvd
    exact (Nat.mul_dvd_mul_iff_left hc4).1 hdvd
