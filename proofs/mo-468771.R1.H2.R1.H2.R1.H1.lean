import OMAReductions.R_mo_468771_R1_H2_R1_H2_R1

/-!
The values `300 < n ≤ 600` with `n % 36 = 27` are `n = 36 * k + 27` for `8 ≤ k ≤ 15`,
namely 315, 351, 387, 423, 459, 495, 531, 567.  Each of them is divisible by a prime `p`
with `p ^ 2 ∤ n` (5, 13, 43, 47, 17, 5, 59, 7 respectively), so `n` itself is not powerful.
-/

theorem OMA.solution : OMA.R_mo_468771_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_mo_468771_R1_H2_R1_H2_R1.H1
  intro n h1 h2 h3 h
  obtain ⟨⟨_, hP⟩, _⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, n = 36 * k + 27 := ⟨n / 36, by omega⟩
  have hk1 : 8 ≤ k := by omega
  have hk2 : k ≤ 15 := by omega
  interval_cases k
  · exact absurd (hP 5 (by norm_num) (by decide)) (by decide)
  · exact absurd (hP 13 (by norm_num) (by decide)) (by decide)
  · exact absurd (hP 43 (by norm_num) (by decide)) (by decide)
  · exact absurd (hP 47 (by norm_num) (by decide)) (by decide)
  · exact absurd (hP 17 (by norm_num) (by decide)) (by decide)
  · exact absurd (hP 5 (by norm_num) (by decide)) (by decide)
  · exact absurd (hP 59 (by norm_num) (by decide)) (by decide)
  · exact absurd (hP 7 (by norm_num) (by decide)) (by decide)
