import OMAReductions.R_mo_468771_R1_H3_R1_H2_R1

/-!
On the range `300 < n ≤ 600` with `n % 36 = 35` the values are `n = 36k + 35`, `8 ≤ k ≤ 15`.
Each such `n` has a prime factor `p` with `p ∣ n` but `p ^ 2 ∤ n`
(323: 17, 359: prime, 395: 79, 431, 467, 503: prime, 539: 11, 575: 23), so `n` is not powerful.
-/

theorem OMA.solution : OMA.R_mo_468771_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_mo_468771_R1_H3_R1_H2_R1.H1
  rintro n h1 h2 h3 ⟨⟨-, hp⟩, -⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = 36 * k + 35 := ⟨n / 36, by omega⟩
  have hk1 : 8 ≤ k := by omega
  have hk2 : k ≤ 15 := by omega
  interval_cases k
  · exact absurd (hp 17 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hp 359 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hp 79 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hp 431 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hp 467 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hp 503 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hp 11 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hp 23 (by norm_num) (by norm_num)) (by norm_num)
