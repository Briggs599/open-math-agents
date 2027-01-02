import OMAReductions.R_mo_468771_R1_H1_R1_H2_R1

/-!
On `300 < n ≤ 600` with `n ≡ 7 (mod 36)` the candidates are 331, 367, 403, 439, 475, 511, 547,
583. For each one of `n, n + 1` has a prime factor appearing to the first power only:
332 = 4·83, 368 = 16·23, 404 = 4·101, 440 = 8·5·11, 476 = 4·7·17, 511 = 7·73, 548 = 4·137,
584 = 8·73.
-/

open OMA.S_mo_468771 in
theorem OMA.solution : OMA.R_mo_468771_R1_H1_R1_H2_R1.H1 := by
  have np : ∀ m p : ℕ, p.Prime → p ∣ m → ¬ p ^ 2 ∣ m → ¬ Powerful m :=
    fun m p hp hd hn h => hn (h.2 p hp hd)
  unfold OMA.R_mo_468771_R1_H1_R1_H2_R1.H1
  intro n h1 h2 h3 h
  have hn : n = 331 ∨ n = 367 ∨ n = 403 ∨ n = 439 ∨ n = 475 ∨ n = 511 ∨ n = 547 ∨ n = 583 := by
    omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact np 332 83 (by norm_num) (by norm_num) (by norm_num) h.2.1
  · exact np 368 23 (by norm_num) (by norm_num) (by norm_num) h.2.1
  · exact np 404 101 (by norm_num) (by norm_num) (by norm_num) h.2.1
  · exact np 440 5 (by norm_num) (by norm_num) (by norm_num) h.2.1
  · exact np 476 7 (by norm_num) (by norm_num) (by norm_num) h.2.1
  · exact np 511 7 (by norm_num) (by norm_num) (by norm_num) h.1
  · exact np 548 137 (by norm_num) (by norm_num) (by norm_num) h.2.1
  · exact np 584 73 (by norm_num) (by norm_num) (by norm_num) h.2.1
