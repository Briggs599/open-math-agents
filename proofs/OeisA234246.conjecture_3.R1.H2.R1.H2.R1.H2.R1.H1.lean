import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H2_R1_H2_R1

/-!
By direct computation every even `e` with `300 < e ≤ 600` and `¬ 3 ∣ e` has a prime
`p ≤ 128` with `e - p` prime and `p ≠ e - p`, so the negated hypothesis never holds
on this finite range.
-/

theorem OMA.solution : OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  have key : ∀ e < 601, 300 < e → e % 2 = 0 → e % 3 ≠ 0 →
      ((List.range 129).any fun p =>
        decide (Nat.Prime p ∧ p < e ∧ Nat.Prime (e - p) ∧ p ≠ e - p)) = true := by
    decide +kernel
  unfold OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H2_R1_H2_R1.H1
  intro e h1 h2 he hn h3
  exfalso
  apply hn
  obtain ⟨p, hp, h⟩ := List.any_eq_true.1
    (key e (by omega) h1 (Nat.even_iff.mp he) (fun h => h3 (Nat.dvd_of_mod_eq_zero h)))
  obtain ⟨hpr, hpe, hq, hne⟩ := of_decide_eq_true h
  have hp' := List.mem_range.1 hp
  exact ⟨p, hpr, by omega, hpe, hq, hne⟩
