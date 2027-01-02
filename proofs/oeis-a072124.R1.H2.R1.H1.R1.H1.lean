import OMAReductions.R_oeis_a072124_R1_H2_R1_H1_R1

/-!
Induction on the list: a head digit 1, 2 or 4 adds its weight on the left and one to its count on
the right; any other head digit changes neither side.
-/

theorem OMA.solution : OMA.R_oeis_a072124_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a072124_R1_H2_R1_H1_R1.H1
  intro L w
  show ((L.filter (fun d => decide (d = 1 ∨ d = 2 ∨ d = 4))).map w).sum =
    L.count 1 * w 1 + L.count 2 * w 2 + L.count 4 * w 4
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [Bool.decide_or] at ih ⊢
    rcases (show a = 1 ∨ a = 2 ∨ a = 4 ∨ (a ≠ 1 ∧ a ≠ 2 ∧ a ≠ 4) by omega) with
      rfl | rfl | rfl | ⟨h1, h2, h4⟩
    · first
        | (simp [List.filter_cons, List.count_cons, ih] <;> ring)
        | (simp [List.filter_cons, List.count_cons] at ih ⊢; rw [ih]; ring)
    · first
        | (simp [List.filter_cons, List.count_cons, ih] <;> ring)
        | (simp [List.filter_cons, List.count_cons] at ih ⊢; rw [ih]; ring)
    · first
        | (simp [List.filter_cons, List.count_cons, ih] <;> ring)
        | (simp [List.filter_cons, List.count_cons] at ih ⊢; rw [ih]; ring)
    · first
        | simp [List.filter_cons, List.count_cons, h1, h2, h4, ih]
        | (simp [List.filter_cons, List.count_cons, h1, h2, h4] at ih ⊢; exact ih)
