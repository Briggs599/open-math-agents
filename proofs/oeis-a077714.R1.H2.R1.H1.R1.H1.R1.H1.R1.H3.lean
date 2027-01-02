import OMAReductions.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a077714

/-!
Write `j = t + i`. Then `f^[j] y = f^[t] (f^[i] y) = f^[t] 0`, and by induction on `t`
the orbit of `0` alternates `0, 2, 0, 2, ...`, i.e. `f^[t] 0 = 2 * (t % 2)`.
-/

theorem OMA.solution : OMA.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  unfold OMA.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3
  intro f y h0 h2 i hi j hj
  obtain ⟨t, rfl⟩ : ∃ t, j = t + i := ⟨j - i, by omega⟩
  clear hj
  rw [Nat.add_sub_cancel, Function.iterate_add_apply, hi]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have h' : (t + 1) % 2 = 1 := by omega
      rw [h, h']
      simpa using h0
    · have h' : (t + 1) % 2 = 0 := by omega
      rw [h, h']
      simpa using h2
