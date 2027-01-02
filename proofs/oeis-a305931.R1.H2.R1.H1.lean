import OMAReductions.R_oeis_a305931_R1_H2_R1

/-!
The powers `3 ^ (20q + 1)` all end in `03`. So the last two digits of `3 ^ 50001` are `03`, so the tens digit is zero.
-/

theorem A305931StepH1.tens (n : ℕ) (h1 : 100 ≤ n) (h2 : n % 100 = 3) :
    0 ∈ Nat.digits 10 n := by
  have e1 : Nat.digits 10 n = (n % 10) :: Nat.digits 10 (n / 10) :=
    Nat.digits_def' (by norm_num) (by omega)
  have e2 : Nat.digits 10 (n / 10) = (n / 10 % 10) :: Nat.digits 10 (n / 10 / 10) :=
    Nat.digits_def' (by norm_num) (by omega)
  have e3 : n / 10 % 10 = 0 := by omega
  rw [e1, e2, e3]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem A305931StepH1.modh (q : ℕ) : 3 ^ (20 * q + 1) % 100 = 3 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    have e : 3 ^ (20 * (q + 1) + 1) = 3 ^ (20 * q + 1) * 3486784401 := by
      rw [show 20 * (q + 1) + 1 = (20 * q + 1) + 20 by ring, pow_add]
      norm_num
    rw [e]
    omega

theorem OMA.solution : OMA.R_oeis_a305931_R1_H2_R1.H1 := by
  intro k h hk
  obtain ⟨q, hq⟩ : ∃ q, k = 20 * q + 1 := ⟨2500, by omega⟩
  have h5 : 100 ≤ 3 ^ k :=
    le_trans (by norm_num : 100 ≤ 3 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm : 3 ^ k % 100 = 3 := by
    rw [hq]
    exact A305931StepH1.modh q
  exact A305931StepH1.tens _ h5 hm
