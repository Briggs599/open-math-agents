import OMAStatements.S_mo_185214

open OMA.S_mo_185214

theorem OMA.solution : type_of% @OMA.S_mo_185214.main := by
  intro A _ _ x y hs I b hb k
  set z := y*x - x*y with hz
  have hyx : y * x = x * y + z := by rw [hz]; abel
  have key : ∀ n : ℕ, y^(n+1) * x = x * y^(n+1) + (n+1) • (z * y^n) := by
    intro n
    induction n with
    | zero => simp [hyx]
    | succ n ih =>
      have e1 : y^(n+1+1) * x = y * (y^(n+1) * x) := by rw [pow_succ' y (n+1), mul_assoc]
      rw [e1, ih, mul_add, ← mul_assoc y x, hyx, mul_smul_comm, ← mul_assoc y z, hs]
      simp only [add_mul, mul_assoc, ← pow_succ', succ_nsmul]
      abel
  have P : ∀ k m : ℕ, y^m ∈ I → y^(m+k) * x^k ∈ I := by
    intro k
    induction k with
    | zero => intro m hm; simpa using hm
    | succ k ih =>
      intro m hm
      have h1 : y^(m+k+1) * x^k ∈ I := by
        have := ih (m+1) (by rw [pow_succ']; exact I.mul_mem_left y hm)
        rwa [show m+1+k = m+k+1 by omega] at this
      have h2 := ih m hm
      have e : y^(m+(k+1)) * x^(k+1)
          = x * (y^(m+k+1) * x^k) + (m+k+1) • (z * (y^(m+k) * x^k)) := by
        rw [pow_succ' x k, ← mul_assoc, show m+(k+1) = m+k+1 by omega, key, add_mul,
          smul_mul_assoc]
        simp only [mul_assoc]
      rw [e]
      exact I.add_mem (I.mul_mem_left x h1) (nsmul_mem (I.mul_mem_left z h2) _)
  have := P k (b+1) hb
  rwa [show b+1+k = b+k+1 by omega] at this
