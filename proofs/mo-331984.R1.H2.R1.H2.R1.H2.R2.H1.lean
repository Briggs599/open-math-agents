import OMAReductions.R_mo_331984_R1_H2_R1_H2_R1_H2_R2

/-!
Write `C = φ d`, `A = d - C`, so `d = A + C` and `0 < A` (as `1 < d`). Since `b`, `c` are distinct
primes not dividing `d`, `φ x = C * (b^i*(b-1)) * (c^j*(c-1))`. Expanding the hypothesis and
cancelling `A` gives `t = A*b*c + C*(b-1) + C*(c-1) + C`, hence `d*b*c = t + C*(b-1)*(c-1)`, and
multiplying by `b^i*c^j` is the claim.
-/

theorem OMA.solution : OMA.R_mo_331984_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro d b c i j t hd hb hc hbc hbd hcd
  dsimp only
  intro h
  have hcop2 : Nat.Coprime d (b ^ (i + 1)) :=
    (Nat.Coprime.pow_left (i + 1) ((Nat.Prime.coprime_iff_not_dvd hb).2 hbd)).symm
  have hcop1 : Nat.Coprime (d * b ^ (i + 1)) (c ^ (j + 1)) :=
    Nat.Coprime.mul
      ((Nat.Coprime.pow_left (j + 1) ((Nat.Prime.coprime_iff_not_dvd hc).2 hcd)).symm)
      (Nat.Coprime.pow (i + 1) (j + 1) ((Nat.coprime_primes hb hc).2 hbc))
  have hx : Nat.totient (d * b ^ (i + 1) * c ^ (j + 1)) =
      Nat.totient d * (b ^ i * (b - 1)) * (c ^ j * (c - 1)) := by
    rw [Nat.totient_mul hcop1, Nat.totient_mul hcop2, Nat.totient_prime_pow_succ hb,
      Nat.totient_prime_pow_succ hc]
  rw [hx]
  have hlt : Nat.totient d < d := by
    first
    | exact Nat.totient_lt d hd
    | exact Nat.totient_lt hd
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have := hb.one_lt; omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by have := hc.one_lt; omega⟩
  generalize hC : Nat.totient d = C at h hlt ⊢
  obtain ⟨A, rfl⟩ : ∃ A, d = A + C := ⟨d - C, by omega⟩
  have hA : 0 < A := by omega
  simp only [Nat.add_sub_cancel] at h ⊢
  have ht : t = A * (b' + 1) * (c' + 1) + C * b' + C * c' + C := by
    apply Nat.eq_of_mul_eq_mul_left hA
    have e : A * t + (A + C) * C =
        A * (A * (b' + 1) * (c' + 1) + C * b' + C * c' + C) + (A + C) * C := by
      rw [← h]; ring
    exact Nat.add_right_cancel e
  subst ht
  ring
