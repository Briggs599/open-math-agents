import OMAReductions.R_oeis_a140601_R1_H2_R1_H2_R1_H2_R1

/-!
Legendre: `(p - 1) * v_p(n!) = n - s_p(n)` with `s_p(n) ≤ n`. Divisibility is comparison of
factorizations. For a prime `p ≤ max D (max r s)` the stated inequality is `p - 1` times the
comparison at `p`; for larger primes the left side has exponent 0.
-/

theorem OMA.solution : OMA.R_oeis_a140601_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a140601_R1_H2_R1_H2_R1_H2_R1.H2
  intro D r s u v hD
  have leg : ∀ p n : ℕ, p.Prime → (p - 1) * (n.factorial).factorization p = n - (p.digits n).sum := by
    intro p n hp
    haveI := Fact.mk hp
    rw [Nat.factorization_def _ hp]
    exact sub_one_mul_padicValNat_factorial n
  have dle : ∀ p n : ℕ, (p.digits n).sum ≤ n := fun p n => Nat.digit_sum_le p n
  have hL : D * r.factorial * s.factorial ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero hD.ne' (Nat.factorial_ne_zero r)) (Nat.factorial_ne_zero s)
  have hR : u.factorial * v.factorial ≠ 0 :=
    Nat.mul_ne_zero (Nat.factorial_ne_zero u) (Nat.factorial_ne_zero v)
  have fL : ∀ p, (D * r.factorial * s.factorial).factorization p =
      D.factorization p + r.factorial.factorization p + s.factorial.factorization p := by
    intro p
    rw [Nat.factorization_mul (Nat.mul_ne_zero hD.ne' (Nat.factorial_ne_zero r)) (Nat.factorial_ne_zero s),
      Nat.factorization_mul hD.ne' (Nat.factorial_ne_zero r)]
    simp only [Finsupp.add_apply]
  have fR : ∀ p, (u.factorial * v.factorial).factorization p =
      u.factorial.factorization p + v.factorial.factorization p := by
    intro p
    rw [Nat.factorization_mul (Nat.factorial_ne_zero u) (Nat.factorial_ne_zero v)]
    simp only [Finsupp.add_apply]
  rw [← Nat.factorization_le_iff_dvd hL hR]
  constructor
  · intro h p _ hp
    have h1 := (Finsupp.le_def.1 h) p
    rw [fL, fR] at h1
    have h2 := Nat.mul_le_mul_left (p - 1) h1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h2
    have lr := leg p r hp
    have ls := leg p s hp
    have lu := leg p u hp
    have lv := leg p v hp
    have dr := dle p r
    have ds := dle p s
    have du := dle p u
    have dv := dle p v
    omega
  · intro h
    rw [Finsupp.le_def]
    intro p
    rw [fL, fR]
    by_cases hp : p.Prime
    · by_cases hpm : p ≤ max D (max r s)
      · have h1 := h p hpm hp
        have hp1 : 0 < p - 1 := by have := hp.two_le; omega
        refine Nat.le_of_mul_le_mul_left ?_ hp1
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have lr := leg p r hp
        have ls := leg p s hp
        have lu := leg p u hp
        have lv := leg p v hp
        have dr := dle p r
        have ds := dle p s
        have du := dle p u
        have dv := dle p v
        omega
      · push_neg at hpm
        have hDp : D < p := lt_of_le_of_lt (le_max_left _ _) hpm
        have hrp : r < p := lt_of_le_of_lt ((le_max_left r s).trans (le_max_right _ _)) hpm
        have hsp : s < p := lt_of_le_of_lt ((le_max_right r s).trans (le_max_right _ _)) hpm
        have a1 : D.factorization p = 0 := Nat.factorization_eq_zero_of_lt hDp
        have a2 : r.factorial.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun hd => by have := hp.dvd_factorial.1 hd; omega)
        have a3 : s.factorial.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun hd => by have := hp.dvd_factorial.1 hd; omega)
        rw [a1, a2, a3]
        exact Nat.zero_le _
    · first
        | simp [Nat.factorization_eq_zero_of_not_prime _ hp]
        | (have h0 : ∀ n : ℕ, n.factorization p = 0 := fun n =>
              (Nat.factorization_eq_zero_iff n p).2 (Or.inl hp)
           simp [h0])
        | (have h0 : ∀ n : ℕ, n.factorization p = 0 := fun n =>
              Nat.factorization_eq_zero_iff.2 (Or.inl hp)
           simp [h0])
