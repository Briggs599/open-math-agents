import OMAReductions.R_oeis_a302987_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a302987_R2_H1_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a302987_R2_H1_R1_H1_R1.H2
  intro t q r ht hq hqr e he
  have hgcd : Nat.gcd (t*q*r-2) (r-1) = e := rfl
  clear_value e
  obtain ⟨v, hv⟩ := he
  have hX30 : 30 ≤ t*q := by nlinarith
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h
      simp only [mul_zero, zero_mul] at hv
      omega
    · exact h
  have hv0 : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h
      simp only [mul_zero] at hv
      omega
    · exact h
  have hr : r = 4*v*e+1 := by
    have : 4*e*v = 4*v*e := by ring
    omega
  subst hr
  have hdv := Nat.gcd_dvd_left (t*q*(4*v*e+1)-2) (4*v*e+1-1)
  rw [hgcd] at hdv
  have hsplit : t*q*(4*v*e+1) - 2 = t*q*(4*v)*e + (t*q-2) := by
    have h1 : t*q*(4*v*e+1) = t*q*(4*v)*e + t*q := by ring
    omega
  rw [hsplit] at hdv
  have hm : e ∣ t*q*(4*v)*e := dvd_mul_left e _
  have h4 : e ∣ t*q - 2 := by
    first
      | exact (Nat.dvd_add_right hm).mp hdv
      | exact (Nat.dvd_add_iff_right hm).mpr hdv
      | exact (Nat.dvd_add_right_iff_of_dvd hm).mp hdv
      | (have h := Nat.dvd_sub' hdv hm; rwa [Nat.add_sub_cancel_left] at h)
  obtain ⟨b, hb⟩ := h4
  have hbt : t*q = b*e+2 := by
    rw [mul_comm b e]
    omega
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h
      simp only [mul_zero] at hb
      omega
    · exact h
  have hlt : b < 4*v*t := by
    have h5 : q ≤ 4*v*e := by omega
    have h6 : t*q ≤ t*(4*v*e) := Nat.mul_le_mul (le_refl t) h5
    have h7 : t*(4*v*e) = 4*v*t*e := by ring
    have hlt0 : b*e < 4*v*t*e := by omega
    first
      | exact lt_of_mul_lt_mul_right hlt0 (Nat.zero_le e)
      | exact Nat.lt_of_mul_lt_mul_right hlt0
  have hA : t*q*(4*v*e+1) - 2 = e*(4*v*t*q + b) := by
    have h1 : t*q*(4*v*e+1) = e*(4*v*t*q) + t*q := by ring
    have h2 : e*(4*v*t*q + b) = e*(4*v*t*q) + b*e := by ring
    omega
  have hB : 4*v*e+1-1 = e*(4*v) := by
    have : e*(4*v) = 4*v*e := by ring
    omega
  rw [hA, hB, Nat.gcd_mul_left] at hgcd
  have hg1 : Nat.gcd (4*v*t*q + b) (4*v) = 1 :=
    Nat.eq_of_mul_eq_mul_left he0 (by rw [hgcd, mul_one])
  have hcop : Nat.Coprime b (4*v) := by
    show Nat.gcd b (4*v) = 1
    have hd4 : Nat.gcd b (4*v) ∣ 4*v := Nat.gcd_dvd_right _ _
    have hdX : Nat.gcd b (4*v) ∣ 4*v*t*q + b :=
      dvd_add ((hd4.mul_right t).mul_right q) (Nat.gcd_dvd_left _ _)
    have h := Nat.dvd_gcd hdX hd4
    rw [hg1] at h
    exact Nat.dvd_one.mp h
  exact ⟨v, b, hv0, hb0, hlt, hcop, rfl, hbt⟩
