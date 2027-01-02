import OMAReductions.R_oeis_a281789_R1_H3_R1_H1_R1

/-!
Put `s = t^2`. Expanding the two cube equations gives `c^3 - b^3 = 6*s*h^2 + 2` and
`c^3 + b^3 = 2*h*(3*s^2 + h^2)`. So `b < c` have the same parity, `c = b + 2*d`, and `m = b + d`
satisfies the two stated equations. The first one gives `d^3 = 1 (mod 3)`, so `d = 1 (mod 3)`.
If `d = 1` then `m = t*h`, and the second equation becomes `(t^3 - 1)*(h^2 - 3*t) = 0`,
against `24*t < h^2`. So `4 ≤ d`.
-/

theorem OMA.solution : OMA.R_oeis_a281789_R1_H3_R1_H1_R1.H1 := by
  intro t h a b c ht hh hb hah e1 e2 hbig
  have E : c ^ 3 = b ^ 3 + 2 * (3 * t ^ 2 * h ^ 2 + 1) := by
    have a' : (a : ℤ) = (t : ℤ) ^ 2 - h := by
      have : (a : ℤ) + h = (t : ℤ) ^ 2 := by exact_mod_cast hah
      linarith
    have z1 : (a : ℤ) ^ 3 + (b : ℤ) ^ 3 + 1 = ((t : ℤ) ^ 2) ^ 3 := by exact_mod_cast e1
    have z2 : ((t : ℤ) ^ 2 + h) ^ 3 + 1 = ((t : ℤ) ^ 2) ^ 3 + (c : ℤ) ^ 3 := by exact_mod_cast e2
    rw [a'] at z1
    have z3 : (c : ℤ) ^ 3 = (b : ℤ) ^ 3 + 2 * (3 * (t : ℤ) ^ 2 * (h : ℤ) ^ 2 + 1) := by
      linear_combination -z2 - z1
    exact_mod_cast z3
  have hpar : c % 2 = b % 2 := by
    obtain ⟨K, hK⟩ : ∃ K, K = 3 * t ^ 2 * h ^ 2 + 1 := ⟨_, rfl⟩
    rw [← hK] at E
    have h1 : c ^ 3 % 2 = b ^ 3 % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb' | hb' <;>
      rw [Nat.pow_mod c 3 2, Nat.pow_mod b 3 2, hc, hb'] at h1 <;> omega
  have hlt : b < c := by
    by_contra hcon
    have h1 : c ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (Nat.le_of_not_lt hcon) 3
    obtain ⟨K, hK⟩ : ∃ K, K = 3 * t ^ 2 * h ^ 2 + 1 := ⟨_, rfl⟩
    rw [← hK] at E
    have h2 : 0 < K := by rw [hK]; exact Nat.succ_pos _
    omega
  obtain ⟨d, hd⟩ : ∃ d, c = b + 2 * d := ⟨(c - b) / 2, by omega⟩
  subst hd
  have F1 : d * (3 * (b + d) ^ 2 + d ^ 2) = 3 * t ^ 2 * h ^ 2 + 1 := by
    have z : ((b : ℤ) + 2 * d) ^ 3 = (b : ℤ) ^ 3 + 2 * (3 * (t : ℤ) ^ 2 * (h : ℤ) ^ 2 + 1) := by
      exact_mod_cast E
    have z' : (2 : ℤ) * (d * (3 * ((b : ℤ) + d) ^ 2 + (d : ℤ) ^ 2))
        = 2 * (3 * (t : ℤ) ^ 2 * (h : ℤ) ^ 2 + 1) := by
      linear_combination z
    have z'' := mul_left_cancel₀ (two_ne_zero) z'
    exact_mod_cast z''
  have F2 : (b + d) * ((b + d) ^ 2 + 3 * d ^ 2) = h * (3 * (t ^ 2) ^ 2 + h ^ 2) := by
    have a' : (a : ℤ) = (t : ℤ) ^ 2 - h := by
      have : (a : ℤ) + h = (t : ℤ) ^ 2 := by exact_mod_cast hah
      linarith
    have z1 : (a : ℤ) ^ 3 + (b : ℤ) ^ 3 + 1 = ((t : ℤ) ^ 2) ^ 3 := by exact_mod_cast e1
    have z2 : ((t : ℤ) ^ 2 + h) ^ 3 + 1 = ((t : ℤ) ^ 2) ^ 3 + ((b : ℤ) + 2 * d) ^ 3 := by
      exact_mod_cast e2
    rw [a'] at z1
    have z' : (2 : ℤ) * (((b : ℤ) + d) * (((b : ℤ) + d) ^ 2 + 3 * (d : ℤ) ^ 2))
        = 2 * ((h : ℤ) * (3 * ((t : ℤ) ^ 2) ^ 2 + (h : ℤ) ^ 2)) := by
      linear_combination z1 - z2
    have z'' := mul_left_cancel₀ (two_ne_zero) z'
    exact_mod_cast z''
  have hd3 : d % 3 = 1 := by
    have h1 : d ^ 3 + 3 * (d * (b + d) ^ 2) = 3 * (t ^ 2 * h ^ 2) + 1 := by
      linarith [F1]
    have h2 : d ^ 3 % 3 = 1 := by
      generalize d ^ 3 = D at h1 ⊢
      generalize d * (b + d) ^ 2 = U at h1
      generalize t ^ 2 * h ^ 2 = V at h1
      omega
    have h3 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · rw [Nat.pow_mod, h3] at h2; omega
    · exact h3
    · rw [Nat.pow_mod, h3] at h2; omega
  have hd1 : d ≠ 1 := by
    intro hd1
    subst hd1
    have h1 : (b + 1) ^ 2 = (t * h) ^ 2 := by
      have : (t * h) ^ 2 = t ^ 2 * h ^ 2 := by ring
      rw [this]
      linarith [F1]
    have h2 : b + 1 = t * h :=
      (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero).1 h1
    rw [h2] at F2
    have z : ((t : ℤ) * h) * (((t : ℤ) * h) ^ 2 + 3 * 1 ^ 2)
        = h * (3 * ((t : ℤ) ^ 2) ^ 2 + (h : ℤ) ^ 2) := by exact_mod_cast F2
    have hz : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
    have ht' : (2 : ℤ) ≤ t := by exact_mod_cast ht
    have hbig' : 24 * (t : ℤ) < (h : ℤ) ^ 2 := by exact_mod_cast hbig
    have z2 : (h : ℤ) * (((t : ℤ) ^ 3 - 1) * ((h : ℤ) ^ 2 - 3 * t)) = 0 := by
      linear_combination z
    have z3 : ((t : ℤ) ^ 3 - 1) * ((h : ℤ) ^ 2 - 3 * t) = 0 :=
      (mul_eq_zero.1 z2).resolve_left hz
    have p1 : 0 < (t : ℤ) ^ 3 - 1 := by
      have : (2 : ℤ) ^ 3 ≤ (t : ℤ) ^ 3 := pow_le_pow_left₀ (by norm_num) ht' 3
      linarith
    have p2 : 0 < (h : ℤ) ^ 2 - 3 * t := by linarith
    exact absurd z3 (mul_pos p1 p2).ne'
  exact ⟨d, b + d, by omega, hd3, by omega, rfl, by omega, F1, F2⟩
