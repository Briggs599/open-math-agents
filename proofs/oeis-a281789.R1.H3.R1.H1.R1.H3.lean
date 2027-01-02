import OMAReductions.R_oeis_a281789_R1_H3_R1_H1_R1

/-!
Write `A = d^3 - 1` (so `d^3 = A + 1`) and `X = A + 3*d*m^2`.
The first hypothesis gives `X = 3*h^2*n`. Then
`X^2 + 3*h^6 = 3*h^4*(3*n^2 + h^2) = 3*h^3*m*(m^2 + 3*d^2)` by the second hypothesis, and
`A^2 + 3*h^6 = X^2 + 3*h^6 - 6*d*m^2*A - 9*d^2*m^4` is a multiple of `m`.
-/

theorem OMA.solution : OMA.R_oeis_a281789_R1_H3_R1_H1_R1.H3 := by
  unfold OMA.R_oeis_a281789_R1_H3_R1_H1_R1.H3
  intro n h d m hd e1 e2
  show d^3-1+3*d*m^2=3*h^2*n ∧ m ∣ (d^3-1)^2+3*h^6 ∧
    (d^3-1+3*d*m^2)^2+3*h^6=3*h^3*m*(m^2+3*d^2)
  have hd3 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, d ^ 3 = A + 1 := ⟨d ^ 3 - 1, by omega⟩
  have hA' : d ^ 3 - 1 = A := by omega
  rw [hA']
  have e1' : (d : ℤ) * (3 * m ^ 2 + d ^ 2) = 3 * n * h ^ 2 + 1 := by exact_mod_cast e1
  have e2' : (m : ℤ) * (m ^ 2 + 3 * d ^ 2) = h * (3 * n ^ 2 + h ^ 2) := by exact_mod_cast e2
  have hA'' : (d : ℤ) ^ 3 = A + 1 := by exact_mod_cast hA
  have hX : (A : ℤ) + 3 * d * m ^ 2 = 3 * h ^ 2 * n := by
    linear_combination e1' - hA''
  refine ⟨by exact_mod_cast hX, ?_, ?_⟩
  · have hdiv : (A : ℤ) ^ 2 + 3 * h ^ 6 =
        m * (3 * h ^ 3 * (m ^ 2 + 3 * d ^ 2) - 6 * d * m * A - 9 * d ^ 2 * m ^ 3) := by
      linear_combination ((A : ℤ) + 3 * d * m ^ 2 + 3 * h ^ 2 * n) * hX - 3 * (h : ℤ) ^ 3 * e2'
    have hdz : (m : ℤ) ∣ (A : ℤ) ^ 2 + 3 * (h : ℤ) ^ 6 := ⟨_, hdiv⟩
    exact_mod_cast hdz
  · have hsq : ((A : ℤ) + 3 * d * m ^ 2) ^ 2 + 3 * h ^ 6 = 3 * h ^ 3 * m * (m ^ 2 + 3 * d ^ 2) := by
      linear_combination ((A : ℤ) + 3 * d * m ^ 2 + 3 * h ^ 2 * n) * hX - 3 * (h : ℤ) ^ 3 * e2'
    exact_mod_cast hsq
