import OMAStatements.S_mo_168577
import Mathlib.Analysis.Complex.Basic

open OMA.S_mo_168577 in
theorem OMA.solution : type_of% @OMA.S_mo_168577.main := by
  intro F P Q hP hQ ha hper hconj hΓ hH hlat hor
  -- complex identities
  have A0 : F 0 + F (1 / 2) + F 0 = -2 * F 0 := by
    have h := hH 0
    rw [zero_div, zero_add, mul_zero] at h
    exact h
  have A1 : F (-1 / 2) = F (1 / 2) := by
    have h := hper (-1 / 2)
    rw [show (-1 / 2 : ℚ) + 1 = 1 / 2 by norm_num] at h
    exact h.symm
  have A2 : F (1 / 4) + F (3 / 4) + F 1 = -2 * F (1 / 2) := by
    have h := hH (1 / 2)
    rw [show (1 / 2 : ℚ) / 2 = 1 / 4 by norm_num, show ((1 / 2 : ℚ) + 1) / 2 = 3 / 4 by norm_num,
      show (2 : ℚ) * (1 / 2) = 1 by norm_num] at h
    exact h
  have A3 : F 1 = F 0 := by
    have h := hper 0
    rw [zero_add] at h
    exact h
  have A4 : F (3 / 4) = F (-1 / 4) := by
    have h := hper (-1 / 4)
    rw [show (-1 / 4 : ℚ) + 1 = 3 / 4 by norm_num] at h
    exact h
  have A5 : F (-1 / 4) = star (F (1 / 4)) := by
    have h := hconj (1 / 4)
    rw [show -(1 / 4 : ℚ) = -1 / 4 by norm_num] at h
    exact h
  have A6 : F (-1 / 4) - F 0 = F (1 / 7) - F 0 := by
    have h := hΓ (-1) 0 11 (-1) (by norm_num) (by norm_num) (1 / 7) 0 (by norm_num) (by norm_num)
    first
    | (rw [show ((((-1 : ℤ) : ℚ) * (1 / 7) + ((0 : ℤ) : ℚ)) /
          (((11 : ℤ) : ℚ) * (1 / 7) + ((-1 : ℤ) : ℚ))) = -1 / 4 by norm_num,
        show ((((-1 : ℤ) : ℚ) * 0 + ((0 : ℤ) : ℚ)) /
          (((11 : ℤ) : ℚ) * 0 + ((-1 : ℤ) : ℚ))) = 0 by norm_num] at h
       exact h)
    | (convert h using 3 <;> norm_num)
  have A7 : F (2 / 3) - F (1 / 2) = F (1 / 7) - F 0 := by
    have h := hΓ (-5) 1 (-11) 2 (by norm_num) (by norm_num) (1 / 7) 0 (by norm_num) (by norm_num)
    first
    | (rw [show ((((-5 : ℤ) : ℚ) * (1 / 7) + ((1 : ℤ) : ℚ)) /
          (((-11 : ℤ) : ℚ) * (1 / 7) + ((2 : ℤ) : ℚ))) = 2 / 3 by norm_num,
        show ((((-5 : ℤ) : ℚ) * 0 + ((1 : ℤ) : ℚ)) /
          (((-11 : ℤ) : ℚ) * 0 + ((2 : ℤ) : ℚ))) = 1 / 2 by norm_num] at h
       exact h)
    | (convert h using 3 <;> norm_num)
  have A8 : F (2 / 3) = F (-1 / 3) := by
    have h := hper (-1 / 3)
    rw [show (-1 / 3 : ℚ) + 1 = 2 / 3 by norm_num] at h
    exact h
  have A9 : F 0 = star (F 0) := by
    have h := hconj 0
    rw [neg_zero] at h
    exact h
  -- real and imaginary parts
  have A0' : F (1 / 2) = -(F 0 + F 0 + F 0 + F 0) := by linear_combination A0
  have A2' : F (1 / 4) + F (3 / 4) + F 1 = -(F (1 / 2) + F (1 / 2)) := by linear_combination A2
  have r0 := congrArg Complex.re A0'
  have i0 := congrArg Complex.im A0'
  have r1 := congrArg Complex.re A1
  have i1 := congrArg Complex.im A1
  have r2 := congrArg Complex.re A2'
  have r3 := congrArg Complex.re A3
  have r4 := congrArg Complex.re A4
  have r5 := congrArg Complex.re A5
  have r6 := congrArg Complex.re A6
  have r7 := congrArg Complex.re A7
  have i7 := congrArg Complex.im A7
  have i6 := congrArg Complex.im A6
  have r8 := congrArg Complex.re A8
  have i8 := congrArg Complex.im A8
  have i9 := congrArg Complex.im A9
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at r0 i0 r1 i1 r2 r3 r4 r5 r6 r7 i7 i6 r8 i8 i9
  have hF0i : (F 0).im = 0 := by linarith
  have hs : (F (-1 / 3)).re = -3 / 2 * (F 0).re := by linarith
  have hur : (second F).re = -5 / 2 * (F 0).re := by
    unfold second; rw [Complex.sub_re]; linarith
  have hvr : (third F).re = -5 / 2 * (F 0).re := by
    unfold third; rw [Complex.sub_re]; linarith
  have hvi : (third F).im = -(second F).im := by
    unfold third second; rw [Complex.sub_im, Complex.sub_im]; linarith
  -- lattice
  obtain ⟨m1, n1, h1r, h1i⟩ := (hlat (second F).re (second F).im).mp
    ⟨1, 0, by push_cast; ring, by push_cast; ring⟩
  obtain ⟨m2, n2, h2r, h2i⟩ := (hlat P 0).mpr ⟨1, 0, by push_cast; ring, by push_cast; ring⟩
  obtain ⟨m3, n3, h3r, h3i⟩ := (hlat (P / 2) Q).mpr ⟨0, 1, by push_cast; ring, by push_cast; ring⟩
  rw [hvi] at h2i h3i
  rw [hur, hvr, hvi] at hor
  have ht : (second F).im < 0 := by nlinarith
  have hQ0 : Q ≠ 0 := ne_of_gt hQ
  have hP0 : P ≠ 0 := ne_of_gt hP
  have k1 : (((m3 : ℝ) - n3) * n1 - 1) * Q = 0 := by
    linear_combination (-1 : ℝ) * h3i - ((m3 : ℝ) - n3) * h1i
  have k1' : ((m3 : ℝ) - n3) * n1 = 1 := by
    rcases mul_eq_zero.mp k1 with h | h
    · linarith
    · exact absurd h hQ0
  have k1z : (m3 - n3) * n1 = 1 := by exact_mod_cast k1'
  have hn1 : n1 = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' k1z with ⟨_, h⟩ | ⟨_, h⟩
    · exfalso
      rw [h] at h1i
      push_cast at h1i
      linarith
    · exact h
  rw [hn1] at h1i h1r
  push_cast at h1i h1r
  have hm : (m2 : ℝ) = n2 := by
    have h' : ((m2 : ℝ) - n2) * (second F).im = 0 := by linear_combination -h2i
    rcases mul_eq_zero.mp h' with h | h
    · linarith
    · exact absurd h (ne_of_lt ht)
  rw [hur, hvr, ← hm] at h2r
  rw [hur] at h1r
  have E1 : P = -5 * (F 0).re * m2 := by linarith
  have k2 : (((2 : ℝ) * m1 - 1) * m2 - 1) * P = 0 := by
    linear_combination (-1 : ℝ) * E1 + (-2 * (m2 : ℝ)) * h1r
  have k2' : ((2 : ℝ) * m1 - 1) * m2 = 1 := by
    rcases mul_eq_zero.mp k2 with h | h
    · linarith
    · exact absurd h hP0
  have k2z : (2 * m1 - 1) * m2 = 1 := by exact_mod_cast k2'
  have hm2 : m2 = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' k2z with ⟨_, h⟩ | ⟨_, h⟩
    · exfalso
      rw [h] at E1
      push_cast at E1
      linarith
    · exact h
  rw [hm2] at E1
  push_cast at E1
  have hF0r : (F 0).re = P / 5 := by linarith
  have hsi : (second F).im = -Q := by linarith
  have hsr : (second F).re = -P / 2 := by rw [hur, hF0r]; ring
  have htr : (third F).re = -P / 2 := by rw [hvr, hF0r]; ring
  have hti : (third F).im = Q := by rw [hvi, hsi]; ring
  refine ⟨hF0r, hF0i, hsr, hsi, htr, hti, ?_, ?_, ?_⟩
  · unfold normalized
    rw [hF0r, hF0i]
    field_simp
    try ring
  · unfold normalized
    rw [hsr, hsi]
    field_simp
    try ring
  · unfold normalized
    rw [htr, hti]
    field_simp
    try ring
