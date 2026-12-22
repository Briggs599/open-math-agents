import OMAStatements.S_mo_111199

namespace D265Z

open OMA.S_mo_111199

theorem fe (s : ℂ) (h : ∀ n : ℕ, s ≠ n) : riemannZeta s = chi s * riemannZeta (1 - s) := by
  have h1 : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n hn
    apply h (n + 1)
    push_cast
    linear_combination -hn
  have h2 : (1 - s) ≠ 1 := by
    intro hh
    apply h 0
    push_cast
    linear_combination -hh
  have hf := riemannZeta_one_sub h1 h2
  rw [sub_sub_cancel] at hf
  try simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hf
  rw [hf]
  have e1 : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) = (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) := by
    have h3 := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num)
      Real.pi_pos.le (s - 1)
    rw [Complex.ofReal_ofNat] at h3
    rw [show -(1 - s) = s - 1 by ring, h3]
  have e2 : (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s / 2 := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
  have e3 : Complex.cos (Real.pi * (1 - s) / 2) = Complex.sin (Real.pi * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 by ring,
      Complex.cos_pi_div_two_sub]
  rw [e1, e2, e3]
  unfold chi
  ring

theorem alg (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ((d / c - b / a = 0) ↔ (a / b - c / d = 0)) ∧ ((d / c + b / a = 0) ↔ (a / b + c / d = 0)) := by
  have e1 : a / b - c / d = (a * c / (b * d)) * (d / c - b / a) := by field_simp <;> ring
  have e2 : d / c - b / a = (b * d / (a * c)) * (a / b - c / d) := by field_simp <;> ring
  have e3 : a / b + c / d = (a * c / (b * d)) * (d / c + b / a) := by field_simp <;> ring
  have e4 : d / c + b / a = (b * d / (a * c)) * (a / b + c / d) := by field_simp <;> ring
  refine ⟨⟨fun H => ?_, fun H => ?_⟩, ⟨fun H => ?_, fun H => ?_⟩⟩
  · rw [e1, H, mul_zero]
  · rw [e2, H, mul_zero]
  · rw [e3, H, mul_zero]
  · rw [e4, H, mul_zero]

theorem sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem conj_one_sub (s : ℂ) : starRingEnd ℂ (1 - s) = 1 - starRingEnd ℂ s := by
  rw [map_sub, map_one]

end D265Z

open OMA.S_mo_111199 in
theorem OMA.solution : type_of% @OMA.S_mo_111199.main := by
  intro s h hz
  have hB : riemannZeta s / riemannZeta (1 - starRingEnd ℂ s) =
      starRingEnd ℂ (riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s)) := by
    rw [map_div₀, ← riemannZeta_conj, ← riemannZeta_conj, Complex.conj_conj, map_sub, map_one]
  have hgp : gPlus s = riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s) +
      starRingEnd ℂ (riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s)) := by
    unfold gPlus
    rw [hB]
  have hgm : gMinus s = riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s) -
      starRingEnd ℂ (riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s)) := by
    unfold gMinus
    rw [hB]
  have hnA : ‖riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s)‖ = ‖chi s‖ := by
    rw [norm_div, riemannZeta_conj, Complex.norm_conj, D265Z.fe s h, norm_mul, mul_div_assoc,
      div_self (norm_ne_zero_iff.mpr hz), mul_one]
  have hP : ‖gPlus s‖ ^ 2 + ‖gMinus s‖ ^ 2 = 4 * ‖chi s‖ ^ 2 := by
    rw [hgp, hgm, ← hnA]
    generalize riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s) = A
    simp only [D265Z.sq_re_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]
    ring
  refine ⟨⟨?_, ?_, hP⟩, ⟨fun h0 => ?_, fun h0 => ?_⟩, ⟨?_, ?_⟩, fun hz1 => ?_, fun hre => ?_⟩
  · rw [hgp]
    generalize riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s) = A
    rw [Complex.add_im, Complex.conj_im, add_neg_cancel]
  · rw [hgm]
    generalize riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s) = A
    rw [Complex.sub_re, Complex.conj_re, sub_self]
  · rw [h0, norm_zero] at hP
    have h3 : ‖gPlus s‖ ^ 2 = (2 * ‖chi s‖) ^ 2 := by linear_combination hP
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3
  · rw [h0] at hP
    have h3 : ‖gMinus s‖ ^ 2 = 0 := by linear_combination hP
    simpa using h3
  · simp only [gPlus, Complex.conj_conj]
    ring
  · simp only [gMinus, Complex.conj_conj]
    ring
  · have ha : riemannZeta (starRingEnd ℂ s) ≠ 0 := by
      rw [riemannZeta_conj, map_ne_zero]
      exact hz1
    have hd : riemannZeta (1 - starRingEnd ℂ s) ≠ 0 := by
      rw [← D265Z.conj_one_sub, riemannZeta_conj, map_ne_zero]
      exact hz
    simp only [gMinus, gPlus, D265Z.conj_one_sub, sub_sub_cancel]
    exact D265Z.alg _ _ _ _ ha hz hz1 hd
  · have hcs : starRingEnd ℂ s = 1 - s := by
      apply Complex.ext
      · rw [Complex.conj_re, Complex.sub_re, Complex.one_re, hre]
        norm_num
      · rw [Complex.conj_im, Complex.sub_im, Complex.one_im]
        ring
    have hs0 : riemannZeta s ≠ 0 := by
      intro h0
      apply hz
      rw [← hcs, riemannZeta_conj, h0, map_zero]
    unfold gMinus
    rw [hcs, sub_sub_cancel, div_self hz, div_self hs0, sub_self]
