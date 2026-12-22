import OMAStatements.S_arxiv_2308_00494

namespace OMA.S_arxiv_2308_00494

open scoped RealInnerProductSpace

theorem d294_core (f K M k w s B : ℝ) (hw : 0 < w) (hMK : M < K) (hk : 1 < k)
    (hinv : w⁻¹ ≤ s * B) (hs : 0 ≤ s) (hB : 0 ≤ B) :
    max (f - K * w) 0 ≤ max (f - K * w) 0 * max (f - M * w) 0 ^ (k - 1) /
        ((K - M) ^ (k - 1) * w ^ (k - 1)) ∧
      max (f - K * w) 0 * max (f - M * w) 0 ^ (k - 1) / ((K - M) ^ (k - 1) * w ^ (k - 1)) ≤
        s ^ (k - 1) * B ^ (k - 1) * max (f - M * w) 0 ^ k / (K - M) ^ (k - 1) := by
  have hc : 0 < K - M := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have ha0 : 0 ≤ max (f - K * w) 0 := le_max_right _ _
  have hb0 : 0 ≤ max (f - M * w) 0 := le_max_right _ _
  have hcw : 0 < (K - M) * w := mul_pos hc hw
  have hab : max (f - K * w) 0 ≤ max (f - M * w) 0 :=
    max_le_max (by nlinarith) le_rfl
  have hDpos : 0 < (K - M) ^ (k - 1) * w ^ (k - 1) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hw _)
  have hcpos : 0 < (K - M) ^ (k - 1) := Real.rpow_pos_of_pos hc _
  have hwk : 0 < w ^ (k - 1) := Real.rpow_pos_of_pos hw _
  have hbk1 : 0 ≤ max (f - M * w) 0 ^ (k - 1) := Real.rpow_nonneg hb0 _
  constructor
  · rcases eq_or_lt_of_le ha0 with h | h
    · rw [← h]
      simp
    · have hpos : 0 < f - K * w := by
        rcases lt_max_iff.1 h with h' | h'
        · exact h'
        · exact absurd h' (lt_irrefl 0)
      have hbge : (K - M) * w ≤ max (f - M * w) 0 :=
        le_trans (by nlinarith) (le_max_left _ _)
      have hX : 1 ≤ max (f - M * w) 0 ^ (k - 1) / ((K - M) ^ (k - 1) * w ^ (k - 1)) := by
        rw [← Real.mul_rpow hc.le hw.le, ← Real.div_rpow hb0 hcw.le]
        exact Real.one_le_rpow ((one_le_div hcw).2 hbge) hk1.le
      calc max (f - K * w) 0 = max (f - K * w) 0 * 1 := (mul_one _).symm
        _ ≤ max (f - K * w) 0 *
            (max (f - M * w) 0 ^ (k - 1) / ((K - M) ^ (k - 1) * w ^ (k - 1))) :=
          mul_le_mul_of_nonneg_left hX ha0
        _ = _ := (mul_div_assoc _ _ _).symm
  · have hbk : max (f - M * w) 0 ^ k = max (f - M * w) 0 * max (f - M * w) 0 ^ (k - 1) := by
      rcases eq_or_lt_of_le hb0 with h | h
      · rw [← h, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
      · have := Real.rpow_add h 1 (k - 1)
        rw [Real.rpow_one, show (1 : ℝ) + (k - 1) = k by ring] at this
        exact this
    have hw1 : (w ^ (k - 1))⁻¹ ≤ s ^ (k - 1) * B ^ (k - 1) := by
      rw [← Real.inv_rpow hw.le, ← Real.mul_rpow hs hB]
      exact Real.rpow_le_rpow (inv_nonneg.2 hw.le) hinv hk1.le
    calc max (f - K * w) 0 * max (f - M * w) 0 ^ (k - 1) / ((K - M) ^ (k - 1) * w ^ (k - 1))
        ≤ max (f - M * w) 0 * max (f - M * w) 0 ^ (k - 1) /
            ((K - M) ^ (k - 1) * w ^ (k - 1)) := by
          apply div_le_div_of_nonneg_right _ hDpos.le
          exact mul_le_mul_of_nonneg_right hab hbk1
      _ = max (f - M * w) 0 ^ k / (K - M) ^ (k - 1) * (w ^ (k - 1))⁻¹ := by
          rw [hbk]
          ring
      _ ≤ max (f - M * w) 0 ^ k / (K - M) ^ (k - 1) * (s ^ (k - 1) * B ^ (k - 1)) := by
          apply mul_le_mul_of_nonneg_left hw1
          exact div_nonneg (Real.rpow_nonneg hb0 _) hcpos.le
      _ = s ^ (k - 1) * B ^ (k - 1) * max (f - M * w) 0 ^ k / (K - M) ^ (k - 1) := by ring

theorem d294_main :
    ∀ (v n : Velocity) (δ χ l f K M k : ℝ),
    0 < δ → δ ≤ 1 → 0 ≤ χ → χ ≤ 1 → M < K → 1 < k →
    let w := weight v n δ χ (-l)
    let a := level f w K
    let b := level f w M
    a ≤ a * b ^ (k - 1) / ((K - M) ^ (k - 1) * w ^ (k - 1)) ∧
    a * b ^ (k - 1) / ((K - M) ^ (k - 1) * w ^ (k - 1)) ≤
      Real.sqrt (1 + ‖n‖ ^ 2) ^ (k - 1) * bracket v ^ (l * (k - 1)) * b ^ k /
        (K - M) ^ (k - 1) := by
  intro v n δ χ l f K M k hδ hδ1 hχ hχ1 hMK hk
  have hvβ : ‖v‖ ≤ bracket v := by
    unfold bracket
    calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hβ1 : 1 ≤ bracket v := by
    unfold bracket
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖v‖])
  have hβ0 : 0 < bracket v := by linarith
  have hs1 : 1 ≤ Real.sqrt (1 + ‖n‖ ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖n‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖n‖])
  have hBl : 0 < bracket v ^ l := Real.rpow_pos_of_pos hβ0 _
  have hi : |⟪v, n⟫| ≤ bracket v * ‖n‖ :=
    (abs_real_inner_le_norm v n).trans (mul_le_mul_of_nonneg_right hvβ (norm_nonneg n))
  have hi2 : (⟪v, n⟫ / bracket v) ^ 2 ≤ ‖n‖ ^ 2 := by
    rw [div_pow, div_le_iff₀ (pow_pos hβ0 2)]
    have := sq_le_sq' (neg_le_of_abs_le hi) (le_of_abs_le hi)
    nlinarith [this]
  have hwpos_inv : 0 < weight v n δ χ (-l) ∧
      (weight v n δ χ (-l))⁻¹ ≤ Real.sqrt (1 + ‖n‖ ^ 2) * bracket v ^ l := by
    by_cases hδ' : δ = 1
    · have hwdef : weight v n δ χ (-l) = (bracket v ^ l)⁻¹ := by
        unfold weight
        rw [if_pos hδ', Real.rpow_neg hβ0.le]
      rw [hwdef, inv_inv]
      exact ⟨inv_pos.2 hBl, le_mul_of_one_le_left hBl.le hs1⟩
    · have hD : 0 < δ ^ 2 + (⟪v, n⟫ / bracket v) ^ 2 * χ := by
        have : 0 ≤ (⟪v, n⟫ / bracket v) ^ 2 * χ := mul_nonneg (sq_nonneg _) hχ
        nlinarith [pow_pos hδ 2]
      have hDle : δ ^ 2 + (⟪v, n⟫ / bracket v) ^ 2 * χ ≤ 1 + ‖n‖ ^ 2 := by
        have h1 : (⟪v, n⟫ / bracket v) ^ 2 * χ ≤ (⟪v, n⟫ / bracket v) ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) hχ1
        nlinarith [h1, hi2]
      have hwdef : weight v n δ χ (-l) =
          (bracket v ^ l)⁻¹ / Real.sqrt (δ ^ 2 + (⟪v, n⟫ / bracket v) ^ 2 * χ) := by
        unfold weight
        rw [if_neg hδ', Real.rpow_neg hβ0.le]
      have hsq : 0 < Real.sqrt (δ ^ 2 + (⟪v, n⟫ / bracket v) ^ 2 * χ) := Real.sqrt_pos.2 hD
      rw [hwdef, inv_div, div_inv_eq_mul]
      refine ⟨div_pos (inv_pos.2 hBl) hsq, ?_⟩
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hDle) hBl.le
  obtain ⟨hw, hinv⟩ := hwpos_inv
  have core := d294_core f K M k (weight v n δ χ (-l)) (Real.sqrt (1 + ‖n‖ ^ 2)) (bracket v ^ l)
    hw hMK hk hinv (by linarith) hBl.le
  intro w a b
  rw [Real.rpow_mul hβ0.le]
  exact core

end OMA.S_arxiv_2308_00494

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_00494.main := OMA.S_arxiv_2308_00494.d294_main
