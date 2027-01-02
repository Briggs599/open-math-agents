import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R1

/-!
The filter by `P` is a subset of the filter by `Q`, so its card is not larger; divide by `D > 0`.
-/

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R1.H2 := by
  intro α _ P Q _ _ D B hD hPQ hB
  have hc : ((@Finset.filter α P _ Finset.univ).card : ℚ) ≤
      ((@Finset.filter α Q _ Finset.univ).card : ℚ) := by
    exact_mod_cast Finset.card_le_card (fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hPQ x hx.2⟩)
  have hd : ((@Finset.filter α P _ Finset.univ).card : ℚ) / D ≤
      ((@Finset.filter α Q _ Finset.univ).card : ℚ) / D := by
    first
    | exact div_le_div_of_nonneg_right hc hD.le
    | exact (div_le_div_iff_of_pos_right hD).2 hc
    | exact div_le_div_right_of_le hc hD.le
  exact lt_of_le_of_lt hd hB
