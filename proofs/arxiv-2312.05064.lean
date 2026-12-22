import OMAStatements.S_arxiv_2312_05064

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_05064.main := by
  intro n A hn
  have hhp : ∀ t, OMA.S_arxiv_2312_05064.heightProfile n A t =
      (fun u : ℝ => u * A - u * Real.log u) (t ^ n) := fun t => rfl
  constructor
  · intro hmono
    by_contra hA
    push_neg at hA
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hδ1 : 0 < (1 - A) / (2 * n) := div_pos (by linarith) (by linarith)
    set δ : ℝ := min ((1 - A) / (2 * n)) (1 / 2) with hδ
    have hδpos : 0 < δ := lt_min hδ1 (by norm_num)
    have hδle : δ ≤ 1 / 2 := min_le_right _ _
    have hδle2 : δ ≤ (1 - A) / (2 * n) := min_le_left _ _
    have hnδ : (n : ℝ) * δ ≤ (1 - A) / 2 := by
      have := mul_le_mul_of_nonneg_left hδle2 hnpos.le
      calc (n : ℝ) * δ ≤ n * ((1 - A) / (2 * n)) := this
        _ = (1 - A) / 2 := by field_simp
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) n
    have ht0 : (0 : ℝ) ≤ 1 + -δ := by linarith
    have ht1 : 1 + -δ < 1 := by linarith
    have hu1 : (1 + -δ) ^ n < 1 := pow_lt_one₀ ht0 ht1 (by omega)
    have hupos : 0 < (1 + -δ) ^ n := pow_pos (by linarith) n
    have huA : A < (1 + -δ) ^ n := by nlinarith
    have hlog := Real.log_le_sub_one_of_pos hupos
    have hmul := mul_le_mul_of_nonneg_left hlog hupos.le
    have key := hmono ⟨ht0, ht1.le⟩ ⟨zero_le_one, le_refl 1⟩ ht1
    rw [hhp, hhp] at key
    simp only [one_pow, Real.log_one, mul_zero, sub_zero, one_mul] at key
    nlinarith [mul_pos (sub_pos.2 hu1) (sub_pos.2 huA)]
  · intro hA
    have hg : StrictMonoOn (fun u : ℝ => u * A - u * Real.log u) (Icc 0 1) := by
      apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
        (f' := fun u => A - (Real.log u + 1))
      · exact ((continuous_id.mul continuous_const).sub Real.continuous_mul_log).continuousOn
      · intro x hx
        rw [interior_Icc] at hx ⊢
        have h := ((hasDerivAt_id' x).mul_const A).sub (Real.hasDerivAt_mul_log hx.1.ne')
        exact h.hasDerivWithinAt.congr_deriv (by ring)
      · intro x hx
        rw [interior_Icc] at hx
        have := Real.log_neg hx.1 hx.2
        show 0 < A - (Real.log x + 1)
        linarith
    intro a ha b hb hab
    rw [hhp, hhp]
    exact hg ⟨pow_nonneg ha.1 n, pow_le_one₀ ha.1 ha.2⟩ ⟨pow_nonneg hb.1 n, pow_le_one₀ hb.1 hb.2⟩
      (pow_lt_pow_left₀ hab ha.1 (by omega))
