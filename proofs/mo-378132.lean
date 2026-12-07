import OMAStatements.S_mo_378132

open OMA.S_mo_378132 in
theorem OMA.solution : type_of% @OMA.S_mo_378132.main := by
  intro c h
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h) (1/4) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_ge (|N| + 1)
  have hN0 := le_abs_self N
  have ha0 := abs_nonneg N
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hnn : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have h1 := hN ((n:ℝ)^2 + 1/2) (by linarith)
  have h2 := hN ((n:ℝ)^2 + 1) (by linarith)
  simp only [Real.dist_eq, sub_zero] at h1 h2
  have hsq : Real.sqrt ((n:ℝ)^2 + 1/2) ≤ Real.sqrt ((n:ℝ)^2 + 1) := Real.sqrt_le_sqrt (by linarith)
  have hcount : count ((n:ℝ)^2 + 1/2) < count ((n:ℝ)^2 + 1) := by
    unfold count
    apply Finset.card_lt_card
    have hsub : ((Finset.Icc 1 ⌊Real.sqrt ((n:ℝ)^2 + 1/2)⌋₊).product (Finset.Icc 1 ⌊Real.sqrt ((n:ℝ)^2 + 1/2)⌋₊)).filter
          (fun p : ℕ × ℕ => (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ (n:ℝ)^2 + 1/2) ⊆
        ((Finset.Icc 1 ⌊Real.sqrt ((n:ℝ)^2 + 1)⌋₊).product (Finset.Icc 1 ⌊Real.sqrt ((n:ℝ)^2 + 1)⌋₊)).filter
          (fun p : ℕ × ℕ => (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ (n:ℝ)^2 + 1) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      have hfl := Nat.floor_le_floor hsq
      refine ⟨⟨⟨hp.1.1.1, le_trans hp.1.1.2 hfl⟩, ⟨hp.1.2.1, le_trans hp.1.2.2 hfl⟩⟩, by linarith [hp.2]⟩
    rw [Finset.ssubset_iff_of_subset hsub]
    have hnle : n ≤ ⌊Real.sqrt ((n:ℝ)^2 + 1)⌋₊ := by
      apply Nat.le_floor
      calc (n:ℝ) = Real.sqrt ((n:ℝ)^2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((n:ℝ)^2 + 1) := Real.sqrt_le_sqrt (by linarith)
    have hn1' : 1 ≤ n := by exact_mod_cast hn1
    refine ⟨(n, 1), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨hn1', hnle⟩, ⟨le_refl 1, le_trans hn1' hnle⟩⟩, ?_⟩
      push_cast; linarith
    · simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc, not_and]
      intro _
      push_cast; linarith
  have hcR : (count ((n:ℝ)^2 + 1/2) : ℝ) + 1 ≤ count ((n:ℝ)^2 + 1) := by
    have h' := Nat.succ_le_of_lt hcount
    exact_mod_cast h'
  rw [abs_lt] at h1 h2
  linarith [Real.pi_lt_four, h1.1, h2.2]
