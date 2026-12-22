import OMAStatements.S_arxiv_1903_04594

open Filter Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_04594.main := by
  intro M _ γ hγ x
  have hd : ∀ s t : NNReal, dist (γ s) (γ t) = |(s : ℝ) - t| := by
    intro s t
    rw [hγ.dist_eq, NNReal.dist_eq]
  set f : NNReal → ℝ := fun t => (t : ℝ) - dist x (γ t) with hf
  have hmono : Monotone f := by
    intro s t hst
    have hst' : (s : ℝ) ≤ t := hst
    have tri := dist_triangle x (γ s) (γ t)
    rw [hd, abs_of_nonpos (by linarith)] at tri
    simp only [hf]
    linarith
  have hbdd : BddAbove (range f) := by
    refine ⟨dist (γ 0) x, ?_⟩
    rintro _ ⟨t, rfl⟩
    have tri := dist_triangle (γ 0) x (γ t)
    rw [hd, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg (NNReal.coe_nonneg t)] at tri
    simp only [hf]
    linarith
  refine ⟨⨆ t, f t, tendsto_atTop_ciSup hmono hbdd, ?_⟩
  have hne : (range γ).Nonempty := ⟨γ 0, 0, rfl⟩
  have key : (dist (γ 0) x - ⨆ t, f t) / 2 ≤ Metric.infDist x (range γ) := by
    rw [Metric.le_infDist hne]
    rintro _ ⟨s, rfl⟩
    have h1 : f s ≤ ⨆ t, f t := le_ciSup hbdd s
    have tri := dist_triangle (γ 0) (γ s) x
    rw [hd, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg (NNReal.coe_nonneg s)] at tri
    simp only [hf] at h1
    rw [dist_comm (γ s) x] at tri
    linarith
  linarith
