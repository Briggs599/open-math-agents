import OMAStatements.S_arxiv_2311_18050

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _ hpos S hne γ hγ
  obtain ⟨x0, hx0⟩ := hne
  have hγ0 : γ ≠ 0 := by
    intro h
    have h1 := hγ x0 hx0
    rw [h] at h1
    simp at h1
  have hgg : 0 < B γ γ := hpos γ hγ0
  have hBsum : ∀ c : N → ℚ, B γ (∑ x ∈ S, c x • x) = ∑ x ∈ S, c x := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [map_smul, hγ x hx, smul_eq_mul, mul_one]
  rw [convexHull_vadd, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_zero, neg_smul,
    neg_neg, Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw0, _, hws⟩
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg hgg.le (hw0 x hx), ?_⟩
    simp only [mul_smul]
    rw [← Finset.smul_sum, hws, smul_smul, mul_inv_cancel₀ hgg.ne', one_smul]
  · rintro ⟨c, hc0, hcs⟩
    have hsum := hBsum c
    rw [hcs] at hsum
    refine ⟨fun x => (B γ γ)⁻¹ * c x,
      fun x hx => mul_nonneg (inv_nonneg.2 hgg.le) (hc0 x hx), ?_, ?_⟩
    · rw [← Finset.mul_sum, ← hsum, inv_mul_cancel₀ hgg.ne']
    · simp only [mul_smul]
      rw [← Finset.smul_sum, hcs]
