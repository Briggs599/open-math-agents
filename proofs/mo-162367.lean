import OMAStatements.S_mo_162367

open MeasureTheory OMA.S_mo_162367 in
theorem OMA.solution : type_of% @OMA.S_mo_162367.main := by
  intro μ _ m
  have h11 : ((1:ℕ), (1:ℕ)) ∈ inds (m+2) := by
    rw [inds, Finset.mem_filter]
    refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by show 1 < m+2+1; omega),
      Finset.mem_range.2 (by show 1 < m+2+1; omega)⟩, by show 1 + 1 ≤ m+2; omega⟩
  have h00 : ((0:ℕ), (0:ℕ)) ∈ inds m := by
    rw [inds, Finset.mem_filter]
    refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by show 0 < m+1; omega),
      Finset.mem_range.2 (by show 0 < m+1; omega)⟩, by show 0 + 0 ≤ m; omega⟩
  refine ⟨fun ij => if ij = ((1:ℕ), (1:ℕ)) then 1 else 0, ?_, ?_⟩
  · have hnum : ∀ z : Chart,
        (∑ ij ∈ inds (m+2), (if ij = ((1:ℕ), (1:ℕ)) then (1:ℂ) else 0) * mono ij z) = z.1 * z.2 := by
      intro z
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' (inds (m+2)) ((1:ℕ), (1:ℕ)) (fun ij => mono ij z), if_pos h11]
      simp [mono]
    have hfun : ratio m (fun ij => if ij = ((1:ℕ), (1:ℕ)) then 1 else 0) =
        fun z : Chart => ‖z.1 * z.2‖^2 /
          ((∑ ij ∈ inds m, ‖mono ij z‖^2) * (‖z.1‖^4 + ‖z.2‖^4)) := by
      funext z; simp only [ratio, hnum]
    rw [hfun]
    have hcS : Continuous (fun z : Chart => ∑ ij ∈ inds m, ‖mono ij z‖^2) := by
      apply continuous_finset_sum
      intro ij _
      unfold mono
      fun_prop
    have hmeas : Measurable (fun z : Chart => ‖z.1 * z.2‖^2 /
          ((∑ ij ∈ inds m, ‖mono ij z‖^2) * (‖z.1‖^4 + ‖z.2‖^4))) := by
      apply Measurable.div
      · apply Continuous.measurable; fun_prop
      · apply Continuous.measurable
        exact hcS.mul (by fun_prop)
    refine (integrable_const (1:ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall ?_)
    intro z
    have hS1 : 1 ≤ ∑ ij ∈ inds m, ‖mono ij z‖^2 := by
      have := Finset.single_le_sum (f := fun ij => ‖mono ij z‖^2)
        (fun i _ => sq_nonneg _) h00
      simpa [mono] using this
    have hP : 0 ≤ ‖z.1‖^4 + ‖z.2‖^4 := by positivity
    have hden : 0 ≤ (∑ ij ∈ inds m, ‖mono ij z‖^2) * (‖z.1‖^4 + ‖z.2‖^4) :=
      mul_nonneg (by linarith) hP
    have hnn : 0 ≤ ‖z.1 * z.2‖^2 /
        ((∑ ij ∈ inds m, ‖mono ij z‖^2) * (‖z.1‖^4 + ‖z.2‖^4)) := div_nonneg (sq_nonneg _) hden
    rw [Real.norm_of_nonneg hnn]
    rcases hden.lt_or_eq with hpos | hzero
    · rw [div_le_one hpos, norm_mul, mul_pow]
      have hx := norm_nonneg z.1
      have hy := norm_nonneg z.2
      have hxy : ‖z.1‖^2 * ‖z.2‖^2 ≤ ‖z.1‖^4 + ‖z.2‖^4 := by
        nlinarith [sq_nonneg (‖z.1‖^2 - ‖z.2‖^2), mul_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg ‖z.2‖)]
      nlinarith
    · rw [← hzero, div_zero]; norm_num
  · rintro ⟨a, b, h⟩
    have h1 := h ((1:ℕ), (1:ℕ)) h11
    have hz : ∀ uv ∈ inds m,
        ((if ((1:ℕ), (1:ℕ)) = (uv.1+2, uv.2) then a uv else 0) +
          (if ((1:ℕ), (1:ℕ)) = (uv.1, uv.2+2) then b uv else 0)) = 0 := by
      intro uv _
      rw [if_neg (by intro h; simp only [Prod.mk.injEq] at h; omega),
        if_neg (by intro h; simp only [Prod.mk.injEq] at h; omega), add_zero]
    rw [Finset.sum_eq_zero hz] at h1
    simp at h1
