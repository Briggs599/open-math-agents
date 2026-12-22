import OMAStatements.S_arxiv_1903_02701

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_02701.main := by
  intro n R
  have key : ∀ X Y : Fin n → ℂ, OMA.S_arxiv_1903_02701.cqb R (Matrix.vecMulVec X Y) =
      OMA.S_arxiv_1903_02701.bisectionalDefect R X Y := by
    intro X Y
    unfold OMA.S_arxiv_1903_02701.cqb OMA.S_arxiv_1903_02701.bisectionalDefect
    simp only [Matrix.vecMulVec_apply, map_mul]
    rw [Complex.sub_re]
    congr 1
    · have h1 : ∑ i, ∑ j, ∑ k, OMA.S_arxiv_1903_02701.ricci R j k * (X i * Y j) *
            ((starRingEnd ℂ) (X i) * (starRingEnd ℂ) (Y k)) =
          ((∑ i, Complex.normSq (X i) : ℝ) : ℂ) *
            ∑ j, ∑ k, OMA.S_arxiv_1903_02701.ricci R j k * Y j * (starRingEnd ℂ) (Y k) := by
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Complex.mul_conj]
        ring
      rw [h1, Complex.re_ofReal_mul]
    · congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring
  have hr : ∀ X Y : Fin n → ℂ, OMA.S_arxiv_1903_02701.rankAtMostOne (Matrix.vecMulVec X Y) := by
    intro X Y
    unfold OMA.S_arxiv_1903_02701.rankAtMostOne
    exact ⟨X, Y, rfl⟩
  refine ⟨⟨fun h X Y => ?_, fun h A hA1 => ?_⟩, fun h X Y hX hY => ?_⟩
  · rw [← key]
    exact h _ (hr X Y)
  · obtain ⟨X, Y, hA⟩ := hA1
    rw [hA, key]
    exact h X Y
  · rw [← key]
    apply h _ (hr X Y)
    intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hX
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hY
    have h2 := congrFun (congrFun h0 i) j
    rw [Matrix.vecMulVec_apply] at h2
    exact mul_ne_zero hi hj h2
