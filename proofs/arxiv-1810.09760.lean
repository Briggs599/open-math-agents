import OMAStatements.S_arxiv_1810_09760

open OMA.S_arxiv_1810_09760 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09760.main := by
  intro n R H u hR j k
  have e : ∑ i, R j i i k = ∑ i, R i j k i := Finset.sum_congr rfl (fun i _ => hR i j k)
  refine ⟨?_, ?_, ?_⟩
  · simp [ricci, liCurvature, metric, Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> ring
  · simp [ricci, wyCurvature, metric, Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> ring
  · simp [ricci, wyCurvature, metric, Finset.sum_add_distrib, Finset.sum_sub_distrib, e] <;> split_ifs <;> ring
