import OMAStatements.S_arxiv_2009_07381

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07381.main := by
  intro k _ _ n d r _ M _ L hL a ha
  refine ⟨⟨fun l j => a (L l j), ?_⟩, fun l j => rfl, fun l i => ?_⟩
  · intro l l' h
    apply L.injective
    funext j
    exact ha (congrFun h j)
  · obtain ⟨j, hj⟩ := (hL (L l)).mp ⟨l, rfl⟩ i
    unfold OMA.S_arxiv_2009_07381.distractedGenerator
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (L l j), hj⟩) ?_
    show a (L l j) - a (L l j) = 0
    exact sub_self _
