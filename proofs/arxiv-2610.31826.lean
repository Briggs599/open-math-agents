import OMAStatements.S_arxiv_2610_31826

open OMA.S_arxiv_2610_31826 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31826.main := by
  intro α ξ
  classical
  have e := Fintype.prod_sum (fun (i : ξ.support) (t : Fin (ξ i.val + 1)) =>
    signedMultiplicity t.val)
  beta_reduce at e
  rw [← e]
  by_cases h : ξ = 0
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨a, ha⟩ : ξ.support.Nonempty := Finsupp.support_nonempty_iff.2 h
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨a, ha⟩)
    have hpos : ξ a ≠ 0 := Finsupp.mem_support_iff.1 ha
    show ∑ t : Fin (ξ a + 1), signedMultiplicity t.val = 0
    rw [Fin.sum_univ_eq_sum_range (fun t => signedMultiplicity t)]
    obtain ⟨m, hm⟩ : ∃ m, ξ a = m + 1 := ⟨ξ a - 1, by omega⟩
    rw [hm, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ∑ i ∈ Finset.range m, signedMultiplicity (i + 1 + 1) = 0 :=
      Finset.sum_eq_zero (fun i _ => by simp [signedMultiplicity])
    rw [h0]
    simp [signedMultiplicity]
