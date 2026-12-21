import OMAStatements.S_mo_428174

open scoped NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_428174.main := by
  intro K _ _ m n I v hv a ha
  have hsum : ∀ c : Fin n × Fin (Module.finrank ℚ K) → ℤ,
      ∑ p, c p • (a p.1 p.2 • v p.1) = ∑ i, (∑ j, c (i, j) • a i j) • v i := by
    intro c
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show c (i, j) • (a i j • v i) = (c (i, j) • a i j) • v i
    rw [smul_assoc]
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' := (hsum c).symm.trans hc
    have h1 := Fintype.linearIndependent_iff.1 hv (fun i => ∑ j, c (i, j) • a i j) hc'
    intro p
    exact Fintype.linearIndependent_iff.1 (ha p.1).1 (fun j => c (p.1, j)) (h1 p.1) p.2
  · ext w
    simp only [Set.mem_setOf_eq, SetLike.mem_coe]
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨fun i => ∑ j, c (i, j) • a i j, fun i => ?_, hsum c⟩
      have hmem : (∑ j, c (i, j) • a i j) ∈
          ((Submodule.span ℤ (Set.range (a i)) : Submodule ℤ K) : Set K) :=
        (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun j => c (i, j), rfl⟩
      rw [(ha i).2] at hmem
      exact hmem
    · rintro ⟨x, hx, rfl⟩
      have hx' : ∀ i, ∃ c : Fin (Module.finrank ℚ K) → ℤ, ∑ j, c j • a i j = x i := by
        intro i
        have h1 : x i ∈ ((I i : Submodule (𝓞 K) K) : Set K) := hx i
        rw [← (ha i).2] at h1
        exact (Submodule.mem_span_range_iff_exists_fun ℤ).1 h1
      choose c hc using hx'
      refine ⟨fun p => c p.1 p.2, ?_⟩
      rw [hsum]
      exact Finset.sum_congr rfl (fun i _ => by rw [← hc i])
