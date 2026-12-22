import OMAStatements.S_mo_203236

theorem OMA.solution : type_of% @OMA.S_mo_203236.main := by
  refine ⟨⟨contMDiff_subtype_val, contMDiff_const, contMDiff_const⟩, ?_, ?_⟩
  · intro E _ _ _ Y _ _ _ _ f hf hU
    have hc : Continuous f := hf.continuous
    have hconst : ∀ x, f x = f 1 := by
      have hcl : IsClosed {x | f x = f 1} := isClosed_eq hc continuous_const
      have hsub : ({0}ᶜ : Set ℝ) ⊆ {x | f x = f 1} := fun x hx => hU ⟨x, hx⟩
      intro x
      have hx : x ∈ closure ({0}ᶜ : Set ℝ) := dense_compl_singleton (0 : ℝ) x
      exact (closure_minimal hsub hcl) hx
    refine ⟨fun _ => f 1, ⟨contMDiff_const, fun x => hconst x⟩, ?_⟩
    rintro g ⟨-, hg⟩
    funext y
    have hy : y = 0 := PiLp.ext fun i => i.elim0
    rw [hy, ← hg 1]
  · refine ⟨fun x : ℝ => decide (x = 0), ?_, ?_, ?_⟩
    · intro n p _
      exact Set.mem_univ _
    · intro u
      have hu : (u : ℝ) ≠ 0 := u.2
      simp [hu]
    · rintro ⟨g, hg⟩
      have h := (hg 0).trans (hg 1).symm
      simp at h
