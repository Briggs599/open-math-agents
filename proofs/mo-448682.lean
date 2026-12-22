import OMAStatements.S_mo_448682

namespace OMA.S_mo_448682

theorem mainProof : type_of% @main := by
  intro k M _ _ α _ n
  refine ⟨?_, ?_, ?_⟩
  · intro lengths
    refine ⟨MvPolynomial.aeval (fun i => α (lengths (nodeGenerator i))), ?_, ?_⟩
    · show ∀ i, _ = _
      intro i
      rw [MvPolynomial.aeval_X]
    · intro g hg
      have hg' : ∀ i, g (MvPolynomial.X i) = α (lengths (nodeGenerator i)) := hg
      apply MvPolynomial.algHom_ext
      intro i
      rw [hg' i, MvPolynomial.aeval_X]
  · intro lengths f hf
    have hf' : ∀ i, f (MvPolynomial.X i) = α (lengths (nodeGenerator i)) := hf
    constructor
    · intro hfo i
      rw [← hf' i, hfo, origin, MvPolynomial.aeval_X]
    · intro h
      apply MvPolynomial.algHom_ext
      intro i
      rw [hf' i, h i, origin, MvPolynomial.aeval_X]
  · intro hn
    refine ⟨1, MvPolynomial.aeval (fun _ => (1 : k)), ?_, ?_⟩
    · show ∀ i, _ = _
      intro i
      rw [MvPolynomial.aeval_X, MonoidHom.one_apply, map_one]
    · intro h
      have h0 := congrArg (fun g : MvPolynomial (Fin n) k →ₐ[k] k =>
        g (MvPolynomial.X (⟨0, hn⟩ : Fin n))) h
      simp only [origin, MvPolynomial.aeval_X] at h0
      exact one_ne_zero h0

end OMA.S_mo_448682

theorem OMA.solution : type_of% @OMA.S_mo_448682.main := OMA.S_mo_448682.mainProof
