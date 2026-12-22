import OMAStatements.S_mo_134419

theorem OMA.solution : type_of% @OMA.S_mo_134419.main := by
  intro k₀ k R B _ _ _ _ _ _ τ σ d j A u v ω s t h c hv hc h1 h2 hs y
  have inj : Function.Injective (σ.mapMatrix A).mulVec := by
    intro x x' hxx
    have e1 := h2 x
    have e2 := h2 x'
    rw [hxx] at e1
    have key : c ^ j • (s x * h ^ j) = c ^ j • (s x' * h ^ j) := e1.symm.trans e2
    have key2 := congrArg (fun z => (c ^ j)⁻¹ • z) key
    simp only [smul_smul, inv_mul_cancel₀ (pow_ne_zero j hc), one_smul] at key2
    exact hs key2
  have hσu : IsUnit (σ.mapMatrix A) := Matrix.mulVec_injective_iff_isUnit.1 inj
  have hdetσ : σ A.det ≠ 0 := by
    rw [RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hσu).ne_zero
  have hdet : A.det ≠ 0 := fun h0 => hdetσ (by rw [h0, map_zero])
  have hτ : IsUnit (τ.mapMatrix A).det := by
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero τ).2 hdet)
  refine ⟨(τ.mapMatrix A)⁻¹.mulVec y, ?_, ?_⟩
  · show u ((τ.mapMatrix A)⁻¹.mulVec y) * ω ^ j = v y
    rw [← h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hτ, Matrix.one_mulVec]
  · intro x hx
    rw [← h1] at hx
    have e := hv hx
    rw [← e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hτ, Matrix.one_mulVec]
