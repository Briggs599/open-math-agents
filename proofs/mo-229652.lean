import OMAStatements.S_mo_229652

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229652.main) := by
  intro h
  have hcomm : ∀ f g : ℂ →L[ℂ] ℂ, f * g = g * f := by
    intro f g
    apply ContinuousLinearMap.ext_ring
    show f (g 1) = g (f 1)
    have h1 : f (g 1) = g 1 * f 1 := by simpa using f.map_smul (g 1) (1 : ℂ)
    have h2 : g (f 1) = f 1 * g 1 := by simpa using g.map_smul (f 1) (1 : ℂ)
    rw [h1, h2, mul_comm]
  let M : VonNeumannAlgebra ℂ :=
    { toStarSubalgebra := ⊤
      centralizer_centralizer' := by
        ext z
        constructor
        · intro _
          show z ∈ (⊤ : StarSubalgebra ℂ (ℂ →L[ℂ] ℂ))
          exact StarSubalgebra.mem_top
        · intro _
          exact Set.mem_centralizer_iff.2 fun m _ => hcomm m z }
  have key : ∀ q : ℂ →L[ℂ] ℂ, q 1 = 1 → q = 1 := by
    intro q hq
    apply ContinuousLinearMap.ext_ring
    simp [hq]
  have hp : OMA.S_mo_229652.IsSupport M (1 : ℂ) (1 : ℂ →L[ℂ] ℂ) := by
    refine ⟨one_mem M, IsStarProjection.one _, rfl, ?_⟩
    intro q _ _ hq1
    rw [mul_one]
    exact key q hq1
  have hq : OMA.S_mo_229652.IsSupport M (-1 : ℂ) (1 : ℂ →L[ℂ] ℂ) := by
    refine ⟨one_mem M, IsStarProjection.one _, rfl, ?_⟩
    intro q _ _ hq1
    rw [mul_one]
    apply key q
    rw [map_neg] at hq1
    exact neg_inj.mp hq1
  have hr : OMA.S_mo_229652.IsSupport M ((1 : ℂ) + -1) (0 : ℂ →L[ℂ] ℂ) := by
    refine ⟨zero_mem M, IsStarProjection.zero _, ?_, fun q _ _ _ => mul_zero q⟩
    simp
  have hres := (h ℂ M 1 (-1) 1 1 0 hp hq hr).1
  have h01 := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) hres
  simp at h01
