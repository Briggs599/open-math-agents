import OMAStatements.S_mo_184499

namespace OMA.S_mo_184499

noncomputable def d184rho : Representation ℝ ℂˣ ℂ where
  toFun g := LinearMap.mul ℝ ℂ (g : ℂ)
  map_one' := LinearMap.ext fun z => by simp
  map_mul' g h := LinearMap.ext fun z => by simp [mul_assoc]

theorem d184_apply (g : ℂˣ) (v : ℂ) : d184rho g v = (g : ℂ) * v := rfl

theorem d184_irred : IsIrred d184rho := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases h : W = ⊥
  · exact Or.inl h
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    rw [eq_top_iff]
    intro z _
    by_cases hz : z = 0
    · rw [hz]
      exact W.zero_mem
    · have h1 := hW (Units.mk0 (z / v) (div_ne_zero hz hv0)) v hv
      rw [d184_apply, Units.val_mk0, div_mul_cancel₀ z hv0] at h1
      exact h1

end OMA.S_mo_184499

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184499.main) := by
  intro h
  have hP : ∀ g : ℂˣ, ∀ f ∈ LinearMap.range (LinearMap.mul ℝ ℂ),
      OMA.S_mo_184499.d184rho g ∘ₗ f ∈ LinearMap.range (LinearMap.mul ℝ ℂ) := by
    rintro g _ ⟨c, rfl⟩
    exact ⟨(g : ℂ) * c, LinearMap.ext fun z => by
      simp only [LinearMap.comp_apply, OMA.S_mo_184499.d184_apply, LinearMap.mul_apply']
      exact mul_assoc _ _ _⟩
  have hid : (LinearMap.id : ℂ →ₗ[ℝ] ℂ) ∈ LinearMap.range (LinearMap.mul ℝ ℂ) :=
    ⟨1, LinearMap.ext fun z => by rw [LinearMap.mul_apply', one_mul, LinearMap.id_apply]⟩
  have htop := h ℝ ℂˣ ℂ OMA.S_mo_184499.d184rho OMA.S_mo_184499.d184_irred
    (LinearMap.range (LinearMap.mul ℝ ℂ)) hP hid
  have hconj : (Complex.conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ) ∈
      LinearMap.range (LinearMap.mul ℝ ℂ) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := hconj
  have h1 : c * 1 = (starRingEnd ℂ) 1 := by
    have := LinearMap.congr_fun hc 1
    rw [LinearMap.mul_apply'] at this
    exact this
  have h2 : c * Complex.I = (starRingEnd ℂ) Complex.I := by
    have := LinearMap.congr_fun hc Complex.I
    rw [LinearMap.mul_apply'] at this
    exact this
  rw [map_one, mul_one] at h1
  rw [h1, one_mul, Complex.conj_I] at h2
  apply Complex.I_ne_zero
  linear_combination (1 / 2 : ℂ) * h2
