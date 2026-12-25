import OMAStatements.S_mo_299263

theorem OMA.solution : type_of% @OMA.S_mo_299263.main := by
  intro E _ _ _ A B hA hB
  haveI : CompleteSpace A := hA.completeSpace_coe
  have hD : IsClosed ((A ⊓ B : Submodule ℂ E) : Set E) := by
    rw [Submodule.coe_inf]
    exact hA.inter hB
  haveI : CompleteSpace (A ⊓ B : Submodule ℂ E) := hD.completeSpace_coe
  set D : Submodule ℂ E := A ⊓ B with hDdef
  set C : Submodule ℂ E := B ⊓ Dᗮ with hCdef
  have hC : IsClosed (C : Set E) := by
    rw [hCdef, Submodule.coe_inf]
    exact hB.inter (Submodule.isClosed_orthogonal D)
  haveI : CompleteSpace C := hC.completeSpace_coe
  have hP : ∀ x : E, Aᗮ.starProjection x = x - A.starProjection x := by
    intro x
    exact eq_sub_of_add_eq' (A.starProjection_add_starProjection_orthogonal x)
  have hPA : ∀ x ∈ A, Aᗮ.starProjection x = 0 := by
    intro x hx
    rw [hP, Submodule.starProjection_eq_self_iff.mpr hx, sub_self]
  let f : C →L[ℂ] E := Aᗮ.starProjection.comp C.subtypeL
  have hf : ∀ c : C, f c = Aᗮ.starProjection (c : E) := fun c => rfl
  have hrange : Set.range f = ((A ⊔ B : Submodule ℂ E) : Set E) ∩ (Aᗮ : Set E) := by
    ext y
    constructor
    · rintro ⟨c, rfl⟩
      rw [hf]
      refine ⟨?_, Submodule.starProjection_apply_mem _ _⟩
      rw [hP]
      have hcB : (c : E) ∈ B := (Submodule.mem_inf.1 c.2).1
      exact sub_mem (Submodule.mem_sup_right hcB)
        (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
    · rintro ⟨hy, hyA⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      have hDB : D.starProjection b ∈ D := Submodule.starProjection_apply_mem _ _
      have hwB : b - D.starProjection b ∈ B :=
        sub_mem hb (Submodule.mem_inf.1 hDB).2
      have hwD : b - D.starProjection b ∈ Dᗮ := Submodule.sub_starProjection_mem_orthogonal b
      refine ⟨⟨b - D.starProjection b, Submodule.mem_inf.2 ⟨hwB, hwD⟩⟩, ?_⟩
      rw [hf]
      have hsplit : b - D.starProjection b = (a + b) - (a + D.starProjection b) := by abel
      show Aᗮ.starProjection (b - D.starProjection b) = a + b
      rw [hsplit, map_sub, hPA _ (add_mem ha (Submodule.mem_inf.1 hDB).1), sub_zero,
        Submodule.starProjection_eq_self_iff.mpr hyA]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : Aᗮ.starProjection (c : E) = 0 := hc
    have hcA : (c : E) ∈ A := by
      have := A.starProjection_add_starProjection_orthogonal (c : E)
      rw [h0, add_zero] at this
      rw [← this]
      exact Submodule.starProjection_apply_mem _ _
    have hcB : (c : E) ∈ B := (Submodule.mem_inf.1 c.2).1
    have hcD : (c : E) ∈ D := Submodule.mem_inf.2 ⟨hcA, hcB⟩
    have hcD' : (c : E) ∈ Dᗮ := (Submodule.mem_inf.1 c.2).2
    have : (c : E) = 0 := by
      have hbot := (Submodule.orthogonal_disjoint D).le_bot (Submodule.mem_inf.2 ⟨hcD, hcD'⟩)
      simpa using hbot
    exact Subtype.ext this
  have hclosed : IsClosed ((A ⊔ B : Submodule ℂ E) : Set E) ↔ IsClosed (Set.range f) := by
    rw [hrange]
    constructor
    · intro h
      exact h.inter (Submodule.isClosed_orthogonal A)
    · intro h
      have heq : ((A ⊔ B : Submodule ℂ E) : Set E) =
          Aᗮ.starProjection ⁻¹' (((A ⊔ B : Submodule ℂ E) : Set E) ∩ (Aᗮ : Set E)) := by
        ext x
        constructor
        · intro hx
          refine ⟨?_, Submodule.starProjection_apply_mem _ _⟩
          show Aᗮ.starProjection x ∈ A ⊔ B
          rw [hP]
          exact sub_mem hx
            (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
        · intro hx
          have hx1 : Aᗮ.starProjection x ∈ A ⊔ B := hx.1
          have := A.starProjection_add_starProjection_orthogonal x
          show x ∈ A ⊔ B
          rw [← this]
          exact add_mem
            (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _)) hx1
      rw [heq]
      exact h.preimage (Aᗮ.starProjection).continuous
  rw [hclosed, f.isClosed_range_iff_antilipschitz_of_injective hinj]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
    intro v hvB hvD
    have h1 := hK.le_mul_dist (⟨v, Submodule.mem_inf.2 ⟨hvB, hvD⟩⟩ : C) 0
    rw [map_zero, dist_zero_right, dist_zero_right, hf] at h1
    have h2 : ‖((⟨v, Submodule.mem_inf.2 ⟨hvB, hvD⟩⟩ : C) : E)‖ =
        ‖(⟨v, Submodule.mem_inf.2 ⟨hvB, hvD⟩⟩ : C)‖ := rfl
    have h3 : ‖v‖ ≤ (K : ℝ) * ‖Aᗮ.starProjection v‖ := by
      rw [← h2] at h1
      exact h1
    have h4 : 0 ≤ ‖Aᗮ.starProjection v‖ := norm_nonneg _
    nlinarith
  · rintro ⟨c, hc0, hc⟩
    refine ⟨c.toNNReal, f.antilipschitz_of_bound ?_⟩
    intro x
    rw [Real.coe_toNNReal _ hc0.le, hf]
    have hx := Submodule.mem_inf.1 x.2
    exact hc (x : E) hx.1 hx.2
