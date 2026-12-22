import OMAStatements.S_mo_86419

theorem OMA.solution : type_of% @OMA.S_mo_86419.main := by
  intro V W _ _ _ _
  let ev : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun φ a => φ a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let EV := SymmetricAlgebra.lift ev
  let B : SymmetricAlgebra ℝ (V →ₗ[ℝ] ℝ) →ₗ[ℝ] W →ₗ[ℝ] (V → W) :=
    LinearMap.mk₂ ℝ (fun s ω a => EV s a • ω)
      (fun s₁ s₂ ω => by funext a; simp [add_smul])
      (fun c s ω => by funext a; simp [mul_smul])
      (fun s ω₁ ω₂ => by funext a; simp [smul_add])
      (fun c s ω => by
        funext a
        first
          | exact smul_comm _ _ _
          | (simp only [Pi.smul_apply]; exact smul_comm _ _ _)
          | (simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _))
  refine ⟨TensorProduct.lift B, ?_⟩
  intro i x ω a
  rw [TensorProduct.lift.tmul]
  show EV (∏ k, SymmetricAlgebra.ι ℝ _ (x k)) a • ω = (∏ k, x k a) • ω
  rw [map_prod, Finset.prod_apply]
  simp [EV, ev, SymmetricAlgebra.lift_ι_apply]
