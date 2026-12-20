import OMAStatements.S_mo_296183

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_296183

/-- Over a noetherian ring, a finite reflexive module is the kernel of a matrix:
take generators `g i` of the dual, their relations `c k`, and send `x` to `(g i x)_i`. -/
theorem d250_reflexive_ker {R : Type*} [CommRing R] [IsNoetherianRing R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsReflexive R M] :
    ∃ (n m : ℕ) (A : Matrix (Fin m) (Fin n) R),
      Nonempty (M ≃ₗ[R] LinearMap.ker (Matrix.toLin' A)) := by
  classical
  -- the dual is a finite module
  obtain ⟨b, p, hp⟩ := Module.Finite.exists_fin' R M
  haveI : IsNoetherian R (Module.Dual R M) :=
    isNoetherian_of_injective p.dualMap (LinearMap.dualMap_injective_of_surjective hp)
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R (Module.Dual R M)
  obtain ⟨m, κ, hκ⟩ := Module.Finite.exists_fin' R (LinearMap.ker π)
  set g : Fin n → Module.Dual R M := fun i => π (Pi.single i 1) with hg
  set c : Fin m → (Fin n → R) := fun k => (κ (Pi.single k 1) : Fin n → R) with hcdef
  let A : Matrix (Fin m) (Fin n) R := Matrix.of fun k i => c k i
  have hsum : ∀ (w : Fin n → R), w = ∑ i, w i • (Pi.single i (1 : R) : Fin n → R) := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h]
  have hsum' : ∀ (w : Fin m → R), w = ∑ k, w k • (Pi.single k (1 : R) : Fin m → R) := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w]
    refine Finset.sum_congr rfl fun k _ => ?_
    ext j
    by_cases h : j = k
    · subst h; simp
    · simp [Pi.single_apply, h]
  have hπapp : ∀ (w : Fin n → R) (x : M), π w x = ∑ i, w i * g i x := by
    intro w x
    conv_lhs => rw [hsum w]
    simp only [map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, hg]
  have hc : ∀ k, π (c k) = 0 := fun k => (κ (Pi.single k 1)).2
  have hker : ∀ y ∈ LinearMap.ker π, ∃ w : Fin m → R, y = ∑ k, w k • c k := by
    intro y hy
    obtain ⟨w, hw⟩ := hκ ⟨y, hy⟩
    refine ⟨w, ?_⟩
    have h1 : (κ w : Fin n → R) = y := congrArg Subtype.val hw
    rw [← h1]
    conv_lhs => rw [hsum' w]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, hcdef]
  let Φ : M →ₗ[R] (Fin n → R) := LinearMap.pi fun i => g i
  have hΦ : ∀ x i, Φ x i = g i x := fun x i => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply (Module.bijective_dual_eval R M).1
    rw [map_zero]
    ext φ
    obtain ⟨w, rfl⟩ := hπ φ
    rw [Module.Dual.eval_apply, LinearMap.zero_apply, hπapp]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : g i x = 0 := by simpa [hΦ] using congrFun hx i
    rw [this, mul_zero]
  have hrange : LinearMap.range Φ = LinearMap.ker (Matrix.toLin' A) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      ext k
      have h2 : π (c k) x = 0 := by simp [hc k]
      rw [hπapp] at h2
      exact h2
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
      let ℓ : (Fin n → R) →ₗ[R] R :=
        { toFun := fun w => ∑ i, w i * v i
          map_add' := fun a b => by
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r a => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
      have hℓ : ∀ w, ℓ w = ∑ i, w i * v i := fun w => rfl
      have hℓc : ∀ k, ℓ (c k) = 0 := by
        intro k
        have h3 : (Matrix.mulVec A v) k = 0 := congrFun hv k
        exact h3
      have hℓker : LinearMap.ker π ≤ LinearMap.ker ℓ := by
        intro y hy
        obtain ⟨w, rfl⟩ := hker y hy
        rw [LinearMap.mem_ker, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_smul, hℓc, smul_zero]
      let ψ : Module.Dual R (Module.Dual R M) :=
        ((LinearMap.ker π).liftQ ℓ hℓker).comp
          (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
      have hψ : ∀ w, ψ (π w) = ℓ w := by
        intro w
        have h4 : (π.quotKerEquivOfSurjective hπ).symm (π w) = Submodule.Quotient.mk w := by
          rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
        simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, h4, Submodule.liftQ_apply]
      refine ⟨(Module.evalEquiv R M).symm ψ, ?_⟩
      ext i
      rw [hΦ, Module.apply_evalEquiv_symm_apply]
      show ψ (π (Pi.single i 1)) = v i
      rw [hψ, hℓ]
      simp [Pi.single_apply]
  exact ⟨n, m, A, ⟨(LinearEquiv.ofInjective Φ hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩⟩

end OMA.S_mo_296183

theorem OMA.solution : type_of% @OMA.S_mo_296183.main := by
  intro k _ R _ j _ F _ _ _
  obtain ⟨n, m, A, ⟨e⟩⟩ :=
    OMA.S_mo_296183.d250_reflexive_ker (R := R) (OMA.S_mo_296183.affineSections (F.restrict j))
  exact ⟨n, m, A, ⟨(asIso (Scheme.Modules.fromTildeΓ (R := R) (F.restrict j))).symm ≪≫
    (tilde.functor R).mapIso e.toModuleIso⟩⟩
