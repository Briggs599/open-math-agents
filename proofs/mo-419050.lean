import OMAStatements.S_mo_419050

theorem OMA.solution : type_of% @OMA.S_mo_419050.main := by
  intro R D E I J _ _ _ _ _ _ _ a b d S _ _
  classical
  have hL : ∀ (S' : Type) [CommRing S'] [Algebra R S']
      (q' : (E ⧸ LinearMap.range d) →ₗ[R] S'),
      OMA.S_mo_419050.cuts a b d (OMA.S_mo_419050.coords b (LinearMap.range d) q') := by
    intro S' _ _ q' k
    have hk : (LinearMap.range d).mkQ (d (a k)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self d (a k))
    calc ∑ i, algebraMap R S' (b.equivFun (d (a k)) i) *
          OMA.S_mo_419050.coords b (LinearMap.range d) q' i
        = q' ((LinearMap.range d).mkQ (∑ i, b.equivFun (d (a k)) i • b i)) := by
          simp only [map_sum, map_smul, Algebra.smul_def, OMA.S_mo_419050.coords]
      _ = 0 := by rw [b.sum_equivFun, hk, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro j u hj
    let ψ : (I → R) →ₗ[R] S :=
      { toFun := fun c => ∑ i, c i • u i
        map_add' := by
          intro x y
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro r x
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    let φ : E →ₗ[R] S := ψ.comp b.equivFun.toLinearMap
    have hφb : ∀ i, φ (b i) = u i := by
      intro i
      show ∑ k, b.equivFun (b i) k • u k = u i
      simp [Module.Basis.equivFun_self, ite_smul]
    have hφ : ∀ x, φ x = ∑ i, algebraMap R S (b.equivFun x i) * u i := by
      intro x
      show ∑ k, b.equivFun x k • u k = _
      simp only [Algebra.smul_def]
    constructor
    · intro hc
      have hle : LinearMap.range d ≤ LinearMap.ker φ := by
        rintro _ ⟨y, rfl⟩
        rw [LinearMap.mem_ker]
        have h0 : φ.comp d = 0 := a.ext (fun k => by
          rw [LinearMap.comp_apply, hφ, LinearMap.zero_apply]
          exact hc k)
        exact LinearMap.congr_fun h0 y
      have hcoords : OMA.S_mo_419050.coords b (LinearMap.range d)
          ((LinearMap.range d).liftQ φ hle) = u := by
        funext i
        show (LinearMap.range d).liftQ φ hle ((LinearMap.range d).mkQ (b i)) = u i
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hφb]
      refine ⟨(LinearMap.range d).liftQ φ hle, ⟨by rw [hcoords]; exact hj, hcoords⟩, ?_⟩
      rintro q' ⟨-, hq'⟩
      apply Submodule.linearMap_qext
      apply b.ext
      intro i
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.liftQ_apply, hφb]
      exact congrFun hq' i
    · rintro ⟨q, ⟨-, hq⟩, -⟩
      rw [← hq]
      exact hL S q
  · intro T _ _ f q
    exact ⟨rfl, hL T (f.toLinearMap.comp q)⟩
  · intro q k v hv
    have hc : OMA.S_mo_419050.coords b (LinearMap.range d) (v • q) =
        fun i => v * OMA.S_mo_419050.coords b (LinearMap.range d) q i := by
      funext i
      exact (LinearMap.smul_apply v q _).trans (smul_eq_mul _ _)
    refine ⟨?_, hc, ?_⟩
    · rw [hc]
      exact hv
    · rw [← hc]
      exact hL S (v • q)
