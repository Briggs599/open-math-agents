import OMAStatements.S_arxiv_2203_13730

namespace OMA.S_arxiv_2203_13730

theorem d294_main : ∀ {G V : Type*} [Group G] [Fintype G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V),
    (∀ g v, ‖ρ g v‖ = ‖v‖) →
    ((∃ v : V, ∃ b : OrthonormalBasis G ℂ V, ∀ g, b g = ρ g v) ↔
      ∃ U : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] V, ∀ g x, U (regularAction g x) = ρ g (U x)) := by
  intro G V _ _ _ _ ρ _
  constructor
  · rintro ⟨v, b, hb⟩
    refine ⟨(EuclideanSpace.basisFun G ℂ).equiv b (Equiv.refl G), fun g x => ?_⟩
    have hUe : ∀ h : G, (EuclideanSpace.basisFun G ℂ).equiv b (Equiv.refl G)
        (EuclideanSpace.basisFun G ℂ h) = ρ h v := by
      intro h
      rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hb]
    have hlin : ((EuclideanSpace.basisFun G ℂ).equiv b (Equiv.refl G)).toLinearEquiv.toLinearMap ∘ₗ
        (regularAction g).toLinearEquiv.toLinearMap =
        ρ g ∘ₗ ((EuclideanSpace.basisFun G ℂ).equiv b (Equiv.refl G)).toLinearEquiv.toLinearMap := by
      apply (EuclideanSpace.basisFun G ℂ).toBasis.ext
      intro h
      show (EuclideanSpace.basisFun G ℂ).equiv b (Equiv.refl G)
          (regularAction g ((EuclideanSpace.basisFun G ℂ).toBasis h)) =
        ρ g ((EuclideanSpace.basisFun G ℂ).equiv b (Equiv.refl G)
          ((EuclideanSpace.basisFun G ℂ).toBasis h))
      rw [OrthonormalBasis.coe_toBasis, regularAction, OrthonormalBasis.equiv_apply_basis, hUe, hUe,
        show (Equiv.mulLeft g) h = g * h from rfl, map_mul, Module.End.mul_apply]
    exact LinearMap.congr_fun hlin x
  · rintro ⟨U, hU⟩
    refine ⟨U (EuclideanSpace.basisFun G ℂ 1), (EuclideanSpace.basisFun G ℂ).map U, fun g => ?_⟩
    rw [OrthonormalBasis.map_apply, ← hU g, regularAction, OrthonormalBasis.equiv_apply_basis,
      show (Equiv.mulLeft g) 1 = g from mul_one g]

end OMA.S_arxiv_2203_13730

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_13730.main := OMA.S_arxiv_2203_13730.d294_main
