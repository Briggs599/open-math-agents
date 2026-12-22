import OMAStatements.S_mo_121796

namespace P121796

open OMA.S_mo_121796 Filter Topology

theorem main' : type_of% @OMA.S_mo_121796.main := by
  intro E G V _ _ _ _ _ _ _ _ _ ρ σ D hD hana hser
  have stepA : ∀ v ∈ D, ∀ g : G, ρ g v = σ g v := by
    intro v hv
    let U : Set G := {g | ∀ᶠ k in 𝓝 g, ρ k v = σ k v}
    have hUo : IsOpen U := isOpen_setOf_eventually_nhds
    have hUc : IsClosed U := by
      apply isClosed_of_closure_subset
      intro g hg
      set φ := chartAt E g with hφ
      obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp φ.open_target (φ g) (mem_chart_target E g)
      have hWo : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (φ g) ε) :=
        φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
      have hgW : g ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ g) ε :=
        ⟨mem_chart_source E g, Metric.mem_ball_self hε⟩
      obtain ⟨h, hW, hU⟩ := mem_closure_iff.mp hg _ hWo hgW
      have hz0B : φ h ∈ Metric.ball (φ g) ε := hW.2
      have hz0T : φ h ∈ φ.target := hB hz0B
      have hev : (fun z => ρ (φ.symm z) v) =ᶠ[𝓝 (φ h)] (fun z => σ (φ.symm z) v) := by
        have ht : Tendsto φ.symm (𝓝 (φ h)) (𝓝 h) := by
          have := (φ.continuousAt_symm hz0T).tendsto
          rw [φ.left_inv hW.1] at this
          exact this
        exact ht.eventually hU
      have hA := hana v hv g
      have heq := (hA.1.mono hB).eqOn_of_preconnected_of_eventuallyEq (hA.2.mono hB)
        (convex_ball _ _).isPreconnected hz0B hev
      show ∀ᶠ k in 𝓝 g, ρ k v = σ k v
      refine Filter.mem_of_superset (hWo.mem_nhds hgW) fun k hk => ?_
      have e1 := heq hk.2
      simp only at e1
      rw [φ.left_inv hk.1] at e1
      exact e1
    have h1U : (1 : G) ∈ U := by
      obtain ⟨p, h1, h2⟩ := hser v hv
      set φ := chartAt E (1 : G) with hφ
      have h0 := (h1.sub h2)
      rw [sub_self] at h0
      have hz := h0.eventually_eq_zero
      have hct : Tendsto φ (𝓝 1) (𝓝 (φ 1)) := φ.continuousAt (mem_chart_source E 1)
      have hs : ∀ᶠ k in 𝓝 (1 : G), k ∈ φ.source :=
        φ.open_source.mem_nhds (mem_chart_source E 1)
      show ∀ᶠ k in 𝓝 (1 : G), ρ k v = σ k v
      filter_upwards [hct.eventually hz, hs] with k hk hks
      have e := sub_eq_zero.mp hk
      simp only at e
      rw [φ.left_inv hks] at e
      exact e
    have hU : U = Set.univ := IsClopen.eq_univ ⟨hUc, hUo⟩ ⟨1, h1U⟩
    intro g
    have hg : g ∈ U := hU ▸ Set.mem_univ g
    exact hg.self_of_nhds
  ext g : 1
  apply ContinuousLinearEquiv.ext
  exact Continuous.ext_on hD (ρ g).continuous (σ g).continuous fun v hv => stepA v hv g

end P121796

theorem OMA.solution : type_of% @OMA.S_mo_121796.main := P121796.main'
