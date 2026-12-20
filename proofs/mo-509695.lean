import OMAStatements.S_mo_509695

namespace OMA.S_mo_509695

open Filter
open scoped Topology

theorem mainProof : type_of% @main := by
  refine ⟨⟨fun z => z, differentiable_id⟩, ⟨fun _ => 0, differentiable_const _⟩,
    fun z => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro h
    unfold TateVariation.Admissible at h
    obtain ⟨g, hg, heq⟩ := h
    have h1 : Tendsto (fun t : ℂ => t⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) :=
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
    exact not_tendsto_atTop_of_tendsto_nhds h1.norm tendsto_norm_inv_nhdsNE_zero_atTop
  · unfold TateVariation.Admissible
    exact ⟨fun _ => 0, analyticAt_const, Filter.Eventually.of_forall fun _ => rfl⟩

end OMA.S_mo_509695

theorem OMA.solution : type_of% @OMA.S_mo_509695.main := OMA.S_mo_509695.mainProof
