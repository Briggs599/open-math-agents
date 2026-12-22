import OMAStatements.S_mo_99352

namespace OMA.S_mo_99352

theorem d294_not_main : ¬ (∀ (m : ℕ) (D : DiscriminantData m), D.defective →
    D.disc ⊆ secondaryUnion D) := by
  intro h
  have h3 := h 0 ⟨Set.univ, [], True⟩ trivial
  have hx : (fun _ : Fin 0 => (0 : ℚ)) ∈
      secondaryUnion (⟨Set.univ, [], True⟩ : DiscriminantData 0) := h3 (Set.mem_univ _)
  obtain ⟨c, hc, _⟩ := hx
  simp at hc

end OMA.S_mo_99352

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99352.main) := fun h =>
  OMA.S_mo_99352.d294_not_main h.2.2
