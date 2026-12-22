import OMAStatements.S_opg_graph_product_of_multifuncoids

namespace OMA.S_opg_graph_product_of_multifuncoids

theorem d294_main : ∀ (ι J Z : Type*) (U : J → Type*) (N : ι → Set J)
    (hZ : Z → J) (D : GraphCompData ι J Z U N hZ),
    ∃ h : MultifuncoidData Z (fun z => U (hZ z)), EqEStar D.H h :=
  fun _ _ _ _ _ _ D => ⟨D.H, fun _ => Iff.rfl⟩

end OMA.S_opg_graph_product_of_multifuncoids

theorem OMA.solution : type_of% @OMA.S_opg_graph_product_of_multifuncoids.main :=
  OMA.S_opg_graph_product_of_multifuncoids.d294_main
