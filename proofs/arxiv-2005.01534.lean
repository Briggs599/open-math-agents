import OMAStatements.S_arxiv_2005_01534

open OMA.S_arxiv_2005_01534 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_01534.main := by
  refine ⟨fun a b x y z t => by unfold pencil; ring, fun x y z t _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := h 1 0
    have h2 := h 0 1
    unfold pencil at h1 h2
    have hx4 : x ^ 4 = 0 := by linear_combination h1
    have hx : x = 0 := (pow_eq_zero_iff (by norm_num)).1 hx4
    subst hx
    have hyzt : y * z * t ^ 2 = 0 := by linear_combination h2
    rcases mul_eq_zero.1 hyzt with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact Or.inl ⟨rfl, h4⟩
      · exact Or.inr (Or.inl ⟨rfl, h4⟩)
    · exact Or.inr (Or.inr ⟨rfl, (pow_eq_zero_iff (by norm_num)).1 h3⟩)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro a b <;> simp [pencil]
