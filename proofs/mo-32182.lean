import OMAStatements.S_mo_32182

theorem OMA.solution : type_of% @OMA.S_mo_32182.main := by
  intro A C δ Q R _
  constructor
  · intro hb
    refine ⟨fun p => {t | (t.1.val.1, t.2.val.1) ∈ δ p.val.1 ∧ (t.1.val.2, t.2.val.2) ∈ δ p.val.2},
      ?_, ?_⟩
    · intro p
      apply Set.Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        exact ht.1
      · rintro ⟨a, x'⟩ hax
        obtain ⟨b, y', hby, hQ, hR⟩ := hb p.property hax
        exact ⟨(⟨(a, b), hQ⟩, ⟨(x', y'), hR⟩), ⟨hax, hby⟩, rfl⟩
    · intro p
      rintro _ ⟨t, ht, rfl⟩
      exact ht.2
  · rintro ⟨γ, h1, h2⟩ x y hxy a x' hax
    have hmem : (a, x') ∈ (fun t => (t.1.val.1, t.2.val.1)) '' γ ⟨(x, y), hxy⟩ := by
      rw [h1]
      exact hax
    obtain ⟨t, ht, hteq⟩ := hmem
    have h2' := h2 ⟨(x, y), hxy⟩ ⟨t, ht, rfl⟩
    refine ⟨t.1.val.2, t.2.val.2, h2', ?_, ?_⟩
    · have hq := t.1.property
      have ha : t.1.val.1 = a := congrArg Prod.fst hteq
      rw [← ha]
      exact hq
    · have hr := t.2.property
      have hx : t.2.val.1 = x' := congrArg Prod.snd hteq
      rw [← hx]
      exact hr
