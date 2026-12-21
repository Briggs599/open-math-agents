import OMAStatements.S_mo_454335

theorem OMA.solution : type_of% @OMA.S_mo_454335.main := by
  intro R _ I _ _ _ X hess
  constructor
  · intro hq φ
    let A : Submodule R X := X.comap (φ ∘ₗ X.subtype)
    let h : A →ₗ[R] X := LinearMap.codRestrict X ((φ ∘ₗ X.subtype) ∘ₗ A.subtype) (fun a => a.2)
    obtain ⟨f, hf⟩ := hq A h
    obtain ⟨f', hf'⟩ := Module.Injective.out X.subtype X.injective_subtype (X.subtype ∘ₗ f)
    have hf'x : ∀ x : X, f' (x : I) = (f x : I) := fun x => hf' x
    have hN : X.map (φ - f') ⊓ X = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨hyN, hyX⟩
      obtain ⟨x, hx, rfl⟩ := hyN
      have hφx : φ x ∈ X := by
        have e : φ x = (φ - f') x + f' x := by simp
        rw [e, hf'x ⟨x, hx⟩]
        exact X.add_mem hyX (f ⟨x, hx⟩).2
      have hA : (⟨x, hx⟩ : X) ∈ A := hφx
      have h1 := hf ⟨⟨x, hx⟩, hA⟩
      have h2 : (f ⟨x, hx⟩ : I) = φ x := by
        rw [h1]
        rfl
      show (φ - f') x ∈ (⊥ : Submodule R I)
      rw [Submodule.mem_bot, LinearMap.sub_apply, hf'x ⟨x, hx⟩, h2, sub_self]
    have hN' : X.map (φ - f') = ⊥ := by
      by_contra hne
      exact hess _ hne hN
    rintro _ ⟨x, hx, rfl⟩
    have h0 : (φ - f') x = 0 := by
      have : (φ - f') x ∈ X.map (φ - f') := Submodule.mem_map_of_mem hx
      rw [hN'] at this
      exact (Submodule.mem_bot R).1 this
    have e : φ x = (φ - f') x + f' x := by simp
    rw [e, h0, zero_add, hf'x ⟨x, hx⟩]
    exact (f ⟨x, hx⟩).2
  · intro hinv A h
    obtain ⟨g, hg⟩ := Module.Injective.out (X.subtype ∘ₗ A.subtype)
      (X.injective_subtype.comp A.injective_subtype) (X.subtype ∘ₗ h)
    have hgX : ∀ x ∈ X, g x ∈ X := fun x hx => hinv g (Submodule.mem_map_of_mem hx)
    refine ⟨g.restrict hgX, fun a => ?_⟩
    apply Subtype.ext
    exact hg a
