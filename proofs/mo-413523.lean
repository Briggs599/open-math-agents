import OMAStatements.S_mo_413523

theorem OMA.solution : type_of% @OMA.S_mo_413523.main := by
  intro n i j hij
  have hij' : i.val ≤ j.val := hij
  have hemb : ∀ t : Fin (j.val - i.val - 1), i.val + 1 + t.val < n + 1 := by
    intro t
    have := t.isLt
    have := j.isLt
    omega
  let emb : Fin (j.val - i.val - 1) → Fin (n + 1) := fun t => ⟨i.val + 1 + t.val, hemb t⟩
  have hemb_val : ∀ t, (emb t).val = i.val + 1 + t.val := fun t => rfl
  have hemb_inj : ∀ t t', emb t = emb t' → t = t' := by
    intro t t' h
    apply Fin.ext
    have := congrArg Fin.val h
    rw [hemb_val, hemb_val] at this
    omega
  have hemb_ne_i : ∀ t, emb t ≠ i := by
    intro t h
    have := congrArg Fin.val h
    rw [hemb_val] at this
    omega
  have hemb_ne_j : ∀ t, emb t ≠ j := by
    intro t h
    have := congrArg Fin.val h
    rw [hemb_val] at this
    have := t.isLt
    omega
  have hemb_lo : ∀ t, i ≤ emb t := by
    intro t
    show i.val ≤ (emb t).val
    rw [hemb_val]
    omega
  have hemb_hi : ∀ t, emb t ≤ j := by
    intro t
    show (emb t).val ≤ j.val
    rw [hemb_val]
    have := t.isLt
    omega
  let S : (Fin (j.val - i.val - 1) → Bool) → Finset (Fin (n + 1)) := fun b =>
    Finset.univ.filter (fun k => k = i ∨ k = j ∨ ∃ t, emb t = k ∧ b t = true)
  have hS : ∀ b k, k ∈ S b ↔ (k = i ∨ k = j ∨ ∃ t, emb t = k ∧ b t = true) := by
    intro b k
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hSP : ∀ b, i ∈ S b ∧ j ∈ S b ∧ ∀ k ∈ S b, i ≤ k ∧ k ≤ j := by
    intro b
    refine ⟨(hS b i).mpr (Or.inl rfl), (hS b j).mpr (Or.inr (Or.inl rfl)), fun k hk => ?_⟩
    rcases (hS b k).mp hk with h | h | ⟨t, ht, -⟩
    · rw [h]
      exact ⟨le_refl _, hij⟩
    · rw [h]
      exact ⟨hij, le_refl _⟩
    · rw [← ht]
      exact ⟨hemb_lo t, hemb_hi t⟩
  let e : OMA.S_mo_413523.P n i j ≃ (Fin (j.val - i.val - 1) → Bool) :=
    { toFun := fun I t => decide (emb t ∈ I.1)
      invFun := fun b => ⟨S b, hSP b⟩
      left_inv := by
        intro I
        apply Subtype.ext
        ext k
        show k ∈ S (fun t => decide (emb t ∈ I.1)) ↔ k ∈ I.1
        rw [hS]
        constructor
        · rintro (h | h | ⟨t, ht, hb⟩)
          · rw [h]
            exact I.2.1
          · rw [h]
            exact I.2.2.1
          · rw [← ht]
            exact of_decide_eq_true hb
        · intro hk
          by_cases hki : k = i
          · exact Or.inl hki
          by_cases hkj : k = j
          · exact Or.inr (Or.inl hkj)
          right
          right
          have h1 := I.2.2.2 k hk
          have h1a : i.val ≤ k.val := h1.1
          have h1b : k.val ≤ j.val := h1.2
          have hki' : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
          have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          have hlt : k.val - i.val - 1 < j.val - i.val - 1 := by omega
          have hek : emb ⟨k.val - i.val - 1, hlt⟩ = k := by
            apply Fin.ext
            rw [hemb_val]
            show i.val + 1 + (k.val - i.val - 1) = k.val
            omega
          refine ⟨⟨k.val - i.val - 1, hlt⟩, hek, ?_⟩
          show decide (emb ⟨k.val - i.val - 1, hlt⟩ ∈ I.1) = true
          rw [hek]
          exact decide_eq_true hk
      right_inv := by
        intro b
        funext t
        show decide (emb t ∈ S b) = b t
        have key : emb t ∈ S b ↔ b t = true := by
          rw [hS]
          constructor
          · rintro (h | h | ⟨t', ht', hb⟩)
            · exact absurd h (hemb_ne_i t)
            · exact absurd h (hemb_ne_j t)
            · rw [← hemb_inj t' t ht']
              exact hb
          · intro hb
            exact Or.inr (Or.inr ⟨t, rfl, hb⟩)
        by_cases hbt : b t = true
        · rw [hbt]
          exact decide_eq_true (key.mpr hbt)
        · have hbf : b t = false := by
            revert hbt
            cases b t <;> decide
          rw [hbf]
          exact decide_eq_false fun h => hbt (key.mp h) }
  refine ⟨Equiv.toOrderIso e ?_ ?_⟩
  · intro I J hIJ t
    have hs : I.1 ⊆ J.1 := hIJ
    show decide (emb t ∈ I.1) ≤ decide (emb t ∈ J.1)
    by_cases h : emb t ∈ I.1
    · exact le_of_eq ((decide_eq_true h).trans (decide_eq_true (hs h)).symm)
    · rw [decide_eq_false h]
      cases decide (emb t ∈ J.1) <;> decide
  · intro b c hbc
    show S b ⊆ S c
    intro k hk
    rw [hS] at hk ⊢
    rcases hk with h | h | ⟨t, ht, hb⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨t, ht, ?_⟩)
      have h2 : b t ≤ c t := hbc t
      rw [hb] at h2
      revert h2
      cases c t <;> decide
