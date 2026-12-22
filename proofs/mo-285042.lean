import OMAStatements.S_mo_285042

theorem OMA.solution : type_of% @OMA.S_mo_285042.main := by
  intro K _ i A H B V F L D _ _ _ _ _ _ _ _ _ _ _ _ _ _ j δ edge ev E W d q P Q
    hev hPQ hPF hQB hQL hq hE0 hEs hEi hδ
  obtain ⟨a, b, hab⟩ := hPQ
  have hPV : ∀ v : V, P • v = 0 := by
    intro v
    apply hev
    rw [map_smul, hPF, map_zero]
  have hd : ∀ n < i, d n = 0 := by
    intro n hn
    apply LinearMap.ext
    intro e
    rw [LinearMap.zero_apply]
    have hP : P • d n e = 0 := by
      have he : P • e = 0 :=
        Subtype.ext (by rw [Submodule.coe_smul, Submodule.coe_zero]; exact hPV _)
      rw [← map_smul, he, map_zero]
    have hQ : Q • d n e = 0 := by
      obtain ⟨w, hw⟩ := hq n hn (d n e)
      have hw0 : Q • w = 0 :=
        Subtype.ext (by rw [Submodule.coe_smul, Submodule.coe_zero]; exact hQL n hn _)
      rw [← hw, ← map_smul, hw0, map_zero]
    rw [← one_smul (Polynomial K) (d n e), ← hab, add_smul, mul_smul, mul_smul, hP, hQ,
      smul_zero, smul_zero, add_zero]
  have hEtop : ∀ n, n ≤ i → ∀ v, v ∈ E n := by
    intro n
    induction n with
    | zero =>
      intro _ v
      rw [hE0]
      exact Submodule.mem_top
    | succ n ih =>
      intro hn v
      have hn' : n < i := hn
      rw [hEs n hn']
      refine ⟨ih (Nat.le_of_lt hn') v, ?_⟩
      rw [hd n hn', LinearMap.zero_apply]
  have hsurj : Function.Surjective edge := fun v => (hEi v).1 (hEtop i (Nat.le_refl i) v)
  refine ⟨hd, hsurj, ?_⟩
  intro v
  obtain ⟨y, hy⟩ := hsurj v
  obtain ⟨a', ha'⟩ := (hδ (Q • y)).1 (by rw [map_smul, hQB])
  refine ⟨b • a', ?_⟩
  rw [LinearMap.comp_apply, map_smul, map_smul, ha', map_smul, hy]
  conv_rhs => rw [← one_smul (Polynomial K) v, ← hab, add_smul, mul_smul, mul_smul, hPV,
    smul_zero, zero_add]
