import OMAStatements.S_arxiv_2106_02518

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02518.main := by
  intro J V₁ V V₂ _ _ _ _ _ _ _ _ i q hi hq he I N _ A B C hA hC
  unfold OMA.S_arxiv_2106_02518.Satisfies
  have hA' : ∀ j x, B j (i x) = i (A j x) := fun j x => LinearMap.congr_fun (hA j) x
  have hC' : ∀ j y, C j (q y) = q (B j y) := fun j y => LinearMap.congr_fun (hC j) y
  have hpowA : ∀ j (n : ℕ) x, ((B j) ^ n) (i x) = i (((A j) ^ n) x) := by
    intro j n x
    induction n with
    | zero => first | rfl | simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      show B j (((B j) ^ n) (i x)) = i (A j (((A j) ^ n) x))
      rw [ih, hA']
  have hpowC : ∀ j (n : ℕ) y, q (((B j) ^ n) y) = ((C j) ^ n) (q y) := by
    intro j n y
    induction n with
    | zero => first | rfl | simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      show q (B j (((B j) ^ n) y)) = C j (((C j) ^ n) (q y))
      rw [← ih, hC']
  constructor
  · rintro ⟨hBb, hBn⟩
    refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
    · have hinj : Function.Injective (A j) := by
        intro x y hxy
        apply hi
        apply (hBb j hj).1
        rw [hA', hA', hxy]
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    · obtain ⟨n, hn⟩ := hBn j hj
      refine ⟨n, LinearMap.ext fun x => ?_⟩
      have h1 : i (((A j) ^ n) x) = 0 := by
        rw [← hpowA, hn, LinearMap.zero_apply]
      exact hi (h1.trans (map_zero i).symm)
    · have hsurj : Function.Surjective (C j) := by
        intro z
        obtain ⟨v, rfl⟩ := hq z
        obtain ⟨v', rfl⟩ := (hBb j hj).2 v
        exact ⟨q v', hC' j v'⟩
      exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    · obtain ⟨n, hn⟩ := hBn j hj
      refine ⟨n, LinearMap.ext fun z => ?_⟩
      obtain ⟨v, rfl⟩ := hq z
      rw [← hpowC, hn, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · rintro ⟨⟨hAb, hAn⟩, ⟨hCb, hCn⟩⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hBi : Function.Injective (B j) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have h1 : C j (q v) = C j 0 := by rw [hC', hv, map_zero, map_zero]
        have h2 : q v = 0 := (hCb j hj).1 h1
        obtain ⟨w, rfl⟩ := (he v).mp h2
        have h3 : i (A j w) = i 0 := by rw [← hA', hv, map_zero]
        have h4 : A j w = A j 0 := by rw [hi h3, map_zero]
        rw [(hAb j hj).1 h4, map_zero]
      refine ⟨hBi, fun v => ?_⟩
      obtain ⟨y', hy'⟩ := (hCb j hj).2 (q v)
      obtain ⟨v', rfl⟩ := hq y'
      have h1 : q (v - B j v') = 0 := by rw [map_sub, ← hC', hy', sub_self]
      obtain ⟨w, hw⟩ := (he _).mp h1
      obtain ⟨w', hw'⟩ := (hAb j hj).2 w
      refine ⟨v' + i w', ?_⟩
      rw [map_add, hA', hw', hw]
      abel
    · obtain ⟨a, ha⟩ := hAn j hj
      obtain ⟨c, hc⟩ := hCn j hj
      refine ⟨a + c, LinearMap.ext fun v => ?_⟩
      rw [pow_add]
      show ((B j) ^ a) (((B j) ^ c) v) = 0
      obtain ⟨w, hw⟩ := (he (((B j) ^ c) v)).mp ((hpowC j c v).trans (by rw [hc, LinearMap.zero_apply]))
      rw [← hw, hpowA, ha, LinearMap.zero_apply, map_zero]
