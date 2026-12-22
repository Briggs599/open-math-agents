import OMAStatements.S_arxiv_2404_05727

open OMA.S_arxiv_2404_05727 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05727.main := by
  intro d p _ hp I J hIJ
  have hsqz : ∀ j : ZMod d, ell j * ell j = 0 := by
    intro j
    unfold ell
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
    unfold squareIdeal
    exact Ideal.subset_span ⟨j, rfl⟩
  by_cases hIJ' : I = J
  · subst hIJ'
    rw [if_pos rfl]
    set ε : ZMod d → R d := fun i => if i ∈ I then -1 else 1 with hε
    have hcomb : I.prod (fun i : ZMod d => (p : R d) * ell i - ell (i + 1)) *
        (Iᶜ : Finset (ZMod d)).prod (fun i : ZMod d => (p : R d) * ell i + ell (i + 1)) =
        ∏ i, ((p : R d) * ell i + ε i * ell (i + 1)) := by
      rw [← Finset.prod_mul_prod_compl I (fun i => (p : R d) * ell i + ε i * ell (i + 1))]
      congr 1
      · apply Finset.prod_congr rfl
        intro i hi
        simp only [hε, if_pos hi]
        ring
      · apply Finset.prod_congr rfl
        intro i hi
        rw [Finset.mem_compl] at hi
        simp only [hε, if_neg hi]
        ring
    have hεprod : ∏ i, ε i = (-1 : R d) ^ I.card := by
      rw [← Finset.prod_mul_prod_compl I ε]
      have h1 : ∏ i ∈ I, ε i = ∏ _i ∈ I, (-1 : R d) :=
        Finset.prod_congr rfl (fun i hi => by simp only [hε, if_pos hi])
      have h2 : ∏ i ∈ Iᶜ, ε i = ∏ _i ∈ Iᶜ, (1 : R d) :=
        Finset.prod_congr rfl (fun i hi => by
          rw [Finset.mem_compl] at hi
          simp only [hε, if_neg hi])
      rw [h1, h2, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hshift : ∏ i : ZMod d, ell (i + 1) = ∏ i : ZMod d, ell i :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod d)) (fun i => ell i)
    have hne : (Finset.univ : Finset (ZMod d)) ≠ ∅ := Finset.univ_nonempty.ne_empty
    rw [hcomb, Finset.prod_add]
    rw [Finset.sum_eq_add_of_mem Finset.univ ∅ (Finset.mem_powerset.mpr (Finset.subset_univ _))
      (Finset.empty_mem_powerset _) hne ?_]
    · rw [Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.prod_empty, Finset.sdiff_empty,
        one_mul, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, ZMod.card, hεprod, hshift]
      ring
    · intro c _ hc
      obtain ⟨hcu, hce⟩ := hc
      have hex : ∃ i, i ∉ c ∧ i + 1 ∈ c := by
        by_contra hno
        push_neg at hno
        obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ c := by
          by_contra h
          push_neg at h
          exact hcu (Finset.eq_univ_of_forall h)
        have hall : ∀ k : ℕ, i0 + (k : ZMod d) ∉ c := by
          intro k
          induction k with
          | zero => simpa using hi0
          | succ k ih =>
            have h3 := hno _ ih
            rwa [Nat.cast_succ, ← add_assoc]
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hce
        have h4 := hall (j - i0).val
        have e : i0 + (((j - i0).val : ℕ) : ZMod d) = j := by
          rw [ZMod.natCast_zmod_val]
          ring
        rw [e] at h4
        exact h4 hj
      obtain ⟨i, hi, hi1⟩ := hex
      rw [← Finset.mul_prod_erase c _ hi1,
        ← Finset.mul_prod_erase (Finset.univ \ c) _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)]
      rw [show ∀ a b f e g : R d, (a * b * f) * (e * b * g) = (a * e) * (b * b) * f * g from
        fun a b f e g => by ring, hsqz, mul_zero, zero_mul, zero_mul]
  · rw [if_neg hIJ']
    have hns : ¬ I ⊆ J := fun hsub => hIJ' (Finset.eq_of_subset_of_card_le hsub hIJ.ge)
    obtain ⟨i, hiI, hiJ⟩ := Finset.not_subset.mp hns
    rw [← Finset.mul_prod_erase I _ hiI, ← Finset.mul_prod_erase Jᶜ _ (Finset.mem_compl.mpr hiJ)]
    have hfac : ((p : R d) * ell i - ell (i + 1)) * ((p : R d) * ell i + ell (i + 1)) = 0 := by
      have e : ((p : R d) * ell i - ell (i + 1)) * ((p : R d) * ell i + ell (i + 1)) =
          (p : R d) ^ 2 * (ell i * ell i) - ell (i + 1) * ell (i + 1) := by ring
      rw [e, hsqz, hsqz, mul_zero, sub_zero]
    rw [show ∀ a b f g : R d, (a * b) * (f * g) = (a * f) * (b * g) from
      fun a b f g => by ring, hfac, zero_mul]
