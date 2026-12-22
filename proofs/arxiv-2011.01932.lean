import OMAStatements.S_arxiv_2011_01932

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_01932.main := by
  intro D h v hD hh hv0 hhd hvd
  have hvc : ContinuousOn v (Ici 0) := fun t ht => (hvd t ht).continuousWithinAt
  have hhc : ContinuousOn h (Ici 0) := fun t ht => (hhd t ht).continuousWithinAt
  have hvle : ∀ t ∈ Ici (0 : ℝ), v t ≤ 0 := by
    intro t1 ht1
    by_contra hpos
    push_neg at hpos
    have hvc1 : ContinuousOn v (Icc 0 t1) := hvc.mono Icc_subset_Ici_self
    have hSc : IsClosed (Icc 0 t1 ∩ v ⁻¹' Iic 0) :=
      hvc1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have h0S : (0 : ℝ) ∈ Icc 0 t1 ∩ v ⁻¹' Iic 0 := ⟨⟨le_refl 0, ht1⟩, hv0.le⟩
    have hbdd : BddAbove (Icc 0 t1 ∩ v ⁻¹' Iic 0) := ⟨t1, fun x hx => hx.1.2⟩
    have hmem := hSc.csSup_mem ⟨0, h0S⟩ hbdd
    have ht0nn : 0 ≤ sSup (Icc 0 t1 ∩ v ⁻¹' Iic 0) := le_csSup hbdd h0S
    have hvt0 : v (sSup (Icc 0 t1 ∩ v ⁻¹' Iic 0)) ≤ 0 := hmem.2
    have ht0le : sSup (Icc 0 t1 ∩ v ⁻¹' Iic 0) ≤ t1 := hmem.1.2
    have hanti : AntitoneOn v (Icc (sSup (Icc 0 t1 ∩ v ⁻¹' Iic 0)) t1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (hvc.mono (fun x hx => le_trans ht0nn hx.1)) (f' := fun x => -(D (h x)) * v x)
      · intro x hx
        rw [interior_Icc] at hx ⊢
        exact (hvd x (le_trans ht0nn hx.1.le)).mono (fun y hy => le_trans ht0nn hy.1.le)
      · intro x hx
        rw [interior_Icc] at hx
        have hxnn : (0 : ℝ) ≤ x := le_trans ht0nn hx.1.le
        have hvx : 0 < v x := by
          by_contra hc
          push_neg at hc
          have hxS : x ∈ Icc 0 t1 ∩ v ⁻¹' Iic 0 := ⟨⟨hxnn, hx.2.le⟩, hc⟩
          have := le_csSup hbdd hxS
          linarith [hx.1]
        have hDx : 0 ≤ D (h x) := hD (h x) (hh x hxnn)
        show -(D (h x)) * v x ≤ 0
        nlinarith
    have := hanti ⟨le_refl _, ht0le⟩ ⟨ht0le, le_refl t1⟩ ht0le
    linarith
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hhc (f' := v)
  · intro x hx
    rw [interior_Ici] at hx ⊢
    exact (hhd x (Set.mem_Ici.2 (le_of_lt hx))).mono (fun y hy => Set.mem_Ici.2 (le_of_lt hy))
  · intro x hx
    rw [interior_Ici] at hx
    exact hvle x (Set.mem_Ici.2 (le_of_lt hx))
