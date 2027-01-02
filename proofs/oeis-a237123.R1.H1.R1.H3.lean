import OMAReductions.R_oeis_a237123_R1_H1_R1

/-!
Sort `T` by its order embedding `Fin k ↪o ℕ`: it is strictly monotone, takes values in `T`,
and is a bijection onto `T`, so the two sums agree.
-/

theorem OMA.solution : OMA.R_oeis_a237123_R1_H1_R1.H3 := by
  intro T k ht
  refine ⟨fun i => T.orderEmbOfFin ht i, (T.orderEmbOfFin ht).strictMono,
    fun i => T.orderEmbOfFin_mem ht i, ?_⟩
  refine Finset.sum_bij (fun i _ => T.orderEmbOfFin ht i) (fun i _ => T.orderEmbOfFin_mem ht i)
    (fun i _ j _ h => (T.orderEmbOfFin ht).injective h) (fun b hb => ?_) (fun i _ => rfl)
  have hr : b ∈ Set.range (T.orderEmbOfFin ht) := by
    rw [Finset.range_orderEmbOfFin]
    exact hb
  obtain ⟨i, hi⟩ := hr
  exact ⟨i, Finset.mem_univ _, hi⟩
