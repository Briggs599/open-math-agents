import OMAStatements.S_arxiv_1808_05851

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05851.main := by
  intro K V _ _ _ _ p m _ hp hm ω hAlt hω
  have hsumc : ∀ v : V, ∑ _i : Fin m, v = (m : K) • v := by
    intro v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K]
  constructor
  · intro hP hdvd
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h0 := hP (fun _ => v)
      (by
        show ∑ _i : Fin m, v = 0
        rw [hsumc, (CharP.cast_eq_zero_iff K p m).mpr hdvd, zero_smul])
      (fun y hy => by
        show ∑ i, ω v (y i) = 0
        rw [← map_sum, hy, map_zero])
    exact hv (congrFun h0 ⟨0, hm⟩)
  · intro hpm x hx hy
    have hm0 : (m : K) ≠ 0 := fun h => hpm ((CharP.cast_eq_zero_iff K p m).mp h)
    have hsingle : ∀ (i : Fin m) (v : V), ∑ k, ω (x k) (Pi.single (M := fun _ => V) i v k) = ω (x i) v := by
      intro i v
      rw [Fintype.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro k hk
        first
          | rw [Pi.single_eq_of_ne hk, map_zero]
          | rw [Pi.single_eq_of_ne' hk, map_zero]
          | simp [hk]
    have hdiff : ∀ i j, x i = x j := by
      intro i j
      have h1 : ∀ v, ω (x i - x j) v = 0 := by
        intro v
        have h2 := hy (Pi.single i v - Pi.single j v) (by simp [Finset.sum_sub_distrib])
        simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib, hsingle] at h2
        rw [map_sub, LinearMap.sub_apply]
        exact h2
      have h3 : x i - x j = 0 := by
        first
          | exact hω _ h1
          | exact hω.1 _ h1
      exact sub_eq_zero.mp h3
    have h4 : (m : K) • x ⟨0, hm⟩ = 0 := by
      rw [← hsumc, ← hx]
      exact Finset.sum_congr rfl (fun i _ => (hdiff i ⟨0, hm⟩).symm)
    have h5 : x ⟨0, hm⟩ = 0 := by
      rw [← one_smul K (x ⟨0, hm⟩), ← inv_mul_cancel₀ hm0, mul_smul, h4, smul_zero]
    funext i
    exact (hdiff i ⟨0, hm⟩).trans h5
