import OMAReductions.R_oeis_a237123_R1_H1_R1

/-!
Write `W = (n+1)^2`. Expanding, the product is `∑ T ⊆ A, X^(∑ a ∈ T, (a + W))`, so a nonzero
coefficient at `n + k*W` gives `T ⊆ A` with `∑ a ∈ T, a + T.card * W = n + k*W`. As `A ⊆ [1, n]`,
`∑ a ∈ T, a ≤ n * n < W` and `n < W`, so comparing remainders and quotients mod `W` gives
`∑ a ∈ T, a = n` and `T.card = k`.
-/

theorem OMA.solution : OMA.R_oeis_a237123_R1_H1_R1.H2 := by
  intro A n k hA hc
  rw [Finset.prod_one_add, Polynomial.finset_sum_coeff] at hc
  obtain ⟨T, hT, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.coeff_X_pow] at hne
  have heq : n + k * (n + 1) ^ 2 = ∑ i ∈ T, (i + (n + 1) ^ 2) := by
    by_contra h
    rw [if_neg h] at hne
    exact hne rfl
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at heq
  have hTA : T ⊆ A := Finset.mem_powerset.1 hT
  have hcard : T.card ≤ n := by
    have h1 := Finset.card_le_card (hTA.trans hA)
    rw [Nat.card_Icc] at h1
    omega
  have hsum : ∑ i ∈ T, i ≤ T.card * n := by
    have h2 := Finset.sum_le_card_nsmul T (fun i => i) n
      (fun x hx => (Finset.mem_Icc.1 (hA (hTA hx))).2)
    rwa [smul_eq_mul] at h2
  have hW : 0 < (n + 1) ^ 2 := by positivity
  have hnW : n < (n + 1) ^ 2 := by nlinarith
  have hsW : ∑ i ∈ T, i < (n + 1) ^ 2 := by
    have : T.card * n ≤ n * n := Nat.mul_le_mul_right n hcard
    nlinarith
  generalize (n + 1) ^ 2 = W at heq hW hnW hsW
  obtain ⟨s, hs⟩ : ∃ s, ∑ i ∈ T, i = s := ⟨_, rfl⟩
  rw [hs] at heq hsW
  have hmod : n = s := by
    have e1 : (n + k * W) % W = n := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnW]
    have e2 : (s + T.card * W) % W = s := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsW]
    rw [← e1, ← e2, heq]
  have hdiv : k = T.card := by
    have e1 : (n + k * W) / W = k := by
      rw [Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hnW, Nat.zero_add]
    have e2 : (s + T.card * W) / W = T.card := by
      rw [Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hsW, Nat.zero_add]
    rw [← e1, ← e2, heq]
  exact ⟨T, hTA, hdiv.symm, hs.trans hmod.symm⟩
