import OMAStatements.S_arxiv_2410_18008

namespace NI2410
open OMA.S_arxiv_2410_18008

theorem key (s : ℕ) (I J : Finset (Fin s)) (t τ : ℕ) :
    ∑ i : Fin s, OMA.S_arxiv_2410_18008.multiplicity J τ i * OMA.S_arxiv_2410_18008.multiplicity I t i =
      (s : ℤ) * τ * t + τ * (I.card : ℤ) + t * (J.card : ℤ) + ((I ∩ J).card : ℤ) := by
  unfold OMA.S_arxiv_2410_18008.multiplicity
  have e : ∀ i : Fin s, ((τ : ℤ) + if i ∈ J then 1 else 0) * ((t : ℤ) + if i ∈ I then 1 else 0) =
      (τ : ℤ) * t + (τ : ℤ) * (if i ∈ I then 1 else 0) + (t : ℤ) * (if i ∈ J then 1 else 0) +
        (if i ∈ I ∩ J then 1 else 0) := by
    intro i
    by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp [hI, hJ] <;> ring
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    nsmul_eq_mul]
  push_cast
  ring

end NI2410

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18008.main := by
  intro n s hs I J t τ hI hJ hLin
  have hk : OMA.S_arxiv_2410_18008.negativeIntersection n I J t τ =
      (τ : ℤ) - t + 1 - ((I \ J).card : ℤ) := by
    unfold OMA.S_arxiv_2410_18008.negativeIntersection
    rw [NI2410.key]
    have hsd := Finset.card_sdiff_add_card_inter I J
    have hJ' : (J.card : ℤ) = n - 2 * τ := by omega
    rcases Nat.lt_or_ge s (n + 3) with h | h
    · obtain ⟨rfl, rfl⟩ := hLin h
      push_cast
      omega
    · have hs3 : s = n + 3 := by omega
      subst hs3
      rw [hJ']
      push_cast
      have : ((I \ J).card : ℤ) = I.card - (I ∩ J).card := by omega
      rw [this]
      ring
  exact ⟨hk, by rw [hk]; omega⟩
