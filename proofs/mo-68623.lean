import OMAStatements.S_mo_68623

open OMA.S_mo_68623

namespace OMA.D259M68623

theorem coeff_zero {a k : ℤ} (h1 : k < 0) (h2 : a < k) {x : Laurent}
    (hx : x ∈ leftChart ⊔ rightChart a) : x k = 0 := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [Finsupp.add_apply]
  have hy0 : y k = 0 := (Finsupp.mem_supported' ℂ y).1 hy k (by
    simp only [Set.mem_Ici, not_le]
    exact h1)
  have hz0 : z k = 0 := (Finsupp.mem_supported' ℂ z).1 hz k (by
    simp only [Set.mem_Iic, not_le]
    exact h2)
  rw [hy0, hz0, add_zero]

theorem single_ne {a : ℤ} (ha : a ≤ -2) :
    (Submodule.Quotient.mk (Finsupp.single (-1 : ℤ) (1 : ℂ)) : H1 a) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have h3 := coeff_zero (k := -1) (by norm_num) (by omega) h
  simp at h3

theorem all_mem {a : ℤ} (ha : -1 ≤ a) (x : Laurent) : x ∈ leftChart ⊔ rightChart a := by
  rw [← Finsupp.filter_add_filter_not x (fun n => 0 ≤ n)]
  apply Submodule.add_mem_sup
  · rw [leftChart, Finsupp.mem_supported]
    intro n hn
    rw [Finsupp.support_filter, Finset.coe_filter] at hn
    exact Set.mem_Ici.2 hn.2
  · rw [rightChart, Finsupp.mem_supported]
    intro n hn
    rw [Finsupp.support_filter, Finset.coe_filter] at hn
    have h2 : ¬ 0 ≤ n := hn.2
    exact Set.mem_Iic.2 (by omega)

theorem H0_zero (x : H0 (-1)) : x.val = 0 := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 x.property
  ext n
  rw [Finsupp.zero_apply]
  by_cases hn : 0 ≤ n
  · exact (Finsupp.mem_supported' ℂ x.val).1 h2 n (by
      simp only [Set.mem_Iic, not_le]
      omega)
  · exact (Finsupp.mem_supported' ℂ x.val).1 h1 n (by
      simp only [Set.mem_Ici]
      exact hn)

end OMA.D259M68623

open OMA.D259M68623 in
theorem OMA.solution : type_of% @OMA.S_mo_68623.main := by
  refine ⟨?_, single_ne (by norm_num), fun a => ?_, ?_⟩
  · intro V _ d val hd hval h3
    have hle : ∀ v, 3 ≤ val v + 3 * d v := by
      intro v
      by_cases hv : d v = 0
      · have := h3 v hv
        omega
      · omega
    have hsum : ∑ v : V, 3 ≤ ∑ v, (val v + 3 * d v) := Finset.sum_le_sum (fun v _ => hle v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hsum
    have hpos : 0 < Fintype.card V := by
      rw [Fintype.card_pos_iff]
      by_contra hne
      rw [not_nonempty_iff] at hne
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hd
      exact absurd hd (by norm_num)
    omega
  · constructor
    · intro hnt
      by_contra ha
      push_neg at ha
      have hall := all_mem (a := a) (by omega)
      obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
      apply hxy
      induction x using Submodule.Quotient.induction_on with
      | H x =>
        induction y using Submodule.Quotient.induction_on with
        | H y =>
          rw [Submodule.Quotient.eq]
          exact hall _
    · intro ha
      exact ⟨⟨_, 0, single_ne ha⟩⟩
  · intro f hf
    have hmem : Finsupp.single (0 : ℤ) (1 : ℂ) ∈ leftChart ⊓ rightChart 0 :=
      Submodule.mem_inf.2 ⟨Finsupp.single_mem_supported ℂ (1 : ℂ) (Set.mem_Ici.2 le_rfl),
        Finsupp.single_mem_supported ℂ (1 : ℂ) (Set.mem_Iic.2 le_rfl)⟩
    obtain ⟨p, hp⟩ := hf ⟨Finsupp.single (0 : ℤ) (1 : ℂ), hmem⟩
    have hp0 : p = 0 := Prod.ext (Subtype.ext (H0_zero p.1)) (Subtype.ext (H0_zero p.2))
    rw [hp0, map_zero] at hp
    have h4 := congrArg (fun v : H0 0 => v.val 0) hp
    simp at h4
