import OMAStatements.S_mo_428067_c2
import Mathlib

/-!
Split `Pow(a) = {b | b ∈ ⟨a⟩ ∨ a ∈ ⟨b⟩}` by the cyclic subgroup `⟨b⟩`: `b ∈ Pow(a)` iff `⟨b⟩` is
comparable with `⟨a⟩`, and a cyclic `H` has exactly `φ |H|` generators (elements of `H` of order
`|H|`). In a cyclic group, `b ∈ ⟨a⟩ ↔ ord b ∣ ord a` (the `ord a` solutions of `x ^ ord a = 1`
are exactly `⟨a⟩`), so splitting by `ord b` instead gives the divisor sum.
-/

namespace MH1C

open Subgroup OMA.S_mo_428067_c2

open Classical in
theorem gens {G : Type} [Group G] [Fintype G] (H : Subgroup G) [IsCyclic H] :
    (Finset.univ.filter (fun b : G => zpowers b = H)).card = Nat.totient (Nat.card H) := by
  have key := IsCyclic.card_orderOf_eq_totient (α := H) (d := Nat.card H)
    (by simp [Nat.card_eq_fintype_card])
  rw [← key]
  symm
  apply Finset.card_bij (fun (x : H) _ => (x : G))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    apply Subgroup.eq_of_le_of_card_ge
    · exact (Subgroup.zpowers_le).mpr x.2
    · exact (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx] :
        Nat.card (zpowers (x : G)) = Nat.card H).ge
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hbH : b ∈ H := by
      rw [← hb]
      exact mem_zpowers b
    refine ⟨⟨b, hbH⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc orderOf (⟨b, hbH⟩ : H) = orderOf b := (Subgroup.orderOf_coe ⟨b, hbH⟩).symm
      _ = Nat.card (zpowers b) := (Nat.card_zpowers b).symm
      _ = Nat.card H := by rw [hb]

theorem part1 {G : Type} [Group G] [Finite G] (a : G) :
    (powerNeighbors a).ncard = ∑ H ∈ comparableCyclic a, Nat.totient (Nat.card H) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  have hmem : ∀ H : Subgroup G, H ∈ comparableCyclic a ↔
      (IsCyclic H ∧ (H ≤ zpowers a ∨ zpowers a ≤ H)) := by
    intro H
    simp only [comparableCyclic, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have hset : powerNeighbors a =
      ↑(Finset.univ.filter (fun b : G => b ∈ zpowers a ∨ a ∈ zpowers b)) := by
    ext b
    simp only [powerNeighbors, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hset, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise (f := fun b : G => zpowers b) (t := comparableCyclic a)]
  · apply Finset.sum_congr rfl
    intro H hH
    obtain ⟨hcyc, hcomp⟩ := (hmem H).mp hH
    haveI := hcyc
    have hfib : (Finset.univ.filter (fun b : G => b ∈ zpowers a ∨ a ∈ zpowers b)).filter
        (fun b => zpowers b = H) = Finset.univ.filter (fun b : G => zpowers b = H) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hb
        refine ⟨?_, hb⟩
        rcases hcomp with hle | hge
        · left
          apply hle
          rw [← hb]
          exact mem_zpowers b
        · right
          rw [hb]
          exact hge (mem_zpowers a)
    rw [hfib]
    convert gens H
  · intro b hb
    show zpowers b ∈ comparableCyclic a
    rw [hmem]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb
    refine ⟨inferInstance, ?_⟩
    rcases hb with h | h
    · left
      exact (Subgroup.zpowers_le).mpr h
    · right
      exact (Subgroup.zpowers_le).mpr h

theorem memZ {G : Type} [Group G] [Fintype G] [IsCyclic G] (a b : G)
    (h : orderOf b ∣ orderOf a) : b ∈ zpowers a := by
  classical
  have hn : 0 < orderOf a := orderOf_pos a
  have hZT : (Finset.univ.filter (fun x : G => x ∈ zpowers a)) ⊆
      (Finset.univ.filter (fun x : G => x ^ orderOf a = 1)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers hx)
  have hZc : (Finset.univ.filter (fun x : G => x ∈ zpowers a)).card = orderOf a := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_zpowers a
  have hT := IsCyclic.card_pow_eq_one_le (α := G) hn
  have heq := Finset.eq_of_subset_of_card_le hZT (by rw [hZc]; exact hT)
  have hb : b ∈ Finset.univ.filter (fun x : G => x ^ orderOf a = 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact orderOf_dvd_iff_pow_eq_one.mp h
  rw [← heq] at hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  exact hb

theorem part2 {G : Type} [Group G] [Finite G] (a : G) (hc : IsCyclic G) :
    (powerNeighbors a).ncard =
      ∑ d ∈ (Nat.card G).divisors with d ∣ orderOf a ∨ orderOf a ∣ d, Nat.totient d := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI := hc
  have hiff : ∀ b : G, (b ∈ zpowers a ∨ a ∈ zpowers b) ↔
      (orderOf b ∣ orderOf a ∨ orderOf a ∣ orderOf b) := by
    intro b
    constructor
    · rintro (h | h)
      · exact Or.inl (orderOf_dvd_of_mem_zpowers h)
      · exact Or.inr (orderOf_dvd_of_mem_zpowers h)
    · rintro (h | h)
      · exact Or.inl (memZ a b h)
      · exact Or.inr (memZ b a h)
  have hset : powerNeighbors a = ↑(Finset.univ.filter
      (fun b : G => orderOf b ∣ orderOf a ∨ orderOf a ∣ orderOf b)) := by
    ext b
    simp only [powerNeighbors, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff b
  rw [hset, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise (f := fun b : G => orderOf b)
      (t := (Nat.card G).divisors.filter (fun d => d ∣ orderOf a ∨ orderOf a ∣ d))]
  · apply Finset.sum_congr rfl
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdG, _⟩, hdc⟩ := hd
    have hfib : (Finset.univ.filter
        (fun b : G => orderOf b ∣ orderOf a ∨ orderOf a ∣ orderOf b)).filter
        (fun b => orderOf b = d) = Finset.univ.filter (fun b : G => orderOf b = d) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hb
        refine ⟨?_, hb⟩
        rw [hb]
        exact hdc
    rw [hfib]
    exact IsCyclic.card_orderOf_eq_totient (by rw [← Nat.card_eq_fintype_card]; exact hdG)
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨orderOf_dvd_natCard b, Nat.card_pos.ne'⟩, hb⟩

theorem mainProof : ∀ (G : Type) [Group G] [Finite G] (a : G),
    (powerNeighbors a).ncard =
      ∑ H ∈ comparableCyclic a, Nat.totient (Nat.card H) ∧
    (IsCyclic G → (powerNeighbors a).ncard =
      ∑ d ∈ (Nat.card G).divisors with d ∣ orderOf a ∨ orderOf a ∣ d,
        Nat.totient d) := by
  intro G _ _ a
  exact ⟨part1 a, fun hc => part2 a hc⟩

end MH1C

theorem OMA.solution : type_of% @OMA.S_mo_428067_c2.main :=
  MH1C.mainProof
