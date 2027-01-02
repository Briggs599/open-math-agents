import OMAStatements.S_mo_490781_c2
import Mathlib

/-! The divisible case is an averaging argument. Cut `Fin (k * c)` into `c` blocks of size `k`.
For every permutation at least one permuted block has nonnegative sum, and by symmetry each
`k`-subset is hit equally often, so `n.choose k ≤ c * cnt n k x`. The upper bound is attained by
`(n - 1, -1, …, -1)`, and `(3, 3, -2, -2, -2)` has only three nonnegative triples. -/

namespace RR7M490781

open OMA.S_mo_490781_c2

/-- Indicator of a nonnegative partial sum. -/
noncomputable def ind {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) : ℕ :=
  if 0 ≤ ∑ i ∈ S, x i then 1 else 0

theorem cnt_eq {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    cnt n k x = ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ind x S := by
  have h : ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ind x S =
      ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
        (fun S => 0 ≤ ∑ i ∈ S, x i)).card := (Finset.card_filter _ _).symm
  rw [h]
  unfold cnt
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, true_and,
    Finset.subset_univ]

theorem transport {n : ℕ} (f : Finset (Fin n) → ℕ) (B C : Finset (Fin n))
    (h : B.card = C.card) :
    ∑ σ : Equiv.Perm (Fin n), f (B.image σ) = ∑ σ : Equiv.Perm (Fin n), f (C.image σ) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin n), B.image τ = C := by
    let e : {x // x ∈ B} ≃ {x // x ∈ C} := Finset.equivOfCardEq h
    refine ⟨e.extendSubtype, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact e.extendSubtype_mem x hx
    · rw [Finset.card_image_of_injective _ (Equiv.injective _), h]
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ (fun σ => ?_)
  have hh : B.image σ = C.image ((Equiv.mulRight τ⁻¹) σ : Equiv.Perm (Fin n)) := by
    rw [← hτ, Finset.image_image]
    exact Finset.image_congr (fun x _ => by simp)
  exact congrArg f hh

theorem double {n k : ℕ} (f : Finset (Fin n) → ℕ) (B : Finset (Fin n)) (hB : B.card = k) :
    n.choose k * ∑ σ : Equiv.Perm (Fin n), f (B.image σ) =
      Fintype.card (Equiv.Perm (Fin n)) *
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f S := by
  have h1 : ∑ C ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      ∑ σ : Equiv.Perm (Fin n), f (C.image σ) =
      n.choose k * ∑ σ : Equiv.Perm (Fin n), f (B.image σ) := by
    refine (Finset.sum_congr rfl (fun C hC => transport f C B
      ((Finset.mem_powersetCard.1 hC).2.trans hB.symm))).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have h2 : ∀ σ : Equiv.Perm (Fin n),
      ∑ C ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f (C.image σ) =
      ∑ C ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f C := by
    intro σ
    have hc : ∀ (ρ : Equiv.Perm (Fin n)) (C : Finset (Fin n)),
        C ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) →
        C.image ρ ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      intro ρ C hC
      refine Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ ρ.injective]
      exact (Finset.mem_powersetCard.1 hC).2
    refine Finset.sum_bij (fun C _ => C.image σ) (fun C hC => hc σ C hC) ?_ ?_ ?_
    · intro C _ D _ h
      exact Finset.image_injective σ.injective h
    · intro D hD
      refine ⟨D.image σ.symm, hc σ.symm D hD, ?_⟩
      show (D.image σ.symm).image σ = D
      rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
    · intro C _
      rfl
  calc n.choose k * ∑ σ : Equiv.Perm (Fin n), f (B.image σ)
      = ∑ C ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ∑ σ : Equiv.Perm (Fin n), f (C.image σ) := h1.symm
    _ = ∑ σ : Equiv.Perm (Fin n),
          ∑ C ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f (C.image σ) :=
        Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin n),
          ∑ C ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f C :=
        Finset.sum_congr rfl (fun σ _ => h2 σ)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem lower {n k c : ℕ} (e : Fin c × Fin k ≃ Fin n) (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i)
    (hc : 0 < c) : n.choose k ≤ c * cnt n k x := by
  rw [cnt_eq]
  have hB : ∀ i : Fin c, (Finset.univ.image (fun r : Fin k => e (i, r))).card = k := by
    intro i
    have hinj : Function.Injective (fun r : Fin k => e (i, r)) := by
      intro r s h
      have h' : e (i, r) = e (i, s) := h
      exact (Prod.ext_iff.1 (e.injective h')).2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hS : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin c),
      ∑ j ∈ (Finset.univ.image (fun r : Fin k => e (i, r))).image σ, x j =
        ∑ r : Fin k, x (σ (e (i, r))) := by
    intro σ i
    rw [Finset.image_image, Finset.sum_image]
    · rfl
    · intro r _ s _ h
      have h' : σ (e (i, r)) = σ (e (i, s)) := h
      exact (Prod.ext_iff.1 (e.injective (σ.injective h'))).2
  have hpos : ∀ σ : Equiv.Perm (Fin n),
      1 ≤ ∑ i : Fin c, ind x ((Finset.univ.image (fun r : Fin k => e (i, r))).image σ) := by
    intro σ
    by_contra hcon
    have hz : ∑ i : Fin c,
        ind x ((Finset.univ.image (fun r : Fin k => e (i, r))).image σ) = 0 :=
      Nat.lt_one_iff.1 (not_le.1 hcon)
    have hneg : ∀ i : Fin c, ∑ r : Fin k, x (σ (e (i, r))) < 0 := by
      intro i
      by_contra hge
      have h0 : ind x ((Finset.univ.image (fun r : Fin k => e (i, r))).image σ) = 0 :=
        Finset.sum_eq_zero_iff.1 hz i (Finset.mem_univ i)
      unfold ind at h0
      rw [hS σ i, if_pos (not_lt.1 hge)] at h0
      exact one_ne_zero h0
    have tot : ∑ i : Fin c, ∑ r : Fin k, x (σ (e (i, r))) = ∑ j, x j := by
      calc ∑ i : Fin c, ∑ r : Fin k, x (σ (e (i, r)))
          = ∑ p : Fin c × Fin k, x (σ (e p)) :=
            (Fintype.sum_prod_type (fun p : Fin c × Fin k => x (σ (e p)))).symm
        _ = ∑ j, x j := Fintype.sum_equiv (e.trans σ) _ _ (fun p => rfl)
    have hlt : ∑ i : Fin c, ∑ r : Fin k, x (σ (e (i, r))) < ∑ _i : Fin c, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hc⟩, Finset.mem_univ _⟩ (fun i _ => hneg i)
    rw [Finset.sum_const_zero] at hlt
    linarith
  have hsum : Fintype.card (Equiv.Perm (Fin n)) ≤ ∑ i : Fin c, ∑ σ : Equiv.Perm (Fin n),
      ind x ((Finset.univ.image (fun r : Fin k => e (i, r))).image σ) := by
    rw [Finset.sum_comm]
    calc Fintype.card (Equiv.Perm (Fin n)) = ∑ _σ : Equiv.Perm (Fin n), 1 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun σ _ => hpos σ)
  have hmul : n.choose k * ∑ i : Fin c, ∑ σ : Equiv.Perm (Fin n),
      ind x ((Finset.univ.image (fun r : Fin k => e (i, r))).image σ) =
      c * (Fintype.card (Equiv.Perm (Fin n)) *
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ind x S) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl (fun i _ => double (ind x) _ (hB i))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hP : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
  refine Nat.le_of_mul_le_mul_left ?_ hP
  calc Fintype.card (Equiv.Perm (Fin n)) * n.choose k
      = n.choose k * Fintype.card (Equiv.Perm (Fin n)) := Nat.mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hsum
    _ = _ := hmul
    _ = _ := Nat.mul_left_comm _ _ _

theorem upper {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : A n k ≤ (n - 1).choose (k - 1) := by
  have hn : 0 < n := by omega
  obtain ⟨z, -⟩ : ∃ z : Fin n, z = z := ⟨⟨0, hn⟩, rfl⟩
  obtain ⟨x, hxdef⟩ : ∃ x : Fin n → ℝ, x = fun i => (if i = z then (n : ℝ) else 0) - 1 :=
    ⟨_, rfl⟩
  have sumx : ∀ S : Finset (Fin n),
      ∑ i ∈ S, x i = (if z ∈ S then (n : ℝ) else 0) - (S.card : ℝ) := by
    intro S
    rw [hxdef]
    simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have h0 : 0 ≤ ∑ i, x i := by
    rw [sumx]
    simp
  have h1 : A n k ≤ cnt n k x := by
    unfold A
    exact Nat.sInf_le ⟨x, h0, rfl⟩
  refine h1.trans ?_
  have hcard : (Finset.powersetCard (k - 1) ((Finset.univ : Finset (Fin n)).erase z)).card =
      (n - 1).choose (k - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have key : ∀ S : Finset (Fin n), S.card = k ∧ 0 ≤ ∑ i ∈ S, x i → z ∈ S := by
    rintro S ⟨hS, h⟩
    by_contra hz
    rw [sumx, if_neg hz, hS] at h
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [← hcard]
  unfold cnt
  apply Finset.card_le_card_of_injOn (fun S => S.erase z)
  · intro S hS
    have hS' := (Finset.mem_filter.1 (Finset.mem_coe.1 hS)).2
    refine Finset.mem_coe.2 (Finset.mem_powersetCard.2
      ⟨Finset.erase_subset_erase _ (Finset.subset_univ S), ?_⟩)
    show (S.erase z).card = k - 1
    rw [Finset.card_erase_of_mem (key S hS'), hS'.1]
  · intro S hS T hT h
    have hS' := key S (Finset.mem_filter.1 (Finset.mem_coe.1 hS)).2
    have hT' := key T (Finset.mem_filter.1 (Finset.mem_coe.1 hT)).2
    have h' : S.erase z = T.erase z := h
    calc S = insert z (S.erase z) := (Finset.insert_erase hS').symm
      _ = insert z (T.erase z) := by rw [h']
      _ = T := Finset.insert_erase hT'

theorem choose_id {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    n * (n - 1).choose (k - 1) = n.choose k * k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact Nat.add_one_mul_choose_eq n' k'

theorem divisible {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) (hd : k ∣ n) :
    A n k = (n - 1).choose (k - 1) := by
  apply le_antisymm (upper hk (Nat.le_of_dvd hn hd))
  obtain ⟨c, hc⟩ := hd
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, Nat.mul_zero] at hc
      omega
    · exact h
  unfold A
  apply le_csInf
  · exact ⟨_, fun _ => 0, by simp, rfl⟩
  · rintro m ⟨x, hx, rfl⟩
    have h := lower (finProdFinEquiv.trans (finCongr ((Nat.mul_comm c k).trans hc.symm)))
      x hx hc0
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hk hc0)
    calc k * c * (n - 1).choose (k - 1) = n * (n - 1).choose (k - 1) := by rw [← hc]
      _ = n.choose k * k := choose_id hk hn
      _ ≤ (c * cnt n k x) * k := Nat.mul_le_mul_right k h
      _ = k * c * cnt n k x := by ring

/-- The vector `(3, 3, -2, -2, -2)`. -/
def y5 : Fin 5 → ℤ := ![3, 3, -2, -2, -2]

theorem five : A 5 3 < (5 - 5 / 3).choose 3 := by
  have hs : ∀ S : Finset (Fin 5), ∑ i ∈ S, (y5 i : ℝ) = ((∑ i ∈ S, y5 i : ℤ) : ℝ) := by
    intro S
    exact (Int.cast_sum S y5).symm
  have h0 : 0 ≤ ∑ i, (y5 i : ℝ) := by
    rw [hs]
    have : (0 : ℤ) ≤ ∑ i, y5 i := by decide +kernel
    exact_mod_cast this
  have h1 : A 5 3 ≤ cnt 5 3 (fun i => (y5 i : ℝ)) := by
    unfold A
    exact Nat.sInf_le ⟨fun i => (y5 i : ℝ), h0, rfl⟩
  have h2 : cnt 5 3 (fun i => (y5 i : ℝ)) = ((Finset.univ : Finset (Finset (Fin 5))).filter
      (fun S => S.card = 3 ∧ 0 ≤ ∑ i ∈ S, y5 i)).card := by
    unfold cnt
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hs S]
    exact and_congr_right (fun _ => Int.cast_nonneg_iff)
  have h3 : ((Finset.univ : Finset (Finset (Fin 5))).filter
      (fun S => S.card = 3 ∧ 0 ≤ ∑ i ∈ S, y5 i)).card < (5 - 5 / 3).choose 3 := by
    decide +kernel
  exact lt_of_le_of_lt (h1.trans h2.le) h3

end RR7M490781

theorem OMA.solution : type_of% @OMA.S_mo_490781_c2.main :=
  ⟨fun _ _ hk hn hd => RR7M490781.divisible hk hn hd,
    fun _ _ hk hkn => RR7M490781.upper hk hkn, RR7M490781.five⟩
