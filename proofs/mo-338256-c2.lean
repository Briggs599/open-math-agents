import OMAStatements.S_mo_338256_c2
import Mathlib

namespace OMA.mo_338256_c2_disproof

open OMA.S_mo_338256_c2

/-! The set `N = {1, 3, 5}` satisfies both closure conditions, but it is not `N_U` for any variety:
a group `G` of order 15 has a normal Sylow 5-subgroup `P` (index 3) and a normal Sylow 3-subgroup `Q`
(index 5) with `P ⊓ Q = ⊥`. If all groups of orders 3 and 5 satisfy a law `w`, then for every
assignment `f` the value `w(f)` maps to `1` in `G ⧸ P` and in `G ⧸ Q`, so it lies in `P ⊓ Q = ⊥`.
Hence `15 ∈ N_U` whenever `3, 5 ∈ N_U`. -/

/-- Evaluation of words commutes with group homomorphisms. -/
theorem lift_comp {G H : Type} [Group G] [Group H] (ψ : G →* H) (f : ℕ → G)
    (w : FreeGroup ℕ) : ψ (FreeGroup.lift f w) = FreeGroup.lift (ψ ∘ f) w := by
  have h : ψ.comp (FreeGroup.lift f) = FreeGroup.lift (ψ ∘ f) :=
    FreeGroup.ext_hom _ _ (fun a => by simp)
  exact DFunLike.congr_fun h w

/-- In a group of order `15 = p * q` (with the stated arithmetic side conditions), a Sylow
`p`-subgroup is normal, of order `p` and of index `q`. -/
theorem normal_sylow (G : Type) [Group G] (hG : Nat.card G = 15) (p q : ℕ) (hp : p.Prime)
    (hpq : p * q = 15) (hsq : ¬ p ^ 2 ∣ p * q)
    (hcount : ∀ c : ℕ, c ∣ q → c % p = 1 % p → c = 1) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = p ∧ P.index = q := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  haveI : Finite (Sylow p G) :=
    Finite.of_injective (fun P : Sylow p G => ((P : Subgroup G) : Set G))
      (fun P Q h => Sylow.ext (SetLike.coe_injective h))
  obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow p G))
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have h1 : p ∣ Nat.card (P : Subgroup G) :=
    P.dvd_card_of_dvd_card (by rw [hG, ← hpq]; exact Dvd.intro q rfl)
  have h2 : Nat.card (P : Subgroup G) ∣ p * q := by
    rw [hpq, ← hG]
    exact Subgroup.card_subgroup_dvd_card _
  rw [hn] at h1 h2
  have hn1 : n = 1 := by
    rcases le_or_gt 2 n with h | h
    · exact absurd ((pow_dvd_pow p h).trans h2) hsq
    · interval_cases n
      · rw [pow_zero, Nat.dvd_one] at h1
        exact absurd h1 hp.one_lt.ne'
      · rfl
  have hcard : Nat.card (P : Subgroup G) = p := by
    rw [hn, hn1, pow_one]
  have hidx : (P : Subgroup G).index = q := by
    have h3 := (P : Subgroup G).index_mul_card
    rw [hcard, hG, ← hpq, mul_comm p q] at h3
    exact Nat.eq_of_mul_eq_mul_right hp.pos h3
  have hdvd : Nat.card (Sylow p G) ∣ q := by
    rw [← hidx]
    exact P.card_dvd_index
  have hc : Nat.card (Sylow p G) = 1 := hcount _ hdvd (card_sylow_modEq_one p G)
  haveI : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hc).1
  exact ⟨P, P.normal_of_subsingleton, hcard, hidx⟩

/-- If every group of order 3 and every group of order 5 satisfies the laws `W`, so does every
group of order 15. -/
theorem fifteen_mem (W : Set (FreeGroup ℕ)) (h3 : 3 ∈ orderSet W) (h5 : 5 ∈ orderSet W) :
    15 ∈ orderSet W := by
  simp only [orderSet, InVariety, Set.mem_setOf_eq] at h3 h5 ⊢
  obtain ⟨-, h3⟩ := h3
  obtain ⟨-, h5⟩ := h5
  refine ⟨by norm_num, ?_⟩
  intro G _ hG w hw f
  obtain ⟨P, hPn, -, hPi⟩ := normal_sylow G hG 5 3 Nat.prime_five (by norm_num) (by decide)
    (by
      intro c hc hm
      have hc3 := Nat.le_of_dvd (by norm_num) hc
      interval_cases c <;> omega)
  obtain ⟨Q, hQn, -, hQi⟩ := normal_sylow G hG 3 5 Nat.prime_three (by norm_num) (by decide)
    (by
      intro c hc hm
      have hc5 := Nat.le_of_dvd (by norm_num) hc
      interval_cases c <;> omega)
  haveI := hPn
  haveI := hQn
  have hx1 : FreeGroup.lift f w ∈ P := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    exact (lift_comp (QuotientGroup.mk' P) f w).trans (h3 (G ⧸ P) hPi w hw _)
  have hx2 : FreeGroup.lift f w ∈ Q := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    exact (lift_comp (QuotientGroup.mk' Q) f w).trans (h5 (G ⧸ Q) hQi w hw _)
  have hcop : Nat.card (P ⊓ Q : Subgroup G) = 1 := by
    have d1 : Nat.card (P ⊓ Q : Subgroup G) ∣ Nat.card P :=
      Subgroup.card_dvd_of_le inf_le_left
    have d2 : Nat.card (P ⊓ Q : Subgroup G) ∣ Nat.card Q :=
      Subgroup.card_dvd_of_le inf_le_right
    have e1 : Nat.card P * 3 = 15 := by rw [← hPi, ← hG]; exact P.card_mul_index
    have e2 : Nat.card Q * 5 = 15 := by rw [← hQi, ← hG]; exact Q.card_mul_index
    have hP5 : Nat.card P = 5 := by omega
    have hQ3 : Nat.card Q = 3 := by omega
    rw [hP5] at d1
    rw [hQ3] at d2
    exact Nat.eq_one_of_dvd_coprimes (by norm_num) d1 d2
  have hbot : P ⊓ Q = ⊥ := Subgroup.card_eq_one.mp hcop
  have hx : FreeGroup.lift f w ∈ P ⊓ Q := ⟨hx1, hx2⟩
  rw [hbot] at hx
  exact Subgroup.mem_bot.mp hx

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_338256_c2.main) := by
  intro h
  obtain ⟨W, hW⟩ := h {1, 3, 5} ⟨1, by simp⟩
    (by
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      omega)
    (by
      intro a ha b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · left
        exact Nat.dvd_one.mp hb
      · rcases Nat.prime_three.eq_one_or_self_of_dvd b hb with h' | h'
        · left; exact h'
        · right; left; exact h'
      · rcases Nat.prime_five.eq_one_or_self_of_dvd b hb with h' | h'
        · left; exact h'
        · right; right; exact h')
    (by
      rintro ⟨n, hn, hk⟩
      have h1 := hk 1
      have h2 := hk 2
      simp only [pow_one, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      exfalso
      rcases h1 with rfl | rfl | rfl
      · omega
      · norm_num at h2
      · norm_num at h2)
  have h3 : 3 ∈ orderSet W := by rw [← hW]; simp
  have h5 : 5 ∈ orderSet W := by rw [← hW]; simp
  have h15 := fifteen_mem W h3 h5
  rw [← hW] at h15
  simp at h15

end OMA.mo_338256_c2_disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338256_c2.main) :=
  OMA.mo_338256_c2_disproof.disproof_aux
