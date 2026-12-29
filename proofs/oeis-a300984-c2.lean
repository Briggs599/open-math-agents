import OMAStatements.S_oeis_a300984_c2
import Mathlib

namespace OMA.oeis_a300984_c2_proof

open OMA.S_oeis_a300984_c2

theorem mem_nf (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    p ∈ (UniqueFactorizationMonoid.normalizedFactors n).toFinset := by
  rw [Multiset.mem_toFinset]
  first
  | exact (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hn).mpr
      ⟨hp.prime.irreducible, normalize_eq p, hpn⟩
  | (obtain ⟨r, hr, hassoc⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hn hp.prime.irreducible hpn
     rwa [associated_iff_eq.mp hassoc])
  | (rw [Nat.factors_eq]; exact (Nat.mem_primeFactorsList hn).mpr ⟨hp, hpn⟩)

theorem sqfSum_eq (n : ℕ) (hn : n ≠ 0) :
    squarefreeSum n = ∏ r ∈ (UniqueFactorizationMonoid.normalizedFactors n).toFinset, (1 + r) := by
  unfold squarefreeSum
  rw [Nat.sum_divisors_filter_squarefree hn, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.prod_val t

theorem two_dvd_succ (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ 1 + p := by
  obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2
  exact ⟨c + 1, by omega⟩

theorem four_dvd (n : ℕ) (hn : n ≠ 0) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpn : p ∣ n) (hqn : q ∣ n) : 4 ∣ squarefreeSum n := by
  rw [sqfSum_eq n hn]
  have hsub : ({p, q} : Finset ℕ) ⊆ (UniqueFactorizationMonoid.normalizedFactors n).toFinset :=
    Finset.insert_subset_iff.mpr ⟨mem_nf n p hn hp hpn, Finset.singleton_subset_iff.mpr
      (mem_nf n q hn hq hqn)⟩
  have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => 1 + r) hsub
  rw [Finset.prod_pair hpq] at h1
  have h2 : 2 * 2 ∣ (1 + p) * (1 + q) :=
    Nat.mul_dvd_mul (two_dvd_succ p hp hp2) (two_dvd_succ q hq hq2)
  exact dvd_trans h2 h1

theorem main_aux : PrimeShape := by
  unfold PrimeShape
  intro n hn hsq _
  have hn0 : n ≠ 0 := hn.ne'
  have key : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ∣ n → q ∣ n → p = q := by
    intro p q hp hq hp2 hq2 hpn hqn
    by_contra hpq
    have h4 := four_dvd n hn0 p q hp hq hpq hp2 hq2 hpn hqn
    have hu : IsUnit (2 : ℕ) := by
      first
      | exact hsq 2 h4
      | exact hsq 2 (by simpa using h4)
      | exact hsq 2 (by norm_num; exact h4)
    exact absurd (Nat.isUnit_iff.mp hu) (by norm_num)
  obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hm0 : m ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hm
    omega
  have hmn : m ∣ n := by
    rw [hnm]
    exact dvd_mul_left m _
  by_cases hm1 : m = 1
  · exact ⟨2, k, 0, Nat.prime_two, by rw [hnm, hm1, pow_zero]⟩
  · have hp : m.minFac.Prime := Nat.minFac_prime hm1
    have hpm : m.minFac ∣ m := Nat.minFac_dvd m
    have hodd : ∀ r : ℕ, r.Prime → r ∣ m → r ≠ 2 := by
      intro r _ hrm h2
      rw [h2] at hrm
      obtain ⟨c, hc⟩ := hm
      obtain ⟨d, hd⟩ := hrm
      omega
    have huniq : ∀ {d : ℕ}, Nat.Prime d → d ∣ m → d = m.minFac := by
      intro d hd hdm
      exact key d m.minFac hd hp (hodd d hd hdm) (hodd _ hp hpm) (dvd_trans hdm hmn)
        (dvd_trans hpm hmn)
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hm0 huniq
    exact ⟨m.minFac, k, _, hp, hnm.trans (congrArg (fun x => 2 ^ k * x) hpow)⟩

end OMA.oeis_a300984_c2_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a300984_c2.main :=
  OMA.oeis_a300984_c2_proof.main_aux
