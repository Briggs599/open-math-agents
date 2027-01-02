import OMAReductions.R_oeis_a237123_R1_H1_R1

/-!
If `S` is a set of primes, `m.primeFactors ⊆ S` and `a = m * ∏ p ∈ S, p`, then
`a.primeFactors = S` and `φ a = m * ∏ p ∈ S, (p - 1)` (Mathlib's product formula for `φ`).
Forward: take `S = a.primeFactors`, `m = a / ∏ p ∈ S, p`.
-/

namespace A237123Step

theorem prod_pf (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  have hP : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hS p hp).pos)
  ext q
  rw [Nat.mem_primeFactors_of_ne_zero hP.ne']
  constructor
  · rintro ⟨hq, hdvd⟩
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finset_prod_iff hq.prime (fun p : ℕ => p)).1 hdvd
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq (hS p hp)).1 hqp
    rw [this]
    exact hp
  · intro hq
    exact ⟨hS q hq, Finset.dvd_prod_of_mem (fun p : ℕ => p) hq⟩

theorem tot (a m : ℕ) (S : Finset ℕ) (ha : 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hsub : m.primeFactors ⊆ S) (hA : a = m * ∏ p ∈ S, p) :
    a.totient = m * ∏ p ∈ S, (p - 1) := by
  have hP : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hS p hp).pos)
  have hm : m ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hA
    omega
  have hpf : a.primeFactors = S := by
    rw [hA, Nat.primeFactors_mul hm hP.ne', prod_pf S hS]
    exact Finset.union_eq_right.mpr hsub
  rw [Nat.totient_eq_div_primeFactors_mul, hpf, hA, Nat.mul_div_cancel _ hP]

end A237123Step

theorem OMA.solution : OMA.R_oeis_a237123_R1_H1_R1.H1 := by
  intro a k ha
  constructor
  · rintro ⟨t, ht⟩
    have hdvd : (∏ p ∈ a.primeFactors, p) ∣ a := Nat.prod_primeFactors_dvd a
    have hA : a = a / (∏ p ∈ a.primeFactors, p) * ∏ p ∈ a.primeFactors, p :=
      (Nat.div_mul_cancel hdvd).symm
    have hS : ∀ p ∈ a.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hsub : (a / ∏ p ∈ a.primeFactors, p).primeFactors ⊆ a.primeFactors :=
      Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) ha.ne'
    refine ⟨a.primeFactors, a / ∏ p ∈ a.primeFactors, p, t, hS, hsub, hA, ?_⟩
    rw [← A237123Step.tot a _ a.primeFactors ha hS hsub hA]
    exact ht
  · rintro ⟨S, m, t, hS, hsub, hA, ht⟩
    exact ⟨t, (A237123Step.tot a m S ha hS hsub hA).trans ht⟩
