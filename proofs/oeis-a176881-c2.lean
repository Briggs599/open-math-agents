import OMAStatements.S_oeis_a176881_c2
import Mathlib

/-!
Given Polignac's conjecture for `2k`, there are infinitely many primes `q` with `q + 2k` prime.
Each such `q` gives the product `m = q (q + 2k)` of two distinct primes; by unique factorisation
its difference is `2k`, and `m` is the term of index `count IsDistinctSemiprime m`. Different `q`
give different `m` and hence different indices, so `2k` occurs at infinitely many indices.
-/

namespace HB67A176881

open OMA.S_oeis_a176881_c2

theorem uniq (q p q' p' : ℕ) (hq : q.Prime) (hp : p.Prime) (hq' : q'.Prime)
    (h1 : q < p) (h2 : q' < p') (h : q * p = q' * p') : q' = q ∧ p' = p := by
  have hd : q' ∣ q * p := ⟨p', h⟩
  rcases (Nat.Prime.dvd_mul hq').mp hd with hd | hd
  · have e : q' = q := (Nat.prime_dvd_prime_iff_eq hq' hq).mp hd
    rw [e] at h
    exact ⟨e, (Nat.eq_of_mul_eq_mul_left hq.pos h).symm⟩
  · have e : q' = p := (Nat.prime_dvd_prime_iff_eq hq' hp).mp hd
    rw [← e] at h
    have e2 : q = p' := Nat.eq_of_mul_eq_mul_left hq'.pos (by rw [mul_comm q' q]; exact h)
    exfalso
    omega

theorem diff_eq (q k : ℕ) (hk : 1 ≤ k) (hq : q.Prime) (hq2 : (q + 2 * k).Prime) :
    semiprimeDiff (q * (q + 2 * k)) = 2 * k := by
  have hS : IsDistinctSemiprime (q * (q + 2 * k)) := ⟨q, q + 2 * k, hq, hq2, by omega, rfl⟩
  unfold semiprimeDiff
  rw [dif_pos hS]
  show hS.choose_spec.choose - hS.choose = 2 * k
  obtain ⟨h1, h2, h3, h4⟩ := hS.choose_spec.choose_spec
  obtain ⟨e1, e2⟩ := uniq q (q + 2 * k) _ _ hq hq2 h1 (by omega) h3 h4
  omega

theorem main' : PolignacConjecture → ∀ k : ℕ, 1 ≤ k → {n : ℕ | a n = 2 * k}.Infinite := by
  classical
  intro hP k hk
  have hQ := hP k hk
  refine Set.infinite_of_injOn_mapsTo
    (f := fun q => Nat.count IsDistinctSemiprime (q * (q + 2 * k))) ?_ ?_ hQ
  · intro q1 hq1 q2 hq2 heq
    have hS1 : IsDistinctSemiprime (q1 * (q1 + 2 * k)) :=
      ⟨q1, q1 + 2 * k, hq1.1, hq1.2.1, by omega, rfl⟩
    have hS2 : IsDistinctSemiprime (q2 * (q2 + 2 * k)) :=
      ⟨q2, q2 + 2 * k, hq2.1, hq2.2.1, by omega, rfl⟩
    have hm : q1 * (q1 + 2 * k) = q2 * (q2 + 2 * k) := Nat.count_injective hS1 hS2 heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : q1 * (q1 + 2 * k) < q2 * (q2 + 2 * k) := Nat.mul_lt_mul_of_lt_of_lt h (by omega)
      omega
    · have : q2 * (q2 + 2 * k) < q1 * (q1 + 2 * k) := Nat.mul_lt_mul_of_lt_of_lt h (by omega)
      omega
  · intro q hq
    have hS : IsDistinctSemiprime (q * (q + 2 * k)) := ⟨q, q + 2 * k, hq.1, hq.2.1, by omega, rfl⟩
    show semiprimeDiff (Nat.nth IsDistinctSemiprime
      (Nat.count IsDistinctSemiprime (q * (q + 2 * k)))) = 2 * k
    rw [Nat.nth_count hS]
    exact diff_eq q k hk hq.1 hq.2.1

end HB67A176881

theorem OMA.solution : type_of% @OMA.S_oeis_a176881_c2.main :=
  HB67A176881.main'
