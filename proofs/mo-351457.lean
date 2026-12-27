import OMAStatements.S_mo_351457
import Mathlib

/-!
Proof of `mo-351457`.

For a prime `p`, `gcd p (S p)` divides `p`, so `1 < gcd p (S p)` is equivalent to `p ∣ S p`.
The finite search therefore runs over the divisibility condition alone and needs no primality
test inside the decision procedure. A prime `p ≥ 5` satisfies `p % 6 = 1` or `p % 6 = 5`, so the
search is restricted to those two residue classes (`p = 2` and `p = 3` are treated separately),
and the sum of remainders is evaluated through the fold `Sfast`, which is proved equal to the
statement's `Finset.Icc` sum. The eleven natural numbers `p ≤ 2161` with `p ∣ S p` are
`0, 1, 2, 8, 11, 17, 63, 180, 259, 818, 2161`, of which `2, 11, 17, 2161` are the prime ones; in
the two residue classes searched below they are `1, 259, 2161` and `11, 17`.
-/

namespace OMA.mo351457_proof

open OMA.S_mo_351457

/-- A fold computing `∑ i < k, n % (i + 1)`, that is `S n` when `k = n`. -/
def Sfast (n k : ℕ) : ℕ := (List.range k).foldl (fun acc i => acc + n % (i + 1)) 0

theorem Sfast_succ (n k : ℕ) : Sfast n (k + 1) = Sfast n k + n % (k + 1) := by
  simp [Sfast, List.range_succ]

theorem sum_Icc_eq_Sfast (n : ℕ) :
    ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, n % j = Sfast n k
  | 0 => by simp [Sfast, show Finset.Icc 1 0 = (∅ : Finset ℕ) from by decide]
  | k + 1 => by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), sum_Icc_eq_Sfast n k, Sfast_succ]

theorem S_eq (n : ℕ) : S n = Sfast n n := sum_Icc_eq_Sfast n n

theorem key1a : ∀ p ≤ 1081, p % 6 = 1 → p ∣ Sfast p p → p = 1 ∨ p = 259 := by
  decide +kernel

theorem key1b : ∀ p ≤ 2161, 1081 < p → p % 6 = 1 → p ∣ Sfast p p → p = 2161 := by
  decide +kernel

theorem key5a : ∀ p ≤ 1081, p % 6 = 5 → p ∣ Sfast p p → p = 11 ∨ p = 17 := by
  decide +kernel

theorem key5b : ∀ p ≤ 2161, 1081 < p → p % 6 = 5 → ¬ p ∣ Sfast p p := by
  decide +kernel

theorem dvd_two : (2 : ℕ) ∣ Sfast 2 2 := by decide +kernel

theorem dvd_eleven : (11 : ℕ) ∣ Sfast 11 11 := by decide +kernel

theorem dvd_seventeen : (17 : ℕ) ∣ Sfast 17 17 := by decide +kernel

theorem dvd_big : (2161 : ℕ) ∣ Sfast 2161 2161 := by decide +kernel

theorem three_not_dvd : ¬ (3 : ℕ) ∣ Sfast 3 3 := by decide +kernel

/-- For `1 < p` with `p ∣ S p`, the gcd condition of the problem holds. -/
theorem gcd_gt_one {p : ℕ} (hp : 1 < p) (h : p ∣ S p) : 1 < Nat.gcd p (S p) := by
  rw [Nat.gcd_eq_left h]
  exact hp

theorem result : ∀ p ≤ 2161,
    (p.Prime ∧ 1 < Nat.gcd p (S p)) ↔ p ∈ ({2, 11, 17, 2161} : Finset ℕ) := by
  intro p hp
  constructor
  · rintro ⟨hprime, hgcd⟩
    have hdvd : p ∣ Sfast p p := by
      have h1 : Nat.gcd p (S p) ∣ p := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd p (S p) = p := by
        rcases (Nat.dvd_prime hprime).1 h1 with h | h
        · omega
        · exact h
      have h3 : p ∣ S p := by
        have h := Nat.gcd_dvd_right p (S p)
        rwa [h2] at h
      rwa [S_eq] at h3
    have h2p : 2 ≤ p := hprime.two_le
    rcases le_or_gt p 3 with hsmall | hsmall
    · have hp23 : p = 2 ∨ p = 3 := by omega
      rcases hp23 with rfl | rfl
      · norm_num
      · exact absurd hdvd three_not_dvd
    · have hn2 : ¬ (2 ∣ p) := by
        intro h
        rcases Nat.Prime.eq_one_or_self_of_dvd hprime 2 h with h' | h' <;> omega
      have hn3 : ¬ (3 ∣ p) := by
        intro h
        rcases Nat.Prime.eq_one_or_self_of_dvd hprime 3 h with h' | h' <;> omega
      have h6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
      rcases h6 with h6 | h6
      · rcases le_or_gt p 1081 with hc | hc
        · rcases key1a p hc h6 hdvd with rfl | rfl
          · exact absurd hprime (by norm_num)
          · exact absurd hprime (by norm_num)
        · have h2161 := key1b p hp hc h6 hdvd
          subst h2161
          norm_num
      · rcases le_or_gt p 1081 with hc | hc
        · rcases key5a p hc h6 hdvd with rfl | rfl
          · norm_num
          · norm_num
        · exact absurd hdvd (key5b p hp hc h6)
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, gcd_gt_one (by norm_num) (by rw [S_eq]; exact dvd_two)⟩
    · exact ⟨by norm_num, gcd_gt_one (by norm_num) (by rw [S_eq]; exact dvd_eleven)⟩
    · exact ⟨by norm_num, gcd_gt_one (by norm_num) (by rw [S_eq]; exact dvd_seventeen)⟩
    · exact ⟨by norm_num, gcd_gt_one (by norm_num) (by rw [S_eq]; exact dvd_big)⟩

end OMA.mo351457_proof

theorem OMA.solution : type_of% @OMA.S_mo_351457.main :=
  OMA.mo351457_proof.result
