import OMAStatements.S_mse_3632156_pratt_join_lcm
import Mathlib

/-!
Proof. Write `f_p(n) = n - n / p`. The covering steps commute: for distinct primes `p, q`
dividing `n`, `f_p (f_q n) = f_q (f_p n) = n (p - 1) (q - 1) / (p q)`. Hence if `a` is below `n`,
`p ^ k ∣ n` and `p ^ k ∤ a`, some step of a chain from `n` down to `a` uses `p`, and moving that
step to the front shows that `a` is below `f_p(n)`. Now let `j` be the join of `a` and `b`, and
suppose a prime power `p ^ k` (`k ≥ 1`) divides `j` but not `lcm a b`. Then `p ^ k` divides
neither `a` nor `b`, so both lie below `f_p(j)`, and by the join property `j` lies below `f_p(j)`.
But every element below `m` is at most `m` as a number, while `f_p(j) < j`. So every prime power
dividing `j` divides `lcm a b`, that is, `j ∣ lcm a b`.
-/

namespace OMA.mse3632156_proof

open OMA.S_mse_3632156_pratt_join_lcm

theorem fsub_eq {p n : ℕ} (hp : 0 < p) (h : p ∣ n) : n - n / p = (p - 1) * (n / p) := by
  obtain ⟨t, rfl⟩ := h
  rw [Nat.mul_div_cancel_left t hp]
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, one_mul, Nat.add_sub_cancel]

theorem cover_swap {p q c : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpc : p ∣ c)
    (hqc : q ∣ c) : (c - c / q) - (c - c / q) / p = (c - c / p) - (c - c / p) / q := by
  obtain ⟨s, rfl⟩ : p * q ∣ c :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hpq) hpc hqc
  have e1 : p * q * s / q = p * s := by
    rw [show p * q * s = q * (p * s) by ring]
    exact Nat.mul_div_cancel_left _ hq.pos
  have e2 : p * q * s / p = q * s := by
    rw [show p * q * s = p * (q * s) by ring]
    exact Nat.mul_div_cancel_left _ hp.pos
  rw [fsub_eq hq.pos hqc, fsub_eq hp.pos hpc, e1, e2]
  have d1 : p ∣ (q - 1) * (p * s) := Dvd.dvd.mul_left (dvd_mul_right p s) (q - 1)
  have d2 : q ∣ (p - 1) * (q * s) := Dvd.dvd.mul_left (dvd_mul_right q s) (p - 1)
  rw [fsub_eq hp.pos d1, fsub_eq hq.pos d2]
  have e3 : (q - 1) * (p * s) / p = (q - 1) * s := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_div_cancel_left _ hp.pos
  have e4 : (p - 1) * (q * s) / q = (p - 1) * s := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_div_cancel_left _ hq.pos
  rw [e3, e4]
  exact Nat.mul_left_comm _ _ _

theorem below_le {a b : ℕ+} (h : Below a b) : (a : ℕ) ≤ (b : ℕ) := by
  unfold Below at h
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih =>
    unfold Cover at hbc
    obtain ⟨q, -, -, he⟩ := hbc
    rw [he] at ih
    exact le_trans ih (Nat.sub_le _ _)

theorem cover_key (p k : ℕ) (hp : p.Prime) (hk : 0 < k) {a b : ℕ+} (h : Below a b) :
    p ^ k ∣ (b : ℕ) → ¬ p ^ k ∣ (a : ℕ) →
      ∃ c : ℕ+, (c : ℕ) = (b : ℕ) - (b : ℕ) / p ∧ Below a c := by
  unfold Below at h
  induction h with
  | refl => intro h1 h2; exact absurd h1 h2
  | @tail b c hab hbc ih =>
    intro hc ha
    unfold Cover at hbc
    obtain ⟨q, hq, hqc, hbeq⟩ := hbc
    by_cases hpq : q = p
    · subst hpq
      exact ⟨b, hbeq, hab⟩
    · have hcop : Nat.Coprime (p ^ k) q :=
        Nat.Coprime.pow_left k ((Nat.coprime_primes hp hq).2 (Ne.symm hpq))
      have hcop' : Nat.Coprime q p := (Nat.coprime_primes hq hp).2 hpq
      have hpc : p ∣ (c : ℕ) := dvd_trans (dvd_pow_self p hk.ne') hc
      have hcq : q * ((c : ℕ) / q) = (c : ℕ) := Nat.mul_div_cancel' hqc
      have hcp : p * ((c : ℕ) / p) = (c : ℕ) := Nat.mul_div_cancel' hpc
      have h1 : p ^ k ∣ (c : ℕ) / q := by
        have h2 : p ^ k ∣ q * ((c : ℕ) / q) := by rw [hcq]; exact hc
        exact hcop.dvd_of_dvd_mul_left h2
      have hb' : p ^ k ∣ (b : ℕ) := by
        rw [hbeq, fsub_eq hq.pos hqc]
        exact Dvd.dvd.mul_left h1 _
      obtain ⟨d, hd, had⟩ := ih hb' ha
      have hqcp : q ∣ (c : ℕ) / p := by
        have h2 : q ∣ p * ((c : ℕ) / p) := by rw [hcp]; exact hqc
        exact hcop'.dvd_of_dvd_mul_left h2
      have hlt : (c : ℕ) / p < (c : ℕ) := Nat.div_lt_self c.pos hp.one_lt
      have hpos : 0 < (c : ℕ) - (c : ℕ) / p := Nat.sub_pos_of_lt hlt
      have hcov : Cover d ⟨(c : ℕ) - (c : ℕ) / p, hpos⟩ := by
        unfold Cover
        refine ⟨q, hq, ?_, ?_⟩
        · show q ∣ (c : ℕ) - (c : ℕ) / p
          rw [fsub_eq hp.pos hpc]
          exact Dvd.dvd.mul_left hqcp _
        · show (d : ℕ) = ((c : ℕ) - (c : ℕ) / p) - ((c : ℕ) - (c : ℕ) / p) / q
          rw [hd, hbeq]
          exact cover_swap hp hq (Ne.symm hpq) hpc hqc
      exact ⟨⟨(c : ℕ) - (c : ℕ) / p, hpos⟩, rfl, Relation.ReflTransGen.tail had hcov⟩

theorem main' : ∀ a b j : ℕ+, IsJoin a b j → (j : ℕ) ∣ Nat.lcm (a : ℕ) (b : ℕ) := by
  intro a b j hj
  unfold IsJoin at hj
  obtain ⟨hja, hjb, hmin⟩ := hj
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  by_contra hL
  have ha : ¬ p ^ k ∣ (a : ℕ) := fun h => hL (dvd_trans h (Nat.dvd_lcm_left _ _))
  have hb : ¬ p ^ k ∣ (b : ℕ) := fun h => hL (dvd_trans h (Nat.dvd_lcm_right _ _))
  obtain ⟨c, hc, hac⟩ := cover_key p k hp hk hja hpk ha
  obtain ⟨c', hc', hbc⟩ := cover_key p k hp hk hjb hpk hb
  have hcc : c' = c := PNat.coe_injective (hc'.trans hc.symm)
  rw [hcc] at hbc
  have hjc := below_le (hmin c hac hbc)
  have hpj : p ∣ (j : ℕ) := dvd_trans (dvd_pow_self p hk.ne') hpk
  have hdp : 0 < (j : ℕ) / p := Nat.div_pos (Nat.le_of_dvd j.pos hpj) hp.pos
  have hjpos : 0 < (j : ℕ) := j.pos
  generalize (j : ℕ) / p = t at hc hdp
  omega

end OMA.mse3632156_proof

theorem OMA.solution : type_of% @OMA.S_mse_3632156_pratt_join_lcm.main :=
  OMA.mse3632156_proof.main'
