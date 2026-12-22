import OMAStatements.S_mo_355091
import Mathlib

open OMA.S_mo_355091

namespace D214M355

theorem d214_finsum {α : Type*} (S : Set α) (hS : S.Finite) (p : α → Prop) {inst : DecidablePred p}
    (hp : ∀ a, p a ↔ a ∈ S) (g : α → ℝ) :
    ∑ᶠ a, (@ite ℝ (p a) (inst a) (g a) 0) = ∑ a ∈ hS.toFinset, g a := by
  rw [finsum_eq_sum_of_support_subset _ (s := hS.toFinset) (by
    intro a ha
    rw [Set.Finite.coe_toFinset]
    by_contra hc
    exact ha (if_neg (fun h => hc ((hp a).mp h))))]
  exact Finset.sum_congr rfl (fun a ha => if_pos ((hp a).mpr ((Set.Finite.mem_toFinset hS).mp ha)))

theorem d214_overcount {α β : Type*} (S : Finset α) (Pr : Finset β) (R : β → α → Prop)
    [∀ b, DecidablePred (R b)] (g : α → ℝ) (hg : ∀ a ∈ S, 0 ≤ g a)
    (hcov : ∀ a ∈ S, ∃ b ∈ Pr, R b a) :
    ∑ a ∈ S, g a ≤ ∑ b ∈ Pr, ∑ a ∈ S.filter (R b), g a := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun a ha => ?_)
  obtain ⟨b, hb, hR⟩ := hcov a ha
  calc g a = (if R b a then g a else 0) := (if_pos hR).symm
    _ ≤ ∑ b' ∈ Pr, (if R b' a then g a else 0) :=
      Finset.single_le_sum (f := fun b' => if R b' a then g a else 0)
        (fun b' _ => by split_ifs <;> first | exact hg a ha | exact le_refl 0) hb

theorem d214_absNorm_nat (K : Type) [Field K] [NumberField K] (p : ℕ) :
    Ideal.absNorm (Ideal.span ({(p : NumberField.RingOfIntegers K)} :
      Set (NumberField.RingOfIntegers K))) = p ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have h : (p : NumberField.RingOfIntegers K) =
      algebraMap ℤ (NumberField.RingOfIntegers K) (p : ℤ) :=
    (map_natCast (algebraMap ℤ (NumberField.RingOfIntegers K)) p).symm
  rw [h, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow]
  simp

theorem d214_prod_dvd (K : Type) [Field K] [NumberField K] (p : ℕ)
    (T : Finset (Ideal (NumberField.RingOfIntegers K)))
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ (p : NumberField.RingOfIntegers K) ∈ P) :
    ∏ P ∈ T, Ideal.absNorm P ∣ p ^ Module.finrank ℚ K := by
  rw [← d214_absNorm_nat K p]
  have h := Ideal.absNorm_dvd_absNorm_of_le (I := ∏ P ∈ T, P)
    (J := Ideal.span ({(p : NumberField.RingOfIntegers K)} : Set (NumberField.RingOfIntegers K))) ?_
  · rw [map_prod] at h
    exact h
  · rw [← Ideal.dvd_iff_le]
    apply Finset.prod_dvd_of_coprime
    · intro P hP Q hQ hPQ
      exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne
        ((hT P hP).1.isMaximal (hT P hP).2.1) ((hT Q hQ).1.isMaximal (hT Q hQ).2.1) hPQ)
    · intro P hP
      rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
      exact (hT P hP).2.2

theorem d214_exists_p (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) (hP : P.IsPrime) (hne : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ (p : NumberField.RingOfIntegers K) ∈ P ∧ p ≤ Ideal.absNorm P := by
  have hN0 : Ideal.absNorm P ≠ 0 := fun h => hne (Ideal.absNorm_eq_zero_iff.mp h)
  have hmem := Ideal.absNorm_mem P
  rw [← Nat.prod_primeFactorsList hN0, Nat.cast_list_prod, ← Multiset.prod_coe] at hmem
  obtain ⟨x, hx, hxP⟩ := (hP.multiset_prod_mem_iff_exists_mem _).mp hmem
  rw [Multiset.mem_coe, List.mem_map] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨q, Nat.prime_of_mem_primeFactorsList hq, hxP,
    Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Nat.dvd_of_mem_primeFactorsList hq)⟩

theorem d214_N_ge (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (P : Ideal (NumberField.RingOfIntegers K)) (hP : P.IsPrime) (hne : P ≠ ⊥)
    (hpP : (p : NumberField.RingOfIntegers K) ∈ P) : p ≤ Ideal.absNorm P := by
  have h := d214_prod_dvd K p {P} (by
    intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact ⟨hP, hne, hpP⟩)
  rw [Finset.prod_singleton] at h
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp h
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hk
    exact hP.ne_top hk
  rw [hk]
  exact Nat.le_self_pow hk0 p

theorem d214_sum_log (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (T : Finset (Ideal (NumberField.RingOfIntegers K)))
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ (p : NumberField.RingOfIntegers K) ∈ P) :
    ∑ P ∈ T, Real.log (Ideal.absNorm P : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Real.log p := by
  have hpos : ∀ P ∈ T, 0 < Ideal.absNorm P := fun P hP =>
    Nat.pos_of_ne_zero (fun h => (hT P hP).2.1 (Ideal.absNorm_eq_zero_iff.mp h))
  rw [← Real.log_prod (fun P hP => by exact_mod_cast (hpos P hP).ne'), ← Real.log_pow]
  apply Real.log_le_log
  · exact Finset.prod_pos (fun P hP => by exact_mod_cast hpos P hP)
  · have h := Nat.le_of_dvd (pow_pos hp.pos _) (d214_prod_dvd K p T hT)
    exact_mod_cast h

theorem d214_theta (n : ℕ) :
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log p ≤ n * Real.log 4 := by
  have h := primorial_le_four_pow n
  unfold primorial at h
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero),
    ← Real.log_pow]
  apply Real.log_le_log
  · exact Finset.prod_pos (fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.pos)
  · have h' := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_prod, Nat.cast_pow] at h'
    first
      | (rw [Nat.cast_ofNat] at h'; exact h')
      | (convert h' using 2; norm_num)
      | simpa using h'

theorem d214_div_le_fact (n p : ℕ) (hp : p.Prime) (hn : 1 ≤ n) :
    n / p ≤ (n.factorial).factorization p := by
  rw [Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_le_self p n))]
  have h1 : (1 : ℕ) ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩
  calc n / p = n / p ^ 1 := by rw [pow_one]
    _ ≤ ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i :=
      Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1

theorem d214_mertens (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log p / p ≤
      Real.log n + Real.log 4 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p.Prime ∧ p ≤ n := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2,
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)⟩
  have hfact : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      ≤ Real.log (n.factorial : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    calc ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
        ≤ ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
            ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
          exact_mod_cast d214_div_le_fact n p (hmem p hp).1 hn
      _ ≤ ∑ p ∈ n.factorial.factorization.support,
            ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [Nat.support_factorization, Nat.mem_primeFactors]
            exact ⟨(hmem p hp).1, Nat.dvd_factorial (hmem p hp).1.pos (hmem p hp).2,
              Nat.factorial_ne_zero n⟩
          · intro p _ _
            exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  have hlogfact : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log
    · exact_mod_cast Nat.factorial_pos n
    · exact_mod_cast Nat.factorial_le_pow n
  have hdiv : ∀ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
      (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hmem p hp).1.pos
    rw [div_le_iff₀ hp0]
    have h1 := Nat.lt_div_mul_add (a := n) (hmem p hp).1.pos
    have h2 : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast h1
    nlinarith
  have key : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (n : ℝ) * (Real.log p / p)
      ≤ n * Real.log n + n * Real.log 4 := by
    calc ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (n : ℝ) * (Real.log p / p)
        = ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, ((n : ℝ) / p) * Real.log p := by
          apply Finset.sum_congr rfl
          intro p _
          ring
      _ ≤ ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (((n / p : ℕ) : ℝ) + 1) * Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          exact mul_le_mul_of_nonneg_right (hdiv p hp) (Real.log_natCast_nonneg p)
      _ = ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
          + ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log p := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p _
          ring
      _ ≤ Real.log (n.factorial : ℝ) + n * Real.log 4 := add_le_add hfact (d214_theta n)
      _ ≤ n * Real.log n + n * Real.log 4 := by linarith
  rw [← Finset.mul_sum] at key
  have key2 : (n : ℝ) * (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log p / p)
      ≤ (n : ℝ) * (Real.log n + Real.log 4) := by linarith
  exact le_of_mul_le_mul_left key2 hnpos

theorem d214_log4 : 1 ≤ Real.log 4 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_gt_d9
  rw [h]
  linarith

theorem d214_partB (K : Type) [Field K] [NumberField K] (n : ℕ)
    (hfin : {P : Ideal (NumberField.RingOfIntegers K) |
      P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n}.Finite) :
    ∑ P ∈ hfin.toFinset, Real.log (Ideal.absNorm P : ℝ) ≤
      (Module.finrank ℚ K : ℝ) * n * Real.log 4 := by
  classical
  have hS : ∀ P ∈ hfin.toFinset, P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n :=
    fun P hP => (Set.Finite.mem_toFinset hfin).mp hP
  calc ∑ P ∈ hfin.toFinset, Real.log (Ideal.absNorm P : ℝ)
      ≤ ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
          ∑ P ∈ hfin.toFinset.filter (fun P => (p : NumberField.RingOfIntegers K) ∈ P),
            Real.log (Ideal.absNorm P : ℝ) := by
        apply d214_overcount
        · intro P _
          exact Real.log_natCast_nonneg _
        · intro P hP
          obtain ⟨p, hp, hpP, hpN⟩ := d214_exists_p K P (hS P hP).1 (hS P hP).2.1
          have hle := (hS P hP).2.2
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩, hpP⟩
    _ ≤ ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
          (Module.finrank ℚ K : ℝ) * Real.log p := by
        apply Finset.sum_le_sum
        intro p hp
        exact d214_sum_log K p (Finset.mem_filter.mp hp).2 _ (fun P hP =>
          ⟨(hS P (Finset.mem_filter.mp hP).1).1, (hS P (Finset.mem_filter.mp hP).1).2.1,
            (Finset.mem_filter.mp hP).2⟩)
    _ = (Module.finrank ℚ K : ℝ) *
          ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log p := by
        rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℚ K : ℝ) * (n * Real.log 4) :=
        mul_le_mul_of_nonneg_left (d214_theta n) (Nat.cast_nonneg _)
    _ = (Module.finrank ℚ K : ℝ) * n * Real.log 4 := by ring

theorem d214_partC (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n)
    (hfin : {P : Ideal (NumberField.RingOfIntegers K) |
      P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n}.Finite) :
    ∑ P ∈ hfin.toFinset, Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ) ≤
      (Module.finrank ℚ K : ℝ) * Real.log 4 * (1 + Real.log n) := by
  classical
  have hS : ∀ P ∈ hfin.toFinset, P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n :=
    fun P hP => (Set.Finite.mem_toFinset hfin).mp hP
  calc ∑ P ∈ hfin.toFinset, Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ)
      ≤ ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
          ∑ P ∈ hfin.toFinset.filter (fun P => (p : NumberField.RingOfIntegers K) ∈ P),
            Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ) := by
        apply d214_overcount
        · intro P _
          exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
        · intro P hP
          obtain ⟨p, hp, hpP, hpN⟩ := d214_exists_p K P (hS P hP).1 (hS P hP).2.1
          have hle := (hS P hP).2.2
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩, hpP⟩
    _ ≤ ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
          (Module.finrank ℚ K : ℝ) * (Real.log p / p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := (Finset.mem_filter.mp hp).2
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have hT : ∀ P ∈ hfin.toFinset.filter (fun P => (p : NumberField.RingOfIntegers K) ∈ P),
            P.IsPrime ∧ P ≠ ⊥ ∧ (p : NumberField.RingOfIntegers K) ∈ P := fun P hP =>
          ⟨(hS P (Finset.mem_filter.mp hP).1).1, (hS P (Finset.mem_filter.mp hP).1).2.1,
            (Finset.mem_filter.mp hP).2⟩
        calc ∑ P ∈ hfin.toFinset.filter (fun P => (p : NumberField.RingOfIntegers K) ∈ P),
              Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ)
            ≤ ∑ P ∈ hfin.toFinset.filter (fun P => (p : NumberField.RingOfIntegers K) ∈ P),
              Real.log (Ideal.absNorm P : ℝ) / (p : ℝ) := by
              apply Finset.sum_le_sum
              intro P hP
              apply div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hp0
              exact_mod_cast d214_N_ge K p hpp P (hT P hP).1 (hT P hP).2.1 (hT P hP).2.2
          _ = (∑ P ∈ hfin.toFinset.filter (fun P => (p : NumberField.RingOfIntegers K) ∈ P),
              Real.log (Ideal.absNorm P : ℝ)) / (p : ℝ) := by rw [Finset.sum_div]
          _ ≤ ((Module.finrank ℚ K : ℝ) * Real.log p) / (p : ℝ) :=
              div_le_div_of_nonneg_right (d214_sum_log K p hpp _ hT) hp0.le
          _ = (Module.finrank ℚ K : ℝ) * (Real.log p / p) := by ring
    _ = (Module.finrank ℚ K : ℝ) *
          ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log p / p := by
        rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℚ K : ℝ) * (Real.log n + Real.log 4) :=
        mul_le_mul_of_nonneg_left (d214_mertens n hn) (Nat.cast_nonneg _)
    _ ≤ (Module.finrank ℚ K : ℝ) * Real.log 4 * (1 + Real.log n) := by
        have h4 := d214_log4
        have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
        have hd : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
        nlinarith [mul_nonneg (mul_nonneg hd hln) (sub_nonneg.mpr h4)]

end D214M355

open D214M355 in
theorem OMA.solution : type_of% @OMA.S_mo_355091.main := by
  intro K _ _
  refine ⟨fun n => ?_, fun n => ?_, fun n hn => ?_⟩
  · exact (Ideal.finite_setOfPred_absNorm_le n).subset (fun P hP => hP.2.2)
  · have hfin : {P : Ideal (NumberField.RingOfIntegers K) |
        P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n}.Finite :=
      (Ideal.finite_setOfPred_absNorm_le n).subset (fun P hP => hP.2.2)
    rw [d214_finsum _ hfin (fun P => P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n) (fun _ => Iff.rfl)
      (fun P => Real.log (Ideal.absNorm P : ℝ))]
    exact d214_partB K n hfin
  · have hfin : {P : Ideal (NumberField.RingOfIntegers K) |
        P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n}.Finite :=
      (Ideal.finite_setOfPred_absNorm_le n).subset (fun P hP => hP.2.2)
    rw [d214_finsum _ hfin (fun P => P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n) (fun _ => Iff.rfl)
      (fun P => Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ))]
    exact d214_partC K n hn hfin
