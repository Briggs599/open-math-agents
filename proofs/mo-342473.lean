import OMAStatements.S_mo_342473

namespace W342
open OMA.S_mo_342473

theorem card_div_sqf {y : ℕ} (hy : Squarefree y) : y.divisors.card = 2 ^ y.primeFactors.card := by
  have h0 : y ≠ 0 := hy.ne_zero
  have key : ∀ p ∈ y.primeFactors, y.factorization p + 1 = 2 := by
    intro p hp
    have h1 := Squarefree.natFactorization_le_one p hy
    have hp' := Nat.mem_primeFactors.mp hp
    have h2 := hp'.1.factorization_pos_of_dvd h0 hp'.2.1
    omega
  rw [Nat.card_divisors h0, Finset.prod_congr rfl key, Finset.prod_const]

theorem core (x K B M : ℕ)
    (H1 : M ≤ ((Finset.Icc 1 x).filter (fun y => Squarefree y ∧ y.primeFactors.card ≤ K)).card)
    (H2 : ∀ v, v ≤ B → freq x v * (K + 1) < M) : ∀ m, IsMode x m → B < m := by
  have hsub : (Finset.Icc 1 x).filter (fun y => Squarefree y ∧ y.primeFactors.card ≤ K) ⊆
      (Finset.range (K + 1)).biUnion
        (fun k => (Finset.Icc 1 x).filter (fun y => (Nat.divisors y).card = 2 ^ k)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_biUnion]
    refine ⟨y.primeFactors.card, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hy.1, card_div_sqf hy.2.1⟩
  have hsum : M ≤ ∑ k ∈ Finset.range (K + 1), freq x (2 ^ k) :=
    le_trans H1 (le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le)
  have hex : ∃ k ∈ Finset.range (K + 1), M ≤ freq x (2 ^ k) * (K + 1) := by
    by_contra hcon
    push_neg at hcon
    have h7 := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ hcon
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_range, smul_eq_mul] at h7
    have h3 := Nat.mul_le_mul_right (K + 1) hsum
    rw [Nat.mul_comm (K + 1) M] at h7
    exact absurd (lt_of_le_of_lt h3 h7) (lt_irrefl _)
  obtain ⟨k, -, hk⟩ := hex
  intro m hm
  by_contra hmB
  push_neg at hmB
  have h4 := H2 m hmB
  have h5 := hm.2 (2 ^ k)
  have h6 := Nat.mul_le_mul_right (K + 1) h5
  omega

theorem tele_step (x N : ℕ) (hN : 0 < N) : x / ((N + 1) * (N + 1)) + x / (N + 1) ≤ x / N := by
  have e1 : x / ((N + 1) * (N + 1)) ≤ x / (N + 1) / N := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_left (Nat.mul_le_mul_left _ (Nat.le_succ N)) (Nat.mul_pos (Nat.succ_pos N) hN)
  have e2 : (x / (N + 1) / N + x / (N + 1)) * N ≤ x := by
    have := Nat.div_mul_le_self (x / (N + 1)) N
    have h2 := Nat.div_mul_le_self x (N + 1)
    calc (x / (N + 1) / N + x / (N + 1)) * N = x / (N + 1) / N * N + x / (N + 1) * N := Nat.add_mul _ _ _
      _ ≤ x / (N + 1) + x / (N + 1) * N := Nat.add_le_add_right this _
      _ = x / (N + 1) * (N + 1) := by ring
      _ ≤ x := h2
  have e3 : x / (N + 1) / N + x / (N + 1) ≤ x / N := (Nat.le_div_iff_mul_le hN).2 e2
  omega

theorem tele (x : ℕ) : ∀ N, 2 ≤ N → (∑ n ∈ Finset.Ioc 2 N, x / (n * n)) + x / N ≤ x / 2 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN]
    have := tele_step x N (by omega)
    omega

theorem nonsqf_sub (x : ℕ) : (Finset.Icc 1 x).filter (fun y => ¬ Squarefree y) ⊆
    (Finset.Icc 2 x).biUnion (fun n => (Finset.Ioc 0 x).filter (fun y => n * n ∣ y)) := by
  intro y hy
  rw [Finset.mem_filter, Finset.mem_Icc] at hy
  obtain ⟨⟨hy1, hyx⟩, hns⟩ := hy
  have : ∃ n, n * n ∣ y ∧ ¬ IsUnit n := by
    by_contra hc
    push_neg at hc
    exact hns (fun n hn => hc n hn)
  obtain ⟨n, hn, hnu⟩ := this
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    omega
  have hn1 : n ≠ 1 := fun h => hnu (h ▸ isUnit_one)
  have hny : n ≤ y := by
    have := Nat.le_of_dvd (by omega) hn
    nlinarith
  rw [Finset.mem_biUnion]
  refine ⟨n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨by omega, hyx⟩, hn⟩

theorem nonsqf (x : ℕ) : ((Finset.Icc 1 x).filter (fun y => ¬ Squarefree y)).card * 4 ≤ 3 * x := by
  have h1 := Finset.card_le_card (nonsqf_sub x)
  have h2 := le_trans h1 Finset.card_biUnion_le
  have h3 : ∀ n ∈ Finset.Icc 2 x, ((Finset.Ioc 0 x).filter (fun y => n * n ∣ y)).card = x / (n * n) :=
    fun n _ => Nat.Ioc_filter_dvd_card_eq_div x (n * n)
  rw [Finset.sum_congr rfl h3] at h2
  rcases Nat.lt_or_ge x 2 with hx | hx
  · have he : (Finset.Icc 1 x).filter (fun y => ¬ Squarefree y) = ∅ :=
      Finset.filter_eq_empty_iff.2 (fun y hy => by
        rw [Finset.mem_Icc] at hy
        have : y = 1 := by omega
        subst this
        exact not_not.2 squarefree_one)
    rw [he, Finset.card_empty]
    omega
  · have h4 := tele x x hx
    have h5 : ∑ n ∈ Finset.Icc 2 x, x / (n * n) = x / 4 + ∑ n ∈ Finset.Ioc 2 x, x / (n * n) := by
      rw [← Finset.add_sum_Ioc_eq_sum_Icc hx]
    rw [h5] at h2
    have h8 : ∑ n ∈ Finset.Ioc 2 x, x / (n * n) ≤ x / 2 := le_trans (Nat.le_add_right _ _) h4
    have h9 : ((Finset.Icc 1 x).filter (fun y => ¬ Squarefree y)).card ≤ x / 4 + x / 2 :=
      le_trans h2 (Nat.add_le_add_left h8 _)
    calc ((Finset.Icc 1 x).filter (fun y => ¬ Squarefree y)).card * 4 ≤ (x / 4 + x / 2) * 4 :=
          Nat.mul_le_mul_right 4 h9
      _ ≤ 3 * x := by omega

end W342
namespace W342

/-- primes up to `x` -/
def PP (x : ℕ) : Finset ℕ := (Finset.range (x + 1)).filter Nat.Prime

noncomputable def SS (x : ℕ) : ℝ := ∑ p ∈ PP x, (1 : ℝ) / p

theorem SS_nonneg (x : ℕ) : 0 ≤ SS x :=
  Finset.sum_nonneg (fun p _ => by positivity)

theorem omega_eq (x y : ℕ) (hy : y ∈ Finset.Icc 1 x) :
    y.primeFactors.card = ∑ p ∈ PP x, if p ∣ y then 1 else 0 := by
  rw [Finset.mem_Icc] at hy
  rw [← Finset.card_filter]
  congr 1
  ext p
  simp only [PP, Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hd, -⟩
    exact ⟨⟨by have := Nat.le_of_dvd (by omega) hd; omega, hp⟩, hd⟩
  · rintro ⟨⟨-, hp⟩, hd⟩
    exact ⟨hp, hd, by omega⟩

theorem cnt_dvd (x d : ℕ) : ((Finset.Icc 1 x).filter (fun y => d ∣ y)).card = x / d := by
  have hI : Finset.Icc 1 x = Finset.Ioc 0 x := by
    ext y
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI]
  exact Nat.Ioc_filter_dvd_card_eq_div x d

theorem div_le_real (x d : ℕ) : ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / d := Nat.cast_div_le

theorem sum1_le (x : ℕ) : ((∑ y ∈ Finset.Icc 1 x, y.primeFactors.card : ℕ) : ℝ) ≤ x * SS x := by
  rw [Finset.sum_congr rfl (omega_eq x), Finset.sum_comm]
  push_cast
  rw [SS, Finset.mul_sum]
  refine Finset.sum_le_sum (fun p _ => ?_)
  have h := cnt_dvd x p
  rw [Finset.card_filter] at h
  have h2 : (∑ y ∈ Finset.Icc 1 x, if p ∣ y then (1 : ℝ) else 0) = ((x / p : ℕ) : ℝ) := by
    rw [← h, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> simp
  rw [h2]
  calc ((x / p : ℕ) : ℝ) ≤ (x : ℝ) / p := div_le_real x p
    _ = x * (1 / p) := by ring

theorem sum1_ge (x : ℕ) : (x : ℝ) * SS x - (x + 1) ≤ ((∑ y ∈ Finset.Icc 1 x, y.primeFactors.card : ℕ) : ℝ) := by
  rw [Finset.sum_congr rfl (omega_eq x), Finset.sum_comm]
  push_cast
  have hcard : ((PP x).card : ℝ) ≤ x + 1 := by
    have := Finset.card_filter_le (Finset.range (x + 1)) Nat.Prime
    rw [Finset.card_range] at this
    exact_mod_cast this
  have key : ∀ p ∈ PP x, (x : ℝ) * (1 / p) - 1 ≤ ∑ y ∈ Finset.Icc 1 x, if p ∣ y then (1 : ℝ) else 0 := by
    intro p hp
    have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have h := cnt_dvd x p
    rw [Finset.card_filter] at h
    have h2 : (∑ y ∈ Finset.Icc 1 x, if p ∣ y then (1 : ℝ) else 0) = ((x / p : ℕ) : ℝ) := by
      rw [← h, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs <;> simp
    rw [h2]
    have h3 : x < (x / p + 1) * p := by
      have := Nat.lt_div_mul_add (a := x) hp0
      rw [Nat.add_mul, Nat.one_mul]
      exact this
    have h4 : (x : ℝ) < ((x / p : ℕ) + 1) * p := by exact_mod_cast h3
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
    rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hp']
    linarith
  have := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at this
  rw [SS]
  linarith

end W342
namespace W342

theorem pair_le (x p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (((Finset.Icc 1 x).filter (fun y => p ∣ y ∧ q ∣ y)).card : ℝ) ≤
      (x : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) + (if p = q then (x : ℝ) * (1 / (p : ℝ)) else 0) := by
  by_cases h : p = q
  · subst h
    rw [if_pos rfl]
    have e : (Finset.Icc 1 x).filter (fun y => p ∣ y ∧ p ∣ y) = (Finset.Icc 1 x).filter (fun y => p ∣ y) := by
      ext y
      simp only [Finset.mem_filter, and_self]
    rw [e, cnt_dvd]
    have h1 := div_le_real x p
    have h2 : (0 : ℝ) ≤ x * (1 / p) * (1 / p) := by positivity
    have h3 : (x : ℝ) / p = x * (1 / p) := by ring
    linarith
  · rw [if_neg h, add_zero]
    have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 h
    have e : (Finset.Icc 1 x).filter (fun y => p ∣ y ∧ q ∣ y) =
        (Finset.Icc 1 x).filter (fun y => p * q ∣ y) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hy, h1, h2⟩
        exact ⟨hy, hc.mul_dvd_of_dvd_of_dvd h1 h2⟩
      · rintro ⟨hy, h3⟩
        exact ⟨hy, Nat.dvd_trans (Nat.dvd_mul_right p q) h3, Nat.dvd_trans (Nat.dvd_mul_left q p) h3⟩
    rw [e, cnt_dvd]
    calc ((x / (p * q) : ℕ) : ℝ) ≤ (x : ℝ) / ((p * q : ℕ) : ℝ) := div_le_real x (p * q)
      _ = x * (1 / p) * (1 / q) := by push_cast; ring

theorem sq_omega (x y : ℕ) (hy : y ∈ Finset.Icc 1 x) :
    ((y.primeFactors.card : ℕ) : ℝ) ^ 2 =
      ∑ p ∈ PP x, ∑ q ∈ PP x, (if p ∣ y ∧ q ∣ y then (1 : ℝ) else 0) := by
  rw [omega_eq x y hy]
  push_cast
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  by_cases h1 : p ∣ y <;> by_cases h2 : q ∣ y <;> simp [h1, h2]

theorem sum2_le (x : ℕ) :
    ∑ y ∈ Finset.Icc 1 x, ((y.primeFactors.card : ℕ) : ℝ) ^ 2 ≤ x * SS x ^ 2 + x * SS x := by
  rw [Finset.sum_congr rfl (sq_omega x), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_comm)]
  have key : ∀ p ∈ PP x, ∀ q ∈ PP x,
      (∑ y ∈ Finset.Icc 1 x, if p ∣ y ∧ q ∣ y then (1 : ℝ) else 0) ≤
        (x : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) + (if p = q then (x : ℝ) * (1 / (p : ℝ)) else 0) := by
    intro p hp q hq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    refine le_trans (le_of_eq ?_) (pair_le x p q hp' hq')
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> simp
  refine le_trans (Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun q hq => key p hp q hq))) (le_of_eq ?_)
  have A : ∑ p ∈ PP x, ∑ q ∈ PP x, (x : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) = x * SS x ^ 2 := by
    rw [SS, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  have Bq : ∑ p ∈ PP x, ∑ q ∈ PP x, (if p = q then (x : ℝ) * (1 / (p : ℝ)) else 0) = x * SS x := by
    rw [SS, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.sum_ite_eq, if_pos hp]
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_add_distrib), Finset.sum_add_distrib, A, Bq]

theorem var_le (x : ℕ) :
    ∑ y ∈ Finset.Icc 1 x, (((y.primeFactors.card : ℕ) : ℝ) - SS x) ^ 2 ≤ 3 * x * SS x + 2 * SS x := by
  have h1 := sum2_le x
  have h2 := sum1_ge x
  have hS := SS_nonneg x
  have e : ∑ y ∈ Finset.Icc 1 x, (((y.primeFactors.card : ℕ) : ℝ) - SS x) ^ 2 =
      ∑ y ∈ Finset.Icc 1 x, ((y.primeFactors.card : ℕ) : ℝ) ^ 2
        - 2 * SS x * ((∑ y ∈ Finset.Icc 1 x, y.primeFactors.card : ℕ) : ℝ) + x * SS x ^ 2 := by
    push_cast
    rw [Finset.mul_sum]
    have : ∑ y ∈ Finset.Icc 1 x, (((y.primeFactors.card : ℕ) : ℝ) - SS x) ^ 2 =
        ∑ y ∈ Finset.Icc 1 x, (((y.primeFactors.card : ℕ) : ℝ) ^ 2 - 2 * SS x * ((y.primeFactors.card : ℕ) : ℝ) + SS x ^ 2) :=
      Finset.sum_congr rfl (fun y _ => by ring)
    rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    all_goals (push_cast; ring)
  rw [e]
  nlinarith

theorem cheb_count (x : ℕ) (t : ℝ) (ht : 0 < t) :
    (((Finset.Icc 1 x).filter (fun y => t ≤ |((y.primeFactors.card : ℕ) : ℝ) - SS x|)).card : ℝ) * t ^ 2 ≤
      3 * x * SS x + 2 * SS x := by
  refine le_trans ?_ (var_le x)
  have h1 : (((Finset.Icc 1 x).filter (fun y => t ≤ |((y.primeFactors.card : ℕ) : ℝ) - SS x|)).card : ℝ) * t ^ 2 =
      ∑ y ∈ (Finset.Icc 1 x).filter (fun y => t ≤ |((y.primeFactors.card : ℕ) : ℝ) - SS x|), t ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  calc ∑ y ∈ (Finset.Icc 1 x).filter (fun y => t ≤ |((y.primeFactors.card : ℕ) : ℝ) - SS x|), t ^ 2
      ≤ ∑ y ∈ (Finset.Icc 1 x).filter (fun y => t ≤ |((y.primeFactors.card : ℕ) : ℝ) - SS x|),
          (((y.primeFactors.card : ℕ) : ℝ) - SS x) ^ 2 := by
        refine Finset.sum_le_sum (fun y hy => ?_)
        have hy' := (Finset.mem_filter.mp hy).2
        have : t ^ 2 ≤ |((y.primeFactors.card : ℕ) : ℝ) - SS x| ^ 2 := by
          exact pow_le_pow_left₀ ht.le hy' 2
        rwa [sq_abs] at this
    _ ≤ ∑ y ∈ Finset.Icc 1 x, (((y.primeFactors.card : ℕ) : ℝ) - SS x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)

end W342
namespace W342
open OMA.S_mo_342473

theorem core' (x B M : ℕ) (W : Finset ℕ)
    (H1 : M ≤ ((Finset.Icc 1 x).filter (fun y => Squarefree y ∧ y.primeFactors.card ∈ W)).card)
    (H2 : ∀ v, v ≤ B → freq x v * W.card < M) : ∀ m, IsMode x m → B < m := by
  have hsub : (Finset.Icc 1 x).filter (fun y => Squarefree y ∧ y.primeFactors.card ∈ W) ⊆
      W.biUnion (fun k => (Finset.Icc 1 x).filter (fun y => (Nat.divisors y).card = 2 ^ k)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_biUnion]
    refine ⟨y.primeFactors.card, hy.2.2, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hy.1, card_div_sqf hy.2.1⟩
  have hsum : M ≤ ∑ k ∈ W, freq x (2 ^ k) :=
    le_trans H1 (le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le)
  have hW : W.Nonempty := by
    rcases Finset.eq_empty_or_nonempty W with h | h
    · exfalso
      have := H2 0 (Nat.zero_le _)
      rw [h, Finset.card_empty, Nat.mul_zero] at this
      rw [h, Finset.sum_empty] at hsum
      omega
    · exact h
  have hex : ∃ k ∈ W, M ≤ freq x (2 ^ k) * W.card := by
    by_contra hcon
    push_neg at hcon
    have h7 := Finset.sum_lt_sum_of_nonempty hW hcon
    rw [← Finset.sum_mul, Finset.sum_const, smul_eq_mul] at h7
    have h3 := Nat.mul_le_mul_right W.card hsum
    rw [Nat.mul_comm W.card M] at h7
    exact absurd (lt_of_le_of_lt h3 h7) (lt_irrefl _)
  obtain ⟨k, -, hk⟩ := hex
  intro m hm
  by_contra hmB
  push_neg at hmB
  have h4 := H2 m hmB
  have h5 := hm.2 (2 ^ k)
  have h6 := Nat.mul_le_mul_right W.card h5
  omega

theorem lt2p : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    have := lt2p n
    rw [pow_succ]
    omega

theorem omega_lt_d {y : ℕ} (hy : y ≠ 0) : y.primeFactors.card < y.divisors.card := by
  have h1 : 2 ^ y.primeFactors.card ≤ y.divisors.card := by
    rw [Nat.card_divisors hy, ← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    have := hp'.1.factorization_pos_of_dvd hy hp'.2.1
    omega
  exact lt_of_lt_of_le (lt2p _) h1

theorem SS_tendsto : Filter.Tendsto SS Filter.atTop Filter.atTop := by
  have h := not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg] at h
  · have e : ∀ x, SS x = ∑ i ∈ Finset.range (x + 1), Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i := by
      intro x
      rw [SS, PP, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : i.Prime <;> simp [Set.indicator_apply, hi]
    have : SS = (fun n => ∑ i ∈ Finset.range n, Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i) ∘ (fun x => x + 1) := by
      funext x
      exact e x
    rw [this]
    exact h.comp (Filter.tendsto_add_atTop_nat 1)
  · intro n
    rw [Set.indicator_apply]
    split_ifs
    · positivity
    · exact le_refl 0

end W342
namespace W342
open OMA.S_mo_342473

theorem poly_ineq (S B u t : ℝ) (hB : 0 ≤ B) (hSB : 2 * B ≤ S) (hu : u ^ 2 = S) (hu3 : 3000 ≤ u)
    (ht : t ≤ 9 * u) (ht0 : 0 ≤ t) : 80 * S * (2 * t + 1) < 3 * (S - B) ^ 2 := by
  have hS : 0 < S := by nlinarith
  have h1 : S / 2 ≤ S - B := by linarith
  have h2 : (S / 2) ^ 2 ≤ (S - B) ^ 2 := by
    have : 0 ≤ S / 2 := by linarith
    nlinarith
  have h3 : 80 * S * (2 * t + 1) ≤ 80 * S * (18 * u + 1) := by
    have : 2 * t + 1 ≤ 18 * u + 1 := by linarith
    have : 0 ≤ 80 * S := by linarith
    nlinarith
  have h4 : 80 * S * (18 * u + 1) < 3 * (S / 2) ^ 2 := by
    rw [← hu]
    have hu0 : 0 < u := by linarith
    have hu2 : 0 < u ^ 2 := by positivity
    have : 80 * (18 * u + 1) < 3 / 4 * u ^ 2 := by nlinarith
    nlinarith
  linarith

theorem W_card (S t : ℝ) (ht : 0 ≤ t) :
    ((Finset.Icc ⌈S - t⌉₊ ⌊S + t⌋₊).card : ℝ) ≤ 2 * t + 1 := by
  rw [Nat.card_Icc]
  by_cases h : ⌈S - t⌉₊ ≤ ⌊S + t⌋₊ + 1
  · rw [Nat.cast_sub h]
    push_cast
    have h1 : (⌊S + t⌋₊ : ℝ) ≤ max (S + t) 0 := by
      rcases le_or_gt 0 (S + t) with h0 | h0
      · exact le_trans (Nat.floor_le h0) (le_max_left _ _)
      · rw [Nat.floor_of_nonpos h0.le]; simp
    have h2 : S - t ≤ (⌈S - t⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (0 : ℝ) ≤ ⌈S - t⌉₊ := Nat.cast_nonneg _
    rcases le_or_gt 0 (S + t) with h0 | h0
    · rw [max_eq_left h0] at h1
      linarith
    · rw [max_eq_right h0.le] at h1
      linarith
  · push_neg at h
    rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
    linarith

theorem small_sub (x B v : ℕ) (hv : v ≤ B) (S : ℝ) :
    (Finset.Icc 1 x).filter (fun y => (Nat.divisors y).card = v) ⊆
      (Finset.Icc 1 x).filter (fun y => S - B ≤ |((y.primeFactors.card : ℕ) : ℝ) - S|) := by
  intro y hy
  rw [Finset.mem_filter, Finset.mem_Icc] at hy
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨hy.1, ?_⟩
  have h1 := omega_lt_d (show y ≠ 0 by have := hy.1.1; omega)
  rw [hy.2] at h1
  have h2 : ((y.primeFactors.card : ℕ) : ℝ) ≤ B := by exact_mod_cast (show y.primeFactors.card ≤ B by omega)
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

theorem sqf_ge (x : ℕ) : (x : ℝ) ≤ 4 * (((Finset.Icc 1 x).filter (fun y => Squarefree y)).card : ℝ) := by
  have hsub : Finset.Icc 1 x ⊆ (Finset.Icc 1 x).filter (fun y => Squarefree y) ∪
      (Finset.Icc 1 x).filter (fun y => ¬ Squarefree y) := by
    intro y hy
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : Squarefree y
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  have h2 := nonsqf x
  have h3 : x ≤ 4 * ((Finset.Icc 1 x).filter (fun y => Squarefree y)).card := by omega
  exact_mod_cast h3

theorem mode_main : ∀ B : ℕ, ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ m : ℕ, IsMode x m → B < m := by
  intro B
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (SS_tendsto.eventually_ge_atTop (max (2 * (B : ℝ)) (10 ^ 7)))
  refine ⟨max N₀ 1, fun x hx => ?_⟩
  have hS := hN₀ x (le_trans (le_max_left _ _) hx)
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  set S := SS x with hSdef
  have hS1 : 2 * (B : ℝ) ≤ S := le_trans (le_max_left _ _) hS
  have hS2 : (10 : ℝ) ^ 7 ≤ S := le_trans (le_max_right _ _) hS
  have hSpos : 0 < S := by linarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  set u := Real.sqrt S with hudef
  have hu : u ^ 2 = S := Real.sq_sqrt hSpos.le
  have hu3 : 3000 ≤ u := by
    have h1 : Real.sqrt (3000 ^ 2) ≤ Real.sqrt S := Real.sqrt_le_sqrt (by norm_num; linarith)
    rw [Real.sqrt_sq (by norm_num)] at h1
    exact h1
  set t := Real.sqrt (80 * S) with htdef
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 80 * S := Real.sq_sqrt (by linarith)
  have ht9 : t ≤ 9 * u := by
    have h81 : t ^ 2 ≤ (9 * u) ^ 2 := by nlinarith
    have : 0 ≤ 9 * u := by linarith
    nlinarith
  have htpos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  set W := Finset.Icc ⌈S - t⌉₊ ⌊S + t⌋₊ with hW
  set M := ((Finset.Icc 1 x).filter (fun y => Squarefree y ∧ y.primeFactors.card ∈ W)).card with hM
  apply core' x B M W le_rfl
  intro v hv
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  -- bad count
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hbad := cheb_count x t htpos
  rw [ht2, ← hSdef] at hbad
  set Bad := ((Finset.Icc 1 x).filter (fun y => t ≤ |((y.primeFactors.card : ℕ) : ℝ) - S|)).card with hBad
  have hBad16 : (Bad : ℝ) * 16 ≤ x := by
    have : (Bad : ℝ) * (80 * S) ≤ 5 * x * S := by nlinarith
    nlinarith
  -- M lower bound
  have hsq := sqf_ge x
  have hsub : (Finset.Icc 1 x).filter (fun y => Squarefree y) ⊆
      (Finset.Icc 1 x).filter (fun y => Squarefree y ∧ y.primeFactors.card ∈ W) ∪
        (Finset.Icc 1 x).filter (fun y => t ≤ |((y.primeFactors.card : ℕ) : ℝ) - S|) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hc : t ≤ |((y.primeFactors.card : ℕ) : ℝ) - S|
    · exact Or.inr ⟨hy.1, hc⟩
    · left
      refine ⟨hy.1, hy.2, ?_⟩
      push_neg at hc
      rw [abs_lt] at hc
      rw [hW, Finset.mem_Icc]
      constructor
      · exact Nat.ceil_le.mpr (by linarith)
      · exact Nat.le_floor (by linarith)
  have hM1 : (((Finset.Icc 1 x).filter (fun y => Squarefree y)).card : ℝ) ≤ M + Bad := by
    have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    exact_mod_cast this
  have hM2 : 3 * (x : ℝ) ≤ 16 * M := by linarith
  -- small count
  have hsmall := cheb_count x (S - B) (by linarith)
  rw [← hSdef] at hsmall
  have hfreq : (freq x v : ℝ) ≤ ((Finset.Icc 1 x).filter
      (fun y => S - B ≤ |((y.primeFactors.card : ℕ) : ℝ) - S|)).card := by
    exact_mod_cast Finset.card_le_card (small_sub x B v hv S)
  have hF : (freq x v : ℝ) * (S - B) ^ 2 ≤ 5 * x * S := by
    have h0 : 0 ≤ (S - B) ^ 2 := sq_nonneg _
    have : (freq x v : ℝ) * (S - B) ^ 2 ≤ 3 * x * S + 2 * S := le_trans (mul_le_mul_of_nonneg_right hfreq h0) hsmall
    nlinarith
  have hWc := W_card S t ht0
  have hP := poly_ineq S B u t hB0 hS1 hu hu3 ht9 ht0
  have hSB : 0 < (S - B) ^ 2 := by
    have : 0 < S - B := by linarith
    positivity
  have key : (freq x v : ℝ) * W.card * (S - B) ^ 2 < M * (S - B) ^ 2 := by
    have hc0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    have hf0 : (0 : ℝ) ≤ freq x v := Nat.cast_nonneg _
    have e1 : (freq x v : ℝ) * W.card * (S - B) ^ 2 ≤ 5 * x * S * (2 * t + 1) := by
      calc (freq x v : ℝ) * W.card * (S - B) ^ 2 = (freq x v : ℝ) * (S - B) ^ 2 * W.card := by ring
        _ ≤ 5 * x * S * (2 * t + 1) := mul_le_mul hF hWc hc0 (by positivity)
    have e2 : 5 * x * S * (2 * t + 1) * 16 < 3 * x * (S - B) ^ 2 := by nlinarith
    nlinarith
  have key2 : (freq x v : ℝ) * W.card < M := lt_of_mul_lt_mul_right key hSB.le
  exact_mod_cast key2

end W342

theorem OMA.solution : type_of% @OMA.S_mo_342473.main := W342.mode_main
