import OMAStatements.S_oeis_a090907

namespace OMA.Aux090907

open Finset

/-! ### Legendre part -/

lemma g_core (x y z s m q1 q2 : ℕ) (hs : 0 < s) (h1 : 5 * y < 3 * z) (h2 : y < 2 * x)
    (hy : m * s ≤ y) (hy2 : y < m * s + s) (hz : z < q1 * s + s) (hz2 : q1 * s ≤ z)
    (hx : x < q2 * s + s) :
    2 * m ≤ q1 + q2 + 1 ∧
    ((2 * s ≤ z ∨ y < s) → 2 * m ≤ q1 + q2) ∧
    (2 * s + 2 * y ≤ z + x → 2 * m + 1 ≤ q1 + q2) := by
  have hzx : 2 * y < z + x := by omega
  refine ⟨?_, ?_, ?_⟩
  · have e : (2 * m) * s < (q1 + q2 + 2) * s := by nlinarith
    have := Nat.lt_of_mul_lt_mul_right e
    omega
  · intro h
    rcases h with h | h
    · have e0 : 2 * s < (q1 + 1) * s := by nlinarith
      have e0 := Nat.lt_of_mul_lt_mul_right e0
      have e1 : (5 * m) * s < (3 * (q1 + 1)) * s := by nlinarith
      have e1 := Nat.lt_of_mul_lt_mul_right e1
      have e2 : m * s < (2 * (q2 + 1)) * s := by nlinarith
      have e2 := Nat.lt_of_mul_lt_mul_right e2
      omega
    · have e : m * s < 1 * s := by nlinarith
      have := Nat.lt_of_mul_lt_mul_right e
      omega
  · intro h
    have e : (2 * m + 2) * s < (q1 + q2 + 2) * s := by nlinarith
    have := Nat.lt_of_mul_lt_mul_right e
    omega

lemma g_ineqs (x y z s : ℕ) (hs : 0 < s) (h1 : 5 * y < 3 * z) (h2 : y < 2 * x) :
    2 * (y / s) ≤ z / s + x / s + 1 ∧
    ((2 * s ≤ z ∨ y < s) → 2 * (y / s) ≤ z / s + x / s) ∧
    (2 * s + 2 * y ≤ z + x → 2 * (y / s) + 1 ≤ z / s + x / s) :=
  g_core x y z s (y / s) (z / s) (x / s) hs h1 h2 (Nat.div_mul_le_self y s)
    (Nat.lt_div_mul_add hs) (Nat.lt_div_mul_add hs) (Nat.div_mul_le_self z s)
    (Nat.lt_div_mul_add hs)

lemma legendre_main (a b c : ℕ) (hab : a ≤ b) (hb : b < 2 * a) (hcb : 5 * b < 3 * c)
    (hbig : 71 ≤ b) (hnp : ∀ r, r.Prime → r ≤ 2 * b → r ≤ c) (p : ℕ) (hp : p.Prime) :
    padicValNat p (2 * b).factorial + padicValNat p (2 * b).factorial ≤
      padicValNat p (2 * c).factorial + padicValNat p (2 * a).factorial := by
  have hcb' : b < c := by omega
  have e : ∀ n, n ≤ 2 * c → padicValNat p n.factorial = ∑ i ∈ Ico 1 (2 * c + 1), n / p ^ i := by
    intro n hn
    have : Fact p.Prime := ⟨hp⟩
    exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self p n) (by omega))
  rw [e (2*b) (by omega), e (2*c) le_rfl, e (2*a) (by omega)]
  have hp2 : 2 ≤ p := hp.two_le
  have hsum_ind : ∑ i ∈ Ico 1 (2 * c + 1),
      (if c < p ^ i ∧ p ^ i ≤ 2 * b then 1 else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    try simp only [Nat.cast_id]
    apply Finset.card_le_one.2
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : p ^ (i+1) ≤ p ^ j := Nat.pow_le_pow_right (by omega) h
      have : p ^ (i+1) = p ^ i * p := pow_succ p i
      nlinarith [hi.2.1, hj.2.2]
    · have : p ^ (j+1) ≤ p ^ i := Nat.pow_le_pow_right (by omega) h
      have : p ^ (j+1) = p ^ j * p := pow_succ p j
      nlinarith [hj.2.1, hi.2.2]
  have hgen : ∀ i, 2 * (2 * b / p ^ i) ≤ 2 * c / p ^ i + 2 * a / p ^ i +
      (if c < p ^ i ∧ p ^ i ≤ 2 * b then 1 else 0) := by
    intro i
    have hs : 0 < p ^ i := pow_pos (by omega) i
    obtain ⟨G1, G2, -⟩ := g_ineqs (2*a) (2*b) (2*c) (p^i) hs (by omega) (by omega)
    split_ifs with h
    · omega
    · have : 2 * p ^ i ≤ 2 * c ∨ 2 * b < p ^ i := by
        by_contra hc; push_neg at hc; exact h ⟨by omega, by omega⟩
      have := G2 this
      omega
  have hfin : ∑ i ∈ Ico 1 (2 * c + 1), 2 * (2 * b / p ^ i) ≤
      ∑ i ∈ Ico 1 (2 * c + 1), (2 * c / p ^ i + 2 * a / p ^ i) := by
    by_cases hsmall : 2 * p + 2 * (2 * b) ≤ 2 * c + 2 * a
    · have hterm : ∀ i ∈ Ico 1 (2 * c + 1), 2 * (2 * b / p ^ i) + (if i = 1 then 1 else 0) ≤
          (2 * c / p ^ i + 2 * a / p ^ i) + (if c < p ^ i ∧ p ^ i ≤ 2 * b then 1 else 0) := by
        intro i hi
        by_cases h1 : i = 1
        · subst h1
          obtain ⟨-, -, G3⟩ := g_ineqs (2*a) (2*b) (2*c) (p^1) (by simp; omega) (by omega)
            (by omega)
          have := G3 (by simpa using hsmall)
          simp only [if_true]
          omega
        · have := hgen i
          rw [if_neg h1]
          omega
      have hs := Finset.sum_le_sum hterm
      have hd : ∑ i ∈ Ico 1 (2 * c + 1), (if i = 1 then 1 else 0) = 1 := by
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_Ico]
        rw [if_pos (by omega)]
      simp only [Finset.sum_add_distrib] at hs ⊢
      rw [hd] at hs
      omega
    · apply Finset.sum_le_sum
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
      have hind0 : ¬ (c < p ^ i ∧ p ^ i ≤ 2 * b) := by
        rintro ⟨h1, h2⟩
        rcases Nat.eq_or_lt_of_le hi1 with h | h
        · subst h
          simp only [pow_one] at h1 h2
          have := hnp p hp h2
          omega
        · have hp2' : p ^ 2 ≤ p ^ i := Nat.pow_le_pow_right (by omega) h
          have h12 : 2 * b + 1 ≤ 12 * p := by omega
          have : (2 * b + 1) * (2 * b + 1) ≤ (12 * p) * (12 * p) := Nat.mul_le_mul h12 h12
          have : 2 * b < p ^ 2 := by nlinarith
          omega
      have := hgen i
      rw [if_neg hind0] at this
      omega
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hfin
  omega

lemma fact_dvd (a b c : ℕ) (hab : a ≤ b) (hb : b < 2 * a) (hcb : 5 * b < 3 * c)
    (hbig : 71 ≤ b) (hnp : ∀ r, r.Prime → r ≤ 2 * b → r ≤ c) :
    (2 * b).factorial * (2 * b).factorial ∣ (2 * c).factorial * (2 * a).factorial := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity)]
  exact legendre_main a b c hab hb hcb hbig hnp p hp

lemma fact_mul_prod (m n : ℕ) (h : m ≤ n) :
    m.factorial * ∏ i ∈ Icc (m + 1) n, i = n.factorial := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ih, Nat.factorial_succ]
    ring

lemma prod_dvd_of_fact (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (h : (2 * b).factorial * (2 * b).factorial ∣ (2 * c).factorial * (2 * a).factorial) :
    (∏ i ∈ Icc (2 * a + 1) (2 * b), i) ∣ ∏ i ∈ Icc (2 * b + 1) (2 * c), i := by
  have e1 := fact_mul_prod (2*a) (2*b) (by omega)
  have e2 := fact_mul_prod (2*b) (2*c) (by omega)
  rw [← e2, ← e1] at h
  have hne : (2 * a).factorial * (2 * a).factorial * ∏ i ∈ Icc (2 * a + 1) (2 * b), i ≠ 0 := by
    have : ∏ i ∈ Icc (2 * a + 1) (2 * b), i ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro i hi; simp at hi; omega
    positivity
  have : (2 * a).factorial * (2 * a).factorial * (∏ i ∈ Icc (2 * a + 1) (2 * b), i) *
      (∏ i ∈ Icc (2 * a + 1) (2 * b), i) ∣ (2 * a).factorial * (2 * a).factorial *
      (∏ i ∈ Icc (2 * a + 1) (2 * b), i) * ∏ i ∈ Icc (2 * b + 1) (2 * c), i := by
    convert h using 1 <;> ring
  exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hne)).1 this

/-! ### sInf step -/

lemma sInf_step (L M c : ℕ) (hc : c.Prime) (hLc : L < c) (hcM : c ≤ M) (hM : M < 2 * c)
    (hdiv : (∏ i ∈ Icc (L + 1) M, i) ∣ ∏ i ∈ Icc (M + 1) (2 * c), i) :
    sInf {e : ℕ | M < e ∧ (∏ i ∈ Icc (L + 1) M, i) ∣ ∏ i ∈ Icc (M + 1) e, i} = 2 * c := by
  have hmem : 2 * c ∈ {e : ℕ | M < e ∧ (∏ i ∈ Icc (L + 1) M, i) ∣ ∏ i ∈ Icc (M + 1) e, i} := by
    simp only [Set.mem_setOf_eq]; exact ⟨by omega, hdiv⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  intro e he
  simp only [Set.mem_setOf_eq] at he
  obtain ⟨he1, he2⟩ := he
  by_contra hlt
  push_neg at hlt
  have h1 : c ∣ ∏ i ∈ Icc (L + 1) M, i := Finset.dvd_prod_of_mem _ (by simp; omega)
  have h2 := dvd_trans h1 he2
  obtain ⟨i, hi, hci⟩ := (Prime.dvd_finsetProd_iff hc.prime _).1 h2
  simp only [Finset.mem_Icc] at hi
  obtain ⟨k, rfl⟩ := hci
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith

lemma sInf_of (S : Set ℕ) (m : ℕ) (hm : m ∈ S) (hlow : ∀ e < m, e ∉ S) : sInf S = m :=
  le_antisymm (Nat.sInf_le hm) (le_csInf ⟨m, hm⟩ (fun e he => not_lt.1 (fun h => hlow e h he)))

lemma sup_prime (lo hi c : ℕ) (hc : c.Prime) (h1 : lo ≤ c) (h2 : c ≤ hi)
    (hmax : ∀ r, r.Prime → r ≤ hi → r ≤ c) :
    ((Icc lo hi).filter Nat.Prime).sup id = c := by
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    exact hmax r hr.2 hr.1.2
  · exact Finset.le_sup (f := id) (by simp [hc]; omega)

end OMA.Aux090907
namespace OMA.Aux090907

open Finset Real

noncomputable def ps (n : ℕ) : ℝ := Chebyshev.psi n

lemma ps_eq (n : ℕ) : ps n = ∑ m ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt m := by
  simp [ps, Chebyshev.psi]

lemma ps_mono {m n : ℕ} (h : m ≤ n) : ps m ≤ ps n :=
  Chebyshev.psi_mono (by exact_mod_cast h)

lemma ps_nonneg (n : ℕ) : 0 ≤ ps n := Chebyshev.psi_nonneg _

lemma log_fact (n : ℕ) : Real.log (n.factorial : ℝ) =
    ∑ m ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt m * ((n / m : ℕ) : ℝ) := by
  rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, ArithmeticFunction.vonMangoldt_mul_zeta]
  simp only [ArithmeticFunction.log_apply]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      Finset.sum_Ioc_succ_top (by omega)]
    ring

lemma log_fact_div (n k : ℕ) : Real.log ((n / k).factorial : ℝ) =
    ∑ m ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt m * ((n / m / k : ℕ) : ℝ) := by
  rw [log_fact]
  have e : ∀ m, n / k / m = n / m / k := by
    intro m; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [Finset.sum_congr rfl (fun m _ => by rw [e m])]
  apply Finset.sum_subset (Finset.Ioc_subset_Ioc_right (Nat.div_le_self n k))
  intro m hm hm'
  simp only [Finset.mem_Ioc, not_and, not_le] at hm hm'
  have : n / m / k = 0 := by rw [← e]; exact Nat.div_eq_of_lt (hm' hm.1)
  simp [this]

noncomputable def Lf (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - Real.log ((n / 2).factorial : ℝ) - Real.log ((n / 3).factorial : ℝ)
    - Real.log ((n / 5).factorial : ℝ) + Real.log ((n / 30).factorial : ℝ)

lemma Lf_eq (n : ℕ) : Lf n = ∑ m ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt m *
    (((n / m : ℕ) : ℝ) - ((n / m / 2 : ℕ) : ℝ) - ((n / m / 3 : ℕ) : ℝ) - ((n / m / 5 : ℕ) : ℝ)
      + ((n / m / 30 : ℕ) : ℝ)) := by
  rw [Lf, log_fact, log_fact_div n 2, log_fact_div n 3, log_fact_div n 5, log_fact_div n 30,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

lemma pw_up (j : ℕ) : ((j : ℕ) : ℝ) - ((j / 2 : ℕ) : ℝ) - ((j / 3 : ℕ) : ℝ) - ((j / 5 : ℕ) : ℝ)
    + ((j / 30 : ℕ) : ℝ) ≤ (if 1 ≤ j then (1 : ℝ) else 0) := by
  have h : j + j / 30 ≤ j / 2 + j / 3 + j / 5 + (if 1 ≤ j then 1 else 0) := by
    split_ifs <;> omega
  have h' : ((j + j / 30 : ℕ) : ℝ) ≤ ((j / 2 + j / 3 + j / 5 + (if 1 ≤ j then 1 else 0) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

lemma pw_lo (j : ℕ) : (if 1 ≤ j then (1 : ℝ) else 0) - (if 6 ≤ j then (1 : ℝ) else 0)
    + (if 7 ≤ j then (1 : ℝ) else 0) - (if 10 ≤ j then (1 : ℝ) else 0) ≤
    ((j : ℕ) : ℝ) - ((j / 2 : ℕ) : ℝ) - ((j / 3 : ℕ) : ℝ) - ((j / 5 : ℕ) : ℝ)
    + ((j / 30 : ℕ) : ℝ) := by
  have h : (if 1 ≤ j then 1 else 0) + (if 7 ≤ j then 1 else 0) + j / 2 + j / 3 + j / 5 ≤
      j + j / 30 + (if 6 ≤ j then 1 else 0) + (if 10 ≤ j then 1 else 0) := by
    split_ifs <;> omega
  have h' : (((if 1 ≤ j then 1 else 0) + (if 7 ≤ j then 1 else 0) + j / 2 + j / 3 + j / 5 : ℕ) : ℝ)
      ≤ ((j + j / 30 + (if 6 ≤ j then 1 else 0) + (if 10 ≤ j then 1 else 0) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

lemma sum_ind (n k : ℕ) (hk : 0 < k) :
    ∑ m ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt m * (if k ≤ n / m then (1 : ℝ) else 0) =
      ps (n / k) := by
  rw [ps_eq]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hmn⟩, hk'⟩
    refine ⟨h0, ?_⟩
    rw [Nat.le_div_iff_mul_le hk]
    rw [Nat.le_div_iff_mul_le h0] at hk'
    rw [Nat.mul_comm]; exact hk'
  · rintro ⟨h0, hm⟩
    rw [Nat.le_div_iff_mul_le hk] at hm
    refine ⟨⟨h0, le_trans (Nat.le_mul_of_pos_right m hk) hm⟩, ?_⟩
    rw [Nat.le_div_iff_mul_le h0, Nat.mul_comm]; exact hm

lemma psi_up_rel (n : ℕ) : ps n ≤ Lf n + ps (n / 6) - ps (n / 7) + ps (n / 10) := by
  have e1 := sum_ind n 1 one_pos
  have e6 := sum_ind n 6 (by norm_num)
  have e7 := sum_ind n 7 (by norm_num)
  have e10 := sum_ind n 10 (by norm_num)
  rw [Nat.div_one] at e1
  have h : ∑ m ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt m *
      ((if 1 ≤ n / m then (1 : ℝ) else 0) - (if 6 ≤ n / m then (1 : ℝ) else 0)
        + (if 7 ≤ n / m then (1 : ℝ) else 0) - (if 10 ≤ n / m then (1 : ℝ) else 0)) ≤ Lf n := by
    rw [Lf_eq]
    apply Finset.sum_le_sum
    intro m _
    exact mul_le_mul_of_nonneg_left (pw_lo _) ArithmeticFunction.vonMangoldt_nonneg
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e6, e7, e10] at h
  linarith

lemma psi_lo_rel (n : ℕ) : Lf n ≤ ps n := by
  have e1 := sum_ind n 1 one_pos
  rw [Nat.div_one] at e1
  rw [← e1, Lf_eq]
  apply Finset.sum_le_sum
  intro m _
  exact mul_le_mul_of_nonneg_left (pw_up _) ArithmeticFunction.vonMangoldt_nonneg

lemma st_up (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ n * Real.log n - n + Real.log n / 2 + 1 := by
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, zero_add,
    Stirling.stirlingSeq_one] at h
  have hpos : 0 < Stirling.stirlingSeq n := by
    have := Stirling.stirlingSeq'_pos (n - 1)
    rwa [Nat.sub_add_cancel hn] at this
  have hl := Real.log_le_log hpos h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne'
    (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne', Real.log_exp,
    Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hl
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Real.log_mul (by norm_num) hn0, Real.log_div hn0 (Real.exp_pos 1).ne', Real.log_exp] at hl
  have : (n : ℝ) * (Real.log n - 1) = n * Real.log n - n := by ring
  linarith

lemma st_lo (n : ℕ) (hn : 1 ≤ n) :
    n * Real.log n - n + Real.log n / 2 ≤ Real.log (n.factorial : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (n := n) (by omega)
  have : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  linarith

lemma logs : 0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 ∧
    (84 / 53) * Real.log 2 ≤ Real.log 3 ∧ Real.log 3 ≤ (65 / 41) * Real.log 2 ∧
    (65 / 28) * Real.log 2 ≤ Real.log 5 ∧ Real.log 5 ≤ (72 / 31) * Real.log 2 := by
  have a1 := Real.log_le_log (by norm_num : (0:ℝ) < 2 ^ 84) (by norm_num : (2:ℝ) ^ 84 ≤ 3 ^ 53)
  have a2 := Real.log_le_log (by norm_num : (0:ℝ) < 3 ^ 41) (by norm_num : (3:ℝ) ^ 41 ≤ 2 ^ 65)
  have a3 := Real.log_le_log (by norm_num : (0:ℝ) < 2 ^ 65) (by norm_num : (2:ℝ) ^ 65 ≤ 5 ^ 28)
  have a4 := Real.log_le_log (by norm_num : (0:ℝ) < 5 ^ 31) (by norm_num : (5:ℝ) ^ 31 ≤ 2 ^ 72)
  simp only [Real.log_pow] at a1 a2 a3 a4
  push_cast at a1 a2 a3 a4
  refine ⟨Real.log_two_gt_d9, Real.log_two_lt_d9, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma Lf30 (Q : ℕ) (hQ : 1 ≤ Q) :
    (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) * Q
        - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log Q) / 2 - 3 ≤ Lf (30 * Q) ∧
      Lf (30 * Q) ≤ (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) * Q + 2 := by
  have d2 : 30 * Q / 2 = 15 * Q := by omega
  have d3 : 30 * Q / 3 = 10 * Q := by omega
  have d5 : 30 * Q / 5 = 6 * Q := by omega
  have d30 : 30 * Q / 30 = Q := by omega
  rw [Lf, d2, d3, d5, d30]
  have u1 := st_up (30 * Q) (by omega)
  have u2 := st_up (15 * Q) (by omega)
  have u3 := st_up (10 * Q) (by omega)
  have u4 := st_up (6 * Q) (by omega)
  have u5 := st_up Q hQ
  have l1 := st_lo (30 * Q) (by omega)
  have l2 := st_lo (15 * Q) (by omega)
  have l3 := st_lo (10 * Q) (by omega)
  have l4 := st_lo (6 * Q) (by omega)
  have l5 := st_lo Q hQ
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have L30 : Real.log ((30 * Q : ℕ) : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 + Real.log Q := by
    push_cast
    rw [show (30:ℝ) * Q = 2 * 3 * 5 * Q by ring, Real.log_mul, Real.log_mul, Real.log_mul] <;>
      positivity
  have L15 : Real.log ((15 * Q : ℕ) : ℝ) = Real.log 3 + Real.log 5 + Real.log Q := by
    push_cast
    rw [show (15:ℝ) * Q = 3 * 5 * Q by ring, Real.log_mul, Real.log_mul] <;> positivity
  have L10 : Real.log ((10 * Q : ℕ) : ℝ) = Real.log 2 + Real.log 5 + Real.log Q := by
    push_cast
    rw [show (10:ℝ) * Q = 2 * 5 * Q by ring, Real.log_mul, Real.log_mul] <;> positivity
  have L6 : Real.log ((6 * Q : ℕ) : ℝ) = Real.log 2 + Real.log 3 + Real.log Q := by
    push_cast
    rw [show (6:ℝ) * Q = 2 * 3 * Q by ring, Real.log_mul, Real.log_mul] <;> positivity
  rw [L30] at u1 l1
  rw [L15] at u2 l2
  rw [L10] at u3 l3
  rw [L6] at u4 l4
  push_cast at u1 u2 u3 u4 l1 l2 l3 l4
  have hlq : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  constructor <;> nlinarith

lemma LB (n : ℕ) : 0.92 * (n : ℝ) - 35 ≤ ps n := by
  rcases Nat.lt_or_ge n 30 with h | h
  · have : (n : ℝ) ≤ 29 := by exact_mod_cast (by omega : n ≤ 29)
    linarith [ps_nonneg n]
  · have hq1 : 1 ≤ n / 30 := by omega
    have h30 : 30 * (n / 30) ≤ n := by omega
    have h30' : n ≤ 30 * (n / 30) + 29 := by omega
    have hm := ps_mono h30
    have hl := psi_lo_rel (30 * (n / 30))
    obtain ⟨hL, -⟩ := Lf30 (n / 30) hq1
    have hqpos : (0 : ℝ) < ((n / 30 : ℕ) : ℝ) := by exact_mod_cast hq1
    have hlogq : Real.log ((n / 30 : ℕ) : ℝ) ≤ ((n / 30 : ℕ) : ℝ) / 1000
        + 3 * Real.log 2 + 3 * Real.log 5 - 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((n / 30 : ℕ) : ℝ) / 1000 by positivity)
      rw [Real.log_div hqpos.ne' (by norm_num)] at this
      have h1000 : Real.log 1000 = 3 * Real.log 2 + 3 * Real.log 5 := by
        rw [show (1000:ℝ) = 2 ^ 3 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow]
        push_cast; ring
      linarith
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := logs
    have hA : 27.6366 ≤ 14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5 := by linarith
    have hA' := mul_le_mul_of_nonneg_right hA hqpos.le
    have hn' : (n : ℝ) ≤ 30 * ((n / 30 : ℕ) : ℝ) + 29 := by exact_mod_cast h30'
    linarith

lemma step (β C : ℝ) (hβ : 0 ≤ β) (h : ∀ m : ℕ, ps m ≤ β * m + C) (n : ℕ) :
    ps n ≤ (0.7901 + 4 * β / 15) * n + (2 * C + 8 * β + 61.5) := by
  have hQ1 : 1 ≤ n / 30 + 1 := by omega
  have hnQ : n ≤ 30 * (n / 30 + 1) := by omega
  have hQn : 30 * (n / 30 + 1) ≤ n + 30 := by omega
  have h1 := ps_mono hnQ
  have h2 := psi_up_rel (30 * (n / 30 + 1))
  rw [show 30 * (n / 30 + 1) / 6 = 5 * (n / 30 + 1) by omega,
    show 30 * (n / 30 + 1) / 10 = 3 * (n / 30 + 1) by omega] at h2
  have h7 : 30 * (n / 30 + 1) ≤ 7 * (30 * (n / 30 + 1) / 7) + 6 := by omega
  have h3 := LB (30 * (n / 30 + 1) / 7)
  have h4 := h (5 * (n / 30 + 1))
  have h5 := h (3 * (n / 30 + 1))
  obtain ⟨-, hU⟩ := Lf30 (n / 30 + 1) hQ1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := logs
  have hA : 14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5 ≤ 27.6441 := by linarith
  have hQpos : (0:ℝ) ≤ ((n / 30 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA' := mul_le_mul_of_nonneg_right hA hQpos
  have h7' : (30 : ℝ) * ((n / 30 + 1 : ℕ) : ℝ) ≤ 7 * ((30 * (n / 30 + 1) / 7 : ℕ) : ℝ) + 6 := by
    exact_mod_cast h7
  have hQn' : (30 : ℝ) * ((n / 30 + 1 : ℕ) : ℝ) ≤ n + 30 := by exact_mod_cast hQn
  have hβQ := mul_le_mul_of_nonneg_left hQn' hβ
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  push_cast at h4 h5 h7' hQn' hβQ hA' hU ⊢
  linarith

lemma U0 (m : ℕ) : ps m ≤ 5.3863 * m + 0 := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) m)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  obtain ⟨a1, a2, -⟩ := logs
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have : (Real.log 4 + 4) * m ≤ 5.3863 * m := mul_le_mul_of_nonneg_right (by linarith) hm
  simp only [ps]; linarith

lemma U1 (m : ℕ) : ps m ≤ 2.2265 * m + 105 := by
  have := step _ _ (by norm_num) U0 m; have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
lemma U2 (m : ℕ) : ps m ≤ 1.3839 * m + 290 := by
  have := step _ _ (by norm_num) U1 m; have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
lemma U3 (m : ℕ) : ps m ≤ 1.1592 * m + 653 := by
  have := step _ _ (by norm_num) U2 m; have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
lemma U4 (m : ℕ) : ps m ≤ 1.0993 * m + 1377 := by
  have := step _ _ (by norm_num) U3 m; have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
lemma U5 (m : ℕ) : ps m ≤ 1.0833 * m + 2825 := by
  have := step _ _ (by norm_num) U4 m; have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
lemma U6 (m : ℕ) : ps m ≤ 1.079 * m + 5721 := by
  have := step _ _ (by norm_num) U5 m; have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith

lemma psi_real (y : ℝ) (hy : 0 ≤ y) : Chebyshev.psi y ≤ 1.3839 * y + 290 := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have := U2 ⌊y⌋₊
  have hf : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy
  simp only [ps] at this
  linarith

lemma big (b : ℕ) (hb : 230000 ≤ b) : ∃ p, p.Prime ∧ 5 * b < 3 * p ∧ p < 2 * b := by
  by_contra hne
  push_neg at hne
  have hθ : Chebyshev.theta ((2 * b - 1 : ℕ) : ℝ) = Chebyshev.theta ((5 * b / 3 : ℕ) : ℝ) := by
    simp only [Chebyshev.theta, Nat.floor_natCast]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h0, hpn⟩, hp⟩
      refine ⟨⟨h0, ?_⟩, hp⟩
      by_contra hc
      have := hne p hp (by omega)
      omega
    · rintro ⟨⟨h0, hpm⟩, hp⟩
      exact ⟨⟨h0, by omega⟩, hp⟩
  set x : ℝ := ((2 * b - 1 : ℕ) : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast (by omega : 1 ≤ 2 * b - 1)
  have hxb : x = 2 * (b : ℝ) - 1 := by rw [hx]; push_cast [show 1 ≤ 2 * b by omega]; ring
  have cp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  set s : ℝ := x ^ ((2 : ℝ)⁻¹) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by linarith) _
  have hs2 : s ^ 2 = x := by
    rw [hs]
    have := Real.rpow_inv_natCast_pow (x := x) (n := 2) (by linarith) (by norm_num)
    simpa using this
  have e3 : x ^ ((3 : ℝ)⁻¹) ≤ s := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have e5 : x ^ ((5 : ℝ)⁻¹) ≤ s := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have p2 := psi_real s hs0
  have p3 := psi_real _ (Real.rpow_nonneg (show (0:ℝ) ≤ x by linarith) ((3 : ℝ)⁻¹))
  have p5 := psi_real _ (Real.rpow_nonneg (show (0:ℝ) ≤ x by linarith) ((5 : ℝ)⁻¹))
  have hlow := LB (2 * b - 1)
  have hup := U6 (5 * b / 3)
  have htp := Chebyshev.theta_le_psi (((5 * b / 3 : ℕ) : ℝ))
  have hm : (3 : ℝ) * ((5 * b / 3 : ℕ) : ℝ) ≤ 5 * b := by exact_mod_cast (by omega : 3 * (5 * b / 3) ≤ 5 * b)
  simp only [ps] at hlow hup
  rw [← hx] at hlow
  have hbb : (230000 : ℝ) ≤ b := by exact_mod_cast hb
  have hsb : (678 : ℝ) ≤ s := by
    by_contra hc
    push_neg at hc
    have := mul_self_lt_mul_self hs0 hc
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hsb) hs0]

def chainOK : List ℕ → Bool
  | a :: b :: t => decide (5 * b < 6 * a) && chainOK (b :: t)
  | _ => true

lemma chain_spec : ∀ (l : List ℕ) (q : ℕ), chainOK (q :: l) = true → (∀ p ∈ q :: l, p.Prime) →
    ∀ b, q < 2 * b → (∃ p ∈ l, 2 * b ≤ p) → ∃ p, p.Prime ∧ 5 * b < 3 * p ∧ p < 2 * b := by
  intro l
  induction l with
  | nil => intro q _ _ b _ h; simp at h
  | cons r t ih =>
    intro q hok hpr b hqb hex
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases h : 2 * b ≤ r
    · exact ⟨q, hpr q (by simp), by omega, hqb⟩
    · apply ih r hok.2 (fun p hp => hpr p (List.mem_cons_of_mem _ hp)) b (by omega)
      obtain ⟨p, hp, hp2⟩ := hex
      rcases List.mem_cons.1 hp with rfl | hp'
      · omega
      · exact ⟨p, hp', hp2⟩

lemma small (b : ℕ) (hb : 15 ≤ b) (hb2 : b < 230000) :
    ∃ p, p.Prime ∧ 5 * b < 3 * p ∧ p < 2 * b := by
  apply chain_spec [31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409, 487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981, 7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051, 63659, 76387, 91639, 109961, 131947, 158329, 189989, 227977, 273569, 328277, 393931, 472711] 29 (by decide) _ b (by omega) ⟨472711, by simp, by omega⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma primeP (b : ℕ) (hb : 15 ≤ b) : ∃ p, p.Prime ∧ 5 * b < 3 * p ∧ p < 2 * b := by
  rcases Nat.lt_or_ge b 230000 with h | h
  · exact small b hb h
  · exact big b h

end OMA.Aux090907
namespace OMA.Aux090907

open Finset OMA.S_oeis_a090907

lemma B_succ (k : ℕ) (hk : 1 ≤ k) :
    A006992 (k + 1) = Nat.findGreatest Nat.Prime (2 * A006992 k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

lemma B_basic (k : ℕ) (hk : 1 ≤ k) :
    (A006992 k).Prime ∧ A006992 k < A006992 (k + 1) ∧ A006992 (k + 1) < 2 * A006992 k ∧
    (A006992 (k + 1)).Prime ∧ (∀ r, r.Prime → r ≤ 2 * A006992 k → r ≤ A006992 (k + 1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : A006992 1 = 2 := rfl
    have h2 : A006992 2 = 3 := by
      rw [B_succ 1 le_rfl, h1]
      exact Nat.findGreatest_eq Nat.prime_three
    rw [h1, h2]
    refine ⟨Nat.prime_two, by omega, by omega, Nat.prime_three, ?_⟩
    intro r hr hr2
    have : r ≠ 4 := by rintro rfl; exact absurd hr (by norm_num)
    omega
  | succ k hk ih =>
    obtain ⟨-, -, -, hP, -⟩ := ih
    have hb2 := hP.two_le
    obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (A006992 (k + 1)) (by omega)
    have hpne : p ≠ 2 * A006992 (k + 1) := by
      rintro rfl; exact Nat.not_prime_mul (by omega) (by omega) hp
    have hpl : p ≤ 2 * A006992 (k + 1) - 1 := by omega
    have hfg := Nat.findGreatest_le (P := Nat.Prime) (2 * A006992 (k + 1) - 1)
    rw [B_succ (k + 1) (by omega)]
    refine ⟨hP, ?_, ?_, Nat.findGreatest_spec hpl hp, ?_⟩
    · exact lt_of_lt_of_le hp1 (Nat.le_findGreatest hpl hp)
    · omega
    · intro r hr hr2
      have : r ≠ 2 * A006992 (k + 1) := by
        rintro rfl; exact Nat.not_prime_mul (by omega) (by omega) hr
      exact Nat.le_findGreatest (by omega) hr

/-- index-flexible version -/
lemma B_basic' (k k1 : ℕ) (hk : 1 ≤ k) (hk1 : k1 = k + 1) :
    (A006992 k).Prime ∧ A006992 k < A006992 k1 ∧ A006992 k1 < 2 * A006992 k ∧
    (A006992 k1).Prime ∧ (∀ r, r.Prime → r ≤ 2 * A006992 k → r ≤ A006992 k1) := by
  subst hk1; exact B_basic k hk

lemma fg (n m : ℕ) (hmn : m ≤ n) (hm : m.Prime) (hk : ∀ k, m < k → k ≤ n → ¬ k.Prime) :
    Nat.findGreatest Nat.Prime n = m := by
  rw [Nat.findGreatest_eq_iff]
  exact ⟨hmn, fun _ => hm, fun k h1 h2 => hk k h1 h2⟩

lemma B_vals : A006992 4 = 7 ∧ A006992 5 = 13 ∧ A006992 6 = 23 ∧ A006992 7 = 43 ∧
    A006992 8 = 83 := by
  have h1 : A006992 1 = 2 := rfl
  have h2 : A006992 2 = 3 := by
    rw [B_succ 1 le_rfl, h1]; exact fg _ _ (by norm_num) (by norm_num) (by intro k _ _; omega)
  have h3 : A006992 3 = 5 := by
    rw [B_succ 2 (by norm_num), h2]
    exact fg _ _ (by norm_num) (by norm_num) (by intro k _ _; omega)
  have h4 : A006992 4 = 7 := by
    rw [B_succ 3 (by norm_num), h3]
    refine fg _ _ (by norm_num) (by norm_num) ?_
    intro k hk1 hk2
    have : k = 8 ∨ k = 9 := by omega
    rcases this with rfl | rfl <;> norm_num
  have h5 : A006992 5 = 13 := by
    rw [B_succ 4 (by norm_num), h4]
    exact fg _ _ (by norm_num) (by norm_num) (by intro k _ _; omega)
  have h6 : A006992 6 = 23 := by
    rw [B_succ 5 (by norm_num), h5]
    refine fg _ _ (by norm_num) (by norm_num) ?_
    intro k hk1 hk2
    have : k = 24 ∨ k = 25 := by omega
    rcases this with rfl | rfl <;> norm_num
  have h7 : A006992 7 = 43 := by
    rw [B_succ 6 (by norm_num), h6]
    refine fg _ _ (by norm_num) (by norm_num) ?_
    intro k hk1 hk2
    have : k = 44 ∨ k = 45 := by omega
    rcases this with rfl | rfl <;> norm_num
  have h8 : A006992 8 = 83 := by
    rw [B_succ 7 (by norm_num), h7]
    refine fg _ _ (by norm_num) (by norm_num) ?_
    intro k hk1 hk2
    have : k = 84 ∨ k = 85 := by omega
    rcases this with rfl | rfl <;> norm_num
  exact ⟨h4, h5, h6, h7, h8⟩

lemma B_mono (k j : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j) : A006992 k ≤ A006992 j := by
  induction j, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact le_trans ih (B_basic j (by omega)).2.1.le

lemma B_ratio (k k1 : ℕ) (hk : 4 ≤ k) (hk1 : k1 = k + 1) : 5 * A006992 k < 3 * A006992 k1 := by
  subst hk1
  obtain ⟨h4, h5, h6, -, -⟩ := B_vals
  rcases (show k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | h
  · rw [h4, h5]; norm_num
  · rw [h5, h6]; norm_num
  · have : 23 ≤ A006992 k := h6 ▸ B_mono 6 k (by norm_num) h
    obtain ⟨p, hp, hp1, hp2⟩ := primeP (A006992 k) (by omega)
    have := (B_basic k (by omega)).2.2.2.2 p hp (by omega)
    omega

lemma rowEnd_eq (n : ℕ) : rowEnd (n + 2) = sInf {e : ℕ | rowEnd (n + 1) < e ∧
      (∏ i ∈ Finset.Icc (rowEnd n + 1) (rowEnd (n + 1)), i) ∣
        ∏ i ∈ Finset.Icc (rowEnd (n + 1) + 1) e, i} := by
  rw [rowEnd]

lemma rowEnd_small : rowEnd 3 = 4 ∧ rowEnd 4 = 8 ∧ rowEnd 5 = 14 ∧ rowEnd 6 = 26 := by
  have r0 : rowEnd 0 = 0 := by rw [rowEnd]
  have r1 : rowEnd 1 = 1 := by rw [rowEnd]
  have r2 : rowEnd 2 = 2 := by
    rw [rowEnd_eq 0, r0, r1]
    refine sInf_of _ 2 ?_ ?_
    · simp only [Set.mem_setOf_eq]; exact ⟨by norm_num, by decide⟩
    · intro e he hmem; simp only [Set.mem_setOf_eq] at hmem; omega
  have r3 : rowEnd 3 = 4 := by
    rw [rowEnd_eq 1, r1, r2]
    refine sInf_of _ 4 ?_ ?_
    · simp only [Set.mem_setOf_eq]; exact ⟨by norm_num, by decide⟩
    · intro e he hmem
      simp only [Set.mem_setOf_eq] at hmem
      obtain ⟨h1, h2⟩ := hmem
      have : e = 3 := by omega
      subst this
      exact absurd h2 (by decide)
  have r4 : rowEnd 4 = 8 := by
    rw [rowEnd_eq 2, r2, r3]
    refine sInf_of _ 8 ?_ ?_
    · simp only [Set.mem_setOf_eq]; exact ⟨by norm_num, by decide⟩
    · intro e he hmem
      simp only [Set.mem_setOf_eq] at hmem
      obtain ⟨h1, h2⟩ := hmem
      have : e = 5 ∨ e = 6 ∨ e = 7 := by omega
      rcases this with rfl | rfl | rfl <;> exact absurd h2 (by decide)
  have r5 : rowEnd 5 = 14 := by
    rw [rowEnd_eq 3, r3, r4]
    exact sInf_step 4 8 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have r6 : rowEnd 6 = 26 := by
    rw [rowEnd_eq 4, r4, r5]
    exact sInf_step 8 14 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  exact ⟨r3, r4, r5, r6⟩

lemma div_step (j : ℕ) :
    (∏ i ∈ Icc (2 * A006992 (j + 4) + 1) (2 * A006992 (j + 5)), i) ∣
      ∏ i ∈ Icc (2 * A006992 (j + 5) + 1) (2 * A006992 (j + 6)), i := by
  obtain ⟨h4, h5, h6, h7, h8⟩ := B_vals
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj
  · rw [h4, h5, h6]; decide
  · rw [h5, h6, h7]; decide
  · rw [h6, h7, h8]
    apply prod_dvd_of_fact 23 43 83 (by norm_num) (by norm_num)
    rw [Nat.dvd_iff_mod_eq_zero]
    decide +kernel
  · have hb1 := B_basic' (j + 4) (j + 5) (by omega) rfl
    have hb2 := B_basic' (j + 5) (j + 6) (by omega) rfl
    apply prod_dvd_of_fact _ _ _ hb1.2.1.le hb2.2.1.le
    apply fact_dvd
    · exact hb1.2.1.le
    · exact hb1.2.2.1
    · exact B_ratio (j + 5) (j + 6) (by omega) rfl
    · have := B_mono 8 (j + 5) (by norm_num) (by omega); omega
    · exact hb2.2.2.2.2

lemma main_ind (j : ℕ) :
    rowEnd (j + 6) = 2 * A006992 (j + 5) ∧ rowEnd (j + 5) = 2 * A006992 (j + 4) := by
  obtain ⟨h4, h5, h6, h7, h8⟩ := B_vals
  induction j with
  | zero =>
    obtain ⟨-, -, r5, r6⟩ := rowEnd_small
    rw [r5, r6, h4, h5]; simp
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ih1⟩
    rw [show j + 1 + 6 = (j + 5) + 2 from rfl, rowEnd_eq, show j + 5 + 1 = j + 6 from rfl,
      ih1, ih2, show j + 1 + 5 = j + 6 from rfl]
    have hb1 := B_basic' (j + 4) (j + 5) (by omega) rfl
    have hb2 := B_basic' (j + 5) (j + 6) (by omega) rfl
    have r1 := B_ratio (j + 4) (j + 5) (by omega) rfl
    have r2 := B_ratio (j + 5) (j + 6) (by omega) rfl
    exact sInf_step _ _ _ hb2.2.2.2.1 (by omega) (by omega) (by omega) (div_step j)

end OMA.Aux090907

open OMA.Aux090907 OMA.S_oeis_a090907 in
theorem OMA.solution : type_of% @OMA.S_oeis_a090907.main := by
  intro n hn
  obtain ⟨h4, h5, h6, h7, h8⟩ := B_vals
  obtain ⟨r3, r4, r5, r6⟩ := rowEnd_small
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  rw [show k + 5 - 1 = k + 4 by omega]
  rcases (show k = 0 ∨ 1 ≤ k by omega) with rfl | hk
  · have hm : maxPrime 4 = 7 := by
      rw [maxPrime, row, show 4 - 1 = 3 from rfl, r3, r4]
      refine sup_prime 5 8 7 (by norm_num) (by norm_num) (by norm_num) ?_
      intro r hr hr8
      have : r ≠ 8 := by rintro rfl; exact absurd hr (by norm_num)
      omega
    rw [show (0 : ℕ) + 4 = 4 from rfl, show (0 : ℕ) + 5 = 5 from rfl, hm, h4, r5]
    exact ⟨rfl, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨e1, e2⟩ := main_ind j
    rw [show j + 1 + 5 = j + 6 from rfl, e1, show j + 1 + 4 = j + 5 from rfl]
    have hmp : maxPrime (j + 5) = A006992 (j + 5) := by
      rw [maxPrime, row, show j + 5 - 1 = j + 4 from rfl, e2]
      have hb2 := B_basic' (j + 4) (j + 5) (by omega) rfl
      have hlow : rowEnd (j + 4) < A006992 (j + 5) := by
        rcases (show j = 0 ∨ 1 ≤ j by omega) with rfl | hj
        · rw [show (0:ℕ) + 4 = 4 from rfl, show (0:ℕ) + 5 = 5 from rfl, r4, h5]; norm_num
        · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          rw [show i + 1 + 4 = i + 5 from rfl, (main_ind i).2,
            show i + 1 + 5 = i + 6 from rfl]
          have q1 := B_ratio (i + 4) (i + 5) (by omega) rfl
          have q2 := B_ratio (i + 5) (i + 6) (by omega) rfl
          omega
      exact sup_prime _ _ _ hb2.2.2.2.1 (by omega) (by omega) hb2.2.2.2.2
    rw [hmp]; exact ⟨rfl, rfl⟩
