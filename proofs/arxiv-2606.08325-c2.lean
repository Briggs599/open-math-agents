import OMAStatements.S_arxiv_2606_08325_c2
import Mathlib

/-! The statement is false for `d = 3`, already for `P = x ^ 3`.

Let `B` be the union of the blocks `[2 M, 4 M)` with `M = 100 ^ k`. The digits in `B` are fair. The
digit `n` outside `B` is 1 with the probability `ε / n ^ (3/2)`, and these probabilities have a sum
of at most `1/2`.

* `R_3(s)` is at least a constant times `√s`: take two indices in the last block below `s / 11`, and
  for the third index whatever is missing (`interaction_lower`). So the series converges for every
  `c > 0` (`summable_main`).
* With probability at least `1/2` all digits outside `B` are 0. Then `X = a / 2 ^ (4 M) + r` with
  `0 ≤ r ≤ 2 / 2 ^ (200 M)`, so the binary digits of `X ^ 3` after the positions from `12 M` to
  `100 M` are 0, and `X ^ 3` is not normal in base 2 (`not_normal`). -/

open MeasureTheory ProbabilityTheory Filter Topology

namespace HubCE

open OMA.S_arxiv_2606_08325_c2

/-- The blocks of fair digits. -/
def InB (n : ℕ) : Prop := ∃ k : ℕ, 2 * 100 ^ k ≤ n ∧ n < 4 * 100 ^ k

/-! ### Independent digits with given probabilities -/

/-- The law of one digit. -/
noncomputable def bern (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem bern_prob (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (bern p) := by
  constructor
  have h : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
    rw [← ENNReal.ofReal_add h0 (by linarith), show p + (1 - p) = 1 by ring, ENNReal.ofReal_one]
  have h2 : bern p Set.univ = ENNReal.ofReal p * Measure.dirac true (Set.univ : Set Bool) +
      ENNReal.ofReal (1 - p) * Measure.dirac false (Set.univ : Set Bool) := by
    first
    | rfl
    | simp only [bern, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [h2, Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    mul_one, mul_one, h]

theorem bern_true (p : ℝ) : bern p {true} = ENNReal.ofReal p := by
  have h2 : bern p {true} = ENNReal.ofReal p * Measure.dirac true ({true} : Set Bool) +
      ENNReal.ofReal (1 - p) * Measure.dirac false ({true} : Set Bool) := by
    first
    | rfl
    | simp only [bern, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have h3 : Measure.dirac false ({true} : Set Bool) = 0 := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem]
    simp
  rw [h2, h3, Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one, mul_zero, add_zero]

theorem exists_space (p : ℕ → ℝ) (h0 : ∀ n, 0 ≤ p n) (h1 : ∀ n, p n ≤ 1) :
    ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧
      iIndepFun (fun (n : ℕ) (ω : ℕ → Bool) => ω n) μ ∧
      ∀ n, μ {ω | ω n = true} = ENNReal.ofReal (p n) := by
  haveI hb : ∀ n, IsProbabilityMeasure (bern (p n)) := fun n => bern_prob _ (h0 n) (h1 n)
  refine ⟨Measure.infinitePi (fun n => bern (p n)), inferInstance, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun n => bern (p n)) (X := fun (_ : ℕ) (b : Bool) => b)
      (fun _ => measurable_id)
  · intro n
    have h : (Measure.infinitePi (fun n => bern (p n))).map (fun ω : ℕ → Bool => ω n) =
        bern (p n) := Measure.infinitePi_map_eval (fun n => bern (p n)) n
    have h2 : (Measure.infinitePi (fun n => bern (p n))).map (fun ω : ℕ → Bool => ω n) {true} =
        Measure.infinitePi (fun n => bern (p n)) {ω | ω n = true} := by
      rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton true)]
      rfl
    rw [← h2, h, bern_true]

/-! ### The cube of a number with a long run of zeros -/

theorem zero_digits (x r : ℝ) (M a n : ℕ) (hM : 1 ≤ M) (hx : x = (a : ℝ) / 2 ^ (4 * M) + r)
    (hr0 : 0 ≤ r) (hr : r ≤ 2 * (1 / 2) ^ (200 * M)) (hx1 : x ≤ 1)
    (h1 : 12 * M ≤ n) (h2 : n < 100 * M) : ⌊(2 : ℝ) ^ (n + 1) * x ^ 3⌋ % 2 = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 ^ (4 * M) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 ^ (100 * M) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (a : ℝ) / D := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; positivity
  have hG8 : (8 : ℝ) ≤ G := by
    rw [hG]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (100 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hxq : x = q + r := by rw [hx, hq, hD]
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hx0 : 0 ≤ x := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hpow : (2 : ℝ) ^ (12 * M + t + 1) = D ^ 3 * 2 ^ t * 2 := by
    rw [hD, ← pow_mul, ← pow_add, ← pow_succ]
    congr 1
    omega
  have hDq : D ^ 3 * q ^ 3 = (a : ℝ) ^ 3 := by
    rw [hq, ← mul_pow]
    congr 1
    field_simp
  have hmain : (2 : ℝ) ^ (12 * M + t + 1) * q ^ 3 = 2 * ((a : ℝ) ^ 3 * 2 ^ t) := by
    rw [hpow]
    calc D ^ 3 * 2 ^ t * 2 * q ^ 3 = 2 * ((D ^ 3 * q ^ 3) * 2 ^ t) := by ring
      _ = _ := by rw [hDq]
  have hle : (2 : ℝ) ^ (12 * M + t + 1) ≤ G := by
    rw [hG]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℝ) ≤ 2 ^ (12 * M + t + 1) := by positivity
  have hrG : r * (G * G) ≤ 2 := by
    have e : ((1 : ℝ) / 2) ^ (200 * M) * (G * G) = 1 := by
      rw [hG, ← pow_add, show 100 * M + 100 * M = 200 * M by omega, ← mul_pow]
      norm_num
    calc r * (G * G) ≤ 2 * (1 / 2) ^ (200 * M) * (G * G) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
      _ = 2 * ((1 / 2) ^ (200 * M) * (G * G)) := by ring
      _ = 2 := by rw [e, mul_one]
  have hS0 : 0 ≤ x ^ 2 + x * q + q ^ 2 := by positivity
  have hS3 : x ^ 2 + x * q + q ^ 2 ≤ 3 := by
    have e1 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
    have e2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
    have e3 : x * q ≤ 1 := mul_le_one₀ hx1 hq0 hq1
    linarith
  have hdiff : x ^ 3 = q ^ 3 + r * (x ^ 2 + x * q + q ^ 2) := by
    rw [show r = x - q by linarith]
    ring
  have herr0 : 0 ≤ r * (x ^ 2 + x * q + q ^ 2) := mul_nonneg hr0 hS0
  have herr : (2 : ℝ) ^ (12 * M + t + 1) * (r * (x ^ 2 + x * q + q ^ 2)) < 1 := by
    have e1 : r * (x ^ 2 + x * q + q ^ 2) ≤ r * 3 := mul_le_mul_of_nonneg_left hS3 hr0
    have e2 : (2 : ℝ) ^ (12 * M + t + 1) * (r * (x ^ 2 + x * q + q ^ 2)) ≤ G * (r * 3) :=
      mul_le_mul hle e1 herr0 (by linarith)
    have e3 : G * (r * 3) * 8 ≤ G * (r * 3) * G :=
      mul_le_mul_of_nonneg_left hG8 (mul_nonneg (by linarith) (by linarith))
    have e4 : G * (r * 3) * G = 3 * (r * (G * G)) := by ring
    linarith
  have hfl : ⌊(2 : ℝ) ^ (12 * M + t + 1) * x ^ 3⌋ = 2 * ((a : ℤ) ^ 3 * 2 ^ t) := by
    rw [Int.floor_eq_iff]
    have hc : ((2 * ((a : ℤ) ^ 3 * 2 ^ t) : ℤ) : ℝ) = 2 * ((a : ℝ) ^ 3 * 2 ^ t) := by
      push_cast <;> ring
    have hs : (2 : ℝ) ^ (12 * M + t + 1) * x ^ 3 = 2 * ((a : ℝ) ^ 3 * 2 ^ t) +
        2 ^ (12 * M + t + 1) * (r * (x ^ 2 + x * q + q ^ 2)) := by
      rw [hdiff, mul_add, hmain]
    have h0 := mul_nonneg hpos herr0
    rw [hc, hs]
    constructor <;> linarith
  rw [hfl]
  exact Int.mul_emod_right 2 _

/-! ### The number with the digits `f` -/

/-- The terms of the series. -/
noncomputable def term (f : ℕ → Bool) (n : ℕ) : ℝ :=
  if f (n + 1) = true then (1 / 2 : ℝ) ^ (n + 1) else 0

theorem term_nonneg (f : ℕ → Bool) (n : ℕ) : 0 ≤ term f n := by
  unfold term
  split_ifs
  · positivity
  · exact le_rfl

theorem term_le (f : ℕ → Bool) (n : ℕ) : term f n ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  unfold term
  split_ifs
  · exact le_rfl
  · positivity

theorem hasSum_tail (K : ℕ) :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + K + 1)) ((1 / 2 : ℝ) ^ K) := by
  have h : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ n)
      ((1 / 2 : ℝ) ^ (K + 1) * 2) := hasSum_geometric_two.mul_left ((1 / 2 : ℝ) ^ (K + 1))
  have e1 : (1 / 2 : ℝ) ^ (K + 1) * 2 = (1 / 2 : ℝ) ^ K := by
    rw [pow_succ]
    ring
  have e2 : (fun n : ℕ => (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ n) =
      fun n : ℕ => (1 / 2 : ℝ) ^ (n + K + 1) := by
    funext n
    rw [← pow_add]
    congr 1
    omega
  rw [e1, e2] at h
  exact h

theorem summable_tail (f : ℕ → Bool) (K : ℕ) : Summable (fun n => term f (n + K)) :=
  Summable.of_nonneg_of_le (fun n => term_nonneg f (n + K)) (fun n => term_le f (n + K))
    (hasSum_tail K).summable

theorem tail_le (f : ℕ → Bool) (K : ℕ) : ∑' n, term f (n + K) ≤ (1 / 2 : ℝ) ^ K :=
  hasSum_le (fun n => term_le f (n + K)) (summable_tail f K).hasSum (hasSum_tail K)

theorem summable_term (f : ℕ → Bool) : Summable (term f) := summable_tail f 0

theorem value_le_one (f : ℕ → Bool) : ∑' n, term f n ≤ 1 := by
  have h := tail_le f 0
  rw [pow_zero] at h
  exact h

theorem value_split (f : ℕ → Bool) (M : ℕ) (hM : 1 ≤ M)
    (hf : ∀ n, 4 * M ≤ n → n < 200 * M → f n = false) :
    ∃ (a : ℕ) (r : ℝ), ∑' n, term f n = (a : ℝ) / 2 ^ (4 * M) + r ∧ 0 ≤ r ∧
      r ≤ 2 * (1 / 2) ^ (200 * M) := by
  refine ⟨∑ n ∈ Finset.range (4 * M), if f (n + 1) = true then 2 ^ (4 * M - (n + 1)) else 0,
    ∑' n, term f (n + (200 * M - 1)), ?_, tsum_nonneg fun n => term_nonneg f _, ?_⟩
  · rw [← (summable_term f).sum_add_tsum_nat_add (200 * M - 1)]
    congr 1
    have hsub : Finset.range (4 * M) ⊆ Finset.range (200 * M - 1) := by
      intro n hn
      rw [Finset.mem_range] at hn ⊢
      omega
    rw [← Finset.sum_subset hsub, Nat.cast_sum, Finset.sum_div]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_range] at hn
      unfold term
      split_ifs
      · have e : (2 : ℝ) ^ (4 * M) = 2 ^ (4 * M - (n + 1)) * 2 ^ (n + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have e2 : ((2 ^ (4 * M - (n + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (4 * M - (n + 1)) := by
          push_cast <;> ring
        rw [e2, e, one_div, inv_pow, eq_div_iff (by positivity), mul_comm, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]
      · rw [Nat.cast_zero, zero_div]
    · intro n hn hn2
      rw [Finset.mem_range] at hn hn2
      unfold term
      rw [hf (n + 1) (by omega) (by omega)]
      exact if_neg Bool.false_ne_true
  · refine (tail_le f _).trans (le_of_eq ?_)
    obtain ⟨K, hK⟩ : ∃ K, 200 * M = K + 1 := ⟨200 * M - 1, by omega⟩
    rw [hK, Nat.add_sub_cancel, pow_succ]
    ring

/-! ### Digits supported in the blocks give a cube that is not normal -/

theorem not_normal (f : ℕ → Bool) (hf : ∀ n, ¬ InB n → f n = false) :
    ¬ AbsolutelyNormal (binaryValue f ^ 3) := by
  intro H
  have hv : binaryValue f = ∑' n, term f n := rfl
  have h := H 2 le_rfl 1 le_rfl 1 (by norm_num) (by norm_num)
  have hφ : Tendsto (fun k : ℕ => (100 * 100 ^ k : ℕ)) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => (100 ^ k : ℕ)) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 100)
    exact tendsto_atTop_mono (fun k => by omega) h1
  have h3 := h.comp hφ
  have h4 : (1 / 4 : ℝ) < 1 / ((2 : ℕ) : ℝ) ^ 1 := by norm_num
  obtain ⟨k, hk0⟩ := (h3.eventually (lt_mem_nhds h4)).exists
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 100 ^ k := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.one_le_pow _ _ (by norm_num)
  have hk : (1 / 4 : ℝ) < ((((Finset.range (100 * M)).filter fun n =>
      ⌊((2 : ℕ) : ℝ) ^ (n + 1) * binaryValue f ^ 3⌋ % ((2 : ℕ) : ℤ) ^ 1 = 1).card : ℕ) : ℝ) /
      ((100 * M : ℕ) : ℝ) := by
    rw [hM]
    exact hk0
  have hgap : ∀ n, 4 * M ≤ n → n < 200 * M → f n = false := by
    intro n hn1 hn2
    apply hf
    rintro ⟨j, hj1, hj2⟩
    rcases Nat.lt_or_ge k j with hkj | hkj
    · have e : 100 ^ (k + 1) ≤ 100 ^ j := Nat.pow_le_pow_right (by norm_num) hkj
      rw [pow_succ, ← hM] at e
      generalize 100 ^ j = J at e hj1 hj2
      omega
    · have e : 100 ^ j ≤ 100 ^ k := Nat.pow_le_pow_right (by norm_num) hkj
      rw [← hM] at e
      generalize 100 ^ j = J at e hj1 hj2
      omega
  obtain ⟨a, r, hx, hr0, hr⟩ := value_split f M hM1 hgap
  rw [← hv] at hx
  have hx1 : binaryValue f ≤ 1 := by rw [hv]; exact value_le_one f
  have hcard : ((Finset.range (100 * M)).filter fun n =>
      ⌊((2 : ℕ) : ℝ) ^ (n + 1) * binaryValue f ^ 3⌋ % ((2 : ℕ) : ℤ) ^ 1 = 1).card ≤ 12 * M := by
    calc _ ≤ (Finset.range (12 * M)).card := by
          apply Finset.card_le_card
          intro n hn
          rw [Finset.mem_filter, Finset.mem_range] at hn
          rw [Finset.mem_range]
          by_contra hcon
          have hz := zero_digits (binaryValue f) r M a n hM1 hx hr0 hr hx1 (by omega) hn.1
          have hz2 : ⌊((2 : ℕ) : ℝ) ^ (n + 1) * binaryValue f ^ 3⌋ % ((2 : ℕ) : ℤ) ^ 1 = 0 := by
            first
            | (rw [pow_one, Nat.cast_ofNat, Nat.cast_ofNat]; exact hz)
            | (rw [pow_one]; push_cast; exact hz)
            | simpa using hz
          exact absurd (hz2.symm.trans hn.2) (by norm_num)
      _ = 12 * M := Finset.card_range _
  have hcard' : ((((Finset.range (100 * M)).filter fun n =>
      ⌊((2 : ℕ) : ℝ) ^ (n + 1) * binaryValue f ^ 3⌋ % ((2 : ℕ) : ℤ) ^ 1 = 1).card : ℕ) : ℝ) ≤
      12 * (M : ℝ) := by exact_mod_cast hcard
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hN : ((100 * M : ℕ) : ℝ) = 100 * (M : ℝ) := by push_cast <;> ring
  rw [hN, lt_div_iff₀ (by linarith)] at hk
  have h6 := lt_of_lt_of_le hk hcard'
  linarith

/-! ### The probabilities -/

/-- The weights `n ^ (-3/2)`. -/
noncomputable def w (n : ℕ) : ℝ := 1 / (n : ℝ) ^ (3 / 2 : ℝ)

theorem w_nonneg (n : ℕ) : 0 ≤ w n := by
  unfold w
  positivity

theorem w_summable : Summable w := (Real.summable_one_div_nat_rpow (p := 3 / 2)).2 (by norm_num)

/-- The scaling factor. -/
noncomputable def ε : ℝ := 1 / (2 * (1 + ∑' n, w n))

theorem T_nonneg : 0 ≤ ∑' n, w n := tsum_nonneg w_nonneg

theorem ε_pos : 0 < ε := by
  unfold ε
  exact one_div_pos.2 (by linarith [T_nonneg])

theorem ε_mul : ε * ∑' n, w n ≤ 1 / 2 := by
  have h := T_nonneg
  unfold ε
  rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem w_le (n : ℕ) : w n ≤ ∑' n, w n :=
  le_hasSum w_summable.hasSum n fun j _ => w_nonneg j

theorem εw_le (n : ℕ) : ε * w n ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_left (w_le n) ε_pos.le).trans ε_mul

open Classical in
/-- The probability of the digit 1 at the place `n`. -/
noncomputable def p (n : ℕ) : ℝ := if InB n then 1 / 2 else ε * w n

theorem p_of_mem {n : ℕ} (h : InB n) : p n = 1 / 2 := if_pos h

theorem p_of_not_mem {n : ℕ} (h : ¬ InB n) : p n = ε * w n := if_neg h

theorem p_ge (n : ℕ) : ε * w n ≤ p n := by
  by_cases h : InB n
  · rw [p_of_mem h]
    exact εw_le n
  · rw [p_of_not_mem h]

theorem p_le (n : ℕ) : p n ≤ 1 / 2 := by
  by_cases h : InB n
  · rw [p_of_mem h]
  · rw [p_of_not_mem h]
    exact εw_le n

theorem p_nonneg (n : ℕ) : 0 ≤ p n := (mul_nonneg ε_pos.le (w_nonneg n)).trans (p_ge n)

/-- The variances. -/
noncomputable def v (n : ℕ) : ℝ := p n * (1 - p n)

theorem v_ge (n : ℕ) : ε * w n / 2 ≤ v n := by
  have h1 := p_ge n
  have h2 := p_le n
  have h3 := p_nonneg n
  have h4 : p n * (1 / 2) ≤ p n * (1 - p n) := mul_le_mul_of_nonneg_left (by linarith) h3
  unfold v
  linarith

theorem v_nonneg (n : ℕ) : 0 ≤ v n :=
  mul_nonneg (p_nonneg n) (by linarith [p_le n])

theorem v_of_mem {n : ℕ} (h : InB n) : v n = 1 / 4 := by
  unfold v
  rw [p_of_mem h]
  norm_num

/-! ### The interaction function is large -/

theorem triple {a b c : ℕ} (hab : a < b) (hbc : b < c) (g : ℕ → ℝ) :
    ({a, b, c} : Finset ℕ).card = 3 ∧ ∑ i ∈ ({a, b, c} : Finset ℕ), i = a + b + c ∧
      ∏ i ∈ ({a, b, c} : Finset ℕ), g i = g a * (g b * g c) := by
  have h1 : a ∉ ({b, c} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h2 : b ∉ ({c} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  refine ⟨?_, ?_, ?_⟩
  · have e1 := Finset.card_insert_of_notMem h1
    have e2 := Finset.card_insert_of_notMem h2
    have e3 := Finset.card_singleton c
    omega
  · rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    omega
  · rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton]

/-- Two indices in the block and the rest of `s`. -/
def tri (M s : ℕ) (z : ℕ × ℕ) : Finset ℕ :=
  {2 * M + z.1, 3 * M + z.2, s - (5 * M + z.1 + z.2)}

theorem tri_inj (M s : ℕ) (hs : 11 * M ≤ s) :
    Set.InjOn (tri M s) (↑(Finset.range M ×ˢ Finset.range M) : Set (ℕ × ℕ)) := by
  rintro ⟨i, j⟩ hz ⟨i', j'⟩ hz' h
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hz hz'
  have hi : i < M := hz.1
  have hj : j < M := hz.2
  have hi' : i' < M := hz'.1
  have hj' : j' < M := hz'.2
  have h1 : 2 * M + i ∈ tri M s (i', j') := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  have h2 : 3 * M + j ∈ tri M s (i', j') := by
    rw [← h]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have e1 : i = i' := by omega
  have e2 : j = j' := by omega
  rw [e1, e2]

theorem interaction_lower (s : ℕ) (hs : 11 ≤ s) :
    ε / (32 * 1100 ^ 2) * √(s : ℝ) ≤ interaction v 3 s := by
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (show 1 ≤ s / 11 by omega)
    (show (1 : ℕ) < 100 by norm_num)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 100 ^ k := ⟨_, rfl⟩
  rw [pow_succ, ← hM] at hk2
  rw [← hM] at hk1
  have hs1 : 11 * M ≤ s := by omega
  have hs2 : s ≤ 1100 * M := by omega
  have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = ε / 32 * (1 / (s : ℝ) ^ (3 / 2 : ℝ)) := ⟨_, rfl⟩
  have hc0pos : 0 ≤ c0 := by
    have := ε_pos
    rw [hc0]
    positivity
  have key : ∀ I ∈ (Finset.range M ×ˢ Finset.range M).image (tri M s),
      I ∈ ((Finset.Icc 1 s).powersetCard 3).filter (fun I => ∑ i ∈ I, i = s) ∧
        c0 ≤ ∏ i ∈ I, v i := by
    intro I hI
    rw [Finset.mem_image] at hI
    obtain ⟨⟨i, j⟩, hz, rfl⟩ := hI
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hz
    have hi : i < M := hz.1
    have hj : j < M := hz.2
    obtain ⟨h, hh⟩ : ∃ h : ℕ, h = s - (5 * M + i + j) := ⟨_, rfl⟩
    have e : tri M s (i, j) = {2 * M + i, 3 * M + j, h} := by rw [hh]; rfl
    obtain ⟨t1, t2, t3⟩ := triple (show 2 * M + i < 3 * M + j by omega)
      (show 3 * M + j < h by omega) v
    rw [e]
    constructor
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, t1⟩, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_Icc]
        omega
      · rw [t2]
        omega
    · have b1 : InB (2 * M + i) := ⟨k, by rw [← hM]; omega, by rw [← hM]; omega⟩
      have b2 : InB (3 * M + j) := ⟨k, by rw [← hM]; omega, by rw [← hM]; omega⟩
      rw [t3, v_of_mem b1, v_of_mem b2]
      have hhpos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
      have hhs : (h : ℝ) ≤ s := by exact_mod_cast (by omega : h ≤ s)
      have hw : 1 / (s : ℝ) ^ (3 / 2 : ℝ) ≤ w h := by
        unfold w
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hhpos _)
          (Real.rpow_le_rpow hhpos.le hhs (by norm_num))
      have h5 := v_ge h
      have h6 := mul_le_mul_of_nonneg_left hw ε_pos.le
      have h7 : c0 = ε * (1 / (s : ℝ) ^ (3 / 2 : ℝ)) / 32 := by rw [hc0]; ring
      rw [h7]
      linarith
  have hcard : ((Finset.range M ×ˢ Finset.range M).image (tri M s)).card = M * M := by
    rw [Finset.card_image_of_injOn (tri_inj M s hs1), Finset.card_product, Finset.card_range]
  have hsum : ((M * M : ℕ) : ℝ) * c0 ≤ interaction v 3 s := by
    have h1 := Finset.card_nsmul_le_sum ((Finset.range M ×ˢ Finset.range M).image (tri M s))
      (fun I => ∏ i ∈ I, v i) c0 (fun I hI => (key I hI).2)
    rw [hcard, nsmul_eq_mul] at h1
    refine h1.trans ?_
    unfold interaction
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun I hI => (key I hI).1)
      (fun I _ _ => Finset.prod_nonneg fun i _ => v_nonneg i)
  refine le_trans ?_ hsum
  have hsqrt : (s : ℝ) ^ 2 * (1 / (s : ℝ) ^ (3 / 2 : ℝ)) = √(s : ℝ) := by
    rw [Real.sqrt_eq_rpow, mul_one_div, ← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_sub hspos]
    congr 1
    norm_num
  have hsM : (s : ℝ) ≤ 1100 * M := by exact_mod_cast hs2
  have hsq : (s : ℝ) ^ 2 ≤ (1100 * (M : ℝ)) ^ 2 := pow_le_pow_left₀ hspos.le hsM 2
  have h8 := mul_le_mul_of_nonneg_right hsq hc0pos
  have h9 : ε / (32 * 1100 ^ 2) * √(s : ℝ) = (s : ℝ) ^ 2 * c0 / 1100 ^ 2 := by
    rw [← hsqrt, hc0]
    ring
  have h10 : ((M * M : ℕ) : ℝ) * c0 = (1100 * (M : ℝ)) ^ 2 * c0 / 1100 ^ 2 := by
    push_cast
    ring
  rw [h9, h10]
  exact div_le_div_of_nonneg_right h8 (by positivity)

theorem summable_main (c : ℝ) (hc : 0 < c) :
    Summable (fun s : ℕ => (s : ℝ) * Real.exp (-c * interaction v 3 s)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = c * (ε / (32 * 1100 ^ 2)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    have := ε_pos
    rw [hκ]
    positivity
  have hg : Summable (fun s : ℕ => 720 / κ ^ 6 * (1 / (s : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [eventually_ge_atTop 11] with s hs
  have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hsq : 0 < √(s : ℝ) := Real.sqrt_pos.2 hspos
  have h1 := interaction_lower s hs
  have hy : 0 < κ * √(s : ℝ) := mul_pos hκ0 hsq
  have h2 : κ * √(s : ℝ) ≤ c * interaction v 3 s := by
    have h3 := mul_le_mul_of_nonneg_left h1 hc.le
    rw [hκ]
    linarith
  have h4 : (κ * √(s : ℝ)) ^ 6 / 720 ≤ Real.exp (κ * √(s : ℝ)) := by
    have h5 := Real.pow_div_factorial_le_exp (κ * √(s : ℝ)) hy.le 6
    have h6 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [h6] at h5
    exact h5
  have h7 : (κ * √(s : ℝ)) ^ 6 = κ ^ 6 * (s : ℝ) ^ 3 := by
    have h8 : √(s : ℝ) ^ 2 = s := Real.sq_sqrt hspos.le
    calc (κ * √(s : ℝ)) ^ 6 = κ ^ 6 * (√(s : ℝ) ^ 2) ^ 3 := by ring
      _ = _ := by rw [h8]
  rw [h7] at h4
  have h9 : Real.exp (-c * interaction v 3 s) ≤ 720 / (κ ^ 6 * (s : ℝ) ^ 3) := by
    have h10 : Real.exp (-c * interaction v 3 s) ≤ Real.exp (-(κ * √(s : ℝ))) :=
      Real.exp_le_exp.2 (by linarith)
    refine h10.trans ?_
    have hA : 0 < κ ^ 6 * (s : ℝ) ^ 3 := by positivity
    have h11 := one_div_le_one_div_of_le (div_pos hA (by norm_num : (0 : ℝ) < 720)) h4
    rw [Real.exp_neg, ← one_div]
    refine h11.trans (le_of_eq ?_)
    rw [one_div_div]
  show ‖(s : ℝ) * Real.exp (-c * interaction v 3 s)‖ ≤ 720 / κ ^ 6 * (1 / (s : ℝ) ^ 2)
  rw [Real.norm_of_nonneg (mul_nonneg hspos.le (Real.exp_pos _).le)]
  refine (mul_le_mul_of_nonneg_left h9 hspos.le).trans (le_of_eq ?_)
  first
  | (field_simp; done)
  | (field_simp; ring)

/-! ### The digits outside the blocks vanish together with positive probability -/

theorem bad_lt (μ : Measure (ℕ → Bool)) (hμ : ∀ n, μ {ω | ω n = true} = ENNReal.ofReal (p n)) :
    μ (⋃ n, {ω | ¬ InB n ∧ ω n = true}) < 1 := by
  have h1 : ∀ n, μ {ω | ¬ InB n ∧ ω n = true} ≤ ENNReal.ofReal (ε * w n) := by
    intro n
    by_cases h : InB n
    · have e : {ω : ℕ → Bool | ¬ InB n ∧ ω n = true} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun ω hω => hω.1 h
      rw [e, measure_empty]
      first
      | exact bot_le
      | simp
    · rw [← p_of_not_mem h, ← hμ n]
      exact measure_mono fun ω hω => hω.2
  calc μ (⋃ n, {ω | ¬ InB n ∧ ω n = true})
      ≤ ∑' n, μ {ω | ¬ InB n ∧ ω n = true} := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (ε * w n) := ENNReal.tsum_le_tsum h1
    _ = ENNReal.ofReal (∑' n, ε * w n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg ε_pos.le (w_nonneg n))
          (w_summable.mul_left ε)).symm
    _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal (by rw [tsum_mul_left]; exact ε_mul)
    _ < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)

end HubCE

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2606_08325_c2.main) := by
  intro H
  obtain ⟨c, hc, H⟩ := H 3 (by norm_num)
  obtain ⟨μ, hprob, hind, hμ⟩ := HubCE.exists_space HubCE.p HubCE.p_nonneg
    (fun n => (HubCE.p_le n).trans (by norm_num))
  haveI := hprob
  have h := H (Polynomial.X ^ 3) (Polynomial.natDegree_X_pow 3) (ℕ → Bool) μ
    (fun n ω => ω n) HubCE.v (fun n => measurable_pi_apply n) hind
    (fun n => by
      show HubCE.v n = (μ {ω | ω n = true}).toReal * (1 - (μ {ω | ω n = true}).toReal)
      rw [hμ n, ENNReal.toReal_ofReal (HubCE.p_nonneg n)]
      rfl)
    (HubCE.summable_main c hc)
  have hbad : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, {ω : ℕ → Bool | ¬ HubCE.InB n ∧ ω n = true} := by
    filter_upwards [h] with ω hω
    by_contra hcon
    rw [Polynomial.eval_pow, Polynomial.eval_X] at hω
    refine HubCE.not_normal (fun n => ω n) ?_ hω
    intro n hn
    cases hb : ω n with
    | false => rfl
    | true => exact absurd (Set.mem_iUnion.2 ⟨n, And.intro hn hb⟩) hcon
  have h1 : μ Set.univ ≤ μ (⋃ n, {ω : ℕ → Bool | ¬ HubCE.InB n ∧ ω n = true}) := by
    apply measure_mono_ae
    filter_upwards [hbad] with ω hω
    exact fun _ => hω
  rw [measure_univ] at h1
  exact absurd (lt_of_le_of_lt h1 (HubCE.bad_lt μ hμ)) (lt_irrefl _)
