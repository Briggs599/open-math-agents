import OMAStatements.S_arxiv_2401_04387

namespace OMA.S_arxiv_2401_04387

open Finset

noncomputable def d294_f (j : ℕ) : ℝ := 1 / ((j : ℝ) + 2) ^ 3

theorem d294_f_nonneg (j : ℕ) : 0 ≤ d294_f j := by
  unfold d294_f
  positivity

theorem d294_w_nonneg (j : ℕ) : 0 ≤ weight j := by
  unfold weight
  positivity

theorem d294_w_le (j : ℕ) : weight (j + 1) ≤ d294_f j := by
  unfold weight d294_f
  push_cast
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (0 : ℝ) ≤ ((j : ℝ) + 2) ^ 3 := by positivity
  nlinarith [h3]

theorem d294_tel : ∀ m : ℕ, ∑ i ∈ range m, d294_f i ≤ 1 - 1 / ((m : ℝ) + 1)
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ]
    have ih := d294_tel m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have key : d294_f m ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
      unfold d294_f
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_nonneg hm 3, sq_nonneg (m : ℝ), hm]
    have e : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [e]
    linarith

theorem d294_sum_le (m : ℕ) : ∑ i ∈ range m, d294_f i ≤ 1 := by
  have h := d294_tel m
  have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  linarith

theorem d294_pair (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 / a ^ 3 * (1 / b ^ 3) ≤ 4 / (a + b) ^ 3 * (1 / a ^ 3 + 1 / b ^ 3) := by
  have key : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
    nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b))]
  have hP : 0 < a ^ 3 * b ^ 3 := by positivity
  rw [div_add_div _ _ (by positivity) (by positivity), div_mul_div_comm, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right key hP.le
  nlinarith [this]

theorem d294_main : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
    (∑ i ∈ Finset.range (k - 1), weight (i + 1) * weight (k - (i + 1))) /
      ((k : ℝ) - 1) ≤ C / (1 + (k : ℝ)) ^ 4 := by
  refine ⟨24, by norm_num, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [show m + 2 - 1 = m + 1 by omega]
  have hterm : ∀ i ∈ range (m + 1), weight (i + 1) * weight (m + 2 - (i + 1)) ≤
      4 / ((m : ℝ) + 4) ^ 3 * (d294_f i + d294_f (m - i)) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [show m + 2 - (i + 1) = (m - i) + 1 by omega]
    have h1 := d294_w_le i
    have h2 := d294_w_le (m - i)
    have hp : weight (i + 1) * weight (m - i + 1) ≤ d294_f i * d294_f (m - i) :=
      mul_le_mul h1 h2 (d294_w_nonneg _) (d294_f_nonneg _)
    have hsum : ((i : ℝ) + 2) + (((m - i : ℕ) : ℝ) + 2) = (m : ℝ) + 4 := by
      rw [Nat.cast_sub hi']
      ring
    have hq := d294_pair ((i : ℝ) + 2) (((m - i : ℕ) : ℝ) + 2) (by positivity) (by positivity)
    rw [hsum] at hq
    unfold d294_f at hp ⊢
    linarith
  have hS : ∑ i ∈ range (m + 1), weight (i + 1) * weight (m + 2 - (i + 1)) ≤
      8 / ((m : ℝ) + 4) ^ 3 := by
    calc _ ≤ ∑ i ∈ range (m + 1), 4 / ((m : ℝ) + 4) ^ 3 * (d294_f i + d294_f (m - i)) :=
          sum_le_sum hterm
      _ = 4 / ((m : ℝ) + 4) ^ 3 *
          (∑ i ∈ range (m + 1), d294_f i + ∑ i ∈ range (m + 1), d294_f (m - i)) := by
          rw [← mul_sum, sum_add_distrib]
      _ = 4 / ((m : ℝ) + 4) ^ 3 * (2 * ∑ i ∈ range (m + 1), d294_f i) := by
          have hr : ∑ i ∈ range (m + 1), d294_f (m - i) = ∑ i ∈ range (m + 1), d294_f i := by
            have := sum_range_reflect d294_f (m + 1)
            simpa using this
          rw [hr]
          ring
      _ ≤ 4 / ((m : ℝ) + 4) ^ 3 * (2 * 1) := by
          gcongr
          exact d294_sum_le (m + 1)
      _ = 8 / ((m : ℝ) + 4) ^ 3 := by ring
  have hS0 : 0 ≤ ∑ i ∈ range (m + 1), weight (i + 1) * weight (m + 2 - (i + 1)) :=
    sum_nonneg (fun i _ => mul_nonneg (d294_w_nonneg _) (d294_w_nonneg _))
  have e1 : ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 := by push_cast; ring
  have e2 : 1 + ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h8 : (∑ i ∈ range (m + 1), weight (i + 1) * weight (m + 2 - (i + 1))) *
      ((m : ℝ) + 4) ^ 3 ≤ 8 := by
    rwa [le_div_iff₀ (by positivity)] at hS
  have hpoly : ((m : ℝ) + 3) ^ 4 ≤ 3 * ((m : ℝ) + 1) * ((m : ℝ) + 4) ^ 3 := by
    nlinarith [pow_nonneg hm 3, pow_nonneg hm 4, sq_nonneg (m : ℝ), hm]
  calc (∑ i ∈ range (m + 1), weight (i + 1) * weight (m + 2 - (i + 1))) * ((m : ℝ) + 3) ^ 4
      ≤ (∑ i ∈ range (m + 1), weight (i + 1) * weight (m + 2 - (i + 1))) *
          (3 * ((m : ℝ) + 1) * ((m : ℝ) + 4) ^ 3) := mul_le_mul_of_nonneg_left hpoly hS0
    _ = 3 * ((m : ℝ) + 1) * ((∑ i ∈ range (m + 1), weight (i + 1) * weight (m + 2 - (i + 1))) *
          ((m : ℝ) + 4) ^ 3) := by ring
    _ ≤ 3 * ((m : ℝ) + 1) * 8 := mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = 24 * ((m : ℝ) + 1) := by ring

end OMA.S_arxiv_2401_04387

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04387.main := OMA.S_arxiv_2401_04387.d294_main
