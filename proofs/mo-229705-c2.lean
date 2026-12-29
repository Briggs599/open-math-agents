import OMAStatements.S_mo_229705_c2
import Mathlib

namespace LV42mo229705

/-! ### Part 2: a Bertrand chain with `2 p_n < p_(n+1) ≤ 4 p_n` -/

theorem step_ex (q : ℕ) : ∃ r : ℕ, r.Prime ∧ 2 * (q + 1) < r ∧ r ≤ 4 * (q + 1) := by
  obtain ⟨r, hr, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * (q + 1)) (by omega)
  exact ⟨r, hr, h1, by omega⟩

noncomputable def nxt (q : ℕ) : ℕ := Classical.choose (step_ex (q - 1))

theorem nxt_spec (q : ℕ) (hq : 1 ≤ q) :
    (nxt q).Prime ∧ 2 * q < nxt q ∧ nxt q ≤ 4 * q := by
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (step_ex (q - 1))
  unfold nxt
  exact ⟨h1, by omega, by omega⟩

noncomputable def bseq : ℕ → ℕ
  | 0 => 2
  | n + 1 => nxt (bseq n)

theorem bseq_zero : bseq 0 = 2 := by
  first
  | rfl
  | simp [bseq]

theorem bseq_succ (n : ℕ) : bseq (n + 1) = nxt (bseq n) := by
  first
  | rfl
  | simp [bseq]

theorem bseq_prime (n : ℕ) : (bseq n).Prime := by
  induction n with
  | zero => rw [bseq_zero]; exact Nat.prime_two
  | succ n ih => rw [bseq_succ]; exact (nxt_spec _ ih.one_lt.le).1

theorem bseq_lt (n : ℕ) : 2 * bseq n < bseq (n + 1) := by
  rw [bseq_succ]; exact (nxt_spec _ (bseq_prime n).one_lt.le).2.1

theorem bseq_le (n : ℕ) : bseq (n + 1) ≤ 4 * bseq n := by
  rw [bseq_succ]; exact (nxt_spec _ (bseq_prime n).one_lt.le).2.2

theorem bseq_mono : StrictMono bseq :=
  strictMono_nat_of_lt_succ (fun n => by
    have h1 := bseq_lt n
    have h2 := (bseq_prime n).pos
    omega)

theorem bseq_gap (m k : ℕ) : 2 * bseq m ≤ bseq (m + k + 1) := by
  induction k with
  | zero =>
    first
    | exact (bseq_lt m).le
    | simpa using (bseq_lt m).le
  | succ k ih =>
    have h1 := bseq_lt (m + k + 1)
    have e : m + (k + 1) + 1 = m + k + 1 + 1 := by omega
    rw [e]
    omega

theorem ratio_avoid (m n : ℕ) :
    (bseq n : ℝ) / bseq m ≤ 1 / 2 ∨ 1 ≤ (bseq n : ℝ) / bseq m := by
  have hm : (0:ℝ) < bseq m := by exact_mod_cast (bseq_prime m).pos
  rcases lt_trichotomy n m with h | h | h
  · left
    obtain ⟨k, hk⟩ : ∃ k, m = n + k + 1 := ⟨m - n - 1, by omega⟩
    have h1 := bseq_gap n k
    rw [← hk] at h1
    have h2 : (2:ℝ) * bseq n ≤ bseq m := by exact_mod_cast h1
    rw [div_le_iff₀ hm]
    linarith
  · right
    exact le_of_eq (by rw [h, div_self hm.ne'])
  · right
    obtain ⟨k, hk⟩ : ∃ k, n = m + k + 1 := ⟨n - m - 1, by omega⟩
    have h1 := bseq_gap m k
    rw [← hk] at h1
    have h2 : (2:ℝ) * bseq m ≤ bseq n := by exact_mod_cast h1
    rw [le_div_iff₀ hm]
    linarith

theorem part2 : ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ n, (p n).Prime) ∧ (∀ n, p (n + 1) ≤ 4 * p n) ∧
      ¬ Set.Ioi (0 : ℝ) ⊆ closure {x : ℝ | ∃ m n, x = (p n : ℝ) / p m} := by
  refine ⟨bseq, bseq_mono, bseq_prime, bseq_le, ?_⟩
  intro hsub
  have hT : IsClosed (Set.Iic (1 / 2 : ℝ) ∪ Set.Ici (1 : ℝ)) :=
    isClosed_Iic.union isClosed_Ici
  have hS : {x : ℝ | ∃ m n, x = (bseq n : ℝ) / bseq m} ⊆ Set.Iic (1 / 2 : ℝ) ∪ Set.Ici (1 : ℝ) := by
    rintro x ⟨m, n, rfl⟩
    rcases ratio_avoid m n with h | h
    · exact Set.mem_union_left _ (Set.mem_Iic.mpr h)
    · exact Set.mem_union_right _ (Set.mem_Ici.mpr h)
  have h34 : (3 / 4 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_Ioi]; norm_num
  have hmem := closure_minimal hS hT (hsub h34)
  rcases (Set.mem_union _ _ _).mp hmem with h | h
  · rw [Set.mem_Iic] at h; norm_num at h
  · rw [Set.mem_Ici] at h; norm_num at h

/-! ### Part 1: consecutive quotients tending to `1` give a dense ratio set -/

theorem part1 (p : ℕ → ℕ) (hp : StrictMono p) (hpr : ∀ n, (p n).Prime)
    (hT : Filter.Tendsto (fun n => (p (n + 1) : ℝ) / p n) Filter.atTop (nhds 1)) :
    Set.Ioi (0 : ℝ) ⊆ closure {x : ℝ | ∃ m n, x = (p n : ℝ) / p m} := by
  intro x hx
  have hx0 : (0:ℝ) < x := hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hpos : ∀ n, (0:ℝ) < p n := fun n => by exact_mod_cast (hpr n).pos
  have hxne : x ≠ 0 := hx0.ne'
  have hx1 : x + 1 ≠ 0 := ne_of_gt (show (0:ℝ) < x + 1 by linarith)
  obtain ⟨δ, hδ0, hδe⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (x + 1) = ε :=
    ⟨ε / (x + 1), div_pos hε (by linarith), by field_simp⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hT.eventually (gt_mem_nhds (show (1:ℝ) < 1 + δ by linarith)))
  obtain ⟨N, hN⟩ : ∃ N, (p M : ℝ) ≤ x * p N := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((p M : ℝ) / x)
    refine ⟨N, ?_⟩
    have h1' : N ≤ p N := hp.id_le N
    have h1 : (N : ℝ) ≤ p N := by exact_mod_cast h1'
    have h2 : (p M : ℝ) / x * x = p M := by field_simp
    have h3 : (p M : ℝ) / x * x < N * x := mul_lt_mul_of_pos_right hN hx0
    have h4 : (N : ℝ) * x ≤ p N * x := mul_le_mul_of_nonneg_right h1 hx0.le
    linarith
  have hex : ∃ k, x * p N < p (M + k) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (x * p N)
    refine ⟨K, ?_⟩
    have h5 : M + K ≤ p (M + K) := hp.id_le (M + K)
    have h6 : K ≤ p (M + K) := by omega
    have h7 : (K : ℝ) ≤ p (M + K) := by exact_mod_cast h6
    linarith
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, x * p N < p (M + k) ∧ ∀ j < k, ¬ (x * p N < p (M + j)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [Nat.add_zero] at hk
    linarith
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj' : (p (M + j) : ℝ) ≤ x * p N := not_lt.mp (hmin j (by omega))
  have hstep : (p (M + j + 1) : ℝ) / p (M + j) < 1 + δ := hM (M + j) (by omega)
  have hk' : x * p N < p (M + j + 1) := hk
  refine ⟨(p (M + j) : ℝ) / p N, ⟨N, M + j, rfl⟩, ?_⟩
  have ha := hpos (M + j)
  have hd := hpos N
  have hc : (p (M + j + 1) : ℝ) < (1 + δ) * p (M + j) := by
    rw [div_lt_iff₀ ha] at hstep
    linarith
  have hb1 : (p (M + j) : ℝ) / p N ≤ x := by
    rw [div_le_iff₀ hd]
    linarith
  have h2 : x < (1 + δ) * ((p (M + j) : ℝ) / p N) := by
    rw [← mul_div_assoc, lt_div_iff₀ hd]
    linarith
  have hδb : δ * ((p (M + j) : ℝ) / p N) ≤ δ * x := mul_le_mul_of_nonneg_left hb1 hδ0.le
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  first
  | linarith
  | nlinarith

end LV42mo229705

theorem OMA.solution : type_of% @OMA.S_mo_229705_c2.main :=
  ⟨LV42mo229705.part1, LV42mo229705.part2⟩
