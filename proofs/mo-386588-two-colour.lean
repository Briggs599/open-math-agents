import OMAStatements.S_mo_386588_two_colour
import Mathlib

namespace OMA.mo_386588_two_colour_proof

open OMA.S_mo_386588_two_colour

theorem pair_ne {n : ℕ} {c : ℕ → Bool} (hA : Avoids n c) {a : ℕ} (ha : 0 < a) (han : a < n)
    (h2 : 2 * a ≠ n) : c (n - a) ≠ c a := by
  intro h
  exact hA (c a) [a, n - a] (by simp <;> omega)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨ha, han, rfl⟩
      · exact ⟨by omega, by omega, h⟩)
    (by simp <;> omega)

theorem cl2 {n : ℕ} {c : ℕ → Bool} (hA : Avoids n c) {a b : ℕ} {col : Bool} (ha : 0 < a)
    (hb : 0 < b) (hab : a ≠ b) (hs : a + b < n) (h2 : 2 * (a + b) ≠ n)
    (hna : n - (a + b) ≠ a) (hnb : n - (a + b) ≠ b) (hca : c a = col) (hcb : c b = col) :
    c (a + b) = col := by
  by_contra hne
  have hp := pair_ne hA (a := a + b) (by omega) hs h2
  have hq : c (n - (a + b)) = col := by
    revert hne hp
    cases c (a + b) <;> cases c (n - (a + b)) <;> cases col <;> simp
  exact hA col [a, b, n - (a + b)] (by simp <;> omega)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨ha, by omega, hca⟩
      · exact ⟨hb, by omega, hcb⟩
      · exact ⟨by omega, by omega, hq⟩)
    (by simp <;> omega)

theorem run {n : ℕ} {c : ℕ → Bool} (hA : Avoids n c) (hn : 12 ≤ n) {m : ℕ} {col : Bool}
    (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (hbase : ∀ j, m ≤ j → j ≤ m + 3 → 2 * j ≠ n → c j = col) :
    ∀ k, m ≤ k → (k ≤ n - m - 4 ∨ k ≤ m + 3) → 2 * k ≠ n → c k = col := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hmk hk h2k
    by_cases hb : k ≤ m + 3
    · exact hbase k hmk hb h2k
    · have hk' : k ≤ n - m - 4 := by omega
      have key : ∀ g, m ≤ g → g ≤ m + 3 → g + m ≤ k → k ≠ 2 * g → 2 * (k - g) ≠ n →
          n - k ≠ k - g → c k = col := by
        intro g hg1 hg2 hg3 hg4 hg5 hg6
        have hcg : c g = col := hbase g hg1 hg2 (by omega)
        have hcj : c (k - g) = col := ih (k - g) (by omega) (by omega) (by omega) hg5
        have hh := cl2 hA (a := g) (b := k - g) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) hcg hcj
        rwa [show g + (k - g) = k by omega] at hh
      have hd : (m + m ≤ k ∧ k ≠ 2 * m ∧ 2 * (k - m) ≠ n ∧ n - k ≠ k - m) ∨
          (m + 1 + m ≤ k ∧ k ≠ 2 * (m + 1) ∧ 2 * (k - (m + 1)) ≠ n ∧ n - k ≠ k - (m + 1)) ∨
          (m + 2 + m ≤ k ∧ k ≠ 2 * (m + 2) ∧ 2 * (k - (m + 2)) ≠ n ∧ n - k ≠ k - (m + 2)) ∨
          (m + 3 + m ≤ k ∧ k ≠ 2 * (m + 3) ∧ 2 * (k - (m + 3)) ≠ n ∧
            n - k ≠ k - (m + 3)) := by omega
      rcases hd with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · exact key m le_rfl (by omega) h0 h1 h2 h3
      · exact key (m + 1) (by omega) (by omega) h0 h1 h2 h3
      · exact key (m + 2) (by omega) (by omega) h0 h1 h2 h3
      · exact key (m + 3) (by omega) (by omega) h0 h1 h2 h3

theorem fin {n : ℕ} {c : ℕ → Bool} (hA : Avoids n c) (hn : 12 ≤ n) (m : ℕ) (col : Bool)
    (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (hbase : ∀ j, m ≤ j → j ≤ m + 3 → 2 * j ≠ n → c j = col) : False := by
  have R := run hA hn hm1 hm3 hbase
  by_cases hL : n = 2 * m + 8
  · have hm : m = 2 ∨ m = 3 := by omega
    rcases hm with rfl | rfl
    · exact hA col [3, 4, 5] (by decide)
        (by
          intro x hx
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;>
            exact ⟨by omega, by omega, R _ (by omega) (by omega) (by omega)⟩)
        (by simp <;> omega)
    · exact hA col [3, 5, 6] (by decide)
        (by
          intro x hx
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;>
            exact ⟨by omega, by omega, R _ (by omega) (by omega) (by omega)⟩)
        (by simp <;> omega)
  · exact hA col [m, 4, n - m - 4] (by simp <;> omega)
      (by
        intro x hx
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;>
          exact ⟨by omega, by omega, R _ (by omega) (by omega) (by omega)⟩)
      (by simp <;> omega)

theorem big (n : ℕ) (hn : 12 ≤ n) (c : ℕ → Bool) : ¬ Avoids n c := by
  intro hA
  by_cases h2 : c 2 = c 1
  · have h3 : c 3 = c 1 := cl2 hA (a := 1) (b := 2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) rfl h2
    have h4 : c 4 = c 1 := cl2 hA (a := 1) (b := 3) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) rfl h3
    refine fin hA hn 1 (c 1) le_rfl (by omega) ?_
    intro j hj1 hj2 _
    interval_cases j
    · rfl
    · exact h2
    · exact h3
    · exact h4
  · by_cases h3 : c 3 = c 1
    · have h4 : c 4 = c 1 := cl2 hA (a := 1) (b := 3) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) rfl h3
      have h5 : c 5 = c 1 := cl2 hA (a := 1) (b := 4) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) rfl h4
      refine fin hA hn 3 (c 1) (by omega) le_rfl ?_
      intro j hj1 hj2 hj
      interval_cases j
      · exact h3
      · exact h4
      · exact h5
      · exact cl2 hA (a := 1) (b := 5) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) rfl h5
    · have h32 : c 3 = c 2 := by
        revert h2 h3
        cases c 1 <;> cases c 2 <;> cases c 3 <;> simp
      by_cases h4 : c 4 = c 2
      · have h5 : c 5 = c 2 := cl2 hA (a := 2) (b := 3) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) rfl h32
        refine fin hA hn 2 (c 2) (by omega) (by omega) ?_
        intro j hj1 hj2 _
        interval_cases j
        · rfl
        · exact h32
        · exact h4
        · exact h5
      · have h41 : c 4 = c 1 := by
          revert h2 h4
          cases c 1 <;> cases c 2 <;> cases c 4 <;> simp
        have e1 : c 5 = c 1 := cl2 hA (a := 1) (b := 4) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) rfl h41
        have e2 : c 5 = c 2 := cl2 hA (a := 2) (b := 3) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) rfl h32
        exact h2 (e2.symm.trans e1)

def c11 (k : ℕ) : Bool := decide (k ∈ ({1, 3, 4, 5, 9} : Finset ℕ))

theorem small_key : ∀ b : Bool, ∀ s ∈ ((Finset.range 11).filter
    (fun k => 0 < k ∧ c11 k = b)).powerset, ∑ x ∈ s, x ≠ 11 := by
  decide

theorem avoid11 : Avoids 11 c11 := by
  intro b xs hnd hx hs
  have hsub : xs.toFinset ∈ ((Finset.range 11).filter
      (fun k => 0 < k ∧ c11 k = b)).powerset := by
    rw [Finset.mem_powerset]
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨h1, h2, h3⟩ := hx y hy
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨h2, h1, h3⟩
  apply small_key b _ hsub
  rw [List.sum_toFinset _ hnd]
  simpa using hs

end OMA.mo_386588_two_colour_proof

theorem OMA.solution : type_of% @OMA.S_mo_386588_two_colour.main := by
  refine ⟨⟨OMA.mo_386588_two_colour_proof.c11, OMA.mo_386588_two_colour_proof.avoid11⟩, ?_, ?_⟩
  · intro h
    exact h false [1, 10] (by decide)
      (by
        intro x hx
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨by norm_num, by norm_num, rfl⟩
        · exact ⟨by norm_num, by norm_num, rfl⟩)
      (by decide)
  · intro n hn c
    exact OMA.mo_386588_two_colour_proof.big n hn c
