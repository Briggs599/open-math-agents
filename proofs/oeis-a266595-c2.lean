import OMAStatements.S_oeis_a266595_c2
import Mathlib

/-!
Rule 37 from a single ON cell. The rows are known exactly:
* time 1: every cell ON except cells `-1` and `1`;
* even times `t ≥ 2`: ON exactly on `-1 ≤ i ≤ 1`;
* odd times `t ≥ 3`: ON exactly on `|i| ≥ 3`.
Each step is checked by a finite case split (far cells see a constant neighbourhood).
Hence `a (2m+2) = 4m+2` and `a (2m+3) = 5`, which gives all four parts.
-/

namespace HB67R37

open OMA.S_oeis_a266595_c2
open PowerSeries

def P1 (i : ℤ) : Bool := decide (i ≠ -1 ∧ i ≠ 1)

def E (i : ℤ) : Bool := decide (-1 ≤ i ∧ i ≤ 1)

def O (i : ℤ) : Bool := decide (i ≤ -3 ∨ 3 ≤ i)

theorem state_succ (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 37 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

theorem Z_f (j : ℤ) (h : j ≠ 0) : decide (j = 0) = false := decide_eq_false h

theorem P1_t (j : ℤ) (h : j ≤ -2 ∨ 2 ≤ j) : P1 j = true := decide_eq_true (by omega)

theorem E_f (j : ℤ) (h : j ≤ -2 ∨ 2 ≤ j) : E j = false := decide_eq_false (by omega)

theorem O_t (j : ℤ) (h : j ≤ -3 ∨ 3 ≤ j) : O j = true := decide_eq_true (by omega)

theorem step01 (i : ℤ) :
    eca 37 (decide (i - 1 = 0)) (decide (i = 0)) (decide (i + 1 = 0)) = P1 i := by
  rcases (show i ≤ -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with
    h | rfl | rfl | rfl | rfl | rfl | h
  · rw [Z_f (i - 1) (by omega), Z_f i (by omega), Z_f (i + 1) (by omega), P1_t i (by omega)]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [Z_f (i - 1) (by omega), Z_f i (by omega), Z_f (i + 1) (by omega), P1_t i (by omega)]
    decide +kernel

theorem step12 (i : ℤ) : eca 37 (P1 (i - 1)) (P1 i) (P1 (i + 1)) = E i := by
  rcases (show i ≤ -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with
    h | rfl | rfl | rfl | rfl | rfl | h
  · rw [P1_t (i - 1) (by omega), P1_t i (by omega), P1_t (i + 1) (by omega), E_f i (by omega)]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [P1_t (i - 1) (by omega), P1_t i (by omega), P1_t (i + 1) (by omega), E_f i (by omega)]
    decide +kernel

theorem stepEO (i : ℤ) : eca 37 (E (i - 1)) (E i) (E (i + 1)) = O i := by
  rcases (show i ≤ -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with
    h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · rw [E_f (i - 1) (by omega), E_f i (by omega), E_f (i + 1) (by omega), O_t i (by omega)]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [E_f (i - 1) (by omega), E_f i (by omega), E_f (i + 1) (by omega), O_t i (by omega)]
    decide +kernel

theorem stepOE (i : ℤ) : eca 37 (O (i - 1)) (O i) (O (i + 1)) = E i := by
  rcases (show i ≤ -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with
    h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · rw [O_t (i - 1) (by omega), O_t i (by omega), O_t (i + 1) (by omega), E_f i (by omega)]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [O_t (i - 1) (by omega), O_t i (by omega), O_t (i + 1) (by omega), E_f i (by omega)]
    decide +kernel

theorem st1 (j : ℤ) : state 1 j = P1 j := by
  show eca 37 (state 0 (j - 1)) (state 0 j) (state 0 (j + 1)) = P1 j
  exact step01 j

theorem st2 (j : ℤ) : state 2 j = E j := by
  show eca 37 (state 1 (j - 1)) (state 1 j) (state 1 (j + 1)) = E j
  rw [st1, st1, st1]
  exact step12 j

theorem inv (m : ℕ) : (∀ i, state (2 * m + 2) i = E i) ∧ (∀ i, state (2 * m + 3) i = O i) := by
  induction m with
  | zero =>
    refine ⟨fun i => ?_, fun i => ?_⟩
    · show state 2 i = E i
      exact st2 i
    · show state (2 + 1) i = O i
      rw [state_succ, st2, st2, st2]
      exact stepEO i
  | succ m ih =>
    have hE : ∀ i, state (2 * (m + 1) + 2) i = E i := by
      intro i
      rw [show 2 * (m + 1) + 2 = (2 * m + 3) + 1 by ring, state_succ, ih.2, ih.2, ih.2]
      exact stepOE i
    refine ⟨hE, fun i => ?_⟩
    rw [show 2 * (m + 1) + 3 = (2 * (m + 1) + 2) + 1 by ring, state_succ, hE, hE, hE]
    exact stepEO i

theorem a_even (n m : ℕ) (hn : n = 2 * m + 2) : a n = 4 * m + 2 := by
  have hs : (Finset.range (2 * n + 1)).filter (fun j : ℕ => state n ((j : ℤ) - (n : ℤ)) = false) =
      Finset.range (2 * m + 1) ∪ Finset.Ico (2 * m + 4) (4 * m + 5) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    subst hn
    rw [(inv m).1, E, decide_eq_false_iff_not]
    constructor
    · intro h
      omega
    · intro h
      omega
  have hd : Disjoint (Finset.range (2 * m + 1)) (Finset.Ico (2 * m + 4) (4 * m + 5)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_range] at hx
    rw [Finset.mem_Ico] at hy
    omega
  show ((Finset.range (2 * n + 1)).filter
    (fun j : ℕ => state n ((j : ℤ) - (n : ℤ)) = false)).card = 4 * m + 2
  rw [hs, Finset.card_union_of_disjoint hd, Finset.card_range, Nat.card_Ico]
  omega

theorem a_odd (n m : ℕ) (hn : n = 2 * m + 3) : a n = 5 := by
  have hs : (Finset.range (2 * n + 1)).filter (fun j : ℕ => state n ((j : ℤ) - (n : ℤ)) = false) =
      Finset.Icc (2 * m + 1) (2 * m + 5) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    subst hn
    rw [(inv m).2, O, decide_eq_false_iff_not]
    constructor
    · intro h
      omega
    · intro h
      omega
  show ((Finset.range (2 * n + 1)).filter
    (fun j : ℕ => state n ((j : ℤ) - (n : ℤ)) = false)).card = 5
  rw [hs, Nat.card_Icc]
  omega

theorem va0 : a 0 = 0 := by decide +kernel

theorem va1 : a 1 = 2 := by decide +kernel

theorem va2 : a 2 = 2 := a_even 2 0 rfl

theorem va3 : a 3 = 5 := a_odd 3 0 rfl

theorem va4 : a 4 = 6 := a_even 4 1 rfl

theorem va5 : a 5 = 5 := a_odd 5 1 rfl

theorem cf : ∀ n : ℕ, 2 ≤ n → (a n : ℚ) = (2 * (-1) ^ n * n + 2 * n - 7 * (-1) ^ n + 3) / 2 := by
  intro n hn
  obtain ⟨m, hm | hm⟩ : ∃ m, n = 2 * m + 2 ∨ n = 2 * m + 3 := ⟨(n - 2) / 2, by omega⟩
  · rw [a_even n m hm]
    subst hm
    have h1 : ((-1 : ℚ)) ^ (2 * m + 2) = 1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [h1]
    push_cast
    ring
  · rw [a_odd n m hm]
    subst hm
    have h1 : ((-1 : ℚ)) ^ (2 * m + 3) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [h1]
    push_cast
    ring

theorem aZ (n : ℕ) (hn : 2 ≤ n) : (a n : ℤ) = if n % 2 = 0 then 2 * (n : ℤ) - 2 else 5 := by
  obtain ⟨m, hm | hm⟩ : ∃ m, n = 2 * m + 2 ∨ n = 2 * m + 3 := ⟨(n - 2) / 2, by omega⟩
  · rw [a_even n m hm, if_pos (show n % 2 = 0 by omega)]
    subst hm
    push_cast
    ring
  · rw [a_odd n m hm, if_neg (show ¬ (n % 2 = 0) by omega)]
    norm_num

theorem rec6 : ∀ n : ℕ, 5 < n → (a n : ℤ) = 2 * a (n - 2) - a (n - 4) := by
  intro n hn
  rw [aZ n (by omega), aZ (n - 2) (by omega), aZ (n - 4) (by omega)]
  have e1 : (n - 2) % 2 = n % 2 := by omega
  have e2 : (n - 4) % 2 = n % 2 := by omega
  have c1 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have c2 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
  rw [e1, e2, c1, c2]
  split_ifs <;> ring

theorem fail5 : (a 5 : ℤ) ≠ 2 * a 3 - a 1 := by
  rw [va5, va3, va1]
  norm_num

theorem gf : mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) ^ 2) =
      (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : PowerSeries ℤ) := by
  have hL : mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) ^ 2) =
      mk (fun n => (a n : ℤ)) * X ^ 0 - PowerSeries.C (R := ℤ) 2 * (mk (fun n => (a n : ℤ)) * X ^ 2) +
        mk (fun n => (a n : ℤ)) * X ^ 4 := by
    simp only [map_ofNat]
    ring
  have hR : (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : PowerSeries ℤ) =
      PowerSeries.C (R := ℤ) 2 * X ^ 1 + PowerSeries.C (R := ℤ) 2 * X ^ 2 +
        PowerSeries.C (R := ℤ) 1 * X ^ 3 + PowerSeries.C (R := ℤ) 2 * X ^ 4 -
        PowerSeries.C (R := ℤ) 3 * X ^ 5 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> norm_num [va0, va1, va2, va3, va4, va5]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have hr := rec6 (m + 6) (by omega)
    have e2 : m + 6 - 2 = m + 4 := by omega
    have e4 : m + 6 - 4 = m + 2 := by omega
    rw [e2, e4] at hr
    have c1 : m + 6 ≠ 1 := by omega
    have c2 : m + 6 ≠ 2 := by omega
    have c3 : m + 6 ≠ 3 := by omega
    have c4 : m + 6 ≠ 4 := by omega
    have c5 : m + 6 ≠ 5 := by omega
    have d0 : 0 ≤ m + 6 := by omega
    have d2 : 2 ≤ m + 6 := by omega
    have d4 : 4 ≤ m + 6 := by omega
    simp only [c1, c2, c3, c4, c5, d0, d2, d4, e2, e4, ↓reduceIte, Nat.sub_zero,
      mul_zero, add_zero, sub_zero, zero_add, zero_sub, neg_zero]
    linarith [hr]

end HB67R37

theorem OMA.solution : type_of% @OMA.S_oeis_a266595_c2.main :=
  ⟨HB67R37.cf, HB67R37.rec6, HB67R37.fail5, HB67R37.gf⟩
