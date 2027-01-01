import OMAStatements.S_oeis_a279879_c2
import Mathlib

namespace REC5OLD279

/-- The former edition's definitions (PR #401263 head), on which HB67's proof was built. -/
def next (c : Bool) (s : ℕ) : Bool := Nat.testBit 213 (2 * s + c.toNat)

def step (g : ℤ → ℤ → Bool) : ℤ → ℤ → Bool := fun x y =>
  next (g x y) ((g (x - 1) y).toNat + (g (x + 1) y).toNat + (g x (y - 1)).toNat + (g x (y + 1)).toNat)

def stage : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (stage n)

def a (n : ℕ) : ℕ := ∑ j ∈ Finset.range (n + 1), (stage n (-(j : ℤ)) 0).toNat * 2 ^ j

end REC5OLD279

/-!
Rule 213 from a single ON cell. The background alternates (all OFF at even stages, all ON at odd
stages). Call a cell a defect when it differs from the background; defects stay in
`2(|x|+|y|) ≤ n`, and on the x-axis the segment `2|x| ≤ n` consists of defects for `n ≥ 3`
(the vertical neighbours of an axis cell agree by symmetry; the tips are handled directly).
So for `m ≥ 2` the binary reading is `a(2m) = 2^(m+1) - 1`, and for `m ≥ 1`
`a(2m+1) = 2^(2m+2) - 2^(m+1)`; stages 0, 1, 2 are computed directly.
-/

namespace HB67R213

open REC5OLD279
open PowerSeries

def rl (c l rr d u : Bool) : Bool :=
  next c (l.toNat + rr.toNat + d.toNat + u.toNat)

theorem stage_zero (x y : ℤ) : stage 0 x y = decide (x = 0 ∧ y = 0) := rfl

theorem stage_succ (n : ℕ) (x y : ℤ) :
    stage (n + 1) x y = rl (stage n x y) (stage n (x - 1) y) (stage n (x + 1) y)
      (stage n x (y - 1)) (stage n x (y + 1)) := rfl

def bg (n : ℕ) : Bool := decide (n % 2 = 1)

theorem bg_ev (n : ℕ) (h : n % 2 = 0) : bg n = false := by
  unfold bg
  exact decide_eq_false (by omega)

theorem bg_od (n : ℕ) (h : n % 2 = 1) : bg n = true := by
  unfold bg
  exact decide_eq_true h

def far (n : ℕ) (x y : ℤ) : Prop :=
  (n:ℤ) < 2 * (x + y) ∨ (n:ℤ) < 2 * (x - y) ∨ (n:ℤ) < 2 * (y - x) ∨ (n:ℤ) < -2 * (x + y)

theorem rl_E : ∀ l r d u : Bool, (l = false ∨ r = false) → (d = false ∨ u = false) →
    rl false l r d u = true := by
  decide +kernel

theorem rl_O : rl true true true true true = false := by
  decide +kernel

theorem supp (n : ℕ) : ∀ x y : ℤ, far n x y → stage n x y = bg n := by
  induction n with
  | zero =>
    intro x y h
    unfold far at h
    rw [stage_zero]
    have h' : ¬ (x = 0 ∧ y = 0) := by omega
    rw [decide_eq_false h']
    decide
  | succ n ih =>
    intro x y h
    unfold far at h
    rw [stage_succ]
    rcases Nat.mod_two_eq_zero_or_one n with hp | hp
    · have hc : stage n x y = false := by
        rw [ih x y (by unfold far; omega), bg_ev n hp]
      rw [hc, bg_od (n + 1) (by omega)]
      apply rl_E
      · by_cases hl : far n (x - 1) y
        · left
          rw [ih (x - 1) y hl, bg_ev n hp]
        · right
          unfold far at hl
          rw [ih (x + 1) y (by unfold far; omega), bg_ev n hp]
      · by_cases hd : far n x (y - 1)
        · left
          rw [ih x (y - 1) hd, bg_ev n hp]
        · right
          unfold far at hd
          rw [ih x (y + 1) (by unfold far; omega), bg_ev n hp]
    · rw [ih x y (by unfold far; omega), ih (x - 1) y (by unfold far; omega),
        ih (x + 1) y (by unfold far; omega), ih x (y - 1) (by unfold far; omega),
        ih x (y + 1) (by unfold far; omega), bg_od n hp, bg_ev (n + 1) (by omega)]
      exact rl_O

theorem rl_swapv : ∀ c l rr d u : Bool, rl c l rr d u = rl c l rr u d := by
  decide +kernel

theorem symm_y (n : ℕ) : ∀ x y : ℤ, stage n x (-y) = stage n x y := by
  induction n with
  | zero =>
    intro x y
    rw [stage_zero, stage_zero]
    by_cases hy : y = 0
    · subst hy
      simp
    · have h1 : ¬ (x = 0 ∧ -y = 0) := by omega
      have h2 : ¬ (x = 0 ∧ y = 0) := by omega
      rw [decide_eq_false h1, decide_eq_false h2]
  | succ n ih =>
    intro x y
    rw [stage_succ, stage_succ]
    have h1 : -y - 1 = -(y + 1) := by ring
    have h2 : -y + 1 = -(y - 1) := by ring
    rw [h1, h2, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y + 1), ih x (y - 1)]
    exact rl_swapv _ _ _ _ _

/-! ### The x-axis -/

def AX (n : ℕ) : Prop := ∀ x : ℤ, 2 * x ≤ (n:ℤ) → -(n:ℤ) ≤ 2 * x → stage n x 0 = !(bg n)

theorem AX3 : AX 3 := by
  intro x h1 h2
  have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases hx with rfl | rfl | rfl <;> decide +kernel

theorem rlA1 : ∀ v : Bool, rl true true true v v = false := by decide +kernel
theorem rlA2 : rl true false true false false = false := by decide +kernel
theorem rlA3 : rl true true false false false = false := by decide +kernel
theorem rlB1 : ∀ l r d u : Bool, (l = false ∨ r = false) → rl false l r d u = true := by
  decide +kernel
theorem rlB2 : rl true true false true true = true := by decide +kernel
theorem rlB3 : rl true false true true true = true := by decide +kernel

theorem AX_succ (n : ℕ) (hn : 3 ≤ n) (h : AX n) : AX (n + 1) := by
  intro x h1 h2
  rw [stage_succ]
  have e0 : (0:ℤ) - 1 = -1 := by norm_num
  have e1 : (0:ℤ) + 1 = 1 := by norm_num
  rw [e0, e1, symm_y n x 1]
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · rw [h x (by omega) (by omega), bg_ev n hp, bg_od (n + 1) (by omega)]
    by_cases hi : 2 * x + 2 ≤ (n:ℤ) ∧ -(n:ℤ) ≤ 2 * x - 2
    · rw [h (x - 1) (by omega) (by omega), h (x + 1) (by omega) (by omega), bg_ev n hp]
      exact rlA1 _
    · have hv : stage n x 1 = false := by
        rw [supp n x 1 (by unfold far; omega), bg_ev n hp]
      rw [hv]
      rcases (show 2 * x = (n:ℤ) ∨ 2 * x = -(n:ℤ) by omega) with hx | hx
      · rw [h (x - 1) (by omega) (by omega), supp n (x + 1) 0 (by unfold far; omega), bg_ev n hp]
        exact rlA3
      · rw [supp n (x - 1) 0 (by unfold far; omega), h (x + 1) (by omega) (by omega), bg_ev n hp]
        exact rlA2
  · rw [bg_ev (n + 1) (by omega)]
    by_cases hin : 2 * x ≤ (n:ℤ) ∧ -(n:ℤ) ≤ 2 * x
    · rw [h x hin.1 hin.2, bg_od n hp]
      apply rlB1
      by_cases hx : x ≤ 0
      · right
        rw [h (x + 1) (by omega) (by omega), bg_od n hp]
        try rfl
      · left
        rw [h (x - 1) (by omega) (by omega), bg_od n hp]
        try rfl
    · have hv : stage n x 1 = true := by
        rw [supp n x 1 (by unfold far; omega), bg_od n hp]
      rw [hv, supp n x 0 (by unfold far; omega), bg_od n hp]
      rcases (show 2 * x = (n:ℤ) + 1 ∨ 2 * x = -(n:ℤ) - 1 by omega) with hx | hx
      · rw [h (x - 1) (by omega) (by omega), supp n (x + 1) 0 (by unfold far; omega), bg_od n hp]
        exact rlB3
      · rw [supp n (x - 1) 0 (by unfold far; omega), h (x + 1) (by omega) (by omega), bg_od n hp]
        exact rlB2

theorem AX_all (n : ℕ) (hn : 3 ≤ n) : AX n := by
  induction n, hn using Nat.le_induction with
  | base => exact AX3
  | succ n hn ih => exact AX_succ n hn ih

/-! ### Binary readings of the x-axis -/

def fB (n j : ℕ) : ℕ := (stage n (-(j : ℤ)) 0).toNat

theorem bit_in (n : ℕ) (hn : 3 ≤ n) (j : ℕ) (h : 2 * j ≤ n) : fB n j = (!(bg n)).toNat := by
  unfold fB
  rw [AX_all n hn (-(j : ℤ)) (by omega) (by omega)]

theorem bit_out (n j : ℕ) (h : n < 2 * j) : fB n j = (bg n).toNat := by
  unfold fB
  rw [supp n (-(j : ℤ)) 0 (by unfold far; omega)]

theorem sum_low (f : ℕ → ℕ) (m : ℕ) (h1 : ∀ j, j ≤ m → f j = 1) :
    ∀ k, k ≤ m + 1 → (∑ j ∈ Finset.range k, f j * 2 ^ j) + 1 = 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    rw [Finset.sum_range_succ, h1 k (by omega), one_mul, pow_succ (2 : ℕ) k]
    omega

theorem sum_zero_above (f : ℕ → ℕ) (m : ℕ) (h0 : ∀ j, m < j → f j = 0) :
    ∀ k, m + 1 ≤ k → (∑ j ∈ Finset.range k, f j * 2 ^ j) = ∑ j ∈ Finset.range (m + 1), f j * 2 ^ j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [Finset.sum_range_succ, h0 k (by omega), zero_mul, add_zero, ih]

theorem sum_zero_low (f : ℕ → ℕ) (m : ℕ) (h0 : ∀ j, j ≤ m → f j = 0) :
    ∀ k, k ≤ m + 1 → (∑ j ∈ Finset.range k, f j * 2 ^ j) = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, h0 k (by omega), zero_mul, add_zero, ih (by omega)]

theorem sum_high (f : ℕ → ℕ) (m : ℕ) (h0 : ∀ j, j ≤ m → f j = 0) (h1 : ∀ j, m < j → f j = 1) :
    ∀ k, m + 1 ≤ k → (∑ j ∈ Finset.range k, f j * 2 ^ j) + 2 ^ (m + 1) = 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [sum_zero_low f m h0 (m + 1) le_rfl, zero_add]
  | succ k hk ih =>
    rw [Finset.sum_range_succ, h1 k (by omega), one_mul, pow_succ (2 : ℕ) k]
    omega

theorem closedE (n m : ℕ) (hnm : n = 2 * m) (hm : 2 ≤ m) : a n + 1 = 2 ^ (m + 1) := by
  have hn : 3 ≤ n := by omega
  have h1 : ∀ j, j ≤ m → fB n j = 1 := by
    intro j hj
    have h := bit_in n hn j (by omega)
    rw [bg_ev n (by omega)] at h
    simpa using h
  have h0 : ∀ j, m < j → fB n j = 0 := by
    intro j hj
    have h := bit_out n j (by omega)
    rw [bg_ev n (by omega)] at h
    simpa using h
  show (∑ j ∈ Finset.range (n + 1), fB n j * 2 ^ j) + 1 = 2 ^ (m + 1)
  rw [sum_zero_above (fB n) m h0 (n + 1) (by omega)]
  exact sum_low (fB n) m h1 (m + 1) le_rfl

theorem closedO (n m : ℕ) (hnm : n = 2 * m + 1) (hm : 1 ≤ m) :
    a n + 2 ^ (m + 1) = 2 ^ (2 * m + 2) := by
  have hn : 3 ≤ n := by omega
  have h0 : ∀ j, j ≤ m → fB n j = 0 := by
    intro j hj
    have h := bit_in n hn j (by omega)
    rw [bg_od n (by omega)] at h
    simpa using h
  have h1 : ∀ j, m < j → fB n j = 1 := by
    intro j hj
    have h := bit_out n j (by omega)
    rw [bg_od n (by omega)] at h
    simpa using h
  show (∑ j ∈ Finset.range (n + 1), fB n j * 2 ^ j) + 2 ^ (m + 1) = 2 ^ (2 * m + 2)
  rw [show 2 * m + 2 = n + 1 by omega]
  exact sum_high (fB n) m h0 h1 (n + 1) (by omega)

theorem va0 : a 0 = 1 := by decide +kernel

theorem va1 : a 1 = 2 := by decide +kernel

theorem va2 : a 2 = 2 := by decide +kernel

theorem va3 : a 3 = 12 := by
  have h := closedO 3 1 rfl le_rfl
  norm_num at h
  omega

theorem va4 : a 4 = 7 := by
  have h := closedE 4 2 rfl le_rfl
  norm_num at h
  omega

theorem va5 : a 5 = 56 := by
  have h := closedO 5 2 rfl (by norm_num)
  norm_num at h
  omega

theorem va6 : a 6 = 15 := by
  have h := closedE 6 3 rfl (by norm_num)
  norm_num at h
  omega

theorem va7 : a 7 = 240 := by
  have h := closedO 7 3 rfl (by norm_num)
  norm_num at h
  omega

theorem va8 : a 8 = 31 := by
  have h := closedE 8 4 rfl (by norm_num)
  norm_num at h
  omega

theorem rec_big (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℤ) = 7 * (a (n - 2) : ℤ) - 14 * (a (n - 4) : ℤ) + 8 * (a (n - 6) : ℤ) := by
  rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
    have e0 := closedE n (k + 5) hm (by omega)
    have e1 := closedE (n - 2) (k + 4) (by omega) (by omega)
    have e2 := closedE (n - 4) (k + 3) (by omega) (by omega)
    have e3 := closedE (n - 6) (k + 2) (by omega) (by omega)
    have z0 : (a n : ℤ) + 1 = 2 ^ (k + 5 + 1) := by exact_mod_cast e0
    have z1 : (a (n - 2) : ℤ) + 1 = 2 ^ (k + 4 + 1) := by exact_mod_cast e1
    have z2 : (a (n - 4) : ℤ) + 1 = 2 ^ (k + 3 + 1) := by exact_mod_cast e2
    have z3 : (a (n - 6) : ℤ) + 1 = 2 ^ (k + 2 + 1) := by exact_mod_cast e3
    have p0 : (2 : ℤ) ^ (k + 5 + 1) = 8 * 2 ^ (k + 3) := by ring
    have p1 : (2 : ℤ) ^ (k + 4 + 1) = 4 * 2 ^ (k + 3) := by ring
    have p2 : (2 : ℤ) ^ (k + 3 + 1) = 2 * 2 ^ (k + 3) := by ring
    have p3 : (2 : ℤ) ^ (k + 2 + 1) = 2 ^ (k + 3) := by ring
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
    have e0 := closedO n (k + 4) hm (by omega)
    have e1 := closedO (n - 2) (k + 3) (by omega) (by omega)
    have e2 := closedO (n - 4) (k + 2) (by omega) (by omega)
    have e3 := closedO (n - 6) (k + 1) (by omega) (by omega)
    have z0 : (a n : ℤ) + 2 ^ (k + 4 + 1) = 2 ^ (2 * (k + 4) + 2) := by exact_mod_cast e0
    have z1 : (a (n - 2) : ℤ) + 2 ^ (k + 3 + 1) = 2 ^ (2 * (k + 3) + 2) := by exact_mod_cast e1
    have z2 : (a (n - 4) : ℤ) + 2 ^ (k + 2 + 1) = 2 ^ (2 * (k + 2) + 2) := by exact_mod_cast e2
    have z3 : (a (n - 6) : ℤ) + 2 ^ (k + 1 + 1) = 2 ^ (2 * (k + 1) + 2) := by exact_mod_cast e3
    have p0 : (2 : ℤ) ^ (k + 4 + 1) = 8 * 2 ^ (k + 2) := by ring
    have p1 : (2 : ℤ) ^ (k + 3 + 1) = 4 * 2 ^ (k + 2) := by ring
    have p2 : (2 : ℤ) ^ (k + 2 + 1) = 2 * 2 ^ (k + 2) := by ring
    have p3 : (2 : ℤ) ^ (k + 1 + 1) = 2 ^ (k + 2) := by ring
    have q0 : (2 : ℤ) ^ (2 * (k + 4) + 2) = 64 * 2 ^ (2 * k + 4) := by ring
    have q1 : (2 : ℤ) ^ (2 * (k + 3) + 2) = 16 * 2 ^ (2 * k + 4) := by ring
    have q2 : (2 : ℤ) ^ (2 * (k + 2) + 2) = 4 * 2 ^ (2 * k + 4) := by ring
    have q3 : (2 : ℤ) ^ (2 * (k + 1) + 2) = 2 ^ (2 * k + 4) := by ring
    linarith

theorem rec_iff : ∀ n : ℕ, 6 < n →
    ((a n : ℤ) = 7 * (a (n - 2) : ℤ) - 14 * (a (n - 4) : ℤ) + 8 * (a (n - 6) : ℤ) ↔ n ≠ 8) := by
  intro n hn
  rcases (show n = 7 ∨ n = 8 ∨ 9 ≤ n by omega) with rfl | rfl | h9
  · norm_num [va7, va5, va3, va1]
  · norm_num [va8, va6, va4, va2]
  · exact ⟨fun _ => by omega, fun _ => rec_big n h9⟩

theorem gf : PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
      1 + 2 * X - 5 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 4 - 14 * X ^ 6 + 8 * X ^ 8 := by
  have hL : PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
      PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 0 -
        PowerSeries.C (R := ℤ) 7 * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2) +
        PowerSeries.C (R := ℤ) 14 * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4) -
        PowerSeries.C (R := ℤ) 8 * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 6) := by
    simp only [map_ofNat]
    ring
  have hR : (1 + 2 * X - 5 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 4 - 14 * X ^ 6 + 8 * X ^ 8 : PowerSeries ℤ) =
      PowerSeries.C (R := ℤ) 1 * X ^ 0 + PowerSeries.C (R := ℤ) 2 * X ^ 1 -
        PowerSeries.C (R := ℤ) 5 * X ^ 2 - PowerSeries.C (R := ℤ) 2 * X ^ 3 +
        PowerSeries.C (R := ℤ) 7 * X ^ 4 - PowerSeries.C (R := ℤ) 14 * X ^ 6 +
        PowerSeries.C (R := ℤ) 8 * X ^ 8 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> norm_num [va0, va1, va2, va3, va4, va5, va6, va7, va8]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have hr := rec_big (m + 9) (by omega)
    have e2 : m + 9 - 2 = m + 7 := by omega
    have e4 : m + 9 - 4 = m + 5 := by omega
    have e6 : m + 9 - 6 = m + 3 := by omega
    rw [e2, e4, e6] at hr
    have c0 : m + 9 ≠ 0 := by omega
    have c1 : m + 9 ≠ 1 := by omega
    have c2 : m + 9 ≠ 2 := by omega
    have c3 : m + 9 ≠ 3 := by omega
    have c4 : m + 9 ≠ 4 := by omega
    have c6 : m + 9 ≠ 6 := by omega
    have c8 : m + 9 ≠ 8 := by omega
    have d0 : 0 ≤ m + 9 := by omega
    have d2 : 2 ≤ m + 9 := by omega
    have d4 : 4 ≤ m + 9 := by omega
    have d6 : 6 ≤ m + 9 := by omega
    simp only [c0, c1, c2, c3, c4, c6, c8, d0, d2, d4, d6, e2, e4, e6, ↓reduceIte, Nat.sub_zero,
      mul_zero, add_zero, sub_zero, zero_add, zero_sub, neg_zero]
    linarith [hr]

end HB67R213


namespace REC5A279879

theorem st_eq (n : ℕ) : ∀ x y : ℤ, OMA.S_oeis_a279879_c2.state n x y = REC5OLD279.stage n x y := by
  induction n with
  | zero =>
    intro x y
    first
      | rfl
      | simp [OMA.S_oeis_a279879_c2.state, REC5OLD279.stage]
  | succ n ih =>
    intro x y
    rw [HB67R213.stage_succ]
    simp only [OMA.S_oeis_a279879_c2.state, HB67R213.rl, REC5OLD279.next, ih]
    first
      | rfl
      | (congr 1; omega)
      | (rw [Nat.add_comm])

theorem a_eq (n : ℕ) : OMA.S_oeis_a279879_c2.a n = (REC5OLD279.a n : ℤ) := by
  unfold OMA.S_oeis_a279879_c2.a REC5OLD279.a
  push_cast
  conv_lhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have h1 : (((n + 1 - 1 - j : ℕ) : ℤ) - (n : ℤ)) = -(j : ℤ) := by omega
  have h2 : n - (n + 1 - 1 - j) = j := by omega
  simp only [h1, h2, st_eq]

end REC5A279879

theorem OMA.solution : type_of% @OMA.S_oeis_a279879_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    rw [REC5A279879.a_eq n, REC5A279879.a_eq (n - 2), REC5A279879.a_eq (n - 4),
      REC5A279879.a_eq (n - 6)]
    exact (HB67R213.rec_iff n (by omega)).2 (by omega)
  · have hm : PowerSeries.mk OMA.S_oeis_a279879_c2.a =
        PowerSeries.mk (fun n => (REC5OLD279.a n : ℤ)) := by
      congr 1
      funext n
      exact REC5A279879.a_eq n
    rw [hm]
    exact HB67R213.gf
