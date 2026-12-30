import OMAStatements.S_oeis_a236305_c2
import Mathlib

/-!
Split both coordinates at `m = 2 ^ b`, where `n = m + r` and `r < m`.
For `x, y < n` the third pile is forced, `z = x ^^^ y`, so the count is the number of pairs
`(x, y)` with `x ^^^ y < n`. Below `m` every pair counts (`m ^ 2` pairs); a pair with exactly
one coordinate at least `m` has `x ^^^ y = m + (low part)`, which gives `r ^ 2` pairs in each
of the two cases; a pair with both coordinates at least `m` always counts (`r ^ 2` pairs).
-/

namespace HB70Nim

open OMA.S_oeis_a236305_c2

theorem xcan (a v : ℕ) : (a ^^^ v) ^^^ v = a :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_xor]
    cases a.testBit i <;> cases v.testBit i <;> rfl

theorem xa (a c d : ℕ) : (a ^^^ c) ^^^ d = a ^^^ (c ^^^ d) :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_xor]
    cases a.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

theorem xl (a c d : ℕ) : a ^^^ (c ^^^ d) = c ^^^ (a ^^^ d) :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_xor]
    cases a.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

theorem xcc (c u v : ℕ) : (c ^^^ u) ^^^ (c ^^^ v) = u ^^^ v :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_xor]
    cases c.testBit i <;> cases u.testBit i <;> cases v.testBit i <;> rfl

theorem xe (p z : ℕ) : p ^^^ z = 0 ↔ p = z := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have h2 : (p ^^^ z).testBit i = false := by rw [h]; exact Nat.zero_testBit i
    rw [Nat.testBit_xor] at h2
    revert h2
    cases p.testBit i <;> cases z.testBit i <;> decide
  · rintro rfl
    exact Nat.xor_self p

theorem K (b w : ℕ) (hw : w < 2 ^ b) : 2 ^ b ^^^ w = 2 ^ b + w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy i b with h | h | h
  · rw [Nat.testBit_two_pow_add_gt h w]
    have hd : decide (b = i) = false := decide_eq_false (by omega)
    rw [hd] <;> simp
  · subst h
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hw] <;> simp
  · have h1 : w < 2 ^ i := lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (le_of_lt h))
    have h3 : 2 ^ b * 2 ≤ 2 ^ i :=
      calc 2 ^ b * 2 = 2 ^ (b + 1) := (pow_succ 2 b).symm
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt h)
    have h2 : 2 ^ b + w < 2 ^ i := by omega
    have hd : decide (b = i) = false := decide_eq_false (by omega)
    rw [hd, Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2] <;> simp

theorem L1 (b x v : ℕ) (hx : x < 2 ^ b) (hv : v < 2 ^ b) :
    x ^^^ (2 ^ b + v) = 2 ^ b + (x ^^^ v) := by
  rw [← K b v hv, ← K b (x ^^^ v) (Nat.xor_lt_two_pow hx hv)]
  exact xl x (2 ^ b) v

theorem L2 (b u y : ℕ) (hu : u < 2 ^ b) (hy : y < 2 ^ b) :
    (2 ^ b + u) ^^^ y = 2 ^ b + (u ^^^ y) := by
  rw [← K b u hu, ← K b (u ^^^ y) (Nat.xor_lt_two_pow hu hy)]
  exact xa (2 ^ b) u y

theorem L3 (b u v : ℕ) (hu : u < 2 ^ b) (hv : v < 2 ^ b) :
    (2 ^ b + u) ^^^ (2 ^ b + v) = u ^^^ v := by
  rw [← K b u hu, ← K b v hv]
  exact xcc (2 ^ b) u v

/-- Indicator that the forced third pile `x ^^^ y` is below `N`. -/
def g (N x y : ℕ) : ℕ := if x ^^^ y < N then 1 else 0

/-- Number of pairs below `N` whose xor is below `N`. -/
def G (N : ℕ) : ℕ := ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, g N x y

theorem cardEq (N : ℕ) :
    ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter
      (fun t : ℕ × ℕ × ℕ => t.1 ^^^ t.2.1 ^^^ t.2.2 = 0)).card = G N := by
  rw [Finset.card_filter, Finset.sum_product]
  unfold G
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  show ∑ z ∈ Finset.range N, (if x ^^^ y ^^^ z = 0 then 1 else 0) =
    if x ^^^ y < N then 1 else 0
  have hz : ∀ z ∈ Finset.range N,
      (if x ^^^ y ^^^ z = 0 then 1 else 0) = (if x ^^^ y = z then 1 else 0) :=
    fun z _ => if_congr (xe _ _) rfl rfl
  rw [Finset.sum_congr rfl hz, Finset.sum_ite_eq]
  exact if_congr Finset.mem_range rfl rfl

theorem cnt (b r v : ℕ) (hr : r ≤ 2 ^ b) (hv : v < 2 ^ b) :
    ∑ x ∈ Finset.range (2 ^ b), (if x ^^^ v < r then 1 else 0) = r := by
  have e : ∑ x ∈ Finset.range (2 ^ b), (if x ^^^ v < r then 1 else 0) =
      ∑ w ∈ Finset.range (2 ^ b), (if w < r then 1 else 0) := by
    refine Finset.sum_nbij' (fun x => x ^^^ v) (fun x => x ^^^ v) ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (intro a ha
         simp only [Finset.mem_range] at ha ⊢
         exact Nat.xor_lt_two_pow ha hv)
      | (intro a _
         exact xcan a v)
      | (intro a _
         rfl)
  rw [e]
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ b = r + k := ⟨2 ^ b - r, by omega⟩
  rw [hk, Finset.sum_range_add]
  have h1 : ∑ w ∈ Finset.range r, (if w < r then 1 else 0) = ∑ w ∈ Finset.range r, 1 :=
    Finset.sum_congr rfl (fun w hw => if_pos (Finset.mem_range.mp hw))
  have h2 : ∑ j ∈ Finset.range k, (if r + j < r then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun j _ => if_neg (show ¬ (r + j < r) by omega))
  rw [h1, h2]
  simp

theorem rowLow (b r x : ℕ) (hr : r < 2 ^ b) (hx : x < 2 ^ b) :
    ∑ y ∈ Finset.range (2 ^ b + r), g (2 ^ b + r) x y =
      2 ^ b + ∑ v ∈ Finset.range r, (if x ^^^ v < r then 1 else 0) := by
  rw [Finset.sum_range_add]
  congr 1
  · have h : ∀ y ∈ Finset.range (2 ^ b), g (2 ^ b + r) x y = 1 := by
      intro y hy
      rw [Finset.mem_range] at hy
      have hxy := Nat.xor_lt_two_pow hx hy
      unfold g
      rw [if_pos (show x ^^^ y < 2 ^ b + r by omega)]
    rw [Finset.sum_congr rfl h]
    simp
  · apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_range] at hv
    unfold g
    rw [L1 b x v hx (by omega)]
    split_ifs <;> omega

theorem rowHigh (b r u : ℕ) (hr : r < 2 ^ b) (hu : u < r) :
    ∑ y ∈ Finset.range (2 ^ b + r), g (2 ^ b + r) (2 ^ b + u) y =
      ∑ y ∈ Finset.range (2 ^ b), (if u ^^^ y < r then 1 else 0) + r := by
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mem_range] at hy
    unfold g
    rw [L2 b u y (by omega) hy]
    split_ifs <;> omega
  · have h : ∀ v ∈ Finset.range r, g (2 ^ b + r) (2 ^ b + u) (2 ^ b + v) = 1 := by
      intro v hv
      rw [Finset.mem_range] at hv
      unfold g
      rw [L3 b u v (by omega) (by omega)]
      have huv := Nat.xor_lt_two_pow (show u < 2 ^ b by omega) (show v < 2 ^ b by omega)
      rw [if_pos (show u ^^^ v < 2 ^ b + r by omega)]
    rw [Finset.sum_congr rfl h]
    simp

theorem key (b r : ℕ) (hr : r < 2 ^ b) : G (2 ^ b + r) = (2 ^ b) ^ 2 + 3 * r ^ 2 := by
  have hB : ∑ x ∈ Finset.range (2 ^ b), ∑ v ∈ Finset.range r,
      (if x ^^^ v < r then 1 else 0) = r * r := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun v hv => cnt b r v (le_of_lt hr)
      (lt_trans (Finset.mem_range.mp hv) hr))]
    simp
  have hC : ∑ u ∈ Finset.range r, ∑ y ∈ Finset.range (2 ^ b),
      (if u ^^^ y < r then 1 else 0) = r * r := by
    have h : ∀ u ∈ Finset.range r,
        ∑ y ∈ Finset.range (2 ^ b), (if u ^^^ y < r then 1 else 0) = r := by
      intro u hu
      calc ∑ y ∈ Finset.range (2 ^ b), (if u ^^^ y < r then 1 else 0)
          = ∑ y ∈ Finset.range (2 ^ b), (if y ^^^ u < r then 1 else 0) :=
            Finset.sum_congr rfl (fun y _ => by rw [Nat.xor_comm])
        _ = r := cnt b r u (le_of_lt hr) (lt_trans (Finset.mem_range.mp hu) hr)
    rw [Finset.sum_congr rfl h]
    simp
  unfold G
  rw [Finset.sum_range_add]
  rw [Finset.sum_congr rfl (fun x hx => rowLow b r x hr (Finset.mem_range.mp hx))]
  rw [Finset.sum_congr rfl (fun u hu => rowHigh b r u hr (Finset.mem_range.mp hu))]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hB, hC]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem aEq (n : ℕ) (hn : 1 ≤ n) : a (n - 1) = G n := by
  unfold a
  rw [Nat.sub_add_cancel hn]
  exact cardEq n

theorem mainP : ∀ n : ℕ, 1 ≤ n →
    a (n - 1) = 4 ^ Nat.log 2 n + 3 * (n % 2 ^ Nat.log 2 n) ^ 2 := by
  intro n hn
  rw [aEq n hn]
  have hm := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hlt := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) n
  generalize Nat.log 2 n = b at hm hlt ⊢
  have hlt' : n < 2 ^ b * 2 := by
    rw [← pow_succ]
    exact hlt
  obtain ⟨r, rfl⟩ : ∃ r, n = 2 ^ b + r := ⟨n - 2 ^ b, by omega⟩
  have hr2 : r < 2 ^ b := by omega
  have hmod : (2 ^ b + r) % 2 ^ b = r := by
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr2]
  have h4 : (4 : ℕ) ^ b = (2 ^ b) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [key b r hr2, hmod, h4]

end HB70Nim

theorem OMA.solution : type_of% @OMA.S_oeis_a236305_c2.main := HB70Nim.mainP
