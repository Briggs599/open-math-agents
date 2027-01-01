import OMAStatements.S_oeis_a267156_c2
import Mathlib

/-!
Rule 107 (elementary) from a single ON cell. For every stage n >= 15 the row is given exactly by
finite tables (edges with period 4 in n, strips with period 1 in i, centre |i| <= 0); the induction
step is a finite check of the rule on the tables, and stages n <= 15 are checked against an exact
table. So the middle cell is periodic in n from stage 15 on; with a(n+1) = 10 a(n) + cell(n+1)
this gives the recurrence and the g.f.
-/

namespace CAF107M

open OMA.S_oeis_a267156_c2
open PowerSeries

def rl (l c r : Bool) : Bool := Nat.testBit 107 (4 * l.toNat + 2 * c.toNat + r.toNat)

def st (n : ℕ) (i : ℤ) : Bool := row n i

theorem st_zero (i : ℤ) : st 0 i = decide (i = 0) := rfl

theorem st_succ (n : ℕ) (i : ℤ) : st (n + 1) i = rl (st n (i - 1)) (st n i) (st n (i + 1)) := rfl


theorem toNatEx (z : ℤ) (h : 0 ≤ z) : ∃ i : ℕ, z = (i : ℤ) :=
  ⟨z.toNat, (Int.toNat_of_nonneg h).symm⟩

/-! ### Exact stages `0 ≤ n ≤ 15` -/

def rowsD : List ℕ := [1, 1, 26, 59, 476, 751, 7024, 16319, 115136, 195327, 1776384, 4177919, 29474816, 50003967, 454754304, 1069547519]

def bgE (n : ℕ) : Bool := Nat.testBit 43690 n

def Ed (n : ℕ) (i : ℤ) : Bool :=
  if -(n:ℤ) ≤ i ∧ i ≤ (n:ℤ) then Nat.testBit (rowsD.getD n 0) (i + (n:ℤ)).toNat else bgE n

theorem Ed_out (n : ℕ) (i : ℤ) (h : i < -(n:ℤ) ∨ (n:ℤ) < i) : Ed n i = bgE n := by
  unfold Ed
  rw [if_neg (show ¬ (-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)) by omega)]

theorem bgE_step : ∀ n : ℕ, n < 15 → rl (bgE n) (bgE n) (bgE n) = bgE (n + 1) := by
  decide +kernel

theorem Ed_check : ∀ n : ℕ, n < 15 → ∀ j : ℕ, j < 2 * n + 3 →
    rl (Ed n ((j:ℤ) - ((n:ℤ) + 1) - 1)) (Ed n ((j:ℤ) - ((n:ℤ) + 1))) (Ed n ((j:ℤ) - ((n:ℤ) + 1) + 1))
      = Ed (n + 1) ((j:ℤ) - ((n:ℤ) + 1)) := by
  decide +kernel

theorem Ed_zero (i : ℤ) : st 0 i = Ed 0 i := by
  by_cases h : i = 0
  · subst h
    rw [st_zero]
    decide +kernel
  · rw [st_zero, decide_eq_false h, Ed_out 0 i (by omega), show bgE 0 = false by decide +kernel]

theorem Ed_all : ∀ n : ℕ, n ≤ 15 → ∀ i : ℤ, st n i = Ed n i := by
  intro n
  induction n with
  | zero =>
    intro _ i
    exact Ed_zero i
  | succ n ih =>
    intro hn i
    have ih' := ih (by omega)
    rw [st_succ, ih' (i - 1), ih' i, ih' (i + 1)]
    by_cases hb : -((n:ℤ) + 1) ≤ i ∧ i ≤ (n:ℤ) + 1
    · obtain ⟨j, hj⟩ := toNatEx (i + ((n:ℤ) + 1)) (by omega)
      have hi : i = (j:ℤ) - ((n:ℤ) + 1) := by omega
      subst hi
      exact Ed_check n (by omega) j (by omega)
    · rw [Ed_out n (i - 1) (by omega), Ed_out n i (by omega), Ed_out n (i + 1) (by omega),
        Ed_out (n + 1) i (by omega)]
      exact bgE_step n (by omega)

/-! ### Tables for stages `n ≥ 15` (`k = n % 4`) -/

def bgv (k : ℕ) : Bool := Nat.testBit 10 k
def wlD : List ℕ := [0, 8191, 0, 8191]
def wrD : List ℕ := [1799, 6906, 6939, 7934]
def slD : List ℕ := [0, 1, 0, 1]
def srD : List ℕ := [0, 1, 0, 1]
def cnD : List ℕ := [0, 1, 0, 1]

/-- left part in the frame `u = i + n`; the strip by the residue of `-i`. -/
def Lv (k : ℕ) (u : ℤ) : Bool :=
  if u < 0 then bgv k
  else if u ≤ 12 then Nat.testBit (wlD.getD k 0) u.toNat
  else Nat.testBit (slD.getD k 0) (((k:ℤ) - u) % 1).toNat

/-- right part in the frame `v = n - i`; the strip by the residue of `i`. -/
def Rv (k : ℕ) (v : ℤ) : Bool :=
  if v < 0 then bgv k
  else if v ≤ 12 then Nat.testBit (wrD.getD k 0) v.toNat
  else Nat.testBit (srD.getD k 0) (((k:ℤ) - v) % 1).toNat

def SL (k : ℕ) (r : ℤ) : Bool := Nat.testBit (slD.getD k 0) (r % 1).toNat
def SR (k : ℕ) (r : ℤ) : Bool := Nat.testBit (srD.getD k 0) (r % 1).toNat
def Cn (k : ℕ) (i : ℤ) : Bool := Nat.testBit (cnD.getD k 0) (i + 0).toNat

def Vv (n : ℕ) (i : ℤ) : Bool :=
  if i ≤ -1 then Lv (n % 4) (i + n) else if i ≤ 0 then Cn (n % 4) i else Rv (n % 4) (n - i)

def Nb (k : ℕ) (i : ℤ) : Bool :=
  if i ≤ -1 then SL k 1 else if i ≤ 0 then Cn k i else SR k 1

theorem Lv_neg (k : ℕ) (u : ℤ) (h : u < 0) : Lv k u = bgv k := by
  unfold Lv
  rw [if_pos h]

theorem Lv_S (k : ℕ) (u s : ℤ) (hu : 13 ≤ u) (hr : ((k:ℤ) - u) % 1 = s % 1) : Lv k u = SL k s := by
  unfold Lv SL
  rw [if_neg (show ¬ (u < 0) by omega), if_neg (show ¬ (u ≤ 12) by omega), hr]

theorem Rv_neg (k : ℕ) (v : ℤ) (h : v < 0) : Rv k v = bgv k := by
  unfold Rv
  rw [if_pos h]

theorem Rv_S (k : ℕ) (v s : ℤ) (hv : 13 ≤ v) (hr : ((k:ℤ) - v) % 1 = s % 1) : Rv k v = SR k s := by
  unfold Rv SR
  rw [if_neg (show ¬ (v < 0) by omega), if_neg (show ¬ (v ≤ 12) by omega), hr]

theorem bgstep : ∀ k : ℕ, k < 4 → rl (bgv k) (bgv k) (bgv k) = bgv ((k + 1) % 4) := by
  decide +kernel

theorem LstepF : ∀ k : ℕ, k < 4 → ∀ i : ℕ, i < 15 →
    rl (Lv k ((i:ℤ) - 2)) (Lv k ((i:ℤ) - 1)) (Lv k (i:ℤ)) = Lv ((k + 1) % 4) (i:ℤ) := by
  decide +kernel

theorem RstepF : ∀ k : ℕ, k < 4 → ∀ i : ℕ, i < 15 →
    rl (Rv k (i:ℤ)) (Rv k ((i:ℤ) - 1)) (Rv k ((i:ℤ) - 2)) = Rv ((k + 1) % 4) (i:ℤ) := by
  decide +kernel

theorem SLstepF : ∀ k : ℕ, k < 4 → ∀ r : ℕ, r < 1 →
    rl (SL k ((r:ℤ) + 2)) (SL k ((r:ℤ) + 1)) (SL k (r:ℤ)) = SL ((k + 1) % 4) ((r:ℤ) + 1) := by
  decide +kernel

theorem SRstepF : ∀ k : ℕ, k < 4 → ∀ r : ℕ, r < 1 →
    rl (SR k (r:ℤ)) (SR k ((r:ℤ) + 1)) (SR k ((r:ℤ) + 2)) = SR ((k + 1) % 4) ((r:ℤ) + 1) := by
  decide +kernel

theorem MLstepF : ∀ k : ℕ, k < 4 →
    rl (SL k 2) (SL k 1) (Cn k (-0)) = SL ((k + 1) % 4) 1 := by
  decide +kernel

theorem MRstepF : ∀ k : ℕ, k < 4 →
    rl (Cn k 0) (SR k 1) (SR k 2) = SR ((k + 1) % 4) 1 := by
  decide +kernel

theorem CstepF : ∀ k : ℕ, k < 4 → ∀ j : ℕ, j < 1 →
    rl (Nb k ((j:ℤ) - 0 - 1)) (Nb k ((j:ℤ) - 0)) (Nb k ((j:ℤ) - 0 + 1)) = Cn ((k + 1) % 4) ((j:ℤ) - 0) := by
  decide +kernel

theorem Lstep (k : ℕ) (hk : k < 4) (u : ℤ) :
    rl (Lv k (u - 2)) (Lv k (u - 1)) (Lv k u) = Lv ((k + 1) % 4) u := by
  by_cases h0 : u < 0
  · rw [Lv_neg k (u - 2) (by omega), Lv_neg k (u - 1) (by omega), Lv_neg k u h0,
      Lv_neg ((k + 1) % 4) u h0]
    exact bgstep k hk
  · by_cases h1 : u ≤ 14
    · obtain ⟨i, hi⟩ := toNatEx u (by omega)
      subst hi
      exact LstepF k hk i (by omega)
    · obtain ⟨r, hr⟩ := toNatEx (((k:ℤ) - u) % 1) (by omega)
      have hrQ : r < 1 := by omega
      rw [Lv_S k (u - 2) ((r:ℤ) + 2) (by omega) (by omega), Lv_S k (u - 1) ((r:ℤ) + 1) (by omega) (by omega),
        Lv_S k u (r:ℤ) (by omega) (by omega), Lv_S ((k + 1) % 4) u ((r:ℤ) + 1) (by omega) (by omega)]
      exact SLstepF k hk r hrQ

theorem Rstep (k : ℕ) (hk : k < 4) (v : ℤ) :
    rl (Rv k v) (Rv k (v - 1)) (Rv k (v - 2)) = Rv ((k + 1) % 4) v := by
  by_cases h0 : v < 0
  · rw [Rv_neg k (v - 2) (by omega), Rv_neg k (v - 1) (by omega), Rv_neg k v h0,
      Rv_neg ((k + 1) % 4) v h0]
    exact bgstep k hk
  · by_cases h1 : v ≤ 14
    · obtain ⟨i, hi⟩ := toNatEx v (by omega)
      subst hi
      exact RstepF k hk i (by omega)
    · obtain ⟨r, hr⟩ := toNatEx (((k:ℤ) - v) % 1) (by omega)
      have hrQ : r < 1 := by omega
      rw [Rv_S k v (r:ℤ) (by omega) (by omega), Rv_S k (v - 1) ((r:ℤ) + 1) (by omega) (by omega),
        Rv_S k (v - 2) ((r:ℤ) + 2) (by omega) (by omega), Rv_S ((k + 1) % 4) v ((r:ℤ) + 1) (by omega) (by omega)]
      exact SRstepF k hk r hrQ

def Inv (n : ℕ) : Prop := ∀ i : ℤ, st n i = Vv n i

theorem Vv_L (n : ℕ) (i : ℤ) (h : i ≤ -1) : Vv n i = Lv (n % 4) (i + n) := by
  unfold Vv
  rw [if_pos h]

theorem Vv_R (n : ℕ) (i : ℤ) (h : 1 ≤ i) : Vv n i = Rv (n % 4) (n - i) := by
  unfold Vv
  rw [if_neg (show ¬ (i ≤ -1) by omega), if_neg (show ¬ (i ≤ 0) by omega)]

theorem Vv_Nb (n : ℕ) (hn : 14 ≤ n) (i : ℤ) (h1 : -1 ≤ i) (h2 : i ≤ 1) : Vv n i = Nb (n % 4) i := by
  unfold Vv Nb
  by_cases ha : i ≤ -1
  · rw [if_pos ha, if_pos ha]
    exact Lv_S (n % 4) (i + n) 1 (by omega) (by omega)
  · rw [if_neg ha, if_neg ha]
    by_cases hb : i ≤ 0
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      exact Rv_S (n % 4) (n - i) 1 (by omega) (by omega)

theorem A0_check : ∀ j : ℕ, j < 31 → Ed 15 ((j:ℤ) - 15) = Vv 15 ((j:ℤ) - 15) := by
  decide +kernel

theorem InvN0 : Inv 15 := by
  intro i
  rw [Ed_all 15 le_rfl i]
  by_cases hb : -15 ≤ i ∧ i ≤ 15
  · obtain ⟨j, hj⟩ := toNatEx (i + 15) (by omega)
    have hi : i = (j:ℤ) - 15 := by omega
    subst hi
    exact A0_check j (by omega)
  · rw [Ed_out 15 i (by omega)]
    by_cases hl : i < 0
    · rw [Vv_L 15 i (by omega), Lv_neg (15 % 4) (i + ((15:ℕ):ℤ)) (by omega)]
      decide +kernel
    · rw [Vv_R 15 i (by omega), Rv_neg (15 % 4) (((15:ℕ):ℤ) - i) (by omega)]
      decide +kernel

theorem Inv_succ (n : ℕ) (hn : 15 ≤ n) (hI : Inv n) : Inv (n + 1) := by
  intro i
  rw [st_succ, hI (i - 1), hI i, hI (i + 1)]
  have hm : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
  by_cases h1 : i ≤ -2
  · rw [Vv_L n (i - 1) (by omega), Vv_L n i (by omega), Vv_L n (i + 1) (by omega), Vv_L (n + 1) i (by omega), hm]
    have e1 : i - 1 + (n:ℤ) = i + ((n + 1 : ℕ) : ℤ) - 2 := by push_cast; ring
    have e2 : i + (n:ℤ) = i + ((n + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    have e3 : i + 1 + (n:ℤ) = i + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e3]
    exact Lstep (n % 4) (Nat.mod_lt _ (by norm_num)) _
  · by_cases h2 : i = -1
    · subst h2
      rw [Vv_L n (-1 - 1) (by norm_num), Vv_L n (-1) (by norm_num), Vv_L (n + 1) (-1) (by norm_num), hm,
        Lv_S (n % 4) (-1 - 1 + (n:ℤ)) 2 (by omega) (by omega),
        Lv_S (n % 4) (-1 + (n:ℤ)) 1 (by omega) (by omega),
        Lv_S ((n % 4 + 1) % 4) (-1 + ((n + 1 : ℕ) : ℤ)) 1 (by omega) (by omega)]
      rw [show (-1:ℤ) + 1 = -0 by norm_num, show Vv n (-0) = Cn (n % 4) (-0) by
        unfold Vv; rw [if_neg (show ¬ ((-0:ℤ) ≤ -1) by norm_num), if_pos (show (-0:ℤ) ≤ 0 by norm_num)]]
      exact MLstepF (n % 4) (Nat.mod_lt _ (by norm_num))
    · by_cases h3 : i ≤ 0
      · rw [Vv_Nb n (by omega) (i - 1) (by omega) (by omega), Vv_Nb n (by omega) i (by omega) (by omega),
          Vv_Nb n (by omega) (i + 1) (by omega) (by omega)]
        rw [show Vv (n + 1) i = Cn ((n + 1) % 4) i by
          unfold Vv; rw [if_neg (show ¬ (i ≤ -1) by omega), if_pos h3], hm]
        obtain ⟨j, hj⟩ := toNatEx (i + 0) (by omega)
        have hi : i = (j:ℤ) - 0 := by omega
        subst hi
        exact CstepF (n % 4) (Nat.mod_lt _ (by norm_num)) j (by omega)
      · by_cases h4 : i = 1
        · subst h4
          rw [Vv_R n (1 + 1) (by norm_num), Vv_R n 1 (by norm_num), Vv_R (n + 1) 1 (by norm_num), hm,
            Rv_S (n % 4) ((n:ℤ) - (1 + 1)) 2 (by omega) (by omega),
            Rv_S (n % 4) ((n:ℤ) - 1) 1 (by omega) (by omega),
            Rv_S ((n % 4 + 1) % 4) (((n + 1 : ℕ) : ℤ) - 1) 1 (by omega) (by omega)]
          rw [show (1:ℤ) - 1 = 0 by norm_num, show Vv n 0 = Cn (n % 4) 0 by
            unfold Vv; rw [if_neg (show ¬ ((0:ℤ) ≤ -1) by norm_num), if_pos (show (0:ℤ) ≤ 0 by norm_num)]]
          exact MRstepF (n % 4) (Nat.mod_lt _ (by norm_num))
        · rw [Vv_R n (i - 1) (by omega), Vv_R n i (by omega), Vv_R n (i + 1) (by omega), Vv_R (n + 1) i (by omega), hm]
          have e1 : (n:ℤ) - (i - 1) = ((n + 1 : ℕ) : ℤ) - i := by push_cast; ring
          have e2 : (n:ℤ) - i = ((n + 1 : ℕ) : ℤ) - i - 1 := by push_cast; ring
          have e3 : (n:ℤ) - (i + 1) = ((n + 1 : ℕ) : ℤ) - i - 2 := by push_cast; ring
          rw [e1, e2, e3]
          exact Rstep (n % 4) (Nat.mod_lt _ (by norm_num)) _

theorem Inv_all (n : ℕ) (hn : 15 ≤ n) : Inv n := by
  induction n, hn using Nat.le_induction with
  | base => exact InvN0
  | succ n hn ih => exact Inv_succ n hn ih

/-! ### The middle column -/

def Hs (f : ℕ → ℕ) (b : ℕ) (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, f i * b ^ (m - 1 - i)

theorem Hs_succ (f : ℕ → ℕ) (b m : ℕ) : Hs f b (m + 1) = b * Hs f b m + f m := by
  unfold Hs
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have h1 : m + 1 - 1 - m = 0 := by omega
  rw [h1, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have h2 : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
  rw [h2, pow_succ]
  ring

theorem Hs_congr (f g : ℕ → ℕ) (b m : ℕ) (h : ∀ i, i < m → f i = g i) : Hs f b m = Hs g b m := by
  unfold Hs
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

def cv (t : ℕ) : ℕ := (st t 0).toNat

theorem cen_val (t : ℕ) (ht : 15 ≤ t) : st t 0 = Cn (t % 4) 0 := by
  rw [Inv_all t ht]
  unfold Vv
  rw [if_neg (show ¬ ((0:ℤ) ≤ -1) by norm_num), if_pos (show (0:ℤ) ≤ 0 by norm_num)]
theorem cv_0 (t : ℕ) (ht : 15 ≤ t) (h : t % 4 = 0) : cv t = 0 := by
  unfold cv
  rw [cen_val t ht, h]
  decide +kernel

theorem cv_1 (t : ℕ) (ht : 15 ≤ t) (h : t % 4 = 1) : cv t = 1 := by
  unfold cv
  rw [cen_val t ht, h]
  decide +kernel

theorem cv_2 (t : ℕ) (ht : 15 ≤ t) (h : t % 4 = 2) : cv t = 0 := by
  unfold cv
  rw [cen_val t ht, h]
  decide +kernel

theorem cv_3 (t : ℕ) (ht : 15 ≤ t) (h : t % 4 = 3) : cv t = 1 := by
  unfold cv
  rw [cen_val t ht, h]
  decide +kernel

theorem a_eq (n : ℕ) : a n = Hs cv 10 (n + 1) := by
  unfold OMA.S_oeis_a267156_c2.a Hs cv st
  apply Finset.sum_congr rfl
  intro i _
  rw [show n + 1 - 1 - i = n - i by omega]
  cases OMA.S_oeis_a267156_c2.row i 0 <;> simp

theorem a_E (n : ℕ) (hn : n ≤ 15) : a n = Hs (fun t => (Ed t 0).toNat) 10 (n + 1) := by
  rw [a_eq]
  apply Hs_congr
  intro t ht
  unfold cv
  rw [Ed_all t (by omega) 0]

theorem a_succ (n : ℕ) : a (n + 1) = 10 * a n + cv (n + 1) := by
  rw [a_eq, a_eq, Hs_succ cv 10 (n + 1)]

theorem va0 : a 0 = 1 := by
  rw [a_E 0 (by norm_num)]
  decide +kernel

theorem va1 : a 1 = 10 := by
  rw [a_E 1 (by norm_num)]
  decide +kernel

theorem va2 : a 2 = 100 := by
  rw [a_E 2 (by norm_num)]
  decide +kernel

theorem va3 : a 3 = 1001 := by
  rw [a_E 3 (by norm_num)]
  decide +kernel

theorem va4 : a 4 = 10011 := by
  rw [a_E 4 (by norm_num)]
  decide +kernel

theorem va5 : a 5 = 100111 := by
  rw [a_E 5 (by norm_num)]
  decide +kernel

theorem va6 : a 6 = 1001111 := by
  rw [a_E 6 (by norm_num)]
  decide +kernel

theorem va7 : a 7 = 10011111 := by
  rw [a_E 7 (by norm_num)]
  decide +kernel

theorem va8 : a 8 = 100111111 := by
  rw [a_E 8 (by norm_num)]
  decide +kernel

theorem va9 : a 9 = 1001111111 := by
  rw [a_E 9 (by norm_num)]
  decide +kernel

theorem va10 : a 10 = 10011111110 := by
  rw [a_E 10 (by norm_num)]
  decide +kernel

theorem va11 : a 11 = 100111111101 := by
  rw [a_E 11 (by norm_num)]
  decide +kernel

theorem va12 : a 12 = 1001111111010 := by
  rw [a_E 12 (by norm_num)]
  decide +kernel

theorem va13 : a 13 = 10011111110101 := by
  rw [a_E 13 (by norm_num)]
  decide +kernel

theorem va14 : a 14 = 100111111101010 := by
  rw [a_E 14 (by norm_num)]
  decide +kernel

theorem va15 : a 15 = 1001111111010101 := by
  rw [a_E 15 (by norm_num)]
  decide +kernel

theorem va16 : a 16 = 10011111110101010 := by
  have h := a_succ 15
  rw [va15, cv_0 (15 + 1) (by norm_num) (by norm_num)] at h
  exact h

theorem va17 : a 17 = 100111111101010101 := by
  have h := a_succ 16
  rw [va16, cv_1 (16 + 1) (by norm_num) (by norm_num)] at h
  exact h

theorem rec_all_big_0 (n : ℕ) (hn : 18 ≤ n) (h : n % 4 = 0) :
    (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  have d0 := a_succ (n - 1)
  rw [show n - 1 + 1 = n by omega, cv_0 n (by omega) (by omega)] at d0
  have e0 : ((a n : ℕ) : ℤ) = 10 * ((a (n - 1) : ℕ) : ℤ) + 0 := by exact_mod_cast d0
  have d1 := a_succ (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega, cv_3 (n - 1) (by omega) (by omega)] at d1
  have e1 : ((a (n - 1) : ℕ) : ℤ) = 10 * ((a (n - 2) : ℕ) : ℤ) + 1 := by exact_mod_cast d1
  have d2 := a_succ (n - 3)
  rw [show n - 3 + 1 = n - 2 by omega, cv_2 (n - 2) (by omega) (by omega)] at d2
  have e2 : ((a (n - 2) : ℕ) : ℤ) = 10 * ((a (n - 3) : ℕ) : ℤ) + 0 := by exact_mod_cast d2
  linear_combination (1:ℤ) * e0 + (-1:ℤ) * e2

theorem rec_all_big_1 (n : ℕ) (hn : 18 ≤ n) (h : n % 4 = 1) :
    (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  have d0 := a_succ (n - 1)
  rw [show n - 1 + 1 = n by omega, cv_1 n (by omega) (by omega)] at d0
  have e0 : ((a n : ℕ) : ℤ) = 10 * ((a (n - 1) : ℕ) : ℤ) + 1 := by exact_mod_cast d0
  have d1 := a_succ (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega, cv_0 (n - 1) (by omega) (by omega)] at d1
  have e1 : ((a (n - 1) : ℕ) : ℤ) = 10 * ((a (n - 2) : ℕ) : ℤ) + 0 := by exact_mod_cast d1
  have d2 := a_succ (n - 3)
  rw [show n - 3 + 1 = n - 2 by omega, cv_3 (n - 2) (by omega) (by omega)] at d2
  have e2 : ((a (n - 2) : ℕ) : ℤ) = 10 * ((a (n - 3) : ℕ) : ℤ) + 1 := by exact_mod_cast d2
  linear_combination (1:ℤ) * e0 + (-1:ℤ) * e2

theorem rec_all_big_2 (n : ℕ) (hn : 18 ≤ n) (h : n % 4 = 2) :
    (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  have d0 := a_succ (n - 1)
  rw [show n - 1 + 1 = n by omega, cv_2 n (by omega) (by omega)] at d0
  have e0 : ((a n : ℕ) : ℤ) = 10 * ((a (n - 1) : ℕ) : ℤ) + 0 := by exact_mod_cast d0
  have d1 := a_succ (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega, cv_1 (n - 1) (by omega) (by omega)] at d1
  have e1 : ((a (n - 1) : ℕ) : ℤ) = 10 * ((a (n - 2) : ℕ) : ℤ) + 1 := by exact_mod_cast d1
  have d2 := a_succ (n - 3)
  rw [show n - 3 + 1 = n - 2 by omega, cv_0 (n - 2) (by omega) (by omega)] at d2
  have e2 : ((a (n - 2) : ℕ) : ℤ) = 10 * ((a (n - 3) : ℕ) : ℤ) + 0 := by exact_mod_cast d2
  linear_combination (1:ℤ) * e0 + (-1:ℤ) * e2

theorem rec_all_big_3 (n : ℕ) (hn : 18 ≤ n) (h : n % 4 = 3) :
    (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  have d0 := a_succ (n - 1)
  rw [show n - 1 + 1 = n by omega, cv_3 n (by omega) (by omega)] at d0
  have e0 : ((a n : ℕ) : ℤ) = 10 * ((a (n - 1) : ℕ) : ℤ) + 1 := by exact_mod_cast d0
  have d1 := a_succ (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega, cv_2 (n - 1) (by omega) (by omega)] at d1
  have e1 : ((a (n - 1) : ℕ) : ℤ) = 10 * ((a (n - 2) : ℕ) : ℤ) + 0 := by exact_mod_cast d1
  have d2 := a_succ (n - 3)
  rw [show n - 3 + 1 = n - 2 by omega, cv_1 (n - 2) (by omega) (by omega)] at d2
  have e2 : ((a (n - 2) : ℕ) : ℤ) = 10 * ((a (n - 3) : ℕ) : ℤ) + 1 := by exact_mod_cast d2
  linear_combination (1:ℤ) * e0 + (-1:ℤ) * e2

theorem rec_all_big (n : ℕ) (hn : 18 ≤ n) :
    (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  obtain h | h | h | h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  · exact rec_all_big_0 n hn h
  · exact rec_all_big_1 n hn h
  · exact rec_all_big_2 n hn h
  · exact rec_all_big_3 n hn h

theorem rec_all_Z : ∀ n : ℕ, 10 < n → (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  intro n hn
  by_cases h : 18 ≤ n
  · exact rec_all_big n h
  · interval_cases n <;> norm_num [va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10, va11, va12, va13, va14, va15, va16, va17]

theorem rec_all : ∀ n : ℕ, 10 < n → (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := rec_all_Z

theorem gf_main : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      1 - X ^ 2 + X ^ 3 + X ^ 4 - X ^ 10 := by
  have hL : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 0 - PowerSeries.C (R := ℤ) 10 * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1) - PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2 + PowerSeries.C (R := ℤ) 10 * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 3) := by
    simp only [map_ofNat]
    ring
  have hR : (1 - X ^ 2 + X ^ 3 + X ^ 4 - X ^ 10 : PowerSeries ℤ) =
      PowerSeries.C (R := ℤ) 1 * X ^ 0 - PowerSeries.C (R := ℤ) 1 * X ^ 2 + PowerSeries.C (R := ℤ) 1 * X ^ 3 + PowerSeries.C (R := ℤ) 1 * X ^ 4 - PowerSeries.C (R := ℤ) 1 * X ^ 10 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 11 with h | h
  · interval_cases n <;> norm_num [va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10, va11, va12, va13, va14, va15, va16, va17]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have hr := rec_all (m + 11) (by omega)
    have c0 : m + 11 ≠ 0 := by omega
    have c2 : m + 11 ≠ 2 := by omega
    have c3 : m + 11 ≠ 3 := by omega
    have c4 : m + 11 ≠ 4 := by omega
    have c10 : m + 11 ≠ 10 := by omega
    have d0 : 0 ≤ m + 11 := by omega
    have d1 : 1 ≤ m + 11 := by omega
    have d2 : 2 ≤ m + 11 := by omega
    have d3 : 3 ≤ m + 11 := by omega
    simp only [c0, c2, c3, c4, c10, d0, d1, d2, d3, ↓reduceIte, Nat.sub_zero,
      mul_zero, add_zero, sub_zero, zero_add, zero_sub, neg_zero]
    linarith [hr]

def cfaL : List ℤ := [9910999999, 9910999999, 9910999999, 9910999999]
def cfa (k : ℕ) : ℤ := cfaL.getD k 0
def cfbL : List ℤ := [-1000000000, -100000000, -1000000000, -100000000]
def cfb (k : ℕ) : ℤ := cfbL.getD k 0

theorem cvS_0 (n : ℕ) (hn : 15 ≤ n) (h : n % 4 = 0) :
    ((a (n + 1) : ℕ) : ℤ) = 10 * ((a n : ℕ) : ℤ) + 1 := by
  have hs := a_succ n
  rw [cv_1 (n + 1) (by omega) (by omega)] at hs
  exact_mod_cast hs

theorem cfS_0 (n : ℕ) (hn : 15 ≤ n) (h : n % 4 = 0)
    (ih : (9900000000:ℤ) * ((a n : ℕ) : ℤ) = 9910999999 * (10:ℤ) ^ n + (-1000000000)) :
    (9900000000:ℤ) * ((a (n + 1) : ℕ) : ℤ) = 9910999999 * (10:ℤ) ^ (n + 1) + (-100000000) := by
  have hs2 := cvS_0 n hn h
  linear_combination (9900000000:ℤ) * hs2 + (10:ℤ) * ih

theorem cvS_1 (n : ℕ) (hn : 15 ≤ n) (h : n % 4 = 1) :
    ((a (n + 1) : ℕ) : ℤ) = 10 * ((a n : ℕ) : ℤ) + 0 := by
  have hs := a_succ n
  rw [cv_2 (n + 1) (by omega) (by omega)] at hs
  exact_mod_cast hs

theorem cfS_1 (n : ℕ) (hn : 15 ≤ n) (h : n % 4 = 1)
    (ih : (9900000000:ℤ) * ((a n : ℕ) : ℤ) = 9910999999 * (10:ℤ) ^ n + (-100000000)) :
    (9900000000:ℤ) * ((a (n + 1) : ℕ) : ℤ) = 9910999999 * (10:ℤ) ^ (n + 1) + (-1000000000) := by
  have hs2 := cvS_1 n hn h
  linear_combination (9900000000:ℤ) * hs2 + (10:ℤ) * ih

theorem cvS_2 (n : ℕ) (hn : 15 ≤ n) (h : n % 4 = 2) :
    ((a (n + 1) : ℕ) : ℤ) = 10 * ((a n : ℕ) : ℤ) + 1 := by
  have hs := a_succ n
  rw [cv_3 (n + 1) (by omega) (by omega)] at hs
  exact_mod_cast hs

theorem cfS_2 (n : ℕ) (hn : 15 ≤ n) (h : n % 4 = 2)
    (ih : (9900000000:ℤ) * ((a n : ℕ) : ℤ) = 9910999999 * (10:ℤ) ^ n + (-1000000000)) :
    (9900000000:ℤ) * ((a (n + 1) : ℕ) : ℤ) = 9910999999 * (10:ℤ) ^ (n + 1) + (-100000000) := by
  have hs2 := cvS_2 n hn h
  linear_combination (9900000000:ℤ) * hs2 + (10:ℤ) * ih

theorem cvS_3 (n : ℕ) (hn : 15 ≤ n) (h : n % 4 = 3) :
    ((a (n + 1) : ℕ) : ℤ) = 10 * ((a n : ℕ) : ℤ) + 0 := by
  have hs := a_succ n
  rw [cv_0 (n + 1) (by omega) (by omega)] at hs
  exact_mod_cast hs

theorem cfS_3 (n : ℕ) (hn : 15 ≤ n) (h : n % 4 = 3)
    (ih : (9900000000:ℤ) * ((a n : ℕ) : ℤ) = 9910999999 * (10:ℤ) ^ n + (-100000000)) :
    (9900000000:ℤ) * ((a (n + 1) : ℕ) : ℤ) = 9910999999 * (10:ℤ) ^ (n + 1) + (-1000000000) := by
  have hs2 := cvS_3 n hn h
  linear_combination (9900000000:ℤ) * hs2 + (10:ℤ) * ih

theorem cfA (n : ℕ) (hn : 15 ≤ n) :
    (9900000000:ℤ) * ((a n : ℕ) : ℤ) = cfa (n % 4) * (10:ℤ) ^ n + cfb (n % 4) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [va15]
    decide +kernel
  | succ n hn ih =>
    obtain h | h | h | h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    · have ih2 : (9900000000:ℤ) * ((a n : ℕ) : ℤ) = 9910999999 * (10:ℤ) ^ n + (-1000000000) := by
        rw [h] at ih
        exact ih
      have e2 : (n + 1) % 4 = 1 := by
        clear ih ih2
        omega
      rw [e2]
      exact cfS_0 n hn h ih2
    · have ih2 : (9900000000:ℤ) * ((a n : ℕ) : ℤ) = 9910999999 * (10:ℤ) ^ n + (-100000000) := by
        rw [h] at ih
        exact ih
      have e2 : (n + 1) % 4 = 2 := by
        clear ih ih2
        omega
      rw [e2]
      exact cfS_1 n hn h ih2
    · have ih2 : (9900000000:ℤ) * ((a n : ℕ) : ℤ) = 9910999999 * (10:ℤ) ^ n + (-1000000000) := by
        rw [h] at ih
        exact ih
      have e2 : (n + 1) % 4 = 3 := by
        clear ih ih2
        omega
      rw [e2]
      exact cfS_2 n hn h ih2
    · have ih2 : (9900000000:ℤ) * ((a n : ℕ) : ℤ) = 9910999999 * (10:ℤ) ^ n + (-100000000) := by
        rw [h] at ih
        exact ih
      have e2 : (n + 1) % 4 = 0 := by
        clear ih ih2
        omega
      rw [e2]
      exact cfS_3 n hn h ih2

theorem fmb_10 (E : ℕ) : (10:ℚ) ^ E = (2:ℚ) ^ E * (5:ℚ) ^ E := by
  simp only [pow_mul, ← mul_pow]
  norm_num

theorem fmneg (m d : ℕ) : ((-1:ℚ)) ^ (4 * m + d) = (-1) ^ d := by
  rw [pow_add, pow_mul]
  norm_num

theorem form_all : ∀ n : ℕ, 7 < n → (a n : ℚ) = (-9 * (-1) ^ n + 9910999999 * 2 ^ (n - 7) * 5 ^ (n - 8) - 11) / 198 := by
  intro n hk
  rcases Nat.lt_or_ge n 16 with h | h
  · interval_cases n <;> first | omega | norm_num [va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10, va11, va12, va13, va14, va15]
  · have c := cfA n (by omega)
    have cq := congrArg (Int.cast : ℤ → ℚ) c
    obtain ⟨m, rfl | rfl | rfl | rfl⟩ : ∃ m, n = 4 * m + 16 ∨ n = 4 * m + 17 ∨ n = 4 * m + 18 ∨ n = 4 * m + 19 := ⟨(n - 16) / 4, by omega⟩
    · rw [show (4 * m + 16) % 4 = 0 by omega,
        show cfa 0 = 9910999999 from rfl,
        show cfb 0 = (-1000000000) from rfl] at cq
      rw [show 4 * m + 16 - 7 = 4 * m + 9 by omega, show 4 * m + 16 - 8 = 4 * m + 8 by omega]
      push_cast at cq ⊢
      simp only [fmb_10] at cq ⊢
      simp only [fmneg m] at cq ⊢
      linear_combination (1 / 9900000000 : ℚ) * cq
    · rw [show (4 * m + 17) % 4 = 1 by omega,
        show cfa 1 = 9910999999 from rfl,
        show cfb 1 = (-100000000) from rfl] at cq
      rw [show 4 * m + 17 - 7 = 4 * m + 10 by omega, show 4 * m + 17 - 8 = 4 * m + 9 by omega]
      push_cast at cq ⊢
      simp only [fmb_10] at cq ⊢
      simp only [fmneg m] at cq ⊢
      linear_combination (1 / 9900000000 : ℚ) * cq
    · rw [show (4 * m + 18) % 4 = 2 by omega,
        show cfa 2 = 9910999999 from rfl,
        show cfb 2 = (-1000000000) from rfl] at cq
      rw [show 4 * m + 18 - 7 = 4 * m + 11 by omega, show 4 * m + 18 - 8 = 4 * m + 10 by omega]
      push_cast at cq ⊢
      simp only [fmb_10] at cq ⊢
      simp only [fmneg m] at cq ⊢
      linear_combination (1 / 9900000000 : ℚ) * cq
    · rw [show (4 * m + 19) % 4 = 3 by omega,
        show cfa 3 = 9910999999 from rfl,
        show cfb 3 = (-100000000) from rfl] at cq
      rw [show 4 * m + 19 - 7 = 4 * m + 12 by omega, show 4 * m + 19 - 8 = 4 * m + 11 by omega]
      push_cast at cq ⊢
      simp only [fmb_10] at cq ⊢
      simp only [fmneg m] at cq ⊢
      linear_combination (1 / 9900000000 : ℚ) * cq

end CAF107M

theorem OMA.solution : type_of% @OMA.S_oeis_a267156_c2.main :=
  ⟨CAF107M.form_all, CAF107M.rec_all, CAF107M.gf_main⟩
