import OMAStatements.S_oeis_a267881_c2
import Mathlib

/-!
Rule 233 (elementary) from a single ON cell. For every stage n >= 5 the row is given exactly by
finite tables: both edges (frames i + n and n - i, period 1 in n), the two strips between them
(period 1 in i) and the centre |i| <= 0. The induction step is a finite check of the rule on
the tables; stages n <= 5 are checked against an exact table. Counting the cells of each part
gives 1 * (ON count) = A(n mod 1) * n + B(n mod 1), hence a closed form for the number of ON cells
(1 * a(n) = quadratic in n on each residue class), the recurrence and the g.f.
-/

namespace CAF233C

open OMA.S_oeis_a267881_c2
open PowerSeries

def rl (l c r : Bool) : Bool := Nat.testBit 233 (4 * l.toNat + 2 * c.toNat + r.toNat)

def st (n : ℕ) (i : ℤ) : Bool := row n i

theorem st_zero (i : ℤ) : st 0 i = decide (i = 0) := rfl

theorem st_succ (n : ℕ) (i : ℤ) : st (n + 1) i = rl (st n (i - 1)) (st n i) (st n (i + 1)) := rfl


theorem toNatEx (z : ℤ) (h : 0 ≤ z) : ∃ i : ℕ, z = (i : ℤ) :=
  ⟨z.toNat, (Int.toNat_of_nonneg h).symm⟩

/-! ### Exact stages `0 ≤ n ≤ 5` -/

def rowsD : List ℕ := [1, 0, 21, 119, 511, 2047]

def bgE (n : ℕ) : Bool := Nat.testBit 126 n

def Ed (n : ℕ) (i : ℤ) : Bool :=
  if -(n:ℤ) ≤ i ∧ i ≤ (n:ℤ) then Nat.testBit (rowsD.getD n 0) (i + (n:ℤ)).toNat else bgE n

theorem Ed_out (n : ℕ) (i : ℤ) (h : i < -(n:ℤ) ∨ (n:ℤ) < i) : Ed n i = bgE n := by
  unfold Ed
  rw [if_neg (show ¬ (-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)) by omega)]

theorem bgE_step : ∀ n : ℕ, n < 5 → rl (bgE n) (bgE n) (bgE n) = bgE (n + 1) := by
  decide +kernel

theorem Ed_check : ∀ n : ℕ, n < 5 → ∀ j : ℕ, j < 2 * n + 3 →
    rl (Ed n ((j:ℤ) - ((n:ℤ) + 1) - 1)) (Ed n ((j:ℤ) - ((n:ℤ) + 1))) (Ed n ((j:ℤ) - ((n:ℤ) + 1) + 1))
      = Ed (n + 1) ((j:ℤ) - ((n:ℤ) + 1)) := by
  decide +kernel

theorem Ed_zero (i : ℤ) : st 0 i = Ed 0 i := by
  by_cases h : i = 0
  · subst h
    rw [st_zero]
    decide +kernel
  · rw [st_zero, decide_eq_false h, Ed_out 0 i (by omega), show bgE 0 = false by decide +kernel]

theorem Ed_all : ∀ n : ℕ, n ≤ 5 → ∀ i : ℤ, st n i = Ed n i := by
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

/-! ### Tables for stages `n ≥ 5` (`k = n % 1`) -/

def bgv (k : ℕ) : Bool := Nat.testBit 1 k
def wlD : List ℕ := [7]
def wrD : List ℕ := [7]
def slD : List ℕ := [1]
def srD : List ℕ := [1]
def cnD : List ℕ := [1]

/-- left part in the frame `u = i + n`; the strip by the residue of `-i`. -/
def Lv (k : ℕ) (u : ℤ) : Bool :=
  if u < 0 then bgv k
  else if u ≤ 2 then Nat.testBit (wlD.getD k 0) u.toNat
  else Nat.testBit (slD.getD k 0) (((k:ℤ) - u) % 1).toNat

/-- right part in the frame `v = n - i`; the strip by the residue of `i`. -/
def Rv (k : ℕ) (v : ℤ) : Bool :=
  if v < 0 then bgv k
  else if v ≤ 2 then Nat.testBit (wrD.getD k 0) v.toNat
  else Nat.testBit (srD.getD k 0) (((k:ℤ) - v) % 1).toNat

def SL (k : ℕ) (r : ℤ) : Bool := Nat.testBit (slD.getD k 0) (r % 1).toNat
def SR (k : ℕ) (r : ℤ) : Bool := Nat.testBit (srD.getD k 0) (r % 1).toNat
def Cn (k : ℕ) (i : ℤ) : Bool := Nat.testBit (cnD.getD k 0) (i + 0).toNat

def Vv (n : ℕ) (i : ℤ) : Bool :=
  if i ≤ -1 then Lv (n % 1) (i + n) else if i ≤ 0 then Cn (n % 1) i else Rv (n % 1) (n - i)

def Nb (k : ℕ) (i : ℤ) : Bool :=
  if i ≤ -1 then SL k 1 else if i ≤ 0 then Cn k i else SR k 1

theorem Lv_neg (k : ℕ) (u : ℤ) (h : u < 0) : Lv k u = bgv k := by
  unfold Lv
  rw [if_pos h]

theorem Lv_S (k : ℕ) (u s : ℤ) (hu : 3 ≤ u) (hr : ((k:ℤ) - u) % 1 = s % 1) : Lv k u = SL k s := by
  unfold Lv SL
  rw [if_neg (show ¬ (u < 0) by omega), if_neg (show ¬ (u ≤ 2) by omega), hr]

theorem Rv_neg (k : ℕ) (v : ℤ) (h : v < 0) : Rv k v = bgv k := by
  unfold Rv
  rw [if_pos h]

theorem Rv_S (k : ℕ) (v s : ℤ) (hv : 3 ≤ v) (hr : ((k:ℤ) - v) % 1 = s % 1) : Rv k v = SR k s := by
  unfold Rv SR
  rw [if_neg (show ¬ (v < 0) by omega), if_neg (show ¬ (v ≤ 2) by omega), hr]

theorem bgstep : ∀ k : ℕ, k < 1 → rl (bgv k) (bgv k) (bgv k) = bgv ((k + 1) % 1) := by
  decide +kernel

theorem LstepF : ∀ k : ℕ, k < 1 → ∀ i : ℕ, i < 5 →
    rl (Lv k ((i:ℤ) - 2)) (Lv k ((i:ℤ) - 1)) (Lv k (i:ℤ)) = Lv ((k + 1) % 1) (i:ℤ) := by
  decide +kernel

theorem RstepF : ∀ k : ℕ, k < 1 → ∀ i : ℕ, i < 5 →
    rl (Rv k (i:ℤ)) (Rv k ((i:ℤ) - 1)) (Rv k ((i:ℤ) - 2)) = Rv ((k + 1) % 1) (i:ℤ) := by
  decide +kernel

theorem SLstepF : ∀ k : ℕ, k < 1 → ∀ r : ℕ, r < 1 →
    rl (SL k ((r:ℤ) + 2)) (SL k ((r:ℤ) + 1)) (SL k (r:ℤ)) = SL ((k + 1) % 1) ((r:ℤ) + 1) := by
  decide +kernel

theorem SRstepF : ∀ k : ℕ, k < 1 → ∀ r : ℕ, r < 1 →
    rl (SR k (r:ℤ)) (SR k ((r:ℤ) + 1)) (SR k ((r:ℤ) + 2)) = SR ((k + 1) % 1) ((r:ℤ) + 1) := by
  decide +kernel

theorem MLstepF : ∀ k : ℕ, k < 1 →
    rl (SL k 2) (SL k 1) (Cn k (-0)) = SL ((k + 1) % 1) 1 := by
  decide +kernel

theorem MRstepF : ∀ k : ℕ, k < 1 →
    rl (Cn k 0) (SR k 1) (SR k 2) = SR ((k + 1) % 1) 1 := by
  decide +kernel

theorem CstepF : ∀ k : ℕ, k < 1 → ∀ j : ℕ, j < 1 →
    rl (Nb k ((j:ℤ) - 0 - 1)) (Nb k ((j:ℤ) - 0)) (Nb k ((j:ℤ) - 0 + 1)) = Cn ((k + 1) % 1) ((j:ℤ) - 0) := by
  decide +kernel

theorem Lstep (k : ℕ) (hk : k < 1) (u : ℤ) :
    rl (Lv k (u - 2)) (Lv k (u - 1)) (Lv k u) = Lv ((k + 1) % 1) u := by
  by_cases h0 : u < 0
  · rw [Lv_neg k (u - 2) (by omega), Lv_neg k (u - 1) (by omega), Lv_neg k u h0,
      Lv_neg ((k + 1) % 1) u h0]
    exact bgstep k hk
  · by_cases h1 : u ≤ 4
    · obtain ⟨i, hi⟩ := toNatEx u (by omega)
      subst hi
      exact LstepF k hk i (by omega)
    · obtain ⟨r, hr⟩ := toNatEx (((k:ℤ) - u) % 1) (by omega)
      have hrQ : r < 1 := by omega
      rw [Lv_S k (u - 2) ((r:ℤ) + 2) (by omega) (by omega), Lv_S k (u - 1) ((r:ℤ) + 1) (by omega) (by omega),
        Lv_S k u (r:ℤ) (by omega) (by omega), Lv_S ((k + 1) % 1) u ((r:ℤ) + 1) (by omega) (by omega)]
      exact SLstepF k hk r hrQ

theorem Rstep (k : ℕ) (hk : k < 1) (v : ℤ) :
    rl (Rv k v) (Rv k (v - 1)) (Rv k (v - 2)) = Rv ((k + 1) % 1) v := by
  by_cases h0 : v < 0
  · rw [Rv_neg k (v - 2) (by omega), Rv_neg k (v - 1) (by omega), Rv_neg k v h0,
      Rv_neg ((k + 1) % 1) v h0]
    exact bgstep k hk
  · by_cases h1 : v ≤ 4
    · obtain ⟨i, hi⟩ := toNatEx v (by omega)
      subst hi
      exact RstepF k hk i (by omega)
    · obtain ⟨r, hr⟩ := toNatEx (((k:ℤ) - v) % 1) (by omega)
      have hrQ : r < 1 := by omega
      rw [Rv_S k v (r:ℤ) (by omega) (by omega), Rv_S k (v - 1) ((r:ℤ) + 1) (by omega) (by omega),
        Rv_S k (v - 2) ((r:ℤ) + 2) (by omega) (by omega), Rv_S ((k + 1) % 1) v ((r:ℤ) + 1) (by omega) (by omega)]
      exact SRstepF k hk r hrQ

def Inv (n : ℕ) : Prop := ∀ i : ℤ, st n i = Vv n i

theorem Vv_L (n : ℕ) (i : ℤ) (h : i ≤ -1) : Vv n i = Lv (n % 1) (i + n) := by
  unfold Vv
  rw [if_pos h]

theorem Vv_R (n : ℕ) (i : ℤ) (h : 1 ≤ i) : Vv n i = Rv (n % 1) (n - i) := by
  unfold Vv
  rw [if_neg (show ¬ (i ≤ -1) by omega), if_neg (show ¬ (i ≤ 0) by omega)]

theorem Vv_Nb (n : ℕ) (hn : 4 ≤ n) (i : ℤ) (h1 : -1 ≤ i) (h2 : i ≤ 1) : Vv n i = Nb (n % 1) i := by
  unfold Vv Nb
  by_cases ha : i ≤ -1
  · rw [if_pos ha, if_pos ha]
    exact Lv_S (n % 1) (i + n) 1 (by omega) (by omega)
  · rw [if_neg ha, if_neg ha]
    by_cases hb : i ≤ 0
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      exact Rv_S (n % 1) (n - i) 1 (by omega) (by omega)

theorem A0_check : ∀ j : ℕ, j < 11 → Ed 5 ((j:ℤ) - 5) = Vv 5 ((j:ℤ) - 5) := by
  decide +kernel

theorem InvN0 : Inv 5 := by
  intro i
  rw [Ed_all 5 le_rfl i]
  by_cases hb : -5 ≤ i ∧ i ≤ 5
  · obtain ⟨j, hj⟩ := toNatEx (i + 5) (by omega)
    have hi : i = (j:ℤ) - 5 := by omega
    subst hi
    exact A0_check j (by omega)
  · rw [Ed_out 5 i (by omega)]
    by_cases hl : i < 0
    · rw [Vv_L 5 i (by omega), Lv_neg (5 % 1) (i + ((5:ℕ):ℤ)) (by omega)]
      decide +kernel
    · rw [Vv_R 5 i (by omega), Rv_neg (5 % 1) (((5:ℕ):ℤ) - i) (by omega)]
      decide +kernel

theorem Inv_succ (n : ℕ) (hn : 5 ≤ n) (hI : Inv n) : Inv (n + 1) := by
  intro i
  rw [st_succ, hI (i - 1), hI i, hI (i + 1)]
  have hm : (n + 1) % 1 = (n % 1 + 1) % 1 := by omega
  by_cases h1 : i ≤ -2
  · rw [Vv_L n (i - 1) (by omega), Vv_L n i (by omega), Vv_L n (i + 1) (by omega), Vv_L (n + 1) i (by omega), hm]
    have e1 : i - 1 + (n:ℤ) = i + ((n + 1 : ℕ) : ℤ) - 2 := by push_cast; ring
    have e2 : i + (n:ℤ) = i + ((n + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    have e3 : i + 1 + (n:ℤ) = i + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e3]
    exact Lstep (n % 1) (Nat.mod_lt _ (by norm_num)) _
  · by_cases h2 : i = -1
    · subst h2
      rw [Vv_L n (-1 - 1) (by norm_num), Vv_L n (-1) (by norm_num), Vv_L (n + 1) (-1) (by norm_num), hm,
        Lv_S (n % 1) (-1 - 1 + (n:ℤ)) 2 (by omega) (by omega),
        Lv_S (n % 1) (-1 + (n:ℤ)) 1 (by omega) (by omega),
        Lv_S ((n % 1 + 1) % 1) (-1 + ((n + 1 : ℕ) : ℤ)) 1 (by omega) (by omega)]
      rw [show (-1:ℤ) + 1 = -0 by norm_num, show Vv n (-0) = Cn (n % 1) (-0) by
        unfold Vv; rw [if_neg (show ¬ ((-0:ℤ) ≤ -1) by norm_num), if_pos (show (-0:ℤ) ≤ 0 by norm_num)]]
      exact MLstepF (n % 1) (Nat.mod_lt _ (by norm_num))
    · by_cases h3 : i ≤ 0
      · rw [Vv_Nb n (by omega) (i - 1) (by omega) (by omega), Vv_Nb n (by omega) i (by omega) (by omega),
          Vv_Nb n (by omega) (i + 1) (by omega) (by omega)]
        rw [show Vv (n + 1) i = Cn ((n + 1) % 1) i by
          unfold Vv; rw [if_neg (show ¬ (i ≤ -1) by omega), if_pos h3], hm]
        obtain ⟨j, hj⟩ := toNatEx (i + 0) (by omega)
        have hi : i = (j:ℤ) - 0 := by omega
        subst hi
        exact CstepF (n % 1) (Nat.mod_lt _ (by norm_num)) j (by omega)
      · by_cases h4 : i = 1
        · subst h4
          rw [Vv_R n (1 + 1) (by norm_num), Vv_R n 1 (by norm_num), Vv_R (n + 1) 1 (by norm_num), hm,
            Rv_S (n % 1) ((n:ℤ) - (1 + 1)) 2 (by omega) (by omega),
            Rv_S (n % 1) ((n:ℤ) - 1) 1 (by omega) (by omega),
            Rv_S ((n % 1 + 1) % 1) (((n + 1 : ℕ) : ℤ) - 1) 1 (by omega) (by omega)]
          rw [show (1:ℤ) - 1 = 0 by norm_num, show Vv n 0 = Cn (n % 1) 0 by
            unfold Vv; rw [if_neg (show ¬ ((0:ℤ) ≤ -1) by norm_num), if_pos (show (0:ℤ) ≤ 0 by norm_num)]]
          exact MRstepF (n % 1) (Nat.mod_lt _ (by norm_num))
        · rw [Vv_R n (i - 1) (by omega), Vv_R n i (by omega), Vv_R n (i + 1) (by omega), Vv_R (n + 1) i (by omega), hm]
          have e1 : (n:ℤ) - (i - 1) = ((n + 1 : ℕ) : ℤ) - i := by push_cast; ring
          have e2 : (n:ℤ) - i = ((n + 1 : ℕ) : ℤ) - i - 1 := by push_cast; ring
          have e3 : (n:ℤ) - (i + 1) = ((n + 1 : ℕ) : ℤ) - i - 2 := by push_cast; ring
          rw [e1, e2, e3]
          exact Rstep (n % 1) (Nat.mod_lt _ (by norm_num)) _

theorem Inv_all (n : ℕ) (hn : 5 ≤ n) : Inv n := by
  induction n, hn using Nat.le_induction with
  | base => exact InvN0
  | succ n hn ih => exact Inv_succ n hn ih
/-! ### Counting ON cells of the row `-n .. n` -/

def Cs (f : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, f i

theorem Cs_succ (f : ℕ → ℕ) (m : ℕ) : Cs f (m + 1) = Cs f m + f m := by
  unfold Cs
  rw [Finset.sum_range_succ]

theorem Cs_congr (f g : ℕ → ℕ) (m : ℕ) (h : ∀ i, i < m → f i = g i) : Cs f m = Cs g m := by
  unfold Cs
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem Cs_add (f : ℕ → ℕ) (m : ℕ) :
    ∀ j, Cs f (m + j) = Cs f m + Cs (fun t => f (m + t)) j := by
  intro j
  induction j with
  | zero =>
    unfold Cs
    simp
  | succ j ih =>
    rw [← Nat.add_assoc, Cs_succ f (m + j), ih, Cs_succ (fun t => f (m + t)) j]
    ring

def fW (n j : ℕ) : ℕ := (st n ((j:ℤ) - (n:ℤ))).toNat

def tipA (k : ℕ) : ℕ := Cs (fun j => (Lv k (j:ℤ)).toNat) 3

def cenV (k : ℕ) : ℕ := Cs (fun t => (Cn k ((t:ℤ) - 0)).toNat) 1

def tipB (k : ℕ) : ℕ := Cs (fun t => (Rv k ((2:ℤ) - (t:ℤ))).toNat) 3

def WLL : List ℤ := [0]
def WL (k p : ℕ) : ℤ := WLL.getD (1 * k + p) 0
def WRL : List ℤ := [0]
def WR (k p : ℕ) : ℤ := WRL.getD (1 * k + p) 0
def SlL : List ℤ := [1]
def Sl (k : ℕ) : ℤ := SlL.getD k 0
def SrL : List ℤ := [1]
def Sr (k : ℕ) : ℤ := SrL.getD k 0
def LcL : List ℤ := [0]
def Lc (k : ℕ) : ℤ := LcL.getD k 0
def AmL : List ℤ := [2]
def Am (k : ℕ) : ℤ := AmL.getD k 0
def BmL : List ℤ := [1]
def Bm (k : ℕ) : ℤ := BmL.getD k 0

theorem stepA : ∀ k : ℕ, k < 1 → ∀ q : ℕ, q < 1 →
    WL k ((q + 1 - 1) % 1) = WL k q + Sl k - 1 * ((SL k (q:ℤ)).toNat : ℤ) := by
  decide +kernel

theorem stepB : ∀ k : ℕ, k < 1 → ∀ q : ℕ, q < 1 →
    WR k ((q + 1) % 1) = WR k q + Sr k - 1 * ((SR k (q:ℤ)).toNat : ℤ) := by
  decide +kernel

theorem baseA : ∀ k : ℕ, k < 1 → ∀ p : ℕ, p < 1 → ((k:ℤ) - 3) % 1 = (p:ℤ) →
    1 * ((tipA k : ℕ) : ℤ) + WL k p = Sl k * 3 + Lc k := by
  decide +kernel

theorem endM : ∀ k : ℕ, k < 1 → Am k = Sl k + Sr k := by
  decide +kernel

theorem endE : ∀ k : ℕ, k < 1 → ∀ r : ℕ, r < 1 → ((k:ℤ) - 2) % 1 = (r:ℤ) →
    Bm k = Lc k - Sl k * 0 - WL k 0 + 1 * ((cenV k : ℕ) : ℤ) + WR k 0 - WR k r
      - Sr k * 3 + 1 * ((tipB k : ℕ) : ℤ) := by
  decide +kernel

theorem dW (n : ℕ) (hn : 5 ≤ n) (j : ℕ) : fW n j = (Vv n ((j:ℤ) - (n:ℤ))).toNat := by
  unfold fW
  rw [Inv_all n hn]

theorem dW_A (n : ℕ) (hn : 5 ≤ n) (j : ℕ) (hj : j + 1 ≤ n) :
    fW n j = (Lv (n % 1) (j:ℤ)).toNat := by
  rw [dW n hn, Vv_L n ((j:ℤ) - (n:ℤ)) (by omega), sub_add_cancel]

theorem dW_C (n : ℕ) (hn : 5 ≤ n) (t : ℕ) (ht : t < 1) :
    fW n (n - 0 + t) = (Cn (n % 1) ((t:ℤ) - 0)).toNat := by
  rw [dW n hn, show ((n - 0 + t : ℕ) : ℤ) - (n:ℤ) = (t:ℤ) - 0 by omega]
  unfold Vv
  rw [if_neg (show ¬ ((t:ℤ) - 0 ≤ -1) by omega), if_pos (show (t:ℤ) - 0 ≤ 0 by omega)]

theorem dW_B (n : ℕ) (hn : 5 ≤ n) (j : ℕ) (h1 : n + 1 ≤ j) (h2 : j + 3 ≤ 2 * n) (p : ℕ) (hp : p < 1)
    (hph : ((j:ℤ) - ((n % 1 : ℕ) : ℤ)) % 1 = (p:ℤ)) : fW n j = (SR (n % 1) (p:ℤ)).toNat := by
  rw [dW n hn, Vv_R n ((j:ℤ) - (n:ℤ)) (by omega),
    Rv_S (n % 1) ((n:ℤ) - ((j:ℤ) - (n:ℤ))) (p:ℤ) (by omega) (by omega)]

theorem dW_T (n : ℕ) (hn : 5 ≤ n) (t : ℕ) (ht : t < 3) :
    fW n (2 * n - 2 + t) = (Rv (n % 1) ((2:ℤ) - (t:ℤ))).toNat := by
  rw [dW n hn, Vv_R n (((2 * n - 2 + t : ℕ) : ℤ) - (n:ℤ)) (by omega), show (n:ℤ) - (((2 * n - 2 + t : ℕ) : ℤ) - (n:ℤ)) = (2:ℤ) - (t:ℤ) by omega]

theorem midA (n : ℕ) (hn : 5 ≤ n) : ∀ m : ℕ, 3 ≤ m → m + 0 ≤ n → ∀ p : ℕ, p < 1 →
    (((n % 1 : ℕ) : ℤ) - (m:ℤ)) % 1 = (p:ℤ) →
    (1:ℤ) * ((Cs (fW n) m : ℕ) : ℤ) + WL (n % 1) p = Sl (n % 1) * (m:ℤ) + Lc (n % 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _ p hp hph
    have h1 : Cs (fW n) 3 = tipA (n % 1) := by
      unfold tipA
      apply Cs_congr
      intro i hi
      exact dW_A n hn i (by omega)
    rw [h1]
    have hb := baseA (n % 1) (Nat.mod_lt _ (by norm_num)) p hp (by omega)
    push_cast
    linear_combination hb
  | succ m hm ih =>
    intro hle p hp hph
    obtain ⟨q, hq⟩ := toNatEx ((((n % 1 : ℕ) : ℤ) - (m:ℤ)) % 1) (by omega)
    have hqQ : q < 1 := by omega
    have ih' := ih (by omega) q hqQ hq
    have hs := stepA (n % 1) (Nat.mod_lt _ (by norm_num)) q hqQ
    have hpq : p = (q + 1 - 1) % 1 := by omega
    subst hpq
    rw [Cs_succ, dW_A n hn m (by omega), Lv_S (n % 1) (m:ℤ) (q:ℤ) (by omega) (by omega)]
    push_cast at hs ih' ⊢
    linear_combination ih' + hs

theorem midB (n : ℕ) (hn : 5 ≤ n) (q0 : ℕ) (hq0 : q0 < 1)
    (hph0 : (((n + 1 : ℕ) : ℤ) - ((n % 1 : ℕ) : ℤ)) % 1 = (q0:ℤ)) :
    ∀ m : ℕ, n + 1 ≤ m → m + 2 ≤ 2 * n → ∀ p : ℕ, p < 1 →
    ((m:ℤ) - ((n % 1 : ℕ) : ℤ)) % 1 = (p:ℤ) →
    (1:ℤ) * ((Cs (fW n) m : ℕ) : ℤ) + WR (n % 1) p =
      (1:ℤ) * ((Cs (fW n) (n + 1) : ℕ) : ℤ) + WR (n % 1) q0
        + Sr (n % 1) * ((m:ℤ) - ((n + 1 : ℕ) : ℤ)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _ p hp hph
    have hpq : p = q0 := by omega
    subst hpq
    rw [sub_self, mul_zero, add_zero]
  | succ m hm ih =>
    intro hle p hp hph
    obtain ⟨q, hq⟩ := toNatEx (((m:ℤ) - ((n % 1 : ℕ) : ℤ)) % 1) (by omega)
    have hqQ : q < 1 := by omega
    have ih' := ih (by omega) q hqQ hq
    have hs := stepB (n % 1) (Nat.mod_lt _ (by norm_num)) q hqQ
    have hpq : p = (q + 1) % 1 := by omega
    subst hpq
    rw [Cs_succ, dW_B n hn m hm (by omega) q hqQ hq]
    push_cast at hs ih' ⊢
    linear_combination ih' + hs

theorem cntX (n : ℕ) (hn : 5 ≤ n) :
    (1:ℤ) * ((Cs (fW n) (2 * n + 1) : ℕ) : ℤ) = Am (n % 1) * (n:ℤ) + Bm (n % 1) := by
  have hk := Nat.mod_lt n (show 0 < 1 by norm_num)
  obtain ⟨p, hp⟩ := toNatEx ((((n % 1 : ℕ) : ℤ) - ((n - 0 : ℕ) : ℤ)) % 1) (by omega)
  obtain ⟨q, hq⟩ := toNatEx ((((n + 1 : ℕ) : ℤ) - ((n % 1 : ℕ) : ℤ)) % 1) (by omega)
  obtain ⟨r, hr⟩ := toNatEx ((((2 * n - 2 : ℕ) : ℤ) - ((n % 1 : ℕ) : ℤ)) % 1) (by omega)
  have hpQ : p < 1 := by omega
  have hqQ : q < 1 := by omega
  have hrQ : r < 1 := by omega
  have hA := midA n hn (n - 0) (by omega) (by omega) p hpQ hp
  have hB := midB n hn q hqQ hq (2 * n - 2) (by omega) (by omega) r hrQ hr
  have hc : Cs (fun t => fW n (n - 0 + t)) 1 = cenV (n % 1) := by
    unfold cenV
    apply Cs_congr
    intro t ht
    exact dW_C n hn t ht
  have hsC := Cs_add (fW n) (n - 0) 1
  rw [show n - 0 + 1 = n + 1 by omega, hc] at hsC
  have ht : Cs (fun t => fW n (2 * n - 2 + t)) 3 = tipB (n % 1) := by
    unfold tipB
    apply Cs_congr
    intro t ht
    exact dW_T n hn t ht
  have hsT := Cs_add (fW n) (2 * n - 2) 3
  rw [show 2 * n - 2 + 3 = 2 * n + 1 by omega, ht] at hsT
  have hp0 : p = 0 := by omega
  have hq0 : q = 0 := by omega
  subst hp0 hq0
  have hM := endM (n % 1) hk
  have hE := endE (n % 1) hk r hrQ (by omega)
  have hsC' := congrArg (fun z : ℕ => (z : ℤ)) hsC
  have hsT' := congrArg (fun z : ℕ => (z : ℤ)) hsT
  have e1 : ((n - 0 : ℕ) : ℤ) = (n:ℤ) - 0 := by omega
  have e2 : ((2 * n - 2 : ℕ) : ℤ) = 2 * (n:ℤ) - 2 := by omega
  have e3 : ((n + 1 : ℕ) : ℤ) = (n:ℤ) + 1 := by omega
  rw [e1] at hA
  rw [e2, e3] at hB
  push_cast at hsC' hsT' hA hB hM hE ⊢
  linear_combination (1:ℤ) * hsT' + hB + (1:ℤ) * hsC' + hA - hE - (n:ℤ) * hM

theorem refl_sum (t : ℕ) (g : ℤ → ℕ) :
    ∑ k ∈ Finset.range (2 * t + 1), g ((t:ℤ) - (k:ℤ)) = ∑ j ∈ Finset.range (2 * t + 1), g ((j:ℤ) - (t:ℤ)) := by
  refine Eq.trans ?_ (Finset.sum_range_reflect (fun j => g ((j:ℤ) - (t:ℤ))) (2 * t + 1))
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  show g ((t:ℤ) - (k:ℤ)) = g (((2 * t + 1 - 1 - k : ℕ) : ℤ) - (t:ℤ))
  congr 1
  omega

/-! ### The sequence -/

theorem c_E (n : ℕ) (hn : n ≤ 5) :
    Cs (fW n) (2 * n + 1) = Cs (fun j => (Ed n ((j:ℤ) - (n:ℤ))).toNat) (2 * n + 1) := by
  apply Cs_congr
  intro j _
  unfold fW
  rw [Ed_all n hn]

theorem a_eq (n : ℕ) : ((a n : ℕ) : ℤ) = ((Cs (fW n) (2 * n + 1) : ℕ) : ℤ) := by
  unfold OMA.S_oeis_a267881_c2.a
  congr 1
  unfold Cs fW st
  refine (refl_sum n (fun i => if OMA.S_oeis_a267881_c2.row n i then 1 else 0)).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  try beta_reduce
  cases OMA.S_oeis_a267881_c2.row n ((j:ℤ) - (n:ℤ)) <;> simp

theorem a_E (n : ℕ) (hn : n ≤ 5) :
    ((a n : ℕ) : ℤ) = ((Cs (fun j => (Ed n ((j:ℤ) - (n:ℤ))).toNat) (2 * n + 1) : ℕ) : ℤ) := by
  rw [a_eq, c_E n hn]

def q2L : List ℤ := [0]
def q2 (k : ℕ) : ℤ := q2L.getD k 0
def q1L : List ℤ := [2]
def q1 (k : ℕ) : ℤ := q1L.getD k 0
def q0L : List ℤ := [1]
def q0 (k : ℕ) : ℤ := q0L.getD k 0

theorem va0 : a 0 = 1 := by
  have h : ((a 0 : ℕ) : ℤ) = 1 := by
    rw [a_E 0 (by norm_num)]
    decide +kernel
  exact_mod_cast h

theorem va1 : a 1 = 0 := by
  have h : ((a 1 : ℕ) : ℤ) = 0 := by
    rw [a_E 1 (by norm_num)]
    decide +kernel
  exact_mod_cast h

theorem va2 : a 2 = 3 := by
  have h : ((a 2 : ℕ) : ℤ) = 3 := by
    rw [a_E 2 (by norm_num)]
    decide +kernel
  exact_mod_cast h

theorem va3 : a 3 = 6 := by
  have h : ((a 3 : ℕ) : ℤ) = 6 := by
    rw [a_E 3 (by norm_num)]
    decide +kernel
  exact_mod_cast h

theorem va4 : a 4 = 9 := by
  have h : ((a 4 : ℕ) : ℤ) = 9 := by
    rw [a_E 4 (by norm_num)]
    decide +kernel
  exact_mod_cast h

theorem va5 : a 5 = 11 := by
  have h : ((a 5 : ℕ) : ℤ) = 11 := by
    rw [a_E 5 (by norm_num)]
    decide +kernel
  exact_mod_cast h

theorem qpT : ∀ k : ℕ, k < 1 → q2 k = 0 ∧ q1 k = Am k ∧ q0 k = Bm k := by
  decide +kernel

theorem qpA (n : ℕ) (hn : 5 ≤ n) :
    (1:ℤ) * ((a n : ℕ) : ℤ) = q2 (n % 1) * (n:ℤ) ^ 2 + q1 (n % 1) * (n:ℤ) + q0 (n % 1) := by
  have hk := Nat.mod_lt n (show 0 < 1 by norm_num)
  have h := cntX n hn
  obtain ⟨t2, t1, t0⟩ := qpT (n % 1) hk
  rw [a_eq, t2, t1, t0]
  linear_combination h

theorem va6 : a 6 = 13 := by
  have h := qpA 6 (by norm_num)
  have h3 : (1:ℤ) * ((a 6 : ℕ) : ℤ) = 1 * 13 := by
    rw [h]
    decide +kernel
  have h4 : ((a 6 : ℕ) : ℤ) = 13 := by linarith
  exact_mod_cast h4

theorem rec_all_big_0 (n : ℕ) (hn : 7 ≤ n) (h : n % 1 = 0) :
    (a n : ℤ) = 2 * a (n - 1) - a (n - 2) := by
  have c0 := qpA n (by omega)
  rw [h, show q2 0 = 0 from rfl, show q1 0 = 2 from rfl, show q0 0 = 1 from rfl] at c0
  have c1 := qpA (n - 1) (by omega)
  rw [show (n - 1) % 1 = 0 by omega, show q2 0 = 0 from rfl, show q1 0 = 2 from rfl, show q0 0 = 1 from rfl,
    show ((n - 1 : ℕ) : ℤ) = (n:ℤ) - 1 by omega] at c1
  have c2 := qpA (n - 2) (by omega)
  rw [show (n - 2) % 1 = 0 by omega, show q2 0 = 0 from rfl, show q1 0 = 2 from rfl, show q0 0 = 1 from rfl,
    show ((n - 2 : ℕ) : ℤ) = (n:ℤ) - 2 by omega] at c2
  have key : (1:ℤ) * ((a n : ℤ) - (2 * a (n - 1) - a (n - 2))) = 0 := by
    linear_combination c0 - 2 * c1 + 1 * c2
  have k2 := (mul_eq_zero.mp key).resolve_left (by norm_num)
  linarith

theorem rec_all_big (n : ℕ) (hn : 7 ≤ n) :
    (a n : ℤ) = 2 * a (n - 1) - a (n - 2) := by
  exact rec_all_big_0 n hn (by omega)

theorem rec_all_Z : ∀ n : ℕ, 5 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2) := by
  intro n hn
  by_cases h : 7 ≤ n
  · exact rec_all_big n h
  · interval_cases n <;> norm_num [va0, va1, va2, va3, va4, va5, va6]

theorem rec_all : ∀ n : ℕ, 5 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2) := by
  intro n hn
  have h := rec_all_Z n hn
  exact_mod_cast h

theorem gf_main : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2) =
      1 - 2 * X + 4 * X ^ 2 - X ^ 5 := by
  have hL : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2) =
      PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 0 - PowerSeries.C (R := ℤ) 2 * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1) + PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2 := by
    simp only [map_ofNat]
    ring
  have hR : (1 - 2 * X + 4 * X ^ 2 - X ^ 5 : PowerSeries ℤ) =
      PowerSeries.C (R := ℤ) 1 * X ^ 0 - PowerSeries.C (R := ℤ) 2 * X ^ 1 + PowerSeries.C (R := ℤ) 4 * X ^ 2 - PowerSeries.C (R := ℤ) 1 * X ^ 5 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> norm_num [va0, va1, va2, va3, va4, va5, va6]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have hr := rec_all (m + 6) (by omega)
    have c0 : m + 6 ≠ 0 := by omega
    have c1 : m + 6 ≠ 1 := by omega
    have c2 : m + 6 ≠ 2 := by omega
    have c5 : m + 6 ≠ 5 := by omega
    have d0 : 0 ≤ m + 6 := by omega
    have d1 : 1 ≤ m + 6 := by omega
    have d2 : 2 ≤ m + 6 := by omega
    simp only [c0, c1, c2, c5, d0, d1, d2, ↓reduceIte, Nat.sub_zero,
      mul_zero, add_zero, sub_zero, zero_add, zero_sub, neg_zero]
    linarith [hr]

end CAF233C

theorem OMA.solution : type_of% @OMA.S_oeis_a267881_c2.main :=
  ⟨CAF233C.rec_all, CAF233C.gf_main⟩
