import OMAStatements.S_oeis_a270079_c2
import Mathlib

/-!
Rule 62 (2D outer totalistic, von Neumann) from one ON cell. Core: for every stage n >= 7 the whole plane is given by
finite tables on the octant 0 <= b <= a (proved by induction with a finite check of the rule); stages n <= 7 by an exact table.
Count: the square [-n, n]^2 folds (symmetries) to rows b of the octant; rows shift along the diagonal and each head row
grows by a constant, so count(n + 4) - count(n) is linear in n per residue; this gives a quadratic closed form per
residue of n mod 4, from which every claim follows (small n by evaluation).
-/

namespace CAC62c

open OMA.S_oeis_a270079_c2
open PowerSeries

/-- Local copy of the outer-totalistic von Neumann automaton in the `cell code t i j` form used by the count layer. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

def onCount (code t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    if cell code t ((i : ℤ) - t) ((j : ℤ) - t) then 1 else 0

def rl (c l rr d u : Bool) : Bool :=
  Nat.testBit 62 (c.toNat + 2 * (l.toNat + rr.toNat + d.toNat + u.toNat))

theorem rl_swap : ∀ c l rr d u : Bool, rl c l rr d u = rl c rr l d u := by decide +kernel

theorem rl_sw2 : ∀ c l rr d u : Bool, rl c l rr d u = rl c l rr u d := by decide +kernel

theorem rl_sw3 : ∀ c l rr d u : Bool, rl c l rr d u = rl c d u l rr := by decide +kernel

def st (n : ℕ) (x y : ℤ) : Bool := cell 62 n x y

theorem st_zero (x y : ℤ) : st 0 x y = decide (x = 0 ∧ y = 0) := rfl

theorem st_succ (n : ℕ) (x y : ℤ) :
    st (n + 1) x y = rl (st n x y) (st n (x - 1) y) (st n (x + 1) y) (st n x (y - 1))
      (st n x (y + 1)) := by
  simp only [st, cell, rl]
  congr 1
  ring


theorem toNatEx (z : ℤ) (h : 0 ≤ z) : ∃ i : ℕ, z = (i : ℤ) :=
  ⟨z.toNat, (Int.toNat_of_nonneg h).symm⟩

theorem symm_x (n : ℕ) : ∀ x y : ℤ, st n (-x) y = st n x y := by
  induction n with
  | zero =>
    intro x y
    rw [st_zero, st_zero]
    by_cases hx : x = 0
    · subst hx
      simp
    · have h1 : ¬ (-x = 0 ∧ y = 0) := by omega
      have h2 : ¬ (x = 0 ∧ y = 0) := by omega
      rw [decide_eq_false h1, decide_eq_false h2]
  | succ n ih =>
    intro x y
    rw [st_succ, st_succ]
    have h1 : -x - 1 = -(x + 1) := by ring
    have h2 : -x + 1 = -(x - 1) := by ring
    rw [h1, h2, ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y - 1), ih x (y + 1)]
    exact rl_swap _ _ _ _ _

/-! ### Exact stages `0 ≤ n ≤ 7` -/

def rowsD : List (List ℕ) := [[1], [2, 7, 2], [4, 14, 27, 14, 4], [8, 28, 54, 99, 54, 28, 8], [16, 56, 108, 238, 387, 238, 108, 56, 16], [32, 112, 216, 396, 886, 1619, 886, 396, 216, 112, 32], [64, 224, 432, 952, 1884, 3822, 6579, 3822, 1884, 952, 432, 224, 64], [128, 448, 864, 1584, 3416, 6828, 13654, 25123, 13654, 6828, 3416, 1584, 864, 448, 128]]

def bgE (n : ℕ) : Bool := Nat.testBit 0 n

def Ed (n : ℕ) (x y : ℤ) : Bool :=
  if 0 ≤ x + (n:ℤ) ∧ x ≤ (n:ℤ) ∧ 0 ≤ y + (n:ℤ) ∧ y ≤ (n:ℤ) then
    Nat.testBit ((rowsD.getD n []).getD (y + (n:ℤ)).toNat 0) (x + (n:ℤ)).toNat
  else bgE n

theorem Ed_out (n : ℕ) (x y : ℤ) (h : x < -(n:ℤ) ∨ (n:ℤ) < x ∨ y < -(n:ℤ) ∨ (n:ℤ) < y) :
    Ed n x y = bgE n := by
  unfold Ed
  split
  · exfalso
    omega
  · rfl

theorem bgE_step : ∀ n : ℕ, n < 7 → rl (bgE n) (bgE n) (bgE n) (bgE n) (bgE n) = bgE (n + 1) := by
  decide +kernel

theorem Ed_check : ∀ n : ℕ, n < 7 → ∀ i : ℕ, i < 2 * n + 3 → ∀ j : ℕ, j < 2 * n + 3 →
    rl (Ed n ((i:ℤ) - ((n:ℤ) + 1)) ((j:ℤ) - ((n:ℤ) + 1)))
       (Ed n ((i:ℤ) - ((n:ℤ) + 1) - 1) ((j:ℤ) - ((n:ℤ) + 1)))
       (Ed n ((i:ℤ) - ((n:ℤ) + 1) + 1) ((j:ℤ) - ((n:ℤ) + 1)))
       (Ed n ((i:ℤ) - ((n:ℤ) + 1)) ((j:ℤ) - ((n:ℤ) + 1) - 1))
       (Ed n ((i:ℤ) - ((n:ℤ) + 1)) ((j:ℤ) - ((n:ℤ) + 1) + 1))
      = Ed (n + 1) ((i:ℤ) - ((n:ℤ) + 1)) ((j:ℤ) - ((n:ℤ) + 1)) := by
  decide +kernel

theorem Ed_zero (x y : ℤ) : st 0 x y = Ed 0 x y := by
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [st_zero]
    decide +kernel
  · rw [st_zero, decide_eq_false h, Ed_out 0 x y (by omega), show bgE 0 = false by decide +kernel]

theorem Ed_all : ∀ n : ℕ, n ≤ 7 → ∀ x y : ℤ, st n x y = Ed n x y := by
  intro n
  induction n with
  | zero =>
    intro _ x y
    exact Ed_zero x y
  | succ n ih =>
    intro hn x y
    have ih' := ih (by omega)
    rw [st_succ, ih' x y, ih' (x - 1) y, ih' (x + 1) y, ih' x (y - 1), ih' x (y + 1)]
    by_cases hb : -((n:ℤ) + 1) ≤ x ∧ x ≤ (n:ℤ) + 1 ∧ -((n:ℤ) + 1) ≤ y ∧ y ≤ (n:ℤ) + 1
    · obtain ⟨i, hi⟩ := toNatEx (x + ((n:ℤ) + 1)) (by omega)
      obtain ⟨j, hj⟩ := toNatEx (y + ((n:ℤ) + 1)) (by omega)
      have hx : x = (i:ℤ) - ((n:ℤ) + 1) := by omega
      have hy : y = (j:ℤ) - ((n:ℤ) + 1) := by omega
      subst hx hy
      exact Ed_check n (by omega) i (by omega) j (by omega)
    · rw [Ed_out n x y (by omega), Ed_out n (x - 1) y (by omega), Ed_out n (x + 1) y (by omega),
        Ed_out n x (y - 1) (by omega), Ed_out n x (y + 1) (by omega),
        Ed_out (n + 1) x y (by omega)]
      exact bgE_step n (by omega)


theorem symm_y (n : ℕ) : ∀ x y : ℤ, st n x (-y) = st n x y := by
  induction n with
  | zero =>
    intro x y
    rw [st_zero, st_zero]
    by_cases hy : y = 0
    · subst hy
      simp
    · have h1 : ¬ (x = 0 ∧ -y = 0) := by omega
      have h2 : ¬ (x = 0 ∧ y = 0) := by omega
      rw [decide_eq_false h1, decide_eq_false h2]
  | succ n ih =>
    intro x y
    rw [st_succ, st_succ]
    have h1 : -y - 1 = -(y + 1) := by ring
    have h2 : -y + 1 = -(y - 1) := by ring
    rw [h1, h2, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y + 1), ih x (y - 1)]
    exact rl_sw2 _ _ _ _ _

theorem symm_s (n : ℕ) : ∀ x y : ℤ, st n y x = st n x y := by
  induction n with
  | zero =>
    intro x y
    rw [st_zero, st_zero]
    by_cases h : x = 0 ∧ y = 0
    · rw [decide_eq_true (show y = 0 ∧ x = 0 from ⟨h.2, h.1⟩), decide_eq_true h]
    · rw [decide_eq_false (show ¬ (y = 0 ∧ x = 0) from fun h' => h ⟨h'.2, h'.1⟩), decide_eq_false h]
  | succ n ih =>
    intro x y
    rw [st_succ, st_succ, ih x y, ih x (y - 1), ih x (y + 1), ih (x - 1) y, ih (x + 1) y]
    exact rl_sw3 _ _ _ _ _

/-! ### The full-plane invariant on the octant `0 ≤ b ≤ a`, coordinates `u = n - a - b`, `b`, `d = a - b` -/

def TABN : ℕ := 47454939302326905406580351291500334597400273233263166334298602371277076011815873773626948920676

def bgv (k : ℕ) : Bool := Nat.testBit 0 k

def cu (v : ℕ) : ℕ := if v ≤ 6 then v else 7 + (v - 7) % 2

def cb (v : ℕ) : ℕ := if v ≤ 0 then v else 1 + (v - 1) % 2

def cd (v : ℕ) : ℕ := if v ≤ 0 then v else 1 + (v - 1) % 2

def Kz (k : ℕ) (u : ℤ) (b d : ℕ) : Bool :=
  if u < 0 then bgv k else Nat.testBit TABN (((k * 9 + cu u.toNat) * 3 + cb b) * 3 + cd d)

def Ko (n a b : ℕ) : Bool := Kz (n % 4) ((n : ℤ) - (a : ℤ) - (b : ℤ)) b (a - b)

def Inv (n : ℕ) : Prop := ∀ a b : ℕ, b ≤ a → st n (a : ℤ) (b : ℤ) = Ko n a b

theorem cu_eq (v w : ℕ) (h : v = w ∨ (6 < v ∧ 6 < w ∧ v % 2 = w % 2)) : cu v = cu w := by
  unfold cu
  split_ifs <;> omega

theorem cb_eq (v w : ℕ) (h : v = w ∨ (0 < v ∧ 0 < w ∧ v % 2 = w % 2)) : cb v = cb w := by
  unfold cb
  split_ifs <;> omega

theorem cd_eq (v w : ℕ) (h : v = w ∨ (0 < v ∧ 0 < w ∧ v % 2 = w % 2)) : cd v = cd w := by
  unfold cd
  split_ifs <;> omega

theorem cuz (u u' : ℤ) (h : u = u' ∨ (6 < u ∧ 6 < u' ∧ u % 2 = u' % 2)) :
    (u < 0 ∧ u' < 0) ∨ (0 ≤ u ∧ 0 ≤ u' ∧ cu u.toNat = cu u'.toNat) := by
  rcases h with h | ⟨h1, h2, h3⟩
  · subst h
    by_cases hn : u < 0
    · exact Or.inl ⟨hn, hn⟩
    · exact Or.inr ⟨by omega, by omega, rfl⟩
  · refine Or.inr ⟨by omega, by omega, ?_⟩
    apply cu_eq
    right
    omega

theorem Kz_congr (k k' : ℕ) (u u' : ℤ) (b b' d d' : ℕ) (hk : k = k')
    (hu : (u < 0 ∧ u' < 0) ∨ (0 ≤ u ∧ 0 ≤ u' ∧ cu u.toNat = cu u'.toNat))
    (hb : cb b = cb b') (hd : cd d = cd d') : Kz k u b d = Kz k' u' b' d' := by
  subst hk
  unfold Kz
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [if_pos h1, if_pos h2]
  · rw [if_neg (show ¬ (u < 0) by omega), if_neg (show ¬ (u' < 0) by omega), h3, hb, hd]

theorem Kz_neg (k : ℕ) (u : ℤ) (b d : ℕ) (h : u < 0) : Kz k u b d = bgv k := by
  unfold Kz
  rw [if_pos h]

theorem bgchk : ∀ k : ℕ, k < 4 → rl (bgv k) (bgv k) (bgv k) (bgv k) (bgv k) = bgv ((k + 1) % 4) := by
  decide +kernel

def c1 (m b d : ℕ) : Bool :=
  if ((m / 4 + 2 * b + d + 3) % 4 = m % 4) ∧ ((8 < m / 4 ∨ 1 < b ∨ 1 < d ∨ 8 ≤ m / 4 + 2 * b + d)) ∧ (1 ≤ b) ∧ (1 ≤ d) then
    (rl (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1) (b) (d)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (b) (d - 1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (b) (d + 1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (b - 1) (d + 1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (b + 1) (d - 1)) ==
    Kz ((m % 4 + 1) % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (b) (d)) else true

theorem F1c : ∀ m : ℕ, m < 52 → ∀ b : ℕ, b < 6 → ∀ d : ℕ, d < 6 → c1 m b d = true := by
  decide +kernel

theorem F1 (m : ℕ) (hm : m < 52) (b : ℕ) (hb : b < 6) (d : ℕ) (hd : d < 6) (h1 : (m / 4 + 2 * b + d + 3) % 4 = m % 4) (h2 : (8 < m / 4 ∨ 1 < b ∨ 1 < d ∨ 8 ≤ m / 4 + 2 * b + d)) (h3 : 1 ≤ b) (h4 : 1 ≤ d) :
    rl (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1) (b) (d)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (b) (d - 1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (b) (d + 1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (b - 1) (d + 1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (b + 1) (d - 1)) =
    Kz ((m % 4 + 1) % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (b) (d) := by
  have h := F1c m hm b hb d hd
  unfold c1 at h
  rw [if_pos ⟨h1, h2, h3, h4⟩] at h
  exact beq_iff_eq.mp h

theorem cellF1 (n : ℕ) (hn : 7 ≤ n) (a b : ℕ) (hb : 1 ≤ b) (hd : b + 1 ≤ a) :
    rl (Ko n a b) (Ko n (a - 1) b) (Ko n (a + 1) b) (Ko n a (b - 1)) (Ko n a (b + 1)) = Ko (n + 1) a b := by
  by_cases hU : (n : ℤ) - (a : ℤ) - (b : ℤ) < -1
  · have q0 : Ko n a b = bgv (n % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    have q1 : Ko n (a - 1) b = bgv (n % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    have q2 : Ko n (a + 1) b = bgv (n % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    have q3 : Ko n a (b - 1) = bgv (n % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    have q4 : Ko n a (b + 1) = bgv (n % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    have qn : Ko (n + 1) a b = bgv ((n % 4 + 1) % 4) := by
      unfold Ko
      rw [show (n + 1) % 4 = (n % 4 + 1) % 4 by omega]
      exact Kz_neg _ _ _ _ (by omega)
    rw [q0, q1, q2, q3, q4, qn]
    exact bgchk (n % 4) (Nat.mod_lt _ (by norm_num))
  · obtain ⟨u1, hu1⟩ : ∃ u1 : ℕ, (u1 : ℤ) = (n : ℤ) - (a : ℤ) - (b : ℤ) + 1 := ⟨((n : ℤ) - (a : ℤ) - (b : ℤ) + 1).toNat, by omega⟩
    obtain ⟨w, j, hw, hw2, hw3⟩ : ∃ w j : ℕ, w < 13 ∧ w + 4 * j = u1 ∧ (j = 0 ∨ 8 < w) :=
      ⟨if u1 ≤ 8 then u1 else 8 + 1 + (u1 - 8 - 1) % 4, if u1 ≤ 8 then 0 else (u1 - 8 - 1) / 4,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
    obtain ⟨br, jb, hbr, hbr2, hbr3⟩ : ∃ br jb : ℕ, br < 6 ∧ br + 4 * jb = b ∧ (jb = 0 ∨ 1 < br) :=
      ⟨if b ≤ 1 then b else 1 + 1 + (b - 1 - 1) % 4, if b ≤ 1 then 0 else (b - 1 - 1) / 4,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
    obtain ⟨dr, jd, hdr, hdr2, hdr3⟩ : ∃ dr jd : ℕ, dr < 6 ∧ dr + 4 * jd = (a - b) ∧ (jd = 0 ∨ 1 < dr) :=
      ⟨if (a - b) ≤ 1 then (a - b) else 1 + 1 + ((a - b) - 1 - 1) % 4, if (a - b) ≤ 1 then 0 else ((a - b) - 1 - 1) / 4,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
    have em1 : (n % 4 + 4 * w) % 4 = n % 4 := by omega
    have em2 : (n % 4 + 4 * w) / 4 = w := by omega
    have h := F1 (n % 4 + 4 * w) (by omega) br hbr dr hdr (by rw [em2, em1]; omega) (by rw [em2]; omega) (by omega) (by omega)
    rw [em1, em2] at h
    have q0 : Ko n a b = Kz (n % 4) (((w : ℕ) : ℤ) - 1) (br) (dr) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    have q1 : Ko n (a - 1) b = Kz (n % 4) (((w : ℕ) : ℤ) - 1 + 1) (br) (dr - 1) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    have q2 : Ko n (a + 1) b = Kz (n % 4) (((w : ℕ) : ℤ) - 1 - 1) (br) (dr + 1) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    have q3 : Ko n a (b - 1) = Kz (n % 4) (((w : ℕ) : ℤ) - 1 + 1) (br - 1) (dr + 1) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    have q4 : Ko n a (b + 1) = Kz (n % 4) (((w : ℕ) : ℤ) - 1 - 1) (br + 1) (dr - 1) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    have qn : Ko (n + 1) a b = Kz ((n % 4 + 1) % 4) (((w : ℕ) : ℤ) - 1 + 1) (br) (dr) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    rw [q0, q1, q2, q3, q4, qn]
    exact h

def c2 (m d : ℕ) : Bool :=
  if ((m / 4 + d + 3) % 4 = m % 4) ∧ ((8 < m / 4 ∨ 1 < d ∨ 8 ≤ m / 4 + d)) ∧ (1 ≤ d) then
    (rl (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1) (0) (d)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (0) (d - 1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (0) (d + 1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (1) (d - 1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (1) (d - 1)) ==
    Kz ((m % 4 + 1) % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (0) (d)) else true

theorem F2c : ∀ m : ℕ, m < 52 → ∀ d : ℕ, d < 6 → c2 m d = true := by
  decide +kernel

theorem F2 (m : ℕ) (hm : m < 52) (d : ℕ) (hd : d < 6) (h1 : (m / 4 + d + 3) % 4 = m % 4) (h2 : (8 < m / 4 ∨ 1 < d ∨ 8 ≤ m / 4 + d)) (h3 : 1 ≤ d) :
    rl (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1) (0) (d)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (0) (d - 1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (0) (d + 1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (1) (d - 1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (1) (d - 1)) =
    Kz ((m % 4 + 1) % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (0) (d) := by
  have h := F2c m hm d hd
  unfold c2 at h
  rw [if_pos ⟨h1, h2, h3⟩] at h
  exact beq_iff_eq.mp h

theorem cellF2 (n : ℕ) (hn : 7 ≤ n) (a : ℕ) (ha : 1 ≤ a) :
    rl (Ko n a 0) (Ko n (a - 1) 0) (Ko n (a + 1) 0) (Ko n a 1) (Ko n a 1) = Ko (n + 1) a 0 := by
  by_cases hU : (n : ℤ) - (a : ℤ) < -1
  · have q0 : Ko n a 0 = bgv (n % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    have q1 : Ko n (a - 1) 0 = bgv (n % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    have q2 : Ko n (a + 1) 0 = bgv (n % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    have q3 : Ko n a 1 = bgv (n % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    have qn : Ko (n + 1) a 0 = bgv ((n % 4 + 1) % 4) := by
      unfold Ko
      rw [show (n + 1) % 4 = (n % 4 + 1) % 4 by omega]
      exact Kz_neg _ _ _ _ (by omega)
    rw [q0, q1, q2, q3, qn]
    exact bgchk (n % 4) (Nat.mod_lt _ (by norm_num))
  · obtain ⟨u1, hu1⟩ : ∃ u1 : ℕ, (u1 : ℤ) = (n : ℤ) - (a : ℤ) + 1 := ⟨((n : ℤ) - (a : ℤ) + 1).toNat, by omega⟩
    obtain ⟨w, j, hw, hw2, hw3⟩ : ∃ w j : ℕ, w < 13 ∧ w + 4 * j = u1 ∧ (j = 0 ∨ 8 < w) :=
      ⟨if u1 ≤ 8 then u1 else 8 + 1 + (u1 - 8 - 1) % 4, if u1 ≤ 8 then 0 else (u1 - 8 - 1) / 4,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
    obtain ⟨dr, jd, hdr, hdr2, hdr3⟩ : ∃ dr jd : ℕ, dr < 6 ∧ dr + 4 * jd = (a) ∧ (jd = 0 ∨ 1 < dr) :=
      ⟨if (a) ≤ 1 then (a) else 1 + 1 + ((a) - 1 - 1) % 4, if (a) ≤ 1 then 0 else ((a) - 1 - 1) / 4,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
    have em1 : (n % 4 + 4 * w) % 4 = n % 4 := by omega
    have em2 : (n % 4 + 4 * w) / 4 = w := by omega
    have h := F2 (n % 4 + 4 * w) (by omega) dr hdr (by rw [em2, em1]; omega) (by rw [em2]; omega) (by omega)
    rw [em1, em2] at h
    have q0 : Ko n a 0 = Kz (n % 4) (((w : ℕ) : ℤ) - 1) (0) (dr) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    have q1 : Ko n (a - 1) 0 = Kz (n % 4) (((w : ℕ) : ℤ) - 1 + 1) (0) (dr - 1) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    have q2 : Ko n (a + 1) 0 = Kz (n % 4) (((w : ℕ) : ℤ) - 1 - 1) (0) (dr + 1) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    have q3 : Ko n a 1 = Kz (n % 4) (((w : ℕ) : ℤ) - 1 - 1) (1) (dr - 1) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    have qn : Ko (n + 1) a 0 = Kz ((n % 4 + 1) % 4) (((w : ℕ) : ℤ) - 1 + 1) (0) (dr) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    rw [q0, q1, q2, q3, qn]
    exact h

def c3 (m b : ℕ) : Bool :=
  if ((m / 4 + 2 * b + 3) % 4 = m % 4) ∧ ((8 < m / 4 ∨ 1 < b ∨ 8 ≤ m / 4 + 2 * b)) ∧ (1 ≤ b) then
    (rl (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1) (b) (0)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (b - 1) (1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (b) (1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (b - 1) (1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (b) (1)) ==
    Kz ((m % 4 + 1) % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (b) (0)) else true

theorem F3c : ∀ m : ℕ, m < 52 → ∀ b : ℕ, b < 6 → c3 m b = true := by
  decide +kernel

theorem F3 (m : ℕ) (hm : m < 52) (b : ℕ) (hb : b < 6) (h1 : (m / 4 + 2 * b + 3) % 4 = m % 4) (h2 : (8 < m / 4 ∨ 1 < b ∨ 8 ≤ m / 4 + 2 * b)) (h3 : 1 ≤ b) :
    rl (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1) (b) (0)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (b - 1) (1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (b) (1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (b - 1) (1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (b) (1)) =
    Kz ((m % 4 + 1) % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (b) (0) := by
  have h := F3c m hm b hb
  unfold c3 at h
  rw [if_pos ⟨h1, h2, h3⟩] at h
  exact beq_iff_eq.mp h

theorem cellF3 (n : ℕ) (hn : 7 ≤ n) (b : ℕ) (hb : 1 ≤ b) :
    rl (Ko n b b) (Ko n b (b - 1)) (Ko n (b + 1) b) (Ko n b (b - 1)) (Ko n (b + 1) b) = Ko (n + 1) b b := by
  by_cases hU : (n : ℤ) - (b : ℤ) - (b : ℤ) < -1
  · have q0 : Ko n b b = bgv (n % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    have q1 : Ko n b (b - 1) = bgv (n % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    have q2 : Ko n (b + 1) b = bgv (n % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    have qn : Ko (n + 1) b b = bgv ((n % 4 + 1) % 4) := by
      unfold Ko
      rw [show (n + 1) % 4 = (n % 4 + 1) % 4 by omega]
      exact Kz_neg _ _ _ _ (by omega)
    rw [q0, q1, q2, qn]
    exact bgchk (n % 4) (Nat.mod_lt _ (by norm_num))
  · obtain ⟨u1, hu1⟩ : ∃ u1 : ℕ, (u1 : ℤ) = (n : ℤ) - (b : ℤ) - (b : ℤ) + 1 := ⟨((n : ℤ) - (b : ℤ) - (b : ℤ) + 1).toNat, by omega⟩
    obtain ⟨w, j, hw, hw2, hw3⟩ : ∃ w j : ℕ, w < 13 ∧ w + 4 * j = u1 ∧ (j = 0 ∨ 8 < w) :=
      ⟨if u1 ≤ 8 then u1 else 8 + 1 + (u1 - 8 - 1) % 4, if u1 ≤ 8 then 0 else (u1 - 8 - 1) / 4,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
    obtain ⟨br, jb, hbr, hbr2, hbr3⟩ : ∃ br jb : ℕ, br < 6 ∧ br + 4 * jb = b ∧ (jb = 0 ∨ 1 < br) :=
      ⟨if b ≤ 1 then b else 1 + 1 + (b - 1 - 1) % 4, if b ≤ 1 then 0 else (b - 1 - 1) / 4,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
    have em1 : (n % 4 + 4 * w) % 4 = n % 4 := by omega
    have em2 : (n % 4 + 4 * w) / 4 = w := by omega
    have h := F3 (n % 4 + 4 * w) (by omega) br hbr (by rw [em2, em1]; omega) (by rw [em2]; omega) (by omega)
    rw [em1, em2] at h
    have q0 : Ko n b b = Kz (n % 4) (((w : ℕ) : ℤ) - 1) (br) (0) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    have q1 : Ko n b (b - 1) = Kz (n % 4) (((w : ℕ) : ℤ) - 1 + 1) (br - 1) (1) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    have q2 : Ko n (b + 1) b = Kz (n % 4) (((w : ℕ) : ℤ) - 1 - 1) (br) (1) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    have qn : Ko (n + 1) b b = Kz ((n % 4 + 1) % 4) (((w : ℕ) : ℤ) - 1 + 1) (br) (0) := by
      unfold Ko
      exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
    rw [q0, q1, q2, qn]
    exact h

def c4 (m : ℕ) : Bool :=
  if ((m / 4 + 3) % 4 = m % 4) ∧ ((8 < m / 4 ∨ 8 ≤ m / 4)) then
    (rl (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1) (0) (0)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (0) (1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (0) (1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (0) (1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (0) (1)) ==
    Kz ((m % 4 + 1) % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (0) (0)) else true

theorem F4c : ∀ m : ℕ, m < 52 → c4 m = true := by
  decide +kernel

theorem F4 (m : ℕ) (hm : m < 52) (h1 : (m / 4 + 3) % 4 = m % 4) (h2 : (8 < m / 4 ∨ 8 ≤ m / 4)) :
    rl (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1) (0) (0)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (0) (1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (0) (1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (0) (1)) (Kz (m % 4) (((m / 4 : ℕ) : ℤ) - 1 - 1) (0) (1)) =
    Kz ((m % 4 + 1) % 4) (((m / 4 : ℕ) : ℤ) - 1 + 1) (0) (0) := by
  have h := F4c m hm
  unfold c4 at h
  rw [if_pos ⟨h1, h2⟩] at h
  exact beq_iff_eq.mp h

theorem cellF4 (n : ℕ) (hn : 7 ≤ n)  :
    rl (Ko n 0 0) (Ko n 1 0) (Ko n 1 0) (Ko n 1 0) (Ko n 1 0) = Ko (n + 1) 0 0 := by
  obtain ⟨u1, hu1⟩ : ∃ u1 : ℕ, (u1 : ℤ) = (n : ℤ) + 1 := ⟨((n : ℤ) + 1).toNat, by omega⟩
  obtain ⟨w, j, hw, hw2, hw3⟩ : ∃ w j : ℕ, w < 13 ∧ w + 4 * j = u1 ∧ (j = 0 ∨ 8 < w) :=
    ⟨if u1 ≤ 8 then u1 else 8 + 1 + (u1 - 8 - 1) % 4, if u1 ≤ 8 then 0 else (u1 - 8 - 1) / 4,
      by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
  have em1 : (n % 4 + 4 * w) % 4 = n % 4 := by omega
  have em2 : (n % 4 + 4 * w) / 4 = w := by omega
  have h := F4 (n % 4 + 4 * w) (by omega) (by rw [em2, em1]; omega) (by rw [em2]; omega)
  rw [em1, em2] at h
  have q0 : Ko n 0 0 = Kz (n % 4) (((w : ℕ) : ℤ) - 1) (0) (0) := by
    unfold Ko
    exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
  have q1 : Ko n 1 0 = Kz (n % 4) (((w : ℕ) : ℤ) - 1 - 1) (0) (1) := by
    unfold Ko
    exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
  have qn : Ko (n + 1) 0 0 = Kz ((n % 4 + 1) % 4) (((w : ℕ) : ℤ) - 1 + 1) (0) (0) := by
    unfold Ko
    exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (by omega)) (cb_eq _ _ (by omega)) (cd_eq _ _ (by omega))
  rw [q0, q1, qn]
  exact h

theorem stepF1 (n : ℕ) (hn : 7 ≤ n) (hI : Inv n) (a b : ℕ) (hb : 1 ≤ b) (hd : b + 1 ≤ a) :
    st (n + 1) (a : ℤ) (b : ℤ) = Ko (n + 1) a b := by
  rw [st_succ]
  have e1 : (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) := by omega
  have e2 : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by omega
  have e3 : (b : ℤ) - 1 = ((b - 1 : ℕ) : ℤ) := by omega
  have e4 : (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) := by omega
  rw [e1, e2, e3, e4, hI a b (by omega), hI (a - 1) b (by omega), hI (a + 1) b (by omega),
    hI a (b - 1) (by omega), hI a (b + 1) (by omega)]
  exact cellF1 n hn a b hb hd

theorem stepF2 (n : ℕ) (hn : 7 ≤ n) (hI : Inv n) (a : ℕ) (ha : 1 ≤ a) :
    st (n + 1) (a : ℤ) ((0 : ℕ) : ℤ) = Ko (n + 1) a 0 := by
  rw [st_succ]
  have e1 : (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) := by omega
  have e2 : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by omega
  have e3 : ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
  have e4 : ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
  rw [e1, e2, e3, e4, symm_y n (a : ℤ) ((1 : ℕ) : ℤ), hI a 0 (by omega), hI (a - 1) 0 (by omega),
    hI (a + 1) 0 (by omega), hI a 1 (by omega)]
  exact cellF2 n hn a ha

theorem stepF3 (n : ℕ) (hn : 7 ≤ n) (hI : Inv n) (b : ℕ) (hb : 1 ≤ b) :
    st (n + 1) (b : ℤ) (b : ℤ) = Ko (n + 1) b b := by
  rw [st_succ]
  have e1 : (b : ℤ) - 1 = ((b - 1 : ℕ) : ℤ) := by omega
  have e2 : (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) := by omega
  rw [e1, e2, symm_s n (b : ℤ) ((b - 1 : ℕ) : ℤ), symm_s n ((b + 1 : ℕ) : ℤ) (b : ℤ), hI b b le_rfl,
    hI b (b - 1) (by omega), hI (b + 1) b (by omega)]
  exact cellF3 n hn b hb

theorem stepF4 (n : ℕ) (hn : 7 ≤ n) (hI : Inv n) :
    st (n + 1) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = Ko (n + 1) 0 0 := by
  rw [st_succ]
  have e3 : ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
  have e4 : ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
  rw [e3, e4, symm_x n ((1 : ℕ) : ℤ) ((0 : ℕ) : ℤ), symm_y n ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ),
    symm_s n ((1 : ℕ) : ℤ) ((0 : ℕ) : ℤ), hI 0 0 le_rfl, hI 1 0 (by omega)]
  exact cellF4 n hn

theorem base_chk : ∀ a : ℕ, a < 8 → ∀ b : ℕ, b < 8 → b ≤ a → Ed 7 (a : ℤ) (b : ℤ) = Ko 7 a b := by
  decide +kernel

theorem InvN0 : Inv 7 := by
  intro a b hab
  rw [Ed_all 7 le_rfl]
  by_cases ha : a ≤ 7
  · exact base_chk a (by omega) b (by omega) hab
  · rw [Ed_out 7 (a : ℤ) (b : ℤ) (Or.inr (Or.inl (by omega)))]
    have hk : Ko 7 a b = bgv (7 % 4) := by
      unfold Ko
      exact Kz_neg _ _ _ _ (by omega)
    rw [hk]
    decide +kernel

theorem Inv_succ (n : ℕ) (hn : 7 ≤ n) (hI : Inv n) : Inv (n + 1) := by
  intro a b hab
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      exact stepF4 n hn hI
    · exact stepF2 n hn hI a ha
  · rcases Nat.lt_or_ge b a with hd | hd
    · exact stepF1 n hn hI a b hb hd
    · have hab' : a = b := by omega
      subst hab'
      exact stepF3 n hn hI _ (by omega)

theorem Inv_all (n : ℕ) (hn : 7 ≤ n) : Inv n := by
  induction n, hn using Nat.le_induction with
  | base => exact InvN0
  | succ n hn ih => exact Inv_succ n hn ih

theorem st_oct (n : ℕ) (hn : 7 ≤ n) (a b : ℕ) (hab : b ≤ a) : st n (a : ℤ) (b : ℤ) = Ko n a b :=
  Inv_all n hn a b hab

/-! ### ON cells in the square `[-n, n]²`: fold to the octant, rows `b`, shift relations -/

theorem dbz (p q : Bool) (h : p = q) : ((p.toNat : ℕ) : ℤ) = ((q.toNat : ℕ) : ℤ) := by
  rw [h]

def bgz (k : ℕ) : ℤ := (((bgv k).toNat : ℕ) : ℤ)

def wt (b : ℕ) : ℤ := if b = 0 then 1 else 2

theorem wt0 : wt 0 = 1 := by
  unfold wt
  rw [if_pos rfl]

theorem wtS (i : ℕ) : wt (i + 1) = 2 := by
  unfold wt
  rw [if_neg (by omega)]

theorem fold1 (f : ℤ → ℤ) (hf : ∀ x, f (-x) = f x) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), f ((i : ℤ) - (n : ℤ)) = ∑ a ∈ Finset.range (n + 1), wt a * f (a : ℤ) := by
  rw [show 2 * n + 1 = n + (n + 1) by ring, Finset.sum_range_add (fun i => f ((i : ℤ) - (n : ℤ))) n (n + 1)]
  have h1 : ∑ i ∈ Finset.range n, f ((i : ℤ) - (n : ℤ)) = ∑ i ∈ Finset.range n, f (((i + 1 : ℕ) : ℤ)) := by
    rw [← Finset.sum_range_reflect (fun i => f ((i : ℤ) - (n : ℤ))) n]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    try beta_reduce
    rw [show ((n - 1 - i : ℕ) : ℤ) - (n : ℤ) = -(((i + 1 : ℕ) : ℤ)) by omega, hf]
  have h2 : ∑ i ∈ Finset.range (n + 1), f (((n + i : ℕ) : ℤ) - (n : ℤ)) = ∑ i ∈ Finset.range (n + 1), f (i : ℤ) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show ((n + i : ℕ) : ℤ) - (n : ℤ) = (i : ℤ) by omega]
  rw [h1, h2, Finset.sum_range_succ' (fun i => f (i : ℤ)) n, Finset.sum_range_succ' (fun a => wt a * f (a : ℤ)) n]
  simp only [wtS, wt0]
  rw [← Finset.mul_sum]
  ring

theorem fold2 (F : ℤ → ℤ → ℤ) (hx : ∀ x y, F (-x) y = F x y) (hy : ∀ x y, F x (-y) = F x y) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1), F ((i : ℤ) - (n : ℤ)) ((j : ℤ) - (n : ℤ)) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), wt a * wt b * F (a : ℤ) (b : ℤ) := by
  have h1 : ∀ x : ℤ, ∑ j ∈ Finset.range (2 * n + 1), F x ((j : ℤ) - (n : ℤ)) =
      ∑ b ∈ Finset.range (n + 1), wt b * F x (b : ℤ) := fun x => fold1 (F x) (fun y => hy x y) n
  simp only [h1]
  rw [fold1 (fun x => ∑ b ∈ Finset.range (n + 1), wt b * F x (b : ℤ)) (fun x => by simp only [hx]) n]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem quad (H : ℕ → ℕ → ℤ) (hs : ∀ a b, H a b = H b a) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), H a b =
      ∑ b ∈ Finset.range (n + 1), (H b b + 2 * ∑ d ∈ Finset.range (n - b), H (b + 1 + d) b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ∀ a : ℕ, ∑ b ∈ Finset.range (n + 1 + 1), H a b = ∑ b ∈ Finset.range (n + 1), H a b + H a (n + 1) :=
      fun a => Finset.sum_range_succ (H a) (n + 1)
    have e2 : ∑ a ∈ Finset.range (n + 1), H a (n + 1) = ∑ b ∈ Finset.range (n + 1), H (n + 1) b :=
      Finset.sum_congr rfl (fun a _ => hs a (n + 1))
    have e3 : ∀ b ∈ Finset.range (n + 1), (H b b + 2 * ∑ d ∈ Finset.range (n + 1 - b), H (b + 1 + d) b) =
        (H b b + 2 * ∑ d ∈ Finset.range (n - b), H (b + 1 + d) b) + 2 * H (n + 1) b := by
      intro b hb
      rw [Finset.mem_range] at hb
      rw [show n + 1 - b = (n - b) + 1 by omega, Finset.sum_range_succ, show b + 1 + (n - b) = n + 1 by omega]
      ring
    rw [Finset.sum_range_succ (fun a => ∑ b ∈ Finset.range (n + 1 + 1), H a b) (n + 1)]
    simp only [e1]
    rw [Finset.sum_add_distrib (f := fun a => ∑ b ∈ Finset.range (n + 1), H a b) (g := fun a => H a (n + 1)), ih, e2,
      Finset.sum_range_succ (fun b => H b b + 2 * ∑ d ∈ Finset.range (n + 1 - b), H (b + 1 + d) b) (n + 1),
      Finset.sum_congr rfl e3,
      Finset.sum_add_distrib (f := fun b => H b b + 2 * ∑ d ∈ Finset.range (n - b), H (b + 1 + d) b)
        (g := fun b => 2 * H (n + 1) b), ← Finset.mul_sum, Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero,
      add_zero]
    ring

def gz (n a b : ℕ) : ℤ := (((Ko n a b).toNat : ℕ) : ℤ)

def Row (n b : ℕ) : ℤ := wt b * wt b * gz n b b + 4 * wt b * ∑ d ∈ Finset.range (n - b), gz n (b + 1 + d) b

def cK (n : ℕ) : ℤ := ∑ b ∈ Finset.range (n + 1), Row n b

theorem hF (n : ℕ) (x y : ℤ) : (if cell 62 n x y then (1 : ℤ) else 0) = (((st n x y).toNat : ℕ) : ℤ) := by
  unfold st
  cases cell 62 n x y <;> rfl

theorem cnt_eq (n : ℕ) (hn : 7 ≤ n) : ((onCount 62 n : ℕ) : ℤ) = cK n := by
  unfold onCount
  push_cast
  simp only [hF]
  rw [fold2 (fun x y => (((st n x y).toNat : ℕ) : ℤ)) (fun x y => by simp only [symm_x])
    (fun x y => by simp only [symm_y]) n]
  rw [quad (fun a b => wt a * wt b * (((st n (a : ℤ) (b : ℤ)).toNat : ℕ) : ℤ))
    (fun a b => by simp only [symm_s n (a : ℤ) (b : ℤ)]; ring) n]
  unfold cK Row
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_range] at hb
  have e : ∀ d ∈ Finset.range (n - b), wt (b + 1 + d) * wt b * (((st n ((b + 1 + d : ℕ) : ℤ) (b : ℤ)).toNat : ℕ) : ℤ) =
      2 * wt b * gz n (b + 1 + d) b := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [show b + 1 + d = (b + d) + 1 by ring, wtS]
    unfold gz
    rw [st_oct n hn (b + d + 1) b (by omega)]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  unfold gz
  rw [st_oct n hn b b le_rfl]
  ring

theorem cntE (n : ℕ) (hn : n ≤ 7) : ((onCount 62 n : ℕ) : ℤ) =
    ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
      (((Ed n ((i : ℤ) - (n : ℤ)) ((j : ℤ) - (n : ℤ))).toNat : ℕ) : ℤ) := by
  unfold onCount
  push_cast
  simp only [hF, Ed_all n hn]

theorem gz_sh (n a b : ℕ) (hb : 0 < b) : gz (n + 4) (a + 2) (b + 2) = gz n a b := by
  unfold gz
  apply dbz
  unfold Ko
  exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (Or.inl (by omega)))
    (cb_eq _ _ (Or.inr ⟨by omega, by omega, by omega⟩)) (cd_eq _ _ (Or.inl (by omega)))

theorem gz_bg (n a b : ℕ) (h : n < a + b) : gz n a b = bgz (n % 4) := by
  unfold gz bgz
  apply dbz
  unfold Ko
  exact Kz_neg _ _ _ _ (by omega)

theorem gz_dsh (n b d : ℕ) (hd : 0 ≤ d) : gz (n + 4) (b + 1 + d + 4) b = gz n (b + 1 + d) b := by
  unfold gz
  apply dbz
  unfold Ko
  exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (Or.inl (by omega))) (cb_eq _ _ (Or.inl rfl))
    (cd_eq _ _ (Or.inr ⟨by omega, by omega, by omega⟩))

theorem gz_per (n n' a b : ℕ) (h : 6 + a + b < n) (h' : 6 + a + b < n') (hr : n % 4 = n' % 4) :
    gz n a b = gz n' a b := by
  unfold gz
  apply dbz
  unfold Ko
  exact Kz_congr _ _ _ _ _ _ _ _ (by omega) (cuz _ _ (Or.inr ⟨by omega, by omega, by omega⟩))
    (cb_eq _ _ (Or.inl rfl)) (cd_eq _ _ (Or.inl rfl))

theorem row_sh (n b : ℕ) (hb : 0 < b) (hbn : b ≤ n) : Row (n + 4) (b + 2) = Row n b + 8 * 2 * bgz (n % 4) := by
  have w1 : wt (b + 2) = 2 := by
    unfold wt
    rw [if_neg (by omega)]
  have w2 : wt b = 2 := by
    unfold wt
    rw [if_neg (by omega)]
  have hs : ∑ d ∈ Finset.range (n + 4 - (b + 2)), gz (n + 4) (b + 2 + 1 + d) (b + 2) =
      ∑ d ∈ Finset.range (n - b), gz n (b + 1 + d) b + 2 * bgz (n % 4) := by
    rw [show n + 4 - (b + 2) = (n - b) + 2 by omega,
      Finset.sum_range_add (fun d => gz (n + 4) (b + 2 + 1 + d) (b + 2)) (n - b) 2]
    congr 1
    · apply Finset.sum_congr rfl
      intro d _
      rw [show b + 2 + 1 + d = (b + 1 + d) + 2 by omega, gz_sh n (b + 1 + d) b hb]
    · have e : ∀ d ∈ Finset.range 2, gz (n + 4) (b + 2 + 1 + (n - b + d)) (b + 2) = bgz (n % 4) := by
        intro d _
        rw [gz_bg (n + 4) (b + 2 + 1 + (n - b + d)) (b + 2) (by omega), show (n + 4) % 4 = n % 4 by omega]
      rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      all_goals ring
  unfold Row
  rw [w1, w2, hs, gz_sh n b b hb]
  ring

theorem row_bg (m B : ℕ) (h : m < B + B) (hB : 1 ≤ B) : Row m B = bgz (m % 4) * (4 + 8 * ((m - B : ℕ) : ℤ)) := by
  have w : wt B = 2 := by
    unfold wt
    rw [if_neg (by omega)]
  have e : ∀ d ∈ Finset.range (m - B), gz m (B + 1 + d) B = bgz (m % 4) := by
    intro d _
    exact gz_bg m (B + 1 + d) B (by omega)
  unfold Row
  rw [w, Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul, gz_bg m B B (by omega)]
  ring

def rhoD (n b : ℕ) : ℤ := wt b * wt b * (gz (n + 4) b b - gz n b b) +
  4 * wt b * (∑ d ∈ Finset.range 4, gz (n + 4) (b + 1 + d) b - ∑ d ∈ Finset.range 0, gz n (b + 1 + d) b)

theorem row_hd (n b : ℕ) (hbn : b + 0 ≤ n) : Row (n + 4) b = Row n b + rhoD n b := by
  have h1 : ∑ d ∈ Finset.range (n + 4 - b), gz (n + 4) (b + 1 + d) b =
      ∑ d ∈ Finset.range 4, gz (n + 4) (b + 1 + d) b + ∑ d ∈ Finset.range (n - b - 0), gz n (b + 1 + (0 + d)) b := by
    rw [show n + 4 - b = 4 + (n - b - 0) by omega,
      Finset.sum_range_add (fun d => gz (n + 4) (b + 1 + d) b) 4 (n - b - 0)]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [show b + 1 + (4 + d) = b + 1 + (0 + d) + 4 by omega, gz_dsh n b (0 + d) (by omega)]
  have h2 : ∑ d ∈ Finset.range (n - b), gz n (b + 1 + d) b =
      ∑ d ∈ Finset.range 0, gz n (b + 1 + d) b + ∑ d ∈ Finset.range (n - b - 0), gz n (b + 1 + (0 + d)) b := by
    rw [← Finset.sum_range_add (fun d => gz n (b + 1 + d) b) 0 (n - b - 0), show 0 + (n - b - 0) = n - b by omega]
  unfold Row rhoD
  rw [h1, h2]
  ring

theorem rhoD_per (n n' b : ℕ) (hn : 16 ≤ n) (hn' : 16 ≤ n') (hr : n % 4 = n' % 4) (hb : b < 3) :
    rhoD n b = rhoD n' b := by
  have e1 : ∑ d ∈ Finset.range 4, gz (n + 4) (b + 1 + d) b = ∑ d ∈ Finset.range 4, gz (n' + 4) (b + 1 + d) b :=
    Finset.sum_congr rfl (fun d hd => by
      rw [Finset.mem_range] at hd
      exact gz_per (n + 4) (n' + 4) (b + 1 + d) b (by omega) (by omega) (by omega))
  have e2 : ∑ d ∈ Finset.range 0, gz n (b + 1 + d) b = ∑ d ∈ Finset.range 0, gz n' (b + 1 + d) b :=
    Finset.sum_congr rfl (fun d hd => by
      rw [Finset.mem_range] at hd
      exact gz_per n n' (b + 1 + d) b (by omega) (by omega) hr)
  unfold rhoD
  rw [e1, e2, gz_per (n + 4) (n' + 4) b b (by omega) (by omega) (by omega), gz_per n n' b b (by omega) (by omega) hr]

theorem cnt_sh (n : ℕ) (hn : 16 ≤ n) :
    cK (n + 4) = cK n + (∑ b ∈ Finset.range 3, Row (n + 4) b - ∑ b ∈ Finset.range 1, Row n b) +
      8 * 2 * bgz (n % 4) * ((n - 0 : ℕ) : ℤ) + bgz (n % 4) * 16 := by
  have hA : cK (n + 4) = ∑ b ∈ Finset.range 3, Row (n + 4) b + ∑ x ∈ Finset.range (n - 0), Row (n + 4) (3 + x) +
      ∑ x ∈ Finset.range 2, Row (n + 4) (3 + (n - 0 + x)) := by
    unfold cK
    rw [show n + 4 + 1 = 3 + ((n - 0) + 2) by omega,
      Finset.sum_range_add (fun b => Row (n + 4) b) 3 ((n - 0) + 2),
      Finset.sum_range_add (fun x => Row (n + 4) (3 + x)) (n - 0) 2]
    ring
  have hB : cK n = ∑ b ∈ Finset.range 1, Row n b + ∑ x ∈ Finset.range (n - 0), Row n (1 + x) := by
    unfold cK
    rw [show n + 1 = 1 + (n - 0) by omega, Finset.sum_range_add (fun b => Row n b) 1 (n - 0)]
  have hM : ∑ x ∈ Finset.range (n - 0), Row (n + 4) (3 + x) =
      ∑ x ∈ Finset.range (n - 0), Row n (1 + x) + 8 * 2 * bgz (n % 4) * ((n - 0 : ℕ) : ℤ) := by
    have e : ∀ x ∈ Finset.range (n - 0), Row (n + 4) (3 + x) = Row n (1 + x) + 8 * 2 * bgz (n % 4) := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [show 3 + x = (1 + x) + 2 by omega, row_sh n (1 + x) (by omega) (by omega)]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hT : ∑ x ∈ Finset.range 2, Row (n + 4) (3 + (n - 0 + x)) = bgz (n % 4) * 16 := by
    have e : ∀ x ∈ Finset.range 2, Row (n + 4) (3 + (n - 0 + x)) =
        bgz (n % 4) * (4 + 8 * ((2 - 1 - x : ℕ) : ℤ)) := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [row_bg (n + 4) (3 + (n - 0 + x)) (by omega) (by omega), show (n + 4) % 4 = n % 4 by omega,
        show n + 4 - (3 + (n - 0 + x)) = 2 - 1 - x by omega]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    congr 1
    all_goals norm_num [Finset.sum_range_succ]
  rw [hA, hM, hT, hB]
  ring

theorem rowc0_0 : Row 16 0 = 28 := by
  decide +kernel

theorem rhoc0_0 : rhoD 16 0 = 8 := by
  decide +kernel

theorem rowcf0_0 (i : ℕ) : Row (16 + 4 * i) 0 = 28 + 8 * (i : ℤ) := by
  induction i with
  | zero =>
    norm_num [rowc0_0]
  | succ i ih =>
    rw [show 16 + 4 * (i + 1) = 16 + 4 * i + 4 by ring, row_hd (16 + 4 * i) 0 (by omega),
      rhoD_per (16 + 4 * i) 16 0 (by omega) (by norm_num) (by omega) (by norm_num), rhoc0_0, ih]
    push_cast
    ring

theorem rowc0_1 : Row 16 1 = 68 := by
  decide +kernel

theorem rhoc0_1 : rhoD 16 1 = 16 := by
  decide +kernel

theorem rowcf0_1 (i : ℕ) : Row (16 + 4 * i) 1 = 68 + 16 * (i : ℤ) := by
  induction i with
  | zero =>
    norm_num [rowc0_1]
  | succ i ih =>
    rw [show 16 + 4 * (i + 1) = 16 + 4 * i + 4 by ring, row_hd (16 + 4 * i) 1 (by omega),
      rhoD_per (16 + 4 * i) 16 1 (by omega) (by norm_num) (by omega) (by norm_num), rhoc0_1, ih]
    push_cast
    ring

theorem rowc0_2 : Row 16 2 = 60 := by
  decide +kernel

theorem rhoc0_2 : rhoD 16 2 = 16 := by
  decide +kernel

theorem rowcf0_2 (i : ℕ) : Row (16 + 4 * i) 2 = 60 + 16 * (i : ℤ) := by
  induction i with
  | zero =>
    norm_num [rowc0_2]
  | succ i ih =>
    rw [show 16 + 4 * (i + 1) = 16 + 4 * i + 4 by ring, row_hd (16 + 4 * i) 2 (by omega),
      rhoD_per (16 + 4 * i) 16 2 (by omega) (by norm_num) (by omega) (by norm_num), rhoc0_2, ih]
    push_cast
    ring

theorem cinc0 (i : ℕ) : cK (16 + 4 * i + 4) = cK (16 + 4 * i) + 168 + 32 * (i : ℤ) := by
  rw [cnt_sh (16 + 4 * i) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show 16 + 4 * i + 4 = 16 + 4 * (i + 1) by ring, rowcf0_0 (i + 1), rowcf0_1 (i + 1), rowcf0_2 (i + 1), rowcf0_0 i,
    show (16 + 4 * i) % 4 = 0 by omega, show bgz 0 = 0 by decide +kernel,
    show 16 + 4 * i - 0 = 16 + 4 * i by omega]
  push_cast
  ring

theorem cKc0 : cK 16 = 340 := by
  decide +kernel

theorem ccf0 (i : ℕ) : 2 * cK (16 + 4 * i) = 680 + 304 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
  induction i with
  | zero =>
    norm_num [cKc0]
  | succ i ih =>
    rw [show 16 + 4 * (i + 1) = 16 + 4 * i + 4 by ring, cinc0 i]
    push_cast
    linear_combination ih

theorem cntA0 (n i : ℕ) (hn : n = 16 + 4 * i) : 2 * ((onCount 62 n : ℕ) : ℤ) = 680 + 304 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
  subst hn
  rw [cnt_eq (16 + 4 * i) (by omega)]
  exact ccf0 i

theorem rowc1_0 : Row 17 0 = 32 := by
  decide +kernel

theorem rhoc1_0 : rhoD 17 0 = 8 := by
  decide +kernel

theorem rowcf1_0 (i : ℕ) : Row (17 + 4 * i) 0 = 32 + 8 * (i : ℤ) := by
  induction i with
  | zero =>
    norm_num [rowc1_0]
  | succ i ih =>
    rw [show 17 + 4 * (i + 1) = 17 + 4 * i + 4 by ring, row_hd (17 + 4 * i) 0 (by omega),
      rhoD_per (17 + 4 * i) 17 0 (by omega) (by norm_num) (by omega) (by norm_num), rhoc1_0, ih]
    push_cast
    ring

theorem rowc1_1 : Row 17 1 = 68 := by
  decide +kernel

theorem rhoc1_1 : rhoD 17 1 = 16 := by
  decide +kernel

theorem rowcf1_1 (i : ℕ) : Row (17 + 4 * i) 1 = 68 + 16 * (i : ℤ) := by
  induction i with
  | zero =>
    norm_num [rowc1_1]
  | succ i ih =>
    rw [show 17 + 4 * (i + 1) = 17 + 4 * i + 4 by ring, row_hd (17 + 4 * i) 1 (by omega),
      rhoD_per (17 + 4 * i) 17 1 (by omega) (by norm_num) (by omega) (by norm_num), rhoc1_1, ih]
    push_cast
    ring

theorem rowc1_2 : Row 17 2 = 60 := by
  decide +kernel

theorem rhoc1_2 : rhoD 17 2 = 16 := by
  decide +kernel

theorem rowcf1_2 (i : ℕ) : Row (17 + 4 * i) 2 = 60 + 16 * (i : ℤ) := by
  induction i with
  | zero =>
    norm_num [rowc1_2]
  | succ i ih =>
    rw [show 17 + 4 * (i + 1) = 17 + 4 * i + 4 by ring, row_hd (17 + 4 * i) 2 (by omega),
      rhoD_per (17 + 4 * i) 17 2 (by omega) (by norm_num) (by omega) (by norm_num), rhoc1_2, ih]
    push_cast
    ring

theorem cinc1 (i : ℕ) : cK (17 + 4 * i + 4) = cK (17 + 4 * i) + 168 + 32 * (i : ℤ) := by
  rw [cnt_sh (17 + 4 * i) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show 17 + 4 * i + 4 = 17 + 4 * (i + 1) by ring, rowcf1_0 (i + 1), rowcf1_1 (i + 1), rowcf1_2 (i + 1), rowcf1_0 i,
    show (17 + 4 * i) % 4 = 1 by omega, show bgz 1 = 0 by decide +kernel,
    show 17 + 4 * i - 0 = 17 + 4 * i by omega]
  push_cast
  ring

theorem cKc1 : cK 17 = 352 := by
  decide +kernel

theorem ccf1 (i : ℕ) : 2 * cK (17 + 4 * i) = 704 + 304 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
  induction i with
  | zero =>
    norm_num [cKc1]
  | succ i ih =>
    rw [show 17 + 4 * (i + 1) = 17 + 4 * i + 4 by ring, cinc1 i]
    push_cast
    linear_combination ih

theorem cntA1 (n i : ℕ) (hn : n = 17 + 4 * i) : 2 * ((onCount 62 n : ℕ) : ℤ) = 704 + 304 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
  subst hn
  rw [cnt_eq (17 + 4 * i) (by omega)]
  exact ccf1 i

theorem rowc2_0 : Row 18 0 = 40 := by
  decide +kernel

theorem rhoc2_0 : rhoD 18 0 = 8 := by
  decide +kernel

theorem rowcf2_0 (i : ℕ) : Row (18 + 4 * i) 0 = 40 + 8 * (i : ℤ) := by
  induction i with
  | zero =>
    norm_num [rowc2_0]
  | succ i ih =>
    rw [show 18 + 4 * (i + 1) = 18 + 4 * i + 4 by ring, row_hd (18 + 4 * i) 0 (by omega),
      rhoD_per (18 + 4 * i) 18 0 (by omega) (by norm_num) (by omega) (by norm_num), rhoc2_0, ih]
    push_cast
    ring

theorem rowc2_1 : Row 18 1 = 76 := by
  decide +kernel

theorem rhoc2_1 : rhoD 18 1 = 16 := by
  decide +kernel

theorem rowcf2_1 (i : ℕ) : Row (18 + 4 * i) 1 = 76 + 16 * (i : ℤ) := by
  induction i with
  | zero =>
    norm_num [rowc2_1]
  | succ i ih =>
    rw [show 18 + 4 * (i + 1) = 18 + 4 * i + 4 by ring, row_hd (18 + 4 * i) 1 (by omega),
      rhoD_per (18 + 4 * i) 18 1 (by omega) (by norm_num) (by omega) (by norm_num), rhoc2_1, ih]
    push_cast
    ring

theorem rowc2_2 : Row 18 2 = 68 := by
  decide +kernel

theorem rhoc2_2 : rhoD 18 2 = 16 := by
  decide +kernel

theorem rowcf2_2 (i : ℕ) : Row (18 + 4 * i) 2 = 68 + 16 * (i : ℤ) := by
  induction i with
  | zero =>
    norm_num [rowc2_2]
  | succ i ih =>
    rw [show 18 + 4 * (i + 1) = 18 + 4 * i + 4 by ring, row_hd (18 + 4 * i) 2 (by omega),
      rhoD_per (18 + 4 * i) 18 2 (by omega) (by norm_num) (by omega) (by norm_num), rhoc2_2, ih]
    push_cast
    ring

theorem cinc2 (i : ℕ) : cK (18 + 4 * i + 4) = cK (18 + 4 * i) + 184 + 32 * (i : ℤ) := by
  rw [cnt_sh (18 + 4 * i) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show 18 + 4 * i + 4 = 18 + 4 * (i + 1) by ring, rowcf2_0 (i + 1), rowcf2_1 (i + 1), rowcf2_2 (i + 1), rowcf2_0 i,
    show (18 + 4 * i) % 4 = 2 by omega, show bgz 2 = 0 by decide +kernel,
    show 18 + 4 * i - 0 = 18 + 4 * i by omega]
  push_cast
  ring

theorem cKc2 : cK 18 = 428 := by
  decide +kernel

theorem ccf2 (i : ℕ) : 2 * cK (18 + 4 * i) = 856 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
  induction i with
  | zero =>
    norm_num [cKc2]
  | succ i ih =>
    rw [show 18 + 4 * (i + 1) = 18 + 4 * i + 4 by ring, cinc2 i]
    push_cast
    linear_combination ih

theorem cntA2 (n i : ℕ) (hn : n = 18 + 4 * i) : 2 * ((onCount 62 n : ℕ) : ℤ) = 856 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
  subst hn
  rw [cnt_eq (18 + 4 * i) (by omega)]
  exact ccf2 i

theorem rowc3_0 : Row 19 0 = 36 := by
  decide +kernel

theorem rhoc3_0 : rhoD 19 0 = 8 := by
  decide +kernel

theorem rowcf3_0 (i : ℕ) : Row (19 + 4 * i) 0 = 36 + 8 * (i : ℤ) := by
  induction i with
  | zero =>
    norm_num [rowc3_0]
  | succ i ih =>
    rw [show 19 + 4 * (i + 1) = 19 + 4 * i + 4 by ring, row_hd (19 + 4 * i) 0 (by omega),
      rhoD_per (19 + 4 * i) 19 0 (by omega) (by norm_num) (by omega) (by norm_num), rhoc3_0, ih]
    push_cast
    ring

theorem rowc3_1 : Row 19 1 = 76 := by
  decide +kernel

theorem rhoc3_1 : rhoD 19 1 = 16 := by
  decide +kernel

theorem rowcf3_1 (i : ℕ) : Row (19 + 4 * i) 1 = 76 + 16 * (i : ℤ) := by
  induction i with
  | zero =>
    norm_num [rowc3_1]
  | succ i ih =>
    rw [show 19 + 4 * (i + 1) = 19 + 4 * i + 4 by ring, row_hd (19 + 4 * i) 1 (by omega),
      rhoD_per (19 + 4 * i) 19 1 (by omega) (by norm_num) (by omega) (by norm_num), rhoc3_1, ih]
    push_cast
    ring

theorem rowc3_2 : Row 19 2 = 68 := by
  decide +kernel

theorem rhoc3_2 : rhoD 19 2 = 16 := by
  decide +kernel

theorem rowcf3_2 (i : ℕ) : Row (19 + 4 * i) 2 = 68 + 16 * (i : ℤ) := by
  induction i with
  | zero =>
    norm_num [rowc3_2]
  | succ i ih =>
    rw [show 19 + 4 * (i + 1) = 19 + 4 * i + 4 by ring, row_hd (19 + 4 * i) 2 (by omega),
      rhoD_per (19 + 4 * i) 19 2 (by omega) (by norm_num) (by omega) (by norm_num), rhoc3_2, ih]
    push_cast
    ring

theorem cinc3 (i : ℕ) : cK (19 + 4 * i + 4) = cK (19 + 4 * i) + 184 + 32 * (i : ℤ) := by
  rw [cnt_sh (19 + 4 * i) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show 19 + 4 * i + 4 = 19 + 4 * (i + 1) by ring, rowcf3_0 (i + 1), rowcf3_1 (i + 1), rowcf3_2 (i + 1), rowcf3_0 i,
    show (19 + 4 * i) % 4 = 3 by omega, show bgz 3 = 0 by decide +kernel,
    show 19 + 4 * i - 0 = 19 + 4 * i by omega]
  push_cast
  ring

theorem cKc3 : cK 19 = 432 := by
  decide +kernel

theorem ccf3 (i : ℕ) : 2 * cK (19 + 4 * i) = 864 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
  induction i with
  | zero =>
    norm_num [cKc3]
  | succ i ih =>
    rw [show 19 + 4 * (i + 1) = 19 + 4 * i + 4 by ring, cinc3 i]
    push_cast
    linear_combination ih

theorem cntA3 (n i : ℕ) (hn : n = 19 + 4 * i) : 2 * ((onCount 62 n : ℕ) : ℤ) = 864 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
  subst hn
  rw [cnt_eq (19 + 4 * i) (by omega)]
  exact ccf3 i

theorem cv0 : ((onCount 62 0 : ℕ) : ℤ) = 1 := by
  rw [cntE 0 (by norm_num)]
  decide +kernel

theorem cv1 : ((onCount 62 1 : ℕ) : ℤ) = 5 := by
  rw [cntE 1 (by norm_num)]
  decide +kernel

theorem cv2 : ((onCount 62 2 : ℕ) : ℤ) = 12 := by
  rw [cntE 2 (by norm_num)]
  decide +kernel

theorem cv3 : ((onCount 62 3 : ℕ) : ℤ) = 20 := by
  rw [cntE 3 (by norm_num)]
  decide +kernel

theorem cv4 : ((onCount 62 4 : ℕ) : ℤ) = 32 := by
  rw [cntE 4 (by norm_num)]
  decide +kernel

theorem cv5 : ((onCount 62 5 : ℕ) : ℤ) = 44 := by
  rw [cntE 5 (by norm_num)]
  decide +kernel

theorem cv6 : ((onCount 62 6 : ℕ) : ℤ) = 68 := by
  rw [cntE 6 (by norm_num)]
  decide +kernel

theorem cv7 : ((onCount 62 7 : ℕ) : ℤ) = 72 := by
  rw [cntE 7 (by norm_num)]
  decide +kernel

theorem cv8 : ((onCount 62 8 : ℕ) : ℤ) = 100 := by
  rw [cnt_eq 8 (by norm_num)]
  decide +kernel

theorem cv9 : ((onCount 62 9 : ℕ) : ℤ) = 112 := by
  rw [cnt_eq 9 (by norm_num)]
  decide +kernel

theorem cv10 : ((onCount 62 10 : ℕ) : ℤ) = 156 := by
  rw [cnt_eq 10 (by norm_num)]
  decide +kernel

theorem cv11 : ((onCount 62 11 : ℕ) : ℤ) = 160 := by
  rw [cnt_eq 11 (by norm_num)]
  decide +kernel

theorem cv12 : ((onCount 62 12 : ℕ) : ℤ) = 204 := by
  rw [cnt_eq 12 (by norm_num)]
  decide +kernel

theorem cv13 : ((onCount 62 13 : ℕ) : ℤ) = 216 := by
  rw [cnt_eq 13 (by norm_num)]
  decide +kernel

theorem cv14 : ((onCount 62 14 : ℕ) : ℤ) = 276 := by
  rw [cnt_eq 14 (by norm_num)]
  decide +kernel

theorem cv15 : ((onCount 62 15 : ℕ) : ℤ) = 280 := by
  rw [cnt_eq 15 (by norm_num)]
  decide +kernel

theorem cv16 : ((onCount 62 16 : ℕ) : ℤ) = 340 := by
  rw [cnt_eq 16 (by norm_num)]
  decide +kernel

theorem cv17 : ((onCount 62 17 : ℕ) : ℤ) = 352 := by
  rw [cnt_eq 17 (by norm_num)]
  decide +kernel

theorem cv18 : ((onCount 62 18 : ℕ) : ℤ) = 428 := by
  rw [cnt_eq 18 (by norm_num)]
  decide +kernel

theorem cv19 : ((onCount 62 19 : ℕ) : ℤ) = 432 := by
  rw [cnt_eq 19 (by norm_num)]
  decide +kernel

theorem cv20 : ((onCount 62 20 : ℕ) : ℤ) = 508 := by
  rw [cnt_eq 20 (by norm_num)]
  decide +kernel

theorem cv21 : ((onCount 62 21 : ℕ) : ℤ) = 520 := by
  rw [cnt_eq 21 (by norm_num)]
  decide +kernel

theorem cv22 : ((onCount 62 22 : ℕ) : ℤ) = 612 := by
  rw [cnt_eq 22 (by norm_num)]
  decide +kernel

theorem cv23 : ((onCount 62 23 : ℕ) : ℤ) = 616 := by
  rw [cnt_eq 23 (by norm_num)]
  decide +kernel

theorem cv24 : ((onCount 62 24 : ℕ) : ℤ) = 708 := by
  rw [cnt_eq 24 (by norm_num)]
  decide +kernel

theorem cv25 : ((onCount 62 25 : ℕ) : ℤ) = 720 := by
  rw [cnt_eq 25 (by norm_num)]
  decide +kernel

theorem cv26 : ((onCount 62 26 : ℕ) : ℤ) = 828 := by
  rw [cnt_eq 26 (by norm_num)]
  decide +kernel

theorem cv27 : ((onCount 62 27 : ℕ) : ℤ) = 832 := by
  rw [cnt_eq 27 (by norm_num)]
  decide +kernel

theorem cv28 : ((onCount 62 28 : ℕ) : ℤ) = 940 := by
  rw [cnt_eq 28 (by norm_num)]
  decide +kernel

theorem cv29 : ((onCount 62 29 : ℕ) : ℤ) = 952 := by
  rw [cnt_eq 29 (by norm_num)]
  decide +kernel

theorem cv30 : ((onCount 62 30 : ℕ) : ℤ) = 1076 := by
  rw [cnt_eq 30 (by norm_num)]
  decide +kernel

theorem cv31 : ((onCount 62 31 : ℕ) : ℤ) = 1080 := by
  rw [cnt_eq 31 (by norm_num)]
  decide +kernel

theorem st_cell (n : ℕ) : ∀ x y : ℤ, state n x y = cell 62 n x y := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    simp only [state, OMA.S_oeis_a270079_c2.rule, cell, ih]
    congr 1
    omega

theorem st_st (n : ℕ) (x y : ℤ) : state n x y = st n x y := st_cell n x y

/-- The pattern spreads by at most one Manhattan layer per stage (one half plane is enough by symmetry). -/
theorem supp (n : ℕ) : ∀ x y : ℤ, (n : ℤ) < x + y → st n x y = false := by
  induction n with
  | zero =>
    intro x y h
    rw [st_zero]
    push_cast at h
    exact decide_eq_false (fun h' => by omega)
  | succ n ih =>
    intro x y h
    push_cast at h
    rw [st_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    decide +kernel

def g (n i j : ℕ) : ℤ := (((st n (i : ℤ) (j : ℤ)).toNat : ℕ) : ℤ)

theorem g_symm (n i j : ℕ) : g n i j = g n j i := by
  unfold g
  rw [symm_s n (i : ℤ) (j : ℤ)]

theorem g_out (n i j : ℕ) (h : n < i + j) : g n i j = 0 := by
  unfold g
  have h1 := supp n (i : ℤ) (j : ℤ) (by omega)
  simp [h1]

theorem arm (n d i : ℕ) (hi : i < d + 1) :
    (((state n (i : ℤ) ((d : ℤ) + 1 - (i : ℤ))).toNat : ℕ) : ℤ) +
      (((state n (-((d : ℤ) + 1 - (i : ℤ))) (i : ℤ)).toNat : ℕ) : ℤ) +
      (((state n (-(i : ℤ)) (-((d : ℤ) + 1 - (i : ℤ)))).toNat : ℕ) : ℤ) +
      (((state n ((d : ℤ) + 1 - (i : ℤ)) (-(i : ℤ))).toNat : ℕ) : ℤ) = 4 * g n i (d + 1 - i) := by
  have hy : (d : ℤ) + 1 - (i : ℤ) = ((d + 1 - i : ℕ) : ℤ) := by omega
  rw [hy]
  generalize d + 1 - i = k
  rw [st_st, st_st, st_st, st_st, symm_x, symm_x, symm_y, symm_y, symm_s n (i : ℤ) (k : ℤ)]
  unfold g
  ring

theorem a_arm (n : ℕ) : a n = g n 0 0 +
    ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range (d + 1), 4 * g n i (d + 1 - i) := by
  unfold OMA.S_oeis_a270079_c2.a
  have h1 : (((state n 0 0).toNat : ℕ) : ℤ) = g n 0 0 := by
    simp [g, st_st]
  refine congrArg₂ (fun s t : ℤ => s + t) h1 ?_
  refine Finset.sum_congr rfl ?_
  intro d _
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact arm n d i (Finset.mem_range.mp hi)

theorem on_g (n : ℕ) : ((onCount 62 n : ℕ) : ℤ) =
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), wt a * wt b * g n a b := by
  unfold onCount
  push_cast
  simp only [hF]
  exact fold2 (fun x y => (((st n x y).toNat : ℕ) : ℤ)) (fun x y => by simp only [symm_x])
    (fun x y => by simp only [symm_y]) n

theorem wsum (G S : ℕ → ℤ) (n : ℕ) (h : ∑ i ∈ Finset.range n, G (i + 1) = S 0) :
    ∑ a ∈ Finset.range (n + 1), wt a * (G a + 2 * S a) = G 0 + 4 * ∑ i ∈ Finset.range (n + 1), S i := by
  have h1 : ∑ i ∈ Finset.range n, wt (i + 1) * (G (i + 1) + 2 * S (i + 1)) =
      2 * ∑ i ∈ Finset.range n, G (i + 1) + 4 * ∑ i ∈ Finset.range n, S (i + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [wtS]; ring)
  have h2 : ∑ a ∈ Finset.range (n + 1), wt a * (G a + 2 * S a) =
      ∑ i ∈ Finset.range n, wt (i + 1) * (G (i + 1) + 2 * S (i + 1)) + wt 0 * (G 0 + 2 * S 0) :=
    Finset.sum_range_succ' (fun a => wt a * (G a + 2 * S a)) n
  have h3 : ∑ i ∈ Finset.range (n + 1), S i = ∑ i ∈ Finset.range n, S (i + 1) + S 0 :=
    Finset.sum_range_succ' S n
  rw [h2, h1, h3, h, wt0]
  ring

theorem wrow (G : ℕ → ℤ) (n : ℕ) (c : ℤ) :
    ∑ b ∈ Finset.range (n + 1), c * wt b * G b = c * (G 0 + 2 * ∑ j ∈ Finset.range n, G (j + 1)) := by
  have h1 : ∑ j ∈ Finset.range n, c * wt (j + 1) * G (j + 1) =
      (c * 2) * ∑ j ∈ Finset.range n, G (j + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [wtS])
  have h2 : ∑ b ∈ Finset.range (n + 1), c * wt b * G b =
      ∑ j ∈ Finset.range n, c * wt (j + 1) * G (j + 1) + c * wt 0 * G 0 :=
    Finset.sum_range_succ' (fun b => c * wt b * G b) n
  rw [h2, h1, wt0]
  ring

theorem tri (H : ℕ → ℕ → ℤ) (n : ℕ) (h0 : ∀ i j, n ≤ i + j → H i j = 0) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range n, H i j =
      ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range (d + 1), H i (d - i) := by
  have hz : ∑ j ∈ Finset.range n, H n j = 0 :=
    Finset.sum_eq_zero (fun j _ => h0 n j (by omega))
  rw [Finset.sum_range_diag_flip n H, Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range n, H i j) n, hz, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  symm
  apply Finset.sum_subset
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j _ hj
    rw [Finset.mem_range] at hj
    exact h0 i j (by omega)

theorem a_on (n : ℕ) : a n = ((onCount 62 n : ℕ) : ℤ) := by
  have hs : ∑ i ∈ Finset.range n, g n (i + 1) 0 = ∑ j ∈ Finset.range n, g n 0 (j + 1) :=
    Finset.sum_congr rfl (fun i _ => g_symm n (i + 1) 0)
  have hw : ∑ a ∈ Finset.range (n + 1), wt a * (g n a 0 + 2 * ∑ j ∈ Finset.range n, g n a (j + 1)) =
      g n 0 0 + 4 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range n, g n i (j + 1) :=
    wsum (fun a => g n a 0) (fun a => ∑ j ∈ Finset.range n, g n a (j + 1)) n hs
  have hr : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), wt a * wt b * g n a b =
      ∑ a ∈ Finset.range (n + 1), wt a * (g n a 0 + 2 * ∑ j ∈ Finset.range n, g n a (j + 1)) :=
    Finset.sum_congr rfl (fun a _ => wrow (g n a) n (wt a))
  have ht : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range n, g n i (j + 1) =
      ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range (d + 1), g n i (d - i + 1) :=
    tri (fun i j => g n i (j + 1)) n (fun i j h => g_out n i (j + 1) (by omega))
  have hd : ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range (d + 1), 4 * g n i (d + 1 - i) =
      4 * ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range (d + 1), g n i (d - i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show d - i + 1 = d + 1 - i by omega]
  rw [a_arm, on_g, hr, hw, ht, hd]

theorem cfa0 (n i : ℕ) (hn : n = 16 + 4 * i) : 2 * a n = 680 + 304 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
  subst hn
  rw [a_on]
  exact cntA0 (16 + 4 * i) i rfl

theorem cfa1 (n i : ℕ) (hn : n = 17 + 4 * i) : 2 * a n = 704 + 304 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
  subst hn
  rw [a_on]
  exact cntA1 (17 + 4 * i) i rfl

theorem cfa2 (n i : ℕ) (hn : n = 18 + 4 * i) : 2 * a n = 856 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
  subst hn
  rw [a_on]
  exact cntA2 (18 + 4 * i) i rfl

theorem cfa3 (n i : ℕ) (hn : n = 19 + 4 * i) : 2 * a n = 864 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
  subst hn
  rw [a_on]
  exact cntA3 (19 + 4 * i) i rfl

theorem va0 : a 0 = 1 := by
  rw [a_on]
  exact cv0

theorem va1 : a 1 = 5 := by
  rw [a_on]
  exact cv1

theorem va2 : a 2 = 12 := by
  rw [a_on]
  exact cv2

theorem va3 : a 3 = 20 := by
  rw [a_on]
  exact cv3

theorem va4 : a 4 = 32 := by
  rw [a_on]
  exact cv4

theorem va5 : a 5 = 44 := by
  rw [a_on]
  exact cv5

theorem va6 : a 6 = 68 := by
  rw [a_on]
  exact cv6

theorem va7 : a 7 = 72 := by
  rw [a_on]
  exact cv7

theorem va8 : a 8 = 100 := by
  rw [a_on]
  exact cv8

theorem va9 : a 9 = 112 := by
  rw [a_on]
  exact cv9

theorem va10 : a 10 = 156 := by
  rw [a_on]
  exact cv10

theorem va11 : a 11 = 160 := by
  rw [a_on]
  exact cv11

theorem va12 : a 12 = 204 := by
  rw [a_on]
  exact cv12

theorem va13 : a 13 = 216 := by
  rw [a_on]
  exact cv13

theorem va14 : a 14 = 276 := by
  rw [a_on]
  exact cv14

theorem va15 : a 15 = 280 := by
  rw [a_on]
  exact cv15

theorem va16 : a 16 = 340 := by
  rw [a_on]
  exact cv16

theorem va17 : a 17 = 352 := by
  rw [a_on]
  exact cv17

theorem va18 : a 18 = 428 := by
  rw [a_on]
  exact cv18

theorem va19 : a 19 = 432 := by
  rw [a_on]
  exact cv19

theorem va20 : a 20 = 508 := by
  rw [a_on]
  exact cv20

theorem va21 : a 21 = 520 := by
  rw [a_on]
  exact cv21

theorem va22 : a 22 = 612 := by
  rw [a_on]
  exact cv22

theorem va23 : a 23 = 616 := by
  rw [a_on]
  exact cv23

theorem cl0_0 (i : ℕ) :
    a (24 + 4 * i) = ((((((a ((24 + 4 * i) - 1) + a ((24 + 4 * i) - 2)) - a ((24 + 4 * i) - 3)) + a ((24 + 4 * i) - 4)) - a ((24 + 4 * i) - 5)) - a ((24 + 4 * i) - 6)) + a ((24 + 4 * i) - 7)) := by
  have e7 : (24 + 4 * i) - 7 = 17 + 4 * i := by omega
  have e6 : (24 + 4 * i) - 6 = 18 + 4 * i := by omega
  have e5 : (24 + 4 * i) - 5 = 19 + 4 * i := by omega
  have e4 : (24 + 4 * i) - 4 = 16 + 4 * (i + 1) := by omega
  have e3 : (24 + 4 * i) - 3 = 17 + 4 * (i + 1) := by omega
  have e2 : (24 + 4 * i) - 2 = 18 + 4 * (i + 1) := by omega
  have e1 : (24 + 4 * i) - 1 = 19 + 4 * (i + 1) := by omega
  have e0 : (24 + 4 * i) = 16 + 4 * (i + 2) := by omega
  have h0 := cfa0 ((24 + 4 * i)) (i + 2) e0
  have q0 : (2 : ℤ) * (a ((24 + 4 * i)) : ℤ) = 680 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h0
  have h1 := cfa3 ((24 + 4 * i) - 1) (i + 1) e1
  have q1 : (2 : ℤ) * (a ((24 + 4 * i) - 1) : ℤ) = 864 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h1
  have h2 := cfa2 ((24 + 4 * i) - 2) (i + 1) e2
  have q2 : (2 : ℤ) * (a ((24 + 4 * i) - 2) : ℤ) = 856 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h2
  have h3 := cfa1 ((24 + 4 * i) - 3) (i + 1) e3
  have q3 : (2 : ℤ) * (a ((24 + 4 * i) - 3) : ℤ) = 704 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h3
  have h4 := cfa0 ((24 + 4 * i) - 4) (i + 1) e4
  have q4 : (2 : ℤ) * (a ((24 + 4 * i) - 4) : ℤ) = 680 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h4
  have h5 := cfa3 ((24 + 4 * i) - 5) i e5
  have q5 : (2 : ℤ) * (a ((24 + 4 * i) - 5) : ℤ) = 864 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
    exact_mod_cast h5
  have h6 := cfa2 ((24 + 4 * i) - 6) i e6
  have q6 : (2 : ℤ) * (a ((24 + 4 * i) - 6) : ℤ) = 856 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
    exact_mod_cast h6
  have h7 := cfa1 ((24 + 4 * i) - 7) i e7
  have q7 : (2 : ℤ) * (a ((24 + 4 * i) - 7) : ℤ) = 704 + 304 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
    exact_mod_cast h7
  have key : (2 : ℤ) * ((a (24 + 4 * i)) - (((((((a ((24 + 4 * i) - 1) + a ((24 + 4 * i) - 2)) - a ((24 + 4 * i) - 3)) + a ((24 + 4 * i) - 4)) - a ((24 + 4 * i) - 5)) - a ((24 + 4 * i) - 6)) + a ((24 + 4 * i) - 7)))) = 0 := by
    try push_cast
    linear_combination (1) * q0 + (-1) * q1 + (-1) * q2 + (1) * q3 + (-1) * q4 + (1) * q5 + (1) * q6 + (-1) * q7
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (by norm_num))

theorem cl0_1 (i : ℕ) :
    a (25 + 4 * i) = ((((((a ((25 + 4 * i) - 1) + a ((25 + 4 * i) - 2)) - a ((25 + 4 * i) - 3)) + a ((25 + 4 * i) - 4)) - a ((25 + 4 * i) - 5)) - a ((25 + 4 * i) - 6)) + a ((25 + 4 * i) - 7)) := by
  have e7 : (25 + 4 * i) - 7 = 18 + 4 * i := by omega
  have e6 : (25 + 4 * i) - 6 = 19 + 4 * i := by omega
  have e5 : (25 + 4 * i) - 5 = 16 + 4 * (i + 1) := by omega
  have e4 : (25 + 4 * i) - 4 = 17 + 4 * (i + 1) := by omega
  have e3 : (25 + 4 * i) - 3 = 18 + 4 * (i + 1) := by omega
  have e2 : (25 + 4 * i) - 2 = 19 + 4 * (i + 1) := by omega
  have e1 : (25 + 4 * i) - 1 = 16 + 4 * (i + 2) := by omega
  have e0 : (25 + 4 * i) = 17 + 4 * (i + 2) := by omega
  have h0 := cfa1 ((25 + 4 * i)) (i + 2) e0
  have q0 : (2 : ℤ) * (a ((25 + 4 * i)) : ℤ) = 704 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h0
  have h1 := cfa0 ((25 + 4 * i) - 1) (i + 2) e1
  have q1 : (2 : ℤ) * (a ((25 + 4 * i) - 1) : ℤ) = 680 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h1
  have h2 := cfa3 ((25 + 4 * i) - 2) (i + 1) e2
  have q2 : (2 : ℤ) * (a ((25 + 4 * i) - 2) : ℤ) = 864 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h2
  have h3 := cfa2 ((25 + 4 * i) - 3) (i + 1) e3
  have q3 : (2 : ℤ) * (a ((25 + 4 * i) - 3) : ℤ) = 856 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h3
  have h4 := cfa1 ((25 + 4 * i) - 4) (i + 1) e4
  have q4 : (2 : ℤ) * (a ((25 + 4 * i) - 4) : ℤ) = 704 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h4
  have h5 := cfa0 ((25 + 4 * i) - 5) (i + 1) e5
  have q5 : (2 : ℤ) * (a ((25 + 4 * i) - 5) : ℤ) = 680 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h5
  have h6 := cfa3 ((25 + 4 * i) - 6) i e6
  have q6 : (2 : ℤ) * (a ((25 + 4 * i) - 6) : ℤ) = 864 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
    exact_mod_cast h6
  have h7 := cfa2 ((25 + 4 * i) - 7) i e7
  have q7 : (2 : ℤ) * (a ((25 + 4 * i) - 7) : ℤ) = 856 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
    exact_mod_cast h7
  have key : (2 : ℤ) * ((a (25 + 4 * i)) - (((((((a ((25 + 4 * i) - 1) + a ((25 + 4 * i) - 2)) - a ((25 + 4 * i) - 3)) + a ((25 + 4 * i) - 4)) - a ((25 + 4 * i) - 5)) - a ((25 + 4 * i) - 6)) + a ((25 + 4 * i) - 7)))) = 0 := by
    try push_cast
    linear_combination (1) * q0 + (-1) * q1 + (-1) * q2 + (1) * q3 + (-1) * q4 + (1) * q5 + (1) * q6 + (-1) * q7
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (by norm_num))

theorem cl0_2 (i : ℕ) :
    a (26 + 4 * i) = ((((((a ((26 + 4 * i) - 1) + a ((26 + 4 * i) - 2)) - a ((26 + 4 * i) - 3)) + a ((26 + 4 * i) - 4)) - a ((26 + 4 * i) - 5)) - a ((26 + 4 * i) - 6)) + a ((26 + 4 * i) - 7)) := by
  have e7 : (26 + 4 * i) - 7 = 19 + 4 * i := by omega
  have e6 : (26 + 4 * i) - 6 = 16 + 4 * (i + 1) := by omega
  have e5 : (26 + 4 * i) - 5 = 17 + 4 * (i + 1) := by omega
  have e4 : (26 + 4 * i) - 4 = 18 + 4 * (i + 1) := by omega
  have e3 : (26 + 4 * i) - 3 = 19 + 4 * (i + 1) := by omega
  have e2 : (26 + 4 * i) - 2 = 16 + 4 * (i + 2) := by omega
  have e1 : (26 + 4 * i) - 1 = 17 + 4 * (i + 2) := by omega
  have e0 : (26 + 4 * i) = 18 + 4 * (i + 2) := by omega
  have h0 := cfa2 ((26 + 4 * i)) (i + 2) e0
  have q0 : (2 : ℤ) * (a ((26 + 4 * i)) : ℤ) = 856 + 336 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h0
  have h1 := cfa1 ((26 + 4 * i) - 1) (i + 2) e1
  have q1 : (2 : ℤ) * (a ((26 + 4 * i) - 1) : ℤ) = 704 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h1
  have h2 := cfa0 ((26 + 4 * i) - 2) (i + 2) e2
  have q2 : (2 : ℤ) * (a ((26 + 4 * i) - 2) : ℤ) = 680 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h2
  have h3 := cfa3 ((26 + 4 * i) - 3) (i + 1) e3
  have q3 : (2 : ℤ) * (a ((26 + 4 * i) - 3) : ℤ) = 864 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h3
  have h4 := cfa2 ((26 + 4 * i) - 4) (i + 1) e4
  have q4 : (2 : ℤ) * (a ((26 + 4 * i) - 4) : ℤ) = 856 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h4
  have h5 := cfa1 ((26 + 4 * i) - 5) (i + 1) e5
  have q5 : (2 : ℤ) * (a ((26 + 4 * i) - 5) : ℤ) = 704 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h5
  have h6 := cfa0 ((26 + 4 * i) - 6) (i + 1) e6
  have q6 : (2 : ℤ) * (a ((26 + 4 * i) - 6) : ℤ) = 680 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h6
  have h7 := cfa3 ((26 + 4 * i) - 7) i e7
  have q7 : (2 : ℤ) * (a ((26 + 4 * i) - 7) : ℤ) = 864 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
    exact_mod_cast h7
  have key : (2 : ℤ) * ((a (26 + 4 * i)) - (((((((a ((26 + 4 * i) - 1) + a ((26 + 4 * i) - 2)) - a ((26 + 4 * i) - 3)) + a ((26 + 4 * i) - 4)) - a ((26 + 4 * i) - 5)) - a ((26 + 4 * i) - 6)) + a ((26 + 4 * i) - 7)))) = 0 := by
    try push_cast
    linear_combination (1) * q0 + (-1) * q1 + (-1) * q2 + (1) * q3 + (-1) * q4 + (1) * q5 + (1) * q6 + (-1) * q7
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (by norm_num))

theorem cl0_3 (i : ℕ) :
    a (27 + 4 * i) = ((((((a ((27 + 4 * i) - 1) + a ((27 + 4 * i) - 2)) - a ((27 + 4 * i) - 3)) + a ((27 + 4 * i) - 4)) - a ((27 + 4 * i) - 5)) - a ((27 + 4 * i) - 6)) + a ((27 + 4 * i) - 7)) := by
  have e7 : (27 + 4 * i) - 7 = 16 + 4 * (i + 1) := by omega
  have e6 : (27 + 4 * i) - 6 = 17 + 4 * (i + 1) := by omega
  have e5 : (27 + 4 * i) - 5 = 18 + 4 * (i + 1) := by omega
  have e4 : (27 + 4 * i) - 4 = 19 + 4 * (i + 1) := by omega
  have e3 : (27 + 4 * i) - 3 = 16 + 4 * (i + 2) := by omega
  have e2 : (27 + 4 * i) - 2 = 17 + 4 * (i + 2) := by omega
  have e1 : (27 + 4 * i) - 1 = 18 + 4 * (i + 2) := by omega
  have e0 : (27 + 4 * i) = 19 + 4 * (i + 2) := by omega
  have h0 := cfa3 ((27 + 4 * i)) (i + 2) e0
  have q0 : (2 : ℤ) * (a ((27 + 4 * i)) : ℤ) = 864 + 336 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h0
  have h1 := cfa2 ((27 + 4 * i) - 1) (i + 2) e1
  have q1 : (2 : ℤ) * (a ((27 + 4 * i) - 1) : ℤ) = 856 + 336 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h1
  have h2 := cfa1 ((27 + 4 * i) - 2) (i + 2) e2
  have q2 : (2 : ℤ) * (a ((27 + 4 * i) - 2) : ℤ) = 704 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h2
  have h3 := cfa0 ((27 + 4 * i) - 3) (i + 2) e3
  have q3 : (2 : ℤ) * (a ((27 + 4 * i) - 3) : ℤ) = 680 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h3
  have h4 := cfa3 ((27 + 4 * i) - 4) (i + 1) e4
  have q4 : (2 : ℤ) * (a ((27 + 4 * i) - 4) : ℤ) = 864 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h4
  have h5 := cfa2 ((27 + 4 * i) - 5) (i + 1) e5
  have q5 : (2 : ℤ) * (a ((27 + 4 * i) - 5) : ℤ) = 856 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h5
  have h6 := cfa1 ((27 + 4 * i) - 6) (i + 1) e6
  have q6 : (2 : ℤ) * (a ((27 + 4 * i) - 6) : ℤ) = 704 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h6
  have h7 := cfa0 ((27 + 4 * i) - 7) (i + 1) e7
  have q7 : (2 : ℤ) * (a ((27 + 4 * i) - 7) : ℤ) = 680 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h7
  have key : (2 : ℤ) * ((a (27 + 4 * i)) - (((((((a ((27 + 4 * i) - 1) + a ((27 + 4 * i) - 2)) - a ((27 + 4 * i) - 3)) + a ((27 + 4 * i) - 4)) - a ((27 + 4 * i) - 5)) - a ((27 + 4 * i) - 6)) + a ((27 + 4 * i) - 7)))) = 0 := by
    try push_cast
    linear_combination (1) * q0 + (-1) * q1 + (-1) * q2 + (1) * q3 + (-1) * q4 + (1) * q5 + (1) * q6 + (-1) * q7
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (by norm_num))

theorem cl0 : ∀ n : ℕ, 12 < n → a n = ((((((a (n - 1) + a (n - 2)) - a (n - 3)) + a (n - 4)) - a (n - 5)) - a (n - 6)) + a (n - 7)) := by
  intro n h1
  by_cases hbig : 24 ≤ n
  · rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with hr | hr | hr | hr
    · obtain ⟨i, rfl⟩ : ∃ i, n = 24 + 4 * i := ⟨(n - 24) / 4, by omega⟩
      exact cl0_0 i
    · obtain ⟨i, rfl⟩ : ∃ i, n = 25 + 4 * i := ⟨(n - 25) / 4, by omega⟩
      exact cl0_1 i
    · obtain ⟨i, rfl⟩ : ∃ i, n = 26 + 4 * i := ⟨(n - 26) / 4, by omega⟩
      exact cl0_2 i
    · obtain ⟨i, rfl⟩ : ∃ i, n = 27 + 4 * i := ⟨(n - 27) / 4, by omega⟩
      exact cl0_3 i
  · have hlt : n < 24 := by omega
    rcases (show n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10, va11, va12, va13, va14, va15, va16, va17, va18, va19, va20, va21, va22, va23]

theorem recD1_0 (i : ℕ) :
    a (24 + 4 * i) = a ((24 + 4 * i) - 1) + a ((24 + 4 * i) - 2) - a ((24 + 4 * i) - 3) + a ((24 + 4 * i) - 4) - a ((24 + 4 * i) - 5) - a ((24 + 4 * i) - 6) + a ((24 + 4 * i) - 7) := by
  have e7 : (24 + 4 * i) - 7 = 17 + 4 * i := by omega
  have e6 : (24 + 4 * i) - 6 = 18 + 4 * i := by omega
  have e5 : (24 + 4 * i) - 5 = 19 + 4 * i := by omega
  have e4 : (24 + 4 * i) - 4 = 16 + 4 * (i + 1) := by omega
  have e3 : (24 + 4 * i) - 3 = 17 + 4 * (i + 1) := by omega
  have e2 : (24 + 4 * i) - 2 = 18 + 4 * (i + 1) := by omega
  have e1 : (24 + 4 * i) - 1 = 19 + 4 * (i + 1) := by omega
  have e0 : (24 + 4 * i) = 16 + 4 * (i + 2) := by omega
  have h0 := cfa0 ((24 + 4 * i)) (i + 2) e0
  have q0 : (2 : ℤ) * (a ((24 + 4 * i)) : ℤ) = 680 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h0
  have h1 := cfa3 ((24 + 4 * i) - 1) (i + 1) e1
  have q1 : (2 : ℤ) * (a ((24 + 4 * i) - 1) : ℤ) = 864 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h1
  have h2 := cfa2 ((24 + 4 * i) - 2) (i + 1) e2
  have q2 : (2 : ℤ) * (a ((24 + 4 * i) - 2) : ℤ) = 856 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h2
  have h3 := cfa1 ((24 + 4 * i) - 3) (i + 1) e3
  have q3 : (2 : ℤ) * (a ((24 + 4 * i) - 3) : ℤ) = 704 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h3
  have h4 := cfa0 ((24 + 4 * i) - 4) (i + 1) e4
  have q4 : (2 : ℤ) * (a ((24 + 4 * i) - 4) : ℤ) = 680 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h4
  have h5 := cfa3 ((24 + 4 * i) - 5) i e5
  have q5 : (2 : ℤ) * (a ((24 + 4 * i) - 5) : ℤ) = 864 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
    exact_mod_cast h5
  have h6 := cfa2 ((24 + 4 * i) - 6) i e6
  have q6 : (2 : ℤ) * (a ((24 + 4 * i) - 6) : ℤ) = 856 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
    exact_mod_cast h6
  have h7 := cfa1 ((24 + 4 * i) - 7) i e7
  have q7 : (2 : ℤ) * (a ((24 + 4 * i) - 7) : ℤ) = 704 + 304 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
    exact_mod_cast h7
  have key : (2 : ℤ) * ((a (24 + 4 * i)) - (a ((24 + 4 * i) - 1) + a ((24 + 4 * i) - 2) - a ((24 + 4 * i) - 3) + a ((24 + 4 * i) - 4) - a ((24 + 4 * i) - 5) - a ((24 + 4 * i) - 6) + a ((24 + 4 * i) - 7))) = 0 := by
    try push_cast
    linear_combination (1) * q0 + (-1) * q1 + (-1) * q2 + (1) * q3 + (-1) * q4 + (1) * q5 + (1) * q6 + (-1) * q7
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (by norm_num))

theorem recD1_1 (i : ℕ) :
    a (25 + 4 * i) = a ((25 + 4 * i) - 1) + a ((25 + 4 * i) - 2) - a ((25 + 4 * i) - 3) + a ((25 + 4 * i) - 4) - a ((25 + 4 * i) - 5) - a ((25 + 4 * i) - 6) + a ((25 + 4 * i) - 7) := by
  have e7 : (25 + 4 * i) - 7 = 18 + 4 * i := by omega
  have e6 : (25 + 4 * i) - 6 = 19 + 4 * i := by omega
  have e5 : (25 + 4 * i) - 5 = 16 + 4 * (i + 1) := by omega
  have e4 : (25 + 4 * i) - 4 = 17 + 4 * (i + 1) := by omega
  have e3 : (25 + 4 * i) - 3 = 18 + 4 * (i + 1) := by omega
  have e2 : (25 + 4 * i) - 2 = 19 + 4 * (i + 1) := by omega
  have e1 : (25 + 4 * i) - 1 = 16 + 4 * (i + 2) := by omega
  have e0 : (25 + 4 * i) = 17 + 4 * (i + 2) := by omega
  have h0 := cfa1 ((25 + 4 * i)) (i + 2) e0
  have q0 : (2 : ℤ) * (a ((25 + 4 * i)) : ℤ) = 704 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h0
  have h1 := cfa0 ((25 + 4 * i) - 1) (i + 2) e1
  have q1 : (2 : ℤ) * (a ((25 + 4 * i) - 1) : ℤ) = 680 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h1
  have h2 := cfa3 ((25 + 4 * i) - 2) (i + 1) e2
  have q2 : (2 : ℤ) * (a ((25 + 4 * i) - 2) : ℤ) = 864 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h2
  have h3 := cfa2 ((25 + 4 * i) - 3) (i + 1) e3
  have q3 : (2 : ℤ) * (a ((25 + 4 * i) - 3) : ℤ) = 856 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h3
  have h4 := cfa1 ((25 + 4 * i) - 4) (i + 1) e4
  have q4 : (2 : ℤ) * (a ((25 + 4 * i) - 4) : ℤ) = 704 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h4
  have h5 := cfa0 ((25 + 4 * i) - 5) (i + 1) e5
  have q5 : (2 : ℤ) * (a ((25 + 4 * i) - 5) : ℤ) = 680 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h5
  have h6 := cfa3 ((25 + 4 * i) - 6) i e6
  have q6 : (2 : ℤ) * (a ((25 + 4 * i) - 6) : ℤ) = 864 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
    exact_mod_cast h6
  have h7 := cfa2 ((25 + 4 * i) - 7) i e7
  have q7 : (2 : ℤ) * (a ((25 + 4 * i) - 7) : ℤ) = 856 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
    exact_mod_cast h7
  have key : (2 : ℤ) * ((a (25 + 4 * i)) - (a ((25 + 4 * i) - 1) + a ((25 + 4 * i) - 2) - a ((25 + 4 * i) - 3) + a ((25 + 4 * i) - 4) - a ((25 + 4 * i) - 5) - a ((25 + 4 * i) - 6) + a ((25 + 4 * i) - 7))) = 0 := by
    try push_cast
    linear_combination (1) * q0 + (-1) * q1 + (-1) * q2 + (1) * q3 + (-1) * q4 + (1) * q5 + (1) * q6 + (-1) * q7
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (by norm_num))

theorem recD1_2 (i : ℕ) :
    a (26 + 4 * i) = a ((26 + 4 * i) - 1) + a ((26 + 4 * i) - 2) - a ((26 + 4 * i) - 3) + a ((26 + 4 * i) - 4) - a ((26 + 4 * i) - 5) - a ((26 + 4 * i) - 6) + a ((26 + 4 * i) - 7) := by
  have e7 : (26 + 4 * i) - 7 = 19 + 4 * i := by omega
  have e6 : (26 + 4 * i) - 6 = 16 + 4 * (i + 1) := by omega
  have e5 : (26 + 4 * i) - 5 = 17 + 4 * (i + 1) := by omega
  have e4 : (26 + 4 * i) - 4 = 18 + 4 * (i + 1) := by omega
  have e3 : (26 + 4 * i) - 3 = 19 + 4 * (i + 1) := by omega
  have e2 : (26 + 4 * i) - 2 = 16 + 4 * (i + 2) := by omega
  have e1 : (26 + 4 * i) - 1 = 17 + 4 * (i + 2) := by omega
  have e0 : (26 + 4 * i) = 18 + 4 * (i + 2) := by omega
  have h0 := cfa2 ((26 + 4 * i)) (i + 2) e0
  have q0 : (2 : ℤ) * (a ((26 + 4 * i)) : ℤ) = 856 + 336 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h0
  have h1 := cfa1 ((26 + 4 * i) - 1) (i + 2) e1
  have q1 : (2 : ℤ) * (a ((26 + 4 * i) - 1) : ℤ) = 704 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h1
  have h2 := cfa0 ((26 + 4 * i) - 2) (i + 2) e2
  have q2 : (2 : ℤ) * (a ((26 + 4 * i) - 2) : ℤ) = 680 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h2
  have h3 := cfa3 ((26 + 4 * i) - 3) (i + 1) e3
  have q3 : (2 : ℤ) * (a ((26 + 4 * i) - 3) : ℤ) = 864 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h3
  have h4 := cfa2 ((26 + 4 * i) - 4) (i + 1) e4
  have q4 : (2 : ℤ) * (a ((26 + 4 * i) - 4) : ℤ) = 856 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h4
  have h5 := cfa1 ((26 + 4 * i) - 5) (i + 1) e5
  have q5 : (2 : ℤ) * (a ((26 + 4 * i) - 5) : ℤ) = 704 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h5
  have h6 := cfa0 ((26 + 4 * i) - 6) (i + 1) e6
  have q6 : (2 : ℤ) * (a ((26 + 4 * i) - 6) : ℤ) = 680 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h6
  have h7 := cfa3 ((26 + 4 * i) - 7) i e7
  have q7 : (2 : ℤ) * (a ((26 + 4 * i) - 7) : ℤ) = 864 + 336 * (i : ℤ) + 32 * (i : ℤ) ^ 2 := by
    exact_mod_cast h7
  have key : (2 : ℤ) * ((a (26 + 4 * i)) - (a ((26 + 4 * i) - 1) + a ((26 + 4 * i) - 2) - a ((26 + 4 * i) - 3) + a ((26 + 4 * i) - 4) - a ((26 + 4 * i) - 5) - a ((26 + 4 * i) - 6) + a ((26 + 4 * i) - 7))) = 0 := by
    try push_cast
    linear_combination (1) * q0 + (-1) * q1 + (-1) * q2 + (1) * q3 + (-1) * q4 + (1) * q5 + (1) * q6 + (-1) * q7
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (by norm_num))

theorem recD1_3 (i : ℕ) :
    a (27 + 4 * i) = a ((27 + 4 * i) - 1) + a ((27 + 4 * i) - 2) - a ((27 + 4 * i) - 3) + a ((27 + 4 * i) - 4) - a ((27 + 4 * i) - 5) - a ((27 + 4 * i) - 6) + a ((27 + 4 * i) - 7) := by
  have e7 : (27 + 4 * i) - 7 = 16 + 4 * (i + 1) := by omega
  have e6 : (27 + 4 * i) - 6 = 17 + 4 * (i + 1) := by omega
  have e5 : (27 + 4 * i) - 5 = 18 + 4 * (i + 1) := by omega
  have e4 : (27 + 4 * i) - 4 = 19 + 4 * (i + 1) := by omega
  have e3 : (27 + 4 * i) - 3 = 16 + 4 * (i + 2) := by omega
  have e2 : (27 + 4 * i) - 2 = 17 + 4 * (i + 2) := by omega
  have e1 : (27 + 4 * i) - 1 = 18 + 4 * (i + 2) := by omega
  have e0 : (27 + 4 * i) = 19 + 4 * (i + 2) := by omega
  have h0 := cfa3 ((27 + 4 * i)) (i + 2) e0
  have q0 : (2 : ℤ) * (a ((27 + 4 * i)) : ℤ) = 864 + 336 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h0
  have h1 := cfa2 ((27 + 4 * i) - 1) (i + 2) e1
  have q1 : (2 : ℤ) * (a ((27 + 4 * i) - 1) : ℤ) = 856 + 336 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h1
  have h2 := cfa1 ((27 + 4 * i) - 2) (i + 2) e2
  have q2 : (2 : ℤ) * (a ((27 + 4 * i) - 2) : ℤ) = 704 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h2
  have h3 := cfa0 ((27 + 4 * i) - 3) (i + 2) e3
  have q3 : (2 : ℤ) * (a ((27 + 4 * i) - 3) : ℤ) = 680 + 304 * ((i : ℤ) + 2) + 32 * ((i : ℤ) + 2) ^ 2 := by
    exact_mod_cast h3
  have h4 := cfa3 ((27 + 4 * i) - 4) (i + 1) e4
  have q4 : (2 : ℤ) * (a ((27 + 4 * i) - 4) : ℤ) = 864 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h4
  have h5 := cfa2 ((27 + 4 * i) - 5) (i + 1) e5
  have q5 : (2 : ℤ) * (a ((27 + 4 * i) - 5) : ℤ) = 856 + 336 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h5
  have h6 := cfa1 ((27 + 4 * i) - 6) (i + 1) e6
  have q6 : (2 : ℤ) * (a ((27 + 4 * i) - 6) : ℤ) = 704 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h6
  have h7 := cfa0 ((27 + 4 * i) - 7) (i + 1) e7
  have q7 : (2 : ℤ) * (a ((27 + 4 * i) - 7) : ℤ) = 680 + 304 * ((i : ℤ) + 1) + 32 * ((i : ℤ) + 1) ^ 2 := by
    exact_mod_cast h7
  have key : (2 : ℤ) * ((a (27 + 4 * i)) - (a ((27 + 4 * i) - 1) + a ((27 + 4 * i) - 2) - a ((27 + 4 * i) - 3) + a ((27 + 4 * i) - 4) - a ((27 + 4 * i) - 5) - a ((27 + 4 * i) - 6) + a ((27 + 4 * i) - 7))) = 0 := by
    try push_cast
    linear_combination (1) * q0 + (-1) * q1 + (-1) * q2 + (1) * q3 + (-1) * q4 + (1) * q5 + (1) * q6 + (-1) * q7
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (by norm_num))

theorem recD1 : ∀ n : ℕ, 13 ≤ n → a n = a (n - 1) + a (n - 2) - a (n - 3) + a (n - 4) - a (n - 5) - a (n - 6) + a (n - 7) := by
  intro n h1
  by_cases hbig : 24 ≤ n
  · rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with hr | hr | hr | hr
    · obtain ⟨i, rfl⟩ : ∃ i, n = 24 + 4 * i := ⟨(n - 24) / 4, by omega⟩
      exact recD1_0 i
    · obtain ⟨i, rfl⟩ : ∃ i, n = 25 + 4 * i := ⟨(n - 25) / 4, by omega⟩
      exact recD1_1 i
    · obtain ⟨i, rfl⟩ : ∃ i, n = 26 + 4 * i := ⟨(n - 26) / 4, by omega⟩
      exact recD1_2 i
    · obtain ⟨i, rfl⟩ : ∃ i, n = 27 + 4 * i := ⟨(n - 27) / 4, by omega⟩
      exact recD1_3 i
  · have hlt : n < 24 := by omega
    rcases (show n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10, va11, va12, va13, va14, va15, va16, va17, va18, va19, va20, va21, va22, va23]

theorem gf_main1 : PowerSeries.mk a * (((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2))) =
      (1 + 4 * X + 6 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 6 * X ^ 6 - 12 * X ^ 7 - X ^ 8 + 4 * X ^ 9 + 4 * X ^ 10 - 4 * X ^ 12 : PowerSeries ℤ) := by
  have hL : PowerSeries.mk a * (((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2))) =
      PowerSeries.mk a * X ^ 0 - PowerSeries.mk a * X ^ 1 - PowerSeries.mk a * X ^ 2 + PowerSeries.mk a * X ^ 3 - PowerSeries.mk a * X ^ 4 + PowerSeries.mk a * X ^ 5 + PowerSeries.mk a * X ^ 6 - PowerSeries.mk a * X ^ 7 := by
    ring
  have hR : ((1 + 4 * X + 6 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 6 * X ^ 6 - 12 * X ^ 7 - X ^ 8 + 4 * X ^ 9 + 4 * X ^ 10 - 4 * X ^ 12 : PowerSeries ℤ) : PowerSeries ℤ) =
      PowerSeries.C (R := ℤ) 1 * X ^ 0 + PowerSeries.C (R := ℤ) 4 * X ^ 1 + PowerSeries.C (R := ℤ) 6 * X ^ 2 + PowerSeries.C (R := ℤ) 4 * X ^ 3 + PowerSeries.C (R := ℤ) 4 * X ^ 4 + PowerSeries.C (R := ℤ) 6 * X ^ 6 - PowerSeries.C (R := ℤ) 12 * X ^ 7 - PowerSeries.C (R := ℤ) 1 * X ^ 8 + PowerSeries.C (R := ℤ) 4 * X ^ 9 + PowerSeries.C (R := ℤ) 4 * X ^ 10 - PowerSeries.C (R := ℤ) 4 * X ^ 12 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 13 with h | h
  · interval_cases n <;> norm_num [va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10, va11, va12, va13, va14, va15, va16, va17, va18, va19, va20, va21, va22, va23]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have c0 : m + 13 ≠ 0 := by omega
    have c1 : m + 13 ≠ 1 := by omega
    have c2 : m + 13 ≠ 2 := by omega
    have c3 : m + 13 ≠ 3 := by omega
    have c4 : m + 13 ≠ 4 := by omega
    have c6 : m + 13 ≠ 6 := by omega
    have c7 : m + 13 ≠ 7 := by omega
    have c8 : m + 13 ≠ 8 := by omega
    have c9 : m + 13 ≠ 9 := by omega
    have c10 : m + 13 ≠ 10 := by omega
    have c12 : m + 13 ≠ 12 := by omega
    have d0 : 0 ≤ m + 13 := by omega
    have d1 : 1 ≤ m + 13 := by omega
    have d2 : 2 ≤ m + 13 := by omega
    have d3 : 3 ≤ m + 13 := by omega
    have d4 : 4 ≤ m + 13 := by omega
    have d5 : 5 ≤ m + 13 := by omega
    have d6 : 6 ≤ m + 13 := by omega
    have d7 : 7 ≤ m + 13 := by omega
    have hr := recD1 (m + 13) (by omega)
    simp only [c0, c1, c2, c3, c4, c6, c7, c8, c9, c10, c12, d0, d1, d2, d3, d4, d5, d6, d7, ↓reduceIte, Nat.sub_zero,
      mul_zero, add_zero, sub_zero, zero_add, zero_sub, neg_zero]
    linarith [hr]

end CAC62c

theorem OMA.solution : type_of% @OMA.S_oeis_a270079_c2.main :=
  ⟨CAC62c.cl0, CAC62c.gf_main1⟩
