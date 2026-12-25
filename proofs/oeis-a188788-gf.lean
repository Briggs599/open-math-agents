import OMAStatements.S_oeis_a188788_gf
import Mathlib

namespace OMA.P_a188788_gf

open OMA.S_oeis_a188788_gf PowerSeries

/-- Cells of `(Fin n)^4`, as functions, are neighbours when they differ by one in exactly one
coordinate. -/
def GridAdj {n : ℕ} (u v : Fin 4 → Fin n) : Prop :=
  ∑ i, ((u i : ℤ) - (v i : ℤ)).natAbs = 1

/-- The walk count with cells written as functions `Fin 4 → Fin n`. -/
noncomputable def a0 (n : ℕ) : ℕ :=
  Nat.card {w : Fin 5 → (Fin 4 → Fin n) //
    Function.Injective w ∧ ∀ i : Fin 4, GridAdj (w i.castSucc) (w i.succ)}

/-- Direction `d : Fin 8` is a unit step along axis `d / 2`, forwards when `d` is even. -/
def dv (d : Fin 8) (i : Fin 4) : ℤ :=
  if d.val / 2 = i.val then (if d.val % 2 = 0 then 1 else -1) else 0

/-- Position after `k` of the moves `m`, starting from the origin. -/
def ps (m : Fin 4 → Fin 8) (k : Fin 5) (i : Fin 4) : ℤ :=
  ∑ j : Fin 4, if j.val < k.val then dv (m j) i else 0

def lo (m : Fin 4 → Fin 8) (i : Fin 4) : ℤ :=
  min (min (min (min (ps m 0 i) (ps m 1 i)) (ps m 2 i)) (ps m 3 i)) (ps m 4 i)

def hi (m : Fin 4 → Fin 8) (i : Fin 4) : ℤ :=
  max (max (max (max (ps m 0 i) (ps m 1 i)) (ps m 2 i)) (ps m 3 i)) (ps m 4 i)

/-- Extent of the move sequence along axis `i`. -/
def sp (m : Fin 4 → Fin 8) (i : Fin 4) : ℕ := (hi m i - lo m i).toNat

/-- Number of placements in the box `(Fin n)^4` of the walk with moves `m` (zero unless the
walk is self-avoiding). -/
def G (n : ℕ) (m : Fin 4 → Fin 8) : ℕ :=
  if Function.Injective (ps m) then ∏ i, (n - sp m i) else 0

def F (n : ℕ) : ℕ := ∑ m, G n m

lemma fin5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide

lemma fin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

lemma ps_zero (m : Fin 4 → Fin 8) (i : Fin 4) : ps m 0 i = 0 := by
  simp [ps]

lemma ps_succ (m : Fin 4 → Fin 8) (k : Fin 4) (i : Fin 4) :
    ps m k.succ i = ps m k.castSucc i + dv (m k) i := by
  simp only [ps, Fin.val_succ, Fin.val_castSucc, Fin.sum_univ_four]
  rcases fin4 k with rfl | rfl | rfl | rfl <;> simp +decide

lemma dv_bound : ∀ d : Fin 8, ∀ i : Fin 4, -1 ≤ dv d i ∧ dv d i ≤ 1 := by decide +kernel

lemma dv_norm : ∀ d : Fin 8,
    (dv d 0).natAbs + (dv d 1).natAbs + (dv d 2).natAbs + (dv d 3).natAbs = 1 := by decide +kernel

lemma dv_inj : ∀ d d' : Fin 8, (∀ i, dv d i = dv d' i) → d = d' := by decide +kernel

lemma ps_steps (m : Fin 4 → Fin 8) (i : Fin 4) :
    ps m 0 i = 0 ∧ ps m 1 i = ps m 0 i + dv (m 0) i ∧ ps m 2 i = ps m 1 i + dv (m 1) i ∧
      ps m 3 i = ps m 2 i + dv (m 2) i ∧ ps m 4 i = ps m 3 i + dv (m 3) i :=
  ⟨ps_zero m i, ps_succ m 0 i, ps_succ m 1 i, ps_succ m 2 i, ps_succ m 3 i⟩

lemma lo_le (m : Fin 4 → Fin 8) (i : Fin 4) (k : Fin 5) :
    lo m i ≤ ps m k i ∧ ps m k i ≤ hi m i := by
  rcases fin5 k with rfl | rfl | rfl | rfl | rfl <;> simp only [lo, hi] <;> omega

lemma lo_nonpos (m : Fin 4 → Fin 8) (i : Fin 4) : lo m i ≤ 0 := by
  have h := (lo_le m i 0).1
  rw [ps_zero] at h
  exact h

lemma hi_nonneg (m : Fin 4 → Fin 8) (i : Fin 4) : 0 ≤ hi m i := by
  have h := (lo_le m i 0).2
  rw [ps_zero] at h
  exact h

lemma sp_le (m : Fin 4 → Fin 8) (i : Fin 4) : sp m i ≤ 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ps_steps m i
  have b0 := dv_bound (m 0) i
  have b1 := dv_bound (m 1) i
  have b2 := dv_bound (m 2) i
  have b3 := dv_bound (m 3) i
  simp only [sp, lo, hi]
  omega

/-! ### Unit steps of the grid -/

def dirZ (x : Fin 4 → ℤ) : Fin 8 :=
  if 0 < x 0 then 0 else if x 0 < 0 then 1 else if 0 < x 1 then 2 else if x 1 < 0 then 3 else
  if 0 < x 2 then 4 else if x 2 < 0 then 5 else if 0 < x 3 then 6 else 7

lemma dirZ_spec (x : Fin 4 → ℤ)
    (h : (x 0).natAbs + (x 1).natAbs + (x 2).natAbs + (x 3).natAbs = 1) (i : Fin 4) :
    x i = dv (dirZ x) i := by
  unfold dirZ
  rcases fin4 i with rfl | rfl | rfl | rfl <;> split_ifs <;> simp +decide [dv] <;> omega

def dirOf {n : ℕ} (u v : Fin 4 → Fin n) : Fin 8 := dirZ (fun i => (v i : ℤ) - (u i : ℤ))

lemma dirOf_spec {n : ℕ} {u v : Fin 4 → Fin n} (h : GridAdj u v) (i : Fin 4) :
    (v i : ℤ) = (u i : ℤ) + dv (dirOf u v) i := by
  have h' : ((fun i => (v i : ℤ) - (u i : ℤ)) 0).natAbs + ((fun i => (v i : ℤ) - (u i : ℤ)) 1).natAbs +
      ((fun i => (v i : ℤ) - (u i : ℤ)) 2).natAbs + ((fun i => (v i : ℤ) - (u i : ℤ)) 3).natAbs = 1 := by
    unfold GridAdj at h
    rw [Fin.sum_univ_four] at h
    try dsimp only
    omega
  have e := dirZ_spec (fun i => (v i : ℤ) - (u i : ℤ)) h' i
  try dsimp only at e
  unfold dirOf
  omega

lemma adj_of_dv {n : ℕ} {u v : Fin 4 → Fin n} (d : Fin 8)
    (h : ∀ i, (v i : ℤ) = (u i : ℤ) + dv d i) : GridAdj u v := by
  unfold GridAdj
  rw [Fin.sum_univ_four, h 0, h 1, h 2, h 3]
  have := dv_norm d
  omega

/-! ### Walks as a start cell and a move sequence -/

abbrev W5 (n : ℕ) := {w : Fin 5 → (Fin 4 → Fin n) //
    Function.Injective w ∧ ∀ i : Fin 4, GridAdj (w i.castSucc) (w i.succ)}

def mv {n : ℕ} (w : Fin 5 → Fin 4 → Fin n) : Fin 4 → Fin 8 :=
  fun k => dirOf (w k.castSucc) (w k.succ)

lemma walk_pos {n : ℕ} (w : Fin 5 → Fin 4 → Fin n)
    (hw : ∀ i : Fin 4, GridAdj (w i.castSucc) (w i.succ)) (k : Fin 5) (i : Fin 4) :
    (w k i : ℤ) = (w 0 i : ℤ) + ps (mv w) k i := by
  induction k using Fin.induction with
  | zero =>
    show (w 0 i : ℤ) = (w 0 i : ℤ) + ps (mv w) 0 i
    rw [ps_zero, add_zero]
  | succ k ih =>
    rw [ps_succ, dirOf_spec (hw k) i, ih]
    simp only [mv]
    ring

def Fits (n : ℕ) (m : Fin 4 → Fin 8) (s : Fin 4 → Fin n) : Prop :=
  ∀ i, 0 ≤ (s i : ℤ) + lo m i ∧ (s i : ℤ) + hi m i < n

instance (n : ℕ) (m : Fin 4 → Fin 8) (s : Fin 4 → Fin n) : Decidable (Fits n m s) := by
  unfold Fits
  infer_instance

abbrev T (n : ℕ) :=
  {p : (Fin 4 → Fin 8) × (Fin 4 → Fin n) // Function.Injective (ps p.1) ∧ Fits n p.1 p.2}

def toT {n : ℕ} (w : W5 n) : T n :=
  ⟨(mv w.1, w.1 0), by
    constructor
    · intro a b hab
      dsimp only at hab
      apply w.2.1
      funext i
      apply Fin.ext
      have h1 := walk_pos w.1 w.2.2 a i
      have h2 := walk_pos w.1 w.2.2 b i
      have h3 := congrFun hab i
      omega
    · intro i
      dsimp only
      have e0 := walk_pos w.1 w.2.2 0 i
      have e1 := walk_pos w.1 w.2.2 1 i
      have e2 := walk_pos w.1 w.2.2 2 i
      have e3 := walk_pos w.1 w.2.2 3 i
      have e4 := walk_pos w.1 w.2.2 4 i
      have b0 := (w.1 0 i).isLt
      have b1 := (w.1 1 i).isLt
      have b2 := (w.1 2 i).isLt
      have b3 := (w.1 3 i).isLt
      have b4 := (w.1 4 i).isLt
      simp only [lo, hi]
      omega⟩

def ofT {n : ℕ} (p : T n) : W5 n :=
  ⟨fun k i => ⟨((p.1.2 i : ℤ) + ps p.1.1 k i).toNat, by
      have h := p.2.2 i
      have h' := lo_le p.1.1 i k
      omega⟩, by
    constructor
    · intro a b hab
      apply p.2.1
      funext i
      have h := congrArg (fun f => ((f i : Fin n) : ℕ)) hab
      dsimp only at h
      have h1 := p.2.2 i
      have la := lo_le p.1.1 i a
      have lb := lo_le p.1.1 i b
      omega
    · intro k
      apply adj_of_dv (p.1.1 k)
      intro i
      have h1 := p.2.2 i
      have la := lo_le p.1.1 i k.castSucc
      have lb := lo_le p.1.1 i k.succ
      have hs := ps_succ p.1.1 k i
      dsimp only
      omega⟩

def walkEquiv (n : ℕ) : W5 n ≃ T n where
  toFun := toT
  invFun := ofT
  left_inv w := by
    apply Subtype.ext
    funext k i
    apply Fin.ext
    show ((w.1 0 i : ℤ) + ps (mv w.1) k i).toNat = (w.1 k i : ℕ)
    rw [← walk_pos w.1 w.2.2 k i]
    simp
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · funext k
      apply dv_inj
      intro i
      have h := dirOf_spec ((ofT p).2.2 k) i
      show dv (dirOf ((ofT p).1 k.castSucc) ((ofT p).1 k.succ)) i = dv (p.1.1 k) i
      dsimp only [ofT] at h ⊢
      have h1 := p.2.2 i
      have la := lo_le p.1.1 i k.castSucc
      have lb := lo_le p.1.1 i k.succ
      have hs := ps_succ p.1.1 k i
      omega
    · funext i
      apply Fin.ext
      show ((p.1.2 i : ℤ) + ps p.1.1 0 i).toNat = (p.1.2 i : ℕ)
      rw [ps_zero, add_zero]
      simp

/-! ### Counting placements -/

lemma card_1d (n : ℕ) (a b : ℤ) (ha : a ≤ 0) (hb : 0 ≤ b) :
    Fintype.card {x : Fin n // 0 ≤ (x : ℤ) + a ∧ (x : ℤ) + b < n} = n - (b - a).toNat := by
  have e : {x : Fin n // 0 ≤ (x : ℤ) + a ∧ (x : ℤ) + b < n} ≃
      {y : ℕ // y ∈ Finset.Ico (-a).toNat (n - b.toNat)} :=
    { toFun := fun x => ⟨x.1.val, by
        have h1 := x.2
        have h2 := x.1.isLt
        simp only [Finset.mem_Ico]
        omega⟩
      invFun := fun y => ⟨⟨y.1, by
          have h := y.2
          simp only [Finset.mem_Ico] at h
          omega⟩, by
        have h := y.2
        simp only [Finset.mem_Ico] at h
        show 0 ≤ ((y.1 : ℕ) : ℤ) + a ∧ ((y.1 : ℕ) : ℤ) + b < n
        omega⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Nat.card_Ico]
  omega

lemma fits_card (n : ℕ) (m : Fin 4 → Fin 8) :
    Fintype.card {s : Fin 4 → Fin n // Fits n m s} = ∏ i, (n - sp m i) := by
  have e1 : {s : Fin 4 → Fin n // Fits n m s} ≃
      {s : Fin 4 → Fin n // ∀ i, 0 ≤ ((s i : Fin n) : ℤ) + lo m i ∧ ((s i : Fin n) : ℤ) + hi m i < n} :=
    Equiv.subtypeEquivRight fun s => Iff.rfl
  have e2 : {s : Fin 4 → Fin n // ∀ i, 0 ≤ ((s i : Fin n) : ℤ) + lo m i ∧ ((s i : Fin n) : ℤ) + hi m i < n} ≃
      ∀ i, {x : Fin n // 0 ≤ (x : ℤ) + lo m i ∧ (x : ℤ) + hi m i < n} :=
    Equiv.subtypePiEquivPi (p := fun i (x : Fin n) => 0 ≤ (x : ℤ) + lo m i ∧ (x : ℤ) + hi m i < n)
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_1d n _ _ (lo_nonpos m i) (hi_nonneg m i)

lemma card_fiber (n : ℕ) (m : Fin 4 → Fin 8) :
    Fintype.card {s : Fin 4 → Fin n // Function.Injective (ps m) ∧ Fits n m s} = G n m := by
  unfold G
  split_ifs with h
  · rw [← fits_card n m]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun s => by simp [h])
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun s => h s.2.1⟩

lemma a0_eq_F (n : ℕ) : a0 n = F n := by
  calc a0 n = Nat.card (W5 n) := rfl
    _ = Nat.card (T n) := Nat.card_congr (walkEquiv n)
    _ = Nat.card (Σ m : Fin 4 → Fin 8,
          {s : Fin 4 → Fin n // Function.Injective (ps m) ∧ Fits n m s}) :=
        Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
          fun m s => Function.Injective (ps m) ∧ Fits n m s)
    _ = Fintype.card (Σ m : Fin 4 → Fin 8,
          {s : Fin 4 → Fin n // Function.Injective (ps m) ∧ Fits n m s}) :=
        Nat.card_eq_fintype_card
    _ = ∑ m, Fintype.card {s : Fin 4 → Fin n // Function.Injective (ps m) ∧ Fits n m s} :=
        Fintype.card_sigma
    _ = F n := Finset.sum_congr rfl fun m _ => card_fiber n m

/-! ### Values and the recurrence -/

def e4 : (Fin 4 → Fin 8) ≃ Fin 8 × Fin 8 × Fin 8 × Fin 8 where
  toFun m := (m 0, m 1, m 2, m 3)
  invFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  left_inv m := by
    funext i
    rcases fin4 i with rfl | rfl | rfl | rfl <;> rfl
  right_inv t := rfl

/-! Cheap natural-number form of `G`, for kernel evaluation. -/

def mvq (a i x : ℕ) : ℕ := if a / 2 = i then (if a % 2 = 0 then x + 1 else x - 1) else x

/-- Coordinate `i` (shifted by 4) after `k` moves. -/
def Q (m : Fin 4 → Fin 8) : ℕ → ℕ → ℕ
  | 0, _ => 4
  | 1, i => mvq (m 0).val i 4
  | 2, i => mvq (m 1).val i (mvq (m 0).val i 4)
  | 3, i => mvq (m 2).val i (mvq (m 1).val i (mvq (m 0).val i 4))
  | _, i => mvq (m 3).val i (mvq (m 2).val i (mvq (m 1).val i (mvq (m 0).val i 4)))

def cd (m : Fin 4 → Fin 8) (k : ℕ) : ℕ := Q m k 0 + 9 * Q m k 1 + 81 * Q m k 2 + 729 * Q m k 3

def inj5 (f : Fin 5 → ℕ) : Prop :=
  f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 0 ≠ f 4 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3 ∧ f 1 ≠ f 4 ∧
    f 2 ≠ f 3 ∧ f 2 ≠ f 4 ∧ f 3 ≠ f 4

instance (f : Fin 5 → ℕ) : Decidable (inj5 f) :=
  inferInstanceAs (Decidable (f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 0 ≠ f 4 ∧ f 1 ≠ f 2 ∧
    f 1 ≠ f 3 ∧ f 1 ≠ f 4 ∧ f 2 ≠ f 3 ∧ f 2 ≠ f 4 ∧ f 3 ≠ f 4))

def spc (m : Fin 4 → Fin 8) (i : ℕ) : ℕ :=
  max (max (max (max (Q m 0 i) (Q m 1 i)) (Q m 2 i)) (Q m 3 i)) (Q m 4 i) -
    min (min (min (min (Q m 0 i) (Q m 1 i)) (Q m 2 i)) (Q m 3 i)) (Q m 4 i)

def Gc (n : ℕ) (m : Fin 4 → Fin 8) : ℕ :=
  if inj5 (fun k => cd m k.val) then
    (n - spc m 0) * (n - spc m 1) * (n - spc m 2) * (n - spc m 3) else 0

lemma mvq_spec (d : Fin 8) (i : Fin 4) (x : ℕ) (hx : 1 ≤ x) :
    (mvq d.val i.val x : ℤ) = x + dv d i := by
  unfold mvq dv
  by_cases h1 : d.val / 2 = i.val <;> by_cases h2 : d.val % 2 = 0 <;>
    simp only [h1, h2, if_true, if_false] <;> omega

lemma Q_ps (m : Fin 4 → Fin 8) (i : Fin 4) :
    (Q m 0 i.val : ℤ) = 4 + ps m 0 i ∧ (Q m 1 i.val : ℤ) = 4 + ps m 1 i ∧
      (Q m 2 i.val : ℤ) = 4 + ps m 2 i ∧ (Q m 3 i.val : ℤ) = 4 + ps m 3 i ∧
      (Q m 4 i.val : ℤ) = 4 + ps m 4 i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ps_steps m i
  have b0 := dv_bound (m 0) i
  have b1 := dv_bound (m 1) i
  have b2 := dv_bound (m 2) i
  have b3 := dv_bound (m 3) i
  have q0 : Q m 0 i.val = 4 := rfl
  have q1 : (Q m 1 i.val : ℤ) = ((4 : ℕ) : ℤ) + dv (m 0) i := mvq_spec (m 0) i 4 (by norm_num)
  have q2 : (Q m 2 i.val : ℤ) = (Q m 1 i.val : ℤ) + dv (m 1) i :=
    mvq_spec (m 1) i (Q m 1 i.val) (by omega)
  have q3 : (Q m 3 i.val : ℤ) = (Q m 2 i.val : ℤ) + dv (m 2) i :=
    mvq_spec (m 2) i (Q m 2 i.val) (by omega)
  have q4 : (Q m 4 i.val : ℤ) = (Q m 3 i.val : ℤ) + dv (m 3) i :=
    mvq_spec (m 3) i (Q m 3 i.val) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma ps_bd (m : Fin 4 → Fin 8) (k : Fin 5) (i : Fin 4) : -4 ≤ ps m k i ∧ ps m k i ≤ 4 := by
  have h1 := lo_le m i k
  have h2 := lo_nonpos m i
  have h3 := hi_nonneg m i
  have h4 := sp_le m i
  simp only [sp] at h4
  omega

lemma cd_iff (m : Fin 4 → Fin 8) (a b : Fin 5) : cd m a.val = cd m b.val ↔ ps m a = ps m b := by
  have hq : ∀ (k : Fin 5) (i : Fin 4), (Q m k.val i.val : ℤ) = 4 + ps m k i := by
    intro k i
    obtain ⟨q0, q1, q2, q3, q4⟩ := Q_ps m i
    rcases fin5 k with rfl | rfl | rfl | rfl | rfl
    exacts [q0, q1, q2, q3, q4]
  have A0 : (Q m a.val 0 : ℤ) = 4 + ps m a 0 := hq a 0
  have A1 : (Q m a.val 1 : ℤ) = 4 + ps m a 1 := hq a 1
  have A2 : (Q m a.val 2 : ℤ) = 4 + ps m a 2 := hq a 2
  have A3 : (Q m a.val 3 : ℤ) = 4 + ps m a 3 := hq a 3
  have B0 : (Q m b.val 0 : ℤ) = 4 + ps m b 0 := hq b 0
  have B1 : (Q m b.val 1 : ℤ) = 4 + ps m b 1 := hq b 1
  have B2 : (Q m b.val 2 : ℤ) = 4 + ps m b 2 := hq b 2
  have B3 : (Q m b.val 3 : ℤ) = 4 + ps m b 3 := hq b 3
  have pa0 := ps_bd m a 0
  have pa1 := ps_bd m a 1
  have pa2 := ps_bd m a 2
  have pa3 := ps_bd m a 3
  have pb0 := ps_bd m b 0
  have pb1 := ps_bd m b 1
  have pb2 := ps_bd m b 2
  have pb3 := ps_bd m b 3
  constructor
  · intro e
    unfold cd at e
    funext i
    rcases fin4 i with rfl | rfl | rfl | rfl <;> omega
  · intro e
    unfold cd
    rw [e] at A0 A1 A2 A3
    omega

lemma inj5_iff (f : Fin 5 → ℕ) : Function.Injective f ↔ inj5 f := by
  constructor
  · intro h
    refine ⟨fun e => absurd (h e) (by decide), fun e => absurd (h e) (by decide),
      fun e => absurd (h e) (by decide), fun e => absurd (h e) (by decide),
      fun e => absurd (h e) (by decide), fun e => absurd (h e) (by decide),
      fun e => absurd (h e) (by decide), fun e => absurd (h e) (by decide),
      fun e => absurd (h e) (by decide), fun e => absurd (h e) (by decide)⟩
  · rintro ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ a b e
    rcases fin5 a with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5 b with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; omega)

lemma inj_iff (m : Fin 4 → Fin 8) :
    Function.Injective (ps m) ↔ inj5 (fun k => cd m k.val) := by
  rw [← inj5_iff]
  constructor
  · intro h a b e
    exact h ((cd_iff m a b).1 e)
  · intro h a b e
    exact h ((cd_iff m a b).2 e)

lemma sp_eq (m : Fin 4 → Fin 8) (i : Fin 4) : sp m i = spc m i.val := by
  obtain ⟨q0, q1, q2, q3, q4⟩ := Q_ps m i
  simp only [sp, lo, hi, spc]
  omega

lemma G_eq_Gc (n : ℕ) (m : Fin 4 → Fin 8) : G n m = Gc n m := by
  unfold G Gc
  by_cases h : Function.Injective (ps m)
  · have e0 : sp m 0 = spc m 0 := sp_eq m 0
    have e1 : sp m 1 = spc m 1 := sp_eq m 1
    have e2 : sp m 2 = spc m 2 := sp_eq m 2
    have e3 : sp m 3 = spc m 3 := sp_eq m 3
    rw [if_pos h, if_pos ((inj_iff m).1 h), Fin.prod_univ_four, e0, e1, e2, e3]
  · rw [if_neg h, if_neg (fun h' => h ((inj_iff m).2 h'))]

def H (n : ℕ) (a : Fin 8) : ℕ := ∑ t : Fin 8 × Fin 8 × Fin 8, Gc n ![a, t.1, t.2.1, t.2.2]

lemma F_split (n : ℕ) : F n = ∑ a : Fin 8, H n a := by
  calc F n = ∑ m, G n m := rfl
    _ = ∑ t : Fin 8 × Fin 8 × Fin 8 × Fin 8, Gc n ![t.1, t.2.1, t.2.2.1, t.2.2.2] :=
        Fintype.sum_equiv e4 _ _ fun m => by
          rw [G_eq_Gc]
          exact congrArg (Gc n) (e4.left_inv m).symm
    _ = ∑ a : Fin 8, H n a := Fintype.sum_prod_type _

lemma H_1_0 : H 1 0 = 0 := by decide +kernel
lemma H_1_1 : H 1 1 = 0 := by decide +kernel
lemma H_1_2 : H 1 2 = 0 := by decide +kernel
lemma H_1_3 : H 1 3 = 0 := by decide +kernel
lemma H_1_4 : H 1 4 = 0 := by decide +kernel
lemma H_1_5 : H 1 5 = 0 := by decide +kernel
lemma H_1_6 : H 1 6 = 0 := by decide +kernel
lemma H_1_7 : H 1 7 = 0 := by decide +kernel

lemma H_2_0 : H 2 0 = 192 := by decide +kernel
lemma H_2_1 : H 2 1 = 192 := by decide +kernel
lemma H_2_2 : H 2 2 = 192 := by decide +kernel
lemma H_2_3 : H 2 3 = 192 := by decide +kernel
lemma H_2_4 : H 2 4 = 192 := by decide +kernel
lemma H_2_5 : H 2 5 = 192 := by decide +kernel
lemma H_2_6 : H 2 6 = 192 := by decide +kernel
lemma H_2_7 : H 2 7 = 192 := by decide +kernel

lemma H_3_0 : H 3 0 = 4926 := by decide +kernel
lemma H_3_1 : H 3 1 = 4926 := by decide +kernel
lemma H_3_2 : H 3 2 = 4926 := by decide +kernel
lemma H_3_3 : H 3 3 = 4926 := by decide +kernel
lemma H_3_4 : H 3 4 = 4926 := by decide +kernel
lemma H_3_5 : H 3 5 = 4926 := by decide +kernel
lemma H_3_6 : H 3 6 = 4926 := by decide +kernel
lemma H_3_7 : H 3 7 = 4926 := by decide +kernel

lemma H_4_0 : H 4 0 = 27216 := by decide +kernel
lemma H_4_1 : H 4 1 = 27216 := by decide +kernel
lemma H_4_2 : H 4 2 = 27216 := by decide +kernel
lemma H_4_3 : H 4 3 = 27216 := by decide +kernel
lemma H_4_4 : H 4 4 = 27216 := by decide +kernel
lemma H_4_5 : H 4 5 = 27216 := by decide +kernel
lemma H_4_6 : H 4 6 = 27216 := by decide +kernel
lemma H_4_7 : H 4 7 = 27216 := by decide +kernel

lemma H_5_0 : H 5 0 = 87863 := by decide +kernel
lemma H_5_1 : H 5 1 = 87863 := by decide +kernel
lemma H_5_2 : H 5 2 = 87863 := by decide +kernel
lemma H_5_3 : H 5 3 = 87863 := by decide +kernel
lemma H_5_4 : H 5 4 = 87863 := by decide +kernel
lemma H_5_5 : H 5 5 = 87863 := by decide +kernel
lemma H_5_6 : H 5 6 = 87863 := by decide +kernel
lemma H_5_7 : H 5 7 = 87863 := by decide +kernel

lemma H_6_0 : H 6 0 = 215760 := by decide +kernel
lemma H_6_1 : H 6 1 = 215760 := by decide +kernel
lemma H_6_2 : H 6 2 = 215760 := by decide +kernel
lemma H_6_3 : H 6 3 = 215760 := by decide +kernel
lemma H_6_4 : H 6 4 = 215760 := by decide +kernel
lemma H_6_5 : H 6 5 = 215760 := by decide +kernel
lemma H_6_6 : H 6 6 = 215760 := by decide +kernel
lemma H_6_7 : H 6 7 = 215760 := by decide +kernel

lemma H_7_0 : H 7 0 = 447915 := by decide +kernel
lemma H_7_1 : H 7 1 = 447915 := by decide +kernel
lemma H_7_2 : H 7 2 = 447915 := by decide +kernel
lemma H_7_3 : H 7 3 = 447915 := by decide +kernel
lemma H_7_4 : H 7 4 = 447915 := by decide +kernel
lemma H_7_5 : H 7 5 = 447915 := by decide +kernel
lemma H_7_6 : H 7 6 = 447915 := by decide +kernel
lemma H_7_7 : H 7 7 = 447915 := by decide +kernel

lemma H_8_0 : H 8 0 = 829424 := by decide +kernel
lemma H_8_1 : H 8 1 = 829424 := by decide +kernel
lemma H_8_2 : H 8 2 = 829424 := by decide +kernel
lemma H_8_3 : H 8 3 = 829424 := by decide +kernel
lemma H_8_4 : H 8 4 = 829424 := by decide +kernel
lemma H_8_5 : H 8 5 = 829424 := by decide +kernel
lemma H_8_6 : H 8 6 = 829424 := by decide +kernel
lemma H_8_7 : H 8 7 = 829424 := by decide +kernel

lemma F1 : F 1 = 0 := by
  rw [F_split, Fin.sum_univ_eight, H_1_0, H_1_1, H_1_2, H_1_3, H_1_4, H_1_5, H_1_6, H_1_7]

lemma F2 : F 2 = 1536 := by
  rw [F_split, Fin.sum_univ_eight, H_2_0, H_2_1, H_2_2, H_2_3, H_2_4, H_2_5, H_2_6, H_2_7]

lemma F3 : F 3 = 39408 := by
  rw [F_split, Fin.sum_univ_eight, H_3_0, H_3_1, H_3_2, H_3_3, H_3_4, H_3_5, H_3_6, H_3_7]

lemma F4 : F 4 = 217728 := by
  rw [F_split, Fin.sum_univ_eight, H_4_0, H_4_1, H_4_2, H_4_3, H_4_4, H_4_5, H_4_6, H_4_7]

lemma F5 : F 5 = 702904 := by
  rw [F_split, Fin.sum_univ_eight, H_5_0, H_5_1, H_5_2, H_5_3, H_5_4, H_5_5, H_5_6, H_5_7]

lemma F6 : F 6 = 1726080 := by
  rw [F_split, Fin.sum_univ_eight, H_6_0, H_6_1, H_6_2, H_6_3, H_6_4, H_6_5, H_6_6, H_6_7]

lemma F7 : F 7 = 3583320 := by
  rw [F_split, Fin.sum_univ_eight, H_7_0, H_7_1, H_7_2, H_7_3, H_7_4, H_7_5, H_7_6, H_7_7]

lemma F8 : F 8 = 6635392 := by
  rw [F_split, Fin.sum_univ_eight, H_8_0, H_8_1, H_8_2, H_8_3, H_8_4, H_8_5, H_8_6, H_8_7]

lemma poly_id (N s0 s1 s2 s3 : ℕ) (h0 : s0 ≤ 4) (h1 : s1 ≤ 4) (h2 : s2 ≤ 4) (h3 : s3 ≤ 4) :
    (((N + 9 - s0) * (N + 9 - s1) * (N + 9 - s2) * (N + 9 - s3) : ℕ) : ℤ) =
      5 * (((N + 8 - s0) * (N + 8 - s1) * (N + 8 - s2) * (N + 8 - s3) : ℕ) : ℤ) -
      10 * (((N + 7 - s0) * (N + 7 - s1) * (N + 7 - s2) * (N + 7 - s3) : ℕ) : ℤ) +
      10 * (((N + 6 - s0) * (N + 6 - s1) * (N + 6 - s2) * (N + 6 - s3) : ℕ) : ℤ) -
      5 * (((N + 5 - s0) * (N + 5 - s1) * (N + 5 - s2) * (N + 5 - s3) : ℕ) : ℤ) +
      (((N + 4 - s0) * (N + 4 - s1) * (N + 4 - s2) * (N + 4 - s3) : ℕ) : ℤ) := by
  push_cast [Nat.cast_sub (show s0 ≤ N + 4 by omega), Nat.cast_sub (show s1 ≤ N + 4 by omega),
    Nat.cast_sub (show s2 ≤ N + 4 by omega), Nat.cast_sub (show s3 ≤ N + 4 by omega), Nat.cast_sub (show s0 ≤ N + 5 by omega), Nat.cast_sub (show s1 ≤ N + 5 by omega), Nat.cast_sub (show s2 ≤ N + 5 by omega), Nat.cast_sub (show s3 ≤ N + 5 by omega), Nat.cast_sub (show s0 ≤ N + 6 by omega), Nat.cast_sub (show s1 ≤ N + 6 by omega), Nat.cast_sub (show s2 ≤ N + 6 by omega), Nat.cast_sub (show s3 ≤ N + 6 by omega), Nat.cast_sub (show s0 ≤ N + 7 by omega), Nat.cast_sub (show s1 ≤ N + 7 by omega), Nat.cast_sub (show s2 ≤ N + 7 by omega), Nat.cast_sub (show s3 ≤ N + 7 by omega), Nat.cast_sub (show s0 ≤ N + 8 by omega), Nat.cast_sub (show s1 ≤ N + 8 by omega), Nat.cast_sub (show s2 ≤ N + 8 by omega), Nat.cast_sub (show s3 ≤ N + 8 by omega), Nat.cast_sub (show s0 ≤ N + 9 by omega), Nat.cast_sub (show s1 ≤ N + 9 by omega), Nat.cast_sub (show s2 ≤ N + 9 by omega), Nat.cast_sub (show s3 ≤ N + 9 by omega)]
  ring

lemma G_rec (N : ℕ) (m : Fin 4 → Fin 8) :
    (G (N + 9) m : ℤ) = 5 * (G (N + 8) m : ℤ) - 10 * (G (N + 7) m : ℤ) + 10 * (G (N + 6) m : ℤ) -
      5 * (G (N + 5) m : ℤ) + (G (N + 4) m : ℤ) := by
  unfold G
  split_ifs with h
  · simp only [Fin.prod_univ_four]
    exact poly_id N _ _ _ _ (sp_le m 0) (sp_le m 1) (sp_le m 2) (sp_le m 3)
  · simp

lemma F_rec (N : ℕ) :
    (F (N + 9) : ℤ) = 5 * (F (N + 8) : ℤ) - 10 * (F (N + 7) : ℤ) + 10 * (F (N + 6) : ℤ) -
      5 * (F (N + 5) : ℤ) + (F (N + 4) : ℤ) := by
  unfold F
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => G_rec N m

/-! ### The generating function -/

def dif1 (g : ℕ → ℚ) (k : ℕ) : ℚ := g k - g (k - 1)

lemma dif1_zero (g : ℕ → ℚ) (h0 : g 0 = 0) : dif1 g 0 = 0 := by
  simp [dif1, h0]

lemma mul_one_sub (g : ℕ → ℚ) (h0 : g 0 = 0) :
    PowerSeries.mk g * (1 - X) = PowerSeries.mk (dif1 g) := by
  ext k
  rcases k with _ | k
  · simp [mul_sub, dif1, h0]
  · simp [mul_sub, coeff_succ_mul_X, dif1]

lemma gf_lhs (g : ℕ → ℚ) (h0 : g 0 = 0) :
    PowerSeries.mk g * (1 - X) ^ 5 = PowerSeries.mk (fun k => g k - 5 * g (k - 1) +
      10 * g (k - 2) - 10 * g (k - 3) + 5 * g (k - 4) - g (k - 5)) := by
  have e : PowerSeries.mk g * (1 - X) ^ 5 =
      ((((PowerSeries.mk g * (1 - X)) * (1 - X)) * (1 - X)) * (1 - X)) * (1 - X) := by ring
  have h1 := dif1_zero g h0
  have h2 := dif1_zero _ h1
  have h3 := dif1_zero _ h2
  have h4 := dif1_zero _ h3
  rw [e, mul_one_sub g h0, mul_one_sub _ h1, mul_one_sub _ h2, mul_one_sub _ h3, mul_one_sub _ h4]
  congr 1
  funext k
  simp only [dif1, Nat.sub_sub]
  ring

lemma gf_rhs : (8 * X ^ 2 * (192 + 3966 * X + 4506 * X ^ 2 - 877 * X ^ 3 + 305 * X ^ 4 +
      23 * X ^ 5 - 27 * X ^ 6) : PowerSeries ℚ) =
    C 1536 * X ^ 2 + C 31728 * X ^ 3 + C 36048 * X ^ 4 - C 7016 * X ^ 5 + C 2440 * X ^ 6 +
      C 184 * X ^ 7 - C 216 * X ^ 8 := by
  simp only [map_ofNat]
  ring

/-! ### From the statement's product cells to function cells -/

def cell (n : ℕ) : Fin n × Fin n × Fin n × Fin n ≃ (Fin 4 → Fin n) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun f := (f 0, f 1, f 2, f 3)
  left_inv p := rfl
  right_inv f := by
    funext i
    rcases fin4 i with rfl | rfl | rfl | rfl <;> rfl

lemma adj_iff {n : ℕ} (p q : Fin n × Fin n × Fin n × Fin n) :
    Adj p q ↔ GridAdj (cell n p) (cell n q) := by
  unfold Adj GridAdj
  rw [Fin.sum_univ_four]
  rfl

lemma walk_iff {n : ℕ} (w : Fin 5 → Fin n × Fin n × Fin n × Fin n) :
    IsWalk w ↔ Function.Injective (fun k => cell n (w k)) ∧
      ∀ i : Fin 4, GridAdj (cell n (w i.castSucc)) (cell n (w i.succ)) := by
  unfold IsWalk
  have hi : Function.Injective (fun k => cell n (w k)) ↔ Function.Injective w :=
    Function.Injective.of_comp_iff (cell n).injective w
  rw [hi, adj_iff, adj_iff, adj_iff, adj_iff]
  constructor
  · rintro ⟨h, h0, h1, h2, h3⟩
    refine ⟨h, fun i => ?_⟩
    rcases fin4 i with rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3]
  · rintro ⟨h, h'⟩
    exact ⟨h, h' 0, h' 1, h' 2, h' 3⟩

lemma a_eq_a0 (n : ℕ) : a n = a0 n := by
  have e1 : a n = Nat.card {w : Fin 5 → Fin n × Fin n × Fin n × Fin n // IsWalk w} := by
    classical
    unfold a
    first
      | exact Nat.card_eq_fintype_card.symm
      | exact Fintype.card_eq_nat_card
      | convert (Nat.card_eq_fintype_card (α := {w : Fin 5 → Fin n × Fin n × Fin n × Fin n // IsWalk w})).symm
  rw [e1]
  unfold a0
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl (Fin 5)) (cell n))
    fun w => walk_iff w)

lemma a_eq_F (n : ℕ) : a n = F n := (a_eq_a0 n).trans (a0_eq_F n)

end OMA.P_a188788_gf

open OMA.S_oeis_a188788_gf OMA.P_a188788_gf PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a188788_gf.main := by
  constructor
  · rw [gf_lhs (fun n => if n = 0 then 0 else (a n : ℚ)) (by simp), gf_rhs]
    ext k
    simp only [coeff_mk, map_add, map_sub, coeff_C_mul, coeff_X_pow]
    rcases Nat.lt_or_ge k 9 with hk | hk
    · interval_cases k <;> simp [a_eq_F, F1, F2, F3, F4, F5, F6, F7, F8] <;> norm_num
    · obtain ⟨N, rfl⟩ : ∃ N, k = N + 9 := ⟨k - 9, by omega⟩
      have h := F_rec N
      have hq := congrArg (fun z : ℤ => (z : ℚ)) h
      push_cast at hq
      rw [show N + 9 - 1 = N + 8 by omega, show N + 9 - 2 = N + 7 by omega,
        show N + 9 - 3 = N + 6 by omega, show N + 9 - 4 = N + 5 by omega,
        show N + 9 - 5 = N + 4 by omega]
      simp only [a_eq_F, show N + 9 ≠ 0 by omega, show N + 8 ≠ 0 by omega,
        show N + 7 ≠ 0 by omega, show N + 6 ≠ 0 by omega, show N + 5 ≠ 0 by omega,
        show N + 4 ≠ 0 by omega, if_false, show N + 9 ≠ 2 by omega, show N + 9 ≠ 3 by omega,
        show N + 9 ≠ 4 by omega, show N + 9 ≠ 5 by omega, show N + 9 ≠ 6 by omega,
        show N + 9 ≠ 7 by omega, show N + 9 ≠ 8 by omega]
      linarith
  · intro n hn
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 9 := ⟨n - 9, by omega⟩
    rw [show N + 9 - 1 = N + 8 by omega, show N + 9 - 2 = N + 7 by omega,
      show N + 9 - 3 = N + 6 by omega, show N + 9 - 4 = N + 5 by omega,
      show N + 9 - 5 = N + 4 by omega]
    simp only [a_eq_F]
    exact F_rec N
