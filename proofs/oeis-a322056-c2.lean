import OMAStatements.S_oeis_a322056_c2
import Mathlib

namespace FRESH1KN56

open PowerSeries OMA.S_oeis_a322056_c2

def tA (r i : ℕ) : Option ℕ :=
  (([[some 0, none, some 2, none, some 2, none, none, none],
     [some 1, some 2, none, some 4, some 3, some 4, none, some 6],
     [some 2, none, some 4, none, some 4, none, some 8, none],
     [some 3, some 4, none, some 6, some 5, some 6, none, none]] : List (List (Option ℕ))).getD r []).getD i none

def tB (r i : ℕ) : Option ℕ :=
  (([[some 4, none, some 8, none, some 6, none, some 8, none],
     [some 5, some 6, some 7, none, some 7, some 8, none, some 10],
     [some 6, none, some 8, none, some 8, none, some 12, none],
     [some 7, some 8, none, some 10, some 9, some 10, some 11, none]] : List (List (Option ℕ))).getD r []).getD i none

/-- The generation at which a cell is switched on (`none`: never). -/
def tm : Cell → Option ℕ
  | (false, i, j) =>
      if i = 3 ∧ j = 1 then none else
      if i < 8 then (tA (j % 4) i).map (fun x => x + 4 * (j / 4))
      else (tB (j % 4) (i % 8)).map (fun x => x + (4 * (j / 4) + 4 * (i / 8 - 1)))
  | (true, i, j) =>
      if i = 1 ∧ j = 0 then some 4 else
      if i = 4 ∧ j = 0 then none else
      if i = 1 ∧ j = 1 then some 3 else
      if i = 0 ∧ j = 2 then none else
      if j % 2 = 0 ∨ i % 3 = 2 then some (j + 2 + 2 * (i / 3)) else none

def lit (m : ℤ) : Option ℕ → Bool
  | none => false
  | some t => decide ((t : ℤ) ≤ m)

def litn (m : ℕ) : Option ℕ → Bool
  | none => false
  | some t => Nat.ble t m

def cnt (l : List (Option ℕ)) (m : ℕ) : ℕ := l.countP (litn m)

def nb (p : Cell) : List (Option ℕ) := moves.map fun d => tm (near p d)

def Good (p : Cell) : Prop :=
  ∀ m : ℤ, lit (m + 1) (tm p) = update (lit m (tm p)) ((nb p).map (lit m))

def many (l : List (Option ℕ)) : Option ℕ → Bool
  | none => true
  | some s => Nat.ble 3 (cnt l s)

def later (t : ℕ) : Option ℕ → Bool
  | none => true
  | some s => Nat.ble t s

def Q : Option ℕ → List (Option ℕ) → Bool
  | none, l => l.all (many l)
  | some 0, _ => false
  | some (t + 1), l => (cnt l t == 1 || cnt l t == 2) && l.all (later t)

lemma lit_cast (n : ℕ) (o : Option ℕ) : lit (n : ℤ) o = litn n o := by
  cases o with
  | none => rfl
  | some t =>
    rw [Bool.eq_iff_iff]
    unfold lit litn
    rw [decide_eq_true_iff, Nat.ble_eq]
    omega

lemma cnt_eq (l : List (Option ℕ)) (n : ℕ) : (l.map (lit (n : ℤ))).count true = cnt l n := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    unfold cnt at ih ⊢
    rw [List.map_cons, List.count_cons, List.countP_cons, ih, lit_cast]
    cases litn n o <;> simp

lemma cnt0 (l : List (Option ℕ)) (m : ℤ) (h : ∀ o ∈ l, lit m o = false) :
    (l.map (lit m)).count true = 0 := by
  rw [List.count_eq_zero]
  intro hm
  obtain ⟨o, ho, e⟩ := List.mem_map.1 hm
  rw [h o ho] at e
  exact Bool.false_ne_true e

lemma upd (b : Bool) (l : List Bool) (c : ℕ) (h : l.count true = c) :
    update b l = (b || decide (c = 1 ∨ c = 2)) := by
  subst h; rfl

lemma Q_good (o : Option ℕ) (l : List (Option ℕ)) (h : Q o l = true) (m : ℤ) :
    lit (m + 1) o = update (lit m o) (l.map (lit m)) := by
  rcases o with _ | t
  · by_cases hz : ∀ o ∈ l, lit m o = false
    · rw [upd _ _ 0 (cnt0 l m hz)]; rfl
    · simp only [not_forall] at hz
      obtain ⟨o', ho', hl⟩ := hz
      have h1 := List.all_eq_true.1 (show l.all (many l) = true from h) o' ho'
      rcases o' with _ | s
      · exact absurd rfl hl
      · have hs : (s : ℤ) ≤ m := by
          by_contra hc
          exact hl (decide_eq_false hc)
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ m)
        have h3 : 3 ≤ cnt l s := Nat.le_of_ble_eq_true h1
        have h4 : cnt l s ≤ cnt l n := by
          unfold cnt
          apply List.countP_mono_left
          intro x _ hx
          rcases x with _ | x
          · exact hx
          · have hx' : x ≤ s := Nat.le_of_ble_eq_true hx
            exact Nat.ble_eq_true_of_le (by omega)
        have h5 : ((l.map (lit ((n : ℕ) : ℤ))).count true) = cnt l n := cnt_eq l n
        rw [upd _ _ _ h5]
        show false = (false || decide _)
        rw [Bool.false_or, eq_comm, decide_eq_false_iff_not]
        omega
  · rcases t with _ | t
    · exact absurd h Bool.false_ne_true
    · have h' : ((cnt l t == 1 || cnt l t == 2) && l.all (later t)) = true := h
      rw [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h'
      obtain ⟨h1, h2⟩ := h'
      rcases lt_trichotomy m (t : ℤ) with hm | hm | hm
      · have hz : ∀ o ∈ l, lit m o = false := by
          intro o ho
          have h3 := List.all_eq_true.1 h2 o ho
          rcases o with _ | s
          · rfl
          · have hs : t ≤ s := Nat.le_of_ble_eq_true h3
            exact decide_eq_false (by omega)
        rw [upd _ _ 0 (cnt0 l m hz)]
        have e1 : lit m (some (t + 1)) = false := decide_eq_false (by push_cast; omega)
        have e2 : lit (m + 1) (some (t + 1)) = false := decide_eq_false (by push_cast; omega)
        rw [e1, e2]; rfl
      · subst hm
        rw [upd _ _ _ (cnt_eq l t)]
        have e2 : lit ((t : ℤ) + 1) (some (t + 1)) = true := decide_eq_true (by push_cast; omega)
        rw [e2, decide_eq_true h1, Bool.or_true]
      · have e1 : lit m (some (t + 1)) = true := decide_eq_true (by push_cast; omega)
        have e2 : lit (m + 1) (some (t + 1)) = true := decide_eq_true (by push_cast; omega)
        rw [upd _ _ _ rfl, e1, e2, Bool.true_or]

/-! ### Translations -/

lemma map_sh (o : Option ℕ) (c c' : ℕ) (h : c' = c + 4) :
    o.map (fun x => x + c') = (o.map (fun x => x + c)).map (fun x => x + 4) := by
  subst h
  cases o with
  | none => rfl
  | some x => exact congrArg some (by dsimp only; omega)

lemma tf_lt (i j : ℕ) (h : ¬ (i = 3 ∧ j = 1)) (hi : i < 8) :
    tm (false, i, j) = (tA (j % 4) i).map (fun x => x + 4 * (j / 4)) := by
  simp only [tm]
  rw [if_neg h, if_pos hi]

lemma tf_ge (i j : ℕ) (hi : 8 ≤ i) :
    tm (false, i, j) =
      (tB (j % 4) (i % 8)).map (fun x => x + (4 * (j / 4) + 4 * (i / 8 - 1))) := by
  simp only [tm]
  rw [if_neg (by omega), if_neg (by omega)]

lemma tt (i j : ℕ) (h : 5 ≤ i ∨ 3 ≤ j) :
    tm (true, i, j) =
      if j % 2 = 0 ∨ i % 3 = 2 then some (j + 2 + 2 * (i / 3)) else none := by
  simp only [tm]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma tmJ (k : Bool) (i j : ℕ) (h0 : k = false → 2 ≤ j) (h1 : k = true → 3 ≤ j) :
    tm (k, i, j + 4) = (tm (k, i, j)).map (fun x => x + 4) := by
  cases k with
  | false =>
    have hj := h0 rfl
    have e1 : (j + 4) % 4 = j % 4 := by omega
    by_cases hi : i < 8
    · rw [tf_lt i (j + 4) (by omega) hi, tf_lt i j (by omega) hi, e1]
      exact map_sh _ _ _ (by omega)
    · rw [tf_ge i (j + 4) (by omega), tf_ge i j (by omega), e1]
      exact map_sh _ _ _ (by omega)
  | true =>
    have hj := h1 rfl
    rw [tt i (j + 4) (by omega), tt i j (by omega)]
    by_cases c : j % 2 = 0 ∨ i % 3 = 2
    · rw [if_pos c, if_pos (by omega)]
      exact congrArg some (by dsimp only; omega)
    · rw [if_neg c, if_neg (by omega)]
      rfl

lemma tmI0 (i j : ℕ) (hi : 8 ≤ i) :
    tm (false, i + 8, j) = (tm (false, i, j)).map (fun x => x + 4) := by
  have e1 : (i + 8) % 8 = i % 8 := by omega
  rw [tf_ge (i + 8) j (by omega), tf_ge i j hi, e1]
  exact map_sh _ _ _ (by omega)

lemma tmI1 (i j : ℕ) (hi : 5 ≤ i) :
    tm (true, i + 6, j) = (tm (true, i, j)).map (fun x => x + 4) := by
  rw [tt (i + 6) j (by omega), tt i j (by omega)]
  by_cases c : j % 2 = 0 ∨ i % 3 = 2
  · rw [if_pos c, if_pos (by omega)]
    exact congrArg some (by dsimp only; omega)
  · rw [if_neg c, if_neg (by omega)]
    rfl

lemma loc_f {x y : ℤ} {i j : ℕ} (h1 : max x.natAbs y.natAbs = i + 2 * j)
    (h2 : min x.natAbs y.natAbs = j) : locate x y = (false, i, j) := by
  simp only [locate, h1, h2]
  rw [if_pos (by omega)]
  have : i + 2 * j - 2 * j = i := by omega
  rw [this]

lemma loc_t {x y : ℤ} {i j : ℕ} (h1 : max x.natAbs y.natAbs = i + 1 + 2 * j)
    (h2 : min x.natAbs y.natAbs = i + 1 + j) : locate x y = (true, i, j) := by
  simp only [locate, h1, h2]
  rw [if_neg (by omega)]
  have e1 : 2 * (i + 1 + j) - (i + 1 + 2 * j) - 1 = i := by omega
  have e2 : i + 1 + 2 * j - (i + 1 + j) = j := by omega
  rw [e1, e2]

lemma shJ (x y : ℤ) (hy : 2 ≤ y) (hxy : 3 ≤ x - y) :
    tm (locate (x + 8) (y + 4)) = (tm (locate x y)).map (fun x => x + 4) := by
  by_cases c : 2 * y ≤ x
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ y)
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ x - 2 * y)
    rw [loc_f (x := x + 8) (y := y + 4) (i := i) (j := j + 4) (by omega) (by omega),
      loc_f (x := x) (y := y) (i := i) (j := j) (by omega) (by omega)]
    exact tmJ _ _ _ (fun _ => by omega) (fun h => absurd h Bool.false_ne_true)
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ x - y)
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ 2 * y - x - 1)
    rw [loc_t (x := x + 8) (y := y + 4) (i := i) (j := j + 4) (by omega) (by omega),
      loc_t (x := x) (y := y) (i := i) (j := j) (by omega) (by omega)]
    exact tmJ _ _ _ (fun h => absurd h.symm Bool.false_ne_true) (fun _ => by omega)

lemma shI0 (x y : ℤ) (h1 : 8 ≤ x - 2 * y) (h2 : 8 ≤ x + 2 * y) :
    tm (locate (x + 8) y) = (tm (locate x y)).map (fun x => x + 4) := by
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le
    (by omega : (0 : ℤ) ≤ x - 2 * (y.natAbs : ℤ))
  rw [loc_f (x := x + 8) (y := y) (i := i + 8) (j := y.natAbs) (by omega) (by omega),
    loc_f (x := x) (y := y) (i := i) (j := y.natAbs) (by omega) (by omega)]
  exact tmI0 _ _ (by omega)

lemma shI1 (x y : ℤ) (h1 : 6 ≤ 2 * y - x) (h2 : 6 ≤ 2 * x - y) :
    tm (locate (x + 6) (y + 6)) = (tm (locate x y)).map (fun x => x + 4) := by
  rcases le_total y x with c | c
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ x - y)
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ 2 * y - x - 1)
    rw [loc_t (x := x + 6) (y := y + 6) (i := i + 6) (j := j) (by omega) (by omega),
      loc_t (x := x) (y := y) (i := i) (j := j) (by omega) (by omega)]
    exact tmI1 _ _ (by omega)
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ y - x)
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ 2 * x - y - 1)
    rw [loc_t (x := x + 6) (y := y + 6) (i := i + 6) (j := j) (by omega) (by omega),
      loc_t (x := x) (y := y) (i := i) (j := j) (by omega) (by omega)]
    exact tmI1 _ _ (by omega)

lemma lit_sh (m : ℤ) (o : Option ℕ) : lit m (o.map (fun x => x + 4)) = lit (m - 4) o := by
  cases o with
  | none => rfl
  | some t =>
    show decide (((t + 4 : ℕ) : ℤ) ≤ m) = decide ((t : ℤ) ≤ m - 4)
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega

lemma good_shift (p p' : Cell) (h0 : tm p' = (tm p).map (fun x => x + 4))
    (h1 : ∀ d ∈ moves, tm (near p' d) = (tm (near p d)).map (fun x => x + 4))
    (g : Good p) : Good p' := by
  intro m
  have e : (nb p').map (lit m) = (nb p).map (lit (m - 4)) := by
    unfold nb
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro d hd
    show lit m (tm (near p' d)) = lit (m - 4) (tm (near p d))
    rw [h1 d hd, lit_sh]
  rw [e, h0, lit_sh, lit_sh]
  have := g (m - 4)
  rw [show m - 4 + 1 = m + 1 - 4 by ring] at this
  exact this

lemma mvb : ∀ d ∈ moves, (-2 ≤ d.1 ∧ -2 ≤ d.2 ∧ -5 ≤ d.1 - 2 * d.2 ∧ -5 ≤ d.1 + 2 * d.2 ∧
    -3 ≤ d.1 - d.2 ∧ -5 ≤ 2 * d.2 - d.1 ∧ -5 ≤ 2 * d.1 - d.2) := by
  decide

lemma base : ((List.range 21).all fun i => (List.range 10).all fun j => [false, true].all fun k =>
    ((!k && i == 0 && j == 0) || Q (tm (k, i, j)) (nb (k, i, j)))) = true := by
  decide +kernel

lemma good_all : ∀ N : ℕ, ∀ (k : Bool) (i j : ℕ), i + j ≤ N → ¬ (k = false ∧ i = 0 ∧ j = 0) →
    Good (k, i, j) := by
  intro N
  induction N with
  | zero =>
    intro k i j hN h0
    have hb := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 base i
      (List.mem_range.2 (by omega))) j (List.mem_range.2 (by omega))) k (by cases k <;> simp)
    rw [Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact absurd (by simpa [and_assoc] using hb) h0
    · exact Q_good _ _ hb
  | succ N ih =>
    intro k i j hN h0
    by_cases hj : 10 ≤ j
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ j by omega)
      refine good_shift (k, i, j) _ (tmJ _ _ _ (fun _ => by omega) (fun _ => by omega)) ?_
        (ih k i j (by omega) (by omega))
      rintro ⟨a, b⟩ hd
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := mvb _ hd
      dsimp only at b1 b2 b3 b4 b5 b6 b7
      cases k with
      | false =>
        show tm (locate (((i : ℕ) : ℤ) + 2 * ((j + 4 : ℕ) : ℤ) + a) (((j + 4 : ℕ) : ℤ) + b)) =
          (tm (locate ((i : ℤ) + 2 * (j : ℤ) + a) ((j : ℤ) + b))).map (fun x => x + 4)
        rw [show ((i : ℕ) : ℤ) + 2 * ((j + 4 : ℕ) : ℤ) + a = ((i : ℤ) + 2 * (j : ℤ) + a) + 8 by
          push_cast; ring, show ((j + 4 : ℕ) : ℤ) + b = ((j : ℤ) + b) + 4 by push_cast; ring]
        exact shJ _ _ (by omega) (by omega)
      | true =>
        show tm (locate (((i : ℕ) : ℤ) + 1 + 2 * ((j + 4 : ℕ) : ℤ) + a)
            (((i : ℕ) : ℤ) + 1 + ((j + 4 : ℕ) : ℤ) + b)) =
          (tm (locate ((i : ℤ) + 1 + 2 * (j : ℤ) + a) ((i : ℤ) + 1 + (j : ℤ) + b))).map
            (fun x => x + 4)
        rw [show ((i : ℕ) : ℤ) + 1 + 2 * ((j + 4 : ℕ) : ℤ) + a =
            ((i : ℤ) + 1 + 2 * (j : ℤ) + a) + 8 by push_cast; ring,
          show ((i : ℕ) : ℤ) + 1 + ((j + 4 : ℕ) : ℤ) + b = ((i : ℤ) + 1 + (j : ℤ) + b) + 4 by
            push_cast; ring]
        exact shJ _ _ (by omega) (by omega)
    · by_cases hi : 21 ≤ i
      · cases k with
        | false =>
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 8 ≤ i by omega)
          refine good_shift (false, i, j) _ (tmI0 _ _ (by omega)) ?_
            (ih false i j (by omega) (by omega))
          rintro ⟨a, b⟩ hd
          obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := mvb _ hd
          dsimp only at b1 b2 b3 b4 b5 b6 b7
          show tm (locate (((i + 8 : ℕ) : ℤ) + 2 * (j : ℤ) + a) ((j : ℤ) + b)) =
            (tm (locate ((i : ℤ) + 2 * (j : ℤ) + a) ((j : ℤ) + b))).map (fun x => x + 4)
          rw [show ((i + 8 : ℕ) : ℤ) + 2 * (j : ℤ) + a = ((i : ℤ) + 2 * (j : ℤ) + a) + 8 by
            push_cast; ring]
          exact shI0 _ _ (by omega) (by omega)
        | true =>
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 6 ≤ i by omega)
          refine good_shift (true, i, j) _ (tmI1 _ _ (by omega)) ?_
            (ih true i j (by omega) (by omega))
          rintro ⟨a, b⟩ hd
          obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := mvb _ hd
          dsimp only at b1 b2 b3 b4 b5 b6 b7
          show tm (locate (((i + 6 : ℕ) : ℤ) + 1 + 2 * (j : ℤ) + a)
              (((i + 6 : ℕ) : ℤ) + 1 + (j : ℤ) + b)) =
            (tm (locate ((i : ℤ) + 1 + 2 * (j : ℤ) + a) ((i : ℤ) + 1 + (j : ℤ) + b))).map
              (fun x => x + 4)
          rw [show ((i + 6 : ℕ) : ℤ) + 1 + 2 * (j : ℤ) + a =
              ((i : ℤ) + 1 + 2 * (j : ℤ) + a) + 6 by push_cast; ring,
            show ((i + 6 : ℕ) : ℤ) + 1 + (j : ℤ) + b = ((i : ℤ) + 1 + (j : ℤ) + b) + 6 by
              push_cast; ring]
          exact shI1 _ _ (by omega) (by omega)
      · have hb := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 base i
          (List.mem_range.2 (by omega))) j (List.mem_range.2 (by omega))) k (by cases k <;> simp)
        rw [Bool.or_eq_true] at hb
        rcases hb with hb | hb
        · exact absurd (by simpa [and_assoc] using hb) h0
        · exact Q_good _ _ hb

lemma good (p : Cell) (h : p ≠ (false, 0, 0)) : Good p := by
  obtain ⟨k, i, j⟩ := p
  refine good_all _ k i j le_rfl ?_
  rintro ⟨rfl, rfl, rfl⟩
  exact h rfl

lemma lit_neg (o : Option ℕ) : lit (-1) o = false := by
  cases o with
  | none => rfl
  | some t => exact decide_eq_false (by omega)

lemma lit_zero (p : Cell) (h : p ≠ (false, 0, 0)) : lit 0 (tm p) = false := by
  have := good p h (-1)
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, upd _ _ 0 (cnt0 _ _ (fun o _ => lit_neg o)),
    lit_neg] at this
  exact this

lemma on_eq (n : ℕ) : ∀ p : Cell, on n p = lit (n : ℤ) (tm p) := by
  induction n with
  | zero =>
    intro p
    by_cases h : p = (false, 0, 0)
    · subst h; decide
    · rw [show ((0 : ℕ) : ℤ) = 0 from rfl, lit_zero p h]
      exact decide_eq_false h
  | succ n ih =>
    intro p
    have e : on (n + 1) p = update (on n p) (moves.map fun d => on n (near p d)) := rfl
    have e2 : (moves.map fun d => on n (near p d)) = (nb p).map (lit (n : ℤ)) := by
      unfold nb
      rw [List.map_map]
      apply List.map_congr_left
      intro d _
      exact ih _
    rw [e, e2, ih p]
    by_cases h : p = (false, 0, 0)
    · subst h
      have e1 : ∀ m : ℕ, lit (m : ℤ) (tm (false, 0, 0)) = true :=
        fun m => by
          have t0 : tm (false, 0, 0) = some 0 := by decide
          rw [t0]
          exact decide_eq_true (by omega)
      rw [e1 n, e1 (n + 1), upd _ _ _ rfl, Bool.true_or]
    · rw [Nat.cast_succ]
      exact (good p h n).symm

/-! ### Counting -/

def hit : Option ℕ → ℕ → Bool
  | none, _ => false
  | some t, n => Nat.beq t n

def g (k : Bool) (n i j : ℕ) : ℤ := if hit (tm (k, i, j)) n then (weight (k, i, j) : ℤ) else 0

lemma hit_succ (o : Option ℕ) (n : ℕ) :
    (lit ((n + 1 : ℕ) : ℤ) o && !lit (n : ℤ) o) = hit o (n + 1) := by
  cases o with
  | none => rfl
  | some t =>
    show (decide ((t : ℤ) ≤ ((n + 1 : ℕ) : ℤ)) && !decide ((t : ℤ) ≤ (n : ℤ))) = Nat.beq t (n + 1)
    rw [Bool.eq_iff_iff, Nat.beq_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff,
      decide_eq_false_iff_not]
    omega

lemma hit_zero (o : Option ℕ) : lit ((0 : ℕ) : ℤ) o = hit o 0 := by
  cases o with
  | none => rfl
  | some t =>
    show decide ((t : ℤ) ≤ ((0 : ℕ) : ℤ)) = Nat.beq t 0
    rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]
    omega

lemma hit_sh (o : Option ℕ) (n : ℕ) : hit (o.map (fun x => x + 4)) (n + 4) = hit o n := by
  cases o with
  | none => rfl
  | some t =>
    show Nat.beq (t + 4) (n + 4) = Nat.beq t n
    rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
    omega

lemma w8 (k : Bool) (i j : ℕ) (h : j ≠ 0) : weight (k, i, j) = 8 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  cases k <;> rfl

lemma wi (k : Bool) (i e j : ℕ) (h : i ≠ 0) : weight (k, i + e, j) = weight (k, i, j) := by
  by_cases hj : j = 0
  · subst hj
    cases k with
    | false =>
      show (if i + e = 0 then 1 else 4) = (if i = 0 then 1 else 4)
      rw [if_neg (by omega), if_neg h]
    | true => rfl
  · rw [w8 _ _ _ hj, w8 _ _ _ hj]

def ee (k : Bool) : ℕ := if k then 6 else 8

lemma H1 (k : Bool) (n i j : ℕ) (hj : 3 ≤ j) : g k (n + 4) i (j + 4) = g k n i j := by
  unfold g
  rw [tmJ k i j (fun _ => by omega) (fun _ => hj), hit_sh, w8 _ _ _ (by omega : j + 4 ≠ 0),
    w8 _ _ _ (by omega : j ≠ 0)]

lemma H2 (k : Bool) (n i j : ℕ) (hi : 8 ≤ i) : g k (n + 4) (i + ee k) j = g k n i j := by
  unfold g
  rw [wi _ _ _ _ (by omega : i ≠ 0)]
  cases k with
  | false =>
    show (if hit (tm (false, i + 8, j)) (n + 4) = true then _ else _) = _
    rw [tmI0 i j hi, hit_sh]
  | true =>
    show (if hit (tm (true, i + 6, j)) (n + 4) = true then _ else _) = _
    rw [tmI1 i j (by omega), hit_sh]

def upto (b : ℕ) : Option ℕ → Bool
  | none => true
  | some t => Nat.ble t b

lemma hit_upto (o : Option ℕ) (b n : ℕ) (h : upto b o = true) (hn : b < n) : hit o n = false := by
  cases o with
  | none => rfl
  | some t =>
    have h1 : t ≤ b := Nat.le_of_ble_eq_true h
    show Nat.beq t n = false
    rw [Bool.eq_false_iff, Ne, Nat.beq_eq]
    omega

lemma small1 : ∀ k : Bool, ∀ i < 8 + ee k, ∀ j < 7, upto 16 (tm (k, i, j)) = true := by
  decide +kernel

lemma small2 : ∀ k : Bool, ∀ i < 8, ∀ j < 7, upto 12 (tm (k, i, j)) = true := by
  decide +kernel

lemma H3 (k : Bool) (n i j : ℕ) (hi : i < 8 + ee k) (hj : j < 7) (hn : 17 ≤ n) :
    g k n i j = 0 := by
  unfold g
  rw [hit_upto _ 16 n (small1 k i hi j hj) (by omega)]
  rfl

lemma H4 (k : Bool) (n i j : ℕ) (hi : i < 8) (hj : j < 7) (hn : 13 ≤ n) :
    g k n i j = 0 := by
  unfold g
  rw [hit_upto _ 12 n (small2 k i hi j hj) (by omega)]
  rfl

def bd (i r : ℕ) : Option ℕ → Bool
  | none => true
  | some v => Nat.ble i (2 * v) && Nat.ble r v

lemma bdA : ∀ r < 4, ∀ i < 8, bd i r (tA r i) = true := by decide +kernel
lemma bdB : ∀ r < 4, ∀ i < 8, bd (i + 8) r (tB r i) = true := by decide +kernel

lemma tm_bd (k : Bool) (i j n : ℕ) (h : tm (k, i, j) = some n) : i ≤ 2 * n ∧ j ≤ n := by
  cases k with
  | false =>
    by_cases hx : i = 3 ∧ j = 1
    · simp only [tm] at h
      rw [if_pos hx] at h
      exact absurd h (by simp)
    · by_cases hi : i < 8
      · rw [tf_lt i j hx hi] at h
        have hb := bdA (j % 4) (by omega) i hi
        rcases hv : tA (j % 4) i with _ | v
        · rw [hv] at h; exact absurd h (by simp)
        · rw [hv] at h hb
          have h' : v + 4 * (j / 4) = n := Option.some.inj h
          have hb' : (Nat.ble i (2 * v) && Nat.ble (j % 4) v) = true := hb
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb'
          omega
      · rw [tf_ge i j (by omega)] at h
        have hb := bdB (j % 4) (by omega) (i % 8) (by omega)
        rcases hv : tB (j % 4) (i % 8) with _ | v
        · rw [hv] at h; exact absurd h (by simp)
        · rw [hv] at h hb
          have h' : v + (4 * (j / 4) + 4 * (i / 8 - 1)) = n := Option.some.inj h
          have hb' : (Nat.ble (i % 8 + 8) (2 * v) && Nat.ble (j % 4) v) = true := hb
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb'
          omega
  | true =>
    simp only [tm] at h
    split_ifs at h <;> first
      | (have h' := Option.some.inj h; omega)
      | cases h

lemma Hb (k : Bool) (n i j : ℕ) (h : ¬ (i ≤ 2 * n ∧ j ≤ n)) : g k n i j = 0 := by
  unfold g
  have : hit (tm (k, i, j)) n = false := by
    rcases hv : tm (k, i, j) with _ | t
    · rfl
    · show Nat.beq t n = false
      rw [Bool.eq_false_iff, Ne, Nat.beq_eq]
      rintro rfl
      exact h (tm_bd k i j _ hv)
  rw [this]
  rfl

def BX (k : Bool) (n M M' : ℕ) : ℤ :=
  ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M', g k n i j

def S (k : Bool) (n : ℕ) : ℤ := BX k n (2 * n + 1) (n + 1)

lemma stab (k : Bool) (n M M' : ℕ) (h : 2 * n + 1 ≤ M) (h' : n + 1 ≤ M') :
    BX k n M M' = S k n := by
  unfold S BX
  symm
  have e : ∀ i, ∑ j ∈ Finset.range (n + 1), g k n i j = ∑ j ∈ Finset.range M', g k n i j := by
    intro i
    apply Finset.sum_subset (fun x hx => Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_range.1 hx) h'))
    intro j _ hj
    rw [Finset.mem_range] at hj
    exact Hb k n i j (by omega)
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  apply Finset.sum_subset (fun x hx => Finset.mem_range.2
    (lt_of_lt_of_le (Finset.mem_range.1 hx) h))
  intro i _ hi
  rw [Finset.mem_range] at hi
  exact Finset.sum_eq_zero (fun j _ => Hb k n i j (by omega))

lemma diffS (k : Bool) (n M : ℕ) (h : 2 * (n + 4) + 1 ≤ M) :
    S k (n + 4) - S k n = BX k (n + 4) M 7 - BX k n M 3 := by
  rw [← stab k (n + 4) M (7 + (n + 1)) h (by omega), ← stab k n M (3 + (n + 1)) (by omega)
    (by omega)]
  have e1 : ∀ m c, BX k m M (c + (n + 1)) = BX k m M c +
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (n + 1), g k m i (c + j) := by
    intro m c
    unfold BX
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_range_add _ _ _)
  have e2 : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (n + 1), g k (n + 4) i (7 + j) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (n + 1), g k n i (3 + j) := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [show 7 + j = (3 + j) + 4 by omega]
    exact H1 k n i (3 + j) (by omega)
  rw [e1, e1, e2]
  ring

lemma rowS (k : Bool) (n K c : ℕ) (hc : c ≤ 7) (hn : 13 ≤ n) :
    BX k (n + 4) (8 + ee k + K) c = BX k n (8 + K) c := by
  unfold BX
  rw [Finset.sum_range_add _ (8 + ee k) K, Finset.sum_range_add _ 8 K]
  have z1 : ∑ i ∈ Finset.range (8 + ee k), ∑ j ∈ Finset.range c, g k (n + 4) i j = 0 :=
    Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => by
      rw [Finset.mem_range] at hi hj
      exact H3 k _ i j hi (by omega) (by omega)))
  have z2 : ∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range c, g k n i j = 0 :=
    Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => by
      rw [Finset.mem_range] at hi hj
      exact H4 k _ i j hi (by omega) (by omega)))
  rw [z1, z2]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [show 8 + ee k + i = (8 + i) + ee k by omega]
  exact H2 k n (8 + i) j (by omega)

lemma recS (k : Bool) (n : ℕ) (hn : 13 ≤ n) : S k (n + 8) + S k n = 2 * S k (n + 4) := by
  have a1 := diffS k (n + 4) (8 + ee k + (2 * n + 20)) (by omega)
  have a2 := diffS k n (8 + (2 * n + 20)) (by omega)
  have a3 := rowS k (n + 4) (2 * n + 20) 7 le_rfl (by omega)
  have a4 := rowS k n (2 * n + 20) 3 (by omega) hn
  rw [show n + 8 = n + 4 + 4 by omega]
  linarith

def vals : List ℤ := [1, 8, 32, 32, 72, 40, 136, 64, 192, 72, 232, 112, 304, 104, 328, 160, 416,
  136, 424, 208, 528]

lemma vals_eq : ∀ n < 21, S false n + S true n = vals.getD n 0 := by
  decide +kernel

lemma recT (n : ℕ) (hn : 5 ≤ n) :
    (S false (n + 8) + S true (n + 8)) + (S false n + S true n) =
      2 * (S false (n + 4) + S true (n + 4)) := by
  by_cases h : 13 ≤ n
  · have h1 := recS false n h
    have h2 := recS true n h
    linarith
  · rw [vals_eq _ (by omega), vals_eq _ (by omega), vals_eq _ (by omega)]
    interval_cases n <;> decide

lemma fresh_eq (k : Bool) (n i j : ℕ) : fresh n (k, i, j) = g k n i j := by
  cases n with
  | zero =>
    show (if (on 0 (k, i, j) && !false) = true then ((weight (k, i, j) : ℕ) : ℤ) else 0) = _
    rw [on_eq, hit_zero, Bool.not_false, Bool.and_true]
    rfl
  | succ n =>
    show (if (on (n + 1) (k, i, j) && !on n (k, i, j)) = true then
      ((weight (k, i, j) : ℕ) : ℤ) else 0) = _
    rw [on_eq, on_eq, hit_succ]
    rfl

lemma sector_eq (k : Bool) (n : ℕ) : sector k n = S k n := by
  unfold sector S BX
  have e : ∀ i, ∑' j : ℕ, fresh n (k, i, j) = ∑ j ∈ Finset.range (n + 1), g k n i j := by
    intro i
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · exact Finset.sum_congr rfl (fun j _ => fresh_eq k n i j)
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [fresh_eq]
      exact Hb k n i j (by omega)
  rw [tsum_congr e, tsum_eq_sum (s := Finset.range (2 * n + 1))]
  intro i hi
  rw [Finset.mem_range] at hi
  exact Finset.sum_eq_zero (fun j _ => Hb k n i j (by omega))

lemma a_eq (n : ℕ) : a n = S false n + S true n := by
  unfold a
  rw [sector_eq, sector_eq]

lemma a_rec (n : ℕ) (hn : 12 < n) : a n = 2 * a (n - 4) - a (n - 8) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 8 ≤ n by omega)
  rw [show m + 8 - 4 = m + 4 by omega, show m + 8 - 8 = m by omega, a_eq, a_eq, a_eq]
  have := recT m (by omega)
  linarith

lemma a_val (n : ℕ) (hn : n < 21) : a n = vals.getD n 0 := by
  rw [a_eq, vals_eq n hn]

lemma mono (n : ℕ) (c : ℤ) (k : ℕ) :
    coeff n ((c : PowerSeries ℤ) * X ^ k) = if n = k then c else 0 := by
  rw [← zsmul_eq_mul, map_zsmul, coeff_X_pow]
  split_ifs <;> simp

lemma gf : mk a * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2) =
    (1 + 8 * X + 32 * X ^ 2 + 32 * X ^ 3 + 70 * X ^ 4 + 24 * X ^ 5 +
      72 * X ^ 6 + 49 * X ^ 8 - 8 * X ^ 10 + 16 * X ^ 11 - 8 * X ^ 12 : PowerSeries ℤ) := by
  have e1 : mk a * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2) =
      mk a - mk a * X ^ 4 - mk a * X ^ 4 + mk a * X ^ 8 := by ring
  have e2 : (1 + 8 * X + 32 * X ^ 2 + 32 * X ^ 3 + 70 * X ^ 4 + 24 * X ^ 5 +
      72 * X ^ 6 + 49 * X ^ 8 - 8 * X ^ 10 + 16 * X ^ 11 - 8 * X ^ 12 : PowerSeries ℤ) =
      ((1 : ℤ) : PowerSeries ℤ) * X ^ 0 + ((8 : ℤ) : PowerSeries ℤ) * X ^ 1 +
      ((32 : ℤ) : PowerSeries ℤ) * X ^ 2 + ((32 : ℤ) : PowerSeries ℤ) * X ^ 3 +
      ((70 : ℤ) : PowerSeries ℤ) * X ^ 4 + ((24 : ℤ) : PowerSeries ℤ) * X ^ 5 +
      ((72 : ℤ) : PowerSeries ℤ) * X ^ 6 + ((49 : ℤ) : PowerSeries ℤ) * X ^ 8 +
      ((-8 : ℤ) : PowerSeries ℤ) * X ^ 10 + ((16 : ℤ) : PowerSeries ℤ) * X ^ 11 +
      ((-8 : ℤ) : PowerSeries ℤ) * X ^ 12 := by
    push_cast
    ring
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, mono]
  simp only [coeff_mul_X_pow', coeff_mk]
  by_cases hn : n < 13
  · have v : ∀ m, m < 21 → a m = vals.getD m 0 := a_val
    interval_cases n <;> norm_num [v, vals]
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), a_rec n (by omega)]
    ring

end FRESH1KN56

theorem OMA.solution : type_of% @OMA.S_oeis_a322056_c2.main :=
  ⟨fun n hn => FRESH1KN56.a_rec n hn, FRESH1KN56.gf⟩
