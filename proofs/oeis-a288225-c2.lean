import OMAStatements.S_oeis_a288225_c2
import Mathlib

namespace PRED23A288225

open OMA.S_oeis_a288225_c2

/-! ### The word as a substitution on three blocks -/

inductive L : Type
  | X : L
  | Y : L
  | T : L

def val : L → List ℕ
  | L.X => [0, 0]
  | L.Y => [1, 0]
  | L.T => [0, 1, 0]

def phi : L → List L
  | L.X => [L.Y, L.X]
  | L.Y => [L.T]
  | L.T => [L.X, L.Y]

theorem step_X (l : List ℕ) : step (0 :: 0 :: l) = 1 :: 0 :: 0 :: 0 :: step l := by
  simp [step]

theorem step_Y (l : List ℕ) : step (1 :: 0 :: l) = 0 :: 1 :: 0 :: step l := by
  simp [step]

theorem step_T (l : List ℕ) : step (0 :: 1 :: 0 :: l) = 0 :: 0 :: 1 :: 0 :: step l := by
  simp [step]

theorem step_flat (v : List L) : step (v.flatMap val) = (v.flatMap phi).flatMap val := by
  induction v with
  | nil => simp [step]
  | cons x v ih =>
    cases x
    · have h : (L.X :: v).flatMap val = 0 :: 0 :: v.flatMap val := by simp [val]
      rw [h, step_X, ih]
      simp [val, phi]
    · have h : (L.Y :: v).flatMap val = 1 :: 0 :: v.flatMap val := by simp [val]
      rw [h, step_Y, ih]
      simp [val, phi]
    · have h : (L.T :: v).flatMap val = 0 :: 1 :: 0 :: v.flatMap val := by simp [val]
      rw [h, step_T, ih]
      simp [val, phi]

/-- The iterates of the substitution. -/
def V : ℕ → List L
  | 0 => [L.X]
  | n + 1 => (V n).flatMap phi

theorem iter_eq (n : ℕ) : iter n = (V n).flatMap val := by
  induction n with
  | zero => simp [iter, V, val]
  | succ n ih => rw [iter, ih, step_flat, V]

theorem V_prefix (n : ℕ) : V n <+: V (n + 3) := by
  induction n with
  | zero => exact ⟨[L.Y, L.T, L.Y, L.X], by simp [V, phi]⟩
  | succ n ih => exact ih.flatMap phi

/-- The iterates along which the word converges. -/
def U (n : ℕ) : List L := V (3 * n + 2)

theorem U_prefix_le {m n : ℕ} (h : m ≤ n) : U m <+: U n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (V_prefix (3 * n + 2))

theorem length_phi3 (v : List L) :
    2 * v.length ≤ (((v.flatMap phi).flatMap phi).flatMap phi).length := by
  induction v with
  | nil => simp
  | cons x v ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_append, List.length_append,
      List.length_cons]
    have : 2 ≤ (((phi x).flatMap phi).flatMap phi).length := by cases x <;> decide
    omega

theorem length_val (v : List L) : v.length ≤ (v.flatMap val).length := by
  induction v with
  | nil => simp
  | cons x v ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (val x).length := by cases x <;> decide
    omega

theorem length_U (n : ℕ) : n + 1 ≤ (U n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : 2 * (U n).length ≤ (U (n + 1)).length := length_phi3 (V (3 * n + 2))
    omega

theorem length_F (n : ℕ) : n + 1 ≤ ((U n).flatMap val).length :=
  (length_U n).trans (length_val _)

theorem F_eq (n : ℕ) : iter (3 * n + 2) = (U n).flatMap val := iter_eq (3 * n + 2)

theorem length_val2 (v : List L) : 2 * v.length ≤ (v.flatMap val).length := by
  induction v with
  | nil => simp
  | cons x v ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 2 ≤ (val x).length := by cases x <;> decide
    omega

theorem length_U2 (n : ℕ) : 2 * n + 3 ≤ (U n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : 2 * (U n).length ≤ (U (n + 1)).length := length_phi3 (V (3 * n + 2))
    omega

/-! ### Prefixes of images -/

theorem pre_app {α : Type} : ∀ (a b p : List α), p <+: a ++ b →
    p <+: a ∨ ∃ r, p = a ++ r ∧ r <+: b
  | [], _, p, h => Or.inr ⟨p, rfl, h⟩
  | _ :: _, _, [], _ => Or.inl List.nil_prefix
  | x :: a, b, y :: p, h => by
    rw [List.cons_append, List.cons_prefix_cons] at h
    obtain ⟨rfl, h⟩ := h
    rcases pre_app a b p h with h1 | ⟨r, rfl, hr⟩
    · exact Or.inl (List.cons_prefix_cons.2 ⟨rfl, h1⟩)
    · exact Or.inr ⟨r, rfl, hr⟩

theorem pre_three {α : Type} {x y z : α} {p : List α} (h : p <+: [x, y, z]) :
    p = [] ∨ p = [x] ∨ p = [x, y] ∨ p = [x, y, z] := by
  have h := List.prefix_iff_eq_take.1 h
  generalize p.length = k at h
  rcases k with _ | _ | _ | k <;> simp at h <;> simp [h]

theorem pre_two {α : Type} {x y : α} {p : List α} (h : p <+: [x, y]) :
    p = [] ∨ p = [x] ∨ p = [x, y] := by
  have h := List.prefix_iff_eq_take.1 h
  generalize p.length = k at h
  rcases k with _ | _ | k <;> simp at h <;> simp [h]

theorem pre_one {α : Type} {x : α} {p : List α} (h : p <+: [x]) : p = [] ∨ p = [x] := by
  have h := List.prefix_iff_eq_take.1 h
  generalize p.length = k at h
  rcases k with _ | k <;> simp at h <;> simp [h]

def TailL (s : List L) : Prop := s = [] ∨ s = [L.Y] ∨ s = [L.X]

def TailN (s : List ℕ) : Prop := s = [] ∨ s = [0] ∨ s = [1] ∨ s = [0, 1]

theorem split_phi (x : L) (p : List L) (h : p <+: phi x) : TailL p ∨ p = phi x := by
  cases x
  · rcases pre_two h with h | h | h <;> simp [h, TailL, phi]
  · rcases pre_one h with h | h <;> simp [h, TailL, phi]
  · rcases pre_two h with h | h | h <;> simp [h, TailL, phi]

theorem split_val (x : L) (p : List ℕ) (h : p <+: val x) : TailN p ∨ p = val x := by
  cases x
  · rcases pre_two h with h | h | h <;> simp [h, TailN, val]
  · rcases pre_two h with h | h | h <;> simp [h, TailN, val]
  · rcases pre_three h with h | h | h | h <;> simp [h, TailN, val]

theorem decomp {α : Type} (f : L → List α) (T : List α → Prop) (h0 : T [])
    (hf : ∀ x p, p <+: f x → T p ∨ p = f x) :
    ∀ (v : List L) (p : List α), p <+: v.flatMap f →
      ∃ q s, q <+: v ∧ p = q.flatMap f ++ s ∧ T s := by
  intro v
  induction v with
  | nil =>
    intro p hp
    have : p = [] := by simpa using hp
    exact ⟨[], [], List.prefix_rfl, by simp [this], h0⟩
  | cons x v ih =>
    intro p hp
    rw [List.flatMap_cons] at hp
    rcases pre_app _ _ _ hp with h | ⟨r, rfl, hr⟩
    · rcases hf x p h with h1 | h1
      · exact ⟨[], p, List.nil_prefix, by simp, h1⟩
      · exact ⟨[x], [], List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩, by simp [h1], h0⟩
    · obtain ⟨q, s, hq, rfl, hs⟩ := ih r hr
      exact ⟨x :: q, s, List.cons_prefix_cons.2 ⟨rfl, hq⟩, by simp, hs⟩

/-! ### Weights -/

/-- The sum of the weights `x`, `y`, `z` of the letters. -/
def S (x y z : ℝ) : List L → ℝ
  | [] => 0
  | L.X :: v => x + S x y z v
  | L.Y :: v => y + S x y z v
  | L.T :: v => z + S x y z v

theorem S_append (x y z : ℝ) (u v : List L) : S x y z (u ++ v) = S x y z u + S x y z v := by
  induction u with
  | nil => simp [S]
  | cons c u ih => cases c <;> simp only [List.cons_append, S, ih] <;> ring

theorem S_phi (x y z : ℝ) (v : List L) :
    S x y z (v.flatMap phi) = S (x + y) z (x + y) v := by
  induction v with
  | nil => simp [S]
  | cons c v ih =>
    rw [List.flatMap_cons, S_append, ih]
    cases c <;> simp only [phi, S] <;> ring

theorem S_rec (m : ℝ) (hm : m ^ 2 - 5 * m + 5 = 0) (v : List L) :
    S (7 - 2 * m) (4 - m) (7 - 2 * m) v = (3 - m) * S (4 - m) (3 - m) (4 - m) v := by
  induction v with
  | nil => simp [S]
  | cons c v ih =>
    cases c <;> simp only [S, ih]
    · linear_combination (-1) * hm
    · linear_combination (-1) * hm
    · linear_combination (-1) * hm

theorem bound2 (m : ℝ) (hm : m ^ 2 - 5 * m + 5 = 0) (h1 : 3.61 ≤ m) (h2 : m ≤ 3.62)
    (n : ℕ) : ∀ p, p <+: V n → |S (4 - m) (3 - m) (4 - m) p| ≤ 2 := by
  norm_num at h1 h2
  have tail : ∀ s, TailL s → |S (4 - m) (3 - m) (4 - m) s| ≤ 62 / 100 := by
    intro s hs
    rcases hs with rfl | rfl | rfl <;> simp only [S] <;>
      rw [abs_le] <;> constructor <;> linarith
  induction n with
  | zero =>
    intro p hp
    have hp : p = [] ∨ p = [L.X] := pre_one hp
    have : TailL p := by
      rcases hp with h | h <;> simp [h, TailL]
    have := tail p this
    linarith
  | succ n ih =>
    intro p hp
    obtain ⟨q, s, hq, rfl, hs⟩ := decomp phi TailL (Or.inl rfl) split_phi (V n) p hp
    have i2 := ih q hq
    have h3 := tail s hs
    rw [S_append, S_phi]
    have e1 : S (4 - m + (3 - m)) (4 - m) (4 - m + (3 - m)) q =
        S (7 - 2 * m) (4 - m) (7 - 2 * m) q := by
      congr 1 <;> ring
    rw [e1, S_rec m hm]
    have b1 : |(3 - m) * S (4 - m) (3 - m) (4 - m) q| ≤ 62 / 100 * 2 := by
      rw [abs_mul]
      refine mul_le_mul ?_ i2 (abs_nonneg _) (by norm_num)
      rw [abs_le]
      constructor <;> linarith
    exact (abs_add_le _ _).trans (by linarith)

theorem bound1 (m : ℝ) (hm : m ^ 2 - 5 * m + 5 = 0) (h1 : 3.61 ≤ m) (h2 : m ≤ 3.62)
    (n : ℕ) (p : List L) (hp : p <+: V (n + 1)) : |S 2 (2 - m) (3 - m) p| ≤ 4 := by
  obtain ⟨q, s, hq, rfl, hs⟩ := decomp phi TailL (Or.inl rfl) split_phi (V n) p hp
  have i2 := bound2 m hm h1 h2 n q hq
  norm_num at h1 h2
  have h3 : |S 2 (2 - m) (3 - m) s| ≤ 2 := by
    rcases hs with rfl | rfl | rfl <;> simp only [S] <;>
      rw [abs_le] <;> constructor <;> linarith
  rw [S_append, S_phi]
  have e1 : S (2 + (2 - m)) (3 - m) (2 + (2 - m)) q = S (4 - m) (3 - m) (4 - m) q := by
    congr 1 <;> ring
  rw [e1]
  exact (abs_add_le _ _).trans (by linarith)

/-! ### Counting ones -/

theorem S_count (m : ℝ) (v : List L) :
    ((v.flatMap val).length : ℝ) - m * ((v.flatMap val).count 1 : ℕ) =
      S 2 (2 - m) (3 - m) v := by
  induction v with
  | nil => simp [S]
  | cons c v ih =>
    rw [List.flatMap_cons, List.length_append, List.count_append]
    cases c
    · have h1 : (val L.X).length = 2 := rfl
      have h2 : (val L.X).count 1 = 0 := by decide
      rw [h1, h2, S, ← ih]
      push_cast
      ring
    · have h1 : (val L.Y).length = 2 := rfl
      have h2 : (val L.Y).count 1 = 1 := by decide
      rw [h1, h2, S, ← ih]
      push_cast
      ring
    · have h1 : (val L.T).length = 3 := rfl
      have h2 : (val L.T).count 1 = 1 := by decide
      rw [h1, h2, S, ← ih]
      push_cast
      ring

/-- The word of a letter after two substitutions. -/
def g : L → List ℕ
  | L.X => [0, 1, 0, 1, 0, 0, 0]
  | L.Y => [0, 0, 1, 0]
  | L.T => [1, 0, 0, 0, 0, 1, 0]

theorem g_eq (v : List L) : ((v.flatMap phi).flatMap phi).flatMap val = v.flatMap g := by
  induction v with
  | nil => simp
  | cons c v ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_append, ih, List.flatMap_cons]
    have : ((phi c).flatMap phi).flatMap val = g c := by cases c <;> rfl
    rw [this]

def TailG (s : List ℕ) : Prop :=
  13 * s.count 1 ≤ 4 * s.length + 10 ∧ s.length ≤ 4 * s.count 1 + 2

theorem split_g (x : L) (p : List ℕ) (h : p <+: g x) : TailG p ∨ p = g x := by
  have h := List.prefix_iff_eq_take.1 h
  generalize p.length = k at h
  cases x
  · rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [g] at h <;> subst h <;>
      first
        | exact Or.inr rfl
        | exact Or.inl (by unfold TailG; decide)
  · rcases k with _ | _ | _ | _ | k <;> simp [g] at h <;> subst h <;>
      first
        | exact Or.inr rfl
        | exact Or.inl (by unfold TailG; decide)
  · rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [g] at h <;> subst h <;>
      first
        | exact Or.inr rfl
        | exact Or.inl (by unfold TailG; decide)

theorem crude_g (v : List L) : 13 * (v.flatMap g).count 1 ≤ 4 * (v.flatMap g).length ∧
    (v.flatMap g).length ≤ 4 * (v.flatMap g).count 1 := by
  induction v with
  | nil => simp
  | cons c v ih =>
    rw [List.flatMap_cons, List.length_append, List.count_append]
    have h : 13 * (g c).count 1 ≤ 4 * (g c).length ∧ (g c).length ≤ 4 * (g c).count 1 := by
      cases c <;> decide
    omega

theorem crude (n : ℕ) (p : List ℕ) (hp : p <+: (U n).flatMap val) : TailG p := by
  have e : (U n).flatMap val = (V (3 * n)).flatMap g := g_eq (V (3 * n))
  rw [e] at hp
  obtain ⟨q, s, -, rfl, hs⟩ :=
    decomp g TailG (by unfold TailG; decide) split_g (V (3 * n)) p hp
  have h := crude_g q
  unfold TailG at hs ⊢
  rw [List.length_append, List.count_append]
  omega

/-- The three facts on the number of ones in a prefix. -/
theorem key (m : ℝ) (hm : m ^ 2 - 5 * m + 5 = 0) (h1 : 3.61 ≤ m) (h2 : m ≤ 3.62) (N : ℕ)
    (l : List ℕ) (hl : l <+: (U N).flatMap val) :
    13 * l.count 1 ≤ 4 * l.length + 10 ∧ l.length ≤ 4 * l.count 1 + 2 ∧
      |(l.length : ℝ) - m * (l.count 1 : ℕ)| ≤ 7 := by
  have hc := crude N l hl
  unfold TailG at hc
  refine ⟨hc.1, hc.2, ?_⟩
  clear hc
  obtain ⟨p, t, hp, rfl, hT⟩ := decomp val TailN (Or.inl rfl) split_val (U N) l hl
  have hb := bound1 m hm h1 h2 (3 * N + 1) p hp
  rw [← S_count] at hb
  norm_num at h1 h2
  rw [List.length_append, List.count_append]
  generalize (p.flatMap val).count 1 = z at *
  generalize (p.flatMap val).length = l at *
  have ht2 : (t.length = 0 ∧ t.count 1 = 0) ∨ (t.length = 1 ∧ t.count 1 = 0) ∨
      (t.length = 1 ∧ t.count 1 = 1) ∨ (t.length = 2 ∧ t.count 1 = 1) := by
    rcases hT with rfl | rfl | rfl | rfl <;> simp
  rw [abs_le] at hb ⊢
  obtain ⟨b1, b2⟩ := hb
  rcases ht2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;>
    push_cast <;> constructor <;> linarith

/-! ### Positions -/

theorem pos_spec : ∀ (l : List ℕ) (n : ℕ), 1 ≤ n → n ≤ l.count 1 →
    ∃ p, p ++ [1] <+: l ∧ p.count 1 = n - 1 ∧ pos n l = p.length + 1 := by
  intro l
  induction l with
  | nil =>
    intro n h1 h2
    rw [List.count_nil] at h2
    omega
  | cons b w ih =>
    intro n h1 h2
    by_cases hb : b = 1
    · subst hb
      rw [List.count_cons_self] at h2
      by_cases hn : n = 1
      · subst hn
        exact ⟨[], List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩, by simp, by simp [pos]⟩
      · obtain ⟨p, hp, hc, hq⟩ := ih (n - 1) (by omega) (by omega)
        refine ⟨1 :: p, List.cons_prefix_cons.2 ⟨rfl, hp⟩, ?_, ?_⟩
        · rw [List.count_cons_self]
          omega
        · rw [pos, if_pos rfl, if_neg hn, hq, List.length_cons]
    · rw [List.count_cons_of_ne hb] at h2
      obtain ⟨p, hp, hc, hq⟩ := ih n h1 h2
      refine ⟨b :: p, List.cons_prefix_cons.2 ⟨rfl, hp⟩, ?_, ?_⟩
      · rw [List.count_cons_of_ne hb, hc]
      · rw [pos, if_neg hb, hq, List.length_cons]

theorem pos_append (r : List ℕ) : ∀ (l : List ℕ) (n : ℕ), 1 ≤ n → n ≤ l.count 1 →
    pos n (l ++ r) = pos n l := by
  intro l
  induction l with
  | nil =>
    intro n h1 h2
    rw [List.count_nil] at h2
    omega
  | cons b w ih =>
    intro n h1 h2
    rw [List.cons_append, pos, pos]
    by_cases hb : b = 1
    · subst hb
      rw [List.count_cons_self] at h2
      by_cases hn : n = 1
      · rw [if_pos rfl, if_pos hn, if_pos rfl, if_pos hn]
      · rw [if_pos rfl, if_neg hn, if_pos rfl, if_neg hn, ih (n - 1) (by omega) (by omega)]
    · rw [List.count_cons_of_ne hb] at h2
      rw [if_neg hb, if_neg hb, ih n h1 h2]

theorem exists_root : ∃ m : ℝ, m = (5 + Real.sqrt 5) / 2 ∧ 3.61 ≤ m ∧ m < 3.62 ∧
    m ^ 2 - 5 * m + 5 = 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨(5 + Real.sqrt 5) / 2, rfl, ?_, ?_, ?_⟩
  · have : (2.22 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
    norm_num at this ⊢
    linarith
  · have : Real.sqrt 5 < 2.24 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    norm_num at this ⊢
    linarith
  · linear_combination h5 / 4

theorem count_F (k : ℕ) : k + 1 ≤ ((U k).flatMap val).count 1 := by
  have h := crude k _ (List.prefix_rfl)
  unfold TailG at h
  have h1 := length_val2 (U k)
  have h2 := length_U2 k
  omega

theorem pos_F {n j k : ℕ} (hn : 1 ≤ n) (hj : n ≤ ((U j).flatMap val).count 1) (h : j ≤ k) :
    pos n ((U k).flatMap val) = pos n ((U j).flatMap val) := by
  obtain ⟨t, ht⟩ := (U_prefix_le h).flatMap val
  rw [← ht, pos_append t _ n hn hj]

theorem a_eq (n : ℕ) : a n = pos n ((U n).flatMap val) := by
  rw [a, F_eq]

theorem U_zero : (U 0).flatMap val = [0, 1, 0, 1, 0, 0, 0] := by decide

theorem a_one : a 1 = 2 := by
  rw [a_eq, pos_F (j := 0) (le_refl 1) (by rw [U_zero]; decide) (Nat.zero_le 1), U_zero]
  decide

theorem a_two : a 2 = 4 := by
  rw [a_eq, pos_F (j := 0) (by norm_num) (by rw [U_zero]; decide) (Nat.zero_le 2), U_zero]
  decide

theorem final : (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, n ≤ k →
      n ≤ (iter (3 * k + 2)).count 1 ∧ pos n (iter (3 * k + 2)) = a n) ∧
    ∃ m : ℝ, m = (5 + Real.sqrt 5) / 2 ∧ (3.61 ≤ m ∧ m < 3.62) ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds m) ∧
      ∀ n : ℕ, 1 ≤ n →
        ((-1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1) ↔ 3 ≤ n) := by
  constructor
  · intro n hn k hk
    have h1 := count_F k
    have h2 := count_F n
    rw [F_eq, a_eq]
    exact ⟨by omega, pos_F hn (by omega) hk⟩
  obtain ⟨m, h0, h1, h2, hm⟩ := exists_root
  have K : ∀ n : ℕ, 1 ≤ n → 13 * n ≤ 4 * a n + 10 ∧ a n + 1 ≤ 4 * n ∧
      |(a n : ℝ) - m * n| ≤ 7 := by
    intro n hn
    have hc := count_F n
    obtain ⟨p, hp, hpc, hpos⟩ := pos_spec ((U n).flatMap val) n hn (by omega)
    rw [← a_eq] at hpos
    have h := key m hm h1 h2.le n _ hp
    have h' := (key m hm h1 h2.le n p ((List.prefix_append p [1]).trans hp)).2.1
    have e1 : (p ++ [1]).length = a n := by
      rw [List.length_append, List.length_singleton, hpos]
    have e2 : (p ++ [1]).count 1 = n := by
      rw [List.count_append, List.count_singleton_self, hpc]
      omega
    rw [e1, e2] at h
    exact ⟨h.1, by omega, h.2.2⟩
  refine ⟨m, h0, ⟨h1, h2⟩, ?_, ?_⟩
  · have hlim : Filter.Tendsto (fun n : ℕ => (7 : ℝ) / n) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 7
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (a n : ℝ) / n - m = ((a n : ℝ) - m * n) / n := by
      field_simp
    rw [Real.dist_eq, e, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (K n hn).2.2 hpos.le
  · intro n hn1
    constructor
    · rintro ⟨-, h⟩
      by_contra hn
      rcases (by omega : n = 1 ∨ n = 2) with h3 | h3
      · subst h3
        rw [a_one] at h
        norm_num at h h1
        linarith
      · subst h3
        rw [a_two] at h
        norm_num at h h1
        linarith
    intro hn
    obtain ⟨k1, k2, -⟩ := K n (by omega)
    norm_num at h1 h2
    have hpos : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have k2' : (a n : ℝ) ≤ 4 * n := by exact_mod_cast (by omega : a n ≤ 4 * n)
    have k3 : (263 : ℝ) * n ≤ 100 * a n := by
      have : 263 * n ≤ 100 * a n := by
        rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with h | h | h
        · subst h
          omega
        · subst h
          omega
        · omega
      exact_mod_cast this
    constructor
    · have : (a n : ℝ) / n < m + 1 := by
        rw [div_lt_iff₀ hpos]
        nlinarith
      linarith
    · have : m - 1 < (a n : ℝ) / n := by
        rw [lt_div_iff₀ hpos]
        nlinarith
      linarith

end PRED23A288225

theorem OMA.solution : type_of% @OMA.S_oeis_a288225_c2.main :=
  PRED23A288225.final
