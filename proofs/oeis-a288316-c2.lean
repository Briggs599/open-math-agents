import OMAStatements.S_oeis_a288316_c2
import Mathlib

namespace RR2A288316

open OMA.S_oeis_a288316_c2

/-! ### The word after its first 1 is a substitution on the gaps 4, 6, 7 -/

inductive L : Type
  | A : L
  | B : L
  | C : L

def val : L → List ℕ
  | L.A => [0, 0, 0, 1]
  | L.B => [0, 0, 0, 0, 0, 1]
  | L.C => [0, 0, 0, 0, 0, 0, 1]

def phi : L → List L
  | L.A => [L.C]
  | L.B => [L.A, L.C]
  | L.C => [L.A, L.A, L.B]

def V : ℕ → List L
  | 0 => []
  | n + 1 => L.C :: (V n).flatMap phi

/-- The images of the gap blocks under one pass. -/
def T : List L → List ℕ
  | [] => []
  | L.A :: v => 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: T v
  | L.B :: v => 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: T v
  | L.C :: v => 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: T v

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

theorem pre_four {α : Type} {x y z w : α} {p : List α} (h : p <+: [x, y, z, w]) :
    p = [] ∨ p = [x] ∨ p = [x, y] ∨ p = [x, y, z] ∨ p = [x, y, z, w] := by
  have h := List.prefix_iff_eq_take.1 h
  generalize p.length = k at h
  rcases k with _ | _ | _ | _ | k <;> simp at h <;> simp [h]

theorem pre_two {α : Type} {x y : α} {p : List α} (h : p <+: [x, y]) :
    p = [] ∨ p = [x] ∨ p = [x, y] := by
  have h := List.prefix_iff_eq_take.1 h
  generalize p.length = k at h
  rcases k with _ | _ | k <;> simp at h <;> simp [h]

theorem pre_one {α : Type} {x : α} {p : List α} (h : p <+: [x]) : p = [] ∨ p = [x] := by
  have h := List.prefix_iff_eq_take.1 h
  generalize p.length = k at h
  rcases k with _ | k <;> simp at h <;> simp [h]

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
/-! ### One pass on the blocks -/

theorem step_A (l : List ℕ) : step (0 :: 0 :: 0 :: 1 :: l) =
    0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: step l := by
  simp [step]

theorem step_B (l : List ℕ) : step (0 :: 0 :: 0 :: 0 :: 0 :: 1 :: l) =
    0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: step l := by
  simp [step]

theorem step_C (l : List ℕ) : step (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 1 :: l) =
    0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: step l := by
  simp [step]

theorem T_rot (v : List L) :
    T v ++ [0, 0, 0, 1] = 0 :: 0 :: 0 :: 1 :: (v.flatMap phi).flatMap val := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    cases c
    · show 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: (T v ++ [0, 0, 0, 1]) = _
      rw [ih]
      all_goals rfl
    · show 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: (T v ++ [0, 0, 0, 1]) = _
      rw [ih]
      all_goals rfl
    · show 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 1 :: 0 :: 0 ::
        (T v ++ [0, 0, 0, 1]) = _
      rw [ih]
      all_goals rfl

theorem T_one (c : L) (v : List L) : T [c] <+: T (c :: v) := by
  cases c <;> exact ⟨T v, rfl⟩

theorem step_block (c : L) : ∀ k < 8, step ((val c).take k) <+: T [c] := by
  cases c <;> decide

theorem len_val (c : L) : (val c).length < 8 := by
  cases c <;> decide

theorem step_pre : ∀ (v : List L) (p : List ℕ), p <+: v.flatMap val → step p <+: T v := by
  intro v
  induction v with
  | nil =>
    intro p hp
    have : p = [] := by simpa using hp
    subst this
    exact ⟨[], rfl⟩
  | cons c v ih =>
    intro p hp
    rw [List.flatMap_cons] at hp
    rcases pre_app _ _ _ hp with h | ⟨r, rfl, hr⟩
    · have h1 := List.prefix_iff_eq_take.1 h
      have h2 := step_block c p.length (lt_of_le_of_lt h.length_le (len_val c))
      rw [← h1] at h2
      exact h2.trans (T_one c v)
    · obtain ⟨t, ht⟩ := ih r hr
      refine ⟨t, ?_⟩
      cases c
      · show step (0 :: 0 :: 0 :: 1 :: r) ++ t = _
        rw [step_A, T, ← ht]
        all_goals rfl
      · show step (0 :: 0 :: 0 :: 0 :: 0 :: 1 :: r) ++ t = _
        rw [step_B, T, ← ht]
        all_goals rfl
      · show step (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 1 :: r) ++ t = _
        rw [step_C, T, ← ht]
        all_goals rfl

def O (v : List L) : List ℕ := 0 :: 0 :: 0 :: 1 :: v.flatMap val

theorem step_O (v : List L) (p : List ℕ) (hp : p <+: O v) :
    step p <+: O (L.C :: v.flatMap phi) := by
  have hp' : p <+: [0, 0, 0, 1] ++ v.flatMap val := hp
  rcases pre_app _ _ _ hp' with h | ⟨r, rfl, hr⟩
  · rcases pre_four h with rfl | rfl | rfl | rfl | rfl
    · exact List.nil_prefix
    · exact ⟨0 :: 0 :: 1 :: (L.C :: v.flatMap phi).flatMap val, rfl⟩
    · exact ⟨(L.C :: v.flatMap phi).flatMap val, rfl⟩
    · exact ⟨0 :: 0 :: 0 :: 0 :: 0 :: 1 :: (v.flatMap phi).flatMap val, rfl⟩
    · exact ⟨0 :: 0 :: 0 :: 1 :: (v.flatMap phi).flatMap val, rfl⟩
  · obtain ⟨t, ht⟩ := step_pre v r hr
    refine ⟨t ++ [0, 0, 0, 1], ?_⟩
    show step (0 :: 0 :: 0 :: 1 :: r) ++ (t ++ [0, 0, 0, 1]) = _
    rw [step_A]
    show 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: (step r ++ (t ++ [0, 0, 0, 1])) = _
    rw [← List.append_assoc, ht, T_rot]
    all_goals rfl

theorem iter_pre (n : ℕ) : iter n <+: O (V n) := by
  induction n with
  | zero => exact ⟨[0, 1], rfl⟩
  | succ n ih => exact step_O (V n) _ ih

theorem len_step (l : List ℕ) : l.length ≤ (step l).length := by
  induction l using step.induct <;> simp_all [step] <;> omega

theorem len_iter (n : ℕ) : ∃ l, iter n = 0 :: 0 :: l ∧ n ≤ l.length := by
  induction n with
  | zero => exact ⟨[], rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨l, hl, hn⟩ := ih
    refine ⟨0 :: 1 :: step l, ?_, ?_⟩
    · rw [iter, hl, step]
    · have := len_step l
      rw [List.length_cons, List.length_cons]
      omega

theorem V_prefix (n : ℕ) : V n <+: V (n + 1) := by
  induction n with
  | zero => exact List.nil_prefix
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t.flatMap phi, ?_⟩
    show L.C :: ((V n).flatMap phi ++ t.flatMap phi) = L.C :: (V (n + 1)).flatMap phi
    rw [← ht, List.flatMap_append]

theorem V_prefix_le {m n : ℕ} (h : m ≤ n) : V m <+: V n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (V_prefix n)

theorem O_mono {u v : List L} (h : u <+: v) : O u <+: O v := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.flatMap val, ?_⟩
  show 0 :: 0 :: 0 :: 1 :: (u.flatMap val ++ t.flatMap val) =
    0 :: 0 :: 0 :: 1 :: (u ++ t).flatMap val
  rw [List.flatMap_append]

theorem length_phi (v : List L) : v.length ≤ (v.flatMap phi).length := by
  induction v with
  | nil => simp
  | cons x v ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (phi x).length := by cases x <;> simp [phi]
    omega

theorem length_V (n : ℕ) : n ≤ (V n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := length_phi (V n)
    rw [V, List.length_cons]
    omega

/-! ### Letters, counts and positions -/

theorem pre_get {u w : List ℕ} (h : u <+: w) {i x : ℕ} (hx : u[i]? = some x) :
    w[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.1 hx
  rw [List.getElem?_append_left hi]
  exact hx

theorem W_get (k : ℕ) (Y : List ℕ) (hY : Y <+: O (V k)) (i x : ℕ) (hx : Y[i]? = some x) :
    W i = x := by
  have h : i < (iter (i + 1)).length := by
    obtain ⟨l, hl, hn⟩ := len_iter (i + 1)
    rw [hl, List.length_cons, List.length_cons]
    omega
  have h0 : W i = (iter (i + 1))[i] := by
    rw [W, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  have h1 : (iter (i + 1))[i]? = some (W i) := by
    rw [List.getElem?_eq_getElem h, h0]
  have a := pre_get ((iter_pre (i + 1)).trans (O_mono (V_prefix_le (le_max_right k (i + 1))))) h1
  have b := pre_get (hY.trans (O_mono (V_prefix_le (le_max_left k (i + 1))))) hx
  exact Option.some.inj (a.symm.trans b)

theorem count_pre (Y : List ℕ) : (∀ i x, Y[i]? = some x → W i = x) →
    Nat.count (fun i => W i = 1) Y.length = Y.count 1 := by
  refine List.reverseRecOn (motive := fun Y => (∀ i x, Y[i]? = some x → W i = x) →
    Nat.count (fun i => W i = 1) Y.length = Y.count 1) Y ?_ ?_
  · intro _
    simp
  · intro Y x ih h
    have h1 : W Y.length = x := h _ _ (by simp)
    have h2 := ih (fun i y hy => h i y (pre_get ⟨[x], rfl⟩ hy))
    rw [List.length_append, List.length_singleton, Nat.count_succ, h2, h1, List.count_append]
    by_cases hx : x = 1
    · rw [if_pos hx, hx, List.count_singleton_self]
    · have h0 : List.count 1 [x] = 0 :=
        List.count_eq_zero_of_not_mem (fun hm => hx (List.mem_singleton.1 hm).symm)
      rw [if_neg hx, h0]

/-! ### Weights -/

def S (x y z : ℝ) : List L → ℝ
  | [] => 0
  | L.A :: v => x + S x y z v
  | L.B :: v => y + S x y z v
  | L.C :: v => z + S x y z v

theorem S_append (x y z : ℝ) (u v : List L) : S x y z (u ++ v) = S x y z u + S x y z v := by
  induction u with
  | nil => simp [S]
  | cons c u ih => cases c <;> simp only [List.cons_append, S, ih] <;> ring

theorem S_phi (x y z : ℝ) (v : List L) :
    S x y z (v.flatMap phi) = S z (x + z) (2 * x + y) v := by
  induction v with
  | nil => simp [S]
  | cons c v ih =>
    rw [List.flatMap_cons, S_append, ih]
    cases c <;> simp only [phi, S] <;> ring

theorem S_comb (a b x y z x' y' z' : ℝ) (v : List L) :
    S (a * x + b * x') (a * y + b * y') (a * z + b * z') v =
      a * S x y z v + b * S x' y' z' v := by
  induction v with
  | nil => simp [S]
  | cons c v ih => cases c <;> simp only [S, ih] <;> ring

theorem S_smul (a x y z : ℝ) (v : List L) :
    S (a * x) (a * y) (a * z) v = a * S x y z v := by
  induction v with
  | nil => simp [S]
  | cons c v ih => cases c <;> simp only [S, ih] <;> ring

theorem S_mono (x y z x' y' z' : ℝ) (h1 : x ≤ x') (h2 : y ≤ y') (h3 : z ≤ z') (v : List L) :
    S x y z v ≤ S x' y' z' v := by
  induction v with
  | nil => exact le_rfl
  | cons c v ih => cases c <;> simp only [S] <;> linarith

theorem S_const (a : ℝ) (v : List L) : S a a a v = a * (v.length : ℝ) := by
  induction v with
  | nil => simp [S]
  | cons c v ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    cases c <;> simp only [S, ih] <;> ring

theorem S_abs (x y z x' y' z' : ℝ) (h1 : |x| ≤ x') (h2 : |y| ≤ y') (h3 : |z| ≤ z')
    (v : List L) : |S x y z v| ≤ S x' y' z' v := by
  induction v with
  | nil => simp [S]
  | cons c v ih =>
    cases c <;> simp only [S]
    · exact (abs_add_le _ _).trans (add_le_add h1 ih)
    · exact (abs_add_le _ _).trans (add_le_add h2 ih)
    · exact (abs_add_le _ _).trans (add_le_add h3 ih)

def TailL (s : List L) : Prop := s = [] ∨ s = [L.A] ∨ s = [L.A, L.A]

theorem split_phi (x : L) (p : List L) (h : p <+: phi x) : TailL p ∨ p = phi x := by
  cases x
  · rcases pre_one h with h | h <;> simp [h, TailL, phi]
  · rcases pre_two h with h | h | h <;> simp [h, TailL, phi]
  · rcases pre_three h with h | h | h | h <;> simp [h, TailL, phi]

theorem shape (k : ℕ) (p : List L) (hp : p <+: V k) :
    p = [] ∨ ∃ j q s, q <+: V j ∧ TailL s ∧ p = L.C :: (q.flatMap phi ++ s) := by
  rcases k with _ | k
  · left
    simpa [V] using hp
  · rcases p with _ | ⟨c, p⟩
    · exact Or.inl rfl
    · right
      rw [V, List.cons_prefix_cons] at hp
      obtain ⟨rfl, hp⟩ := hp
      obtain ⟨q, s, hq, rfl, hs⟩ := decomp phi TailL (Or.inl rfl) split_phi (V k) p hp
      exact ⟨k, q, s, hq, hs, rfl⟩

theorem S_shape (x y z : ℝ) (q s : List L) : S x y z (L.C :: (q.flatMap phi ++ s)) =
    z + S z (x + z) (2 * x + y) q + S x y z s := by
  rw [S, S_append, S_phi, add_assoc]

/-! ### The elementary bounds -/

theorem bH (k : ℕ) (p : List L) (hp : p <+: V k) : S 1 (-3) (-11) p ≤ 0 := by
  rcases shape k p hp with rfl | ⟨j, q, s, hq, hs, rfl⟩
  · exact le_rfl
  · rw [S_shape]
    have h1 := S_mono (-11) (1 + -11) (2 * 1 + -3) 0 0 0 (by norm_num) (by norm_num)
      (by norm_num) q
    rw [S_const, zero_mul] at h1
    rcases hs with rfl | rfl | rfl <;> simp only [S] <;> linarith

theorem bG (k : ℕ) (p : List L) (hp : p <+: V k) : S (-4) (-3) 1 p ≤ 1 := by
  rcases shape k p hp with rfl | ⟨j, q, s, hq, hs, rfl⟩
  · exact zero_le_one
  · rw [S_shape]
    have h1 := bH j q hq
    have e : S 1 (-4 + 1) (2 * -4 + -3) q = S 1 (-3) (-11) q := by norm_num
    rw [e]
    rcases hs with rfl | rfl | rfl <;> simp only [S] <;> linarith

theorem bF (k : ℕ) (p : List L) (hp : p <+: V k) : S 1 (-1) (-4) p ≤ 0 := by
  rcases shape k p hp with rfl | ⟨j, q, s, hq, hs, rfl⟩
  · exact le_rfl
  · rw [S_shape]
    have h1 := bG j q hq
    have e : S (-4) (1 + -4) (2 * 1 + -1) q = S (-4) (-3) 1 q := by norm_num
    rw [e]
    rcases hs with rfl | rfl | rfl <;> simp only [S] <;> linarith

theorem bE (k : ℕ) (p : List L) (hp : p <+: V k) : S (-2) 0 1 p ≤ 1 := by
  rcases shape k p hp with rfl | ⟨j, q, s, hq, hs, rfl⟩
  · exact zero_le_one
  · rw [S_shape]
    have h1 := bF j q hq
    have e : S 1 (-2 + 1) (2 * -2 + 0) q = S 1 (-1) (-4) q := by norm_num
    rw [e]
    rcases hs with rfl | rfl | rfl <;> simp only [S] <;> linarith

theorem S_six (v : List L) : S 4 6 7 v = 6 * (v.length : ℝ) + S (-2) 0 1 v := by
  have h := S_comb 1 1 6 6 6 (-2) 0 1 v
  rw [S_const] at h
  norm_num at h
  exact h

/-! ### The exact position -/

theorem endY (q : List L) : ∃ Y : List ℕ, 1 :: q.flatMap val = Y ++ [1] ∧
    (Y.length : ℝ) = S 4 6 7 q ∧ Y.count 1 = q.length := by
  induction q with
  | nil => exact ⟨[], rfl, by simp [S], rfl⟩
  | cons c q ih =>
    obtain ⟨Y, h1, h2, h3⟩ := ih
    cases c
    · refine ⟨1 :: 0 :: 0 :: 0 :: Y, ?_, ?_, ?_⟩
      · show 1 :: 0 :: 0 :: 0 :: (1 :: q.flatMap val) = _
        rw [h1]
        all_goals rfl
      · rw [S, ← h2]
        simp only [List.length_cons]
        push_cast
        ring
      · simp [List.count_cons, h3]
    · refine ⟨1 :: 0 :: 0 :: 0 :: 0 :: 0 :: Y, ?_, ?_, ?_⟩
      · show 1 :: 0 :: 0 :: 0 :: 0 :: 0 :: (1 :: q.flatMap val) = _
        rw [h1]
        all_goals rfl
      · rw [S, ← h2]
        simp only [List.length_cons]
        push_cast
        ring
      · simp [List.count_cons, h3]
    · refine ⟨1 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: Y, ?_, ?_, ?_⟩
      · show 1 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: (1 :: q.flatMap val) = _
        rw [h1]
        all_goals rfl
      · rw [S, ← h2]
        simp only [List.length_cons]
        push_cast
        ring
      · simp [List.count_cons, h3]

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : ∃ q : List L, q <+: V n ∧
    (q.length : ℝ) = (n : ℝ) - 1 ∧ (a n : ℝ) = 4 + S 4 6 7 q := by
  have hl : ((V n).take (n - 1)).length = n - 1 := by
    rw [List.length_take]
    have := length_V n
    omega
  have hq : (V n).take (n - 1) <+: V n := List.take_prefix _ _
  generalize (V n).take (n - 1) = q at hl hq
  refine ⟨q, hq, ?_, ?_⟩
  · rw [hl, Nat.cast_sub hn, Nat.cast_one]
  obtain ⟨Y, h1, h2, h3⟩ := endY q
  have hZ : (0 :: 0 :: 0 :: Y) ++ [1] <+: O (V n) := by
    have e : (0 :: 0 :: 0 :: Y) ++ [1] = O q := by
      show 0 :: 0 :: 0 :: (Y ++ [1]) = 0 :: 0 :: 0 :: (1 :: q.flatMap val)
      rw [h1]
    rw [e]
    exact O_mono hq
  have hW : W (0 :: 0 :: 0 :: Y).length = 1 := W_get n _ hZ _ _ (by simp)
  have hc := count_pre (0 :: 0 :: 0 :: Y)
    (fun i x hx => W_get n _ hZ i x (pre_get ⟨[1], rfl⟩ hx))
  have h4 : (0 :: 0 :: 0 :: Y).count 1 = n - 1 := by
    have : (0 :: 0 :: 0 :: Y).count 1 = Y.count 1 := by simp [List.count_cons]
    rw [this, h3, hl]
  rw [h4] at hc
  have h5 := Nat.nth_count (p := fun i => W i = 1) (n := (0 :: 0 :: 0 :: Y).length) hW
  rw [hc] at h5
  have h6 : a n = Y.length + 4 := by
    show Nat.nth (fun i => W i = 1) (n - 1) + 1 = _
    rw [h5, List.length_cons, List.length_cons, List.length_cons]
  rw [h6, Nat.cast_add, h2]
  push_cast
  ring

/-! ### The cubic and the decay of the other two eigenvectors -/

theorem exists_root : ∃ t : ℝ, 18793 / 10000 ≤ t ∧ t ≤ 18795 / 10000 ∧ t ^ 3 - 3 * t - 1 = 0 := by
  have hc : Continuous (fun t : ℝ => t ^ 3 - 3 * t - 1) := by fun_prop
  have h := intermediate_value_Icc (by norm_num : (18793 / 10000 : ℝ) ≤ 18795 / 10000)
    hc.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun t : ℝ => t ^ 3 - 3 * t - 1) (18793 / 10000))
      ((fun t : ℝ => t ^ 3 - 3 * t - 1) (18795 / 10000)) := by
    constructor <;> norm_num
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := h h0
  exact ⟨t, h1, h2, h3⟩

theorem S_root (r : ℝ) (hr : r ^ 3 - 3 * r - 1 = 0) (q s : List L) :
    S 1 (r ^ 2 - 2) r (L.C :: (q.flatMap phi ++ s)) =
      r + r * S 1 (r ^ 2 - 2) r q + S 1 (r ^ 2 - 2) r s := by
  rw [S_shape, ← S_smul]
  have e1 : r * 1 = r := mul_one r
  have e2 : r * (r ^ 2 - 2) = 1 + r := by linear_combination hr
  have e3 : r * r = 2 * 1 + (r ^ 2 - 2) := by ring
  rw [e1, e2, e3]

theorem est (r t : ℝ) (hr : r ^ 3 - 3 * r - 1 = 0) (ht : t ^ 3 - 3 * t - 1 = 0)
    (h1 : |r| ≤ 9 / 10 * t) (h2 : |r| ≤ 2) (t1 : 1 ≤ t) (t2 : 1 ≤ t ^ 2 - 2) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k p, p <+: V k →
      |S 1 (r ^ 2 - 2) r p| ≤ (9 / 10) ^ j * (2 * S 1 (t ^ 2 - 2) t p) + C := by
  have b1 : |r ^ 2 - 2| ≤ 2 := by
    obtain ⟨g1, g2⟩ := abs_le.1 h2
    have g3 : r ^ 2 ≤ 2 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg r) h2 2
    have g4 := sq_nonneg r
    rw [abs_le]
    constructor <;> linarith
  have hnn : ∀ p, 0 ≤ S 1 (t ^ 2 - 2) t p := by
    intro p
    have g := S_mono 0 0 0 1 (t ^ 2 - 2) t (by norm_num) (by linarith) (by linarith) p
    rwa [S_const, zero_mul] at g
  induction j with
  | zero =>
    refine ⟨0, le_rfl, fun k p _ => ?_⟩
    have g := S_abs 1 (r ^ 2 - 2) r (2 * 1) (2 * (t ^ 2 - 2)) (2 * t)
      (by rw [abs_one]; norm_num) (by linarith) (by linarith) p
    rw [S_smul] at g
    rw [pow_zero, one_mul, add_zero]
    exact g
  | succ j ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨2 * C + 4, by linarith, fun k p hp => ?_⟩
    rcases shape k p hp with rfl | ⟨i, q, s, hq, hs, rfl⟩
    · have e : S 1 (r ^ 2 - 2) r [] = 0 := rfl
      have e' : S 1 (t ^ 2 - 2) t [] = 0 := rfl
      rw [e, e', abs_zero, mul_zero, mul_zero, zero_add]
      linarith
    · rw [S_root r hr, S_root t ht]
      have g1 := h i q hq
      have g2 : |S 1 (r ^ 2 - 2) r s| ≤ 2 := by
        rcases hs with rfl | rfl | rfl <;> simp only [S] <;> norm_num
      have g3 := hnn q
      have g4 := hnn s
      have g5 := abs_add_le (r + r * S 1 (r ^ 2 - 2) r q) (S 1 (r ^ 2 - 2) r s)
      have g6 := abs_add_le r (r * S 1 (r ^ 2 - 2) r q)
      rw [abs_mul] at g6
      have hP : (0 : ℝ) ≤ (9 / 10) ^ j := by positivity
      generalize S 1 (t ^ 2 - 2) t q = X at g1 g3 ⊢
      generalize S 1 (t ^ 2 - 2) t s = X' at g4 ⊢
      generalize |S 1 (r ^ 2 - 2) r q| = Q at g1 g6
      have g7 : |r| * Q ≤ |r| * ((9 / 10) ^ j * (2 * X) + C) :=
        mul_le_mul_of_nonneg_left g1 (abs_nonneg r)
      have g8 : |r| * ((9 / 10) ^ j * (2 * X)) ≤ 9 / 10 * t * ((9 / 10) ^ j * (2 * X)) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hP (by linarith))
      have g9 : |r| * C ≤ 2 * C := mul_le_mul_of_nonneg_right h2 hC
      have g10 : 0 ≤ (9 / 10 : ℝ) ^ j * (t + X') := mul_nonneg hP (by linarith)
      have e1 : (9 / 10 : ℝ) ^ (j + 1) * (2 * (t + t * X + X')) =
          9 / 10 * t * ((9 / 10) ^ j * (2 * X)) +
            9 / 5 * ((9 / 10) ^ j * (t + X')) := by
        rw [pow_succ]
        ring
      have e2 : |r| * ((9 / 10) ^ j * (2 * X) + C) =
          |r| * ((9 / 10) ^ j * (2 * X)) + |r| * C := mul_add _ _ _
      rw [e1]
      linarith

theorem small (r t : ℝ) (hr : r ^ 3 - 3 * r - 1 = 0) (ht : t ^ 3 - 3 * t - 1 = 0)
    (h1 : |r| ≤ 9 / 10 * t) (h2 : |r| ≤ 2) (t1 : 1 ≤ t) (t2 : 1 ≤ t ^ 2 - 2)
    (t3 : t ≤ 2) (t4 : t ^ 2 - 2 ≤ 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k p, p <+: V k →
      |S 1 (r ^ 2 - 2) r p| ≤ ε * (p.length : ℝ) + C := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by linarith)
    (by norm_num : (9 / 10 : ℝ) < 1)
  obtain ⟨C, hC, h⟩ := est r t hr ht h1 h2 t1 t2 j
  refine ⟨C, hC, fun k p hp => (h k p hp).trans ?_⟩
  have g1 := S_mono 1 (t ^ 2 - 2) t 2 2 2 (by norm_num) t4 t3 p
  rw [S_const] at g1
  have g2 : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ (9 / 10) ^ j := by positivity
  have g3 : (9 / 10 : ℝ) ^ j * (2 * S 1 (t ^ 2 - 2) t p) ≤
      (9 / 10) ^ j * (4 * (p.length : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hP
  have g4 : (9 / 10 : ℝ) ^ j * (4 * (p.length : ℝ)) ≤ ε / 4 * (4 * (p.length : ℝ)) :=
    mul_le_mul_of_nonneg_right hj.le (by linarith)
  linarith

theorem split_main (t : ℝ) (ht : t ^ 3 - 3 * t - 1 = 0) (p : List L) :
    S 4 6 7 p - (t ^ 2 + t) * (p.length : ℝ) =
      (-5 / 3 * t ^ 2 + 1 / 3 * t + 13 / 3) * S 1 ((2 - t ^ 2) ^ 2 - 2) (2 - t ^ 2) p +
      (2 / 3 * t ^ 2 - 4 / 3 * t - 1 / 3) *
        S 1 ((t ^ 2 - 2 - t) ^ 2 - 2) (t ^ 2 - 2 - t) p := by
  have h2 := S_comb (-5 / 3 * t ^ 2 + 1 / 3 * t + 13 / 3) (2 / 3 * t ^ 2 - 4 / 3 * t - 1 / 3)
    1 ((2 - t ^ 2) ^ 2 - 2) (2 - t ^ 2) 1 ((t ^ 2 - 2 - t) ^ 2 - 2) (t ^ 2 - 2 - t) p
  have e1 : (1 : ℝ) * 4 + -(t ^ 2 + t) * 1 = (-5 / 3 * t ^ 2 + 1 / 3 * t + 13 / 3) * 1 +
      (2 / 3 * t ^ 2 - 4 / 3 * t - 1 / 3) * 1 := by ring
  have e2 : (1 : ℝ) * 6 + -(t ^ 2 + t) * 1 =
      (-5 / 3 * t ^ 2 + 1 / 3 * t + 13 / 3) * ((2 - t ^ 2) ^ 2 - 2) +
      (2 / 3 * t ^ 2 - 4 / 3 * t - 1 / 3) * ((t ^ 2 - 2 - t) ^ 2 - 2) := by
    linear_combination (t ^ 3 + 7 / 3 * t ^ 2 - 25 / 3 * t + 2) * ht
  have e3 : (1 : ℝ) * 7 + -(t ^ 2 + t) * 1 =
      (-5 / 3 * t ^ 2 + 1 / 3 * t + 13 / 3) * (2 - t ^ 2) +
      (2 / 3 * t ^ 2 - 4 / 3 * t - 1 / 3) * (t ^ 2 - 2 - t) := by
    linear_combination (-7 / 3 * t + 7 / 3) * ht
  rw [← h2, ← e1, ← e2, ← e3, S_comb, S_const]
  ring

theorem final : ∃ m : ℝ, (5.41 ≤ m ∧ m < 5.42) ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 2 := by
  obtain ⟨t, t1, t2, ht⟩ := exists_root
  have s1 : (18793 / 10000 : ℝ) * (18793 / 10000) ≤ t * t :=
    mul_le_mul t1 t1 (by norm_num) (by linarith)
  have s2 : t * t ≤ (18795 / 10000 : ℝ) * (18795 / 10000) :=
    mul_le_mul t2 t2 (by linarith) (by norm_num)
  norm_num at s1 s2
  have s3 : t ^ 2 = t * t := pow_two t
  have m1 : 541 / 100 ≤ t ^ 2 + t := by rw [s3]; linarith
  have m2 : t ^ 2 + t < 542 / 100 := by rw [s3]; linarith
  have K : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |(a n : ℝ) - (t ^ 2 + t) * n| ≤ ε * n + C := by
    intro ε hε
    obtain ⟨C1, hC1, H1⟩ := small (2 - t ^ 2) t
      (by linear_combination (-t ^ 3 + 3 * t - 1) * ht) ht
      (by rw [s3, abs_le]; constructor <;> linarith)
      (by rw [s3, abs_le]; constructor <;> linarith) (by linarith) (by rw [s3]; linarith)
      (by linarith) (by rw [s3]; linarith) (ε / 4) (by linarith)
    obtain ⟨C2, hC2, H2⟩ := small (t ^ 2 - 2 - t) t
      (by linear_combination (t ^ 3 - 3 * t ^ 2 + 3) * ht) ht
      (by rw [s3, abs_le]; constructor <;> linarith)
      (by rw [s3, abs_le]; constructor <;> linarith) (by linarith) (by rw [s3]; linarith)
      (by linarith) (by rw [s3]; linarith) (ε / 4) (by linarith)
    refine ⟨2 * C1 + 2 * C2 + 9, by linarith, fun n hn => ?_⟩
    obtain ⟨q, hq, hl, ha⟩ := a_eq n hn
    have h1 := H1 n q hq
    have h2 := H2 n q hq
    have h3 := split_main t ht q
    have a1 : |-5 / 3 * t ^ 2 + 1 / 3 * t + 13 / 3| ≤ 2 := by
      rw [s3, abs_le]
      constructor <;> linarith
    have a2 : |2 / 3 * t ^ 2 - 4 / 3 * t - 1 / 3| ≤ 2 := by
      rw [s3, abs_le]
      constructor <;> linarith
    generalize S 1 ((2 - t ^ 2) ^ 2 - 2) (2 - t ^ 2) q = X at h1 h3
    generalize S 1 ((t ^ 2 - 2 - t) ^ 2 - 2) (t ^ 2 - 2 - t) q = Y at h2 h3
    generalize -5 / 3 * t ^ 2 + 1 / 3 * t + 13 / 3 = α at h3 a1
    generalize 2 / 3 * t ^ 2 - 4 / 3 * t - 1 / 3 = β at h3 a2
    have b1 : |α * X| ≤ 2 * (ε / 4 * (q.length : ℝ) + C1) := by
      rw [abs_mul]
      exact mul_le_mul a1 h1 (abs_nonneg _) (by norm_num)
    have b2 : |β * Y| ≤ 2 * (ε / 4 * (q.length : ℝ) + C2) := by
      rw [abs_mul]
      exact mul_le_mul a2 h2 (abs_nonneg _) (by norm_num)
    have e : (a n : ℝ) - (t ^ 2 + t) * n = α * X + β * Y + (4 - (t ^ 2 + t)) := by
      rw [ha]
      rw [hl] at h3
      linear_combination h3
    have b3 : |4 - (t ^ 2 + t)| ≤ 9 := by
      rw [abs_le]
      constructor <;> linarith
    rw [e]
    have c1 := abs_add_le (α * X + β * Y) (4 - (t ^ 2 + t))
    have c2 := abs_add_le (α * X) (β * Y)
    rw [hl] at b1 b2
    linarith
  refine ⟨t ^ 2 + t, ⟨by norm_num at m1 ⊢; linarith, by norm_num at m2 ⊢; linarith⟩, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨C, hC, h⟩ := K (δ / 2) (by linarith)
    obtain ⟨n0, hn0⟩ := exists_nat_gt (2 * C / δ)
    refine ⟨n0 + 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 := h n hn1
    have h3 : (n0 : ℝ) ≤ n := by exact_mod_cast (by omega : n0 ≤ n)
    have h4 : 2 * C / δ < n := lt_of_lt_of_le hn0 h3
    rw [div_lt_iff₀ hδ] at h4
    have e : (a n : ℝ) / n - (t ^ 2 + t) = ((a n : ℝ) - (t ^ 2 + t) * n) / n := by
      rw [sub_div, mul_div_assoc, div_self hnp.ne', mul_one]
    rw [Real.dist_eq, e, abs_div, abs_of_pos hnp, div_lt_iff₀ hnp]
    linarith
  · intro n hn
    obtain ⟨q, hq, hl, ha⟩ := a_eq n hn
    have h1 := bE n q hq
    have h2 := S_six q
    have h3 := S_mono 4 4 4 4 6 7 le_rfl (by norm_num) (by norm_num) q
    rw [S_const] at h3
    have hnp : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnp0 : (0 : ℝ) < n := by linarith
    rw [hl] at h2 h3
    have u1 : (a n : ℝ) / n ≤ 6 := by
      rw [div_le_iff₀ hnp0, ha]
      linarith
    have u2 : 4 ≤ (a n : ℝ) / n := by
      rw [le_div_iff₀ hnp0, ha]
      linarith
    constructor <;> linarith

end RR2A288316

theorem OMA.solution : type_of% @OMA.S_oeis_a288316_c2.main :=
  RR2A288316.final
