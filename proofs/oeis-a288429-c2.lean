import OMAStatements.S_oeis_a288429_c2
import Mathlib

/-!
Block decomposition. From the first iterate on, `word (n + 1) = 0 B₁ B₂ ⋯` where every block is
`1`, `10`, `100` or `1000`. A pass of `rewrite` never reads across the start of a block (each block
starts with `1`), and it maps the blocks by `1 ↦ 1`, `10 ↦ 100`, `100 ↦ 1000`,
`1000 ↦ 1000 10 1`. The block lengths, pushed through this substitution, satisfy the recurrence of
`reference` pointwise (characteristic polynomial `(x - 1)(x³ - x² - 1)`), so the lengths do too.
-/

namespace HB75A288429

open OMA.S_oeis_a288429_c2

/-- Words that are empty or start with `1`. -/
def Gd (v : List Bool) : Prop := v = [] ∨ ∃ v', v = true :: v'

theorem rw_nil : OMA.S_oeis_a288429_c2.rewrite [] = [] := by
  first
  | rfl
  | simp [OMA.S_oeis_a288429_c2.rewrite]

theorem rw_single (b : Bool) : OMA.S_oeis_a288429_c2.rewrite [b] = [b] := by
  first
  | rfl
  | simp [OMA.S_oeis_a288429_c2.rewrite]

theorem rw_tf (w : List Bool) :
    OMA.S_oeis_a288429_c2.rewrite (true :: false :: w) =
      [true, false, false] ++ OMA.S_oeis_a288429_c2.rewrite w := by
  first
  | rfl
  | simp [OMA.S_oeis_a288429_c2.rewrite]

theorem rw_ff (w : List Bool) :
    OMA.S_oeis_a288429_c2.rewrite (false :: false :: w) =
      [false, true, false, true] ++ OMA.S_oeis_a288429_c2.rewrite w := by
  first
  | rfl
  | simp [OMA.S_oeis_a288429_c2.rewrite]

theorem rw_bt (b : Bool) (w : List Bool) :
    OMA.S_oeis_a288429_c2.rewrite (b :: true :: w) =
      b :: OMA.S_oeis_a288429_c2.rewrite (true :: w) := by
  first
  | rfl
  | (cases b <;> rfl)
  | simp [OMA.S_oeis_a288429_c2.rewrite]

/-- A pass does not read across the start of a word that begins with `1`. -/
theorem rw_append (v : List Bool) (hv : Gd v) :
    ∀ u : List Bool, OMA.S_oeis_a288429_c2.rewrite (u ++ v) =
      OMA.S_oeis_a288429_c2.rewrite u ++ OMA.S_oeis_a288429_c2.rewrite v
  | [] => by
      rw [rw_nil, List.nil_append, List.nil_append]
  | [b] => by
      rcases hv with h | ⟨v', h⟩
      · subst h
        rw [rw_nil, List.append_nil, List.append_nil]
      · subst h
        show OMA.S_oeis_a288429_c2.rewrite (b :: true :: v') = _
        rw [rw_bt, rw_single]
        try rfl
  | true :: false :: w => by
      have ih := rw_append v hv w
      show OMA.S_oeis_a288429_c2.rewrite (true :: false :: (w ++ v)) = _
      rw [rw_tf, rw_tf, ih, List.append_assoc]
  | false :: false :: w => by
      have ih := rw_append v hv w
      show OMA.S_oeis_a288429_c2.rewrite (false :: false :: (w ++ v)) = _
      rw [rw_ff, rw_ff, ih, List.append_assoc]
  | b :: true :: w => by
      have ih := rw_append v hv (true :: w)
      show OMA.S_oeis_a288429_c2.rewrite (b :: true :: (w ++ v)) = _
      rw [rw_bt, rw_bt]
      show b :: OMA.S_oeis_a288429_c2.rewrite ((true :: w) ++ v) = _
      rw [ih]
      try rfl

/-- The four blocks `1`, `10`, `100`, `1000`. -/
def blk (i : Fin 4) : List Bool :=
  if i.val = 0 then [true]
  else if i.val = 1 then [true, false]
  else if i.val = 2 then [true, false, false]
  else [true, false, false, false]

/-- The substitution on blocks. -/
def sb (i : Fin 4) : List (Fin 4) :=
  if i.val = 0 then [0]
  else if i.val = 1 then [2]
  else if i.val = 2 then [3]
  else [3, 1, 0]

/-- Concatenation of images. -/
def fm {α : Type} (f : Fin 4 → List α) : List (Fin 4) → List α
  | [] => []
  | i :: s => f i ++ fm f s

/-- The block sequence of `word (n + 1)`. -/
def Sq : ℕ → List (Fin 4)
  | 0 => [1, 0]
  | n + 1 => fm sb (Sq n)

/-- Sum of a weight over a block sequence. -/
def sm (g : Fin 4 → ℕ) : List (Fin 4) → ℕ
  | [] => 0
  | i :: s => g i + sm g s

/-- Pushing a weight through the substitution. -/
def Tw (g : Fin 4 → ℕ) (i : Fin 4) : ℕ := sm g (sb i)

/-- Block lengths. -/
def bl (i : Fin 4) : ℕ := (blk i).length

theorem fin4_cases (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨k + 4, hk⟩ => exact absurd hk (by omega)

theorem blk_head : ∀ i : Fin 4, ∃ t, blk i = true :: t := by
  apply fin4_cases <;> exact ⟨_, rfl⟩

theorem rw_blk : ∀ i : Fin 4, OMA.S_oeis_a288429_c2.rewrite (blk i) = fm blk (sb i) := by
  apply fin4_cases
  · first
    | rfl
    | decide
    | (show OMA.S_oeis_a288429_c2.rewrite [true] = [true]; exact rw_single true)
  · first
    | rfl
    | decide
    | (show OMA.S_oeis_a288429_c2.rewrite (true :: false :: []) = [true, false, false]
       rw [rw_tf, rw_nil]; try rfl)
  · first
    | rfl
    | decide
    | (show OMA.S_oeis_a288429_c2.rewrite (true :: false :: [false]) =
          [true, false, false, false]
       rw [rw_tf, rw_single]; try rfl)
  · first
    | rfl
    | decide
    | (show OMA.S_oeis_a288429_c2.rewrite (true :: false :: false :: false :: []) =
          [true, false, false, false] ++ ([true, false] ++ ([true] ++ []))
       rw [rw_tf, rw_ff, rw_nil]; try rfl)

theorem fm_append {α : Type} (f : Fin 4 → List α) :
    ∀ s t : List (Fin 4), fm f (s ++ t) = fm f s ++ fm f t
  | [], t => rfl
  | i :: s, t => by
      show f i ++ fm f (s ++ t) = (f i ++ fm f s) ++ fm f t
      rw [fm_append f s t, List.append_assoc]

theorem gd_fm : ∀ s : List (Fin 4), Gd (fm blk s)
  | [] => Or.inl rfl
  | i :: s => by
      obtain ⟨t, ht⟩ := blk_head i
      refine Or.inr ⟨t ++ fm blk s, ?_⟩
      show blk i ++ fm blk s = _
      rw [ht]
      try rfl

theorem rw_fm : ∀ s : List (Fin 4),
    OMA.S_oeis_a288429_c2.rewrite (fm blk s) = fm blk (fm sb s)
  | [] => rw_nil
  | i :: s => by
      show OMA.S_oeis_a288429_c2.rewrite (blk i ++ fm blk s) = fm blk (sb i ++ fm sb s)
      rw [rw_append _ (gd_fm s), rw_fm s, rw_blk i, fm_append]

theorem word_S : ∀ n : ℕ, word (n + 1) = false :: fm blk (Sq n)
  | 0 => by
      show OMA.S_oeis_a288429_c2.rewrite (false :: false :: []) =
        false :: ([true, false] ++ ([true] ++ []))
      rw [rw_ff, rw_nil]
      try rfl
  | n + 1 => by
      show OMA.S_oeis_a288429_c2.rewrite (word (n + 1)) = false :: fm blk (fm sb (Sq n))
      rw [word_S n]
      have h := rw_append _ (gd_fm (Sq n)) [false]
      show OMA.S_oeis_a288429_c2.rewrite ([false] ++ fm blk (Sq n)) = _
      rw [h, rw_single, rw_fm]
      try rfl

theorem len_fm : ∀ s : List (Fin 4), (fm blk s).length = sm bl s
  | [] => rfl
  | i :: s => by
      show (blk i ++ fm blk s).length = bl i + sm bl s
      rw [List.length_append, len_fm s]
      try rfl

theorem sm_append (g : Fin 4 → ℕ) :
    ∀ s t : List (Fin 4), sm g (s ++ t) = sm g s + sm g t
  | [], t => by
      show sm g t = 0 + sm g t
      omega
  | i :: s, t => by
      show g i + sm g (s ++ t) = (g i + sm g s) + sm g t
      rw [sm_append g s t]
      omega

theorem sm_fm (g : Fin 4 → ℕ) : ∀ s : List (Fin 4), sm g (fm sb s) = sm (Tw g) s
  | [] => rfl
  | i :: s => by
      show sm g (sb i ++ fm sb s) = sm g (sb i) + sm (Tw g) s
      rw [sm_append, sm_fm g s]

theorem sm_S (g : Fin 4 → ℕ) (n : ℕ) : sm g (Sq (n + 1)) = sm (Tw g) (Sq n) :=
  sm_fm g (Sq n)

theorem sm_lin (a b c d e : Fin 4 → ℕ) (h : ∀ i, a i + b i + c i = 2 * d i + e i) :
    ∀ s : List (Fin 4), sm a s + sm b s + sm c s = 2 * sm d s + sm e s
  | [] => rfl
  | i :: s => by
      have h1 := h i
      have h2 := sm_lin a b c d e h s
      show (a i + sm a s) + (b i + sm b s) + (c i + sm c s) =
        2 * (d i + sm d s) + (e i + sm e s)
      omega

theorem pointwise : ∀ i : Fin 4,
    Tw (Tw (Tw (Tw bl))) i + Tw (Tw bl) i + bl i = 2 * Tw (Tw (Tw bl)) i + Tw bl i := by
  apply fin4_cases <;> first | rfl | decide

theorem L_succ (n : ℕ) : (word (n + 1)).length = sm bl (Sq n) + 1 := by
  rw [word_S n, List.length_cons, len_fm]

theorem L_rec (n : ℕ) :
    (word (n + 5)).length + (word (n + 3)).length + (word (n + 1)).length =
      2 * (word (n + 4)).length + (word (n + 2)).length := by
  have a5 : (word (n + 5)).length = sm bl (Sq (n + 4)) + 1 := L_succ (n + 4)
  have a4 : (word (n + 4)).length = sm bl (Sq (n + 3)) + 1 := L_succ (n + 3)
  have a3 : (word (n + 3)).length = sm bl (Sq (n + 2)) + 1 := L_succ (n + 2)
  have a2 : (word (n + 2)).length = sm bl (Sq (n + 1)) + 1 := L_succ (n + 1)
  have a1 : (word (n + 1)).length = sm bl (Sq n) + 1 := L_succ n
  have e4 : sm bl (Sq (n + 4)) = sm (Tw (Tw (Tw (Tw bl)))) (Sq n) :=
    (sm_S bl (n + 3)).trans ((sm_S (Tw bl) (n + 2)).trans
      ((sm_S (Tw (Tw bl)) (n + 1)).trans (sm_S (Tw (Tw (Tw bl))) n)))
  have e3 : sm bl (Sq (n + 3)) = sm (Tw (Tw (Tw bl))) (Sq n) :=
    (sm_S bl (n + 2)).trans ((sm_S (Tw bl) (n + 1)).trans (sm_S (Tw (Tw bl)) n))
  have e2 : sm bl (Sq (n + 2)) = sm (Tw (Tw bl)) (Sq n) :=
    (sm_S bl (n + 1)).trans (sm_S (Tw bl) n)
  have e1 : sm bl (Sq (n + 1)) = sm (Tw bl) (Sq n) := sm_S bl n
  have hl := sm_lin _ _ _ _ _ pointwise (Sq n)
  omega

theorem main' : ∀ n : ℕ, ((word n).length : ℤ) = reference n
  | 0 => by decide
  | 1 => by
      have h : (word 1).length = sm bl (Sq 0) + 1 := L_succ 0
      rw [h]
      try decide
  | 2 => by
      have h : (word 2).length = sm bl (Sq 1) + 1 := L_succ 1
      rw [h]
      try decide
  | 3 => by
      have h : (word 3).length = sm bl (Sq 2) + 1 := L_succ 2
      rw [h]
      try decide
  | 4 => by
      have h : (word 4).length = sm bl (Sq 3) + 1 := L_succ 3
      rw [h]
      try decide
  | n + 5 => by
      have i1 := main' (n + 1)
      have i2 := main' (n + 2)
      have i3 := main' (n + 3)
      have i4 := main' (n + 4)
      have hr : reference (n + 5) =
          2 * reference (n + 4) - reference (n + 3) + reference (n + 2) - reference (n + 1) := by
        first
        | rfl
        | simp only [reference]
        | rw [reference]
      have hl := L_rec n
      omega

end HB75A288429

theorem OMA.solution : type_of% @OMA.S_oeis_a288429_c2.main :=
  HB75A288429.main'
