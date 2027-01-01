import OMAStatements.S_mo_286594_c2
import Mathlib

/-!
Own disproof (MEDHARD6). Take `n = 1`, `α = 1/4`, `β = 1`.
* `A = univ` (both points of the 1-cube) is a code: `2 ^ (1 * 1) = 2 = #A`, and distinct
  points are at Hamming distance `≥ 1 ≥ α * n`.
* Any code `B` has `2 ≤ #B`, so it contains two distinct points `a ≠ b`, whence
  `1 ≤ hammingDist a b ≤ diameter B`. But `4 * α * n = 1`, so `diameter B < 4 * α * n` fails.
-/

namespace MH6A

open OMA.S_mo_286594_c2

theorem cardU : (Finset.univ : Finset (Cube 1)).card = 2 := by
  first
  | (simp; done)
  | (rw [Finset.card_univ, Fintype.card_pi]; simp)
  | decide
  | rfl

theorem pos_of_ne {n : ℕ} {x y : Cube n} (h : x ≠ y) : 1 ≤ hammingDist x y := by
  first
  | exact hammingDist_pos.mpr h
  | exact Nat.pos_of_ne_zero (fun h0 => h (hammingDist_eq_zero.mp h0))

theorem exA : ∃ A : Finset (Cube 1), code (1 / 4 : ℝ) 1 A := by
  refine ⟨Finset.univ, ?_⟩
  unfold code
  refine ⟨?_, ?_⟩
  · have e : (2 : ℝ) ^ ((1 : ℝ) * ((1 : ℕ) : ℝ)) = 2 := by norm_num
    have hc : ((Finset.univ : Finset (Cube 1)).card : ℝ) = 2 := by
      rw [cardU]
      norm_num
    first
    | (rw [e, hc] <;> norm_num)
    | (norm_num [cardU])
    | (simp [cardU])
  · intro x _ y _ hxy
    have h1 : (1 : ℝ) ≤ (hammingDist x y : ℝ) := by exact_mod_cast pos_of_ne hxy
    have k : (1 / 4 : ℝ) * ((1 : ℕ) : ℝ) ≤ 1 := by norm_num
    linarith

theorem diam_ge {n : ℕ} (B : Finset (Cube n)) {a b : Cube n} (ha : a ∈ B) (hb : b ∈ B) :
    hammingDist a b ≤ diameter B := by
  unfold diameter
  exact le_trans (Finset.le_sup (f := fun y => hammingDist a y) hb)
    (Finset.le_sup (f := fun x => B.sup fun y => hammingDist x y) ha)

theorem noB (B : Finset (Cube 1)) (hB : code (1 / 4 : ℝ) 1 B) :
    ¬ ((diameter B : ℝ) < 4 * (1 / 4 : ℝ) * ((1 : ℕ) : ℝ)) := by
  unfold code at hB
  obtain ⟨hcard, -⟩ := hB
  have h' : (2 : ℝ) ≤ (B.card : ℝ) := by
    have e : (2 : ℝ) ^ ((1 : ℝ) * ((1 : ℕ) : ℝ)) = 2 := by norm_num
    calc (2 : ℝ) = (2 : ℝ) ^ ((1 : ℝ) * ((1 : ℕ) : ℝ)) := e.symm
      _ ≤ _ := hcard
  have hc2 : 2 ≤ B.card := by exact_mod_cast h'
  obtain ⟨a, ha, b, hb, hab⟩ := (Finset.one_lt_card (s := B)).mp (by omega)
  have hd : 1 ≤ diameter B := le_trans (pos_of_ne hab) (diam_ge B ha hb)
  have hdR : (1 : ℝ) ≤ (diameter B : ℝ) := by exact_mod_cast hd
  have k : (4 : ℝ) * (1 / 4 : ℝ) * ((1 : ℕ) : ℝ) = 1 := by norm_num
  intro hlt
  linarith

theorem contra (h : type_of% @OMA.S_mo_286594_c2.main) : False := by
  obtain ⟨B, hB, hlt⟩ := h 1 Nat.one_pos (1 / 4) 1 (by norm_num) (by norm_num) one_pos exA
  exact noB B hB hlt

end MH6A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286594_c2.main) := by
  intro h
  exact MH6A.contra h
