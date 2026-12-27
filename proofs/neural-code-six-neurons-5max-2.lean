import OMAStatements.S_neural_code_six_neurons_5max_2
import Mathlib

/-!
An explicit convex realization in the plane. Write a point as `(a, b) = (x 0, x 1)`.

* neuron 1: the open strip `-2 < a < 2`;
* neuron 2: the open wedge `a + b < -2`, `a < 0`;
* neuron 3: the open wedge `b - a < -2`, `0 < a`;
* neuron 4: the open half-plane `0 < b`;
* neuron 5: `0 < b`, `a < 2`;
* neuron 6: `0 < b`, `-2 < a`.

Every region is an intersection of open half-planes, so it is open and convex. Above the axis
(`0 < b`) neuron 4 is on; neuron 2 forces `a < -2` and neuron 3 forces `a > 2`, which gives the
words `245`, `346`, `1456`, `45`, `46`. On or below the axis neurons 4, 5, 6 are off, and neurons
2 and 3 are separated by the sign of `a`, which gives `12`, `13`, `1`, `2`, `3` and the empty word.
-/

namespace OMA.nc6_proof

open OMA.S_neural_code_six_neurons_5max_2

/-- The plane. -/
abbrev P2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The open half-plane `p * a + q * b < r`. -/
def H (p q r : ℝ) : Set P2 := {x | p * x 0 + q * x 1 < r}

lemma isOpen_H (p q r : ℝ) : IsOpen (H p q r) :=
  isOpen_lt (f := fun x : P2 => p * x 0 + q * x 1) (g := fun _ => r) (by fun_prop)
    continuous_const

lemma convex_H (p q r : ℝ) : Convex ℝ (H p q r) :=
  convex_halfSpace_lt (f := fun x : P2 => p * x 0 + q * x 1)
    ⟨fun x y => by simp only [PiLp.add_apply]; ring,
     fun c x => by simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩ r

/-- The six regions; `U i` belongs to neuron `i.val + 1`. -/
def U : Fin 6 → Set P2 :=
  ![H 1 0 2 ∩ H (-1) 0 2, H 1 1 (-2) ∩ H 1 0 0, H (-1) 1 (-2) ∩ H (-1) 0 0,
    H 0 (-1) 0, H 0 (-1) 0 ∩ H 1 0 2, H 0 (-1) 0 ∩ H (-1) 0 2]

lemma isOpen_U : ∀ i, IsOpen (U i) := by
  intro i
  fin_cases i
  exacts [(isOpen_H 1 0 2).inter (isOpen_H (-1) 0 2),
    (isOpen_H 1 1 (-2)).inter (isOpen_H 1 0 0),
    (isOpen_H (-1) 1 (-2)).inter (isOpen_H (-1) 0 0),
    isOpen_H 0 (-1) 0,
    (isOpen_H 0 (-1) 0).inter (isOpen_H 1 0 2),
    (isOpen_H 0 (-1) 0).inter (isOpen_H (-1) 0 2)]

lemma convex_U : ∀ i, Convex ℝ (U i) := by
  intro i
  fin_cases i
  exacts [(convex_H 1 0 2).inter (convex_H (-1) 0 2),
    (convex_H 1 1 (-2)).inter (convex_H 1 0 0),
    (convex_H (-1) 1 (-2)).inter (convex_H (-1) 0 0),
    convex_H 0 (-1) 0,
    (convex_H 0 (-1) 0).inter (convex_H 1 0 2),
    (convex_H 0 (-1) 0).inter (convex_H (-1) 0 2)]

/-- Closes one coordinate check `x ∈ U i ↔ i ∈ S` once `simp` has unfolded it. -/
macro "nc_close" : tactic =>
  `(tactic| first
    | done
    | linarith
    | (constructor <;> linarith)
    | (intro h; linarith)
    | (intro h h'; linarith)
    | (rintro ⟨h, h'⟩; linarith)
    | (norm_num <;> first | linarith | (constructor <;> linarith) | (intro h; linarith))
    | (constructor <;> norm_num <;> linarith)
    | (intro h; norm_num at h)
    | (intro h; norm_num at h <;> linarith))

/-- Every point of the plane has a codeword as its pattern. -/
lemma pattern (x : P2) : ∃ S ∈ code, ∀ i, x ∈ U i ↔ i ∈ S := by
  rcases le_or_gt (x 1) 0 with hb | hb
  · -- on or below the axis
    rcases lt_or_ge (x 0) 0 with ha | ha
    · rcases lt_or_ge (x 0 + x 1) (-2) with h1 | h1
      · rcases lt_or_ge (-2) (x 0) with hB | hB
        · refine ⟨{0, 1}, by first | decide | simp [code], fun i => ?_⟩
          fin_cases i <;> simp [U, H] <;> nc_close
        · refine ⟨{1}, by first | decide | simp [code], fun i => ?_⟩
          fin_cases i <;> simp [U, H] <;> nc_close
      · rcases lt_or_ge (-2) (x 0) with hB | hB
        · refine ⟨{0}, by first | decide | simp [code], fun i => ?_⟩
          fin_cases i <;> simp [U, H] <;> nc_close
        · refine ⟨∅, by first | decide | simp [code], fun i => ?_⟩
          fin_cases i <;> simp [U, H] <;> nc_close
    · rcases lt_or_ge 0 (x 0) with ha' | ha'
      · rcases lt_or_ge (-1 * x 0 + 1 * x 1) (-2) with h2 | h2
        · rcases lt_or_ge (x 0) 2 with hA | hA
          · refine ⟨{0, 2}, by first | decide | simp [code], fun i => ?_⟩
            fin_cases i <;> simp [U, H] <;> nc_close
          · refine ⟨{2}, by first | decide | simp [code], fun i => ?_⟩
            fin_cases i <;> simp [U, H] <;> nc_close
        · rcases lt_or_ge (x 0) 2 with hA | hA
          · refine ⟨{0}, by first | decide | simp [code], fun i => ?_⟩
            fin_cases i <;> simp [U, H] <;> nc_close
          · refine ⟨∅, by first | decide | simp [code], fun i => ?_⟩
            fin_cases i <;> simp [U, H] <;> nc_close
      · refine ⟨{0}, by first | decide | simp [code], fun i => ?_⟩
        fin_cases i <;> simp [U, H] <;> nc_close
  · -- above the axis
    rcases lt_or_ge (x 0 + x 1) (-2) with h1 | h1
    · refine ⟨{1, 3, 4}, by first | decide | simp [code], fun i => ?_⟩
      fin_cases i <;> simp [U, H] <;> nc_close
    · rcases lt_or_ge (-1 * x 0 + 1 * x 1) (-2) with h2 | h2
      · refine ⟨{2, 3, 5}, by first | decide | simp [code], fun i => ?_⟩
        fin_cases i <;> simp [U, H] <;> nc_close
      · rcases lt_or_ge (x 0) 2 with hA | hA
        · rcases lt_or_ge (-2) (x 0) with hB | hB
          · refine ⟨{0, 3, 4, 5}, by first | decide | simp [code], fun i => ?_⟩
            fin_cases i <;> simp [U, H] <;> nc_close
          · refine ⟨{3, 4}, by first | decide | simp [code], fun i => ?_⟩
            fin_cases i <;> simp [U, H] <;> nc_close
        · refine ⟨{3, 5}, by first | decide | simp [code], fun i => ?_⟩
          fin_cases i <;> simp [U, H] <;> nc_close

/-- A point with the given coordinates. -/
abbrev pt (a b : ℝ) : P2 := !₂[a, b]

lemma realizes : Realizes code U := by
  refine ⟨isOpen_U, fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · simp only [code, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨pt 0 1, fun i => ?_⟩
      fin_cases i <;> simp [U, H, pt, PiLp.toLp_apply] <;> nc_close
    · refine ⟨pt (-4) 1, fun i => ?_⟩
      fin_cases i <;> simp [U, H, pt, PiLp.toLp_apply] <;> nc_close
    · refine ⟨pt 4 1, fun i => ?_⟩
      fin_cases i <;> simp [U, H, pt, PiLp.toLp_apply] <;> nc_close
    · refine ⟨pt (-1) (-2), fun i => ?_⟩
      fin_cases i <;> simp [U, H, pt, PiLp.toLp_apply] <;> nc_close
    · refine ⟨pt 1 (-2), fun i => ?_⟩
      fin_cases i <;> simp [U, H, pt, PiLp.toLp_apply] <;> nc_close
    · refine ⟨pt (-3) 1, fun i => ?_⟩
      fin_cases i <;> simp [U, H, pt, PiLp.toLp_apply] <;> nc_close
    · refine ⟨pt 3 1, fun i => ?_⟩
      fin_cases i <;> simp [U, H, pt, PiLp.toLp_apply] <;> nc_close
    · refine ⟨pt 0 0, fun i => ?_⟩
      fin_cases i <;> simp [U, H, pt, PiLp.toLp_apply] <;> nc_close
    · refine ⟨pt (-4) (-1), fun i => ?_⟩
      fin_cases i <;> simp [U, H, pt, PiLp.toLp_apply] <;> nc_close
    · refine ⟨pt 4 (-1), fun i => ?_⟩
      fin_cases i <;> simp [U, H, pt, PiLp.toLp_apply] <;> nc_close
    · refine ⟨pt (-2) 0, fun i => ?_⟩
      fin_cases i <;> simp [U, H, pt, PiLp.toLp_apply] <;> nc_close
  · obtain ⟨x, hx⟩ := hσ
    obtain ⟨S, hS, hxS⟩ := pattern x
    have hσS : σ = S := Finset.ext fun i => (hx i).symm.trans (hxS i)
    rw [hσS]
    exact hS

theorem solve : IsConvexCode code := ⟨2, U, realizes, convex_U⟩

end OMA.nc6_proof

theorem OMA.solution :
    type_of% @OMA.S_neural_code_six_neurons_5max_2.main :=
  OMA.nc6_proof.solve
