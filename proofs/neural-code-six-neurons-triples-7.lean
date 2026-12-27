import OMAStatements.S_neural_code_six_neurons_triples_7
import Mathlib

/-!
Proof of `neural-code-six-neurons-triples-7`: an explicit realization of the code by six convex open polyhedra in `ℝ^3`.
Each set is a finite intersection of open half-spaces; every pattern of a point is checked by
linear arithmetic.
-/

namespace OMA.neural_code_six_neurons_triples_7_pf

open OMA.S_neural_code_six_neurons_triples_7

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point with coordinates `(a, b, c)`. -/
def pt (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

/-- The open half-space `u x₀ + v x₁ + w x₂ < r`. -/
def H (u v w r : ℝ) : Set E3 := {x | u * x 0 + v * x 1 + w * x 2 < r}

def A0 : Set E3 := H 0 0 1 0
def A1 : Set E3 := H 1 0 0 0
def A2 : Set E3 := (H (-50) 100 10 (-86) ∩ (H 50 (-100) (-10) 94 ∩ (H (-1) 0 1 0 ∩ H 0 0 (-1) 2)))
def A3 : Set E3 := (H 0 100 0 4 ∩ H 0 (-100) 0 4)
def A4 : Set E3 := (H 0 100 (-30) (-26) ∩ (H 0 (-100) 30 34 ∩ (H 1 0 5 0 ∩ H 0 0 (-5) 6)))
def A5 : Set E3 := (H 50 100 10 114 ∩ (H (-50) (-100) (-10) (-106) ∩ (H (-1) 0 1 0 ∩ H 0 0 (-1) 2)))

def V : Fin 6 → Set E3 := ![A0, A1, A2, A3, A4, A5]

theorem fin6_forall {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

theorem pt0 (a b c : ℝ) : pt a b c 0 = a := rfl
theorem pt1 (a b c : ℝ) : pt a b c 1 = b := rfl
theorem pt2 (a b c : ℝ) : pt a b c 2 = c := rfl

theorem V0 : V 0 = A0 := rfl
theorem V1 : V 1 = A1 := rfl
theorem V2 : V 2 = A2 := rfl
theorem V3 : V 3 = A3 := rfl
theorem V4 : V 4 = A4 := rfl
theorem V5 : V 5 = A5 := rfl

theorem memV0 (x : E3) : x ∈ V 0 ↔ 0 * x 0 + 0 * x 1 + 1 * x 2 < 0 := by
  first
  | exact Iff.rfl
  | (rw [V0]; rfl)
  | simp only [V0, A0, H, Set.mem_setOf_eq, Set.mem_inter_iff]
theorem memV0pt (a b c : ℝ) : pt a b c ∈ V 0 ↔ 0 * a + 0 * b + 1 * c < 0 := by
  first
  | exact Iff.rfl
  | rw [memV0, pt0, pt1, pt2]
  | simp only [memV0, pt0, pt1, pt2]
theorem memV1 (x : E3) : x ∈ V 1 ↔ 1 * x 0 + 0 * x 1 + 0 * x 2 < 0 := by
  first
  | exact Iff.rfl
  | (rw [V1]; rfl)
  | simp only [V1, A1, H, Set.mem_setOf_eq, Set.mem_inter_iff]
theorem memV1pt (a b c : ℝ) : pt a b c ∈ V 1 ↔ 1 * a + 0 * b + 0 * c < 0 := by
  first
  | exact Iff.rfl
  | rw [memV1, pt0, pt1, pt2]
  | simp only [memV1, pt0, pt1, pt2]
theorem memV2 (x : E3) : x ∈ V 2 ↔ ((-50) * x 0 + 100 * x 1 + 10 * x 2 < (-86) ∧ (50 * x 0 + (-100) * x 1 + (-10) * x 2 < 94 ∧ ((-1) * x 0 + 0 * x 1 + 1 * x 2 < 0 ∧ 0 * x 0 + 0 * x 1 + (-1) * x 2 < 2))) := by
  first
  | exact Iff.rfl
  | (rw [V2]; rfl)
  | simp only [V2, A2, H, Set.mem_setOf_eq, Set.mem_inter_iff]
theorem memV2pt (a b c : ℝ) : pt a b c ∈ V 2 ↔ ((-50) * a + 100 * b + 10 * c < (-86) ∧ (50 * a + (-100) * b + (-10) * c < 94 ∧ ((-1) * a + 0 * b + 1 * c < 0 ∧ 0 * a + 0 * b + (-1) * c < 2))) := by
  first
  | exact Iff.rfl
  | rw [memV2, pt0, pt1, pt2]
  | simp only [memV2, pt0, pt1, pt2]
theorem memV3 (x : E3) : x ∈ V 3 ↔ (0 * x 0 + 100 * x 1 + 0 * x 2 < 4 ∧ 0 * x 0 + (-100) * x 1 + 0 * x 2 < 4) := by
  first
  | exact Iff.rfl
  | (rw [V3]; rfl)
  | simp only [V3, A3, H, Set.mem_setOf_eq, Set.mem_inter_iff]
theorem memV3pt (a b c : ℝ) : pt a b c ∈ V 3 ↔ (0 * a + 100 * b + 0 * c < 4 ∧ 0 * a + (-100) * b + 0 * c < 4) := by
  first
  | exact Iff.rfl
  | rw [memV3, pt0, pt1, pt2]
  | simp only [memV3, pt0, pt1, pt2]
theorem memV4 (x : E3) : x ∈ V 4 ↔ (0 * x 0 + 100 * x 1 + (-30) * x 2 < (-26) ∧ (0 * x 0 + (-100) * x 1 + 30 * x 2 < 34 ∧ (1 * x 0 + 0 * x 1 + 5 * x 2 < 0 ∧ 0 * x 0 + 0 * x 1 + (-5) * x 2 < 6))) := by
  first
  | exact Iff.rfl
  | (rw [V4]; rfl)
  | simp only [V4, A4, H, Set.mem_setOf_eq, Set.mem_inter_iff]
theorem memV4pt (a b c : ℝ) : pt a b c ∈ V 4 ↔ (0 * a + 100 * b + (-30) * c < (-26) ∧ (0 * a + (-100) * b + 30 * c < 34 ∧ (1 * a + 0 * b + 5 * c < 0 ∧ 0 * a + 0 * b + (-5) * c < 6))) := by
  first
  | exact Iff.rfl
  | rw [memV4, pt0, pt1, pt2]
  | simp only [memV4, pt0, pt1, pt2]
theorem memV5 (x : E3) : x ∈ V 5 ↔ (50 * x 0 + 100 * x 1 + 10 * x 2 < 114 ∧ ((-50) * x 0 + (-100) * x 1 + (-10) * x 2 < (-106) ∧ ((-1) * x 0 + 0 * x 1 + 1 * x 2 < 0 ∧ 0 * x 0 + 0 * x 1 + (-1) * x 2 < 2))) := by
  first
  | exact Iff.rfl
  | (rw [V5]; rfl)
  | simp only [V5, A5, H, Set.mem_setOf_eq, Set.mem_inter_iff]
theorem memV5pt (a b c : ℝ) : pt a b c ∈ V 5 ↔ (50 * a + 100 * b + 10 * c < 114 ∧ ((-50) * a + (-100) * b + (-10) * c < (-106) ∧ ((-1) * a + 0 * b + 1 * c < 0 ∧ 0 * a + 0 * b + (-1) * c < 2))) := by
  first
  | exact Iff.rfl
  | rw [memV5, pt0, pt1, pt2]
  | simp only [memV5, pt0, pt1, pt2]

/-! ### Openness and convexity -/

theorem cont0 : Continuous (fun x : E3 => x 0) := by
  first
  | exact PiLp.continuous_apply 2 _ 0
  | fun_prop
  | continuity
theorem cont1 : Continuous (fun x : E3 => x 1) := by
  first
  | exact PiLp.continuous_apply 2 _ 1
  | fun_prop
  | continuity
theorem cont2 : Continuous (fun x : E3 => x 2) := by
  first
  | exact PiLp.continuous_apply 2 _ 2
  | fun_prop
  | continuity

theorem lin (u v w : ℝ) : IsLinearMap ℝ (fun x : E3 => u * x 0 + v * x 1 + w * x 2) := by
  constructor
  · intro x y
    first
    | (simp only [PiLp.add_apply]; ring)
    | (simp only [WithLp.ofLp_add, Pi.add_apply]; ring)
    | (simp; ring)
  · intro c x
    first
    | (simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    | (simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring)
    | (simp; ring)

theorem convex_H (u v w r : ℝ) : Convex ℝ (H u v w r) :=
  convex_halfSpace_lt (lin u v w) r

theorem open_H (u v w r : ℝ) : IsOpen (H u v w r) := by
  have hc : Continuous (fun x : E3 => u * x 0 + v * x 1 + w * x 2) := by
    first
    | exact ((continuous_const.mul cont0).add (continuous_const.mul cont1)).add
        (continuous_const.mul cont2)
    | fun_prop
    | continuity
  exact isOpen_lt hc continuous_const

theorem isOpen_V : ∀ i, IsOpen (V i) := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  · show IsOpen A0
    unfold A0
    exact open_H _ _ _ _
  · show IsOpen A1
    unfold A1
    exact open_H _ _ _ _
  · show IsOpen A2
    unfold A2
    exact (open_H _ _ _ _).inter ((open_H _ _ _ _).inter ((open_H _ _ _ _).inter (open_H _ _ _ _)))
  · show IsOpen A3
    unfold A3
    exact (open_H _ _ _ _).inter (open_H _ _ _ _)
  · show IsOpen A4
    unfold A4
    exact (open_H _ _ _ _).inter ((open_H _ _ _ _).inter ((open_H _ _ _ _).inter (open_H _ _ _ _)))
  · show IsOpen A5
    unfold A5
    exact (open_H _ _ _ _).inter ((open_H _ _ _ _).inter ((open_H _ _ _ _).inter (open_H _ _ _ _)))

theorem convex_V : ∀ i, Convex ℝ (V i) := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  · show Convex ℝ A0
    unfold A0
    exact convex_H _ _ _ _
  · show Convex ℝ A1
    unfold A1
    exact convex_H _ _ _ _
  · show Convex ℝ A2
    unfold A2
    exact (convex_H _ _ _ _).inter ((convex_H _ _ _ _).inter ((convex_H _ _ _ _).inter (convex_H _ _ _ _)))
  · show Convex ℝ A3
    unfold A3
    exact (convex_H _ _ _ _).inter (convex_H _ _ _ _)
  · show Convex ℝ A4
    unfold A4
    exact (convex_H _ _ _ _).inter ((convex_H _ _ _ _).inter ((convex_H _ _ _ _).inter (convex_H _ _ _ _)))
  · show Convex ℝ A5
    unfold A5
    exact (convex_H _ _ _ _).inter ((convex_H _ _ _ _).inter ((convex_H _ _ _ _).inter (convex_H _ _ _ _)))

/-! ### Forbidden patterns -/

theorem bad_p0235_nx (x : E3) (h0 : x ∈ V 0) (h2 : x ∈ V 2) (h3 : x ∈ V 3) (h5 : x ∈ V 5) : False := by
  rw [memV0] at h0
  rw [memV2] at h2
  obtain ⟨_, _, _, _⟩ := h2
  rw [memV3] at h3
  obtain ⟨_, _⟩ := h3
  rw [memV5] at h5
  obtain ⟨_, _, _, _⟩ := h5
  linarith

theorem bad_p034_nx (x : E3) (h0 : x ∈ V 0) (h3 : x ∈ V 3) (h4 : x ∈ V 4) : False := by
  rw [memV0] at h0
  rw [memV3] at h3
  obtain ⟨_, _⟩ := h3
  rw [memV4] at h4
  obtain ⟨_, _, _, _⟩ := h4
  linarith

theorem bad_p12_n0 (x : E3) (h1 : x ∈ V 1) (h2 : x ∈ V 2) (h0 : x ∉ V 0) : False := by
  rw [memV1] at h1
  rw [memV2] at h2
  obtain ⟨_, _, _, _⟩ := h2
  rw [memV0] at h0
  simp only [not_and_or, not_lt] at h0
  linarith

theorem bad_p123_nx (x : E3) (h1 : x ∈ V 1) (h2 : x ∈ V 2) (h3 : x ∈ V 3) : False := by
  rw [memV1] at h1
  rw [memV2] at h2
  obtain ⟨_, _, _, _⟩ := h2
  rw [memV3] at h3
  obtain ⟨_, _⟩ := h3
  linarith

theorem bad_p124_nx (x : E3) (h1 : x ∈ V 1) (h2 : x ∈ V 2) (h4 : x ∈ V 4) : False := by
  rw [memV1] at h1
  rw [memV2] at h2
  obtain ⟨_, _, _, _⟩ := h2
  rw [memV4] at h4
  obtain ⟨_, _, _, _⟩ := h4
  linarith

theorem bad_p125_nx (x : E3) (h1 : x ∈ V 1) (h2 : x ∈ V 2) (h5 : x ∈ V 5) : False := by
  rw [memV1] at h1
  rw [memV2] at h2
  obtain ⟨_, _, _, _⟩ := h2
  rw [memV5] at h5
  obtain ⟨_, _, _, _⟩ := h5
  linarith

theorem bad_p135_nx (x : E3) (h1 : x ∈ V 1) (h3 : x ∈ V 3) (h5 : x ∈ V 5) : False := by
  rw [memV1] at h1
  rw [memV3] at h3
  obtain ⟨_, _⟩ := h3
  rw [memV5] at h5
  obtain ⟨_, _, _, _⟩ := h5
  linarith

theorem bad_p145_nx (x : E3) (h1 : x ∈ V 1) (h4 : x ∈ V 4) (h5 : x ∈ V 5) : False := by
  rw [memV1] at h1
  rw [memV4] at h4
  obtain ⟨_, _, _, _⟩ := h4
  rw [memV5] at h5
  obtain ⟨_, _, _, _⟩ := h5
  linarith

theorem bad_p15_n0 (x : E3) (h1 : x ∈ V 1) (h5 : x ∈ V 5) (h0 : x ∉ V 0) : False := by
  rw [memV1] at h1
  rw [memV5] at h5
  obtain ⟨_, _, _, _⟩ := h5
  rw [memV0] at h0
  simp only [not_and_or, not_lt] at h0
  linarith

theorem bad_p234_nx (x : E3) (h2 : x ∈ V 2) (h3 : x ∈ V 3) (h4 : x ∈ V 4) : False := by
  rw [memV2] at h2
  obtain ⟨_, _, _, _⟩ := h2
  rw [memV3] at h3
  obtain ⟨_, _⟩ := h3
  rw [memV4] at h4
  obtain ⟨_, _, _, _⟩ := h4
  linarith

theorem bad_p24_n0 (x : E3) (h2 : x ∈ V 2) (h4 : x ∈ V 4) (h0 : x ∉ V 0) : False := by
  rw [memV2] at h2
  obtain ⟨_, _, _, _⟩ := h2
  rw [memV4] at h4
  obtain ⟨_, _, _, _⟩ := h4
  rw [memV0] at h0
  simp only [not_and_or, not_lt] at h0
  linarith

theorem bad_p245_nx (x : E3) (h2 : x ∈ V 2) (h4 : x ∈ V 4) (h5 : x ∈ V 5) : False := by
  rw [memV2] at h2
  obtain ⟨_, _, _, _⟩ := h2
  rw [memV4] at h4
  obtain ⟨_, _, _, _⟩ := h4
  rw [memV5] at h5
  obtain ⟨_, _, _, _⟩ := h5
  linarith

theorem bad_p34_n1 (x : E3) (h3 : x ∈ V 3) (h4 : x ∈ V 4) (h1 : x ∉ V 1) : False := by
  rw [memV3] at h3
  obtain ⟨_, _⟩ := h3
  rw [memV4] at h4
  obtain ⟨_, _, _, _⟩ := h4
  rw [memV1] at h1
  simp only [not_and_or, not_lt] at h1
  linarith

theorem bad_p345_nx (x : E3) (h3 : x ∈ V 3) (h4 : x ∈ V 4) (h5 : x ∈ V 5) : False := by
  rw [memV3] at h3
  obtain ⟨_, _⟩ := h3
  rw [memV4] at h4
  obtain ⟨_, _, _, _⟩ := h4
  rw [memV5] at h5
  obtain ⟨_, _, _, _⟩ := h5
  linarith

theorem bad_p4_n01 (x : E3) (h4 : x ∈ V 4) (h0 : x ∉ V 0) (h1 : x ∉ V 1) : False := by
  rw [memV4] at h4
  obtain ⟨_, _, _, _⟩ := h4
  rw [memV0] at h0
  simp only [not_and_or, not_lt] at h0
  rw [memV1] at h1
  simp only [not_and_or, not_lt] at h1
  linarith

theorem bad_p45_n0 (x : E3) (h4 : x ∈ V 4) (h5 : x ∈ V 5) (h0 : x ∉ V 0) : False := by
  rw [memV4] at h4
  obtain ⟨_, _, _, _⟩ := h4
  rw [memV5] at h5
  obtain ⟨_, _, _, _⟩ := h5
  rw [memV0] at h0
  simp only [not_and_or, not_lt] at h0
  linarith

/-! ### The realization -/

theorem hcode : ∀ τ : Finset (Fin 6),
    τ ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 4, 5}, {1, 3, 4}, {2, 3, 5}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {0}, {1}, {2}, {3}, {5}, ∅} : Finset (Finset (Fin 6))) → τ ∈ code := by
  intro τ h
  first
  | exact h
  | exact Finset.mem_coe.2 h
  | simpa [code] using h

theorem realizes : ∀ σ : Finset (Fin 6), σ ∈ code ↔ ∃ x : E3, ∀ i, x ∈ V i ↔ i ∈ σ := by
  intro σ
  constructor
  · intro hσ
    have hσ' : σ ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 4, 5}, {1, 3, 4}, {2, 3, 5}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {0}, {1}, {2}, {3}, {5}, ∅} : Finset (Finset (Fin 6))) := by
      first
      | exact hσ
      | exact Finset.mem_coe.1 hσ
      | simpa [code] using hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ'
    rcases hσ' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨pt (-1/2) (-1) (-3/2), fin6_forall (P := fun i => pt (-1/2) (-1) (-3/2) ∈ V i ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV1pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV2pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (-1000) 0 (-1), fin6_forall (P := fun i => pt (-1000) 0 (-1) ∈ V i ↔ i ∈ ({0, 1, 3} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV1pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV3pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (-1000) (-3/5) (-1), fin6_forall (P := fun i => pt (-1000) (-3/5) (-1) ∈ V i ↔ i ∈ ({0, 1, 4} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV1pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV4pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (-1/2) (3/2) (-3/2), fin6_forall (P := fun i => pt (-1/2) (3/2) (-3/2) ∈ V i ↔ i ∈ ({0, 1, 5} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV1pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV5pt _ _ _).2 (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (43/25) (3/100) (-1), fin6_forall (P := fun i => pt (43/25) (3/100) (-1) ∈ V i ↔ i ∈ ({0, 2, 3} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV2pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV3pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (7/10) (-1/2) (-7/10), fin6_forall (P := fun i => pt (7/10) (-1/2) (-7/10) ∈ V i ↔ i ∈ ({0, 2, 4} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV2pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV4pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt 2 (1/5) (-1), fin6_forall (P := fun i => pt 2 (1/5) (-1) ∈ V i ↔ i ∈ ({0, 2, 5} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV2pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV5pt _ _ _).2 (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (12/5) 0 (-1), fin6_forall (P := fun i => pt (12/5) 0 (-1) ∈ V i ↔ i ∈ ({0, 3, 5} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV3pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV5pt _ _ _).2 (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (18/5) (-3/5) (-1), fin6_forall (P := fun i => pt (18/5) (-3/5) (-1) ∈ V i ↔ i ∈ ({0, 4, 5} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV4pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV5pt _ _ _).2 (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (-1000) 0 1, fin6_forall (P := fun i => pt (-1000) 0 1 ∈ V i ↔ i ∈ ({1, 3, 4} : Finset (Fin 6)))
        (iff_of_false (fun h => absurd ((memV0pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV1pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV3pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV4pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt 2 0 1, fin6_forall (P := fun i => pt 2 0 1 ∈ V i ↔ i ∈ ({2, 3, 5} : Finset (Fin 6)))
        (iff_of_false (fun h => absurd ((memV0pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV2pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV3pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV5pt _ _ _).2 (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (-1000) 1000 (-1000), fin6_forall (P := fun i => pt (-1000) 1000 (-1000) ∈ V i ↔ i ∈ ({0, 1} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV1pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt 1000 (2496/5) (-1), fin6_forall (P := fun i => pt 1000 (2496/5) (-1) ∈ V i ↔ i ∈ ({0, 2} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV2pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt 2 0 (-1), fin6_forall (P := fun i => pt 2 0 (-1) ∈ V i ↔ i ∈ ({0, 3} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV3pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt 4 (-3/5) (-1), fin6_forall (P := fun i => pt 4 (-3/5) (-1) ∈ V i ↔ i ∈ ({0, 4} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV4pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt 1 (7/10) (-1), fin6_forall (P := fun i => pt 1 (7/10) (-1) ∈ V i ↔ i ∈ ({0, 5} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV5pt _ _ _).2 (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (-1) 0 1000, fin6_forall (P := fun i => pt (-1) 0 1000 ∈ V i ↔ i ∈ ({1, 3} : Finset (Fin 6)))
        (iff_of_false (fun h => absurd ((memV0pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV1pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV3pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (-1000) (1193/20) (999/5), fin6_forall (P := fun i => pt (-1000) (1193/20) (999/5) ∈ V i ↔ i ∈ ({1, 4} : Finset (Fin 6)))
        (iff_of_false (fun h => absurd ((memV0pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV1pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV4pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (43/20) (3/100) (23/20), fin6_forall (P := fun i => pt (43/20) (3/100) (23/20) ∈ V i ↔ i ∈ ({2, 3} : Finset (Fin 6)))
        (iff_of_false (fun h => absurd ((memV0pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV2pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV3pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt 2 (-1/20) (23/20), fin6_forall (P := fun i => pt 2 (-1/20) (23/20) ∈ V i ↔ i ∈ ({2, 5} : Finset (Fin 6)))
        (iff_of_false (fun h => absurd ((memV0pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV2pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV5pt _ _ _).2 (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (52/25) (-1/50) (27/25), fin6_forall (P := fun i => pt (52/25) (-1/50) (27/25) ∈ V i ↔ i ∈ ({3, 5} : Finset (Fin 6)))
        (iff_of_false (fun h => absurd ((memV0pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV3pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV5pt _ _ _).2 (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt 1000 1000 (-1000), fin6_forall (P := fun i => pt 1000 1000 (-1000) ∈ V i ↔ i ∈ ({0} : Finset (Fin 6)))
        (iff_of_true ((memV0pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (-1000) 1000 1000, fin6_forall (P := fun i => pt (-1000) 1000 1000 ∈ V i ↔ i ∈ ({1} : Finset (Fin 6)))
        (iff_of_false (fun h => absurd ((memV0pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV1pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt 1000 499 1, fin6_forall (P := fun i => pt 1000 499 1 ∈ V i ↔ i ∈ ({2} : Finset (Fin 6)))
        (iff_of_false (fun h => absurd ((memV0pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV2pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt 202 0 1000, fin6_forall (P := fun i => pt 202 0 1000 ∈ V i ↔ i ∈ ({3} : Finset (Fin 6)))
        (iff_of_false (fun h => absurd ((memV0pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV3pt _ _ _).2 (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt (213/100) (-1/20) (113/100), fin6_forall (P := fun i => pt (213/100) (-1/20) (113/100) ∈ V i ↔ i ∈ ({5} : Finset (Fin 6)))
        (iff_of_false (fun h => absurd ((memV0pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_true ((memV5pt _ _ _).2 (by norm_num)) (by first | decide | simp))⟩
    · exact ⟨pt 1000 1000 1000, fin6_forall (P := fun i => pt 1000 1000 1000 ∈ V i ↔ i ∈ (∅ : Finset (Fin 6)))
        (iff_of_false (fun h => absurd ((memV0pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV1pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV2pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV3pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV4pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))
        (iff_of_false (fun h => absurd ((memV5pt _ _ _).1 h) (by norm_num)) (by first | decide | simp))⟩
  · rintro ⟨x, hx⟩
    by_cases h0 : x ∈ V 0
    · by_cases h1 : x ∈ V 1
      · by_cases h2 : x ∈ V 2
        · by_cases h3 : x ∈ V 3
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p345_nx x h3 h4 h5).elim
              · exact (bad_p234_nx x h2 h3 h4).elim
            · by_cases h5 : x ∈ V 5
              · exact (bad_p135_nx x h1 h3 h5).elim
              · exact (bad_p123_nx x h1 h2 h3).elim
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p245_nx x h2 h4 h5).elim
              · exact (bad_p124_nx x h1 h2 h4).elim
            · by_cases h5 : x ∈ V 5
              · exact (bad_p125_nx x h1 h2 h5).elim
              · have hσ : σ = ({0, 1, 2} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_true ((hx 1).1 h1) (by first | decide | simp))
                  (iff_of_true ((hx 2).1 h2) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_self _ _)
        · by_cases h3 : x ∈ V 3
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p345_nx x h3 h4 h5).elim
              · exact (bad_p034_nx x h0 h3 h4).elim
            · by_cases h5 : x ∈ V 5
              · exact (bad_p135_nx x h1 h3 h5).elim
              · have hσ : σ = ({0, 1, 3} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 1, 3} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_true ((hx 1).1 h1) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 3).1 h3) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p145_nx x h1 h4 h5).elim
              · have hσ : σ = ({0, 1, 4} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 1, 4} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_true ((hx 1).1 h1) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 4).1 h4) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            · by_cases h5 : x ∈ V 5
              · have hσ : σ = ({0, 1, 5} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 1, 5} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_true ((hx 1).1 h1) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 5).1 h5) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
              · have hσ : σ = ({0, 1} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 1} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_true ((hx 1).1 h1) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))
      · by_cases h2 : x ∈ V 2
        · by_cases h3 : x ∈ V 3
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p345_nx x h3 h4 h5).elim
              · exact (bad_p234_nx x h2 h3 h4).elim
            · by_cases h5 : x ∈ V 5
              · exact (bad_p0235_nx x h0 h2 h3 h5).elim
              · have hσ : σ = ({0, 2, 3} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 2, 3} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 2).1 h2) (by first | decide | simp))
                  (iff_of_true ((hx 3).1 h3) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p245_nx x h2 h4 h5).elim
              · have hσ : σ = ({0, 2, 4} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 2, 4} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 2).1 h2) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 4).1 h4) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
            · by_cases h5 : x ∈ V 5
              · have hσ : σ = ({0, 2, 5} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 2, 5} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 2).1 h2) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 5).1 h5) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))
              · have hσ : σ = ({0, 2} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 2} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 2).1 h2) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))
        · by_cases h3 : x ∈ V 3
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p345_nx x h3 h4 h5).elim
              · exact (bad_p034_nx x h0 h3 h4).elim
            · by_cases h5 : x ∈ V 5
              · have hσ : σ = ({0, 3, 5} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 3, 5} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 3).1 h3) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 5).1 h5) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))
              · have hσ : σ = ({0, 3} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 3} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 3).1 h3) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · have hσ : σ = ({0, 4, 5} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 4, 5} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 4).1 h4) (by first | decide | simp))
                  (iff_of_true ((hx 5).1 h5) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))
              · have hσ : σ = ({0, 4} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 4} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 4).1 h4) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))
            · by_cases h5 : x ∈ V 5
              · have hσ : σ = ({0, 5} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0, 5} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 5).1 h5) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))
              · have hσ : σ = ({0} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({0} : Finset (Fin 6)))
                  (iff_of_true ((hx 0).1 h0) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))))
    · by_cases h1 : x ∈ V 1
      · by_cases h2 : x ∈ V 2
        · by_cases h3 : x ∈ V 3
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p345_nx x h3 h4 h5).elim
              · exact (bad_p234_nx x h2 h3 h4).elim
            · by_cases h5 : x ∈ V 5
              · exact (bad_p135_nx x h1 h3 h5).elim
              · exact (bad_p123_nx x h1 h2 h3).elim
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p245_nx x h2 h4 h5).elim
              · exact (bad_p124_nx x h1 h2 h4).elim
            · by_cases h5 : x ∈ V 5
              · exact (bad_p125_nx x h1 h2 h5).elim
              · exact (bad_p12_n0 x h1 h2 h0).elim
        · by_cases h3 : x ∈ V 3
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p345_nx x h3 h4 h5).elim
              · have hσ : σ = ({1, 3, 4} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({1, 3, 4} : Finset (Fin 6)))
                  (iff_of_false (fun h => h0 ((hx 0).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 1).1 h1) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 3).1 h3) (by first | decide | simp))
                  (iff_of_true ((hx 4).1 h4) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))
            · by_cases h5 : x ∈ V 5
              · exact (bad_p135_nx x h1 h3 h5).elim
              · have hσ : σ = ({1, 3} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({1, 3} : Finset (Fin 6)))
                  (iff_of_false (fun h => h0 ((hx 0).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 1).1 h1) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 3).1 h3) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p145_nx x h1 h4 h5).elim
              · have hσ : σ = ({1, 4} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({1, 4} : Finset (Fin 6)))
                  (iff_of_false (fun h => h0 ((hx 0).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 1).1 h1) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 4).1 h4) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))
            · by_cases h5 : x ∈ V 5
              · exact (bad_p15_n0 x h1 h5 h0).elim
              · have hσ : σ = ({1} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({1} : Finset (Fin 6)))
                  (iff_of_false (fun h => h0 ((hx 0).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 1).1 h1) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))))
      · by_cases h2 : x ∈ V 2
        · by_cases h3 : x ∈ V 3
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p345_nx x h3 h4 h5).elim
              · exact (bad_p234_nx x h2 h3 h4).elim
            · by_cases h5 : x ∈ V 5
              · have hσ : σ = ({2, 3, 5} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({2, 3, 5} : Finset (Fin 6)))
                  (iff_of_false (fun h => h0 ((hx 0).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 2).1 h2) (by first | decide | simp))
                  (iff_of_true ((hx 3).1 h3) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 5).1 h5) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))
              · have hσ : σ = ({2, 3} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({2, 3} : Finset (Fin 6)))
                  (iff_of_false (fun h => h0 ((hx 0).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 2).1 h2) (by first | decide | simp))
                  (iff_of_true ((hx 3).1 h3) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p245_nx x h2 h4 h5).elim
              · exact (bad_p24_n0 x h2 h4 h0).elim
            · by_cases h5 : x ∈ V 5
              · have hσ : σ = ({2, 5} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({2, 5} : Finset (Fin 6)))
                  (iff_of_false (fun h => h0 ((hx 0).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 2).1 h2) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 5).1 h5) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))
              · have hσ : σ = ({2} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({2} : Finset (Fin 6)))
                  (iff_of_false (fun h => h0 ((hx 0).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 2).1 h2) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))))))
        · by_cases h3 : x ∈ V 3
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p345_nx x h3 h4 h5).elim
              · exact (bad_p34_n1 x h3 h4 h1).elim
            · by_cases h5 : x ∈ V 5
              · have hσ : σ = ({3, 5} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({3, 5} : Finset (Fin 6)))
                  (iff_of_false (fun h => h0 ((hx 0).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 3).1 h3) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 5).1 h5) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))
              · have hσ : σ = ({3} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({3} : Finset (Fin 6)))
                  (iff_of_false (fun h => h0 ((hx 0).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 3).1 h3) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))))))
          · by_cases h4 : x ∈ V 4
            · by_cases h5 : x ∈ V 5
              · exact (bad_p45_n0 x h4 h5 h0).elim
              · exact (bad_p4_n01 x h4 h0 h1).elim
            · by_cases h5 : x ∈ V 5
              · have hσ : σ = ({5} : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ ({5} : Finset (Fin 6)))
                  (iff_of_false (fun h => h0 ((hx 0).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_true ((hx 5).1 h5) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))))))))
              · have hσ : σ = (∅ : Finset (Fin 6)) := Finset.ext (fin6_forall (P := fun i => i ∈ σ ↔ i ∈ (∅ : Finset (Fin 6)))
                  (iff_of_false (fun h => h0 ((hx 0).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h1 ((hx 1).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h2 ((hx 2).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h3 ((hx 3).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h4 ((hx 4).2 h)) (by first | decide | simp))
                  (iff_of_false (fun h => h5 ((hx 5).2 h)) (by first | decide | simp)))
                rw [hσ]; exact hcode _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))))))))))))))))))))))))

theorem result : IsConvexCode code := by
  first
  | exact ⟨3, V, ⟨isOpen_V, realizes⟩, convex_V⟩
  | (unfold IsConvexCode Realizes; exact ⟨3, V, ⟨isOpen_V, realizes⟩, convex_V⟩)

end OMA.neural_code_six_neurons_triples_7_pf

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_triples_7.main :=
  OMA.neural_code_six_neurons_triples_7_pf.result
