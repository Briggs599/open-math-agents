import OMAStatements.S_neural_code_six_neurons_triples_3
import Mathlib

namespace OMA.neural_code_six_neurons_triples_3_proof

open OMA.S_neural_code_six_neurons_triples_3

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- A linear functional on `ℝ^3` with the given coefficients. -/
def L (c0 c1 c2 : ℝ) (x : E3) : ℝ := c0 * x 0 + c1 * x 1 + c2 * x 2

theorem L_lin (c0 c1 c2 : ℝ) : IsLinearMap ℝ (L c0 c1 c2) := by
  constructor
  · intro x y
    first
      | (simp only [L, PiLp.add_apply]; ring)
      | (simp only [L, WithLp.ofLp_add, Pi.add_apply]; ring)
      | (simp [L]; ring)
  · intro c x
    first
      | (simp only [L, PiLp.smul_apply, smul_eq_mul]; ring)
      | (simp only [L, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring)
      | (simp [L]; ring)

theorem L_cont (c0 c1 c2 : ℝ) : Continuous (L c0 c1 c2) := by
  first
    | (unfold L; fun_prop)
    | exact LinearMap.continuous_of_finiteDimensional (IsLinearMap.mk' _ (L_lin c0 c1 c2))

/-- Open half-space `L < r`. -/
def HL (c0 c1 c2 r : ℝ) : Set E3 := {x | L c0 c1 c2 x < r}
/-- Open half-space `r < L`. -/
def HG (c0 c1 c2 r : ℝ) : Set E3 := {x | r < L c0 c1 c2 x}

theorem HL_open (c0 c1 c2 r : ℝ) : IsOpen (HL c0 c1 c2 r) := isOpen_lt (L_cont c0 c1 c2) continuous_const
theorem HG_open (c0 c1 c2 r : ℝ) : IsOpen (HG c0 c1 c2 r) := isOpen_lt continuous_const (L_cont c0 c1 c2)
theorem HL_cvx (c0 c1 c2 r : ℝ) : Convex ℝ (HL c0 c1 c2 r) := convex_halfSpace_lt (L_lin c0 c1 c2) r
theorem HG_cvx (c0 c1 c2 r : ℝ) : Convex ℝ (HG c0 c1 c2 r) := convex_halfSpace_gt (L_lin c0 c1 c2) r

def S0 : Set E3 := HL (-1) (-6) 0 6 ∩ (HL 5 6 0 3)
def S1 : Set E3 := HL 5 6 0 3 ∩ (HL (-3) (-6) 0 6)
def S2 : Set E3 := HL 5 6 0 3 ∩ (HL (-9) 3 0 4)
def S3 : Set E3 := HL 5 6 0 3 ∩ (HG (-9) 3 0 4 ∩ (HG (-9) 5 0 (-1)))
def S4 : Set E3 := HL 5 6 0 3 ∩ (HG (-3) (-6) 0 6)
def S5 : Set E3 := HG (-1) (-6) 0 6 ∩ (HL 5 6 0 3)

/-- The six convex open sets. -/
def U : Fin 6 → Set E3 := ![S0, S1, S2, S3, S4, S5]

theorem U0_open : IsOpen (U 0) := ((HL_open (-1) (-6) 0 6).inter (HL_open 5 6 0 3))
theorem U0_cvx : Convex ℝ (U 0) := ((HL_cvx (-1) (-6) 0 6).inter (HL_cvx 5 6 0 3))
theorem mem0 (x : E3) : x ∈ U 0 ↔ ((-1) * x 0 + (-6) * x 1 + 0 * x 2 < 6 ∧ 5 * x 0 + 6 * x 1 + 0 * x 2 < 3) := Iff.rfl

theorem U1_open : IsOpen (U 1) := ((HL_open 5 6 0 3).inter (HL_open (-3) (-6) 0 6))
theorem U1_cvx : Convex ℝ (U 1) := ((HL_cvx 5 6 0 3).inter (HL_cvx (-3) (-6) 0 6))
theorem mem1 (x : E3) : x ∈ U 1 ↔ (5 * x 0 + 6 * x 1 + 0 * x 2 < 3 ∧ (-3) * x 0 + (-6) * x 1 + 0 * x 2 < 6) := Iff.rfl

theorem U2_open : IsOpen (U 2) := ((HL_open 5 6 0 3).inter (HL_open (-9) 3 0 4))
theorem U2_cvx : Convex ℝ (U 2) := ((HL_cvx 5 6 0 3).inter (HL_cvx (-9) 3 0 4))
theorem mem2 (x : E3) : x ∈ U 2 ↔ (5 * x 0 + 6 * x 1 + 0 * x 2 < 3 ∧ (-9) * x 0 + 3 * x 1 + 0 * x 2 < 4) := Iff.rfl

theorem U3_open : IsOpen (U 3) := ((HL_open 5 6 0 3).inter ((HG_open (-9) 3 0 4).inter (HG_open (-9) 5 0 (-1))))
theorem U3_cvx : Convex ℝ (U 3) := ((HL_cvx 5 6 0 3).inter ((HG_cvx (-9) 3 0 4).inter (HG_cvx (-9) 5 0 (-1))))
theorem mem3 (x : E3) : x ∈ U 3 ↔ (5 * x 0 + 6 * x 1 + 0 * x 2 < 3 ∧ 4 < (-9) * x 0 + 3 * x 1 + 0 * x 2 ∧ (-1) < (-9) * x 0 + 5 * x 1 + 0 * x 2) := Iff.rfl

theorem U4_open : IsOpen (U 4) := ((HL_open 5 6 0 3).inter (HG_open (-3) (-6) 0 6))
theorem U4_cvx : Convex ℝ (U 4) := ((HL_cvx 5 6 0 3).inter (HG_cvx (-3) (-6) 0 6))
theorem mem4 (x : E3) : x ∈ U 4 ↔ (5 * x 0 + 6 * x 1 + 0 * x 2 < 3 ∧ 6 < (-3) * x 0 + (-6) * x 1 + 0 * x 2) := Iff.rfl

theorem U5_open : IsOpen (U 5) := ((HG_open (-1) (-6) 0 6).inter (HL_open 5 6 0 3))
theorem U5_cvx : Convex ℝ (U 5) := ((HG_cvx (-1) (-6) 0 6).inter (HL_cvx 5 6 0 3))
theorem mem5 (x : E3) : x ∈ U 5 ↔ (6 < (-1) * x 0 + (-6) * x 1 + 0 * x 2 ∧ 5 * x 0 + 6 * x 1 + 0 * x 2 < 3) := Iff.rfl

/-- A point of `ℝ^3`. -/
def pt (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]
theorem pt_0 (a b c : ℝ) : (pt a b c) 0 = a := rfl
theorem pt_1 (a b c : ℝ) : (pt a b c) 1 = b := rfl
theorem pt_2 (a b c : ℝ) : (pt a b c) 2 = c := rfl

theorem wit (p : E3) (σ : Finset (Fin 6))
    (h0 : p ∈ U 0 ↔ (0 : Fin 6) ∈ σ)
    (h1 : p ∈ U 1 ↔ (1 : Fin 6) ∈ σ)
    (h2 : p ∈ U 2 ↔ (2 : Fin 6) ∈ σ)
    (h3 : p ∈ U 3 ↔ (3 : Fin 6) ∈ σ)
    (h4 : p ∈ U 4 ↔ (4 : Fin 6) ∈ σ)
    (h5 : p ∈ U 5 ↔ (5 : Fin 6) ∈ σ) :
    ∀ i, p ∈ U i ↔ i ∈ σ := by
  intro i; fin_cases i
  exacts [h0, h1, h2, h3, h4, h5]

theorem eq6 {σ τ : Finset (Fin 6)}
    (h0 : (0 : Fin 6) ∈ σ ↔ (0 : Fin 6) ∈ τ)
    (h1 : (1 : Fin 6) ∈ σ ↔ (1 : Fin 6) ∈ τ)
    (h2 : (2 : Fin 6) ∈ σ ↔ (2 : Fin 6) ∈ τ)
    (h3 : (3 : Fin 6) ∈ σ ↔ (3 : Fin 6) ∈ τ)
    (h4 : (4 : Fin 6) ∈ σ ↔ (4 : Fin 6) ∈ τ)
    (h5 : (5 : Fin 6) ∈ σ ↔ (5 : Fin 6) ∈ τ) :
    σ = τ := by
  ext i; fin_cases i
  exacts [h0, h1, h2, h3, h4, h5]

theorem realize (σ : Finset (Fin 6)) (hσ : σ ∈ code) : ∃ x : E3, ∀ i, x ∈ U i ↔ i ∈ σ := by
  simp only [code, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨pt (7/4) (-1) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-1/2) (1/2) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-3/5) (-4/5) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-1) (-3/4) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 2 (-3/2) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 60 (-60) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-60) (-60) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-1819/6348) (3007/6348) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-2/23) (-22/23) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-16/23) (-15/23) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-315/437) (-1087/1311) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (126/59) (-80/59) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-6/59) (-58/59) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (2/23) (-24/23) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-868/1121) (-2929/3363) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-2) (-4) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-2/3) (-2/3) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 0 (-1) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-14/19) (-50/57) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 60 (-11) 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))

theorem pattern (x : E3) (σ : Finset (Fin 6)) (hx : ∀ i, x ∈ U i ↔ i ∈ σ) : σ ∈ code := by
  by_cases h0 : x ∈ U 0
  · by_cases h1 : x ∈ U 1
    · by_cases h2 : x ∈ U 2
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              linarith
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0, 1, 2} := eq6 (iff_of_true e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_self _ _))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0, 1, 3} := eq6 (iff_of_true e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0, 1} := eq6 (iff_of_true e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
    · by_cases h2 : x ∈ U 2
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              linarith
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0, 2, 4} := eq6 (iff_of_true e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0, 2} := eq6 (iff_of_true e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0, 3, 4} := eq6 (iff_of_true e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0, 3} := eq6 (iff_of_true e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0, 4} := eq6 (iff_of_true e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              obtain ⟨h0_0, h0_1⟩ := h0
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0} := eq6 (iff_of_true e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
  · by_cases h1 : x ∈ U 1
    · by_cases h2 : x ∈ U 2
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              linarith
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∈ σ := (hx 5).1 h5
              have hσ : σ = {1, 2, 5} := eq6 (iff_of_false e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_true e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {1, 2} := eq6 (iff_of_false e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem0] at h0
              simp only [not_and_or, not_lt] at h0
              rcases h0 with h0 | h0 <;> linarith
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              rw [mem2] at h2
              simp only [not_and_or, not_lt] at h2
              rcases h2 with h2 | h2 <;> linarith
            · exfalso
              rw [mem1] at h1
              obtain ⟨h1_0, h1_1⟩ := h1
              rw [mem0] at h0
              simp only [not_and_or, not_lt] at h0
              rw [mem2] at h2
              simp only [not_and_or, not_lt] at h2
              rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2 <;> linarith
    · by_cases h2 : x ∈ U 2
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              linarith
            · exfalso
              rw [mem2] at h2
              obtain ⟨h2_0, h2_1⟩ := h2
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              linarith
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∈ σ := (hx 5).1 h5
              have hσ : σ = {2, 4, 5} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_true e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {2, 4} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∈ σ := (hx 5).1 h5
              have hσ : σ = {2, 5} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_true e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {2} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∈ σ := (hx 5).1 h5
              have hσ : σ = {3, 4, 5} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_true e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {3, 4} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              rw [mem4] at h4
              simp only [not_and_or, not_lt] at h4
              rcases h4 with h4 | h4 <;> linarith
            · exfalso
              rw [mem3] at h3
              obtain ⟨h3_0, h3_1, h3_2⟩ := h3
              rw [mem0] at h0
              simp only [not_and_or, not_lt] at h0
              rw [mem4] at h4
              simp only [not_and_or, not_lt] at h4
              rcases h0 with h0 | h0 <;> rcases h4 with h4 | h4 <;> linarith
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∈ σ := (hx 5).1 h5
              have hσ : σ = {4, 5} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_true e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {4} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1⟩ := h5
              rw [mem2] at h2
              simp only [not_and_or, not_lt] at h2
              rw [mem4] at h4
              simp only [not_and_or, not_lt] at h4
              rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4 <;> linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = ∅ := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]

theorem solution_main : IsConvexCode code := by
  unfold IsConvexCode
  refine ⟨3, U, ?_, ?_⟩
  · unfold Realizes
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i
      exacts [U0_open, U1_open, U2_open, U3_open, U4_open, U5_open]
    · intro σ
      constructor
      · exact realize σ
      · rintro ⟨x, hx⟩
        exact pattern x σ hx
  · intro i; fin_cases i
    exacts [U0_cvx, U1_cvx, U2_cvx, U3_cvx, U4_cvx, U5_cvx]

end OMA.neural_code_six_neurons_triples_3_proof

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_triples_3.main :=
  OMA.neural_code_six_neurons_triples_3_proof.solution_main
