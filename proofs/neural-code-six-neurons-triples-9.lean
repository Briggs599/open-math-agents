import OMAStatements.S_neural_code_six_neurons_triples_9
import Mathlib

namespace OMA.neural_code_six_neurons_triples_9_proof

open OMA.S_neural_code_six_neurons_triples_9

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

def S0 : Set E3 := HG 1 1 1 1
def S1 : Set E3 := HL 1 0 0 0
def S2 : Set E3 := HL 0 1 0 0
def S3 : Set E3 := HL 0 0 1 0
def S4 : Set E3 := HL 1 0 0 (9/10) ∩ (HL 0 1 0 (9/10) ∩ (HL 0 0 1 (9/10) ∩ (HG 1 1 1 (1/10) ∩ (HL 0 1 1 1))))
def S5 : Set E3 := HL 20 0 6 19 ∩ (HG 20 0 6 17 ∩ (HL 0 20 (-12) (-23) ∩ (HG 0 20 (-12) (-25) ∩ (HG 0 0 1 (-1) ∩ (HL 0 0 1 4)))))

/-- The six convex open sets. -/
def U : Fin 6 → Set E3 := ![S0, S1, S2, S3, S4, S5]

theorem U0_open : IsOpen (U 0) := (HG_open 1 1 1 1)
theorem U0_cvx : Convex ℝ (U 0) := (HG_cvx 1 1 1 1)
theorem mem0 (x : E3) : x ∈ U 0 ↔ (1 < 1 * x 0 + 1 * x 1 + 1 * x 2) := Iff.rfl

theorem U1_open : IsOpen (U 1) := (HL_open 1 0 0 0)
theorem U1_cvx : Convex ℝ (U 1) := (HL_cvx 1 0 0 0)
theorem mem1 (x : E3) : x ∈ U 1 ↔ (1 * x 0 + 0 * x 1 + 0 * x 2 < 0) := Iff.rfl

theorem U2_open : IsOpen (U 2) := (HL_open 0 1 0 0)
theorem U2_cvx : Convex ℝ (U 2) := (HL_cvx 0 1 0 0)
theorem mem2 (x : E3) : x ∈ U 2 ↔ (0 * x 0 + 1 * x 1 + 0 * x 2 < 0) := Iff.rfl

theorem U3_open : IsOpen (U 3) := (HL_open 0 0 1 0)
theorem U3_cvx : Convex ℝ (U 3) := (HL_cvx 0 0 1 0)
theorem mem3 (x : E3) : x ∈ U 3 ↔ (0 * x 0 + 0 * x 1 + 1 * x 2 < 0) := Iff.rfl

theorem U4_open : IsOpen (U 4) := ((HL_open 1 0 0 (9/10)).inter ((HL_open 0 1 0 (9/10)).inter ((HL_open 0 0 1 (9/10)).inter ((HG_open 1 1 1 (1/10)).inter (HL_open 0 1 1 1)))))
theorem U4_cvx : Convex ℝ (U 4) := ((HL_cvx 1 0 0 (9/10)).inter ((HL_cvx 0 1 0 (9/10)).inter ((HL_cvx 0 0 1 (9/10)).inter ((HG_cvx 1 1 1 (1/10)).inter (HL_cvx 0 1 1 1)))))
theorem mem4 (x : E3) : x ∈ U 4 ↔ (1 * x 0 + 0 * x 1 + 0 * x 2 < (9/10) ∧ 0 * x 0 + 1 * x 1 + 0 * x 2 < (9/10) ∧ 0 * x 0 + 0 * x 1 + 1 * x 2 < (9/10) ∧ (1/10) < 1 * x 0 + 1 * x 1 + 1 * x 2 ∧ 0 * x 0 + 1 * x 1 + 1 * x 2 < 1) := Iff.rfl

theorem U5_open : IsOpen (U 5) := ((HL_open 20 0 6 19).inter ((HG_open 20 0 6 17).inter ((HL_open 0 20 (-12) (-23)).inter ((HG_open 0 20 (-12) (-25)).inter ((HG_open 0 0 1 (-1)).inter (HL_open 0 0 1 4))))))
theorem U5_cvx : Convex ℝ (U 5) := ((HL_cvx 20 0 6 19).inter ((HG_cvx 20 0 6 17).inter ((HL_cvx 0 20 (-12) (-23)).inter ((HG_cvx 0 20 (-12) (-25)).inter ((HG_cvx 0 0 1 (-1)).inter (HL_cvx 0 0 1 4))))))
theorem mem5 (x : E3) : x ∈ U 5 ↔ (20 * x 0 + 0 * x 1 + 6 * x 2 < 19 ∧ 17 < 20 * x 0 + 0 * x 1 + 6 * x 2 ∧ 0 * x 0 + 20 * x 1 + (-12) * x 2 < (-23) ∧ (-25) < 0 * x 0 + 20 * x 1 + (-12) * x 2 ∧ (-1) < 0 * x 0 + 0 * x 1 + 1 * x 2 ∧ 0 * x 0 + 0 * x 1 + 1 * x 2 < 4) := Iff.rfl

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
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨pt (-1) (-1) 50, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-1) 50 (-1), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-1/4) (43/40) (15/4), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 50 (-1) (-1), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (3/4) (-1/4) (3/4), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (1/2) (-2/5) (13/10), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (3/4) (3/4) (-1/4), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-50) (-50) (-50), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-1/4) (-1/4) (3/4), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-1/4) (3/4) (-1/4), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (3/4) (-1/4) (-1/4), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 1 (-7/5) (-2/5), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (7/10) (-4/5) (7/10), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-1) 50 50, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 50 (-50) 50, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 50 50 (-50), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (1/2) (1/4) (1/2), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (1/5) (1/5) (12/5), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-1) (-50) 50, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-50) 50 (-50), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-1/4) (1/4) (1/2), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 50 (-50) (-1), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (1/2) (-1/2) (1/2), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (4/5) (-11/10) (1/5), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (1/2) (1/2) (-1/2), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 50 50 50, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_true (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (-50) 2 48, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 49 (-50) 1, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 49 1 (-50), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt (1/4) (1/4) (1/4), wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (iff_of_false (by rw [mem0]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem1]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem2]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem3]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_true (by rw [mem4]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
    · exact (iff_of_false (by rw [mem5]; first | norm_num [pt_0, pt_1, pt_2] | norm_num [pt]) (by first | decide | simp))
  · refine ⟨pt 0 0 0, wit _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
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
              rw [mem1] at h1
              rw [mem2] at h2
              rw [mem3] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              rw [mem1] at h1
              rw [mem2] at h2
              rw [mem3] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              rw [mem1] at h1
              rw [mem2] at h2
              rw [mem3] at h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              rw [mem1] at h1
              rw [mem2] at h2
              rw [mem3] at h3
              linarith
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              rw [mem1] at h1
              rw [mem2] at h2
              rw [mem3, not_lt] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              rw [mem1] at h1
              rw [mem2] at h2
              rw [mem3, not_lt] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              rw [mem1] at h1
              rw [mem2] at h2
              rw [mem3, not_lt] at h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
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
              rw [mem1] at h1
              rw [mem2, not_lt] at h2
              rw [mem3] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              rw [mem1] at h1
              rw [mem2, not_lt] at h2
              rw [mem3] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              rw [mem1] at h1
              rw [mem2, not_lt] at h2
              rw [mem3] at h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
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
              rw [mem1] at h1
              rw [mem2, not_lt] at h2
              rw [mem3, not_lt] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              rw [mem1] at h1
              rw [mem2, not_lt] at h2
              rw [mem3, not_lt] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∈ σ := (hx 5).1 h5
              have hσ : σ = {0, 1, 5} := eq6 (iff_of_true e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_true e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0, 1} := eq6 (iff_of_true e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
    · by_cases h2 : x ∈ U 2
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              rw [mem1, not_lt] at h1
              rw [mem2] at h2
              rw [mem3] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · exfalso
              rw [mem0] at h0
              rw [mem1, not_lt] at h1
              rw [mem2] at h2
              rw [mem3] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              rw [mem1, not_lt] at h1
              rw [mem2] at h2
              rw [mem3] at h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0, 2, 3} := eq6 (iff_of_true e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              rw [mem1, not_lt] at h1
              rw [mem2] at h2
              rw [mem3, not_lt] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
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
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∈ σ := (hx 5).1 h5
              have hσ : σ = {0, 2, 5} := eq6 (iff_of_true e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_true e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0, 2} := eq6 (iff_of_true e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              rw [mem1, not_lt] at h1
              rw [mem2, not_lt] at h2
              rw [mem3] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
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
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              rw [mem1, not_lt] at h1
              rw [mem2, not_lt] at h2
              rw [mem3] at h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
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
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0] at h0
              rw [mem1, not_lt] at h1
              rw [mem2, not_lt] at h2
              rw [mem3, not_lt] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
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
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∈ σ := (hx 5).1 h5
              have hσ : σ = {0, 5} := eq6 (iff_of_true e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_true e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
            · have e0 : (0 : Fin 6) ∈ σ := (hx 0).1 h0
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {0} := eq6 (iff_of_true e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
  · by_cases h1 : x ∈ U 1
    · by_cases h2 : x ∈ U 2
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1] at h1
              rw [mem2] at h2
              rw [mem3] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1] at h1
              rw [mem2] at h2
              rw [mem3] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              linarith
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1] at h1
              rw [mem2] at h2
              rw [mem3] at h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {1, 2, 3} := eq6 (iff_of_false e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1] at h1
              rw [mem2] at h2
              rw [mem3, not_lt] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {1, 2, 4} := eq6 (iff_of_false e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1] at h1
              rw [mem2] at h2
              rw [mem3, not_lt] at h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {1, 2} := eq6 (iff_of_false e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1] at h1
              rw [mem2, not_lt] at h2
              rw [mem3] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {1, 3, 4} := eq6 (iff_of_false e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1] at h1
              rw [mem2, not_lt] at h2
              rw [mem3] at h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {1, 3} := eq6 (iff_of_false e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1] at h1
              rw [mem2, not_lt] at h2
              rw [mem3, not_lt] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {1, 4} := eq6 (iff_of_false e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1] at h1
              rw [mem2, not_lt] at h2
              rw [mem3, not_lt] at h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∈ σ := (hx 1).1 h1
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {1} := eq6 (iff_of_false e0 (by decide)) (iff_of_true e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
    · by_cases h2 : x ∈ U 2
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1, not_lt] at h1
              rw [mem2] at h2
              rw [mem3] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {2, 3, 4} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∈ σ := (hx 5).1 h5
              have hσ : σ = {2, 3, 5} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_true e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∈ σ := (hx 2).1 h2
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {2, 3} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_true e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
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
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))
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
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))))))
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
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))))))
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
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
      · by_cases h3 : x ∈ U 3
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1, not_lt] at h1
              rw [mem2, not_lt] at h2
              rw [mem3] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {3, 4} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1, not_lt] at h1
              rw [mem2, not_lt] at h2
              rw [mem3] at h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∈ σ := (hx 3).1 h3
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {3} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_true e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
        · by_cases h4 : x ∈ U 4
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1, not_lt] at h1
              rw [mem2, not_lt] at h2
              rw [mem3, not_lt] at h3
              rw [mem4] at h4
              obtain ⟨h4_0, h4_1, h4_2, h4_3, h4_4⟩ := h4
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∈ σ := (hx 4).1 h4
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = {4} := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_true e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))))))))))))
                | (simp only [code, Finset.mem_coe]; decide)
                | decide
                | simp [code]
          · by_cases h5 : x ∈ U 5
            · exfalso
              rw [mem0, not_lt] at h0
              rw [mem1, not_lt] at h1
              rw [mem2, not_lt] at h2
              rw [mem3, not_lt] at h3
              rw [mem5] at h5
              obtain ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5⟩ := h5
              linarith
            · have e0 : (0 : Fin 6) ∉ σ := fun h => h0 ((hx 0).2 h)
              have e1 : (1 : Fin 6) ∉ σ := fun h => h1 ((hx 1).2 h)
              have e2 : (2 : Fin 6) ∉ σ := fun h => h2 ((hx 2).2 h)
              have e3 : (3 : Fin 6) ∉ σ := fun h => h3 ((hx 3).2 h)
              have e4 : (4 : Fin 6) ∉ σ := fun h => h4 ((hx 4).2 h)
              have e5 : (5 : Fin 6) ∉ σ := fun h => h5 ((hx 5).2 h)
              have hσ : σ = ∅ := eq6 (iff_of_false e0 (by decide)) (iff_of_false e1 (by decide)) (iff_of_false e2 (by decide)) (iff_of_false e3 (by decide)) (iff_of_false e4 (by decide)) (iff_of_false e5 (by decide))
              subst hσ
              first
                | (simp only [code, Finset.mem_coe]; exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))))))))))))))))))))))))))))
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

end OMA.neural_code_six_neurons_triples_9_proof

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_triples_9.main :=
  OMA.neural_code_six_neurons_triples_9_proof.solution_main
