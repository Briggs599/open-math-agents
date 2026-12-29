import OMAStatements.S_mo_406611_c2
import Mathlib

namespace OMA.mo_406611_c2_disproof

open OMA.S_mo_406611_c2 Matrix

/-! The counterexample of the docstring: the undirected 6-cycle on `0, ..., 5`, every edge taken in
both directions, with weight `1` out of even vertices and `1/2` out of odd vertices. The matrix
`1 - Xc` has the explicit integer inverse `Bc`, and `Bc j i = 0` whenever `Xc i j ≠ 0`, so the
Hadamard product of `(1 - Xc)⁻¹ᵀ` with `Xc` vanishes. But `0 → 1 → 0` is a closed walk. -/

/-- Weight matrix of the 6-cycle. -/
noncomputable def Xc : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, 0, 0, 0, 1;
     1/2, 0, 1/2, 0, 0, 0;
     0, 1, 0, 1, 0, 0;
     0, 0, 1/2, 0, 1/2, 0;
     0, 0, 0, 1, 0, 1;
     1/2, 0, 0, 0, 1/2, 0]

/-- The inverse of `1 - Xc`. -/
def Bc : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, -1, -2, -1, 0;
     0, 1, 0, -1, -1, -1;
     -1, 0, 1, 0, -1, -2;
     -1, -1, 0, 1, 0, -1;
     -1, -2, -1, 0, 1, 0;
     0, -1, -1, -1, 0, 1]

theorem hmul : (1 - Xc) * Bc = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xc, Bc, Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply] <;> norm_num

theorem hunit : IsUnit (1 - Xc) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hmul)

theorem hhad : Matrix.hadamard ((1 - Xc)⁻¹)ᵀ Xc = 0 := by
  rw [Matrix.inv_eq_right_inv hmul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Xc, Bc, Matrix.hadamard_apply] <;> norm_num

theorem hnn : ∀ i j, 0 ≤ Xc i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Xc]

theorem hdiag : ∀ i, Xc i i = 0 := by
  intro i
  fin_cases i <;> simp [Xc]

theorem h01 : 0 < Xc 0 1 := by norm_num [Xc]

theorem h10 : 0 < Xc 1 0 := by norm_num [Xc]

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_406611_c2.main) := by
  intro h
  have hdag : IsDAGWeight Xc := (h 6 Xc hnn hdiag hunit).mp hhad
  exact hdag 0 (Relation.TransGen.head h01 (Relation.TransGen.single h10))

end OMA.mo_406611_c2_disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406611_c2.main) :=
  OMA.mo_406611_c2_disproof.disproof_aux
