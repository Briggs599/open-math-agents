import OMAStatements.S_mo_469838
import Mathlib

/-! Own disproof. Affinely independent 4-tuples in `ℝ³` come in two orientations: the determinant
of the edge matrix `(p (i+1) - p 0)` is continuous and nonzero on the set, and it is `1` on the
standard simplex and `-1` after swapping two vertices. A connected set has an interval as image,
which would contain `0`. -/

namespace OMA.P_mo_469838
open OMA.S_mo_469838 Matrix

def edgeMat (p : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => p i.succ j - p 0 j

lemma edgeMat_cont : Continuous edgeMat := by
  refine continuous_matrix fun i j => ?_
  simp only [edgeMat, Matrix.of_apply]
  fun_prop

lemma comb (p : Fin 4 → Fin 3 → ℝ) (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0) :
    (∑ i, w i • p i) = (fun i => w i.succ) ᵥ* edgeMat p := by
  have h0 : w 0 = -∑ i : Fin 3, w i.succ := by
    rw [Fin.sum_univ_succ] at hw
    linarith
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, edgeMat,
    Matrix.of_apply]
  rw [Fin.sum_univ_succ, h0]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

lemma det_ne_zero {p : Fin 4 → Fin 3 → ℝ} (hp : AffineIndependent ℝ p) :
    (edgeMat p).det ≠ 0 := by
  intro h
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  let w : Fin 4 → ℝ := Fin.cons (-∑ i, c i) c
  have hw : ∑ i, w i = 0 := by
    rw [Fin.sum_univ_succ]
    simp [w]
  have hwc : (fun i : Fin 3 => w i.succ) = c := by
    funext i
    simp [w]
  have hcomb : ∑ i, w i • p i = 0 := by
    rw [comb p w hw, hwc]
    exact hc
  have hall := affineIndependent_iff.mp hp Finset.univ w hw hcomb
  apply hc0
  funext i
  have := hall i.succ (Finset.mem_univ _)
  simpa [w] using this

lemma indep_of_det {p : Fin 4 → Fin 3 → ℝ} (hp : (edgeMat p).det ≠ 0) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff]
  intro s w hw hcomb
  let w' : Fin 4 → ℝ := fun i => if i ∈ s then w i else 0
  have hw' : ∑ i, w' i = 0 := by
    simp only [w', Finset.sum_ite_mem, Finset.univ_inter]
    exact hw
  have hcomb' : ∑ i, w' i • p i = 0 := by
    simp only [w', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    exact hcomb
  rw [comb p w' hw'] at hcomb'
  have hc : (fun i : Fin 3 => w' i.succ) = 0 := by
    by_contra hne
    exact hp (Matrix.exists_vecMul_eq_zero_iff.mp ⟨_, hne, hcomb'⟩)
  have h0 : w' 0 = 0 := by
    rw [Fin.sum_univ_succ] at hw'
    have : ∑ i : Fin 3, w' i.succ = 0 := by
      have h2 := congrArg (fun f : Fin 3 → ℝ => ∑ i, f i) hc
      simpa using h2
    linarith
  intro e he
  have hwe : w' e = 0 := by
    exact Fin.cases (motive := fun e => w' e = 0) h0 (fun i => congrFun hc i) e
  simpa [w', he] using hwe

def pp : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
def pm : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]

lemma det_pp : (edgeMat pp).det = 1 := by
  simp [edgeMat, pp, Matrix.det_fin_three] <;> norm_num

lemma det_pm : (edgeMat pm).det = -1 := by
  simp [edgeMat, pm, Matrix.det_fin_three] <;> norm_num

end OMA.P_mo_469838

open OMA.P_mo_469838 OMA.S_mo_469838 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469838.main) := by
  intro hconn
  have hS : IsPreconnected ((fun p => (edgeMat p).det) '' tetrahedronRealizations) :=
    hconn.isPreconnected.image _ (edgeMat_cont.matrix_det).continuousOn
  have hpp : pp ∈ tetrahedronRealizations := indep_of_det (by rw [det_pp]; norm_num)
  have hpm : pm ∈ tetrahedronRealizations := indep_of_det (by rw [det_pm]; norm_num)
  have h1 : (-1 : ℝ) ∈ (fun p => (edgeMat p).det) '' tetrahedronRealizations := ⟨pm, hpm, det_pm⟩
  have h2 : (1 : ℝ) ∈ (fun p => (edgeMat p).det) '' tetrahedronRealizations := ⟨pp, hpp, det_pp⟩
  have hsub := hS.Icc_subset h1 h2
  obtain ⟨q, hq, hq0⟩ := hsub (show (0 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num)
  exact det_ne_zero hq hq0
