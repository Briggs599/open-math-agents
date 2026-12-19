import OMAStatements.S_mo_188
import Mathlib

/-! Own proof of mo-188 (lane D170): determinant multiplicativity for the congruence and
reference-pairing identities, scalar matrices `2 • 1` for the non-invariance, Sylvester's
identity `det (1 + A B) = det (1 + B A)` for the Fredholm determinant, block-triangular
reindexing for the append rule, and an explicit rank-one perturbation on `ℕ → ℚ`. -/

namespace OMA.S_mo_188.Pf
open OMA.S_mo_188

theorem lin_expand {n : ℕ} {R : Type} [CommRing R] (f : (Fin n → R) →ₗ[R] R) (x : Fin n → R) :
    f x = ∑ b, x b * f (Pi.single b 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ f x]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have e : (fun j => if b = j then (1 : R) else 0) = Pi.single b 1 := by
    funext j
    by_cases h : b = j
    · subst h
      simp
    · rw [if_neg h, Pi.single_eq_of_ne' h]
  rw [smul_eq_mul, e]

theorem fred_fin (n m : ℕ) (R : Type) [CommRing R] (d : FiniteRankData (Fin n → R) R m) :
    fredholmDet d = Matrix.det (1 + d.toMatrix) := by
  have hg : d.gramMatrix = (Matrix.of fun i b => d.φ i (Pi.single b 1)) *
      (Matrix.of fun a j => d.u j a) := by
    ext i j
    simp only [FiniteRankData.gramMatrix, Matrix.of_apply, Matrix.mul_apply]
    rw [lin_expand (d.φ i) (d.u j)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  have ht : d.toMatrix = (Matrix.of fun a j => d.u j a) *
      (Matrix.of fun i b => d.φ i (Pi.single b 1)) := by
    ext a b
    simp only [FiniteRankData.toMatrix, Matrix.of_apply, Matrix.mul_apply]
  unfold fredholmDet
  rw [hg, ht, Matrix.det_one_add_mul_comm]

theorem conj_part (V R : Type) [CommRing R] [AddCommGroup V] [Module R V] (m : ℕ)
    (g : V ≃ₗ[R] V) (d : FiniteRankData V R m) :
    (∀ v : V, (d.conj g).op v = g.symm (d.op (g v))) ∧
      fredholmDet (d.conj g) = fredholmDet d := by
  refine ⟨fun v => ?_, ?_⟩
  · simp [FiniteRankData.op, FiniteRankData.conj, LinearMap.sum_apply, map_sum, map_smul]
  · have hG : (d.conj g).gramMatrix = d.gramMatrix := by
      ext i j
      simp [FiniteRankData.gramMatrix, FiniteRankData.conj]
    unfold fredholmDet
    rw [hG]

theorem append_part (V R : Type) [CommRing R] [AddCommGroup V] [Module R V] (m₁ m₂ : ℕ)
    (d₁ : FiniteRankData V R m₁) (d₂ : FiniteRankData V R m₂)
    (h : ∀ (i : Fin m₁) (j : Fin m₂), d₁.φ i (d₂.u j) = 0) :
    (∀ v : V, (d₁.append d₂).op v = d₁.op v + d₂.op v) ∧
      fredholmDet (d₁.append d₂) = fredholmDet d₁ * fredholmDet d₂ := by
  refine ⟨fun v => ?_, ?_⟩
  · simp [FiniteRankData.op, FiniteRankData.append, LinearMap.sum_apply, Fin.sum_univ_add]
  · have hG : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (d₁.append d₂).gramMatrix =
        Matrix.fromBlocks d₁.gramMatrix 0 (Matrix.of fun i j => d₂.φ i (d₁.u j))
          d₂.gramMatrix := by
      ext (i | i) (j | j) <;>
        simp [Matrix.reindex_apply, FiniteRankData.gramMatrix, FiniteRankData.append, h]
    have h1 : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
        (1 : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) R) = 1 := by
      rw [Matrix.reindex_apply]
      exact Matrix.submatrix_one_equiv _
    have e : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
        (1 + (d₁.append d₂).gramMatrix) =
        Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
          (1 : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) R) +
        Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (d₁.append d₂).gramMatrix := rfl
    unfold fredholmDet
    rw [← Matrix.det_reindex_self finSumFinEquiv.symm (1 + (d₁.append d₂).gramMatrix), e, h1, hG,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
    simp only [add_zero, zero_add]
    exact Matrix.det_fromBlocks_zero₁₂ _ _ _

theorem no_invariant (n : ℕ) (hn : 1 ≤ n) (D : Matrix (Fin n) (Fin n) ℚ → ℚ)
    (hs : ∀ P G : Matrix (Fin n) (Fin n) ℚ, D (P * G * P.transpose) = Matrix.det P ^ 2 * D G)
    (hi : ∀ P PInv G : Matrix (Fin n) (Fin n) ℚ,
      P * PInv = 1 → PInv * P = 1 → D (P * G * P.transpose) = D G)
    (G : Matrix (Fin n) (Fin n) ℚ) : D G = 0 := by
  have h2 : (1 : ℚ) < (2 : ℚ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have hP : (Matrix.diagonal fun _ : Fin n => (2 : ℚ)) * Matrix.diagonal (fun _ => (1 / 2 : ℚ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    show Matrix.diagonal _ = Matrix.diagonal fun _ => (1 : ℚ)
    congr 1
    funext i
    norm_num
  have hP' : (Matrix.diagonal fun _ : Fin n => (1 / 2 : ℚ)) * Matrix.diagonal (fun _ => (2 : ℚ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    show Matrix.diagonal _ = Matrix.diagonal fun _ => (1 : ℚ)
    congr 1
    funext i
    norm_num
  have e1 := hs (Matrix.diagonal fun _ => (2 : ℚ)) G
  have e2 := hi (Matrix.diagonal fun _ => (2 : ℚ)) (Matrix.diagonal fun _ => (1 / 2 : ℚ)) G hP hP'
  simp only [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e1
  rw [e2] at e1
  have h4 : (1 : ℚ) < ((2 : ℚ) ^ n) ^ 2 := by nlinarith [h2]
  have h5 : (((2 : ℚ) ^ n) ^ 2 - 1) * D G = 0 := by linear_combination -e1
  rcases mul_eq_zero.mp h5 with h | h
  · linarith
  · exact h

end OMA.S_mo_188.Pf

open OMA.S_mo_188 OMA.S_mo_188.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_188.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n R _ P G
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  · intro n R _ P PInv T h
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at h'
    rw [Matrix.det_mul, Matrix.det_mul]
    linear_combination (Matrix.det T) * h'
  · intro n R _ P PInv G G₀ G₀Inv h1 _ h3
    have e1 := congrArg Matrix.det h1
    have e3 := congrArg Matrix.det h3
    rw [Matrix.det_mul, Matrix.det_one] at e1 e3
    simp only [Matrix.det_mul, Matrix.det_transpose]
    constructor
    · linear_combination
        (Matrix.det G * Matrix.det G₀Inv * (Matrix.det P * Matrix.det PInv + 1)) * e1
    · linear_combination Matrix.det G * e3
  · intro n R _ G₀ G₀Inv G₁ G₁Inv G₂ h
    have e := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at e
    simp only [Matrix.det_mul]
    linear_combination (-(Matrix.det G₂ * Matrix.det G₀Inv)) * e
  · exact no_invariant
  · intro m r R _ P Q
    exact Matrix.det_one_add_mul_comm P Q
  · exact fred_fin
  · exact conj_part
  · exact append_part
  · intro c
    refine ⟨⟨fun _ => Pi.single 0 1, fun _ => c • LinearMap.proj (R := ℚ) (φ := fun _ : ℕ => ℚ) 0⟩, ?_⟩
    simp [fredholmDet, FiniteRankData.gramMatrix, Matrix.det_unique]
