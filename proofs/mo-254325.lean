import OMAStatements.S_mo_254325
import Mathlib

namespace OMA.mo_254325_proof

open OMA.S_mo_254325 MvPowerSeries

lemma res_mk {k : Type} [Field k] (a : k) (s : Series k) :
    residue a (Ideal.Quotient.mk (nodeIdeal a) s) = (constantCoeff s).fst := by
  first
    | rfl
    | simp [residue, seriesResidue]

/-- `ε` is not a zero divisor modulo the maximal ideal: if `ε t = 0` then `t` has residue `0`. -/
lemma ann {k : Type} [Field k] (a : k) (s : Series k)
    (hs : Ideal.Quotient.mk (nodeIdeal a) ((C DualNumber.eps : Series k) * s) = 0) :
    (constantCoeff s).fst = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem] at hs
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.mp hs
  -- hh : h * relation a = C eps * s
  have hX : (X 0 * X 1 : Series k) =
      monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) 1 := by
    rw [X_def, X_def, monomial_mul_monomial, mul_one]
  have c11 := congrArg (fun φ : Series k =>
    coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) φ) hh
  simp only [relation, mul_sub, map_sub, hX, coeff_mul_monomial, le_refl, if_true, ite_true,
    tsub_self, coeff_mul_C, coeff_C_mul, mul_one, coeff_zero_eq_constantCoeff_apply] at c11
  -- c11 : constantCoeff h - coeff n11 h * parameter a = eps * coeff n11 s
  have c0 := congrArg (fun φ : Series k => constantCoeff φ) hh
  simp only [relation, map_mul, map_sub, constantCoeff_X, constantCoeff_C, mul_zero,
    zero_sub] at c0
  -- c0 : constantCoeff h * -parameter a = eps * constantCoeff s
  have f11 : (constantCoeff h).fst = 0 := by
    have := congrArg TrivSqZeroExt.fst c11
    simpa [parameter] using this
  have s0 := congrArg TrivSqZeroExt.snd c0
  simp [parameter, f11] at s0
  first
    | exact s0
    | exact s0.symm
    | simpa using s0
    | simpa using s0.symm

lemma coord_rel {k : Type} [Field k] (b : k) :
    coordinate b 0 * coordinate b 1 =
      baseScalar b (TrivSqZeroExt.inl b) * epsilon b := by
  show Ideal.Quotient.mk (nodeIdeal b) (X 0) * Ideal.Quotient.mk (nodeIdeal b) (X 1) =
    Ideal.Quotient.mk (nodeIdeal b) (C (TrivSqZeroExt.inl b)) *
      Ideal.Quotient.mk (nodeIdeal b) (C DualNumber.eps)
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
  have hC : (C (TrivSqZeroExt.inl b) * C DualNumber.eps : Series k) = C (parameter b) := by
    rw [← map_mul]
    congr 1
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [parameter]
    · simp [parameter]
  rw [hC]
  exact Ideal.subset_span rfl

theorem solve : ∀ {k : Type} [Field k] (a₁ a₂ b : k)
    (atFirst : Node b →ₐ[DualNumber k] Node a₁)
    (atSecond : Node b →ₐ[DualNumber k] Node a₂)
    (firstLocal : (residue a₁).comp atFirst.toRingHom = residue b)
    (secondLocal : (residue a₂).comp atSecond.toRingHom = residue b)
    (firstBranch : atFirst (coordinate b 1) ∈ Ideal.span {epsilon a₁})
    (secondBranch : atSecond (coordinate b 0) ∈ Ideal.span {epsilon a₂}),
    Nonempty (Node b ≃ₐ[DualNumber k] Node (0 : k)) := by
  intro k _ a₁ a₂ b f₁ f₂ hl1 _ hb1 _
  suffices hb : b = 0 by
    subst hb
    exact ⟨AlgEquiv.refl⟩
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hb1
  have hbase : ∀ z : DualNumber k, f₁ (baseScalar b z) = baseScalar a₁ z := by
    intro z
    have hc := f₁.commutes z
    first
      | exact hc
      | (rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap,
          MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply] at hc
         exact hc)
  have h1 : f₁ (coordinate b 0) * f₁ (coordinate b 1) =
      f₁ (baseScalar b (TrivSqZeroExt.inl b)) * f₁ (epsilon b) := by
    rw [← map_mul, ← map_mul, coord_rel]
  have eb : epsilon b = baseScalar b DualNumber.eps := rfl
  have ea : epsilon a₁ = baseScalar a₁ DualNumber.eps := rfl
  rw [← hg, eb, hbase, hbase, ea] at h1
  have key : baseScalar a₁ DualNumber.eps *
      (f₁ (coordinate b 0) * g - baseScalar a₁ (TrivSqZeroExt.inl b)) = 0 := by
    linear_combination h1
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective
    (f₁ (coordinate b 0) * g - baseScalar a₁ (TrivSqZeroExt.inl b))
  have hz : Ideal.Quotient.mk (nodeIdeal a₁) ((C DualNumber.eps : Series k) * t) = 0 := by
    rw [map_mul, ht]
    exact key
  have r := ann a₁ t hz
  have hres : residue a₁ (f₁ (coordinate b 0) * g - baseScalar a₁ (TrivSqZeroExt.inl b)) = 0 := by
    rw [← ht, res_mk]
    exact r
  have hF : residue a₁ (f₁ (coordinate b 0)) = 0 := by
    have e := RingHom.congr_fun hl1 (coordinate b 0)
    have e2 : residue a₁ (f₁ (coordinate b 0)) = residue b (coordinate b 0) := e
    rw [e2]
    show residue b (Ideal.Quotient.mk (nodeIdeal b) (X 0)) = 0
    rw [res_mk, constantCoeff_X, TrivSqZeroExt.fst_zero]
  have hB : residue a₁ (baseScalar a₁ (TrivSqZeroExt.inl b)) = b := by
    show residue a₁ (Ideal.Quotient.mk (nodeIdeal a₁) (C (TrivSqZeroExt.inl b))) = b
    rw [res_mk, constantCoeff_C, TrivSqZeroExt.fst_inl]
  rw [map_sub, map_mul, hF, hB, zero_mul, zero_sub, neg_eq_zero] at hres
  exact hres

end OMA.mo_254325_proof

theorem OMA.solution : type_of% @OMA.S_mo_254325.main := by
  exact OMA.mo_254325_proof.solve
