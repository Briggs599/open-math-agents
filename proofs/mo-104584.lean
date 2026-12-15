import OMAStatements.S_mo_104584
import Mathlib

/-!
# Proof of mo-104584

Let `A ⊆ F` be one of the subalgebras. If `0 ≠ a ∈ A` were not a unit of `A`, the ideal
`I = (a)` would be proper, but `I • F = F` since every `y ∈ F` equals `a • (a⁻¹ y)`; this
contradicts faithful flatness. So `A` is a field. Being a finitely generated `k`-algebra, it is
module-finite over `k` (Zariski's lemma, `finite_of_finite_type_of_isJacobsonRing`), hence
integral; every `x ∈ F` lies in some `A i`, so `F / k` is algebraic.
-/

namespace OMA.mo_104584_proof

lemma isField_of_ff {k F : Type} [Field k] [Field F] [Algebra k F] (A : Subalgebra k F)
    (hA : Module.FaithfullyFlat A F) : IsField A := by
  refine ⟨⟨0, 1, zero_ne_one⟩, fun x y => mul_comm x y, ?_⟩
  intro a ha
  by_contra hcon
  push_neg at hcon
  have hI : Ideal.span {a} ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨u, hu⟩ := htop
    exact hcon (↑u⁻¹) (by rw [← hu, Units.mul_inv])
  have hne := ((Module.FaithfullyFlat.iff_flat_and_proper_ideal A F).1 hA).2 _ hI
  apply hne
  rw [eq_top_iff]
  intro y _
  have ha' : (a : F) ≠ 0 := fun h => ha (Subtype.ext h)
  have hy : y = a • ((a : F)⁻¹ * y) := by
    rw [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha', one_mul]
  rw [hy]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) Submodule.mem_top

lemma isIntegral_of_mem {k F : Type} [Field k] [Field F] [Algebra k F] (A : Subalgebra k F)
    (hfg : A.FG) (hA : Module.FaithfullyFlat A F) (x : F) (hx : x ∈ A) :
    IsIntegral k x := by
  letI : Field A := (isField_of_ff A hA).toField
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  haveI : Module.Finite k A := finite_of_finite_type_of_isJacobsonRing k A
  have h1 : IsIntegral k (⟨x, hx⟩ : A) := IsIntegral.of_finite k _
  exact h1.map A.val

end OMA.mo_104584_proof

theorem OMA.solution : type_of% @OMA.S_mo_104584.main := by
  intro k F ι _ _ _ A hfg hff hcov
  refine ⟨fun i => OMA.mo_104584_proof.isField_of_ff (A i) (hff i), ?_⟩
  refine ⟨fun x => ?_⟩
  obtain ⟨i, hi⟩ := hcov x
  exact (OMA.mo_104584_proof.isIntegral_of_mem (A i) (hfg i) (hff i) x hi).isAlgebraic
