import OMAStatements.S_mo_281435_c2
import Mathlib

/-! In an Artinian commutative ring the Jacobson radical is the nilradical. The sum of the two
extended nilradicals is the kernel of `A ⊗ B → A/nil ⊗ B/nil`. Over a perfect field `A/nil` and
`B/nil` are finite products of finite separable field extensions, hence unramified, so the target
is unramified over `k` and therefore reduced: every nilpotent element lies in the kernel. The other
inclusion holds because images of nilpotent elements are nilpotent. -/

namespace RR2M281435

open scoped TensorProduct

theorem unram_field (k L : Type) [Field k] [PerfectField k] [Field L] [Algebra k L]
    [Module.Finite k L] : Algebra.FormallyUnramified k L := by
  haveI : Algebra.IsAlgebraic k L := Algebra.IsAlgebraic.of_finite k L
  exact Algebra.FormallyUnramified.of_isSeparable k L

theorem unram_quot (k A : Type) [Field k] [PerfectField k] [CommRing A] [Algebra k A]
    [Module.Finite k A] : Algebra.FormallyUnramified k (A ⧸ nilradical A) := by
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  haveI : ∀ m : MaximalSpectrum A, Algebra.FormallyUnramified k (A ⧸ m.asIdeal) := by
    intro m
    haveI : m.asIdeal.IsMaximal := m.isMaximal
    letI : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    exact unram_field k (A ⧸ m.asIdeal)
  haveI : Algebra.FormallyUnramified k (∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) :=
    (Algebra.FormallyUnramified.pi_iff _).mpr this
  exact Algebra.FormallyUnramified.of_equiv
    ((IsArtinianRing.quotNilradicalEquivPi A).restrictScalars k).symm

theorem reduced_tensor (k C D : Type) [Field k] [CommRing C] [CommRing D] [Algebra k C]
    [Algebra k D] [Module.Finite k C] [Module.Finite k D] [Algebra.FormallyUnramified k C]
    [Algebra.FormallyUnramified k D] : IsReduced (C ⊗[k] D) := by
  haveI : Algebra.FormallyUnramified C (C ⊗[k] D) := Algebra.FormallyUnramified.base_change C
  haveI : Algebra.FormallyUnramified k (C ⊗[k] D) :=
    Algebra.FormallyUnramified.comp k C (C ⊗[k] D)
  haveI : Module.Finite k (C ⊗[k] D) := Module.Finite.tensorProduct k C D
  exact Algebra.FormallyUnramified.isReduced_of_field k (C ⊗[k] D)

theorem jac_eq (k A : Type) [Field k] [CommRing A] [Algebra k A] [Module.Finite k A] :
    (⊥ : Ideal A).jacobson = nilradical A := by
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  exact (Ideal.radical_eq_jacobson (⊥ : Ideal A)).symm

theorem ker_mk (k A : Type) [Field k] [CommRing A] [Algebra k A] (I : Ideal A) :
    RingHom.ker (Ideal.Quotient.mkₐ k I) = I := by
  ext x
  exact RingHom.mem_ker.trans Ideal.Quotient.eq_zero_iff_mem

theorem key (k A B : Type) [Field k] [PerfectField k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] :
    nilradical (A ⊗[k] B) =
      (nilradical A).map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) ⊔
      (nilradical B).map (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) := by
  apply le_antisymm
  · intro x hx
    have hnil : IsNilpotent x := mem_nilradical.mp hx
    haveI := unram_quot k A
    haveI := unram_quot k B
    haveI := reduced_tensor k (A ⧸ nilradical A) (B ⧸ nilradical B)
    have hk := Algebra.TensorProduct.map_ker
      (Ideal.Quotient.mkₐ k (nilradical A)) (Ideal.Quotient.mkₐ k (nilradical B))
      (Ideal.Quotient.mkₐ_surjective k _) (Ideal.Quotient.mkₐ_surjective k _)
    rw [ker_mk, ker_mk] at hk
    rw [← hk]
    exact RingHom.mem_ker.mpr (hnil.map (Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ k (nilradical A)) (Ideal.Quotient.mkₐ k (nilradical B)))).eq_zero
  · refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_le_iff_le_comap.mpr ?_)
    · intro a ha
      exact Ideal.mem_comap.mpr (mem_nilradical.mpr ((mem_nilradical.mp ha).map _))
    · intro b hb
      exact Ideal.mem_comap.mpr (mem_nilradical.mpr ((mem_nilradical.mp hb).map _))

end RR2M281435

theorem OMA.solution : type_of% @OMA.S_mo_281435_c2.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _
  haveI : Module.Finite k (TensorProduct k A B) := Module.Finite.tensorProduct k A B
  rw [RR2M281435.jac_eq k A, RR2M281435.jac_eq k B, RR2M281435.jac_eq k (TensorProduct k A B)]
  exact RR2M281435.key k A B
