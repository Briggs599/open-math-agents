import OMAStatements.S_mo_281435
import Mathlib

/-! Own disproof. The identity fails over imperfect fields. Let `k = 𝔽₂(t)` and
`A = B = k[x]/(x² - t)`, a purely inseparable quadratic field extension (`t` is not a square
in `𝔽₂(t)` by parity of the degree). As a field, `A` is a Frobenius algebra and has zero
Jacobson radical, so the right-hand side is `⊥`. But `z = x ⊗ 1 + 1 ⊗ x` satisfies
`z² = 2 (t + x ⊗ x) = 0`, so `z` lies in the Jacobson radical of `A ⊗ A`, and `z ≠ 0` since
its coefficient on the basis vector `x ⊗ 1` is `1`. -/

namespace OMA.P_mo_281435
open Polynomial TensorProduct

abbrev K : Type := RatFunc (ZMod 2)

noncomputable def fpoly : K[X] := X ^ 2 - C (RatFunc.X : K)

lemma fpoly_eq : fpoly = X ^ 2 - C (RatFunc.X : K) := rfl

lemma not_sq : ∀ b : K, b ^ 2 ≠ RatFunc.X := by
  intro b hb
  have hX : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hb
    exact hX hb.symm
  have h := congrArg RatFunc.intDegree hb
  rw [pow_two, RatFunc.intDegree_mul hb0 hb0, RatFunc.intDegree_X] at h
  omega

lemma f_irred : Irreducible fpoly := X_pow_sub_C_irreducible_of_prime Nat.prime_two not_sq

lemma f_ne : fpoly ≠ 0 := f_irred.ne_zero

instance factIrred : Fact (Irreducible fpoly) := ⟨f_irred⟩

abbrev A : Type := AdjoinRoot fpoly

noncomputable abbrev pb : PowerBasis K A := AdjoinRoot.powerBasis f_ne

lemma hdim : pb.dim = 2 := by
  show (X ^ 2 - C (RatFunc.X : K)).natDegree = 2
  exact natDegree_X_pow_sub_C

def i0 : Fin pb.dim := ⟨0, by rw [hdim]; norm_num⟩
def i1 : Fin pb.dim := ⟨1, by rw [hdim]; norm_num⟩

lemma i0_ne_i1 : i0 ≠ i1 := by
  intro h
  have := congrArg Fin.val h
  simp [i0, i1] at this

lemma b_i0 : pb.basis i0 = 1 := by
  rw [PowerBasis.coe_basis]
  simp [i0]

lemma b_i1 : pb.basis i1 = AdjoinRoot.root fpoly := by
  rw [PowerBasis.coe_basis]
  simp [i1]

instance finA : Module.Finite K A := pb.finite

lemma frob : OMA.S_mo_281435.HasFrobeniusForm K A := by
  unfold OMA.S_mo_281435.HasFrobeniusForm
  refine ⟨pb.basis.coord i0, fun a ha => ?_⟩
  by_contra h
  have h1 := ha a⁻¹
  rw [mul_inv_cancel₀ h, ← b_i0, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

lemma root_sq : (AdjoinRoot.root fpoly) ^ 2 = algebraMap K A RatFunc.X := by
  have h1 : aeval (AdjoinRoot.root fpoly) (X ^ 2 - C (RatFunc.X : K)) = 0 := by
    rw [AdjoinRoot.aeval_eq, ← fpoly_eq, AdjoinRoot.mk_self]
  rw [map_sub, map_pow, aeval_X, aeval_C] at h1
  exact sub_eq_zero.mp h1

lemma two_zero : (2 : A ⊗[K] A) = 0 := by
  have h : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [← map_ofNat (algebraMap K (A ⊗[K] A)) 2]
  exact (congrArg (algebraMap K (A ⊗[K] A)) h).trans (map_zero _)

noncomputable def z : A ⊗[K] A :=
  AdjoinRoot.root fpoly ⊗ₜ[K] (1 : A) + (1 : A) ⊗ₜ[K] AdjoinRoot.root fpoly

lemma z_sq : z ^ 2 = 0 := by
  have hl : (AdjoinRoot.root fpoly ⊗ₜ[K] (1 : A)) ^ 2 = algebraMap K (A ⊗[K] A) RatFunc.X := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow, root_sq, Algebra.TensorProduct.algebraMap_apply]
  have hr : ((1 : A) ⊗ₜ[K] AdjoinRoot.root fpoly) ^ 2 = algebraMap K (A ⊗[K] A) RatFunc.X := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow, root_sq, Algebra.TensorProduct.algebraMap_apply']
  rw [z, add_sq, hl, hr]
  have : algebraMap K (A ⊗[K] A) RatFunc.X +
      2 * (AdjoinRoot.root fpoly ⊗ₜ[K] (1 : A)) * ((1 : A) ⊗ₜ[K] AdjoinRoot.root fpoly) +
      algebraMap K (A ⊗[K] A) RatFunc.X =
      2 * (algebraMap K (A ⊗[K] A) RatFunc.X +
        (AdjoinRoot.root fpoly ⊗ₜ[K] (1 : A)) * ((1 : A) ⊗ₜ[K] AdjoinRoot.root fpoly)) := by
    ring
  rw [this, two_zero, zero_mul]

lemma z_ne : z ≠ 0 := by
  intro h
  have h1 := congrArg (fun w => (pb.basis.tensorProduct pb.basis).repr w (i1, i0)) h
  simp only [z, map_add, Finsupp.add_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    ← b_i0, ← b_i1, Module.Basis.repr_self, Module.Basis.repr_self] at h1
  simp [Finsupp.single_apply, i0_ne_i1, i0_ne_i1.symm] at h1

end OMA.P_mo_281435

open OMA.P_mo_281435 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281435.main) := by
  intro H
  have hJ := H K A A frob frob
  have hbot : (⊥ : Ideal A).jacobson = ⊥ :=
    Ideal.jacobson_eq_self_of_isMaximal (H := Ideal.bot_isMaximal (K := A))
  rw [hbot, Ideal.map_bot, Ideal.map_bot, bot_sup_eq] at hJ
  have hz : z ∈ (⊥ : Ideal (A ⊗[K] A)).jacobson :=
    Ideal.radical_le_jacobson (Ideal.mem_radical_of_pow_mem (m := 2)
      (Ideal.le_radical (by rw [z_sq]; exact Ideal.zero_mem _)))
  rw [hJ, Ideal.mem_bot] at hz
  exact z_ne hz
