import OMAStatements.S_mo_503658
import Mathlib

/-!
# Proof of mo-503658

Parts 1-2 are `LinearMap.finrank_maxGenEigenspace_eq` and `LinearMap.finrank_genEigenspace_le`.
Semisimplicity: if the eigenspace has full dimension it equals the maximal generalized
eigenspace, so `ker (f - μ)^2 = ker (f - μ)`; conversely the kernels of powers stabilize once two
consecutive ones agree. For the reversed polynomial write `p = (X - μ)^m q` with `q(μ) ≠ 0`;
then `reverse p = (-μ)^m (X - μ⁻¹)^m reverse q` and `reverse q (μ⁻¹) ≠ 0`.
-/

namespace OMA.mo_503658_proof

open Polynomial Module

theorem rev_pow {F : Type*} [Field F] (g : F[X]) : ∀ n : ℕ, (g ^ n).reverse = g.reverse ^ n
  | 0 => by
    rw [pow_zero, pow_zero]
    simpa using reverse_C (1 : F)
  | n + 1 => by rw [pow_succ, reverse_mul_of_domain, rev_pow g n, pow_succ]

theorem rev_mult {F : Type*} [Field F] (p : F[X]) (hp : p ≠ 0) (μ : F) (hμ : μ ≠ 0) :
    p.reverse.rootMultiplicity μ⁻¹ = p.rootMultiplicity μ := by
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp μ
  have hX : (X : F[X]).reverse = 1 := by
    have h := reverse_X_mul (1 : F[X])
    rw [mul_one] at h
    rw [h]
    simpa using reverse_C (1 : F)
  have h1 : (X - C μ : F[X]).reverse = C (-μ) * (X - C μ⁻¹) := by
    have e : (X - C μ : F[X]) = X + C (-μ) := by rw [C_neg, sub_eq_add_neg]
    rw [e, reverse_add_C, hX, natDegree_X, pow_one, mul_sub, ← C_mul, neg_mul,
      mul_inv_cancel₀ hμ]
    simp only [C_neg, C_1]
    ring
  have hrq : ¬ (q.reverse).IsRoot μ⁻¹ := by
    letI : Invertible μ := invertibleOfNonzero hμ
    have key := eval₂_reverse_eq_zero_iff (RingHom.id F) μ q
    rw [invOf_eq_inv] at key
    intro hr
    apply hq
    rw [dvd_iff_isRoot]
    exact key.mp hr
  have hq0 : q.reverse ≠ 0 := by
    intro h0
    rw [reverse_eq_zero] at h0
    exact hq (h0 ▸ dvd_zero _)
  calc p.reverse.rootMultiplicity μ⁻¹
      = ((X - C μ) ^ p.rootMultiplicity μ * q).reverse.rootMultiplicity μ⁻¹ := by
        rw [← hpq]
    _ = (C ((-μ) ^ p.rootMultiplicity μ) *
          ((X - C μ⁻¹) ^ p.rootMultiplicity μ * q.reverse)).rootMultiplicity μ⁻¹ := by
        rw [reverse_mul_of_domain, rev_pow, h1, mul_pow, C_pow, mul_assoc]
    _ = p.rootMultiplicity μ := by
        have hne1 : (X - C μ⁻¹ : F[X]) ^ p.rootMultiplicity μ * q.reverse ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hq0
        have hc : C ((-μ) ^ p.rootMultiplicity μ) ≠ 0 := by
          rw [Ne, C_eq_zero]
          exact pow_ne_zero _ (neg_ne_zero.mpr hμ)
        rw [rootMultiplicity_mul (mul_ne_zero hc hne1), rootMultiplicity_mul hne1,
          rootMultiplicity_C, rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hrq]
        simp

end OMA.mo_503658_proof

open Polynomial Module OMA.mo_503658_proof in
theorem OMA.solution : type_of% @OMA.S_mo_503658.main := by
  intro F _ V _ _ _ f μ
  have hmax := LinearMap.finrank_maxGenEigenspace_eq f μ
  refine ⟨hmax, fun k => LinearMap.finrank_genEigenspace_le f μ k, ?_, ?_⟩
  · have hle1 : f.eigenspace μ ≤ f.genEigenspace μ 2 :=
      (f.genEigenspace μ).monotone (by norm_num)
    have hle2 : f.genEigenspace μ 2 ≤ f.maxGenEigenspace μ :=
      (f.genEigenspace μ).monotone le_top
    constructor
    · intro h
      have heq : f.eigenspace μ = f.maxGenEigenspace μ :=
        Submodule.eq_of_le_of_finrank_eq (hle1.trans hle2) (h.trans hmax.symm)
      exact le_antisymm (hle2.trans heq.symm.le) hle1
    · intro h
      have h' : f.genEigenspace μ ((2 : ℕ) : ℕ∞) = f.genEigenspace μ ((1 : ℕ) : ℕ∞) := by
        simpa using h
      rw [Module.End.genEigenspace_nat, Module.End.genEigenspace_nat] at h'
      have hstab := Module.End.ker_pow_constant (f := f - μ • 1) (k := 1) h'.symm
      have hmaxle : f.maxGenEigenspace μ ≤ f.eigenspace μ := by
        rw [Module.End.maxGenEigenspace_eq]
        have hmono : f.genEigenspace μ ((f.maxGenEigenspaceIndex μ : ℕ) : ℕ∞) ≤
            f.genEigenspace μ ((1 + f.maxGenEigenspaceIndex μ : ℕ) : ℕ∞) :=
          (f.genEigenspace μ).monotone (by exact_mod_cast (by omega))
        have hone : f.genEigenspace μ ((1 + f.maxGenEigenspaceIndex μ : ℕ) : ℕ∞) =
            f.eigenspace μ := by
          rw [Module.End.genEigenspace_nat, ← hstab, Module.End.eigenspace_def, pow_one]
        exact hmono.trans hone.le
      have heq : f.eigenspace μ = f.maxGenEigenspace μ :=
        le_antisymm ((f.genEigenspace μ).monotone le_top) hmaxle
      rw [heq, hmax]
  · intro hμ
    have hcp : f.charpoly ≠ 0 := (LinearMap.charpoly_monic f).ne_zero
    refine ⟨rev_mult _ hcp μ hμ, ?_⟩
    intro M _ _ _ ι hι hfi P₀ P₂ h0 h2
    refine ⟨?_, rootMultiplicity_eq_zero h0, rootMultiplicity_eq_zero h2⟩
    rw [rev_mult _ hcp μ hμ]
    have hrange : LinearMap.range ι ≤ f.eigenspace μ := by
      rintro _ ⟨x, rfl⟩
      rw [Module.End.mem_eigenspace_iff]
      exact hfi x
    calc finrank F M = finrank F (LinearMap.range ι) := (LinearMap.finrank_range_of_inj hι).symm
      _ ≤ finrank F (f.eigenspace μ) := Submodule.finrank_mono hrange
      _ ≤ f.charpoly.rootMultiplicity μ := LinearMap.finrank_eigenspace_le f μ
