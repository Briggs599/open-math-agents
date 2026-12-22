import OMAStatements.S_mo_446437

namespace OMA.D263M446437
open Polynomial

/-! Own proof (lane D263): each quintic factors over `ℚ` as a quadratic times a cubic;
Galois groups of polynomials of degree at most three embed into `Perm` of at most three
roots, which is solvable (sign map with alternating kernel of order 1 or 3). -/

theorem perm_solvable (α : Type) [Fintype α] [DecidableEq α] (h : Fintype.card α ≤ 3) :
    Group.IsSolvable (Equiv.Perm α) := by
  by_cases hn : Nontrivial α
  · have h2 := two_mul_card_alternatingGroup (α := α)
    rw [Fintype.card_perm] at h2
    have h1 : 1 < Fintype.card α := Fintype.one_lt_card_iff_nontrivial.2 hn
    have hA : Group.IsSolvable (alternatingGroup α) := by
      have hc : Fintype.card α = 2 ∨ Fintype.card α = 3 := by omega
      rcases hc with hc | hc
      · rw [hc] at h2
        have h3 : Nat.factorial 2 = 2 := rfl
        have : Fintype.card (alternatingGroup α) = 1 := by omega
        haveI : Subsingleton (alternatingGroup α) :=
          Fintype.card_le_one_iff_subsingleton.1 this.le
        infer_instance
      · rw [hc] at h2
        have h3 : Nat.factorial 3 = 6 := rfl
        have hcA : Fintype.card (alternatingGroup α) = 3 := by omega
        haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        have hp : IsPGroup 3 (alternatingGroup α) :=
          IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card, hcA, pow_one])
        haveI := hp.isNilpotent
        infer_instance
    exact Group.isSolvable_of_ker_le_range (alternatingGroup α).subtype Equiv.Perm.sign
      (by rw [Subgroup.range_subtype]; exact le_rfl)
  · haveI : Subsingleton α := not_nontrivial_iff_subsingleton.1 hn
    haveI : Subsingleton (Equiv.Perm α) :=
      ⟨fun f g => Equiv.ext fun x => Subsingleton.elim _ _⟩
    infer_instance

theorem gal_solvable (p : ℚ[X]) (hp : p.natDegree ≤ 3) : Group.IsSolvable p.Gal := by
  classical
  have hcard : Fintype.card (p.rootSet ℂ) ≤ 3 := by
    have : Fintype.card (p.rootSet ℂ) ≤ p.natDegree := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact ncard_rootSet_le p ℂ
    omega
  haveI := perm_solvable (p.rootSet ℂ) hcard
  haveI : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  exact Group.isSolvable_of_isSolvable_injective (Polynomial.Gal.galActionHom_injective p ℂ)

theorem mainProof :
    Group.IsSolvable (((X ^ 2 + 20) ^ 2 * (X - 5) - (-(640320 ^ 3) - 1728) : ℚ[X]).Gal) ∧
    Group.IsSolvable ((X * (X - 5) ^ 4 - 396 ^ 4 : ℚ[X]).Gal) ∧
    Group.IsSolvable ((X ^ 3 * (X - 5) ^ 2 - (-(300 ^ 3)) : ℚ[X]).Gal) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show ((X ^ 2 + 20) ^ 2 * (X - 5) - (-(640320 ^ 3) - 1728) : ℚ[X]) =
        (X ^ 2 + 1881 * X + 9280874) * (X ^ 3 - 1886 * X ^ 2 - 5733268 * X + 28288005272) by
      ring]
    exact gal_mul_isSolvable (gal_solvable _ (by compute_degree!))
      (gal_solvable _ (by compute_degree!))
  · rw [show (X * (X - 5) ^ 4 - 396 ^ 4 : ℚ[X]) =
        (X ^ 2 - 82 * X + 14641) * (X ^ 3 + 62 * X ^ 2 - 9407 * X - 1679616) by ring]
    exact gal_mul_isSolvable (gal_solvable _ (by compute_degree!))
      (gal_solvable _ (by compute_degree!))
  · rw [show (X ^ 3 * (X - 5) ^ 2 - (-(300 ^ 3)) : ℚ[X]) =
        (X ^ 2 + 15 * X + 900) * (X ^ 3 - 25 * X ^ 2 - 500 * X + 30000) by ring]
    exact gal_mul_isSolvable (gal_solvable _ (by compute_degree!))
      (gal_solvable _ (by compute_degree!))

end OMA.D263M446437

theorem OMA.solution : type_of% @OMA.S_mo_446437.main := OMA.D263M446437.mainProof
