import OMAStatements.S_mo_136266
import Mathlib

/-! Own proof (D86). Vector spaces are free, hence projective. `K^ℕ` is von Neumann regular with
`g = f⁻¹` pointwise. If `s` split `K^ℕ → K^ℕ / fin`, put `e = s(1̄)`; for the finitely supported
`δ_n`, `δ_n • 1̄ = 0`, so `δ_n • e = 0`, i.e. `e n = 0`. Hence `e = 0` and `1̄ = π(e) = 0`, so the
constant `1` would have finite support on `ℕ`. -/

namespace OMA.D86_136266

open OMA.S_mo_136266

theorem part_reg (K : Type) [Field K] (f : ℕ → K) : ∃ g : ℕ → K, f * g * f = f := by
  refine ⟨fun n => (f n)⁻¹, ?_⟩
  funext n
  simp only [Pi.mul_apply]
  by_cases h : f n = 0
  · rw [h, zero_mul, zero_mul]
  · rw [mul_inv_cancel₀ h, one_mul]

theorem part_split (K : Type) [Field K] :
    ¬ ∃ s : ((ℕ → K) ⧸ finSuppIdeal K) →ₗ[ℕ → K] (ℕ → K),
        (Submodule.mkQ (finSuppIdeal K)).comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  have hs' : ∀ x, Submodule.mkQ (finSuppIdeal K) (s x) = x := fun x => LinearMap.congr_fun hs x
  have he : s (Submodule.mkQ (finSuppIdeal K) (1 : ℕ → K)) = 0 := by
    funext n
    have hχ : (Pi.single n (1 : K) : ℕ → K) ∈ finSuppIdeal K := by
      show (Function.support (Pi.single n (1 : K) : ℕ → K)).Finite
      exact (Set.finite_singleton n).subset Pi.support_single_subset
    have h0 : (Pi.single n (1 : K) : ℕ → K) • Submodule.mkQ (finSuppIdeal K) (1 : ℕ → K) = 0 := by
      rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hχ
    have h1 : (Pi.single n (1 : K) : ℕ → K) • s (Submodule.mkQ (finSuppIdeal K) (1 : ℕ → K)) = 0 := by
      rw [← map_smul, h0, map_zero]
    have h2 := congrFun h1 n
    simpa using h2
  have h3 := hs' (Submodule.mkQ (finSuppIdeal K) (1 : ℕ → K))
  rw [he, map_zero, Submodule.mkQ_apply] at h3
  have h4 : (1 : ℕ → K) ∈ finSuppIdeal K := (Submodule.Quotient.mk_eq_zero _).mp h3.symm
  have h5 : (Function.support (1 : ℕ → K)).Finite := h4
  rw [Function.support_one] at h5
  exact absurd h5 Set.infinite_univ

theorem proof_main :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V], Module.Projective K V) ∧
    (∀ (K : Type) [Field K],
      (∀ f : ℕ → K, ∃ g : ℕ → K, f * g * f = f) ∧
      ¬ ∃ s : ((ℕ → K) ⧸ finSuppIdeal K) →ₗ[ℕ → K] (ℕ → K),
          (Submodule.mkQ (finSuppIdeal K)).comp s = LinearMap.id) := by
  refine ⟨fun K V _ _ _ => inferInstance, fun K _ => ⟨part_reg K, part_split K⟩⟩

end OMA.D86_136266

theorem OMA.solution : type_of% @OMA.S_mo_136266.main := OMA.D86_136266.proof_main
