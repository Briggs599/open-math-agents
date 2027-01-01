import OMAStatements.S_mo_159209_c2
import Mathlib

/-!
For an idempotent `e ∉ {0, 1}` take `X = eR`. It is nontrivial (`0 ≠ e`), and `u = e`,
`f = inclusion` give `f x • u = x e = x`. If `End_R X` acts on `M` compatibly with `R`, then
`e • (1 : End X) = 1` (since `e x = x` on `X`), so `e • m = m` for all `m`. Hence
`p (n ⊗ m) = p (n ⊗ e m) = e p (n ⊗ m)`, so every value of `p` lies in `eR`, which misses `1`
(`e y = 1` forces `e = e e y = e y = 1`). In `ℕ∞`, `e = ⊤` is such an idempotent, and `ℕ∞` has no
zero divisors.
-/

namespace MH1E

open scoped TensorProduct
open OMA.S_mo_159209_c2

theorem part1 (R : Type) [CommSemiring R] (e : R) (hee : e * e = e) (he0 : e ≠ 0)
    (he1 : e ≠ 1) : ExampleOver R (fixedPart e) := by
  refine ⟨?_, ?_, ?_⟩
  · refine nontrivial_of_ne (0 : fixedPart e) ⟨e, hee⟩ ?_
    intro h
    apply he0
    have h' := congrArg Subtype.val h
    exact h'.symm
  · refine ⟨⟨e, hee⟩, (fixedPart e).subtype, ?_⟩
    intro x
    apply Subtype.ext
    rw [Submodule.coe_smul, Submodule.subtype_apply, smul_eq_mul, mul_comm]
    exact x.prop
  · intro N M _ _ _ _ _ _ p hp
    have h1 : e • (1 : Module.End R (fixedPart e)) = 1 := by
      apply LinearMap.ext
      intro x
      rw [LinearMap.smul_apply]
      apply Subtype.ext
      change e * (x : R) = (x : R)
      exact x.prop
    have hact : ∀ m : M, e • m = m := by
      intro m
      calc e • m = e • ((1 : Module.End R (fixedPart e)) • m) := by rw [one_smul]
        _ = (e • (1 : Module.End R (fixedPart e))) • m := (smul_assoc e _ m).symm
        _ = m := by rw [h1, one_smul]
    have himg : ∀ z : N ⊗[R] M, e * p z = p z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul n m =>
        calc e * p (n ⊗ₜ[R] m) = e • p (n ⊗ₜ[R] m) := (smul_eq_mul e _).symm
          _ = p (e • (n ⊗ₜ[R] m)) := (map_smul p e _).symm
          _ = p (n ⊗ₜ[R] (e • m)) := by rw [TensorProduct.tmul_smul]
          _ = p (n ⊗ₜ[R] m) := by rw [hact m]
      | add x y hx hy => rw [map_add, mul_add, hx, hy]
    obtain ⟨z, hz⟩ := hp 1
    have h2 := himg z
    rw [hz, mul_one] at h2
    exact he1 h2

theorem topTop : (⊤ : ℕ∞) * ⊤ = ⊤ := by
  first
  | simp
  | exact ENat.top_mul ENat.top_ne_zero
  | decide
  | rfl

theorem topNe0 : (⊤ : ℕ∞) ≠ 0 := by
  first
  | simp
  | exact ENat.top_ne_zero
  | decide

theorem topNe1 : (⊤ : ℕ∞) ≠ 1 := by
  first
  | simp
  | exact ENat.top_ne_one
  | decide

theorem mainProof :
    (∀ (R : Type) [CommSemiring R] (e : R), e * e = e → e ≠ 0 → e ≠ 1 →
      ExampleOver R (fixedPart e)) ∧
    ExampleOver ℕ∞ (fixedPart (⊤ : ℕ∞)) ∧
    (∀ a b : ℕ∞, a + b = 1 → a * b = 0 → a = 0 ∨ b = 0) := by
  refine ⟨fun R _ e hee he0 he1 => part1 R e hee he0 he1,
    part1 ℕ∞ ⊤ topTop topNe0 topNe1, ?_⟩
  intro a b _ h
  exact mul_eq_zero.mp h

end MH1E

theorem OMA.solution : type_of% @OMA.S_mo_159209_c2.main :=
  MH1E.mainProof
