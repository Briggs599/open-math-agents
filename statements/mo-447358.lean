import Mathlib

/-!
# A C⋆-seminorm that does not vanish on elementary tensors is a norm

Source: https://mathoverflow.net/q/447358

Let `A` and `B` be C⋆-algebras and let `I` be a closed ideal of `A ⊗min B` that contains no nonzero
elementary tensor. Let `N(u) = ‖π(u)‖`, where `π` is the quotient map by `I`. By assumption
`N(a ⊗ b) > 0` for all nonzero `a` and `b`. The source asks why `N` is a norm, and not only a
seminorm, and quotes that `N` then dominates the minimal norm.

## What is proved

Let `π` be a star homomorphism from `A ⊗min B` to a C⋆-algebra such that `π(a ⊗ b) ≠ 0` for all
nonzero `a` and `b`. Then:

1. `‖π(x)‖ = 0` only for `x = 0`, for `x` in the algebraic tensor product;
2. `‖t‖ ≤ ‖π(t)‖` for all `t` in `A ⊗min B`, so `N` dominates the minimal norm;
3. `‖π(t)‖ = 0` only for `t = 0`, for all `t` in `A ⊗min B`, so `N` is a norm;
4. hence, if `π` is not injective, then `π(a ⊗ b) = 0` for some nonzero `a` and `b`.

On `A ⊗min B` the statement that `N` is a norm is equivalent to `I = 0`, that is, to the proposition
whose proof is discussed in the source. The point that is missing there is part 1.

## Conventions

* `A ⊗min B` is the completion of the algebraic tensor product in the least C⋆-norm. It enters
  through this property: a C⋆-algebra `T` with an injective star homomorphism `ι` from the algebraic
  tensor product to `T` with dense range, such that `‖ι x‖ ≤ ‖σ x‖` for every injective star
  homomorphism `σ` from the algebraic tensor product to a C⋆-algebra.
* That a least C⋆-norm exists and equals the spatial norm is Takesaki's theorem. So such a `T`
  exists, and it is the usual minimal tensor product. This theorem is not proved here.
* The closed ideal `I` is the kernel of `π`. Every closed ideal is such a kernel, of the quotient
  map. This is standard and is not formalized here.
* The algebras need not have a unit.

The result is known, and no novelty is claimed.
-/

namespace OMA.S_mo_447358

open scoped TensorProduct

universe u

/-- `ι : A ⊗ B → T` is the completion of the algebraic tensor product of the C⋆-algebras `A` and
`B` in the least C⋆-norm, so `T` is the minimal tensor product. -/
structure IsMinTensor {A B T : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra T] (ι : A ⊗[ℂ] B →⋆ₙₐ[ℂ] T) : Prop where
  /-- The algebraic tensor product is contained in `T`. -/
  injective : Function.Injective ι
  /-- The algebraic tensor product is dense in `T`. -/
  denseRange : DenseRange ι
  /-- The norm of `T` is the least C⋆-norm on the algebraic tensor product. -/
  least : ∀ (D : Type u) [NonUnitalCStarAlgebra D] (σ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D),
    Function.Injective σ → ∀ x, ‖ι x‖ ≤ ‖σ x‖

/-- If a star homomorphism `π` on the minimal tensor product does not vanish on nonzero elementary
tensors, then `‖π t‖` is a norm and dominates the minimal norm. So the kernel of a star homomorphism
that is not injective contains a nonzero elementary tensor. -/
theorem main : ∀ (A B T D : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra T] [NonUnitalCStarAlgebra D] (ι : A ⊗[ℂ] B →⋆ₙₐ[ℂ] T),
    IsMinTensor ι → ∀ π : T →⋆ₙₐ[ℂ] D,
    ((∀ (a : A) (b : B), a ≠ 0 → b ≠ 0 → 0 < ‖π (ι (a ⊗ₜ[ℂ] b))‖) →
      (∀ x : A ⊗[ℂ] B, ‖π (ι x)‖ = 0 → x = 0) ∧
      (∀ t : T, ‖t‖ ≤ ‖π t‖) ∧
      (∀ t : T, ‖π t‖ = 0 → t = 0)) ∧
    (¬ Function.Injective π →
      ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧ π (ι (a ⊗ₜ[ℂ] b)) = 0) := by
  sorry

end OMA.S_mo_447358
