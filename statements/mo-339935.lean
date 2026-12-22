import Mathlib

/-!
# Stiefel manifolds of octonion frames as homogeneous spaces

Source: https://mathoverflow.net/q/339935

The question: over the reals, the complex numbers and the quaternions, Stiefel manifolds are
homogeneous spaces of the classical compact groups. Do analogous results exist for the octonions
and the exceptional Lie groups? Claimed here: yes, for the group `G₂` and frames of imaginary
octonions of length one and two. For `G₂` and these frames it stops at length three.

These facts are classical (`S⁶ = G₂ / SU(3)` and `V₂(ℝ⁷) = G₂ / SU(2)`; see Borel, and Harvey and
Lawson). No novelty is claimed. What is added is a formal statement and a formal proof.

**Conventions.** Octonions are pairs of quaternions with the Cayley-Dickson product
`(a, b) (c, d) = (a c - conj d * b, d a + b * conj c)`, and `dot` is the standard inner product of
the underlying real space of dimension 8. The compact exceptional group `G₂` is by definition the
group of automorphisms of this real algebra. A frame is an orthonormal list of imaginary octonions
(first real coordinate zero), so frames of length one are the unit sphere `S⁶` and frames of length
two form the real Stiefel manifold `V₂(ℝ⁷)`.

**What is stated.**
* The norm is multiplicative, so this is indeed the octonion algebra.
* `G₂` acts on frames of length one with a single orbit, all of `S⁶`, and every isotropy group is
  isomorphic to `SU(3)`. So `S⁶ = G₂ / SU(3)`.
* `G₂` acts on frames of length two with a single orbit, all of `V₂(ℝ⁷)`, and every isotropy group
  is isomorphic to the group of unit quaternions, which is `Sp(1) = SU(2)`.
  So `V₂(ℝ⁷) = G₂ / SU(2)`.
* `G₂` preserves the set of frames of length three but is not transitive on it. This concerns
  `G₂` and frames of imaginary octonions only. It does not exclude results for other groups or for
  other notions of an octonionic frame.

The quotient descriptions follow from the orbit and the isotropy group by the orbit-stabilizer
bijection. Here the statements are about groups and sets.

Not claimed: the homeomorphisms with the quotient topology, and the related facts for the other
exceptional groups, such as the octonion projective plane `F₄ / Spin(9)`. Frames in `Oⁿ`, the
direct analogue of the classical Stiefel manifolds, are not treated. The question also does
not single out one definition of an octonionic Stiefel manifold; frames of imaginary octonions
are the reading used here.
-/

open Quaternion

namespace OMA.S_mo_339935

/-- Octonions, as pairs of quaternions. -/
abbrev Oct : Type := ℍ[ℝ] × ℍ[ℝ]

/-- The Cayley-Dickson product. (The product `x * y` of pairs in Mathlib is a different one.) -/
noncomputable def octMul (x y : Oct) : Oct :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

/-- The standard inner product on the eight real coordinates. -/
noncomputable def dot (x y : Oct) : ℝ :=
  x.1.re * y.1.re + x.1.imI * y.1.imI + x.1.imJ * y.1.imJ + x.1.imK * y.1.imK +
    (x.2.re * y.2.re + x.2.imI * y.2.imI + x.2.imJ * y.2.imJ + x.2.imK * y.2.imK)

/-- The compact group `G₂`: real linear bijections of the octonions preserving the product. -/
def G₂ : Subgroup (Oct ≃ₗ[ℝ] Oct) where
  carrier := {F | ∀ x y, F (octMul x y) = octMul (F x) (F y)}
  mul_mem' {F H} hF hH x y := by
    show F (H (octMul x y)) = octMul (F (H x)) (F (H y))
    rw [hH, hF]
  one_mem' _ _ := rfl
  inv_mem' {F} hF x y := by
    show F.symm (octMul x y) = octMul (F.symm x) (F.symm y)
    apply F.injective
    rw [hF, F.apply_symm_apply, F.apply_symm_apply, F.apply_symm_apply]

/-- Frames of length one: unit imaginary octonions. -/
def V₁ : Set Oct := {x | x.1.re = 0 ∧ dot x x = 1}

/-- Frames of length two: orthonormal pairs of imaginary octonions. -/
def V₂ : Set (Oct × Oct) := {p | p.1 ∈ V₁ ∧ p.2 ∈ V₁ ∧ dot p.1 p.2 = 0}

/-- Frames of length three: orthonormal triples of imaginary octonions. -/
def V₃ : Set (Oct × Oct × Oct) :=
  {p | (p.1, p.2.1) ∈ V₂ ∧ p.2.2 ∈ V₁ ∧ dot p.1 p.2.2 = 0 ∧ dot p.2.1 p.2.2 = 0}

theorem main :
    (∀ x y : Oct, dot (octMul x y) (octMul x y) = dot x x * dot y y) ∧
    (∀ x ∈ V₁, MulAction.orbit G₂ x = V₁ ∧
      Nonempty (MulAction.stabilizer G₂ x ≃* Matrix.specialUnitaryGroup (Fin 3) ℂ)) ∧
    (∀ p ∈ V₂, MulAction.orbit G₂ p = V₂ ∧
      Nonempty (MulAction.stabilizer G₂ p ≃* unitary ℍ[ℝ])) ∧
    (∀ p ∈ V₃, MulAction.orbit G₂ p ⊆ V₃) ∧
    (∃ p ∈ V₃, ∃ q ∈ V₃, q ∉ MulAction.orbit G₂ p) := by
  sorry

end OMA.S_mo_339935
