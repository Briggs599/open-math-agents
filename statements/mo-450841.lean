import Mathlib

/-!
# Ricci-flat metrics on complex tori of dimension at least 3

MathOverflow 450841, Ricci-flat metrics on complex tori of dimension n ≥ 3.
https://mathoverflow.net/q/450841

Question. Let 𝕋^n = ℂ^n / Λ be a complex torus of complex dimension n. For n = 2 every Ricci-flat
metric on the torus is flat, by a theorem of Berger. Are there Ricci-flat metrics on 𝕋^n, n ≥ 3,
that are not flat?

Answer: no, there is no Ricci-flat metric on such a torus that is not flat. `main` says that for
every n ≥ 3, every lattice Λ in ℂ^n and every smooth Riemannian metric on ℂ^n / Λ, if the Ricci
tensor vanishes identically, then the Riemann curvature tensor vanishes identically.

Conventions.
* Λ is a discrete subgroup of ℂ^n which spans ℂ^n over ℝ, that is, a lattice of rank 2 n.
* The metric is an arbitrary smooth Riemannian metric. It is not assumed to be Kähler, Hermitian or
  invariant, so the special cases of Kähler and of Hermitian metrics are covered.
* The torus is a quotient of ℂ^n by translations, so a tensor field on it is the same as a
  Λ-periodic tensor field on ℂ^n. A metric is recorded as such a periodic field `g`, whose value
  `g x u v` is the inner product of the tangent vectors `u`, `v` at the point `x`.
* `D` is the usual derivative on ℂ^n = ℝ^(2 n). For constant vector fields `u`, `v` the Levi-Civita
  connection is `∇_u v = Γ(u, v)`, where `Γ = christoffel` is given by the Koszul formula
  `2 g(Γ(u, v), w) = D_u g(v, w) + D_v g(u, w) - D_w g(u, v)`.
* The curvature is
  `R(u, v) w = D_u Γ(v, w) - D_v Γ(u, w) + Γ(u, Γ(v, w)) - Γ(v, Γ(u, w))`,
  and `Ric(v, w)` is the trace of the linear map `u ↦ R(u, v) w`.
* Flat means that `R` vanishes at every point.

This is a known classical result: a compact Ricci-flat manifold whose first Betti number equals its
dimension is flat, by the Bochner method (Bochner 1946; see also Cheeger-Gromoll 1971). No novelty is
claimed; the contribution is a complete formal proof. The remark on n = 2 in the question is
background and is not part of the statement.
-/

open scoped ContDiff

namespace OMA.S_mo_450841

/-- A smooth Riemannian metric on the torus `E / Λ`, written as a `Λ`-periodic metric on `E`. -/
structure TorusMetric (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Submodule ℤ E) where
  /-- The inner product `g x u v` of the tangent vectors `u` and `v` at the point `x`. -/
  g : E → E →L[ℝ] E →L[ℝ] ℝ
  smooth : ContDiff ℝ ∞ g
  symm : ∀ x u v, g x u v = g x v u
  pos : ∀ x u, u ≠ 0 → 0 < g x u u
  periodic : ∀ l ∈ Λ, ∀ x, g (x + l) = g x

namespace TorusMetric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}

/-- The right hand side of the Koszul formula, divided by two:
`koszul x u v w = (D_u g(v, w) + D_v g(u, w) - D_w g(u, v)) / 2` at the point `x`. -/
noncomputable def koszul (m : TorusMetric E Λ) (x : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (fderiv ℝ m.g x + (fderiv ℝ m.g x).flip) + (-1 / 2 : ℝ) •
    ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (fderiv ℝ m.g x).flip

/-- The Christoffel symbol `Γ(u, v)` at the point `x`: the vector with
`g(Γ(u, v), w) = koszul x u v w` for all `w`. -/
noncomputable def christoffel (m : TorusMetric E Λ) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (m.g x).inverse).comp (m.koszul x)

/-- The curvature at the point `x`, as the linear map
`u ↦ R(u, v) w = D_u Γ(v, w) - D_v Γ(u, w) + Γ(u, Γ(v, w)) - Γ(v, Γ(u, w))`. -/
noncomputable def curvature (m : TorusMetric E Λ) (x v w : E) : E →L[ℝ] E :=
  ((fderiv ℝ m.christoffel x).flip v).flip w - (fderiv ℝ m.christoffel x v).flip w +
    (m.christoffel x).flip (m.christoffel x v w) -
    (m.christoffel x v).comp ((m.christoffel x).flip w)

/-- The Ricci tensor `Ric(v, w)` at the point `x`: the trace of `u ↦ R(u, v) w`. -/
noncomputable def ricci (m : TorusMetric E Λ) (x v w : E) : ℝ :=
  LinearMap.trace ℝ E (m.curvature x v w : E →ₗ[ℝ] E)

end TorusMetric

/-- Every Ricci-flat metric on a complex torus of complex dimension at least 3 is flat. -/
theorem main : ∀ (n : ℕ), 3 ≤ n → ∀ (Λ : Submodule ℤ (Fin n → ℂ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (m : TorusMetric (Fin n → ℂ) Λ),
    (∀ x v w, m.ricci x v w = 0) → ∀ x v w, m.curvature x v w = 0 := by
  sorry

end OMA.S_mo_450841
