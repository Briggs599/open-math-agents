import Mathlib

/-!
# Betti numbers of a closed manifold and of its image under an immersion

MathOverflow 495770, Comparison between the topology of the image of an immersion and of its domain.
https://mathoverflow.net/q/495770

Let M be a closed smooth manifold and let f be a smooth immersion of M into some space R^d. The
question asks whether the homology of M and the homology of the image f(M) can be compared, for
instance whether the Betti numbers of M are always bounded from above, or always bounded from
below, by the Betti numbers of f(M).

The statement below is the affirmative answer to that precise instance. It says that at least one
of the following two uniform comparisons holds.

* For every closed connected smooth manifold M, every smooth immersion f of M into some R^d and
  every degree i, the i-th Betti number of M is at most the i-th Betti number of f(M).
* For every closed connected smooth manifold M, every smooth immersion f of M into some R^d and
  every degree i, the i-th Betti number of f(M) is at most the i-th Betti number of M.

Conventions. The i-th Betti number is the rational dimension of the singular homology group in
degree i with rational coefficients, taken as a cardinal so that an infinite dimensional group is
not given the value zero. The image f(M) carries the subspace topology of R^d. A closed manifold
is a compact Hausdorff manifold without boundary, modelled on a finite dimensional real normed
space. Manifolds are required to be connected, which only makes the two claims weaker. An
immersion is an infinitely differentiable map whose differential is injective at every point. The
general request in the question for other ways to compare the two homologies is open ended and is
not part of this statement.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_495770

/-- The `i`-th Betti number of a topological space: the dimension over the rationals of its
singular homology in degree `i` with rational coefficients, as a cardinal. -/
noncomputable def betti (i : ℕ) (X : Type) [TopologicalSpace X] : Cardinal :=
  Module.rank ℚ
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))

/-- `f` is a smooth immersion of the manifold `M` into the Euclidean space of dimension `d`. -/
def IsSmoothImmersion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {d : ℕ} (f : M → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ f ∧
    ∀ x : M, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f x)

/-- The relation `R` holds between the `i`-th Betti number of `M` and the `i`-th Betti number of
`f(M)`, for every closed connected smooth manifold `M`, every smooth immersion `f` of `M` into a
Euclidean space, and every degree `i`. -/
def ForAllImmersions (R : Cardinal.{0} → Cardinal.{0} → Prop) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (d : ℕ) (f : M → EuclideanSpace ℝ (Fin d)),
    IsSmoothImmersion I f → ∀ i : ℕ, R (betti i M) (betti i (Set.range f))

/-- The Betti numbers of a closed manifold are always at most those of its immersed image, or
they are always at least those of its immersed image. -/
theorem main :
    ForAllImmersions (fun bM bImage => bM ≤ bImage) ∨
      ForAllImmersions (fun bM bImage => bImage ≤ bM) := by
  sorry

end OMA.S_mo_495770
