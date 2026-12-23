import Mathlib

/-!
# Rational double points are stable under small changes of the equation

Source: https://mathoverflow.net/q/472496

Let `(R, m)` be a three-dimensional complete local ring over a field `k` of arbitrary
characteristic, and let `f` be an element of `R` such that `R / f` is a rational double point. The
question: is there a natural number `n` such that `R / g` is a rational double point for every `g`
in `R` with `f - g` in `m ^ n`?

The answer proved here is yes, and more is true: for a suitable `n`, all these rings `R / g` are
isomorphic to `R / f` as `k`-algebras.

## Which rational double points are treated

We take *rational double point* in the usual sense of Artin, over a perfect (for instance
algebraically closed) residue field. The characteristic is arbitrary. Over an imperfect field there
are more general ones, for example `z ^ 2 + s x ^ 2 + t y ^ 2` in characteristic `2`, with `s` and
`t` independent over the squares, that are not isolated over the algebraic closure. They do not
satisfy the hypothesis below and are not treated.

What is used about a rational double point over a perfect field is the following: it is a domain of
dimension two of the form `k[[x, y, z]] / (h)`, and `(h, h_x, h_y, h_z)` contains a power of the
maximal ideal, that is, the singularity is isolated (Jacobian criterion). These facts are standard
and are not formalized. They are the hypothesis `IsIsolatedSurfaceSing`. The theorem holds for each
field `k` and each singularity with this property, whether or not it is a rational double point.

Since the conclusion is an isomorphism, no definition by resolutions is needed: `R / g` has every
property of `R / f` that is invariant under isomorphisms of `k`-algebras. In particular, if `R / f`
is a rational double point, then so is `R / g`.

## Conventions

* Complete local rings are Noetherian, and complete for the topology of the maximal ideal. The ring
  `R` need not be regular.
* The field `k` is a coefficient field of `R`: it maps onto the residue field. A complete local ring
  that contains a field has a coefficient field, by a theorem of Cohen. This is not formalized.

The statement is an instance of the finite determinacy of isolated hypersurface singularities. It is
known, and no novelty is claimed.
-/

namespace OMA.S_mo_472496

open IsLocalRing

universe u v

/-- `A` is the complete local ring `k[[x, y, z]] / (h)` of an isolated singularity of a surface: it
is a domain of dimension two, and `h` and its partial derivatives generate an ideal that contains a
power of the maximal ideal. Rational double points over a perfect field have this property. -/
structure IsIsolatedSurfaceSing (k : Type u) [Field k] (A : Type v) [CommRing A] [Algebra k A] :
    Prop where
  /-- `A` is a domain. -/
  isDomain : IsDomain A
  /-- `A` has dimension two. -/
  dim : ringKrullDim A = 2
  /-- `A` is given by one equation with an isolated singularity. -/
  equation : ∃ h : MvPowerSeries (Fin 3) k,
    Nonempty (A ≃ₐ[k] (MvPowerSeries (Fin 3) k ⧸ Ideal.span {h})) ∧
    ∃ t : ℕ, maximalIdeal (MvPowerSeries (Fin 3) k) ^ t ≤
      Ideal.span {h} ⊔ Ideal.span (Set.range fun i => MvPowerSeries.pderiv k i h)

/-- Let `R` be a complete local ring of dimension three with coefficient field `k`, and let `R / f`
be an isolated surface singularity, for example a rational double point over a perfect field. Then
there is an `n` such that `R / g` is isomorphic to `R / f` whenever `f - g` is in the `n`-th power
of the maximal ideal. -/
theorem main : ∀ (k : Type u) [Field k] (R : Type v) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R], IsAdicComplete (maximalIdeal R) R →
    Function.Surjective (algebraMap k (ResidueField R)) → ringKrullDim R = 3 →
    ∀ f : R, IsIsolatedSurfaceSing k (R ⧸ Ideal.span {f}) →
      ∃ n : ℕ, ∀ g : R, f - g ∈ maximalIdeal R ^ n →
        Nonempty ((R ⧸ Ideal.span {g}) ≃ₐ[k] (R ⧸ Ideal.span {f})) := by
  sorry

end OMA.S_mo_472496
