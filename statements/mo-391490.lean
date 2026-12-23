import Mathlib

/-!
# Isogenous elliptic curves over a smooth curve over a finite field

Source: https://mathoverflow.net/q/391490

The question: let `S` be a smooth variety over a finite field, and let `X` and `Y` be isogenous
abelian schemes over `S`. Must `X` and `Y` be either isomorphic or constant as abelian schemes over
`S`?

The answer proved here is no, by the standard example of relative dimension one; no novelty is
claimed. Let `p` be any prime and `F_p` the field with `p` elements. The base is
`S = Spec R` with `R = F_p[j, 1/(j (j - 1728))]`, a smooth affine curve over `F_p` (smooth and a
domain is proved below). Over `R` let `E` be the curve
`Y^2 + (j - 1728) X Y = X^3 - 36 (j - 1728)^3 X - (j - 1728)^5`,
whose discriminant `j^2 (j - 1728)^9` is a unit of `R` and whose j-invariant is `j`, and let `E'`
be its Frobenius twist: the coefficients of `E'` are the `p`-th powers of those of `E`, and its
j-invariant is `j^p`. Then:
* the relative Frobenius `(x, y) ↦ (x^p, y^p)` is an isogeny from `E` to `E'`;
* `E` and `E'` are not isomorphic over `R`, nor over any ring `T` into which `R` embeds;
* neither `E` nor `E'` is constant: after base change along any injective map `R → T`, neither
  one is isomorphic to the base change of a Weierstrass curve over a finite field.

## Model (MODELLED)

Mathlib has no abelian schemes, so the theorem treats abelian schemes of relative dimension one,
given by Weierstrass equations over the affine base:
* an elliptic curve over a ring `T` is a Weierstrass curve over `T` whose discriminant is a unit;
* an isomorphism over `T` is a change of variables over `T` (`WeierstrassCurve.VariableChange`);
* constant means isomorphic, in this sense, to the base change of a Weierstrass curve over a
  finite field; the last clause allows any finite field mapping to `T`;
* an isogeny is described on points (`IsPointIsogeny`): a group homomorphism from the points of
  `E` to the points of `E'` over every field `K` over `R`, natural in `K`, given locally by
  triples of homogeneous polynomials over `R` in projective coordinates, with finite kernel, and
  surjective when `K` is algebraically closed. As `E` and `E'` are smooth over the reduced ring
  `R`, such data come from a morphism of `R`-schemes that is an isogeny on every fibre; this
  standard fact is quoted, not proved. For the relative Frobenius the single triple
  `(X^p : Y^p : Z^p)` works everywhere, and the relative Frobenius is finite locally free of rank
  `p`; this is also standard and not formalized here.

Points over a field `K` are the affine points `(x, y)` together with the point at infinity
(`WeierstrassCurve.Affine.Point`), with projective coordinates `(x : y : 1)` and `(0 : 1 : 0)`.
-/

namespace OMA.S_mo_391490

open Polynomial

/-- The coordinate ring `F_p[j, 1/(j (j - 1728))]` of the base curve. -/
abbrev BaseRing (p : ℕ) : Type :=
  Localization.Away (X * (X - 1728) : (ZMod p)[X])

/-- The coordinate `j` on the base curve. -/
noncomputable def jParam (p : ℕ) : BaseRing p :=
  algebraMap (ZMod p)[X] (BaseRing p) X

/-- The curve `E`: `Y^2 + (j - 1728) X Y = X^3 - 36 (j - 1728)^3 X - (j - 1728)^5`. -/
noncomputable def curve (p : ℕ) : WeierstrassCurve (BaseRing p) :=
  WeierstrassCurve.ofJNe0Or1728 (jParam p)

/-- The Frobenius twist `E'` of `E`: its coefficients are the `p`-th powers of those of `E`. -/
noncomputable def twist (p : ℕ) : WeierstrassCurve (BaseRing p) :=
  ⟨(curve p).a₁ ^ p, (curve p).a₂ ^ p, (curve p).a₃ ^ p, (curve p).a₄ ^ p,
    (curve p).a₆ ^ p⟩

/-- The points of a Weierstrass curve `W` over `R`, over a field `K` over `R`. -/
abbrev Pts {R : Type} [CommRing R] (W : WeierstrassCurve R) (K : Type) [Field K] [Algebra R K] :
    Type :=
  WeierstrassCurve.Affine.Point (WeierstrassCurve.Affine.baseChange W.toAffine K)

/-- Projective coordinates of a point: `(x : y : 1)`, and `(0 : 1 : 0)` at infinity. -/
def ptCoords {K : Type} [Field K] {W : WeierstrassCurve.Affine K} :
    WeierstrassCurve.Affine.Point W → (Fin 3 → K)
  | .zero => ![0, 1, 0]
  | .some x y _ => ![x, y, 1]

/-- A family of maps on points that is an isogeny from `W` to `W'`: group homomorphisms over every
field `K` over `R`, natural in `K`, given locally by triples of homogeneous polynomials over `R` in
projective coordinates, with finite kernels, surjective over algebraically closed fields. -/
def IsPointIsogeny {R : Type} [CommRing R] (W W' : WeierstrassCurve R)
    (φ : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra R K], Pts W K →+ Pts W' K) : Prop :=
  (∀ (K L : Type) [Field K] [DecidableEq K] [Algebra R K] [Field L] [DecidableEq L] [Algebra R L]
      (f : K →ₐ[R] L) (P : Pts W K),
      φ L (WeierstrassCurve.Affine.Point.map f P) =
        WeierstrassCurve.Affine.Point.map f (φ K P)) ∧
  (∃ (n : ℕ) (d : Fin n → ℕ) (G : Fin n → Fin 3 → MvPolynomial (Fin 3) R),
      (∀ i k, (G i k).IsHomogeneous (d i)) ∧
      ∀ (K : Type) [Field K] [DecidableEq K] [Algebra R K] (P : Pts W K),
        (∃ i k, MvPolynomial.aeval (ptCoords P) (G i k) ≠ 0) ∧
        ∀ i, (∃ k, MvPolynomial.aeval (ptCoords P) (G i k) ≠ 0) →
          ∃ c : K, c ≠ 0 ∧
            ∀ k, MvPolynomial.aeval (ptCoords P) (G i k) = c * ptCoords (φ K P) k) ∧
  (∀ (K : Type) [Field K] [DecidableEq K] [Algebra R K], {P : Pts W K | φ K P = 0}.Finite) ∧
  (∀ (K : Type) [Field K] [DecidableEq K] [Algebra R K] [IsAlgClosed K],
      Function.Surjective (φ K))

/-- Isogenous elliptic curves over a smooth curve over a finite field need not be isomorphic or
constant: the curve `E` with j-invariant `j` over `F_p[j, 1/(j (j - 1728))]` and its Frobenius
twist `E'` are isogenous by `(x, y) ↦ (x^p, y^p)`, are not isomorphic, and neither is constant,
also after any base change along an injective ring map. -/
theorem main : ∀ p : ℕ, p.Prime →
    Algebra.Smooth (ZMod p) (BaseRing p) ∧ IsDomain (BaseRing p) ∧
    IsUnit (curve p).Δ ∧ IsUnit (twist p).Δ ∧
    (∃ φ : ∀ (K : Type) [Field K] [DecidableEq K] [Algebra (BaseRing p) K],
        Pts (curve p) K →+ Pts (twist p) K,
      IsPointIsogeny (curve p) (twist p) φ ∧
      ∀ (K : Type) [Field K] [DecidableEq K] [Algebra (BaseRing p) K] (x y : K)
        (h : WeierstrassCurve.Affine.Nonsingular
          (WeierstrassCurve.Affine.baseChange (curve p).toAffine K) x y),
        ∃ h' : WeierstrassCurve.Affine.Nonsingular
            (WeierstrassCurve.Affine.baseChange (twist p).toAffine K) (x ^ p) (y ^ p),
          φ K (WeierstrassCurve.Affine.Point.some x y h) =
            WeierstrassCurve.Affine.Point.some (x ^ p) (y ^ p) h') ∧
    (∀ C : WeierstrassCurve.VariableChange (BaseRing p), C • curve p ≠ twist p) ∧
    (∀ (T : Type) [CommRing T] [Algebra (BaseRing p) T],
      Function.Injective (algebraMap (BaseRing p) T) →
      (∀ C : WeierstrassCurve.VariableChange T,
        C • (curve p).baseChange T ≠ (twist p).baseChange T) ∧
      ∀ (F : Type) [Field F] [Finite F] [Algebra F T] (W₀ : WeierstrassCurve F)
        (C : WeierstrassCurve.VariableChange T),
        C • W₀.baseChange T ≠ (curve p).baseChange T ∧
        C • W₀.baseChange T ≠ (twist p).baseChange T) := by
  sorry

end OMA.S_mo_391490
