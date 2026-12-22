import Mathlib

/-!
# Euler characteristic of cyclic quotients

MathOverflow 68857, Euler characteristic of cyclic quotients.
https://mathoverflow.net/q/68857

Question. Let T be a smooth complex projective surface with an action of the finite cyclic group
Z_n, and let S be another complex projective surface, not necessarily smooth, which is birational
to the quotient T / Z_n. The question asks for the relation between the `(sheaf theoretic) Euler
characteristics` of T and S, in particular whether e(T) ≥ n e(S) can be claimed.

`main` states the claim in the direction of the question: for all n ≥ 2, all T, all effective
actions of Z_n on T and all S as above, n e(S) ≤ e(T).

Conventions.
* An irreducible projective surface in ℙ^N over ℂ is given by a homogeneous prime ideal I of the
  polynomial ring in N + 1 variables whose homogeneous coordinate ring has Krull dimension 3 (the
  dimension of the affine cone). Its points are the common zeros of I in ℙ^N.
* It is smooth if at every point the tangent space of the affine cone (the common kernel of the
  differentials of the members of I) has dimension 3.
* Regular maps are given locally by homogeneous polynomials of one common degree without common
  zero. The group acts by regular maps, and the action is assumed effective. This only makes the
  claim weaker, and it excludes trivial actions as counterexamples.
* S is birational to T / Z_n if some nonempty invariant Zariski open U in T has a regular
  map onto a Zariski open subset of S whose fibres are exactly the orbits. Over ℂ this is the same
  as an isomorphism between nonempty Zariski open subsets of T / Z_n and S, because a bijective
  morphism of varieties in characteristic zero is birational.
* n is at least 2. For n = 1 the group is trivial and the claim would only compare birational surfaces.
* e is read as the topological Euler characteristic, that is, the one of the cohomology of the
  constant sheaf. The points carry the classical topology, the quotient topology of ℂ^(N + 1)
  without 0, and e is the alternating sum of the numbers of cells of a finite CW structure
  (Mathlib `Topology.CWComplex`). Every complex projective variety has such a structure, and the
  sum does not depend on it. It equals the alternating sum of the dimensions of the cohomology
  groups with coefficients in the constant sheaf.
* The coherent reading, with the Euler characteristic of the structure sheaf in place of e, is not
  formalised. The example T = S = ℙ^2, with Z_n scaling one coordinate, decides both readings in the
  same way: e(ℙ^2) = 3 and 3 < 3 n, while the structure sheaf has Euler characteristic 1 and 1 < n.

The open-ended part of the question (what can one say in general) is not part of the statement.
-/

open scoped LinearAlgebra.Projectivization
open MvPolynomial

namespace OMA.S_mo_68857

/-- Complex projective space of dimension `N`. -/
abbrev PSp (N : ℕ) : Type := ℙ ℂ (Fin (N + 1) → ℂ)

/-- The classical topology on projective space: the quotient topology. -/
noncomputable instance classicalTopology (N : ℕ) : TopologicalSpace (PSp N) :=
  TopologicalSpace.coinduced
    (Projectivization.mk' ℂ : {v : Fin (N + 1) → ℂ // v ≠ 0} → PSp N) inferInstance

/-- An irreducible projective surface in `ℙ^N`, given by its homogeneous prime ideal. -/
structure ProjSurface (N : ℕ) where
  /-- The homogeneous ideal of the surface. -/
  I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)
  homogeneous : ∀ F ∈ I, ∀ d : ℕ, homogeneousComponent d F ∈ I
  prime : I.IsPrime
  dim : ringKrullDim (MvPolynomial (Fin (N + 1)) ℂ ⧸ I) = 3

namespace ProjSurface

variable {N : ℕ} (X : ProjSurface N)

/-- The set of complex points. -/
def points : Set (PSp N) := {p | ∀ F ∈ X.I, eval p.rep F = 0}

/-- The tangent space at `p` of the affine cone over the surface. -/
noncomputable def coneTangent (p : PSp N) : Submodule ℂ (Fin (N + 1) → ℂ) :=
  ⨅ F ∈ X.I, LinearMap.ker
    (∑ i, eval p.rep (pderiv i F) • (LinearMap.proj i : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ))

/-- Smoothness, by the Jacobian criterion on the affine cone. -/
def Smooth : Prop := ∀ p ∈ X.points, Module.finrank ℂ (X.coneTangent p) = 3

/-- `U` is a Zariski open subset of the surface. -/
def ZariskiOpen (U : Set (PSp N)) : Prop :=
  ∃ A : Set (MvPolynomial (Fin (N + 1)) ℂ), (∀ G ∈ A, ∃ d, G.IsHomogeneous d) ∧
    U = {p | p ∈ X.points ∧ ∃ G ∈ A, eval p.rep G ≠ 0}

end ProjSurface

/-- A map from a subset `U` of `ℙ^N` to `ℙ^M` is regular if near every point it is given by
homogeneous polynomials of the same degree. -/
def IsRegular {N M : ℕ} {U : Set (PSp N)} (f : U → PSp M) : Prop :=
  ∀ p : U, ∃ (d : ℕ) (F : Fin (M + 1) → MvPolynomial (Fin (N + 1)) ℂ),
    (∀ i, (F i).IsHomogeneous d) ∧ (∃ i, eval p.1.rep (F i) ≠ 0) ∧
    ∀ (q : U) (h : (fun i => eval q.1.rep (F i)) ≠ 0), f q = Projectivization.mk ℂ _ h

/-- An action of `Z_n` on the points by regular maps. -/
def IsRegularAction {N n : ℕ} (T : ProjSurface N)
    (ρ : Multiplicative (ZMod n) →* Equiv.Perm T.points) : Prop :=
  ∀ g, IsRegular (fun p : T.points => (ρ g p : PSp N))

/-- `S` is birational to the quotient of `T` by the action `ρ`. -/
def BirationalToQuotient {N M n : ℕ} (T : ProjSurface N)
    (ρ : Multiplicative (ZMod n) →* Equiv.Perm T.points) (S : ProjSurface M) : Prop :=
  ∃ (U : Set (PSp N)) (hU : U ⊆ T.points) (φ : U → PSp M),
    U.Nonempty ∧ T.ZariskiOpen U ∧ (∀ g (p : T.points), p.1 ∈ U → (ρ g p).1 ∈ U) ∧
    IsRegular φ ∧ S.ZariskiOpen (Set.range φ) ∧
    ∀ p q : U, φ p = φ q ↔ ∃ g, ρ g ⟨p.1, hU p.2⟩ = ⟨q.1, hU q.2⟩

/-- `m` is the Euler characteristic of `C`: the alternating sum of the numbers of cells of a
finite CW structure on `C`. -/
def HasEulerChar {X : Type} [TopologicalSpace X] (C : Set X) (m : ℤ) : Prop :=
  ∃ _ : Topology.CWComplex C, Topology.RelCWComplex.Finite C ∧
    m = ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * (Nat.card (Topology.RelCWComplex.cell C k) : ℤ)

theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ (N M : ℕ) (T : ProjSurface N) (S : ProjSurface M)
      (ρ : Multiplicative (ZMod n) →* Equiv.Perm T.points),
      T.Smooth → IsRegularAction T ρ → Function.Injective ρ → BirationalToQuotient T ρ S →
      ∀ eT eS : ℤ, HasEulerChar T.points eT → HasEulerChar S.points eS →
        (n : ℤ) * eS ≤ eT := by
  sorry

end OMA.S_mo_68857
