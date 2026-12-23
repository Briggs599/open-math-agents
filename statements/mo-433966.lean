import Mathlib

/-!
# Projective rational representations of `SL_n(K)` and Weyl modules

Source: https://mathoverflow.net/q/433966

Let `K` be a field of characteristic zero with algebraic closure `L`. The question: is it true that
the irreducible, projective, rational representations `SL_n(K) → GL_m(L)` are just the restrictions
to `SL_n(K)` of the Weyl modules, plus field automorphisms? The source adds: a rational
representation is one given by a rational map of algebraic varieties.

The source does not say over which field the varieties live, and the answer depends on it. Both
readings are treated here. For rational maps over `L` (the first four parts) the answer is yes, and
no field automorphism is needed:

* every irreducible projective rational representation of `SL_n(K)` is, up to a scalar factor
  depending on the group element, isomorphic to the restriction of a Weyl module `S_μ(L^n)`, where
  `μ` has at most `n` rows;
* if it is an honest homomorphism, then no scalar factor is needed;
* conversely, for each `μ` with at most `n` rows the Weyl module `S_μ(L^n)`, restricted to
  `SL_n(K)`, is an irreducible representation whose matrix entries are polynomials, and
  `S_μ(L^n) = 0` if `μ` has more than `n` rows.

For rational maps of varieties over `ℚ`, when `K` is a number field other than `ℚ` (the last part),
the answer is no: there is an irreducible representation of `SL_2(K)` on `L^4`, given by polynomials
in the rational coordinates of the matrix entries, that is not a Weyl module up to scalars, not even
after a twist by any field embedding `K → L`.

## Conventions

* *Projective* means multiplicative up to a scalar: `ρ (g h) = c(g, h) ρ(g) ρ(h)` with a scalar
  `c(g, h) ≠ 0`. This is a homomorphism to `PGL_m(L)` together with a choice of matrices, as in the
  source, where the values lie in `GL_m(L)`.
* *Rational* means that there is a matrix `P` of polynomials over `L` in the `n ^ 2` matrix entries,
  not vanishing on all of `SL_n(K)`, such that `P(g)` is a scalar multiple of `ρ(g)` for each `g`.
  This says that the map to `PGL_m(L)` is a rational map. It covers the case that the entries of
  `ρ` themselves are quotients of polynomials: multiply them by the square of a common denominator.
* *Irreducible* means that the space is not zero and has no invariant subspaces except `0` and
  itself.
* The tensor power of `L^n` with factors indexed by a finite set `ι` is written in coordinates, as
  the space of functions `(ι → Fin n) → L`. A matrix `g` acts by `g ⊗ ⋯ ⊗ g` and a permutation of
  `ι` permutes the factors.
* The *Weyl module* `S_μ(L^n)` of a Young diagram `μ` is the image of the Young symmetrizer
  `∑ sign(q) p q` on the tensor power whose factors are indexed by the cells of `μ`. Here `p` runs
  over the permutations of the cells that preserve each row, and `q` over those that preserve each
  column.

## Field automorphisms

They play no role here because `ρ` is given by a rational map. For homomorphisms of abstract groups
the situation is different: applying a field automorphism of `L` to the entries of an irreducible
representation gives an irreducible representation, which need not be rational. Abstract
homomorphisms are not treated in this file.

In the first four parts, *rational* refers to the algebraic group `SL_n` over `L`. If `K` is a
number field, one can also regard `SL_n(K)` as the group of rational points of an algebraic group
over `ℚ` (restriction of scalars). A map is then rational if it is given by polynomials in the
coordinates of the matrix entries with respect to a basis of `K` over `ℚ` (`IsRationalOverQ`).
Then the twists by the embeddings `K → L` are rational too, and so are tensor products of different
twists of Weyl modules. The last part proves that for `K ≠ ℚ` such a product is irreducible but is
not a Weyl module up to scalars, whatever field embedding `ι : K → L` is used to let `SL_2(K)` act
on it (`IsWeylUpToVia`). Composing `algebraMap K L` with a field automorphism of `L` gives such an
`ι`, so this also excludes Weyl modules plus field automorphisms. So under that reading the answer
is no. The counterexample is given for n = 2; for n >= 3 the same construction works, but this is
not part of the theorem.
If tensor products of differently twisted Weyl modules are admitted as well, the list is complete
under this reading: over `L` the restriction of scalars becomes a product of copies of `SL_n`, one
for each embedding `K → L`, and the irreducible representations of such a product are the tensor
products of irreducible representations of the factors. For abstract homomorphisms of `SL_n(K)`
compare A. Borel and J. Tits, Homomorphismes abstraits de groupes algébriques simples, Ann. of Math.
97 (1973). This is quoted, not proved.

## References

This is classical highest weight theory, and no novelty is claimed: see W. Fulton and J. Harris,
*Representation theory*, Lectures 6 and 15. The diagram `μ` in the first two parts is not unique,
because adding columns of length `n` does not change the restriction to `SL_n(K)` up to isomorphism.
-/

namespace OMA.S_mo_433966

open Matrix

universe u v

section Tensor

variable {n : ℕ} {L : Type v} [Field L]

/-- The action `g ⊗ ⋯ ⊗ g` of a matrix on the tensor power of `L ^ n` indexed by `ι`. -/
noncomputable def tensorAct (ι : Type) [Fintype ι] [DecidableEq ι] (g : Matrix (Fin n) (Fin n) L) :
    ((ι → Fin n) → L) →ₗ[L] ((ι → Fin n) → L) :=
  (Matrix.of fun i j : ι → Fin n => ∏ a, g (i a) (j a)).mulVecLin

/-- A permutation of `ι` permutes the factors of the tensor power. -/
def permAct {ι : Type} (n : ℕ) (L : Type v) [Field L] (σ : Equiv.Perm ι) :
    ((ι → Fin n) → L) →ₗ[L] ((ι → Fin n) → L) :=
  LinearMap.funLeft L L fun i : ι → Fin n => i ∘ σ

end Tensor

/-- The Young symmetrizer of `μ`: the sum of `sign q • p q`, where `p` preserves the rows and `q`
preserves the columns of `μ`. -/
noncomputable def youngSymmetrizer (μ : YoungDiagram) (n : ℕ) (L : Type v) [Field L] :
    ((μ.cells → Fin n) → L) →ₗ[L] ((μ.cells → Fin n) → L) :=
  ∑ p : Equiv.Perm μ.cells, ∑ q : Equiv.Perm μ.cells,
    if (∀ a, (p a).1.1 = a.1.1) ∧ (∀ a, (q a).1.2 = a.1.2) then
      ((Equiv.Perm.sign q : ℤ) : L) • permAct n L (p * q)
    else 0

/-- The Weyl module `S_μ(L ^ n)`. -/
noncomputable def weylModule (μ : YoungDiagram) (n : ℕ) (L : Type v) [Field L] :
    Submodule L ((μ.cells → Fin n) → L) :=
  LinearMap.range (youngSymmetrizer μ n L)

section Representations

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] {n m : ℕ}

/-- The matrix `g`, seen over `L`. -/
def toL (L : Type v) [Field L] [Algebra K L] (g : SpecialLinearGroup (Fin n) K) :
    Matrix (Fin n) (Fin n) L :=
  g.1.map (algebraMap K L)

/-- `ρ` is a projective representation: it is multiplicative up to nonzero scalars. -/
def IsProjectiveRep (ρ : SpecialLinearGroup (Fin n) K → GL (Fin m) L) : Prop :=
  ∀ g h, ∃ c : L, c ≠ 0 ∧ (ρ (g * h)).1 = c • ((ρ g).1 * (ρ h).1)

/-- `ρ` is given, up to scalars, by a rational map: a matrix of polynomials in the entries of `g`,
not identically zero on `SL_n(K)`, has values proportional to `ρ`. -/
def IsRationalMap (ρ : SpecialLinearGroup (Fin n) K → GL (Fin m) L) : Prop :=
  ∃ P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n × Fin n) L),
    (∃ g : SpecialLinearGroup (Fin n) K,
      P.map (MvPolynomial.eval fun e => toL L g e.1 e.2) ≠ 0) ∧
    ∀ g, ∃ t : L, P.map (MvPolynomial.eval fun e => toL L g e.1 e.2) = t • (ρ g).1

/-- The matrix entries of `ρ` are polynomials in the entries of `g`. -/
def IsPolynomialMap (ρ : SpecialLinearGroup (Fin n) K → GL (Fin m) L) : Prop :=
  ∃ P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n × Fin n) L),
    ∀ g, (ρ g).1 = P.map (MvPolynomial.eval fun e => toL L g e.1 e.2)

/-- `ρ` is irreducible: `L ^ m` is not zero and has no nontrivial invariant subspaces. -/
def IsIrreducibleRep (ρ : SpecialLinearGroup (Fin n) K → GL (Fin m) L) : Prop :=
  0 < m ∧ ∀ W : Submodule L (Fin m → L), (∀ g, ∀ w ∈ W, (ρ g).1.mulVec w ∈ W) → W = ⊥ ∨ W = ⊤

/-- `ρ` is isomorphic to the restriction of `S_μ(L ^ n)` to `SL_n(K)`, up to the scalars `χ`. -/
def IsWeylUpTo (ρ : SpecialLinearGroup (Fin n) K → GL (Fin m) L) (μ : YoungDiagram)
    (χ : SpecialLinearGroup (Fin n) K → L) : Prop :=
  ∃ Φ : (Fin m → L) →ₗ[L] ((μ.cells → Fin n) → L), Function.Injective Φ ∧
    LinearMap.range Φ = weylModule μ n L ∧
    ∀ g v, Φ ((ρ g).1.mulVec v) = χ g • tensorAct μ.cells (toL L g) (Φ v)

/-- `ρ` is isomorphic, up to the scalars `χ`, to the restriction of `S_μ(L ^ n)` along the field
embedding `ι`: the matrix `g` acts through `g.map ι`. For `ι = algebraMap K L` this is
`IsWeylUpTo`. -/
def IsWeylUpToVia (ι : K →+* L) (ρ : SpecialLinearGroup (Fin n) K → GL (Fin m) L)
    (μ : YoungDiagram) (χ : SpecialLinearGroup (Fin n) K → L) : Prop :=
  ∃ Φ : (Fin m → L) →ₗ[L] ((μ.cells → Fin n) → L), Function.Injective Φ ∧
    LinearMap.range Φ = weylModule μ n L ∧
    ∀ g v, Φ ((ρ g).1.mulVec v) = χ g • tensorAct μ.cells (g.1.map ι) (Φ v)

/-- `ρ` is given, up to scalars, by a rational map of algebraic varieties over `ℚ`: for some basis
`b` of `K` over `ℚ`, a matrix of polynomials over `L` in the rational coordinates `b.repr (g i j) k`
of the entries of `g`, not identically zero on `SL_n(K)`, has values proportional to `ρ`. -/
def IsRationalOverQ [CharZero K] (ρ : SpecialLinearGroup (Fin n) K → GL (Fin m) L) : Prop :=
  ∃ (r : ℕ) (b : Module.Basis (Fin r) ℚ K)
    (P : Matrix (Fin m) (Fin m) (MvPolynomial ((Fin n × Fin n) × Fin r) L)),
    (∃ g : SpecialLinearGroup (Fin n) K,
      P.map (MvPolynomial.eval fun e => ((b.repr (g.1 e.1.1 e.1.2) e.2 : ℚ) : L)) ≠ 0) ∧
    ∀ g, ∃ t : L,
      P.map (MvPolynomial.eval fun e => ((b.repr (g.1 e.1.1 e.1.2) e.2 : ℚ) : L)) = t • (ρ g).1

end Representations

/-- The irreducible projective rational representations of `SL_n(K)` are the restrictions of the
Weyl modules of the Young diagrams with at most `n` rows, up to scalar factors, and no scalar
factors are needed for homomorphisms. For rationality over `ℚ` and a number field `K ≠ ℚ` this
fails: the last part gives an irreducible representation of `SL_2(K)` that is not a twisted Weyl
module. -/
theorem main : ∀ (K : Type u) [Field K] [CharZero K] (L : Type v) [Field L] [Algebra K L]
    [IsAlgClosure K L] (n : ℕ),
    (∀ (m : ℕ) (ρ : SpecialLinearGroup (Fin n) K → GL (Fin m) L),
      IsProjectiveRep ρ → IsRationalMap ρ → IsIrreducibleRep ρ →
      ∃ (μ : YoungDiagram) (χ : SpecialLinearGroup (Fin n) K → L),
        μ.colLen 0 ≤ n ∧ (∀ g, χ g ≠ 0) ∧ IsWeylUpTo ρ μ χ) ∧
    (∀ (m : ℕ) (ρ : SpecialLinearGroup (Fin n) K →* GL (Fin m) L),
      IsRationalMap ρ → IsIrreducibleRep ρ →
      ∃ μ : YoungDiagram, μ.colLen 0 ≤ n ∧ IsWeylUpTo ρ μ fun _ => 1) ∧
    (∀ μ : YoungDiagram, μ.colLen 0 ≤ n →
      ∃ (m : ℕ) (ρ : SpecialLinearGroup (Fin n) K →* GL (Fin m) L),
        IsPolynomialMap ρ ∧ IsIrreducibleRep ρ ∧ IsWeylUpTo ρ μ fun _ => 1) ∧
    (∀ μ : YoungDiagram, n < μ.colLen 0 → weylModule μ n L = ⊥) ∧
    (1 < Module.finrank ℚ K →
      ∃ ρ : SpecialLinearGroup (Fin 2) K →* GL (Fin 4) L,
        IsRationalOverQ ρ ∧ IsIrreducibleRep ρ ∧
        ∀ (ι : K →+* L) (μ : YoungDiagram) (χ : SpecialLinearGroup (Fin 2) K → L),
          ¬ IsWeylUpToVia ι ρ μ χ) := by
  sorry

end OMA.S_mo_433966
