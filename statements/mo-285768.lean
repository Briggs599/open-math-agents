import Mathlib

/-!
# Surjective images of proper connected group schemes (MathOverflow 285768)

Source: https://mathoverflow.net/questions/285768

The question. `X` is a minimal surface and `D` an effective divisor on `X`. Assume that
`Pic⁰_X` is an abelian variety (in characteristic `p` it may be non-reduced) and that the
restriction map `Pic⁰_X → Pic⁰_D` is surjective. Why is `Pic⁰_D` then an abelian variety too?

What is formalized. Picard schemes do not occur in the statement. It is a general theorem on
group schemes; the answer to the question is this theorem together with two cited standard facts
about `Pic⁰_D` (separated and locally of finite type; smooth because `D` is a curve).

* `A` plays `Pic⁰_X` and `B` plays `Pic⁰_D`: group schemes over the base field `k`, i.e. group
  objects in the category of `k`-schemes, and `f : A ⟶ B` is a homomorphism of group schemes
  that is surjective on underlying points (the restriction map).
* For `A` only properness and connectedness are assumed. No reducedness or smoothness of `A`
  is used, so the non-reduced case of the question is covered.
* For `B` we assume what holds for the identity component of the Picard scheme of a proper
  scheme over a field: it is separated and locally of finite type over `k`. We also assume that
  `B` is smooth over `k`. This holds because `D` is a proper curve: the obstruction group
  `H²(D, O_D)` vanishes, so `Pic_D` is smooth (Bosch, Lütkebohmert, Raynaud 1990, §8.4,
  Theorem 2).

Why smoothness has to be an input. If `A` is non-reduced, then `B = A` and `f = id` satisfy all
the other hypotheses, and `B` is not an abelian variety. So in the non-reduced case that the
asker mentions, smoothness of `Pic⁰_D` can only come from the curve `D`, through
`H²(D, O_D) = 0`, and not from the surjection.

`main` proves the two remaining properties of an abelian variety: `B` is proper over `k`, and
`B` is connected. Together with smoothness this makes `Pic⁰_D` a smooth, proper, connected group
scheme over `k`, that is an abelian variety. Here connected implies geometrically connected,
since `B` has the rational identity point (standard, not formalized). The proof uses only that
`f` is surjective and that `A` is proper and connected; the group structures are part of the
setting of the question. The argument is standard; no novelty is claimed.
-/

namespace OMA.S_mo_285768

open CategoryTheory AlgebraicGeometry

universe u

theorem main :
    ∀ (k : Type u) [Field k] (A B : Over (Spec (CommRingCat.of k)))
      [GrpObj A] [GrpObj B] (f : A ⟶ B) [IsMonHom f],
      IsProper A.hom → ConnectedSpace A.left →
      IsSeparated B.hom → LocallyOfFiniteType B.hom → Smooth B.hom →
      Surjective f.left →
      IsProper B.hom ∧ ConnectedSpace B.left := by
  sorry

end OMA.S_mo_285768
