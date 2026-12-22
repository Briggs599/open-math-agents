import Mathlib

/-!
# No Lefschetz trace formula for point counts over truncated Witt rings

MathOverflow 301959, Lefschetz trace formula over truncated Witt ring.
https://mathoverflow.net/q/301959

Question. Let k be a finite field and W_n(k) its ring of truncated Witt vectors of length n.
For X of finite type and separated over W_n(k), is there a Lefschetz trace formula giving the
number #X(W_n(k)) through traces of the geometric Frobenius on the compactly supported l-adic
etale cohomology of X base changed to W_n of an algebraic closure of k? The asker recalls that
the etale site does not change under a closed immersion defined by a nilpotent ideal.

Answer formalized here: no, for every finite field k of characteristic p, every n at least 2
and every prime l different from p. Write B = Spec W_n(k), with W_n(k) the Mathlib ring
TruncatedWittVector p n k. The main theorem says: there is no function T on schemes over B with
values in the l-adic numbers such that
  (a) T X = T Y whenever X -> Y is a morphism over B that is a surjective closed immersion
      (for schemes of finite type over the Artinian ring W_n(k) these are exactly the closed
      immersions defined by a nilpotent ideal sheaf), X and Y of finite type and separated, and
  (b) T X is the number of sections B -> X over B, that is the number of W_n(k)-points of X,
      for every X of finite type and separated over B.
Any alternating sum of traces of the geometric Frobenius on H^*_c(X base changed to W_n(kbar),
Q_l) satisfies (a), because a nilpotent thickening does not change the etale site, the constant
sheaf Q_l on it, or the Frobenius action (topological invariance of the etale site). This standard
step is not formalized: it is what turns the theorem into the answer to the question.
So the question is answered in the negative for the constant coefficient sheaf Q_l. Not claimed:
with other coefficients a point count does exist (push Q_l forward from the Greenberg realization
of X, a scheme over k whose k-points are X(W_n(k))), and the asker notes that sheaves may change
under thickenings; nothing about the smooth case in the motivation; nothing for n = 1, where
W_1(k) = k and the classical formula holds.
Convention: X(W_n(k)) is counted with Nat.card; for X of finite type over the finite ring
W_n(k) this set is finite.
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_301959

/-- The base scheme Spec W_n(k), with W_n(k) the truncated Witt vectors of length n over k. -/
noncomputable abbrev WittBase (p : ℕ) [Fact p.Prime] (n : ℕ) (k : Type) [CommRing k] : Scheme :=
  Spec (CommRingCat.of (TruncatedWittVector p n k))

/-- A scheme over B that is of finite type and separated over B. -/
def FiniteTypeSeparated {B : Scheme} (X : Over B) : Prop :=
  LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧ IsSeparated X.hom

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k] [CharP k p] (n : ℕ),
    2 ≤ n → ∀ (l : ℕ) [Fact l.Prime], l ≠ p →
    ¬ ∃ T : Over (WittBase p n k) → ℚ_[l],
      (∀ (X Y : Over (WittBase p n k)) (i : X ⟶ Y), FiniteTypeSeparated X →
        FiniteTypeSeparated Y → IsClosedImmersion i.left → Surjective i.left → T X = T Y) ∧
      (∀ X : Over (WittBase p n k), FiniteTypeSeparated X →
        T X = (Nat.card (Over.mk (𝟙 (WittBase p n k)) ⟶ X) : ℚ_[l])) := by
  sorry

end OMA.S_mo_301959
