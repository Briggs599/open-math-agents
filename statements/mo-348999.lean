import Mathlib

/-!
# Preservation of chain condition under strategically closed forcing

MathOverflow 348999, https://mathoverflow.net/q/348999

Question. Suppose `κ` is a regular cardinal and the poset `P` is `α`-strategically closed for
all `α < κ`. Does `P` preserve `κ`-c.c. posets?

`Question κ` below is the asker's positive claim for one cardinal `κ`. The theorem gives the
answer: at `κ = ℵ₁` the claim is true, but it is not true for all regular `κ`, because it fails
at every Mahlo cardinal. (Our counterexamples use a Mahlo cardinal, so no unconditional
failure is claimed, and nothing is claimed about other `κ`.)

Conventions.
* `r ≤ p` means that `r` is the stronger condition.
* The game is the one in the question. Moves are indexed by ordinals. Player I plays stage `0`,
  the players alternate at successor stages, and Player II plays at every limit stage. So
  Player II plays exactly the stages `l + n` with `l = 0` and `n` odd, or `l` limit and `n` even.
  Each move has to lie below all earlier moves (at a successor stage this is `p_{ξ+1} ≤ p_ξ`).
  Player II wins the game of length `α` if she always has a legal move at her stages `ξ < α`.
* `ChainCondition κ Q` says that there is no family of `κ` many pairwise incompatible elements,
  the family being indexed by the ordinals below the initial ordinal of `κ`. (Such a family is
  automatically injective, so this says that every antichain has size less than `κ`.)
* `P` preserves the `κ`-c.c. of `Q` if no condition of `P` forces that `Q` has a family of `κ`
  many pairwise incompatible elements. A `P`-name for such a family is written out through its
  forcing relation: `D ξ r q` is read as: `r` forces that the member with index `ξ` is `q`.
-/

open Set

namespace OMA.S_mo_348999

universe u

/-- The stages at which Player II moves: odd finite stages, limit stages, and the stages
`l + n` with `l` limit and `n` even. -/
def StageII (ξ : Ordinal.{u}) : Prop :=
  ∃ (l : Ordinal.{u}) (n : ℕ), ξ = l + n ∧ ((l = 0 ∧ Odd n) ∨ (Order.IsSuccLimit l ∧ Even n))

/-- `σ` is a winning strategy for Player II in the game of length `α` on `P`: whenever the
moves before one of her stages `ξ < α` are decreasing and she has followed `σ` so far, the
answer given by `σ` is a condition below all previous moves. -/
def WinsII (α : Ordinal.{u}) (P : Type u) [Preorder P]
    (σ : (ξ : Ordinal.{u}) → (Iio ξ → P) → P) : Prop :=
  ∀ p : Ordinal.{u} → P, ∀ ξ < α, StageII ξ →
    (∀ η < ξ, ∀ ζ < η, p η ≤ p ζ) →
    (∀ η < ξ, StageII η → p η = σ η (fun ζ => p ζ)) →
    ∀ η < ξ, σ ξ (fun ζ => p ζ) ≤ p η

/-- `P` is `α`-strategically closed. -/
def StrategicallyClosed (α : Ordinal.{u}) (P : Type u) [Preorder P] : Prop :=
  ∃ σ : (ξ : Ordinal.{u}) → (Iio ξ → P) → P, WinsII α P σ

/-- Two conditions are incompatible if they have no common extension. -/
def Incompatible {Q : Type u} [Preorder Q] (a b : Q) : Prop :=
  ¬ ∃ s : Q, s ≤ a ∧ s ≤ b

/-- The `κ`-chain condition. -/
def ChainCondition (κ : Cardinal.{u}) (Q : Type u) [Preorder Q] : Prop :=
  ¬ ∃ f : Ordinal.{u} → Q, ∀ ξ < κ.ord, ∀ η < κ.ord, ξ ≠ η → Incompatible (f ξ) (f η)

/-- `D` is (the forcing relation of) a `P`-name, below the condition `p`, for a family of `κ`
many pairwise incompatible elements of the ground model poset `Q`. -/
structure ForcesAntichain (κ : Cardinal.{u}) {P Q : Type u} [Preorder P] [Preorder Q]
    (p : P) (D : Ordinal.{u} → P → Q → Prop) : Prop where
  /-- Stronger conditions force more. -/
  mono : ∀ ξ < κ.ord, ∀ r r' q, r' ≤ r → D ξ r q → D ξ r' q
  /-- A condition decides at most one value for the member with index `ξ`. -/
  unique : ∀ ξ < κ.ord, ∀ r q q', D ξ r q → D ξ r q' → q = q'
  /-- Below `p` it is dense to decide the member with index `ξ`. -/
  dense : ∀ ξ < κ.ord, ∀ r ≤ p, ∃ r' ≤ r, ∃ q, D ξ r' q
  /-- Members with different indices are forced to be incompatible. -/
  incompatible : ∀ ξ < κ.ord, ∀ η < κ.ord, ξ ≠ η → ∀ r q q', D ξ r q → D η r q' →
    Incompatible q q'

/-- Forcing with `P` preserves the `κ`-chain condition of `Q`. -/
def Preserves (κ : Cardinal.{u}) (P Q : Type u) [Preorder P] [Preorder Q] : Prop :=
  ¬ ∃ (p : P) (D : Ordinal.{u} → P → Q → Prop), ForcesAntichain κ p D

/-- The claim asked about, at the cardinal `κ`: every poset which is `α`-strategically closed
for all `α < κ` preserves all `κ`-c.c. posets. -/
def Question (κ : Cardinal.{u}) : Prop :=
  ∀ (P : Type u) [PartialOrder P], (∀ α < κ.ord, StrategicallyClosed α P) →
    ∀ (Q : Type u) [PartialOrder Q], ChainCondition κ Q → Preserves κ P Q

/-- `κ` is a Mahlo cardinal: it is inaccessible and every closed unbounded subset of `κ`
contains a regular cardinal. -/
def IsMahlo (κ : Cardinal.{u}) : Prop :=
  κ.IsInaccessible ∧ ∀ C : Set Ordinal.{u}, C ⊆ Iio κ.ord →
    (∀ β < κ.ord, ∃ x ∈ C, β < x) →
    (∀ s ⊆ C, s.Nonempty → sSup s < κ.ord → sSup s ∈ C) →
    ∃ μ : Cardinal.{u}, μ.IsRegular ∧ μ.ord ∈ C

/-- The answer: yes at `ℵ₁`, and no at every Mahlo cardinal. -/
theorem main : Question.{u} (Cardinal.aleph 1) ∧
    ∀ κ : Cardinal.{u}, IsMahlo κ → ¬ Question κ := by
  sorry

end OMA.S_mo_348999
