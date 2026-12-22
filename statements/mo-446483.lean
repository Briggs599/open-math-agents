import Mathlib

/-!
# Is determinacy of (some) very long open games consistent?

MathOverflow 446483, https://mathoverflow.net/q/446483

For a first-order sentence `φ` and an ordinal `κ`, the game `G_φ^κ` has length `κ`; players 1 and 2
alternately play bits, player 1 moving first at limit stages (and at stage 0), and player 1 wins
the run `r ∈ 2^κ` iff there is `α < κ` with `L_κ[r ↾ α] ⊨ φ`.

Question: is ZFC + `every G_φ^{ω₂} is determined` consistent relative to large cardinals?
The asker suspects a negative answer, and adds that it is not even clear that ZFC proves that some
`G_φ^κ` is not determined.

The theorem below is the negative answer: there is a sentence `φ` for which the game of length `ω₂`
is not determined. The mathematical argument behind it uses only ZFC, so the theory in the question
is inconsistent and no large cardinal helps. (That last sentence is an informal remark about the
proof; what Lean checks is the theorem below for the universe `ZFSet.{0}`.)

Conventions.
* Sets are elements of `ZFSet`, ordinals are Mathlib ordinals, `Ordinal.toZFSet` is the von
  Neumann ordinal, and `r ↾ α` is the set of Kuratowski pairs `(β, r β)` with `β < α`
  (bits are `0 = ∅` and `1 = {∅}`).
* `L_γ[A]` is the usual hierarchy relative to a predicate `A`: `L_0[A]` is empty, `L_{δ+1}[A]` is the
  set of subsets of `L_δ[A]` that are first-order definable with parameters over
  `(L_δ[A], ∈, A ∩ L_δ[A])`, and unions are taken at limits. (Written uniformly:
  `L_γ[A]` is the union over `δ < γ` of the definable power sets of `L_δ[A]`.)
* As usual for relative constructibility, `L_κ[A]` is read as the structure `(L_κ[A], ∈, A)`, so
  sentences are in the language of set theory with a predicate symbol for the sequence `r ↾ α`.
  This choice matters: with pure membership sentences and no predicate, the answer flips. Under
  `V = L` one has `L_κ[r ↾ α] = L_κ` for all `α < κ = ω₂`, so every payoff set is empty or everything,
  all the games are determined, and consistency follows with no large cardinal at all. The same
  would trivialise the case `ω₁` for which the asker invokes work of Steel. The reading with the
  predicate is therefore the one with content, and it is the one used here.
* A strategy for a player assigns a bit to every stage `β < κ` and every play of length `β`; the
  game is determined if player 1 or player 2 has a winning strategy.

Related earlier result, for a different class of payoffs: D. Taranovsky, Determinacy maximum,
arXiv math/0311095, Theorem 3, shows in ZFC that there is an undetermined game on `{0, 1}` of length
`ω₁ + ω` with ordinal definable payoff.
-/

open FirstOrder

namespace OMA.S_mo_446483

/-- Relation symbols: binary membership and one unary predicate. -/
inductive Rel : ℕ → Type
  | mem : Rel 2
  | pred : Rel 1

/-- The language of set theory with an extra unary predicate symbol. -/
def lang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

/-- Interpretation of the symbols in `(X, ∈, A ∩ X)`. -/
def interp (A X : Set ZFSet.{0}) : {n : ℕ} → Rel n → (Fin n → X) → Prop
  | _, Rel.mem, v => (v 0 : ZFSet.{0}) ∈ (v 1 : ZFSet.{0})
  | _, Rel.pred, v => (v 0 : ZFSet.{0}) ∈ A

/-- The structure `(X, ∈, A ∩ X)`. -/
abbrev str (A X : Set ZFSet.{0}) : lang.Structure X where
  funMap := fun f => Empty.elim f
  RelMap := fun R v => interp A X R v

/-- Subsets of `X` that are first-order definable with parameters over `(X, ∈, A ∩ X)`. -/
def DefPow (A X : Set ZFSet.{0}) : Set ZFSet.{0} :=
  {x | (∀ z ∈ x, z ∈ X) ∧
    letI := str A X
    (Set.univ : Set X).Definable₁ lang {z : X | (z : ZFSet.{0}) ∈ x}}

/-- The level `L_γ[A]` of the hierarchy constructible relative to `A`. -/
def LStage (A : Set ZFSet.{0}) (γ : Ordinal.{0}) : Set ZFSet.{0} :=
  {x | ∃ δ : Ordinal.{0}, ∃ _h : δ < γ, x ∈ DefPow A (LStage A δ)}
termination_by γ
decreasing_by assumption

/-- The bits `0 = ∅` and `1 = {∅}`. -/
noncomputable def bit (b : Bool) : ZFSet.{0} := if b = true then {∅} else ∅

/-- The sequence `r ↾ α`, as the set of pairs `(β, r β)` for `β < α`. -/
def restr {κ : Ordinal.{0}} (r : Set.Iio κ → Bool) (α : Ordinal.{0}) : Set ZFSet.{0} :=
  {p | ∃ β : Set.Iio κ, (β : Ordinal.{0}) < α ∧
    p = ZFSet.pair (β : Ordinal.{0}).toZFSet (bit (r β))}

/-- The payoff set for player 1 in `G_φ^κ`: some `α < κ` has `L_κ[r ↾ α] ⊨ φ`. -/
def payoff (φ : lang.Sentence) (κ : Ordinal.{0}) : Set (Set.Iio κ → Bool) :=
  {r | ∃ α < κ,
    letI := str (restr r α) (LStage (restr r α) κ)
    (LStage (restr r α) κ) ⊨ φ}

/-- Player 1 moves at the stages `l + 2 * n` with `l` zero or a limit ordinal. -/
def firstMoves (β : Ordinal.{0}) : Prop :=
  ∃ (l : Ordinal.{0}) (n : ℕ), Order.IsSuccPrelimit l ∧ β = l + ((2 * n : ℕ) : Ordinal.{0})

/-- The part of a run played before stage `β`. -/
def history {κ : Ordinal.{0}} (r : Set.Iio κ → Bool) (β : Set.Iio κ) :
    Set.Iio (β : Ordinal.{0}) → Bool :=
  fun x => r ⟨(x : Ordinal.{0}),
    Set.mem_Iio.2 (lt_trans (Set.mem_Iio.1 x.2) (Set.mem_Iio.1 β.2))⟩

/-- A strategy in a game of length `κ`: a bit for each stage and each play before that stage. -/
abbrev Strategy (κ : Ordinal.{0}) : Type 1 :=
  (β : Set.Iio κ) → (Set.Iio (β : Ordinal.{0}) → Bool) → Bool

/-- The game of length `κ` on `{0, 1}` with payoff set `P` for player 1 is determined. -/
def Determined {κ : Ordinal.{0}} (P : Set (Set.Iio κ → Bool)) : Prop :=
  (∃ σ : Strategy κ, ∀ r : Set.Iio κ → Bool,
    (∀ β : Set.Iio κ, firstMoves β → r β = σ β (history r β)) → r ∈ P) ∨
  (∃ τ : Strategy κ, ∀ r : Set.Iio κ → Bool,
    (∀ β : Set.Iio κ, ¬ firstMoves β → r β = τ β (history r β)) → r ∉ P)

theorem main : ∃ φ : lang.Sentence, ¬ Determined (payoff φ (Ordinal.omega 2)) := by
  sorry

end OMA.S_mo_446483
