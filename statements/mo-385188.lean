import Mathlib

/-!
# An automorphism of the square of the Easton product that moves the first generic

Source: https://mathoverflow.net/questions/385188

Let `P` be the class product, with Easton support, of the forcings adding one Cohen subset
to every regular cardinal, and let `G × H` be generic for `P × P`. To see that the ground model
`V[G]` of `V[G × H]` is not definable from a parameter, one wants, for a condition `p` of `P × P`
and a name `a`, an automorphism `π` of `P × P` with `π p = p` and `π a = a` such that the first
factor of the image generic `π[G × H]` gives a model different from `V[G]`. The question asks how
such a `π` can be defined.

Conventions.

* The ground model is modelled by a type universe: sets are types in `Type`, and proper classes
  live in `Type 1`. The regular cardinals are those of `Cardinal.{0}` (Mathlib's `IsRegular`
  includes `ℵ₀ ≤ κ`), so there is a proper class of them. The source works over `L`; nothing
  special about `L` is used.
* The Cohen forcing at `κ` consists of the partial functions from a set of size `κ` to `2` whose
  domain has size less than `κ`, ordered by reverse extension.
* A condition of `P` is a choice of a Cohen condition at every regular `κ` whose support is a set
  (it is bounded) and has fewer than `μ` elements below every regular `μ`. The order is
  coordinatewise. `P × P` has the product order.
* A `P × P`-name is a set of pairs (name, condition), given as a well-founded tree with
  branching over sets; an automorphism acts on names by acting on all conditions that occur.

The answer: take `π` that exchanges the two factors at a single coordinate `κ` and changes nothing
else, where `κ` is chosen above everything that occurs in `p` and in `a`. This is stated through an
explicit formula for `π`, so `π` is definable from `κ`.

That `V[π(G)] ≠ V[G]` is expressed by a density statement and not through generic extensions,
which are not formalized. A family `τ` of classes of conditions of `P`, indexed by the
elements `x` of `κ`, names a subset of `κ` in `V[G]`: the set of those `x` for which `G` meets the
class `τ x`. The last clause says that it is dense in `P × P` to decide that this set differs at some
`x` from the Cohen subset of `κ` that the first factor of the image condition `π r` determines.
Hence the Cohen set at `κ` read off from the first factor of `π[G × H]` is not in `V[G]`.

The swap argument is standard for class products, and no novelty is claimed. That such names `τ`
exist for all subsets of `κ` in `V[G]`, and the forcing theorem, are used only in this explanation
and are not formalized.
-/

namespace OMA.S_mo_385188

open Cardinal

/-- The class of regular cardinals. -/
abbrev Reg : Type 1 := {κ : Cardinal.{0} // κ.IsRegular}

/-- Conditions for adding a Cohen subset to `κ`: partial functions of size less than `κ`. The
value `none` means that the function is undefined at that point. -/
structure Cohen (κ : Cardinal.{0}) where
  fn : κ.out → Option Bool
  small : #{x : κ.out | fn x ≠ none} < κ

/-- Reverse extension: `s ≤ t` if the partial function `s` extends `t`. -/
instance (κ : Cardinal.{0}) : LE (Cohen κ) :=
  ⟨fun s t => ∀ x b, t.fn x = some b → s.fn x = some b⟩

/-- The coordinates at which a family of Cohen conditions is not the empty function. -/
def support (F : ∀ κ : Reg, Cohen κ.1) : Set Reg :=
  {κ | ∃ x, (F κ).fn x ≠ none}

/-- The conditions of the class product with Easton support. -/
structure Cond where
  val : ∀ κ : Reg, Cohen κ.1
  bounded : BddAbove (support val)
  easton : ∀ μ : Reg, #↥(support val ∩ Set.Iio μ) < lift.{1} μ.1

/-- The coordinatewise order. -/
instance : LE Cond := ⟨fun p q => ∀ κ, p.val κ ≤ q.val κ⟩

/-- Names for the forcing `P × P`: the node `(J, elt, tag)` is the name
`{(elt j, tag j) | j ∈ J}`. -/
inductive PName : Type 1
  | node (J : Type) (elt : J → PName) (tag : J → Cond × Cond) : PName

/-- The action of a transformation `π` of `P × P` on names, applied hereditarily. -/
def PName.act (π : Cond × Cond → Cond × Cond) : PName → PName
  | .node J elt tag => .node J (fun j => (elt j).act π) (fun j => π (tag j))

theorem main :
    ∀ (p : Cond × Cond) (a : PName),
      ∃ (κ : Reg) (π : Cond × Cond ≃o Cond × Cond),
        -- `π` exchanges the two factors at `κ` and changes no other coordinate
        (∀ q, (π q).1.val κ = q.2.val κ ∧ (π q).2.val κ = q.1.val κ ∧
          ∀ l, l ≠ κ → (π q).1.val l = q.1.val l ∧ (π q).2.val l = q.2.val l) ∧
        -- `π` fixes the condition and the name
        π p = p ∧ a.act π = a ∧
        -- the Cohen set at `κ` in the first factor of the image is not in `V[G]`
        ∀ (τ : κ.1.out → Set Cond) (q : Cond × Cond), ∃ r ≤ q, ∃ x : κ.1.out,
          ((∃ s ∈ τ x, r.1 ≤ s) ∧ ((π r).1.val κ).fn x = some false) ∨
          ((∀ s ∈ τ x, ¬ ∃ t, t ≤ r.1 ∧ t ≤ s) ∧ ((π r).1.val κ).fn x = some true) := by
  sorry

end OMA.S_mo_385188
