import Mathlib

/-!
# The induction step in the proof of Merkurjev's theorem on conics (MathOverflow 218459)

Source: https://mathoverflow.net/questions/218459

The question. In the book "The Algebraic and Geometric Theory of Quadratic Forms" by Elman,
Karpenko and Merkurjev, Theorem 46.1 is proved by induction. Let `C` be the conic curve of a non
split quaternion algebra over a field `F`. The group `K₂F(C)` carries a filtration
`M₀ ⊆ M₁ ⊆ M₂ ⊆ ⋯`, and there are the maps

  `∂ : K₂F(C) → ⨁ₓ F(x)*`  (tame symbols)  and  `N : ⨁ₓ F(x)* → F*`  (norms).

The induction hypothesis is the exactness of
`0 → M_{n-1}/M₀ → ⨁_{deg x ≤ 2n-2} F(x)* → F*`. Proposition 46.4 says that `∂` induces an
isomorphism `∂_n` from `M_n/M_{n-1}` to `⨁_{deg x = 2n} F(x)*`. The asker sees why this gives
exactness of `0 → M_n/M₀ → ⨁_{deg x ≤ 2n} F(x)* → F*` at the first term, and asks why the
sequence is exact at the second term as well, and whether K-theory enters or only basic algebra.

The answer. Only basic algebra enters: the step is a diagram chase that uses Weil reciprocity
`N ∘ ∂ = 0` and the surjectivity of `∂_n`. The argument is standard; no novelty is claimed. The
conic, its function field and `K₂` do not occur in the statement. `main` is a theorem on arbitrary
abelian groups with the same maps and filtration, of which the situation in the book is a special
case.

* `P` is any set of points with a degree function `deg` that takes even values. For the conic,
  `P` is the set of closed points. Their degrees are even since the quaternion algebra is not
  split.
* `A x` is any family of abelian groups, written additively, in place of `F(x)*`. The direct sum
  `⨁ₓ A x` is the group `Π₀ x, A x` of finitely supported families, and the partial sum over the
  points with `deg x ≤ 2n` is its subgroup `sumLE deg A n`.
* `K` is any abelian group in place of `K₂F(C)`, with any increasing sequence of subgroups `M n`,
  and `B` is any abelian group in place of `F*`.
* `bd : K → ⨁ₓ A x` and `N : ⨁ₓ A x → B` are homomorphisms in place of `∂` and of the norm map.

The hypotheses are those facts that are needed for the maps in the question to make sense,
namely that `bd` kills `M 0` and maps `M n` to `sumLE deg A n`, and that the composite `N ∘ bd`
is zero (Weil reciprocity). Proposition 46.4 and the induction hypothesis appear as explicit
assumptions in the individual parts, exactly where they are used.

The parts of `main`, with the step written from `n` to `n + 1`:

1. (the question) If `∂_{n+1}` is surjective and the sequence of level `n` is exact at its second
   term, then the sequence of level `n + 1` is exact at its second term.
2. If `∂_{n+1}` is injective and the sequence of level `n` is exact at its first term, then the
   sequence of level `n + 1` is exact at its first term.
3. Hence, if all points have positive degree and `∂_{n+1}` is an isomorphism for every `n`, then
   the sequence of level `n` is exact at both terms for every `n`.
4. If in addition the subgroups `M n` exhaust `K`, then the whole sequence
   `0 → K/M 0 → ⨁ₓ A x → B` is exact at both terms.

Not claimed: Proposition 46.4, Weil reciprocity and the other facts about the conic itself are
taken from the book as hypotheses, as in the question, and are not proved here.
-/

namespace OMA.S_mo_218459

universe u

variable {P : Type u} (deg : P → ℕ) (A : P → Type u) [∀ x, AddCommGroup (A x)]
variable {K : Type u} [AddCommGroup K] {B : Type u} [AddCommGroup B]

/-- The partial direct sum over the points of degree at most `2n`, as a subgroup of the direct
sum over all points: the finitely supported families that vanish at all points of larger
degree. -/
def sumLE (n : ℕ) : AddSubgroup (Π₀ x, A x) where
  carrier := {y | ∀ x, 2 * n < deg x → y x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb x hx
    rw [DFinsupp.add_apply, ha x hx, hb x hx, add_zero]
  neg_mem' := by
    intro a ha x hx
    rw [DFinsupp.neg_apply, ha x hx, neg_zero]

/-- The projection of the direct sum over all points to the direct sum over the points of degree
exactly `2n`. -/
def topPart (n : ℕ) : (Π₀ x, A x) →+ Π₀ x : {x // deg x = 2 * n}, A x :=
  DFinsupp.subtypeDomainAddMonoidHom A (fun x => deg x = 2 * n)

variable {deg A}
variable (M : ℕ → AddSubgroup K) (bd : K →+ Π₀ x, A x)

/-- The restriction of `bd` to a homomorphism from `M n` to the partial direct sum. -/
def bdLE (hM : ∀ n, ∀ a ∈ M n, bd a ∈ sumLE deg A n) (n : ℕ) : M n →+ sumLE deg A n :=
  (bd.comp (M n).subtype).codRestrict (sumLE deg A n) (fun a => hM n a.1 a.2)

/-- The map `M n / M 0 → ⨁_{deg x ≤ 2n} A x` induced by `bd`. -/
def levelMap (h0 : ∀ a ∈ M 0, bd a = 0) (hM : ∀ n, ∀ a ∈ M n, bd a ∈ sumLE deg A n) (n : ℕ) :
    (M n ⧸ (M 0).addSubgroupOf (M n)) →+ sumLE deg A n :=
  QuotientAddGroup.lift ((M 0).addSubgroupOf (M n)) (bdLE M bd hM n)
    (fun a ha => AddMonoidHom.mem_ker.2
      (Subtype.ext (h0 a.1 (AddSubgroup.mem_addSubgroupOf.1 ha))))

/-- The map `∂_{n+1} : M (n+1) / M n → ⨁_{deg x = 2(n+1)} A x` induced by `bd`. -/
def gradedMap (hM : ∀ n, ∀ a ∈ M n, bd a ∈ sumLE deg A n) (n : ℕ) :
    (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) →+
      Π₀ x : {x // deg x = 2 * (n + 1)}, A x :=
  QuotientAddGroup.lift ((M n).addSubgroupOf (M (n + 1)))
    ((topPart deg A (n + 1)).comp (bd.comp (M (n + 1)).subtype))
    (fun a ha => AddMonoidHom.mem_ker.2 (DFinsupp.ext (fun x =>
      hM n a.1 (AddSubgroup.mem_addSubgroupOf.1 ha) x.1 (by have := x.2; omega))))

/-- The map `K / M 0 → ⨁ₓ A x` induced by `bd` on the whole group. -/
def fullMap (h0 : ∀ a ∈ M 0, bd a = 0) : (K ⧸ M 0) →+ Π₀ x, A x :=
  QuotientAddGroup.lift (M 0) bd (fun a ha => AddMonoidHom.mem_ker.2 (h0 a ha))

/-- The restriction of `N` to the partial direct sum over the points of degree at most `2n`. -/
def normLE (N : (Π₀ x, A x) →+ B) (n : ℕ) : sumLE deg A n →+ B :=
  N.comp (sumLE deg A n).subtype

/-- The induction step in the proof of Merkurjev's theorem, at both terms, and its consequence for
all levels and for the full sequence. -/
theorem main :
    ∀ {P : Type u} {deg : P → ℕ} {A : P → Type u} [∀ x, AddCommGroup (A x)]
      {K : Type u} [AddCommGroup K] {B : Type u} [AddCommGroup B]
      (M : ℕ → AddSubgroup K) (bd : K →+ Π₀ x, A x) (N : (Π₀ x, A x) →+ B)
      (_ : ∀ x, Even (deg x)) (_ : Monotone M)
      (h0 : ∀ a ∈ M 0, bd a = 0) (hM : ∀ n, ∀ a ∈ M n, bd a ∈ sumLE deg A n)
      (_ : ∀ a, N (bd a) = 0),
      -- 1. exactness at the second term passes from level `n` to level `n + 1`
      (∀ n, Function.Surjective (gradedMap M bd hM n) →
        Function.Exact (levelMap M bd h0 hM n) (normLE (deg := deg) N n) →
        Function.Exact (levelMap M bd h0 hM (n + 1)) (normLE (deg := deg) N (n + 1))) ∧
      -- 2. exactness at the first term passes from level `n` to level `n + 1`
      (∀ n, Function.Injective (gradedMap M bd hM n) →
        Function.Injective (levelMap M bd h0 hM n) →
        Function.Injective (levelMap M bd h0 hM (n + 1))) ∧
      -- 3. the whole induction
      ((∀ x, 0 < deg x) → (∀ n, Function.Bijective (gradedMap M bd hM n)) →
        (∀ n, Function.Injective (levelMap M bd h0 hM n) ∧
          Function.Exact (levelMap M bd h0 hM n) (normLE (deg := deg) N n)) ∧
        -- 4. the full sequence, when the filtration exhausts `K`
        ((∀ a, ∃ n, a ∈ M n) →
          Function.Injective (fullMap M bd h0) ∧ Function.Exact (fullMap M bd h0) N)) := by
  sorry

end OMA.S_mo_218459
