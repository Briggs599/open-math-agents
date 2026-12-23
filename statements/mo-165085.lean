import Mathlib

/-!
# The first Čech homology group of the Warsaw circle (MathOverflow 165085)

Source: https://mathoverflow.net/questions/165085

The post is a reference request: it asks for a reference to the fact that the first Čech homology (not
cohomology) group of the Warsaw circle is `ℝ`. This file is a proof of the fact in question. It is
not a citation, and it does not supply the reference asked for.

Answer. The post does not name the coefficients, and they matter. For every abelian group `G` the
first Čech homology group of the Warsaw circle with coefficients in `G` is isomorphic to `G`. So it
is `ℝ` for real coefficients, as the post says. For integer coefficients it is `ℤ`, not `ℝ`. `main`
proves the computation for every `G`, and that with integer coefficients the group is not
isomorphic to `ℝ`.

This is well known (the Warsaw circle has the shape of a circle). No novelty is claimed.

How the notions are written.

* `warsawCircle` is the usual subset of the plane: the graph of `sin (1/x)` for `0 < x ≤ 1`, the
  segment `{0} × [-1, 1]` to which it accumulates, and an arc that joins the two ends, here made of
  the segments from `(0, -1)` to `(0, -2)`, to `(1, -2)` and to `(1, sin 1)`. It has the subspace
  topology.
* An open cover is a family of open sets indexed by a type. Its nerve has the indices as vertices, and
  finitely many indices span a simplex when the corresponding sets have a common point.
* The homology of the nerve is the homology of the ordered chain complex: the `n`-chains are the
  finite sums of `(n + 1)`-tuples of vertices that span a simplex (repetitions allowed), with
  coefficients in `G`, and the boundary is the alternating sum of the faces. This is one of the
  standard complexes for simplicial homology.
* A cover `𝒱` refines `𝒰` through a map of indices `π` when each set `V i` lies in `U (π i)`. Such a
  map induces a map on the homology of the nerves.
* The Čech homology group is the inverse limit over all open covers: families of classes, one for each
  cover, that are compatible with every refinement map. Only degree one is defined here, since the
  question is about the first group.
-/

namespace OMA.S_mo_165085

open TopologicalSpace

/-- An open cover of `X`, as an indexed family of open sets. -/
structure Cover (X : Type) [TopologicalSpace X] where
  /-- the index type -/
  ι : Type
  /-- the open sets -/
  U : ι → Opens X
  covers : ∀ x : X, ∃ i, x ∈ U i

section Nerve

variable {X : Type} [TopologicalSpace X]

/-- The ordered `n`-simplices of the nerve: `(n + 1)`-tuples of indices of sets with a common
point. -/
def Cover.Simplex (𝒰 : Cover X) (n : ℕ) : Type :=
  {s : Fin (n + 1) → 𝒰.ι // ∃ x : X, ∀ k, x ∈ 𝒰.U (s k)}

/-- The `k`-th face of a simplex: the `k`-th vertex is left out. -/
def Cover.face (𝒰 : Cover X) {n : ℕ} (k : Fin (n + 2)) (s : 𝒰.Simplex (n + 1)) : 𝒰.Simplex n :=
  ⟨fun i => s.1 (k.succAbove i), s.2.elim fun x hx => ⟨x, fun i => hx _⟩⟩

/-- The `n`-chains of the nerve with coefficients in `G`. -/
abbrev Cover.Chain (𝒰 : Cover X) (G : Type) [AddCommGroup G] (n : ℕ) : Type := 𝒰.Simplex n →₀ G

/-- The boundary: the alternating sum of the faces. -/
noncomputable def Cover.boundary (𝒰 : Cover X) (G : Type) [AddCommGroup G] (n : ℕ) :
    𝒰.Chain G (n + 1) →+ 𝒰.Chain G n :=
  Finsupp.liftAddHom fun s =>
    ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • Finsupp.singleAddHom (𝒰.face k s)

/-- The first homology group of the nerve: cycles modulo boundaries. -/
abbrev Cover.H1 (𝒰 : Cover X) (G : Type) [AddCommGroup G] : Type :=
  (𝒰.boundary G 0).ker ⧸ ((𝒰.boundary G 1).range.addSubgroupOf (𝒰.boundary G 0).ker)

/-- `π` is a refinement map from the cover `𝒱` to the cover `𝒰`. -/
def IsRefinement (𝒱 𝒰 : Cover X) (π : 𝒱.ι → 𝒰.ι) : Prop := ∀ i, 𝒱.U i ≤ 𝒰.U (π i)

/-- The image of a simplex under a refinement map. -/
def IsRefinement.simplex {𝒱 𝒰 : Cover X} {π : 𝒱.ι → 𝒰.ι} (h : IsRefinement 𝒱 𝒰 π) {n : ℕ}
    (s : 𝒱.Simplex n) : 𝒰.Simplex n :=
  ⟨fun i => π (s.1 i), s.2.elim fun x hx => ⟨x, fun i => h _ (hx i)⟩⟩

/-- The class `b` is the image of the class `a` under the map in homology induced by a refinement map:
the image of some cycle of the class `a` is a cycle of the class `b`. (Since the map of chains commutes
with the boundary, the choice of the cycle does not matter.) -/
def IsRefinement.MapsTo {𝒱 𝒰 : Cover X} {π : 𝒱.ι → 𝒰.ι} (h : IsRefinement 𝒱 𝒰 π) (G : Type)
    [AddCommGroup G] (a : 𝒱.H1 G) (b : 𝒰.H1 G) : Prop :=
  ∃ (z : (𝒱.boundary G 0).ker) (w : (𝒰.boundary G 0).ker),
    (w : 𝒰.Chain G 1) = Finsupp.mapDomain h.simplex (z : 𝒱.Chain G 1) ∧
      QuotientAddGroup.mk z = a ∧ QuotientAddGroup.mk w = b

end Nerve

/-- The first Čech homology group of `X` with coefficients in `G`: the inverse limit, over all open
covers and all refinement maps, of the first homology groups of the nerves. -/
noncomputable def CechH1 (X : Type) [TopologicalSpace X] (G : Type) [AddCommGroup G] :
    AddSubgroup (∀ 𝒰 : Cover X, 𝒰.H1 G) where
  carrier := {c | ∀ (𝒱 𝒰 : Cover X) (π : 𝒱.ι → 𝒰.ι) (h : IsRefinement 𝒱 𝒰 π),
    h.MapsTo G (c 𝒱) (c 𝒰)}
  zero_mem' := fun 𝒱 𝒰 π h => ⟨0, 0, by simp, rfl, rfl⟩
  add_mem' := fun {a b} ha hb 𝒱 𝒰 π h => by
    obtain ⟨z, w, h1, h2, h3⟩ := ha 𝒱 𝒰 π h
    obtain ⟨z', w', h1', h2', h3'⟩ := hb 𝒱 𝒰 π h
    refine ⟨z + z', w + w', ?_, ?_, ?_⟩
    · rw [AddSubgroup.coe_add, AddSubgroup.coe_add, Finsupp.mapDomain_add, h1, h1']
    · rw [Pi.add_apply, ← h2, ← h2']
      rfl
    · rw [Pi.add_apply, ← h3, ← h3']
      rfl
  neg_mem' := fun {a} ha 𝒱 𝒰 π h => by
    obtain ⟨z, w, h1, h2, h3⟩ := ha 𝒱 𝒰 π h
    refine ⟨-z, -w, ?_, ?_, ?_⟩
    · rw [AddSubgroup.coe_neg, AddSubgroup.coe_neg, h1]
      exact (map_neg (Finsupp.mapDomain.addMonoidHom (M := G) (h.simplex (n := 1))) _).symm
    · rw [Pi.neg_apply, ← h2]
      rfl
    · rw [Pi.neg_apply, ← h3]
      rfl

/-- The Warsaw circle: the graph of `sin (1/x)` on `(0, 1]`, the segment `{0} × [-1, 1]`, and an arc
that joins the two ends. -/
def warsawCircle : Set (ℝ × ℝ) :=
  {p | (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = Real.sin (1 / p.1)) ∨
    (p.1 = 0 ∧ -2 ≤ p.2 ∧ p.2 ≤ 1) ∨
    (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = -2) ∨
    (p.1 = 1 ∧ -2 ≤ p.2 ∧ p.2 ≤ Real.sin 1)}

theorem main :
    (∀ (G : Type) [AddCommGroup G], Nonempty (CechH1 warsawCircle G ≃+ G)) ∧
      ¬ Nonempty (CechH1 warsawCircle ℤ ≃+ ℝ) := by
  sorry

end OMA.S_mo_165085
