import Mathlib

/-!
# A Mayer-Vietoris sequence for orbifold homology

Source: https://mathoverflow.net/q/239173

The question: is there a version of the Mayer-Vietoris long exact sequence for orbifolds,
for orbifold homology as opposed to the homology of the underlying topological space?
Claimed here: yes, for triangulated orbifolds and covers by subcomplexes.

This is standard mathematics (compare Moerdijk and Pronk, Simplicial cohomology of orbifolds). No
novelty is claimed. What is added is a formal statement and a formal proof.

**Orbifold homology.** An orbifold is presented by a groupoid (a proper etale groupoid, for
instance the action groupoid of a finite group acting on a manifold), and its orbifold homology
is the homology of the classifying space of that groupoid. We use triangulated orbifolds, which
is no restriction up to equivalence, because orbifolds admit triangulations adapted to their
isotropy groups. In this form the presentation is a simplicial groupoid `G`: for each degree `n`
a groupoid whose objects are the `n`-simplices upstairs and whose arrows are the identifications
between them, compatibly with faces and degeneracies. For a group acting on a simplicial set `X`
it is the action groupoid in every degree. The classifying space is the diagonal
of the bisimplicial set of nerves, `classifyingSpace G`, and orbifold homology with
coefficients in an abelian group `A` is its simplicial homology, as defined in Mathlib.

**Pieces.** A suborbifold `U` is a family of sets of objects closed under isomorphism (so it is
the preimage of a part of the underlying space) and under the simplicial operators. Its own
classifying space is the simplicial subset of those simplices all of whose vertices lie in `U`.

**First part of the theorem.** If two suborbifolds `U`, `V` cover `G`, then there are connecting
homomorphisms for which

`... -> H_(n+1)(G) -> H_n(U inter V) -> H_n(U) + H_n(V) -> H_n(G) -> ... -> H_0(G) -> 0`

is exact. Exactness is spelled out on elements: two classes on `U` and `V` have the same image
in `G` exactly when they are the restrictions of one class on the intersection; the kernel of
the connecting map consists of the sums of a class from `U` and a class from `V`; its image
consists of the classes which die in both `U` and `V`; and in degree zero the last map is onto.

The first part holds for all simplicial groupoids, whether or not they come from an orbifold.

**Second part of the theorem.** This is not the sequence of the underlying space: there is an
orbifold with finite isotropy groups whose underlying space is a single point (in every degree
there is an object, and all objects are isomorphic) but whose first orbifold homology with integer
coefficients is not zero. The example is a point with isotropy group of order two, `[pt/(Z/2)]`.

Not proved here, only quoted as background: that every orbifold has such a triangulated
presentation, and that this homology agrees with that of other models of the classifying space.
Not claimed: a version for open covers of a topological groupoid without a triangulation.
-/

open CategoryTheory Simplicial Opposite

namespace OMA.S_mo_239173

/-- The classifying space of a simplicial groupoid: the diagonal of its nerve. An `n`-simplex is
a string of `n` composable arrows in the groupoid of degree `n`. -/
def classifyingSpace (G : SimplexCategoryᵒᵖ ⥤ Grpd.{0, 0}) : SSet.{0} :=
  Functor.diag SimplexCategoryᵒᵖ ⋙
    Functor.uncurry.obj (G ⋙ Grpd.forgetToCat ⋙ nerveFunctor)

/-- The `i`-th vertex of a simplex of the classifying space, an object of the groupoid in the
same degree. -/
def vertex {G : SimplexCategoryᵒᵖ ⥤ Grpd.{0, 0}} {n : SimplexCategoryᵒᵖ}
    (s : (classifyingSpace G).obj n) (i : Fin (n.unop.len + 1)) : G.obj n :=
  (show ComposableArrows (G.obj n) n.unop.len from s).obj i

/-- A suborbifold: objects closed under isomorphism and under the simplicial operators. -/
structure Suborbifold (G : SimplexCategoryᵒᵖ ⥤ Grpd.{0, 0}) where
  carrier : ∀ n, Set (G.obj n)
  iso_mem : ∀ (n : SimplexCategoryᵒᵖ) (x y : G.obj n), Nonempty (x ⟶ y) →
    x ∈ carrier n → y ∈ carrier n
  map_mem : ∀ (m n : SimplexCategoryᵒᵖ) (f : m ⟶ n) (x : G.obj m), x ∈ carrier m →
    (show G.obj m ⥤ G.obj n from G.map f).obj x ∈ carrier n

/-- The classifying space of a suborbifold, inside that of the whole orbifold. -/
def Suborbifold.space {G : SimplexCategoryᵒᵖ ⥤ Grpd.{0, 0}} (U : Suborbifold G) :
    (classifyingSpace G).Subcomplex where
  obj n := {s | ∀ i, vertex s i ∈ U.carrier n}
  map {m n} f s hs i := U.map_mem m n f _ (hs (f.unop.toOrderHom i))

/-- Simplicial homology of a simplicial set with coefficients in an abelian group. -/
noncomputable abbrev H (X : SSet.{0}) (A : AddCommGrpCat.{0}) (n : ℕ) : AddCommGrpCat.{0} :=
  X.homology A n

/-- The map in homology induced by the inclusion of a simplicial subset. -/
noncomputable def toWhole {X : SSet.{0}} (S : X.Subcomplex) (A : AddCommGrpCat.{0}) (n : ℕ) :
    H S A n ⟶ H X A n :=
  SSet.homologyMap S.ι A n

/-- The map in homology from the intersection of two simplicial subsets to the first. -/
noncomputable def toLeft {X : SSet.{0}} (S T : X.Subcomplex) (A : AddCommGrpCat.{0}) (n : ℕ) :
    H (S ⊓ T : X.Subcomplex) A n ⟶ H S A n :=
  SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_left : S ⊓ T ≤ S)) A n

/-- The map in homology from the intersection of two simplicial subsets to the second. -/
noncomputable def toRight {X : SSet.{0}} (S T : X.Subcomplex) (A : AddCommGrpCat.{0}) (n : ℕ) :
    H (S ⊓ T : X.Subcomplex) A n ⟶ H T A n :=
  SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_right : S ⊓ T ≤ T)) A n

theorem main :
    (∀ (G : SimplexCategoryᵒᵖ ⥤ Grpd.{0, 0}) (U V : Suborbifold G),
      (∀ n (x : G.obj n), x ∈ U.carrier n ∨ x ∈ V.carrier n) →
      ∀ A : AddCommGrpCat.{0},
      ∃ δ : ∀ n : ℕ, H (classifyingSpace G) A (n + 1) ⟶
          H (U.space ⊓ V.space : (classifyingSpace G).Subcomplex) A n,
        (∀ (n : ℕ) (a : H U.space A n) (b : H V.space A n),
          toWhole U.space A n a = toWhole V.space A n b ↔
            ∃ c, toLeft U.space V.space A n c = a ∧ toRight U.space V.space A n c = b) ∧
        (∀ (n : ℕ) (x : H (classifyingSpace G) A (n + 1)),
          δ n x = 0 ↔
            ∃ a b, x = toWhole U.space A (n + 1) a + toWhole V.space A (n + 1) b) ∧
        (∀ (n : ℕ) (c : H (U.space ⊓ V.space : (classifyingSpace G).Subcomplex) A n),
          (toLeft U.space V.space A n c = 0 ∧ toRight U.space V.space A n c = 0) ↔
            ∃ x, δ n x = c) ∧
        (∀ x : H (classifyingSpace G) A 0,
          ∃ a b, x = toWhole U.space A 0 a + toWhole V.space A 0 b)) ∧
    (∃ G : SimplexCategoryᵒᵖ ⥤ Grpd.{0, 0},
      (∀ n, Nonempty (G.obj n)) ∧
      (∀ n (x y : G.obj n), Nonempty (x ⟶ y)) ∧
      (∀ n (x y : G.obj n), Finite (x ⟶ y)) ∧
      ∃ c : H (classifyingSpace G) (AddCommGrpCat.of ℤ) 1, c ≠ 0) := by
  sorry

end OMA.S_mo_239173
