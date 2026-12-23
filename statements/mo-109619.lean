import Mathlib

/-!
# Kernels, cokernels and semi-abelianness for Fontaine's triples

Source: https://mathoverflow.net/q/109619

Let `k` be a finite field of characteristic `p` and `A = W(k)` its ring of Witt vectors. Fontaine
(Astérisque 47-48) shows that the category of finite dimensional smooth formal `p`-groups over `A`
is anti-equivalent to the category of triples `(L, M, r)`, where `L` is a free `A`-module of finite
rank, `M` is a profinite `A[F]`-module such that `F` is injective on `M` and `p M ⊆ F M`, and
`r : L → M` is an `A`-linear map which induces an isomorphism `L / p L → M / F M`. The connected
groups correspond to the triples on which `F` is topologically nilpotent. The question asks whether
this description determines the categorical properties of these categories: do they have kernels and
cokernels, are they semi-abelian, and so on.

The answer proved here:

* The category of all triples is additive and has all kernels and all cokernels (it is
  *preabelian*), but it is **not** semi-abelian. In fact there is a morphism `f` between
  connected triples for which the canonical morphism from the coimage to the image, formed in the
  category of all triples, is not a monomorphism.
* The full subcategory of connected triples is preabelian as well, semi-abelian in the sense of
  Raikov, and not abelian. Here the coimage, the image and the comparison morphism are formed
  inside the subcategory of connected triples.

All three notions (preabelian, semi-abelian, abelian) are self-dual, and the anti-equivalence
exchanges kernels and cokernels. So wherever Fontaine's theorem applies, the same answers hold for
the categories of formal groups themselves.

## Conventions

* `A[F]` is the twisted polynomial ring, `F a = σ(a) F` with `σ` the Frobenius of `W(k)`. An
  `A[F]`-module is an `A`-module `M` with an additive map `F` such that `F (a m) = σ(a) F m`.
* Profinite means: a compact Hausdorff topological group whose open `F`-stable `A`-submodules form
  a basis of neighbourhoods of `0`, with `F` continuous. Because `k` is finite, this is the same as
  an inverse limit of `A[F]`-modules of finite length.
* A morphism of triples is a pair of `A`-linear maps `L → L'`, `M → M'`, the second one continuous
  and compatible with `F`, which commutes with the maps `r`.
* *Semi-abelian* is meant in the usual sense for additive categories (Raikov, Palamodov): the
  category is preabelian and for each morphism `f` the canonical morphism `coim f ⟶ im f` is both a
  monomorphism and an epimorphism. In the other common sense (Janelidze, Márki, Tholen) an additive
  category is semi-abelian only if it is abelian, so for that reading the answer is negative for
  both categories.

## Not claimed

Fontaine's anti-equivalence is quoted, not proved. The question also mentions Fontaine's similar
results over the ring of integers of a finite extension of `ℚ_p` with ramification index less than
`p - 1`, and its wording covers those categories as well. It does not describe the triples used
there. That variant is not treated here, and nothing in this file answers the question for it.
Kernels and cokernels in this setting are treated by Demchenko and Gurevich, *Kernels in the
category of formal group laws* (Canad. J. Math. 2016) and *Cokernels in the category of formal
group laws* (Appl. Categ. Structures 2022); the second paper also studies semi-abelianity. We have
seen only the abstract of the second paper, so parts of the present theorem may be contained in it,
and no novelty is claimed.
-/

namespace OMA.S_mo_109619

open CategoryTheory CategoryTheory.Limits Topology

universe u v w

/-- `M` with the operator `F` is a profinite `A[F]`-module, `A = W(k)`, such that `F` is injective
and `p M ⊆ F M`. -/
structure IsFontaineModule (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] {M : Type v}
    [AddCommGroup M] [Module (WittVector p k) M] [TopologicalSpace M] (F : M →+ M) : Prop where
  /-- `M` is a topological group. -/
  topologicalAddGroup : IsTopologicalAddGroup M
  /-- `M` is compact. -/
  compactSpace : CompactSpace M
  /-- `M` is Hausdorff. -/
  t2Space : T2Space M
  /-- The open `F`-stable `A`-submodules form a basis of neighbourhoods of `0`. -/
  exists_open_submodule : ∀ U ∈ 𝓝 (0 : M),
    ∃ N : Submodule (WittVector p k) M, IsOpen (N : Set M) ∧ (∀ m ∈ N, F m ∈ N) ∧
      (N : Set M) ⊆ U
  /-- `F` is semilinear for the Frobenius of `W(k)`. -/
  map_smul : ∀ (a : WittVector p k) (m : M), F (a • m) = WittVector.frobenius a • F m
  /-- `F` is continuous. -/
  continuous : Continuous F
  /-- `F` is injective. -/
  injective : Function.Injective F
  /-- `p M` is contained in `F M`. -/
  p_smul_mem : ∀ m : M, ∃ m' : M, F m' = (p : WittVector p k) • m

/-- Fontaine's triples `(L, M, r)` over `A = W(k)`. -/
structure FontaineTriple (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] : Type (u + 1) where
  /-- The `A`-module `L`. -/
  L : Type u
  /-- The `A[F]`-module `M`. -/
  M : Type u
  [addCommGroupL : AddCommGroup L]
  [moduleL : Module (WittVector p k) L]
  [freeL : Module.Free (WittVector p k) L]
  [finiteL : Module.Finite (WittVector p k) L]
  [addCommGroupM : AddCommGroup M]
  [moduleM : Module (WittVector p k) M]
  [topologicalSpaceM : TopologicalSpace M]
  /-- The operator `F` on `M`. -/
  F : M →+ M
  /-- `M` is a profinite `A[F]`-module with `F` injective and `p M ⊆ F M`. -/
  isFontaineModule : IsFontaineModule p k F
  /-- The structure map `r : L → M`. -/
  r : L →ₗ[WittVector p k] M
  /-- The map `L / p L → M / F M` induced by `r` is injective. -/
  r_injective : ∀ (l : L) (m : M), r l = F m → ∃ l' : L, l = (p : WittVector p k) • l'
  /-- The map `L / p L → M / F M` induced by `r` is surjective. -/
  r_surjective : ∀ m : M, ∃ (l : L) (m' : M), m = r l + F m'

namespace FontaineTriple

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k]

instance instAddCommGroupL (X : FontaineTriple p k) : AddCommGroup X.L := X.addCommGroupL
instance instModuleL (X : FontaineTriple p k) : Module (WittVector p k) X.L := X.moduleL
instance instFreeL (X : FontaineTriple p k) : Module.Free (WittVector p k) X.L := X.freeL
instance instFiniteL (X : FontaineTriple p k) : Module.Finite (WittVector p k) X.L := X.finiteL
instance instAddCommGroupM (X : FontaineTriple p k) : AddCommGroup X.M := X.addCommGroupM
instance instModuleM (X : FontaineTriple p k) : Module (WittVector p k) X.M := X.moduleM
instance instTopologicalSpaceM (X : FontaineTriple p k) : TopologicalSpace X.M :=
  X.topologicalSpaceM

/-- The morphisms of triples `X ⟶ Y`, as a subgroup of the group of all pairs of linear maps:
pairs `(g, h)` with `h` continuous, `h F = F h` and `h r = r g`. -/
def homs (X Y : FontaineTriple p k) :
    AddSubgroup ((X.L →ₗ[WittVector p k] Y.L) × (X.M →ₗ[WittVector p k] Y.M)) where
  carrier := {f | Continuous f.2 ∧ (∀ m, f.2 (X.F m) = Y.F (f.2 m)) ∧
    ∀ l, f.2 (X.r l) = Y.r (f.1 l)}
  zero_mem' := ⟨continuous_const, fun _ => (map_zero Y.F).symm, fun _ => (map_zero Y.r).symm⟩
  add_mem' := by
    rintro f g ⟨hf, hf', hf''⟩ ⟨hg, hg', hg''⟩
    haveI := Y.isFontaineModule.topologicalAddGroup
    refine ⟨hf.add hg, fun m => ?_, fun l => ?_⟩
    · show f.2 (X.F m) + g.2 (X.F m) = Y.F (f.2 m + g.2 m)
      rw [hf', hg', map_add]
    · show f.2 (X.r l) + g.2 (X.r l) = Y.r (f.1 l + g.1 l)
      rw [hf'', hg'', map_add]
  neg_mem' := by
    rintro f ⟨hf, hf', hf''⟩
    haveI := Y.isFontaineModule.topologicalAddGroup
    refine ⟨hf.neg, fun m => ?_, fun l => ?_⟩
    · show -(f.2 (X.F m)) = Y.F (-(f.2 m))
      rw [hf', map_neg]
    · show -(f.2 (X.r l)) = Y.r (-(f.1 l))
      rw [hf'', map_neg]

/-- The category of Fontaine's triples. -/
noncomputable instance : Category (FontaineTriple p k) where
  Hom X Y := homs X Y
  id X := ⟨(LinearMap.id, LinearMap.id), continuous_id, fun _ => rfl, fun _ => rfl⟩
  comp {X Y Z} f g := ⟨(g.1.1 ∘ₗ f.1.1, g.1.2 ∘ₗ f.1.2), g.2.1.comp f.2.1,
    fun m => (congrArg g.1.2 (f.2.2.1 m)).trans (g.2.2.1 _),
    fun l => (congrArg g.1.2 (f.2.2.2 l)).trans (g.2.2.2 _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Morphisms of triples are added componentwise. -/
noncomputable instance : Preadditive (FontaineTriple p k) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homs X Y))
  add_comp X Y Z f f' g := Subtype.ext (Prod.ext
    (LinearMap.ext fun l => map_add g.1.1 (f.1.1 l) (f'.1.1 l))
    (LinearMap.ext fun m => map_add g.1.2 (f.1.2 m) (f'.1.2 m)))
  comp_add _ _ _ _ _ _ := rfl

variable (p k) in
/-- The triples on which `F` is topologically nilpotent: each neighbourhood of `0` in `M` contains
`F ^ n M` for some `n`. These correspond to the connected formal groups. -/
def isConnected : ObjectProperty (FontaineTriple p k) :=
  fun X => ∀ U ∈ 𝓝 (0 : X.M), ∃ n : ℕ, ∀ m : X.M, (X.F)^[n] m ∈ U

end FontaineTriple

/-- An additive category is preabelian if it has all kernels and all cokernels. -/
def IsPreabelian (C : Type v) [Category.{w} C] [Preadditive C] : Prop :=
  HasFiniteBiproducts C ∧ HasKernels C ∧ HasCokernels C

/-- An additive category is semi-abelian (in the sense of Raikov) if it is preabelian and for each
morphism `f` the canonical morphism `coim f ⟶ im f` is a monomorphism and an epimorphism. -/
def IsSemiabelian (C : Type v) [Category.{w} C] [Preadditive C] : Prop :=
  IsPreabelian C ∧ ∀ (_ : HasKernels C) (_ : HasCokernels C) (X Y : C) (f : X ⟶ Y),
    Mono (Abelian.coimageImageComparison f) ∧ Epi (Abelian.coimageImageComparison f)

/-- Fontaine's triples over the Witt vectors of a finite field form a preabelian category, which is
not semi-abelian: the canonical morphism `coim f ⟶ im f` fails to be a monomorphism for some
morphism `f` of connected triples. The connected triples form a category which is semi-abelian in
the sense of Raikov, but not abelian. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [Finite k] [CharP k p],
    IsPreabelian (FontaineTriple p k) ∧
    ¬ IsSemiabelian (FontaineTriple p k) ∧
    (∀ (_ : HasKernels (FontaineTriple p k)) (_ : HasCokernels (FontaineTriple p k)),
      ∃ (X Y : FontaineTriple p k) (f : X ⟶ Y), FontaineTriple.isConnected p k X ∧
        FontaineTriple.isConnected p k Y ∧ ¬ Mono (Abelian.coimageImageComparison f)) ∧
    IsSemiabelian (FontaineTriple.isConnected p k).FullSubcategory ∧
    IsEmpty (Abelian (FontaineTriple.isConnected p k).FullSubcategory) := by
  sorry

end OMA.S_mo_109619
