import Mathlib

/-!
# Quotients of fppf sheaves by group schemes, and representability

MathOverflow 300668, Quotient of a sheaf by group action and representabillity.
https://mathoverflow.net/q/300668

The question. `X` is a scheme, `S` is a sheaf of sets for the fppf topology on `X`-schemes, and a
group scheme `G` over `X` acts on `S`. Put `(G \ S)(U) = G(U) \ S(U)`.
(1) Is `G \ S` necessarily a sheaf, or does one have to sheafify?
(2) Suppose that `G \ S` is representable. Does it follow that `S` is representable?

Conventions.
* All schemes over `X` are allowed as test objects: the site is `Over X` with the fppf topology of
  Mathlib restricted to it (coverings are jointly surjective families of flat morphisms that are
  locally of finite presentation).
* A group scheme over `X` is given by its functor of points: a functor from `X`-schemes to groups
  whose underlying functor to sets is representable by an `X`-scheme (Yoneda).
* `orbitPresheaf` is the presheaf `U ↦ G(U) \ S(U)` of the question.
* `IsQuotientSheaf` says that `q : S ⟶ T` is the quotient of `S` by `G` among fppf sheaves
  (equivalently `T` is the sheaf associated to the orbit presheaf): `T` is a sheaf, `q` is constant
  on orbits, and each map from `S` to a sheaf that is constant on orbits factors uniquely through `q`.

The statement. Both answers are no. (1) There are `X`, `G`, `S` for which the orbit presheaf is not
a sheaf, so in general the quotient has to be sheafified. (2) There are `X`, `G`, `S` for which the
quotient sheaf `G \ S` is representable while `S` is not. Part (2) is about the quotient sheaf
because by part (1) this is the only quotient that exists in general as a sheaf, and a representable
functor is a sheaf. If one insists that the orbit presheaf itself be representable, this is a
stronger hypothesis: the example in the proof does not satisfy it, and that variant is not settled
here.
-/

open CategoryTheory Opposite AlgebraicGeometry

namespace OMA.S_mo_300668

/-- The fppf topology on the category of all schemes over `X`. -/
abbrev fppfOver (X : Scheme.{0}) : GrothendieckTopology (Over X) :=
  Scheme.fppfTopology.over X

/-- A group scheme over `X`, given by its functor of points `U ↦ G(U)`: a group valued functor on
`X`-schemes whose underlying set valued functor is representable by an `X`-scheme. -/
structure GroupSchemeOver (X : Scheme.{0}) where
  /-- the functor of points -/
  points : (Over X)ᵒᵖ ⥤ GrpCat.{0}
  /-- it is represented by a scheme over `X` -/
  representable : (points ⋙ forget GrpCat).IsRepresentable

/-- An action of the group scheme `G` on a presheaf `S`: for each `X`-scheme `U` the group `G(U)`
acts on the set `S(U)`, compatibly with restriction along morphisms of `X`-schemes. -/
structure ActionOn {X : Scheme.{0}} (G : GroupSchemeOver X) (S : (Over X)ᵒᵖ ⥤ Type) where
  /-- the action of `G(U)` on `S(U)` -/
  act (U : (Over X)ᵒᵖ) : G.points.obj U → S.obj U → S.obj U
  one_act (U : (Over X)ᵒᵖ) (s : S.obj U) : act U 1 s = s
  mul_act (U : (Over X)ᵒᵖ) (g h : G.points.obj U) (s : S.obj U) :
    act U (g * h) s = act U g (act U h s)
  map_act {U V : (Over X)ᵒᵖ} (f : U ⟶ V) (g : G.points.obj U) (s : S.obj U) :
    S.map f (act U g s) = act V (G.points.map f g) (S.map f s)

/-- The presheaf `U ↦ G(U) \ S(U)` of orbits. -/
def orbitPresheaf {X : Scheme.{0}} {G : GroupSchemeOver X} {S : (Over X)ᵒᵖ ⥤ Type}
    (a : ActionOn G S) : (Over X)ᵒᵖ ⥤ Type where
  obj U := Quot (fun s t : S.obj U => ∃ g : G.points.obj U, a.act U g s = t)
  map {U V} f := TypeCat.ofHom (Quot.map (fun s : S.obj U => S.map f s) (by
    rintro s _ ⟨g, rfl⟩
    exact ⟨G.points.map f g, (a.map_act f g s).symm⟩))
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨s⟩
    exact congrArg (Quot.mk _) (S.map_id_apply U s)
  map_comp {U V W} f g := by
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨s⟩
    exact congrArg (Quot.mk _) (S.map_comp_apply f g s)

/-- `q : S ⟶ T` is the quotient of `S` by `G` in the category of fppf sheaves over `X`. -/
structure IsQuotientSheaf {X : Scheme.{0}} {G : GroupSchemeOver X} {S : (Over X)ᵒᵖ ⥤ Type}
    (a : ActionOn G S) (T : (Over X)ᵒᵖ ⥤ Type) (q : S ⟶ T) : Prop where
  isSheaf : Presieve.IsSheaf (fppfOver X) T
  invariant (U : (Over X)ᵒᵖ) (g : G.points.obj U) (s : S.obj U) :
    q.app U (a.act U g s) = q.app U s
  universal (F : (Over X)ᵒᵖ ⥤ Type) (hF : Presieve.IsSheaf (fppfOver X) F) (φ : S ⟶ F)
    (hφ : ∀ (U : (Over X)ᵒᵖ) (g : G.points.obj U) (s : S.obj U),
      φ.app U (a.act U g s) = φ.app U s) :
    ∃! ψ : T ⟶ F, q ≫ ψ = φ

/-- (1) The orbit presheaf `U ↦ G(U) \ S(U)` need not be a sheaf. (2) If the quotient sheaf
`G \ S` is representable, then `S` need not be representable. -/
theorem main :
    (¬ ∀ (X : Scheme.{0}) (G : GroupSchemeOver X) (S : (Over X)ᵒᵖ ⥤ Type)
        (_ : Presieve.IsSheaf (fppfOver X) S) (a : ActionOn G S),
        Presieve.IsSheaf (fppfOver X) (orbitPresheaf a)) ∧
    (¬ ∀ (X : Scheme.{0}) (G : GroupSchemeOver X) (S : (Over X)ᵒᵖ ⥤ Type)
        (_ : Presieve.IsSheaf (fppfOver X) S) (a : ActionOn G S)
        (T : (Over X)ᵒᵖ ⥤ Type) (q : S ⟶ T),
        IsQuotientSheaf a T q → T.IsRepresentable → S.IsRepresentable) := by
  sorry

end OMA.S_mo_300668
