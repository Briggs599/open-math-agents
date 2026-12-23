import Mathlib

/-!
# Frobenius pullbacks do not split extensions of semistable bundles (MathOverflow 381045)

Source: https://mathoverflow.net/questions/381045

The question: in characteristic `p`, does a short exact sequence of strongly semistable bundles of the
same slope split after pulling it back by a suitable power of the Frobenius morphism?

Answer: no, already on curves. Over every field `k` of characteristic `2` there are a smooth, proper,
integral scheme `X` over `k` and an extension `0 ⟶ 𝒪 ⟶ E ⟶ 𝒪 ⟶ 0` on `X`, locally split, such
that for every `e` the pullback of `𝒪 ⟶ E` by the `e`-th power of the absolute Frobenius morphism
has no retraction. So none of the pulled back sequences splits.

In the proof `X` is the ordinary elliptic curve `y² + xy = x³ + 1`, a projective curve (it is built as
the projective spectrum of a graded ring), and the extension is the non-split one. The post says that
the statement is well known to be true for curves; the example shows that this is not so with Frobenius
pullbacks alone. The argument given there uses in addition a finite étale covering, and with a finite
étale covering this extension does become trivial (not formalized here). The example is standard: the
Frobenius acts injectively on the first cohomology group of the structure sheaf of an ordinary elliptic
curve. No novelty is claimed. One characteristic is enough to refute the general claim; ordinary
elliptic curves give the same in every characteristic `p` (not formalized). The weaker question, whether
Frobenius pullbacks together with a finite étale covering split every such sequence, is not answered
here.

How the notions are written.

* `frob X p hX e` is the `e`-th power of the absolute Frobenius morphism of a scheme `X` on which `p`
  is zero: the identity on points and `s ↦ s ^ (p ^ e)` on functions.
* `𝒪` is written `str X`. The two outer terms of the sequence are equal to `𝒪`, so they have the
  same slope.
* Degree, slope, semistability. Mathlib has no degree of a coherent sheaf. `rank` and `deg` are
  functions on sheaves of modules, and the slope is `deg / rank`. `Semistable rank deg F` is the usual
  definition for torsion-free sheaves: every coherent subsheaf `G` of positive rank has
  `deg G / rank G ≤ deg F / rank F`.
  `IsRankDegree rank deg` lists the facts about the rank and the degree that are used: `𝒪` has rank
  one; a coherent subsheaf does not have larger rank, and if it has the same rank it does not have
  larger degree; a coherent subsheaf of `𝒪` of rank zero is zero; both are additive in short exact
  sequences whose outer terms (hence also the middle term) are coherent. All of this holds for the
  usual rank and degree, with respect to any polarization, on a smooth projective variety. So the
  hypothesis can be met: the usual rank and degree satisfy it, and so do the generic rank together
  with the degree `0`. Neither is formalized here. The theorem says that, for all
  such functions, all the Frobenius pullbacks of `𝒪` and of `E` are semistable. So the three terms are
  strongly semistable, and they have the same slope by additivity.
* `q` has a section over a neighbourhood of every point (a local section of `E` that `q` maps to `1`).
  So `E` is locally isomorphic to `𝒪 ⊕ 𝒪`, a vector bundle of rank two.
* Smooth and proper are Mathlib's notions for the structure morphism `π`.
-/

namespace OMA.S_mo_381045

open AlgebraicGeometry CategoryTheory Opposite

universe u

/-- The ring homomorphism `x ↦ x ^ (p ^ e)` of a commutative ring in which the prime `p` is zero. -/
def powHom (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] (h : (p : R) = 0) (e : ℕ) : R →+* R where
  toFun x := x ^ p ^ e
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  map_add' x y := by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Subsingleton.elim _ _
    · haveI : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 h
      exact add_pow_char_pow x y p e

/-- The `e`-th power of the absolute Frobenius morphism of a scheme on which `p` is zero. It is the
identity on points and the map `s ↦ s ^ (p ^ e)` on functions. -/
noncomputable def frob (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : ∀ U : X.Opens, (p : Γ(X, U)) = 0) (e : ℕ) : X ⟶ X :=
  ⟨{ base := 𝟙 _
     c :=
      { app := fun U => CommRingCat.ofHom (powHom Γ(X, U.unop) p (hX U.unop) e)
        naturality := fun U V i => by
          ext x
          exact (map_pow (X.presheaf.map i).hom x (p ^ e)).symm }
     prop := fun x => ⟨fun a ha => by
      obtain ⟨U, hxU, s, rfl⟩ := X.presheaf.exists_germ_eq a
      rw [PresheafedSpace.stalkMap_germ_apply] at ha
      have h1 : IsUnit ((X.presheaf.germ U x hxU).hom (s ^ p ^ e)) := ha
      rw [map_pow, isUnit_pow_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h1
      exact h1⟩ }⟩

/-- The structure sheaf as a sheaf of modules. -/
noncomputable def str (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The section `1` of the structure sheaf over `U`. -/
noncomputable def oneSec (X : Scheme.{u}) (U : X.Opens) : Γ(str X, U) := (1 : Γ(X, U))

/-- Coherent sheaves: quasi-coherent, with finitely generated sections over affine open sets. -/
structure IsCoherent {X : Scheme.{u}} (F : X.Modules) : Prop where
  quasicoherent : F.IsQuasicoherent
  finite : ∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(F, U)

/-- The properties of the rank and of the degree of coherent sheaves that are used. -/
structure IsRankDegree {X : Scheme.{u}} (rank : X.Modules → ℕ) (deg : X.Modules → ℤ) : Prop where
  rank_str : rank (str X) = 1
  rank_le : ∀ {F G : X.Modules} (f : G ⟶ F), Mono f → IsCoherent G → IsCoherent F → rank G ≤ rank F
  deg_le : ∀ {F G : X.Modules} (f : G ⟶ F), Mono f → IsCoherent G → IsCoherent F →
    rank G = rank F → deg G ≤ deg F
  rank_zero : ∀ {G : X.Modules} (f : G ⟶ str X), Mono f → IsCoherent G → rank G = 0 →
    Limits.IsZero G
  add : ∀ S : ShortComplex X.Modules, S.ShortExact → IsCoherent S.X₁ → IsCoherent S.X₃ →
    rank S.X₂ = rank S.X₁ + rank S.X₃ ∧ deg S.X₂ = deg S.X₁ + deg S.X₃

/-- Slope semistability: no coherent subsheaf of positive rank has larger slope `deg / rank`. -/
def Semistable {X : Scheme.{u}} (rank : X.Modules → ℕ) (deg : X.Modules → ℤ) (F : X.Modules) : Prop :=
  0 < rank F ∧ ∀ (G : X.Modules) (f : G ⟶ F), Mono f → IsCoherent G → 0 < rank G →
    (deg G : ℚ) / rank G ≤ deg F / rank F

theorem main :
    ∀ (k : Type u) [Field k] [CharP k 2],
      ∃ (X : Scheme.{u}) (π : X ⟶ Spec (CommRingCat.of k)) (hX : ∀ U : X.Opens, ((2 : ℕ) : Γ(X, U)) = 0)
        (E : X.Modules) (i : str X ⟶ E) (q : E ⟶ str X) (w : i ≫ q = 0),
        IsIntegral X ∧ IsProper π ∧ Smooth π ∧
        (ShortComplex.mk i q w).ShortExact ∧
        (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Γ(E, U), q.app U s = oneSec X U) ∧
        (∀ (rank : X.Modules → ℕ) (deg : X.Modules → ℤ), IsRankDegree rank deg → ∀ e : ℕ,
          Semistable rank deg ((Scheme.Modules.pullback (frob X 2 hX e)).obj (str X)) ∧
          Semistable rank deg ((Scheme.Modules.pullback (frob X 2 hX e)).obj E)) ∧
        ∀ e : ℕ, ¬ IsSplitMono ((Scheme.Modules.pullback (frob X 2 hX e)).map i) := by
  sorry

end OMA.S_mo_381045
