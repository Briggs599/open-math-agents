import OMAStatements.S_mo_300668
import Mathlib

namespace OMA.mo_300668_proof

open CategoryTheory Opposite AlgebraicGeometry
open OMA.S_mo_300668

/-! ### The structure presheaf on `X`-schemes and the additive group -/

noncomputable def O (X : Scheme.{0}) : (Over X)ᵒᵖ ⥤ Type where
  obj U := Γ(U.unop.left, ⊤)
  map {U V} f := TypeCat.ofHom
    (fun s : Γ(U.unop.left, ⊤) => (f.unop.left.appTop.hom s : Γ(V.unop.left, ⊤)))
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ (fun s => ?_)
    change (Scheme.Hom.appTop (𝟙 U.unop.left)).hom s = s
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := rfl

noncomputable def gaPts (X : Scheme.{0}) : (Over X)ᵒᵖ ⥤ GrpCat.{0} where
  obj U := GrpCat.of (Multiplicative Γ(U.unop.left, ⊤))
  map {U V} f := GrpCat.ofHom
    (AddMonoidHom.toMultiplicative (f.unop.left.appTop.hom.toAddMonoidHom))
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ (fun s => ?_)
    change Multiplicative.ofAdd ((Scheme.Hom.appTop (𝟙 U.unop.left)).hom s.toAdd) = s
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := rfl

noncomputable def oRep (X : Scheme.{0}) :
    (O X).RepresentableBy (Over.mk (AffineSpace PUnit.{1} X ↘ X)) where
  homEquiv {U} :=
    { toFun := fun f => f.left.appTop.hom (AffineSpace.coord X PUnit.unit)
      invFun := fun s => Over.homMk
        (AffineSpace.homOfVector (S := X) (n := PUnit.{1}) U.hom
          (fun _ => (s : Γ(U.left, ⊤))))
        (AffineSpace.homOfVector_over _ _)
      left_inv := fun f => by
        refine Over.OverMorphism.ext (AffineSpace.hom_ext ?_ ?_)
        · exact (AffineSpace.homOfVector_over _ _).trans (Over.w f).symm
        · rintro ⟨⟩
          exact AffineSpace.homOfVector_appTop_coord _ _ _
      right_inv := fun s => AffineSpace.homOfVector_appTop_coord _ _ _ }
  homEquiv_comp f g := rfl

noncomputable def Ga (X : Scheme.{0}) : GroupSchemeOver X where
  points := gaPts X
  representable := Functor.RepresentableBy.isRepresentable
    (Y := Over.mk (AffineSpace PUnit.{1} X ↘ X))
    { homEquiv := fun {U} => ((oRep X).homEquiv (X := U)).trans Multiplicative.ofAdd
      homEquiv_comp := fun f g =>
        congrArg Multiplicative.ofAdd ((oRep X).homEquiv_comp f g) }

theorem O_sheaf (X : Scheme.{0}) : Presieve.IsSheaf (fppfOver X) (O X) := by
  have : (O X).IsRepresentable := (oRep X).isRepresentable
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- a ring element as a global function on the spectrum -/
noncomputable def el (A : Type) [CommRing A] : A →+* Γ(Spec (CommRingCat.of A), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

noncomputable def ev (A : Type) [CommRing A] : Γ(Spec (CommRingCat.of A), ⊤) →+* A :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom

theorem ev_el (A : Type) [CommRing A] (a : A) : ev A (el A a) = a :=
  congrArg (fun g => CommRingCat.Hom.hom g a) (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id

theorem el_ev (A : Type) [CommRing A] (s : Γ(Spec (CommRingCat.of A), ⊤)) :
    el A (ev A s) = s :=
  congrArg (fun g => CommRingCat.Hom.hom g s) (Scheme.ΓSpecIso (CommRingCat.of A)).hom_inv_id

theorem el_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    (Spec.map (CommRingCat.ofHom f)).appTop.hom (el A a) = el B (f a) :=
  (congrArg (fun g => CommRingCat.Hom.hom g a)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f))).symm

/-! ### Part 1: the orbit presheaf is not separated -/

section ringaction

variable {A B : Type} [CommRing A] [CommRing B]

def act1 (g : Multiplicative A) (s : A) : A := s + g.toAdd ^ 2 + g.toAdd

theorem act1_one (s : A) : act1 1 s = s := by
  unfold act1
  rw [toAdd_one]
  ring

theorem act1_mul (h2 : (2 : A) = 0) (g h : Multiplicative A) (s : A) :
    act1 (g * h) s = act1 g (act1 h s) := by
  unfold act1
  rw [toAdd_mul]
  linear_combination (g.toAdd * h.toAdd) * h2

theorem act1_map (f : A →+* B) (g : Multiplicative A) (s : A) :
    f (act1 g s) = act1 (Multiplicative.ofAdd (f g.toAdd)) (f s) := by
  unfold act1
  rw [toAdd_ofAdd, map_add, map_add, map_pow]

def act2 (g : Multiplicative A) (s : A) : A := s + 2 * g.toAdd

theorem act2_one (s : A) : act2 1 s = s := by
  unfold act2
  rw [toAdd_one]
  ring

theorem act2_mul (g h : Multiplicative A) (s : A) :
    act2 (g * h) s = act2 g (act2 h s) := by
  unfold act2
  rw [toAdd_mul]
  ring

theorem act2_map (f : A →+* B) (g : Multiplicative A) (s : A) :
    f (act2 g s) = act2 (Multiplicative.ofAdd (f g.toAdd)) (f s) := by
  unfold act2
  rw [toAdd_ofAdd, map_add, map_mul, map_ofNat]

end ringaction

noncomputable abbrev X1 : Scheme.{0} := Spec (CommRingCat.of (ZMod 2))

theorem two_eq (U : Over X1) : (2 : Γ(U.left, ⊤)) = 0 := by
  let p : U.left ⟶ Spec (CommRingCat.of (ZMod 2)) := U.hom
  have h0 : (2 : ZMod 2) = 0 := rfl
  have h := congrArg (fun a => p.appTop.hom (el (ZMod 2) a)) h0
  simp only [map_ofNat, map_zero] at h
  exact h

noncomputable def a1 : ActionOn (Ga X1) (O X1) where
  act U g s := act1 (A := Γ(U.unop.left, ⊤)) g s
  one_act U s := act1_one (A := Γ(U.unop.left, ⊤)) s
  mul_act U g h s := act1_mul (A := Γ(U.unop.left, ⊤)) (two_eq U.unop) g h s
  map_act {U V} f g s :=
    act1_map (A := Γ(U.unop.left, ⊤)) (B := Γ(V.unop.left, ⊤)) f.unop.left.appTop.hom g s

abbrev K : Type := QuadraticAlgebra (ZMod 2) 1 1

def om : K := ⟨0, 1⟩

theorem om_eq : om * om + om + 1 = 0 := rfl

noncomputable def cov : Spec (CommRingCat.of K) ⟶ X1 :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) K))

theorem cov_flat_surj : Flat cov ∧ Surjective cov :=
  (flat_and_surjective_SpecMap_iff _).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

theorem cov_fp : LocallyOfFinitePresentation cov :=
  (LocallyOfFinitePresentation.SpecMap_iff _).mpr
    (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance))

noncomputable abbrev U1 : Over X1 := Over.mk (𝟙 X1)

noncomputable def covSieve : Sieve U1 :=
  (Sieve.overEquiv U1).symm (Sieve.generate (Presieve.singleton cov))

theorem covSieve_mem : covSieve ∈ (fppfOver X1) U1 := by
  have := cov_flat_surj.1
  have := cov_flat_surj.2
  have := cov_fp
  exact GrothendieckTopology.overEquiv_symm_mem_over Scheme.fppfTopology U1 _
    (Precoverage.generate_mem_toGrothendieck
      (Scheme.Hom.singleton_mem_fppfPrecoverage cov))

theorem local_orbit {V : Over X1} (p : V.left ⟶ Spec (CommRingCat.of K)) (i : V ⟶ U1) :
    ∃ g : (Ga X1).points.obj (op V),
      a1.act (op V) g ((O X1).map i.op (0 : Γ(U1.left, ⊤))) =
        (O X1).map i.op (1 : Γ(U1.left, ⊤)) := by
  let w : Γ(V.left, ⊤) := p.appTop.hom (el K om)
  have hw : w * w + w + 1 = 0 := by
    have h := congrArg (fun a => p.appTop.hom (el K a)) om_eq
    simp only [map_add, map_mul, map_one, map_zero] at h
    exact h
  refine ⟨Multiplicative.ofAdd w, ?_⟩
  change i.left.appTop.hom (0 : Γ(U1.left, ⊤)) + w ^ 2 + w =
    i.left.appTop.hom (1 : Γ(U1.left, ⊤))
  rw [map_zero, map_one]
  linear_combination hw - two_eq V

noncomputable def cls (s : Γ(U1.left, ⊤)) : (orbitPresheaf a1).obj (op U1) := Quot.mk _ s

theorem cls_eq (h : Presieve.IsSheaf (fppfOver X1) (orbitPresheaf a1)) : cls 0 = cls 1 := by
  refine (h covSieve covSieve_mem).isSeparatedFor.ext (fun V i hi => ?_)
  have hi' : Sieve.generate (Presieve.singleton cov) i.left := hi
  obtain ⟨W, p, q, hq, -⟩ := hi'
  cases hq
  exact Quot.sound (local_orbit p i)

theorem zmod2_aux : ∀ a b : ZMod 2, a = a + b ^ 2 + b := by decide

noncomputable def inv1 : (orbitPresheaf a1).obj (op U1) → ZMod 2 :=
  Quot.lift (fun s : Γ(Spec (CommRingCat.of (ZMod 2)), ⊤) => ev (ZMod 2) s) (by
    rintro s _ ⟨g, rfl⟩
    refine (zmod2_aux _ (ev (ZMod 2) (Multiplicative.toAdd g))).trans ?_
    exact (act1_map (ev (ZMod 2)) g s).symm)

theorem part1 : ¬ Presieve.IsSheaf (fppfOver X1) (orbitPresheaf a1) := by
  intro h
  have h1 := congrArg inv1 (cls_eq h)
  have h2 : ev (ZMod 2) 0 = ev (ZMod 2) 1 := h1
  rw [map_zero, map_one] at h2
  exact absurd h2 (by decide)

/-! ### Part 2: the image sheaf of multiplication by two -/

noncomputable abbrev X0 : Scheme.{0} := Spec (CommRingCat.of ℤ)

noncomputable def dbl : O X0 ⟶ O X0 where
  app U := TypeCat.ofHom (fun s : Γ(U.unop.left, ⊤) => (2 * s : Γ(U.unop.left, ⊤)))
  naturality U V f := by
    refine ConcreteCategory.hom_ext _ _ (fun (s : Γ(U.unop.left, ⊤)) => ?_)
    change 2 * f.unop.left.appTop.hom s = f.unop.left.appTop.hom (2 * s)
    rw [map_mul, map_ofNat]

noncomputable def S0 : Subfunctor (O X0) := (Subfunctor.range dbl).sheafify (fppfOver X0)

noncomputable abbrev SF : (Over X0)ᵒᵖ ⥤ Type := S0.toFunctor

theorem SF_sheaf : Presieve.IsSheaf (fppfOver X0) SF :=
  Subfunctor.sheafify_isSheaf _ (O_sheaf X0)

theorem two_mul_mem (U : (Over X0)ᵒᵖ) (t : Γ(U.unop.left, ⊤)) :
    (2 * t : Γ(U.unop.left, ⊤)) ∈ S0.obj U :=
  (Subfunctor.range dbl).le_sheafify (fppfOver X0) U ⟨t, rfl⟩

theorem zero_mem' (U : (Over X0)ᵒᵖ) : (0 : Γ(U.unop.left, ⊤)) ∈ S0.obj U := by
  have h := two_mul_mem U 0
  rwa [mul_zero] at h

theorem act2_mem (U : (Over X0)ᵒᵖ) (g : Multiplicative Γ(U.unop.left, ⊤))
    (s : Γ(U.unop.left, ⊤)) (hs : s ∈ S0.obj U) : act2 g s ∈ S0.obj U := by
  refine GrothendieckTopology.superset_covering (fppfOver X0) (fun V i hi => ?_) hs
  obtain ⟨(t : Γ(V.left, ⊤)), ht⟩ := hi
  have ht' : 2 * t = i.left.appTop.hom s := ht
  refine ⟨(t + i.left.appTop.hom g.toAdd : Γ(V.left, ⊤)), ?_⟩
  change 2 * (t + i.left.appTop.hom g.toAdd) = i.left.appTop.hom (act2 g s)
  unfold act2
  rw [map_add, map_mul, map_ofNat, ← ht', mul_add]

noncomputable def a2 : ActionOn (Ga X0) SF where
  act U g s := ⟨act2 (A := Γ(U.unop.left, ⊤)) g s.1, act2_mem U g s.1 s.2⟩
  one_act U s := Subtype.ext (act2_one (A := Γ(U.unop.left, ⊤)) s.1)
  mul_act U g h s := Subtype.ext (act2_mul (A := Γ(U.unop.left, ⊤)) g h s.1)
  map_act {U V} f g s := Subtype.ext
    (act2_map (A := Γ(U.unop.left, ⊤)) (B := Γ(V.unop.left, ⊤))
      f.unop.left.appTop.hom g s.1)

noncomputable def zs (U : (Over X0)ᵒᵖ) : SF.obj U := ⟨(0 : Γ(U.unop.left, ⊤)), zero_mem' U⟩

theorem zs_map {U V : (Over X0)ᵒᵖ} (f : U ⟶ V) : SF.map f (zs U) = zs V :=
  Subtype.ext (map_zero f.unop.left.appTop.hom)

noncomputable abbrev T0 : (Over X0)ᵒᵖ ⥤ Type := yoneda.obj (Over.mk (𝟙 X0))

noncomputable def q0 : SF ⟶ T0 where
  app U := TypeCat.ofHom (fun _ => Over.mkIdTerminal.from U.unop)
  naturality U V f :=
    ConcreteCategory.hom_ext _ _ (fun _ => Over.mkIdTerminal.hom_ext _ _)

theorem locally_orbit_zero (F : (Over X0)ᵒᵖ ⥤ Type) (hF : Presieve.IsSheaf (fppfOver X0) F)
    (φ : SF ⟶ F)
    (hφ : ∀ (U : (Over X0)ᵒᵖ) (g : (Ga X0).points.obj U) (s : SF.obj U),
      φ.app U (a2.act U g s) = φ.app U s)
    (U : Over X0) (s : SF.obj (op U)) : φ.app (op U) s = φ.app (op U) (zs (op U)) := by
  refine (hF.isSeparated _ s.2).ext (fun V i hi => ?_)
  obtain ⟨(t : Γ(V.left, ⊤)), ht⟩ := hi
  have ht' : 2 * t = i.left.appTop.hom s.1 := ht
  have e1 : φ.app (op V) (SF.map i.op s) = F.map i.op (φ.app (op U) s) :=
    NatTrans.naturality_apply φ i.op s
  have e2 : φ.app (op V) (SF.map i.op (zs (op U))) = F.map i.op (φ.app (op U) (zs (op U))) :=
    NatTrans.naturality_apply φ i.op (zs (op U))
  have e3 : SF.map i.op s = a2.act (op V) (Multiplicative.ofAdd t) (zs (op V)) := by
    refine Subtype.ext ?_
    change i.left.appTop.hom s.1 = act2 (Multiplicative.ofAdd t) (0 : Γ(V.left, ⊤))
    unfold act2
    rw [toAdd_ofAdd, zero_add, ht']
  have e4 : φ.app (op V) (a2.act (op V) (Multiplicative.ofAdd t) (zs (op V))) =
      φ.app (op V) (zs (op V)) := hφ (op V) (Multiplicative.ofAdd t) (zs (op V))
  exact e1.symm.trans ((congrArg (fun x => φ.app (op V) x) e3).trans
    (e4.trans ((congrArg (fun x => φ.app (op V) x) (zs_map i.op).symm).trans e2)))

theorem quot : IsQuotientSheaf a2 T0 q0 where
  isSheaf := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  invariant U g s := rfl
  universal F hF φ hφ := by
    refine ⟨{ app := fun U => TypeCat.ofHom (fun _ => φ.app U (zs U)), naturality := ?_ },
      ?_, ?_⟩
    · intro U V f
      refine ConcreteCategory.hom_ext _ _ (fun _ => ?_)
      change φ.app V (zs V) = F.map f (φ.app U (zs U))
      rw [← zs_map f]
      exact NatTrans.naturality_apply φ f (zs U)
    · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ (fun s => ?_))
      exact (locally_orbit_zero F hF φ hφ U.unop s).symm
    · intro ψ hψ
      refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ (fun x => ?_))
      have hx : x = q0.app U (zs U) := Over.mkIdTerminal.hom_ext _ _
      rw [hx]
      exact congrArg (fun k : SF ⟶ F => k.app U (zs U)) hψ

/-! ### The sheaf is not representable -/

theorem vanish (U : Over X0) (h2 : (2 : Γ(U.left, ⊤)) = 0) (s : Γ(U.left, ⊤))
    (hs : s ∈ S0.obj (op U)) : s = 0 := by
  refine ((O_sheaf X0).isSeparated _ hs).ext (fun V i hi => ?_)
  obtain ⟨(t : Γ(V.left, ⊤)), ht⟩ := hi
  have ht' : 2 * t = i.left.appTop.hom s := ht
  have h2' : (2 : Γ(V.left, ⊤)) = 0 := by
    have h := congrArg i.left.appTop.hom h2
    rwa [map_ofNat, map_zero] at h
  change i.left.appTop.hom s = i.left.appTop.hom 0
  rw [← ht', h2', zero_mul, map_zero]

noncomputable abbrev UA (A : Type) [CommRing A] : Over X0 :=
  Over.mk (specZIsTerminal.from (Spec (CommRingCat.of A)))

noncomputable def mp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : UA B ⟶ UA A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f)) (specZIsTerminal.hom_ext _ _)

theorem two_zero {A : Type} [CommRing A] (h : (2 : A) = 0) : (2 : Γ((UA A).left, ⊤)) = 0 := by
  have h' := congrArg (el A) h
  rw [map_ofNat, map_zero] at h'
  exact h'

abbrev R1 : Type := QuadraticAlgebra (ZMod 4) 0 0

abbrev D : Type := QuadraticAlgebra (ZMod 2) 0 0

def red4 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

theorem red4_unit : ∀ (a : ZMod 4) (b : ZMod 2), red4 a * b = 1 → a * a = 1 := by decide

theorem red4_zero : ∀ a : ZMod 4, red4 a = 0 → 2 * a = 0 := by decide

def piD : R1 →+* D where
  toFun z := ⟨red4 z.re, red4 z.im⟩
  map_one' := QuadraticAlgebra.ext (map_one red4) (map_zero red4)
  map_zero' := QuadraticAlgebra.ext (map_zero red4) (map_zero red4)
  map_add' z w := QuadraticAlgebra.ext (map_add red4 _ _) (map_add red4 _ _)
  map_mul' z w := by
    refine QuadraticAlgebra.ext ?_ ?_
    · change red4 (z.re * w.re + 0 * z.im * w.im) =
        red4 z.re * red4 w.re + 0 * red4 z.im * red4 w.im
      simp only [map_add, map_mul, map_zero]
    · change red4 (z.re * w.im + z.im * w.re + 0 * z.im * w.im) =
        red4 z.re * red4 w.im + red4 z.im * red4 w.re + 0 * red4 z.im * red4 w.im
      simp only [map_add, map_mul, map_zero]

def ioD : ZMod 2 →+* D := algebraMap (ZMod 2) D

section loc

variable {A : Type} [CommRing A]

theorem unit_of (z : QuadraticAlgebra A 0 0) (h : z.re * z.re = 1) : IsUnit z := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨z.re, -z.im⟩, QuadraticAlgebra.ext ?_ ?_⟩
  · change z.re * z.re + 0 * z.im * -z.im = 1
    rw [h]
    ring
  · change z.re * -z.im + z.im * z.re + 0 * z.im * -z.im = 0
    ring

theorem re_of_unit (z : QuadraticAlgebra A 0 0) (h : IsUnit z) : ∃ b, z.re * b = 1 := by
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp h
  refine ⟨w.re, ?_⟩
  have h1 : z.re * w.re + 0 * z.im * w.im = 1 := congrArg QuadraticAlgebra.re hw
  linear_combination h1

theorem local_of (hA : ∀ r : A, r * r = 1 ∨ (1 - r) * (1 - r) = 1) (h01 : (0 : A) ≠ 1) :
    IsLocalRing (QuadraticAlgebra A 0 0) := by
  have : Nontrivial (QuadraticAlgebra A 0 0) :=
    ⟨⟨0, 1, fun h => h01 (congrArg QuadraticAlgebra.re h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun z => ?_)
  rcases hA z.re with h | h
  · exact Or.inl (unit_of z h)
  · exact Or.inr (unit_of (1 - z) h)

end loc

instance locR1 : IsLocalRing R1 := local_of (by decide) (by decide)

instance locD : IsLocalRing D := local_of (by decide) (by decide)

theorem piD_loc (z : R1) (h : IsUnit (piD z)) : IsUnit z := by
  obtain ⟨b, hb⟩ := re_of_unit _ h
  exact unit_of z (red4_unit _ b hb)

theorem ioD_loc (a : ZMod 2) (h : IsUnit (ioD a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := re_of_unit _ h
  exact isUnit_iff_exists_inv.mpr ⟨b, hb⟩

def RR : Subring R1 where
  carrier := {z | 2 * z.im = 0}
  mul_mem' := by
    intro z w hz hw
    have hz' : 2 * z.im = 0 := hz
    have hw' : 2 * w.im = 0 := hw
    change 2 * (z.re * w.im + z.im * w.re + 0 * z.im * w.im) = 0
    linear_combination z.re * hw' + w.re * hz'
  one_mem' := by
    change (2 : ZMod 4) * 0 = 0
    rw [mul_zero]
  add_mem' := by
    intro z w hz hw
    have hz' : 2 * z.im = 0 := hz
    have hw' : 2 * w.im = 0 := hw
    change 2 * (z.im + w.im) = 0
    linear_combination hz' + hw'
  zero_mem' := by
    change (2 : ZMod 4) * 0 = 0
    rw [mul_zero]
  neg_mem' := by
    intro z hz
    have hz' : 2 * z.im = 0 := hz
    change 2 * (-z.im) = 0
    linear_combination -hz'

theorem not_two_mul (r : RR) (h : ((2 * r : RR) : R1) = 2 * (⟨0, 1⟩ : R1)) : False := by
  have hr : 2 * (r : R1).im = 0 := r.2
  have h1 : ((r : R1) + (r : R1)).im = ((⟨0, 1⟩ : R1) + (⟨0, 1⟩ : R1)).im := by
    rw [← two_mul, ← two_mul, ← h]
    rfl
  have h2 : (r : R1).im + (r : R1).im = 1 + 1 := h1
  rw [← two_mul, hr] at h2
  exact absurd h2 (by decide)

theorem local_transfer (Y : Scheme.{0}) (R : CommRingCat.{0}) [IsLocalRing R]
    (P : R → Prop) (x x' : Y) (f : Y.presheaf.stalk x ⟶ R) (f' : Y.presheaf.stalk x' ⟶ R)
    (hf : IsLocalHom f.hom) (hf' : IsLocalHom f'.hom)
    (h : Spec.map f ≫ Y.fromSpecStalk x = Spec.map f' ≫ Y.fromSpecStalk x')
    (hP : ∀ b, P (f'.hom b)) : ∀ b, P (f.hom b) := by
  have key : (⟨x, ⟨f, hf⟩⟩ : Σ x, { f : Y.presheaf.stalk x ⟶ R // IsLocalHom f.hom }) =
      ⟨x', ⟨f', hf'⟩⟩ :=
    (SpecToEquivOfLocalRing Y R).symm.injective h
  have tr : ∀ a a' : (Σ x, { f : Y.presheaf.stalk x ⟶ R // IsLocalHom f.hom }), a = a' →
      (∀ b, P (a'.2.1.hom b)) → ∀ b, P (a.2.1.hom b) := by
    rintro a _ rfl h'
    exact h'
  exact tr _ _ key hP

theorem factor (Y : Scheme.{0}) (y1 : Spec (CommRingCat.of R1) ⟶ Y)
    (y0 : Spec (CommRingCat.of (ZMod 2)) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom piD) ≫ y1 = Spec.map (CommRingCat.ofHom ioD) ≫ y0) :
    ∃ g : Spec (CommRingCat.of RR) ⟶ Y, Spec.map (CommRingCat.ofHom RR.subtype) ≫ g = y1 := by
  let φ1 := Scheme.stalkClosedPointTo y1
  let φ0 := Scheme.stalkClosedPointTo y0
  have h1 : Spec.map φ1 ≫ Y.fromSpecStalk _ = y1 :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk y1
  have h0 : Spec.map φ0 ≫ Y.fromSpecStalk _ = y0 :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk y0
  have l1 : IsLocalHom φ1.hom := Scheme.isLocalHom_stalkClosedPointTo y1
  have l0 : IsLocalHom φ0.hom := Scheme.isLocalHom_stalkClosedPointTo y0
  have key : ∀ b, ∃ c : ZMod 2, piD (φ1.hom b) = ioD c :=
    local_transfer Y (CommRingCat.of D) (fun d => ∃ c : ZMod 2, d = ioD c) _ _
      (φ1 ≫ CommRingCat.ofHom piD) (φ0 ≫ CommRingCat.ofHom ioD)
      ⟨fun b hb => l1.map_nonunit _ (piD_loc _ hb)⟩
      ⟨fun b hb => l0.map_nonunit _ (ioD_loc _ hb)⟩
      (by
        rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, h1, h0]
        exact h)
      (fun b => ⟨φ0.hom b, rfl⟩)
  have mem : ∀ b, φ1.hom b ∈ RR := by
    intro b
    obtain ⟨c, hc⟩ := key b
    exact red4_zero _ (congrArg QuadraticAlgebra.im hc)
  let φ' : Y.presheaf.stalk _ →+* RR := φ1.hom.codRestrict RR mem
  refine ⟨Spec.map (CommRingCat.ofHom φ') ≫ Y.fromSpecStalk _, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp]
  exact h1

theorem part2 : ¬ SF.IsRepresentable := by
  intro hr
  let Y : Over X0 := SF.reprX
  let rb : SF.RepresentableBy Y := SF.representableBy
  let s1 : SF.obj (op (UA R1)) := ⟨_, two_mul_mem (op (UA R1)) (el R1 ⟨0, 1⟩)⟩
  let y1 : UA R1 ⟶ Y := rb.homEquiv.symm s1
  let y0 : UA (ZMod 2) ⟶ Y := rb.homEquiv.symm (zs _)
  have hD : (2 : Γ((UA D).left, ⊤)) = 0 :=
    two_zero (QuadraticAlgebra.ext (by decide) (by decide))
  have e : mp piD ≫ y1 = mp ioD ≫ y0 :=
    rb.homEquiv.injective (Subtype.ext
      ((vanish (UA D) hD _ (Subtype.prop _)).trans
        (vanish (UA D) hD _ (Subtype.prop _)).symm))
  have e' : Spec.map (CommRingCat.ofHom piD) ≫ y1.left =
      Spec.map (CommRingCat.ofHom ioD) ≫ y0.left :=
    congrArg (fun k : UA D ⟶ Y => k.left) e
  obtain ⟨g, hg⟩ := factor Y.left y1.left y0.left e'
  let yR : UA RR ⟶ Y := Over.homMk g (specZIsTerminal.hom_ext _ _)
  have ey : mp RR.subtype ≫ yR = y1 := Over.OverMorphism.ext hg
  let s : SF.obj (op (UA RR)) := rb.homEquiv yR
  have hs : SF.map (mp RR.subtype).op s = s1 := by
    have h1 : rb.homEquiv (mp RR.subtype ≫ yR) = SF.map (mp RR.subtype).op s :=
      rb.homEquiv_comp _ _
    rw [← h1, ey]
    exact Equiv.apply_symm_apply _ _
  let r : RR := ev RR s.1
  have hrs : s.1 = el RR r := (el_ev RR s.1).symm
  have hr1 : (r : R1) = 2 * (⟨0, 1⟩ : R1) := by
    have h1 : (Spec.map (CommRingCat.ofHom RR.subtype)).appTop.hom s.1 =
        2 * el R1 ⟨0, 1⟩ := congrArg Subtype.val hs
    rw [hrs, el_map] at h1
    have h2 := congrArg (ev R1) h1
    rw [ev_el, map_mul, map_ofNat, ev_el] at h2
    exact h2
  let qq : RR →+* RR ⧸ Ideal.span {(2 : RR)} := Ideal.Quotient.mk _
  have hQ : (2 : RR ⧸ Ideal.span {(2 : RR)}) = 0 := by
    have h1 : qq 2 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rwa [map_ofNat] at h1
  have hv : (Spec.map (CommRingCat.ofHom qq)).appTop.hom s.1 = 0 :=
    vanish (UA (RR ⧸ Ideal.span {(2 : RR)})) (two_zero hQ) _
      (Subtype.prop (SF.map (mp qq).op s))
  rw [hrs, el_map] at hv
  have hv2 : qq r = 0 := by
    have h1 := congrArg (ev _) hv
    rwa [ev_el, map_zero] at h1
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hv2)
  exact not_two_mul r' (by rw [← hr']; exact hr1)

theorem main_proof :
    (¬ ∀ (X : Scheme.{0}) (G : GroupSchemeOver X) (S : (Over X)ᵒᵖ ⥤ Type)
        (_ : Presieve.IsSheaf (fppfOver X) S) (a : ActionOn G S),
        Presieve.IsSheaf (fppfOver X) (orbitPresheaf a)) ∧
    (¬ ∀ (X : Scheme.{0}) (G : GroupSchemeOver X) (S : (Over X)ᵒᵖ ⥤ Type)
        (_ : Presieve.IsSheaf (fppfOver X) S) (a : ActionOn G S)
        (T : (Over X)ᵒᵖ ⥤ Type) (q : S ⟶ T),
        IsQuotientSheaf a T q → T.IsRepresentable → S.IsRepresentable) :=
  ⟨fun h => part1 (h X1 (Ga X1) (O X1) (O_sheaf X1) a1),
   fun h => part2 (h X0 (Ga X0) SF SF_sheaf a2 T0 q0 quot inferInstance)⟩

end OMA.mo_300668_proof

theorem OMA.solution : type_of% @OMA.S_mo_300668.main := @OMA.mo_300668_proof.main_proof
