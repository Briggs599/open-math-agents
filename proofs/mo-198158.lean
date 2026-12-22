import OMAStatements.S_mo_198158
import Mathlib

namespace OMA.Loc198158

open CategoryTheory Limits Opposite

theorem t0_equiv_of_ker {R V A B : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (a : V →ₗ[R] A) (b : V →ₗ[R] B) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : LinearMap.ker a = LinearMap.ker b) :
    ∃ e : A ≃ₗ[R] B, ∀ v, e (a v) = b v := by
  refine ⟨((a.quotKerEquivOfSurjective ha).symm.trans (Submodule.quotEquivOfEq _ _ h)).trans
    (b.quotKerEquivOfSurjective hb), fun v => ?_⟩
  have h1 : (a.quotKerEquivOfSurjective ha).symm (a v) = Submodule.Quotient.mk v := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1]
  rfl

section old

variable {R : Type} [CommRing R]

noncomputable abbrev t0G (M : ModuleCat.{0} R) : ModuleCat.{0} R ⥤ (ModuleCat.{0} R)ᵒᵖ :=
  ((linearYoneda R (ModuleCat.{0} R)).obj M).rightOp

noncomputable abbrev t0Old (X M : ModuleCat.{0} R) (i : ℕ) : ModuleCat.{0} R :=
  ((_root_.Ext R (ModuleCat.{0} R) i).obj (op X)).obj M

variable {X X' : ModuleCat.{0} R}

noncomputable abbrev t0K (P : ProjectiveResolution X) (M : ModuleCat.{0} R) :
    ChainComplex (ModuleCat.{0} R)ᵒᵖ ℕ :=
  ((t0G M).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex

noncomputable def t0V (P : ProjectiveResolution X) (M : ModuleCat.{0} R) (i : ℕ) :
    ModuleCat.{0} R :=
  unop ((t0K P M).opcycles i)

noncomputable def t0inc (P : ProjectiveResolution X) (M : ModuleCat.{0} R) (i : ℕ) :
    t0V P M i →ₗ[R] (P.complex.X i ⟶ M) :=
  ModuleCat.Hom.hom ((t0K P M).pOpcycles i).unop

noncomputable def t0cm (P : ProjectiveResolution X) (M : ModuleCat.{0} R) (i : ℕ) :
    ((t0G M).leftDerived i).obj X ⟶ (t0K P M).opcycles i :=
  (P.isoLeftDerivedObj (t0G M) i).hom ≫ (t0K P M).homologyι i

noncomputable def t0c (P : ProjectiveResolution X) (M : ModuleCat.{0} R) (i : ℕ) :
    t0V P M i →ₗ[R] t0Old X M i :=
  ModuleCat.Hom.hom (t0cm P M i).unop

theorem t0inc_cocycle (P : ProjectiveResolution X) (M : ModuleCat.{0} R) (i : ℕ)
    (v : t0V P M i) : P.complex.d (i + 1) i ≫ t0inc P M i v = 0 := by
  have h : (t0K P M).d (i + 1) i ≫ (t0K P M).pOpcycles i = 0 :=
    HomologicalComplex.d_pOpcycles _ _ _
  have h2 := congrArg Quiver.Hom.unop h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) v

theorem t0inc_inj (P : ProjectiveResolution X) (M : ModuleCat.{0} R) (i : ℕ) :
    Function.Injective (t0inc P M i) := by
  have : Mono ((t0K P M).pOpcycles i).unop := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

theorem t0inc_surj (P : ProjectiveResolution X) (M : ModuleCat.{0} R) (i : ℕ)
    (f : P.complex.X i ⟶ M) (hf : P.complex.d (i + 1) i ≫ f = 0) :
    ∃ v, t0inc P M i v = f := by
  let s : ModuleCat.of R R ⟶ ModuleCat.of R (P.complex.X i ⟶ M) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R (P.complex.X i ⟶ M) f)
  let s' : (t0K P M).X i ⟶ op (ModuleCat.of R R) := s.op
  have hk : (t0K P M).d (i + 1) i ≫ s' = 0 := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change P.complex.d (i + 1) i ≫ (r • f) = 0
    rw [Linear.comp_smul, hf, smul_zero]
  let D := (t0K P M).descOpcycles s' (i + 1) (by simp) hk
  have hD : (t0K P M).pOpcycles i ≫ D = s' := HomologicalComplex.p_descOpcycles _ _ _ _ _
  refine ⟨ModuleCat.Hom.hom D.unop (1 : R), ?_⟩
  have h2 := congrArg Quiver.Hom.unop hD
  have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) (1 : R)
  refine Eq.trans h3 ?_
  change (1 : R) • f = f
  rw [one_smul]

theorem t0c_surj (P : ProjectiveResolution X) (M : ModuleCat.{0} R) (i : ℕ) :
    Function.Surjective (t0c P M i) := by
  have h2 : Mono (P.isoLeftDerivedObj (t0G M) i).hom := inferInstance
  have h3 : Mono ((t0K P M).homologyι i) := inferInstance
  have h1 : Mono (t0cm P M i) := by
    unfold t0cm
    exact @mono_comp _ _ _ _ _ _ h2 _ h3
  have : Epi (t0cm P M i).unop := inferInstance
  exact (ModuleCat.epi_iff_surjective _).1 this

theorem t0c_ker_succ (P : ProjectiveResolution X) (M : ModuleCat.{0} R) (p : ℕ)
    (v : t0V P M (p + 1)) :
    t0c P M (p + 1) v = 0 ↔
      ∃ g : P.complex.X p ⟶ M, P.complex.d (p + 1) p ≫ g = t0inc P M (p + 1) v := by
  let K := t0K P M
  have hp : K.pOpcycles (p + 1) ≫ K.fromOpcycles (p + 1) p = K.d (p + 1) p :=
    HomologicalComplex.p_fromOpcycles _ _ _
  have hp2 := congrArg Quiver.Hom.unop hp
  let S : ShortComplex (ModuleCat.{0} R)ᵒᵖ :=
    ShortComplex.mk (K.homologyι (p + 1)) (K.fromOpcycles (p + 1) p)
      (K.homologyι_comp_fromOpcycles (p + 1) p)
  have hS : S.Exact := S.exact_of_f_is_kernel (K.homologyIsKernel (p + 1) p (by simp))
  have hS2 := (ShortComplex.moduleCat_exact_iff _).1 hS.unop
  constructor
  · intro hv
    have hi : Function.Injective
        (ModuleCat.Hom.hom (P.isoLeftDerivedObj (t0G M) (p + 1)).hom.unop) := by
      have : Mono (P.isoLeftDerivedObj (t0G M) (p + 1)).hom.unop := inferInstance
      exact (ModuleCat.mono_iff_injective _).1 this
    have h0 : ModuleCat.Hom.hom (K.homologyι (p + 1)).unop v = 0 := by
      apply hi
      exact hv.trans (map_zero _).symm
    obtain ⟨g, hg⟩ := hS2 v h0
    refine ⟨g, ?_⟩
    have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hp2) g
    refine Eq.trans h3.symm ?_
    exact congrArg (t0inc P M (p + 1)) hg
  · rintro ⟨g, hg⟩
    have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hp2) g
    have h4 : ModuleCat.Hom.hom (K.fromOpcycles (p + 1) p).unop g = v := by
      apply t0inc_inj P M (p + 1)
      exact Eq.trans h3 hg
    have h5 := congrArg Quiver.Hom.unop (K.homologyι_comp_fromOpcycles (p + 1) p)
    have h6 : ModuleCat.Hom.hom (K.homologyι (p + 1)).unop
        (ModuleCat.Hom.hom (K.fromOpcycles (p + 1) p).unop g) = 0 :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h5) g
    rw [h4] at h6
    have h7 := congrArg (ModuleCat.Hom.hom (P.isoLeftDerivedObj (t0G M) (p + 1)).hom.unop) h6
    exact h7.trans (map_zero _)

theorem t0c_inj_zero (P : ProjectiveResolution X) (M : ModuleCat.{0} R) :
    Function.Injective (t0c P M 0) := by
  have h0 : IsIso ((t0K P M).homologyι 0) := inferInstance
  have h1 : IsIso (t0cm P M 0) := by
    unfold t0cm
    exact IsIso.comp_isIso' inferInstance h0
  have : Mono (t0cm P M 0).unop := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

noncomputable def t0Vmap {P' : ProjectiveResolution X'} {P : ProjectiveResolution X}
    (φ : P'.complex ⟶ P.complex) (M : ModuleCat.{0} R) (i : ℕ) :
    t0V P M i →ₗ[R] t0V P' M i :=
  ModuleCat.Hom.hom (HomologicalComplex.opcyclesMap
    (((t0G M).mapHomologicalComplex (ComplexShape.down ℕ)).map φ) i).unop

theorem t0Vmap_inc {P' : ProjectiveResolution X'} {P : ProjectiveResolution X}
    (φ : P'.complex ⟶ P.complex) (M : ModuleCat.{0} R) (i : ℕ) (v : t0V P M i) :
    t0inc P' M i (t0Vmap φ M i v) = φ.f i ≫ t0inc P M i v := by
  have h := congrArg Quiver.Hom.unop (HomologicalComplex.p_opcyclesMap
    (((t0G M).mapHomologicalComplex (ComplexShape.down ℕ)).map φ) i)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) v

theorem t0c_nat {P' : ProjectiveResolution X'} {P : ProjectiveResolution X} (f : X' ⟶ X)
    (φ : P'.complex ⟶ P.complex) (comm : φ.f 0 ≫ P.π.f 0 = P'.π.f 0 ≫ f)
    (M : ModuleCat.{0} R) (i : ℕ) (v : t0V P M i) :
    ModuleCat.Hom.hom (((_root_.Ext R (ModuleCat.{0} R) i).map f.op).app M) (t0c P M i v) =
      t0c P' M i (t0Vmap φ M i v) := by
  have h1 := ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P' P φ comm (t0G M) i
  have h2 := HomologicalComplex.homologyι_naturality
    (((t0G M).mapHomologicalComplex (ComplexShape.down ℕ)).map φ) i
  have h3 : ((t0G M).leftDerived i).map f ≫ t0cm P M i =
      t0cm P' M i ≫ HomologicalComplex.opcyclesMap
        (((t0G M).mapHomologicalComplex (ComplexShape.down ℕ)).map φ) i := by
    unfold t0cm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun t => t ≫ (t0K P M).homologyι i) h1).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (fun t => (P'.isoLeftDerivedObj (t0G M) i).hom ≫ t) h2
  have h4 := congrArg Quiver.Hom.unop h3
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h4) v

end old

section new

open CochainComplex HomComplex

variable {R : Type} [CommRing R] {X X' : ModuleCat.{0} R}

theorem t0extMk_congr (P : ProjectiveResolution X) {M : ModuleCat.{0} R} {i : ℕ}
    {f g : P.complex.X i ⟶ M} (h : f = g) (hf : P.complex.d (i + 1) i ≫ f = 0)
    (hg : P.complex.d (i + 1) i ≫ g = 0) :
    (P.extMk f (i + 1) rfl hf : Abelian.Ext.{0} X M i) = P.extMk g (i + 1) rfl hg := by
  subst h
  rfl

noncomputable def t0x (P : ProjectiveResolution X) (M : ModuleCat.{0} R) (i : ℕ) :
    t0V P M i →ₗ[R] Abelian.Ext.{0} X M i where
  toFun v := P.extMk (t0inc P M i v) (i + 1) rfl (t0inc_cocycle P M i v)
  map_add' u v := by
    rw [ProjectiveResolution.add_extMk]
    exact t0extMk_congr P (map_add _ _ _) _ _
  map_smul' r v := by
    rw [RingHom.id_apply, Abelian.Ext.smul_eq_comp_mk₀, ProjectiveResolution.extMk_comp_mk₀]
    refine t0extMk_congr P ?_ _ _
    rw [map_smul, Linear.comp_smul, Category.comp_id]

theorem t0x_surj (P : ProjectiveResolution X) (M : ModuleCat.{0} R) (i : ℕ) :
    Function.Surjective (t0x P M i) := by
  intro e
  obtain ⟨f, hf, rfl⟩ := P.extMk_surjective e (i + 1) rfl
  obtain ⟨v, rfl⟩ := t0inc_surj P M i f hf
  exact ⟨v, rfl⟩

theorem t0x_ker_succ (P : ProjectiveResolution X) (M : ModuleCat.{0} R) (p : ℕ)
    (v : t0V P M (p + 1)) :
    t0x P M (p + 1) v = 0 ↔
      ∃ g : P.complex.X p ⟶ M, P.complex.d (p + 1) p ≫ g = t0inc P M (p + 1) v :=
  P.extMk_eq_zero_iff (t0inc P M (p + 1) v) (p + 1 + 1) rfl (t0inc_cocycle P M (p + 1) v) p rfl

theorem t0extMk_zero_inj (P : ProjectiveResolution X) (M : ModuleCat.{0} R)
    (f : P.complex.X 0 ⟶ M) (hf : P.complex.d (0 + 1) 0 ≫ f = 0)
    (h : (P.extMk f (0 + 1) rfl hf : Abelian.Ext.{0} X M 0) = 0) : f = 0 := by
  rw [← P.extEquivCohomologyClass.apply_eq_iff_eq,
    ProjectiveResolution.extEquivCohomologyClass_extMk,
    ProjectiveResolution.extEquivCohomologyClass_zero, CohomologyClass.mk_eq_zero_iff,
    Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ 1 (by simp)] at h
  obtain ⟨g, hg⟩ := h
  have hg0 : g = 0 := (CochainComplex.isZero_of_isStrictlyLE P.cochainComplex 0 1
    (by norm_num)).eq_of_src g 0
  rw [hg0, comp_zero] at hg
  rw [← cancel_epi (P.cochainComplexXIso (-((0 : ℕ) : ℤ)) 0 rfl).hom, comp_zero]
  exact hg.symm

theorem t0x_nat {P' : ProjectiveResolution X'} {P : ProjectiveResolution X} (f : X' ⟶ X)
    (φ : ProjectiveResolution.Hom P' P f) (M : ModuleCat.{0} R) (i : ℕ) (v : t0V P M i) :
    (Abelian.Ext.mk₀ f).comp (t0x P M i v) (zero_add i) =
      t0x P' M i (t0Vmap φ.hom M i v) := by
  refine (ProjectiveResolution.mk₀_comp_extMk (t0inc P M i v) (i + 1) rfl
    (t0inc_cocycle P M i v) φ).trans ?_
  have h1 := t0inc_cocycle P' M i (t0Vmap φ.hom M i v)
  have h2 := t0Vmap_inc φ.hom M i v
  exact t0extMk_congr P' h2.symm (by rw [← h2]; exact h1) h1

theorem t0cmp (X M : ModuleCat.{0} R) (i : ℕ) :
    ∃ e : t0Old X M i ≃ₗ[R] Abelian.Ext.{0} X M i,
      ∀ v, e (t0c (projectiveResolution X) M i v) = t0x (projectiveResolution X) M i v := by
  refine t0_equiv_of_ker _ _ (t0c_surj _ M i) (t0x_surj _ M i) ?_
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  cases i with
  | zero =>
    constructor
    · intro h
      have : v = 0 := t0c_inj_zero _ M (h.trans (map_zero _).symm)
      rw [this, map_zero]
    · intro h
      have h1 := t0extMk_zero_inj _ M _ (t0inc_cocycle _ M 0 v) h
      have : v = 0 := t0inc_inj _ M 0 (h1.trans (map_zero _).symm)
      rw [this, map_zero]
  | succ p => rw [t0c_ker_succ, t0x_ker_succ]

noncomputable def t0e (X M : ModuleCat.{0} R) (i : ℕ) :
    t0Old X M i ≃ₗ[R] Abelian.Ext.{0} X M i := (t0cmp X M i).choose

theorem t0e_nat (f : X' ⟶ X) (M : ModuleCat.{0} R) (i : ℕ) (x : t0Old X M i) :
    t0e X' M i (ModuleCat.Hom.hom (((_root_.Ext R (ModuleCat.{0} R) i).map f.op).app M) x) =
      (Abelian.Ext.mk₀ f).comp (t0e X M i x) (zero_add i) := by
  let P' := projectiveResolution X'
  let P := projectiveResolution X
  have hl := ProjectiveResolution.lift_commutes f P' P
  let φ : ProjectiveResolution.Hom P' P f :=
    ⟨ProjectiveResolution.lift f P' P, HomologicalComplex.congr_hom hl 0⟩
  obtain ⟨v, rfl⟩ := t0c_surj P M i x
  rw [t0c_nat f φ.hom (ProjectiveResolution.lift_commutes_zero f P' P) M i v]
  refine ((t0cmp X' M i).choose_spec _).trans ?_
  refine (t0x_nat f φ M i v).symm.trans ?_
  exact congrArg (fun t => (Abelian.Ext.mk₀ f).comp t (zero_add i))
    ((t0cmp X M i).choose_spec v).symm

end new

section interface

variable {R : Type} [CommRing R]

noncomputable abbrev t0Q (I : Ideal R) (n : ℕ) : ModuleCat.{0} R := ModuleCat.of R (R ⧸ I ^ n)

noncomputable def t0tr (I : Ideal R) {n N : ℕ} (h : n ≤ N) : t0Q I N ⟶ t0Q I n :=
  ModuleCat.ofHom (Submodule.mapQ (I ^ N) (I ^ n) LinearMap.id (Ideal.pow_le_pow_right h))

theorem t0colim (F : (ℕᵒᵖ)ᵒᵖ ⥤ ModuleCat.{0} R) (c : Cocone F) (hc : IsColimit c) :
    (∀ x : c.pt, ∃ (n : ℕ) (y : F.obj (op (op n))),
      ModuleCat.Hom.hom (c.ι.app (op (op n))) y = x) ∧
    (∀ (n N : ℕ) (h : n ≤ N) (y : F.obj (op (op n))),
      ModuleCat.Hom.hom (c.ι.app (op (op N)))
        (ModuleCat.Hom.hom (F.map ((homOfLE h).op.op : op (op n) ⟶ op (op N))) y) =
        ModuleCat.Hom.hom (c.ι.app (op (op n))) y) ∧
    ∀ (n : ℕ) (y : F.obj (op (op n))), ModuleCat.Hom.hom (c.ι.app (op (op n))) y = 0 →
      ∃ (N : ℕ) (h : n ≤ N),
        ModuleCat.Hom.hom (F.map ((homOfLE h).op.op : op (op n) ⟶ op (op N))) y = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨⟨⟨n⟩⟩, y, hy⟩ := Concrete.isColimit_exists_rep F hc x
    exact ⟨n, y, hy⟩
  · intro n N h y
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (c.w ((homOfLE h).op.op : op (op n) ⟶ op (op N)))) y
  · intro n y hy
    have h0 : c.ι.app (op (op n)) y = c.ι.app (op (op n)) (0 : F.obj (op (op n))) :=
      hy.trans (map_zero (ModuleCat.Hom.hom (c.ι.app (op (op n))))).symm
    obtain ⟨⟨⟨N⟩⟩, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq F hc y
      (0 : F.obj (op (op n))) h0
    refine ⟨N, leOfHom f.unop.unop, ?_⟩
    refine Eq.trans hfg ?_
    exact map_zero (ModuleCat.Hom.hom (F.map g))

noncomputable def t0F (I : Ideal R) (M : ModuleCat.{0} R) (i : ℕ) :
    (ℕᵒᵖ)ᵒᵖ ⥤ ModuleCat.{0} R :=
  localCohomology.diagram (localCohomology.idealPowersDiagram I) i ⋙
    (evaluation (ModuleCat.{0} R) (ModuleCat.{0} R)).obj M

theorem t0cocone (I : Ideal R) (M : ModuleCat.{0} R) (i : ℕ) :
    ∃ c : Cocone (t0F I M i), Nonempty (IsColimit c) ∧ c.pt = (localCohomology I i).obj M :=
  ⟨((evaluation (ModuleCat.{0} R) (ModuleCat.{0} R)).obj M).mapCocone
      (colimit.cocone (localCohomology.diagram (localCohomology.idealPowersDiagram I) i)),
    ⟨isColimitOfPreserves _ (colimit.isColimit _)⟩, rfl⟩

theorem t0Fmap (I : Ideal R) (M : ModuleCat.{0} R) (i : ℕ) {n N : ℕ} (h : n ≤ N) :
    (t0F I M i).map ((homOfLE h).op.op : op (op n) ⟶ op (op N)) =
      ((_root_.Ext R (ModuleCat.{0} R) i).map (t0tr I h).op).app M := rfl

noncomputable def t0e' (I : Ideal R) (M : ModuleCat.{0} R) (i n : ℕ) :
    (t0F I M i).obj (op (op n)) ≃ₗ[R] Abelian.Ext.{0} (t0Q I n) M i :=
  t0e (t0Q I n) M i

theorem t0e'_nat (I : Ideal R) (M : ModuleCat.{0} R) (i : ℕ) {n N : ℕ} (h : n ≤ N)
    (y : (t0F I M i).obj (op (op n))) :
    t0e' I M i N (ModuleCat.Hom.hom
      ((t0F I M i).map ((homOfLE h).op.op : op (op n) ⟶ op (op N))) y) =
      (Abelian.Ext.mk₀ (t0tr I h)).comp (t0e' I M i n y) (zero_add i) :=
  t0e_nat (t0tr I h) M i y

theorem t0interface (I : Ideal R) (M : ModuleCat.{0} R) (i : ℕ) :
    ∃ j : ∀ n : ℕ, Abelian.Ext.{0} (t0Q I n) M i →ₗ[R] ((localCohomology I i).obj M),
      (∀ h, ∃ n e, j n e = h) ∧
      (∀ (n : ℕ) (e : Abelian.Ext.{0} (t0Q I n) M i) (N : ℕ) (h : n ≤ N),
        j N ((Abelian.Ext.mk₀ (t0tr I h)).comp e (zero_add i)) = j n e) ∧
      ∀ (n : ℕ) (e : Abelian.Ext.{0} (t0Q I n) M i), j n e = 0 →
        ∃ (N : ℕ) (h : n ≤ N), (Abelian.Ext.mk₀ (t0tr I h)).comp e (zero_add i) = 0 := by
  obtain ⟨c, ⟨hc⟩, hpt⟩ := t0cocone I M i
  obtain ⟨k1, k2, k3⟩ := t0colim _ c hc
  rw [← hpt]
  clear hpt hc
  refine ⟨fun n => (ModuleCat.Hom.hom (c.ι.app (op (op n)))).comp
    (t0e' I M i n).symm.toLinearMap, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨n, y, hy⟩ := k1 h
    refine ⟨n, t0e' I M i n y, ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hy
  · intro n e N h
    obtain ⟨y, rfl⟩ := (t0e' I M i n).surjective e
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, ← t0e'_nat, LinearEquiv.symm_apply_apply]
    exact k2 n N h y
  · intro n e he
    obtain ⟨y, rfl⟩ := (t0e' I M i n).surjective e
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at he
    obtain ⟨N, h, hN⟩ := k3 n y he
    refine ⟨N, h, ?_⟩
    rw [← t0e'_nat, hN, map_zero]

end interface

section general

variable {R : Type} [CommRing R]

theorem t0dies_ses {S' S : ShortComplex (ModuleCat.{0} R)} (hS' : S'.ShortExact)
    (hS : S.ShortExact) (φ : S' ⟶ S) (T : ModuleCat.{0} R) {i n : ℕ} (h : 1 + i = n)
    (κ : Abelian.Ext.{0} S.X₁ T i)
    (hκ : (Abelian.Ext.mk₀ φ.τ₁).comp κ (zero_add i) = 0) :
    (Abelian.Ext.mk₀ φ.τ₃).comp (hS.extClass.comp κ h) (zero_add n) = 0 := by
  have h1 := ShortComplex.ShortExact.extClass_naturality hS' hS φ
  rw [← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ φ.τ₃) hS.extClass κ (zero_add 1) h
    (by omega), ← h1, Abelian.Ext.comp_assoc_of_second_deg_zero, hκ, Abelian.Ext.comp_zero]

theorem t0M1aux [IsNoetherianRing R] (m : Ideal R) (T : ModuleCat.{0} R)
    (hT : ∀ r ∈ m, ∀ t : T, r • t = 0) (i : ℕ) :
    ∀ (A : ModuleCat.{0} R) [Module.Finite R A] (e : Abelian.Ext.{0} A T i),
      ∃ j : ℕ, ∀ (B : ModuleCat.{0} R) (f : B →ₗ[R] A),
        (∀ b, f b ∈ (m ^ j • ⊤ : Submodule R A)) →
          (Abelian.Ext.mk₀ (ModuleCat.ofHom f : B ⟶ A)).comp e (zero_add i) = 0 := by
  induction i with
  | zero =>
    intro A _ e
    obtain ⟨g, rfl⟩ := (Abelian.Ext.mk₀_bijective A T).2 e
    refine ⟨1, fun B f hf => ?_⟩
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_eq_zero_iff]
    have h1 : (m ^ 1 • ⊤ : Submodule R A) ≤ LinearMap.ker (ModuleCat.Hom.hom g) := by
      rw [pow_one]
      refine Submodule.smul_le.2 fun r hr y _ => ?_
      rw [LinearMap.mem_ker, map_smul]
      exact hT r hr _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change ModuleCat.Hom.hom g (f b) = 0
    exact h1 (hf b)
  | succ i ih =>
    intro A _ e
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R A
    let K : Submodule R (Fin n → R) := LinearMap.ker p
    let S : ShortComplex (ModuleCat.{0} R) := p.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hp
    have hproj : Projective S.X₂ :=
      (IsProjective.iff_projective (Fin n → R)).1 inferInstance
    obtain ⟨κ, hκ⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS T e
      (Abelian.Ext.eq_zero_of_projective _) (add_comm 1 i)
    have hKf : Module.Finite R (ModuleCat.of R K) := Module.IsNoetherian.finite R K
    obtain ⟨j, hj⟩ := ih (ModuleCat.of R K) κ
    obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul m K
    refine ⟨j + k, fun B f hf => ?_⟩
    have hy : ∀ b : B, ∃ y ∈ (m ^ (j + k) • ⊤ : Submodule R (Fin n → R)), p y = f b := by
      intro b
      have h1 : (m ^ (j + k) • ⊤ : Submodule R (Fin n → R)).map p = m ^ (j + k) • ⊤ := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 hp]
      exact Submodule.mem_map.1 (h1.ge (hf b))
    choose y hy1 hy2 using hy
    let q : (B →₀ R) →ₗ[R] B := Finsupp.linearCombination R (fun b : B => b)
    have hq : Function.Surjective q := by
      intro b
      refine ⟨Finsupp.single b 1, ?_⟩
      change Finsupp.linearCombination R (fun b : B => b) (Finsupp.single b 1) = b
      rw [Finsupp.linearCombination_single, one_smul]
    let F : (B →₀ R) →ₗ[R] (Fin n → R) := Finsupp.linearCombination R y
    have hF : ∀ g, F g ∈ (m ^ (j + k) • ⊤ : Submodule R (Fin n → R)) := by
      intro g
      change Finsupp.linearCombination R y g ∈ _
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hy1 b)
    have hpF : ∀ g, p (F g) = f (q g) := by
      intro g
      have h1 : p.comp F = f.comp q := by
        apply Finsupp.lhom_ext
        intro b r
        change p (Finsupp.linearCombination R y (Finsupp.single b r)) =
          f (Finsupp.linearCombination R (fun b : B => b) (Finsupp.single b r))
        rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul,
          map_smul, hy2]
      exact LinearMap.congr_fun h1 g
    let K' : Submodule R (B →₀ R) := LinearMap.ker q
    let S' : ShortComplex (ModuleCat.{0} R) := q.shortComplexKer
    have hS' : S'.ShortExact := LinearMap.shortExact_shortComplexKer hq
    have hFK : ∀ g : K', F g.1 ∈ K := by
      intro g
      rw [LinearMap.mem_ker, hpF, LinearMap.mem_ker.1 g.2, map_zero]
    let a : K' →ₗ[R] K := LinearMap.codRestrict K (F.comp K'.subtype) hFK
    have ha : ∀ g : K', a g ∈ (m ^ j • ⊤ : Submodule R K) := by
      intro g
      have h1 : F g.1 ∈ (m ^ (j + k) • ⊤ ⊓ K : Submodule R (Fin n → R)) := ⟨hF _, hFK g⟩
      rw [hk (j + k) (Nat.le_add_left k j), Nat.add_sub_cancel] at h1
      have h2 : (m ^ j • (m ^ k • ⊤ ⊓ K) : Submodule R (Fin n → R)) ≤
          (m ^ j • ⊤ : Submodule R K).map K.subtype := by
        rw [Submodule.map_smul'', Submodule.map_subtype_top]
        exact Submodule.smul_mono le_rfl inf_le_right
      obtain ⟨z, hz, hz2⟩ := Submodule.mem_map.1 (h2 h1)
      have h3 : z = a g := Subtype.ext hz2
      rw [← h3]
      exact hz
    let φ : S' ⟶ S := ShortComplex.homMk (ModuleCat.ofHom a) (ModuleCat.ofHom F)
      (ModuleCat.ofHom f) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        rfl) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        exact hpF g)
    have hfin := t0dies_ses hS' hS φ T (add_comm 1 i) κ (hj (ModuleCat.of R K') a ha)
    rw [hκ] at hfin
    exact hfin

noncomputable def t0S (m : Ideal R) (k : ℕ) : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk (ModuleCat.ofHom (Submodule.subtype (m ^ k)) :
      ModuleCat.of R (m ^ k : Ideal R) ⟶ ModuleCat.of R R)
    (ModuleCat.ofHom (Submodule.mkQ (m ^ k)) : ModuleCat.of R R ⟶ t0Q m k)
    (ModuleCat.hom_ext (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 x.2))

theorem t0S_exact (m : Ideal R) (k : ℕ) : (t0S m k).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ (m ^ k))
    (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)

theorem t0S_proj (m : Ideal R) (k : ℕ) : Projective (t0S m k).X₂ :=
  (IsProjective.iff_projective R).1 inferInstance

noncomputable def t0Smap (m : Ideal R) {k l : ℕ} (h : k ≤ l) : t0S m l ⟶ t0S m k :=
  ShortComplex.homMk
    (ModuleCat.ofHom (Submodule.inclusion (Ideal.pow_le_pow_right h)))
    (𝟙 _) (t0tr m h)
    (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
    (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

theorem t0Smap_small (m : Ideal R) (n j : ℕ) (g : (t0S m (n + j)).X₁) :
    ModuleCat.Hom.hom (t0Smap m (Nat.le_add_right n j)).τ₁ g ∈
      (m ^ j • ⊤ : Submodule R ↥(m ^ n : Ideal R)) := by
  have h1 : (m ^ j • ⊤ : Submodule R ↥(m ^ n : Ideal R)).map
      (Submodule.subtype (m ^ n : Ideal R)) = (m ^ (n + j) : Ideal R) := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top, Ideal.smul_eq_mul, add_comm n j,
      pow_add]
  let g' : ↥(m ^ (n + j) : Ideal R) := g
  have h2 : g'.1 ∈ (m ^ (n + j) : Ideal R) := g'.2
  obtain ⟨z, hz, hz2⟩ := Submodule.mem_map.1 (h1.ge h2)
  have h3 : z = ModuleCat.Hom.hom (t0Smap m (Nat.le_add_right n j)).τ₁ g := Subtype.ext hz2
  rw [← h3]
  exact hz

theorem t0M1 [IsNoetherianRing R] (m : Ideal R) (T : ModuleCat.{0} R)
    (hT : ∀ r ∈ m, ∀ t : T, r • t = 0) (i n : ℕ) (e : Abelian.Ext.{0} (t0Q m n) T (i + 1)) :
    ∃ (N : ℕ) (h : n ≤ N), (Abelian.Ext.mk₀ (t0tr m h)).comp e (zero_add (i + 1)) = 0 := by
  have hproj := t0S_proj m n
  obtain ⟨κ, hκ⟩ := Abelian.Ext.contravariant_sequence_exact₃ (t0S_exact m n) T e
    (Abelian.Ext.eq_zero_of_projective _) (add_comm 1 i)
  have hKf : Module.Finite R (t0S m n).X₁ := Module.IsNoetherian.finite R (m ^ n : Ideal R)
  obtain ⟨j, hj⟩ := t0M1aux m T hT i (t0S m n).X₁ κ
  have hfin := t0dies_ses (t0S_exact m (n + j)) (t0S_exact m n) (t0Smap m (Nat.le_add_right n j))
    T (add_comm 1 i) κ (hj _ _ (t0Smap_small m n j))
  rw [hκ] at hfin
  exact ⟨n + j, Nat.le_add_right n j, hfin⟩

theorem t0kill (E M : ModuleCat.{0} R) (i : ℕ) (s : R) (hs : ∀ t : E, s • t = 0)
    (e : Abelian.Ext.{0} E M i) : s • e = 0 := by
  have h0 : s • 𝟙 E = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    exact hs t
  have h1 : (Abelian.Ext.mk₀ (s • 𝟙 E)).comp e (zero_add i) = s • e := by
    rw [Abelian.Ext.mk₀_smul, Abelian.Ext.smul_comp, Abelian.Ext.mk₀_id_comp]
  rw [← h1, h0, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]

noncomputable abbrev t0D (P : Ideal R) : ModuleCat.{0} R := ModuleCat.of R (R ⧸ P)

theorem t0shift {P Q : Ideal R} {r : R} (hQ : Q = P ⊔ Ideal.span {r})
    (hr : ∀ s, r * s ∈ P → s ∈ P) :
    ∃ δ : Abelian.Ext.{0} (t0D Q) (t0D P) 1,
      (∀ (E : ModuleCat.{0} R) (i : ℕ) (e : Abelian.Ext.{0} E (t0D P) (i + 1)), r • e = 0 →
        ∃ e' : Abelian.Ext.{0} E (t0D Q) i, e'.comp δ rfl = e) ∧
      (∀ (E : ModuleCat.{0} R) (i : ℕ) (e' : Abelian.Ext.{0} E (t0D Q) i),
        e'.comp δ (rfl : i + 1 = i + 1) = 0 →
          ∃ (g : t0D P ⟶ t0D Q) (e : Abelian.Ext.{0} E (t0D P) i),
            e.comp (Abelian.Ext.mk₀ g) (add_zero i) = e') ∧
      ∀ (E : ModuleCat.{0} R) (e : Abelian.Ext.{0} E (t0D P) 0), r • e = 0 → e = 0 := by
  have hPQ : P ≤ Q := hQ ▸ le_sup_left
  have hrQ : r ∈ Q := by
    rw [hQ]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self r)
  let f : (R ⧸ P) →ₗ[R] (R ⧸ P) := r • LinearMap.id
  let g : (R ⧸ P) →ₗ[R] (R ⧸ Q) := Submodule.mapQ P Q LinearMap.id hPQ
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective P z
    have h1 : P.mkQ (r * s) = 0 := hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1 ⊢
    exact hr s h1
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective Q z
    exact ⟨P.mkQ s, rfl⟩
  have hex : Function.Exact f g := by
    intro z
    obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective P z
    constructor
    · intro hz
      have h1 : Q.mkQ s = 0 := hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hQ] at h1
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h1
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hv
      refine ⟨P.mkQ t, ?_⟩
      change P.mkQ (r * t) = P.mkQ s
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have h2 : r * t - s = -u := by
        rw [← huv, ← ht]
        ring
      rw [h2]
      exact P.neg_mem hu
    · rintro ⟨w, hw⟩
      obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective P w
      have h1 : g (P.mkQ (r * t)) = g (P.mkQ s) := congrArg g hw
      rw [← h1]
      change Q.mkQ (r * t) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Q.mul_mem_right t hrQ
  let S : ShortComplex (ModuleCat.{0} R) :=
    ModuleCat.shortComplexOfCompEqZero f g hex.linearMap_comp_eq_zero
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex hf hg
  have hfe : ∀ (E : ModuleCat.{0} R) (i : ℕ) (e : Abelian.Ext.{0} E (t0D P) i),
      e.comp (Abelian.Ext.mk₀ S.f) (add_zero i) = r • e := fun E i e =>
    (Abelian.Ext.smul_eq_comp_mk₀ e r).symm
  refine ⟨hS.extClass, ?_, ?_, ?_⟩
  · intro E i e he
    exact Abelian.Ext.covariant_sequence_exact₁ E hS e ((hfe E (i + 1) e).trans he) rfl
  · intro E i e' he'
    obtain ⟨e, he⟩ := Abelian.Ext.covariant_sequence_exact₃ E hS e' rfl he'
    exact ⟨S.g, e, he⟩
  · intro E e he
    have h1 := Abelian.Ext.postcomp_mk₀_injective_of_mono E S.f (hf := hS.mono_f)
    apply h1
    refine Eq.trans ((hfe E 0 e).trans he) ?_
    exact (map_zero _).symm

theorem t0unif (H : Type) [AddCommGroup H] [Module R H] [Module.Finite R H] (c : R)
    (h : ∀ x : H, ∃ n : ℕ, c ^ n • x = 0) : ∃ M : ℕ, ∀ x : H, c ^ M • x = 0 := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R H).FG)
  choose n hn using h
  refine ⟨s.sup n, fun x => ?_⟩
  have h1 : (⊤ : Submodule R H) ≤ LinearMap.ker (LinearMap.lsmul R H (c ^ s.sup n)) := by
    rw [← hs, Submodule.span_le]
    intro z hz
    change c ^ s.sup n • z = 0
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) hz)
    rw [hd, add_comm, pow_add, mul_smul, hn, smul_zero]
  exact h1 (Submodule.mem_top (x := x))

end general

section core

variable {R : Type} [CommRing R]

theorem t0tr_tr (m : Ideal R) {n N L : ℕ} (h : n ≤ N) (h' : N ≤ L) :
    t0tr m h' ≫ t0tr m h = t0tr m (h.trans h') := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective (m ^ L) z
  rfl

noncomputable def t0pr (m J : Ideal R) {n : ℕ} (h : m ^ n ≤ J) : t0Q m n ⟶ t0D J :=
  ModuleCat.ofHom (Submodule.mapQ (m ^ n) J LinearMap.id h)

theorem t0core [IsNoetherianRing R] [IsLocalRing R] (x a b c : R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {x, a, b, c}) (hx0 : x ≠ 0)
    (hxm : ∀ r ∈ IsLocalRing.maximalIdeal R, r * x = 0)
    (p0 p1 p2 : Ideal R) (h0 : p0 = Ideal.span {x}) (h1 : p1 = p0 ⊔ Ideal.span {a})
    (h2 : p2 = p1 ⊔ Ideal.span {b}) (hp0 : p0.IsPrime) (hp1 : p1.IsPrime) (hp2 : p2.IsPrime)
    (ha : a ∉ p0) (hb : b ∉ p1) (hc : c ∉ p2) :
    (Nontrivial ((localCohomology (IsLocalRing.maximalIdeal R) 0).obj (ModuleCat.of R R))) ∧
    (∀ i < 3, Module.Finite R
      ((localCohomology (IsLocalRing.maximalIdeal R) i).obj (ModuleCat.of R R))) ∧
    ¬ Module.Finite R
      ((localCohomology (IsLocalRing.maximalIdeal R) 3).obj (ModuleCat.of R R)) := by
  let m : Ideal R := IsLocalRing.maximalIdeal R
  have hxm' : x ∈ m := by
    change x ∈ IsLocalRing.maximalIdeal R
    rw [hm]
    exact Ideal.subset_span (by simp)
  have ham : a ∈ m := by
    change a ∈ IsLocalRing.maximalIdeal R
    rw [hm]
    exact Ideal.subset_span (by simp)
  have hbm : b ∈ m := by
    change b ∈ IsLocalRing.maximalIdeal R
    rw [hm]
    exact Ideal.subset_span (by simp)
  have hcm : c ∈ m := by
    change c ∈ IsLocalRing.maximalIdeal R
    rw [hm]
    exact Ideal.subset_span (by simp)
  have hp2m : p2 ≤ m := IsLocalRing.le_maximalIdeal hp2.ne_top
  have hkill : ∀ (n i : ℕ) (M : ModuleCat.{0} R) (r : R), r ∈ m →
      ∀ e : Abelian.Ext.{0} (t0Q m n) M i, r ^ n • e = 0 := by
    intro n i M r hr e
    refine t0kill (t0Q m n) M i (r ^ n) (fun t => ?_) e
    obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective (m ^ n) t
    change (m ^ n).mkQ (r ^ n * s) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hr n)
  have hinj : ∀ (n i : ℕ) (M : ModuleCat.{0} R) (r : R), r ∈ m →
      (∀ e : Abelian.Ext.{0} (t0Q m n) M i, r • e = 0 → e = 0) →
        ∀ e : Abelian.Ext.{0} (t0Q m n) M i, e = 0 := by
    intro n i M r hr h e
    have h3 : ∀ k : ℕ, r ^ k • e = 0 → e = 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        rwa [pow_zero, one_smul] at hk
      | succ k ih =>
        intro hk
        rw [pow_succ', mul_smul] at hk
        exact ih (h _ hk)
    exact h3 n (hkill n i M r hr e)
  obtain ⟨d1, d1a, d1b, d1c⟩ := t0shift h1 (fun s hs => (hp0.mem_or_mem hs).resolve_left ha)
  obtain ⟨d2, d2a, d2b, d2c⟩ := t0shift h2 (fun s hs => (hp1.mem_or_mem hs).resolve_left hb)
  have hshift : ∀ (n i : ℕ) (P Q : Ideal R) (r : R) (hr : r ∈ m)
      (d : Abelian.Ext.{0} (t0D Q) (t0D P) 1),
      (∀ (E : ModuleCat.{0} R) (i : ℕ) (e : Abelian.Ext.{0} E (t0D P) (i + 1)), r • e = 0 →
        ∃ e' : Abelian.Ext.{0} E (t0D Q) i, e'.comp d rfl = e) →
      (∀ e : Abelian.Ext.{0} (t0Q m n) (t0D Q) i, e = 0) →
        ∀ e : Abelian.Ext.{0} (t0Q m n) (t0D P) (i + 1), e = 0 := by
    intro n i P Q r hr d hd hv e
    refine hinj n (i + 1) (t0D P) r hr (fun e he => ?_) e
    obtain ⟨e', he'⟩ := hd _ i e he
    rw [← he', hv e', Abelian.Ext.zero_comp]
  have v00 : ∀ (n : ℕ) (e : Abelian.Ext.{0} (t0Q m n) (t0D p0) 0), e = 0 :=
    fun n => hinj n 0 (t0D p0) a ham (d1c _)
  have v10 : ∀ (n : ℕ) (e : Abelian.Ext.{0} (t0Q m n) (t0D p1) 0), e = 0 :=
    fun n => hinj n 0 (t0D p1) b hbm (d2c _)
  have v20 : ∀ (n : ℕ) (e : Abelian.Ext.{0} (t0Q m n) (t0D p2) 0), e = 0 := by
    intro n
    obtain ⟨d, _, _, dc⟩ := t0shift (P := p2) (r := c) rfl
      (fun s hs => (hp2.mem_or_mem hs).resolve_left hc)
    exact hinj n 0 (t0D p2) c hcm (dc _)
  have v11 : ∀ (n : ℕ) (e : Abelian.Ext.{0} (t0Q m n) (t0D p1) 1), e = 0 :=
    fun n => hshift n 0 p1 p2 b hbm d2 d2a (v20 n)
  have v01 : ∀ (n : ℕ) (e : Abelian.Ext.{0} (t0Q m n) (t0D p0) 1), e = 0 :=
    fun n => hshift n 0 p0 p1 a ham d1 d1a (v10 n)
  have v02 : ∀ (n : ℕ) (e : Abelian.Ext.{0} (t0Q m n) (t0D p0) 2), e = 0 :=
    fun n => hshift n 1 p0 p1 a ham d1 d1a (v11 n)
  -- the sequence `0 → (x) → R → R / (x) → 0`
  have hTex : Function.Exact (Submodule.subtype p0) (Submodule.mkQ p0) :=
    LinearMap.exact_subtype_mkQ p0
  let S : ShortComplex (ModuleCat.{0} R) :=
    ModuleCat.shortComplexOfCompEqZero (Submodule.subtype p0) (Submodule.mkQ p0)
      hTex.linearMap_comp_eq_zero
  have hS : S.ShortExact :=
    ModuleCat.shortComplex_shortExact S hTex (Submodule.injective_subtype _)
      (Submodule.mkQ_surjective _)
  have hT : ∀ r ∈ m, ∀ t : S.X₁, r • t = 0 := by
    intro r hr t
    have ht : (t : p0).1 ∈ Ideal.span {x} := h0.le (t : p0).2
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 ht
    apply Subtype.ext
    change r * (t : p0).1 = 0
    rw [← hs, mul_left_comm, hxm r hr, mul_zero]
  have hassoc : ∀ (n N i : ℕ) (h : n ≤ N) (M M' : ModuleCat.{0} R) (g : M ⟶ M')
      (e : Abelian.Ext.{0} (t0Q m n) M i),
      ((Abelian.Ext.mk₀ (t0tr m h)).comp e (zero_add i)).comp (Abelian.Ext.mk₀ g) (add_zero i) =
        (Abelian.Ext.mk₀ (t0tr m h)).comp (e.comp (Abelian.Ext.mk₀ g) (add_zero i))
          (zero_add i) := by
    intro n N i h M M' g e
    exact Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ _
  have hassocd : ∀ (n N i : ℕ) (h : n ≤ N) (M M' : ModuleCat.{0} R)
      (d : Abelian.Ext.{0} M M' 1) (e : Abelian.Ext.{0} (t0Q m n) M i),
      ((Abelian.Ext.mk₀ (t0tr m h)).comp e (zero_add i)).comp d (rfl : i + 1 = i + 1) =
        (Abelian.Ext.mk₀ (t0tr m h)).comp (e.comp d (rfl : i + 1 = i + 1))
          (zero_add (i + 1)) := by
    intro n N i h M M' d e
    exact Abelian.Ext.comp_assoc _ _ _ _ _ (by omega)
  have htrans : ∀ (n N L i : ℕ) (h : n ≤ N) (h' : N ≤ L) (M : ModuleCat.{0} R)
      (e : Abelian.Ext.{0} (t0Q m n) M i),
      (Abelian.Ext.mk₀ (t0tr m h')).comp
        ((Abelian.Ext.mk₀ (t0tr m h)).comp e (zero_add i)) (zero_add i) =
        (Abelian.Ext.mk₀ (t0tr m (h.trans h'))).comp e (zero_add i) := by
    intro n N L i h h' M e
    rw [Abelian.Ext.mk₀_comp_mk₀_assoc, t0tr_tr]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨j, hj1, hj2, hj3⟩ := t0interface m (ModuleCat.of R R) 0
    have hle : m ^ 1 ≤ LinearMap.ker (LinearMap.toSpanSingleton R R x) := by
      intro r hr
      rw [pow_one] at hr
      exact hxm r hr
    let w : t0Q m 1 ⟶ ModuleCat.of R R :=
      ModuleCat.ofHom (Submodule.liftQ (m ^ 1) (LinearMap.toSpanSingleton R R x) hle)
    refine ⟨⟨j 1 (Abelian.Ext.mk₀ w), 0, fun h => ?_⟩⟩
    obtain ⟨N, hN, hz⟩ := hj3 1 _ h
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_eq_zero_iff] at hz
    have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hz) ((m ^ N).mkQ 1)
    have h4 : (1 : R) * x = 0 := h3
    rw [one_mul] at h4
    exact hx0 h4
  · have hsmall : ∀ i : ℕ, (∀ (n : ℕ) (e : Abelian.Ext.{0} (t0Q m n) (t0D p0) (i + 1)), e = 0) →
        Module.Finite R ((localCohomology (IsLocalRing.maximalIdeal R) (i + 1)).obj
          (ModuleCat.of R R)) := by
      intro i hv
      obtain ⟨j, hj1, hj2, hj3⟩ := t0interface m (ModuleCat.of R R) (i + 1)
      have hz : ∀ h : (localCohomology (IsLocalRing.maximalIdeal R) (i + 1)).obj
          (ModuleCat.of R R), h = 0 := by
        intro h
        obtain ⟨n, e, rfl⟩ := hj1 h
        obtain ⟨t, ht⟩ := Abelian.Ext.covariant_sequence_exact₂ (t0Q m n) hS e (hv n _)
        obtain ⟨N, hN, hN2⟩ := t0M1 m S.X₁ hT i n t
        have h3 : (Abelian.Ext.mk₀ (t0tr m hN)).comp e (zero_add (i + 1)) = 0 := by
          rw [← ht]
          refine (hassoc n N (i + 1) hN _ _ S.f t).symm.trans ?_
          rw [hN2, Abelian.Ext.zero_comp]
        rw [← hj2 n e N hN, h3, map_zero]
      have : Subsingleton ((localCohomology (IsLocalRing.maximalIdeal R) (i + 1)).obj
          (ModuleCat.of R R)) := ⟨fun u v => (hz u).trans (hz v).symm⟩
      infer_instance
    intro i hi
    interval_cases i
    · obtain ⟨j, hj1, hj2, hj3⟩ := t0interface m (ModuleCat.of R R) 0
      have hle : m ^ 1 ≤ LinearMap.ker (LinearMap.toSpanSingleton R R x) := by
        intro r hr
        rw [pow_one] at hr
        exact hxm r hr
      let w : t0Q m 1 ⟶ ModuleCat.of R R :=
        ModuleCat.ofHom (Submodule.liftQ (m ^ 1) (LinearMap.toSpanSingleton R R x) hle)
      refine Module.Finite.of_surjective (LinearMap.toSpanSingleton R _
        (j 1 (Abelian.Ext.mk₀ w))) (fun h => ?_)
      obtain ⟨n, e, rfl⟩ := hj1 h
      have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
      obtain ⟨g, hg⟩ := (Abelian.Ext.mk₀_bijective (t0Q m (n + 1)) (ModuleCat.of R R)).2
        ((Abelian.Ext.mk₀ (t0tr m (Nat.le_succ n))).comp e (zero_add 0))
      have hg0 : g ≫ S.g = 0 := by
        rw [← Abelian.Ext.mk₀_eq_zero_iff, ← Abelian.Ext.mk₀_comp_mk₀]
        exact v00 (n + 1) _
      have hg1 : ModuleCat.Hom.hom g ((m ^ (n + 1)).mkQ 1) ∈ p0 := by
        have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg0) ((m ^ (n + 1)).mkQ 1)
        have h4 : p0.mkQ (ModuleCat.Hom.hom g ((m ^ (n + 1)).mkQ 1)) = 0 := h3
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h4
      rw [h0] at hg1
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hg1
      refine ⟨r, ?_⟩
      change r • j 1 (Abelian.Ext.mk₀ w) = j n e
      rw [← hj2 n e (n + 1) (Nat.le_succ n), ← hj2 1 _ (n + 1) hn1, ← map_smul]
      refine congrArg (j (n + 1)) ?_
      refine Eq.trans ?_ hg
      rw [Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.mk₀_smul]
      refine congrArg Abelian.Ext.mk₀ ?_
      apply ModuleCat.hom_ext
      apply Submodule.linearMap_qext
      apply LinearMap.ext_ring
      change r * (1 * x) = ModuleCat.Hom.hom g ((m ^ (n + 1)).mkQ 1)
      rw [one_mul, hr]
    · exact hsmall 0 v01
    · exact hsmall 1 v02
  · intro hfin
    obtain ⟨j, hj1, hj2, hj3⟩ := t0interface m (ModuleCat.of R R) 3
    obtain ⟨M, hM⟩ := t0unif _ c (fun h => by
      obtain ⟨n, e, rfl⟩ := hj1 h
      refine ⟨n, ?_⟩
      rw [← map_smul, hkill n 3 _ c hcm e, map_zero])
    have hcM : c ^ (M + 1) ∉ p2 := fun h => hc (hp2.mem_of_pow_mem _ h)
    let J : Ideal R := p2 ⊔ Ideal.span {c ^ (M + 1)}
    obtain ⟨d3, d3a, d3b, d3c⟩ := t0shift (P := p2) (Q := J) (r := c ^ (M + 1)) rfl
      (fun s hs => (hp2.mem_or_mem hs).resolve_left hcM)
    have hcJ : c ^ M ∉ J := by
      intro h
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hv
      have h3 : c ^ M * (1 - t * c) ∈ p2 := by
        have h4 : c ^ M * (1 - t * c) = u := by
          have h5 : u = c ^ M - t * c ^ (M + 1) := by
            rw [ht, ← huv]
            ring
          rw [h5]
          ring
        rw [h4]
        exact hu
      have h6 : 1 - t * c ∈ p2 :=
        (hp2.mem_or_mem h3).resolve_left (fun h => hc (hp2.mem_of_pow_mem _ h))
      have h7 : (1 : R) ∈ m := by
        have h8 := m.add_mem (hp2m h6) (m.mul_mem_left t hcm)
        rwa [sub_add_cancel] at h8
      exact (Ideal.ne_top_iff_one m).1 (IsLocalRing.maximalIdeal.isMaximal R).ne_top h7
    obtain ⟨n, hn⟩ : ∃ n : ℕ, m ^ n ≤ J := by
      refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian m)
      change IsLocalRing.maximalIdeal R ≤ J.radical
      rw [hm, Ideal.span_le]
      have k0 : p0 ≤ J := (h1 ▸ le_sup_left : p0 ≤ p1).trans
        ((h2 ▸ le_sup_left : p1 ≤ p2).trans le_sup_left)
      have k1 : p1 ≤ J := (h2 ▸ le_sup_left : p1 ≤ p2).trans le_sup_left
      have k2 : p2 ≤ J := le_sup_left
      have e0 : x ∈ p0 := by
        rw [h0]
        exact Ideal.mem_span_singleton_self x
      have e1 : a ∈ p1 := by
        rw [h1]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
      have e2 : b ∈ p2 := by
        rw [h2]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self b)
      rintro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Ideal.le_radical (k0 e0)
      · exact Ideal.le_radical (k1 e1)
      · exact Ideal.le_radical (k2 e2)
      · exact ⟨M + 1, Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)⟩
    let u : Abelian.Ext.{0} (t0Q m n) (t0D J) 0 := Abelian.Ext.mk₀ (t0pr m J hn)
    let u1 := u.comp d3 (rfl : 0 + 1 = 0 + 1)
    let u2 := u1.comp d2 (rfl : 1 + 1 = 1 + 1)
    let u3 := u2.comp d1 (rfl : 2 + 1 = 2 + 1)
    have hstep : ∀ (N i : ℕ) (h : n ≤ N) (P Q : Ideal R)
        (d : Abelian.Ext.{0} (t0D Q) (t0D P) 1),
        (∀ (E : ModuleCat.{0} R) (i : ℕ) (e' : Abelian.Ext.{0} E (t0D Q) i),
          e'.comp d (rfl : i + 1 = i + 1) = 0 →
          ∃ (g : t0D P ⟶ t0D Q) (e : Abelian.Ext.{0} E (t0D P) i),
            e.comp (Abelian.Ext.mk₀ g) (add_zero i) = e') →
        (∀ e : Abelian.Ext.{0} (t0Q m N) (t0D P) i, e = 0) →
        ∀ e : Abelian.Ext.{0} (t0Q m n) (t0D Q) i,
          c ^ M • (Abelian.Ext.mk₀ (t0tr m h)).comp e (zero_add i) ≠ 0 →
          c ^ M • (Abelian.Ext.mk₀ (t0tr m h)).comp (e.comp d (rfl : i + 1 = i + 1))
            (zero_add (i + 1)) ≠ 0 := by
      intro N i h P Q d hd hv e he h3
      apply he
      rw [← hassocd n N i h _ _ d e, ← Abelian.Ext.smul_comp] at h3
      obtain ⟨g, e2, he2⟩ := hd _ i _ h3
      rw [← he2, hv e2, Abelian.Ext.zero_comp]
    have hu0 : ∀ (N : ℕ) (h : n ≤ N),
        c ^ M • (Abelian.Ext.mk₀ (t0tr m h)).comp u (zero_add 0) ≠ 0 := by
      intro N h h3
      rw [Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.mk₀_smul, Abelian.Ext.mk₀_eq_zero_iff] at h3
      have h4 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h3) ((m ^ N).mkQ 1)
      have h5 : J.mkQ (c ^ M * 1) = 0 := h4
      rw [mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h5
      exact hcJ h5
    have hu1 : ∀ (N : ℕ) (h : n ≤ N),
        c ^ M • (Abelian.Ext.mk₀ (t0tr m h)).comp u1 (zero_add 1) ≠ 0 := fun N h =>
      hstep N 0 h p2 J d3 d3b (v20 N) u (hu0 N h)
    have hu2 : ∀ (N : ℕ) (h : n ≤ N),
        c ^ M • (Abelian.Ext.mk₀ (t0tr m h)).comp u2 (zero_add 2) ≠ 0 := fun N h =>
      hstep N 1 h p1 p2 d2 d2b (v11 N) u1 (hu1 N h)
    have hu3 : ∀ (N : ℕ) (h : n ≤ N),
        c ^ M • (Abelian.Ext.mk₀ (t0tr m h)).comp u3 (zero_add 3) ≠ 0 := fun N h =>
      hstep N 2 h p0 p1 d1 d1b (v02 N) u2 (hu2 N h)
    obtain ⟨N, hN, hN2⟩ := t0M1 m S.X₁ hT 3 n (u3.comp hS.extClass (rfl : 3 + 1 = 3 + 1))
    rw [← hassocd n N 3 hN _ _ hS.extClass u3] at hN2
    obtain ⟨e, he⟩ := Abelian.Ext.covariant_sequence_exact₃ (t0Q m N) hS
      ((Abelian.Ext.mk₀ (t0tr m hN)).comp u3 (zero_add 3)) rfl hN2
    have h3 : j N (c ^ M • e) = 0 := by
      rw [map_smul]
      exact hM _
    obtain ⟨L, hL, hL2⟩ := hj3 N _ h3
    apply hu3 L (hN.trans hL)
    rw [← htrans n N L 3 hN hL _ u3, ← he]
    have h4 : (Abelian.Ext.mk₀ (t0tr m hL)).comp
        (e.comp (Abelian.Ext.mk₀ S.g) (add_zero 3)) (zero_add 3) =
        ((Abelian.Ext.mk₀ (t0tr m hL)).comp e (zero_add 3)).comp (Abelian.Ext.mk₀ S.g)
          (add_zero 3) := (hassoc N L 3 hL _ _ S.g e).symm
    refine (congrArg (fun t => c ^ M • t) h4).trans ?_
    refine (Abelian.Ext.smul_comp _ _ _ _).symm.trans ?_
    rw [Abelian.Ext.comp_smul] at hL2
    rw [hL2, Abelian.Ext.zero_comp]

end core

section ring

open MvPolynomial

noncomputable abbrev T0A : Type := MvPolynomial (Fin 4) ℚ

theorem t0sub (J : Ideal T0A) (φ : T0A →+* T0A) (hC : ∀ r : ℚ, φ (C r) = C r)
    (hX : ∀ i, X i - φ (X i) ∈ J) (f : T0A) : f - φ f ∈ J := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [hC, sub_self]
    exact J.zero_mem
  | add p q hp hq =>
    have h : p + q - φ (p + q) = (p - φ p) + (q - φ q) := by
      rw [map_add]
      ring
    rw [h]
    exact J.add_mem hp hq
  | mul_X p i hp =>
    have h : p * X i - φ (p * X i) = (p - φ p) * X i + φ p * (X i - φ (X i)) := by
      rw [map_mul]
      ring
    rw [h]
    exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ (hX i))

noncomputable def t0P (s : Set (Fin 4)) : Ideal T0A := Ideal.span ((fun i => (X i : T0A)) '' s)

theorem t0X_mem {s : Set (Fin 4)} {i : Fin 4} (h : i ∈ s) : (X i : T0A) ∈ t0P s :=
  Ideal.subset_span ⟨i, h, rfl⟩

open Classical in
noncomputable def t0phi (s : Set (Fin 4)) : T0A →+* T0A :=
  (aeval (fun i : Fin 4 => if i ∈ s then (0 : T0A) else X i) : T0A →ₐ[ℚ] T0A).toRingHom

theorem t0phi_X (s : Set (Fin 4)) (i : Fin 4) (h : i ∈ s) : t0phi s (X i) = 0 := by
  classical
  change (aeval (fun i : Fin 4 => if i ∈ s then (0 : T0A) else X i)) (X i) = 0
  rw [aeval_X, if_pos h]

theorem t0phi_X' (s : Set (Fin 4)) (i : Fin 4) (h : i ∉ s) : t0phi s (X i) = X i := by
  classical
  change (aeval (fun i : Fin 4 => if i ∈ s then (0 : T0A) else X i)) (X i) = X i
  rw [aeval_X, if_neg h]

theorem t0P_ker (s : Set (Fin 4)) : t0P s = RingHom.ker (t0phi s) := by
  apply le_antisymm
  · unfold t0P
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact t0phi_X s i hi
  · intro f hf
    have h := t0sub (t0P s) (t0phi s) (fun r => (aeval _ : T0A →ₐ[ℚ] T0A).commutes r)
      (fun i => by
        by_cases hi : i ∈ s
        · rw [t0phi_X s i hi, sub_zero]
          exact t0X_mem hi
        · rw [t0phi_X' s i hi, sub_self]
          exact Ideal.zero_mem _) f
    rwa [(RingHom.mem_ker).1 hf, sub_zero] at h

theorem t0P_prime (s : Set (Fin 4)) : (t0P s).IsPrime := by
  rw [t0P_ker]
  exact RingHom.ker_isPrime _

theorem t0P_mem {s : Set (Fin 4)} {i : Fin 4} (h : (X i : T0A) ∈ t0P s) : i ∈ s := by
  by_contra hi
  rw [t0P_ker, RingHom.mem_ker, t0phi_X' s i hi] at h
  exact X_ne_zero i h

theorem t0cc : RingHom.ker (constantCoeff : T0A →+* ℚ) = t0P Set.univ := by
  apply le_antisymm
  · intro f hf
    have h := t0sub (t0P Set.univ) ((C : ℚ →+* T0A).comp constantCoeff)
      (fun r => by rw [RingHom.comp_apply, constantCoeff_C])
      (fun i => by
        rw [RingHom.comp_apply, constantCoeff_X, map_zero, sub_zero]
        exact t0X_mem (Set.mem_univ i)) f
    rwa [RingHom.comp_apply, (RingHom.mem_ker).1 hf, map_zero, sub_zero] at h
  · unfold t0P
    rw [Ideal.span_le]
    rintro _ ⟨i, _, rfl⟩
    exact constantCoeff_X ℚ i

noncomputable def t0I : Ideal T0A := Ideal.span (Set.range fun i : Fin 4 => (X 0 * X i : T0A))

theorem t0I_mem (i : Fin 4) : (X 0 * X i : T0A) ∈ t0I := Ideal.subset_span ⟨i, rfl⟩

theorem t0I_le {s : Set (Fin 4)} (h : (0 : Fin 4) ∈ s) : t0I ≤ t0P s := by
  unfold t0I
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact (t0P s).mul_mem_right _ (t0X_mem h)

noncomputable abbrev T0B : Type := T0A ⧸ t0I

noncomputable def t0Pb (s : Set (Fin 4)) : Ideal T0B := (t0P s).map (Ideal.Quotient.mk t0I)

theorem t0Pb_prime {s : Set (Fin 4)} (h : (0 : Fin 4) ∈ s) : (t0Pb s).IsPrime := by
  have := t0P_prime s
  refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
  rw [Ideal.mk_ker]
  exact t0I_le h

theorem t0Pb_mem {s : Set (Fin 4)} (h : (0 : Fin 4) ∈ s) {f : T0A}
    (hf : Ideal.Quotient.mk t0I f ∈ t0Pb s) : f ∈ t0P s := by
  obtain ⟨g, hg, hgf⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hf
  have h1 := t0I_le h (Ideal.Quotient.eq.1 hgf)
  have h2 := (t0P s).sub_mem hg h1
  rwa [sub_sub_cancel] at h2

theorem t0Pb_mono {s t : Set (Fin 4)} (h : s ⊆ t) : t0Pb s ≤ t0Pb t :=
  Ideal.map_mono (Ideal.span_mono (Set.image_mono h))

noncomputable def t0m : Ideal T0B := t0Pb Set.univ

theorem t0m_max : t0m.IsMaximal := by
  have hI : t0I ≤ RingHom.ker (constantCoeff : T0A →+* ℚ) := by
    rw [t0cc]
    exact t0I_le (Set.mem_univ _)
  have h1 : t0m = RingHom.ker (Ideal.Quotient.lift t0I (constantCoeff : T0A →+* ℚ) hI) := by
    rw [Ideal.ker_quotient_lift, t0cc]
    rfl
  rw [h1]
  apply RingHom.ker_isMaximal_of_surjective
  intro r
  refine ⟨Ideal.Quotient.mk t0I (C r), ?_⟩
  exact (Ideal.Quotient.lift_mk t0I _ _).trans (constantCoeff_C _ r)

instance t0m_prime : t0m.IsPrime := t0m_max.isPrime

noncomputable abbrev T0R : Type := Localization.AtPrime t0m

noncomputable def t0psi : T0A →+* T0R := (algebraMap T0B T0R).comp (Ideal.Quotient.mk t0I)

noncomputable def t0Pr (s : Set (Fin 4)) : Ideal T0R := (t0P s).map t0psi

theorem t0Pr_eq (s : Set (Fin 4)) : t0Pr s = (t0Pb s).map (algebraMap T0B T0R) :=
  (Ideal.map_map _ _).symm

theorem t0Pr_span (s : Set (Fin 4)) :
    t0Pr s = Ideal.span ((fun i => t0psi (X i)) '' s) := by
  unfold t0Pr t0P
  rw [Ideal.map_span, Set.image_image]

theorem t0disj (s : Set (Fin 4)) : Disjoint (t0m.primeCompl : Set T0B) (t0Pb s : Set T0B) := by
  rw [Set.disjoint_left]
  intro z hz hz2
  exact hz (t0Pb_mono (Set.subset_univ s) hz2)

theorem t0Pr_prime {s : Set (Fin 4)} (h : (0 : Fin 4) ∈ s) : (t0Pr s).IsPrime := by
  rw [t0Pr_eq]
  exact IsLocalization.isPrime_of_isPrime_disjoint t0m.primeCompl T0R (t0Pb s) (t0Pb_prime h)
    (t0disj s)

theorem t0Pr_X {s : Set (Fin 4)} (h : (0 : Fin 4) ∈ s) {i : Fin 4}
    (hi : t0psi (X i) ∈ t0Pr s) : i ∈ s := by
  rw [t0Pr_eq] at hi
  have h1 := IsLocalization.under_map_of_isPrime_disjoint t0m.primeCompl T0R (t0Pb_prime h)
    (t0disj s)
  have h2 : Ideal.Quotient.mk t0I (X i) ∈
      Ideal.comap (algebraMap T0B T0R) ((t0Pb s).map (algebraMap T0B T0R)) := hi
  have h3 : Ideal.Quotient.mk t0I (X i) ∈ t0Pb s := by
    rw [← h1]
    exact h2
  exact t0P_mem (t0Pb_mem h h3)

theorem t0Pr_insert (s : Set (Fin 4)) (i : Fin 4) :
    t0Pr (insert i s) = t0Pr s ⊔ Ideal.span {t0psi (X i)} := by
  rw [t0Pr_span, t0Pr_span, Set.image_insert_eq, Ideal.span_insert, sup_comm]

theorem t0max_eq : IsLocalRing.maximalIdeal T0R = t0Pr Set.univ := by
  rw [t0Pr_eq]
  exact (IsLocalization.AtPrime.map_eq_maximalIdeal t0m T0R).symm

theorem t0max_span : IsLocalRing.maximalIdeal T0R =
    Ideal.span {t0psi (X 0), t0psi (X 1), t0psi (X 2), t0psi (X 3)} := by
  rw [t0max_eq, t0Pr_span]
  congr 1
  ext z
  constructor
  · rintro ⟨i, _, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, trivial, rfl⟩
    · exact ⟨1, trivial, rfl⟩
    · exact ⟨2, trivial, rfl⟩
    · exact ⟨3, trivial, rfl⟩

theorem t0mulX (i : Fin 4) : t0psi (X 0) * t0psi (X i) = 0 := by
  rw [← map_mul]
  change algebraMap T0B T0R (Ideal.Quotient.mk t0I (X 0 * X i)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (t0I_mem i), map_zero]

theorem t0maxX (r : T0R) (hr : r ∈ IsLocalRing.maximalIdeal T0R) : r * t0psi (X 0) = 0 := by
  have h : IsLocalRing.maximalIdeal T0R ≤
      LinearMap.ker (LinearMap.toSpanSingleton T0R T0R (t0psi (X 0))) := by
    rw [t0max_eq, t0Pr_span, Ideal.span_le]
    rintro _ ⟨i, _, rfl⟩
    change t0psi (X i) * t0psi (X 0) = 0
    rw [mul_comm]
    exact t0mulX i
  exact h hr

noncomputable abbrev T0D : Type := TrivSqZeroExt ℚ ℚ

noncomputable def t0th : T0A →ₐ[ℚ] T0D :=
  aeval (fun i : Fin 4 => if i = 0 then (TrivSqZeroExt.inr 1 : T0D) else 0)

theorem t0th_zero : t0th (X 0) = TrivSqZeroExt.inr 1 := by
  unfold t0th
  rw [aeval_X, if_pos rfl]

theorem t0th_ne {i : Fin 4} (h : i ≠ 0) : t0th (X i) = 0 := by
  unfold t0th
  rw [aeval_X, if_neg h]

theorem t0th_I : ∀ f ∈ t0I, t0th.toRingHom f = 0 := by
  have h : t0I ≤ RingHom.ker t0th.toRingHom := by
    unfold t0I
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change t0th (X 0 * X i) = 0
    rw [map_mul]
    by_cases hi : i = 0
    · rw [hi, t0th_zero, TrivSqZeroExt.inr_mul_inr]
    · rw [t0th_ne hi, mul_zero]
  exact fun f hf => h hf

theorem t0th_fst (f : T0A) : (t0th f).fst = constantCoeff f := by
  have h : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp t0th.toRingHom =
      (constantCoeff : T0A →+* ℚ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (t0th (C r)).fst = constantCoeff (C r)
      rw [constantCoeff_C]
      have h1 : t0th (C r) = algebraMap ℚ T0D r := t0th.commutes r
      rw [h1]
      rfl
    · intro i
      change (t0th (X i)).fst = constantCoeff (X i)
      rw [constantCoeff_X]
      by_cases hi : i = 0
      · rw [hi, t0th_zero, TrivSqZeroExt.fst_inr]
      · rw [t0th_ne hi, TrivSqZeroExt.fst_zero]
  exact RingHom.congr_fun h f

theorem t0X0_ne : t0psi (X 0) ≠ 0 := by
  intro h
  let g : T0B →+* T0D := Ideal.Quotient.lift t0I t0th.toRingHom t0th_I
  have hg : ∀ y : t0m.primeCompl, IsUnit (g y) := by
    rintro ⟨y, hy⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    change IsUnit (t0th f)
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, t0th_fst, isUnit_iff_ne_zero]
    intro hf
    apply hy
    refine Ideal.mem_map_of_mem _ ?_
    rw [← t0cc]
    exact hf
  have h1 := IsLocalization.lift_eq (S := T0R) hg (Ideal.Quotient.mk t0I (X 0))
  have h2 : algebraMap T0B T0R (Ideal.Quotient.mk t0I (X 0)) = 0 := h
  rw [h2, map_zero] at h1
  have h3 : (0 : T0D) = t0th (X 0) := h1
  rw [t0th_zero] at h3
  have h4 := congrArg TrivSqZeroExt.snd h3
  rw [TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_inr] at h4
  exact zero_ne_one h4

theorem t0noeth : IsNoetherianRing T0R := inferInstance

theorem t0height : Ideal.height (R := T0R) (IsLocalRing.maximalIdeal T0R) = 3 := by
  have := t0noeth
  apply le_antisymm
  · classical
    let s : Finset T0R := {t0psi (X 1), t0psi (X 2), t0psi (X 3)}
    have h1 : IsLocalRing.maximalIdeal T0R ∈
        Ideal.minimalPrimes (R := T0R) (Ideal.span (s : Set T0R)) := by
      show Ideal.IsMinimalPrime _ _
      unfold Ideal.IsMinimalPrime Minimal
      refine ⟨⟨(IsLocalRing.maximalIdeal.isMaximal T0R).isPrime, ?_⟩, ?_⟩
      · rw [Ideal.span_le, t0max_span]
        intro z hz
        apply Ideal.subset_span
        have hz' : z = t0psi (X 1) ∨ z = t0psi (X 2) ∨ z = t0psi (X 3) := by
          simpa [s] using hz
        exact Or.inr hz'
      · rintro q ⟨hq, hq2⟩ _
        have hs : ∀ z ∈ s, z ∈ q := fun z hz => hq2 (Ideal.subset_span hz)
        rw [t0max_span, Ideal.span_le]
        rintro z (rfl | hz)
        · have h2 : t0psi (X 0) * t0psi (X 0) ∈ q := by
            rw [t0mulX]
            exact q.zero_mem
          exact (hq.mem_or_mem h2).elim id id
        · apply hs
          have hz' : z = t0psi (X 1) ∨ z = t0psi (X 2) ∨ z = t0psi (X 3) := hz
          simpa [s] using hz'
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (R := T0R) h1).trans ?_
    have h2 : s.card ≤ 3 := Finset.card_le_three
    exact_mod_cast h2
  · have q0 : (t0Pr {0}).IsPrime := t0Pr_prime rfl
    have q1 : (t0Pr (insert 1 {0})).IsPrime := t0Pr_prime (Or.inr rfl)
    have q2 : (t0Pr (insert 2 (insert 1 {0}))).IsPrime := t0Pr_prime (Or.inr (Or.inr rfl))
    have q3 : (IsLocalRing.maximalIdeal T0R).IsPrime :=
      (IsLocalRing.maximalIdeal.isMaximal T0R).isPrime
    have hmem : ∀ (s : Set (Fin 4)) (i : Fin 4), i ∈ s → t0psi (X i) ∈ t0Pr s :=
      fun s i hi => Ideal.mem_map_of_mem _ (t0X_mem hi)
    have hlt : ∀ (s t : Set (Fin 4)) (i : Fin 4), (0 : Fin 4) ∈ s → s ⊆ t → i ∈ t → i ∉ s →
        t0Pr s < t0Pr t := by
      intro s t i h0 hst hi hi2
      refine lt_of_le_of_ne (Ideal.map_mono (Ideal.span_mono (Set.image_mono hst))) ?_
      intro h
      apply hi2
      apply t0Pr_X h0
      rw [h]
      exact hmem t i hi
    have l1 : t0Pr {0} < t0Pr (insert 1 {0}) :=
      hlt _ _ 1 rfl (Set.subset_insert _ _) (Or.inl rfl) (by simp)
    have l2 : t0Pr (insert 1 {0}) < t0Pr (insert 2 (insert 1 {0})) :=
      hlt _ _ 2 (Or.inr rfl) (Set.subset_insert _ _) (Or.inl rfl) (by simp)
    have l3 : t0Pr (insert 2 (insert 1 {0})) < IsLocalRing.maximalIdeal T0R := by
      rw [t0max_eq]
      exact hlt _ _ 3 (Or.inr (Or.inr rfl)) (Set.subset_univ _) trivial (by simp)
    have e1 := Ideal.height_add_one_le_of_lt_of_isPrime (R := T0R) l1
    have e2 := Ideal.height_add_one_le_of_lt_of_isPrime (R := T0R) l2
    have e3 := Ideal.height_add_one_le_of_lt_of_isPrime (R := T0R) l3
    have k1 : (1 : ℕ∞) ≤ Ideal.height (R := T0R) (t0Pr (insert 1 {0})) := le_trans le_add_self e1
    have k2 : (1 : ℕ∞) + 1 ≤ Ideal.height (R := T0R) (t0Pr (insert 2 (insert 1 {0}))) :=
      le_trans (add_le_add k1 le_rfl) e2
    have k3 : (1 : ℕ∞) + 1 + 1 ≤ Ideal.height (R := T0R) (IsLocalRing.maximalIdeal T0R) :=
      le_trans (add_le_add k2 le_rfl) e3
    have k4 : (3 : ℕ∞) = 1 + 1 + 1 := by norm_num
    rw [k4]
    exact k3

theorem t0dim : ringKrullDim T0R = ((3 : ℕ) : WithBot ℕ∞) := by
  calc ringKrullDim T0R
      = ((Ideal.height (R := T0R) (IsLocalRing.maximalIdeal T0R) : ℕ∞) : WithBot ℕ∞) :=
        (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := T0R)).symm
    _ = ((3 : ℕ) : WithBot ℕ∞) := by
        rw [t0height]
        rfl

theorem t0final :
    (Nontrivial ((localCohomology (R := T0R) (IsLocalRing.maximalIdeal T0R) 0).obj
      (ModuleCat.of T0R T0R))) ∧
    (∀ i < 3, Module.Finite T0R
      ((localCohomology (R := T0R) (IsLocalRing.maximalIdeal T0R) i).obj
        (ModuleCat.of T0R T0R))) ∧
    ¬ Module.Finite T0R
      ((localCohomology (R := T0R) (IsLocalRing.maximalIdeal T0R) 3).obj
        (ModuleCat.of T0R T0R)) := by
  have := t0noeth
  refine t0core (t0psi (X 0)) (t0psi (X 1)) (t0psi (X 2)) (t0psi (X 3)) t0max_span t0X0_ne
    t0maxX (t0Pr {0}) (t0Pr (insert 1 {0})) (t0Pr (insert 2 (insert 1 {0}))) ?_
    (t0Pr_insert _ _) (t0Pr_insert _ _) (t0Pr_prime rfl) (t0Pr_prime (Or.inr rfl))
    (t0Pr_prime (Or.inr (Or.inr rfl))) (fun h => ?_) (fun h => ?_) (fun h => ?_)
  · rw [t0Pr_span, Set.image_singleton]
  · exact absurd (t0Pr_X (s := {0}) (Set.mem_singleton 0) h) (by simp)
  · exact absurd (t0Pr_X (s := insert 1 {0}) (Or.inr rfl) h) (by simp)
  · exact absurd (t0Pr_X (s := insert 2 (insert 1 {0})) (Or.inr (Or.inr rfl)) h) (by simp)

end ring

end OMA.Loc198158

open OMA.Loc198158 in
theorem OMA.solution : type_of% @OMA.S_mo_198158.main := by
  refine ⟨ℚ, inferInstance, 4, t0I, ⟨t0m, t0m_prime⟩, t0m_max, ?_⟩
  intro R
  exact ⟨0, 3, 3, ⟨t0final.1, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
    ⟨t0final.2.2, t0final.2.1⟩, t0dim, by norm_num, by norm_num, by norm_num⟩
