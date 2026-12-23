import OMAStatements.S_mo_381045
import Mathlib

namespace OMA.mo_381045_proof

open AlgebraicGeometry CategoryTheory Opposite Limits OMA.S_mo_381045

universe u

/-! ### Sections -/

section Sections

variable {X : Scheme.{u}}

/-- Restriction of functions. -/
noncomputable def res {P Q : X.Opens} (h : P ≤ Q) : Γ(X, Q) →+* Γ(X, P) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem res_res {P Q R : X.Opens} (h : P ≤ Q) (h' : Q ≤ R) (x : Γ(X, R)) :
    res h (res h' x) = res (h.trans h') x := by
  have e := X.presheaf.map_comp (homOfLE h').op (homOfLE h).op
  exact (congrArg (fun f : Γ(X, R) ⟶ Γ(X, P) => f.hom x) e).symm

theorem res_self {P : X.Opens} (h : P ≤ P) (x : Γ(X, P)) : res h x = x :=
  congrArg (fun f : Γ(X, P) ⟶ Γ(X, P) => f.hom x) (X.presheaf.map_id (op P))

/-- Restriction of sections of a sheaf of modules. -/
noncomputable def mres (M : X.Modules) {P Q : X.Opens} (h : P ≤ Q) : Γ(M, Q) →+ Γ(M, P) :=
  (M.presheaf.map (homOfLE h).op).hom

theorem mres_res (M : X.Modules) {P Q R : X.Opens} (h : P ≤ Q) (h' : Q ≤ R) (x : Γ(M, R)) :
    mres M h (mres M h' x) = mres M (h.trans h') x := by
  have e := M.presheaf.map_comp (homOfLE h').op (homOfLE h).op
  exact (congrArg (fun f : Γ(M, R) ⟶ Γ(M, P) => f.hom x) e).symm

theorem mres_smul (M : X.Modules) {P Q : X.Opens} (h : P ≤ Q) (r : Γ(X, Q)) (x : Γ(M, Q)) :
    mres M h (r • x) = res h r • mres M h x :=
  Scheme.Modules.map_smul M (homOfLE h) r x

/-- The action of a morphism on sections. -/
noncomputable def ap {M N : X.Modules} (f : M ⟶ N) (U : X.Opens) : Γ(M, U) →+ Γ(N, U) :=
  (f.app U).hom

theorem ap_comp {M N K : X.Modules} (f : M ⟶ N) (g : N ⟶ K) (U : X.Opens) (x : Γ(M, U)) :
    ap (f ≫ g) U x = ap g U (ap f U x) := rfl

theorem ap_smul {M N : X.Modules} (f : M ⟶ N) (U : X.Opens) (r : Γ(X, U)) (x : Γ(M, U)) :
    ap f U (r • x) = r • ap f U x :=
  Scheme.Modules.Hom.app_smul f r x

theorem ap_res {M N : X.Modules} (f : M ⟶ N) {P Q : X.Opens} (h : P ≤ Q) (x : Γ(M, Q)) :
    ap f P (mres M h x) = mres N h (ap f Q x) :=
  congrArg (fun t : Γ(M, Q) ⟶ Γ(N, P) => t.hom x) (f.mapPresheaf.naturality (homOfLE h).op)

theorem ap_zero {M N : X.Modules} (U : X.Opens) (x : Γ(M, U)) : ap (0 : M ⟶ N) U x = 0 := rfl

theorem ap_id {M : X.Modules} (U : X.Opens) (x : Γ(M, U)) : ap (𝟙 M) U x = x := rfl

theorem ap_add {M N : X.Modules} (f g : M ⟶ N) (U : X.Opens) (x : Γ(M, U)) :
    ap (f + g) U x = ap f U x + ap g U x := rfl

theorem ap_neg {M N : X.Modules} (f : M ⟶ N) (U : X.Opens) (x : Γ(M, U)) :
    ap (-f) U x = -ap f U x := by
  have h : ap (-f + f) U x = ap (0 : M ⟶ N) U x := by rw [neg_add_cancel]
  rw [ap_add, ap_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem hom_ext' {M N : X.Modules} {f g : M ⟶ N} (h : ∀ U x, ap f U x = ap g U x) : f = g := by
  refine Scheme.Modules.hom_ext f g fun U => ?_
  ext x
  exact h U x

/-- A function as a section of the structure sheaf. -/
noncomputable def sec {U : X.Opens} (s : Γ(X, U)) : Γ(str X, U) := s

/-- A section of the structure sheaf as a function. -/
noncomputable def fn {U : X.Opens} (s : Γ(str X, U)) : Γ(X, U) := s

theorem sec_smul {U : X.Opens} (r s : Γ(X, U)) : r • sec s = sec (r * s) := rfl

theorem sec_eq {U : X.Opens} (s : Γ(str X, U)) : s = fn s • oneSec X U :=
  (mul_one (fn s)).symm

theorem sec_res {P Q : X.Opens} (h : P ≤ Q) (s : Γ(X, Q)) : mres (str X) h (sec s) = sec (res h s) :=
  rfl

theorem one_res {P Q : X.Opens} (h : P ≤ Q) : mres (str X) h (oneSec X Q) = oneSec X P :=
  map_one (res h)

/-- A map out of the structure sheaf from a compatible family of sections. -/
noncomputable def homOfSec (M : X.Modules) (m : ∀ U, Γ(M, U))
    (h : ∀ (P Q : X.Opens) (hPQ : P ≤ Q), mres M hPQ (m Q) = m P) : str X ⟶ M :=
  (SheafOfModules.unitHomEquiv (R := X.ringCatSheaf) M).symm
    (PresheafOfModules.sectionsMk (fun U => m U.unop) fun P Q f => h Q.unop P.unop f.unop.le)

theorem homOfSec_one (M : X.Modules) (m : ∀ U, Γ(M, U))
    (h : ∀ (P Q : X.Opens) (hPQ : P ≤ Q), mres M hPQ (m Q) = m P) (U : X.Opens) :
    ap (homOfSec M m h) U (oneSec X U) = m U := by
  have e := (SheafOfModules.unitHomEquiv (R := X.ringCatSheaf) M).apply_symm_apply
    (PresheafOfModules.sectionsMk (fun U => m U.unop) fun P Q f => h Q.unop P.unop f.unop.le)
  exact congrFun (congrArg Subtype.val e) (op U)

instance evPres (U : X.Opens) : PreservesLimits (Scheme.Modules.toPresheaf X ⋙
    (evaluation (TopologicalSpace.Opens X)ᵒᵖ Ab.{u}).obj (op U)) := by
  haveI h0 : PreservesLimits ((evaluation (TopologicalSpace.Opens X)ᵒᵖ Ab.{u}).obj (op U)) :=
    inferInstance
  exact comp_preservesLimits (Scheme.Modules.toPresheaf X) _

/-- Sections over `U`, as a functor. -/
noncomputable abbrev Sec (U : X.Opens) : X.Modules ⥤ Ab.{u} :=
  Scheme.Modules.toPresheaf X ⋙ (evaluation (TopologicalSpace.Opens X)ᵒᵖ Ab.{u}).obj (op U)

theorem mono_inj {M N : X.Modules} (f : M ⟶ N) [Mono f] (U : X.Opens) :
    Function.Injective (ap f U) := by
  haveI : PreservesLimits (Sec U) := evPres U
  have h : Mono ((Sec U).map f) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).1 h

theorem kernel_sec {M N : X.Modules} (f : M ⟶ N) (U : X.Opens) (x : Γ(M, U)) (hx : ap f U x = 0) :
    ∃ y : Γ(kernel f, U), ap (kernel.ι f) U y = x := by
  haveI : PreservesLimits (Sec U) := evPres U
  haveI : (Sec U).Additive := { map_add := fun {M N f g} => rfl }
  let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel f)
  have hF := hS.map_of_mono_of_preservesKernel (Sec U)
    (inferInstanceAs (Mono (kernel.ι f))) (inferInstance : PreservesLimit (parallelPair S.g 0) (Sec U))
  exact (ShortComplex.ab_exact_iff _).1 hF x hx

/-- Exactness can be checked on sections. -/
theorem exact_of_sec {M N K : X.Modules} (f : M ⟶ N) (g : N ⟶ K) (w : f ≫ g = 0) [Mono f]
    (h : ∀ (U : X.Opens) (y : Γ(N, U)), ap g U y = 0 → ∃ x, ap f U x = y) :
    (ShortComplex.mk f g w).Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  change Epi (kernel.lift g f w)
  haveI : IsIso (kernel.lift g f w) := by
    refine Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U => ?_
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y hxy => ?_, fun z => ?_⟩
    · apply mono_inj f U
      have h1 : ap (kernel.lift g f w) U x = ap (kernel.lift g f w) U y := hxy
      have h2 := congrArg (ap (kernel.ι g) U) h1
      rwa [← ap_comp, ← ap_comp, kernel.lift_ι] at h2
    · have h1 : ap g U (ap (kernel.ι g) U z) = 0 := by
        rw [← ap_comp, kernel.condition, ap_zero]
      obtain ⟨x, hx⟩ := h U _ h1
      refine ⟨x, mono_inj (kernel.ι g) U ?_⟩
      change ap (kernel.ι g) U (ap (kernel.lift g f w) U x) = _
      rw [← ap_comp, kernel.lift_ι, hx]
  infer_instance

/-- A section that vanishes on two open sets covering `Ω` is zero. -/
theorem sec_zero (M : X.Modules) {P Q Ω : X.Opens} (hP : P ≤ Ω) (hQ : Q ≤ Ω) (hc : Ω ≤ P ⊔ Q)
    (x : Γ(M, Ω)) (h1 : mres M hP x = 0) (h2 : mres M hQ x = 0) : x = 0 := by
  refine TopCat.Sheaf.eq_of_locally_eq₂ (F := ⟨M.presheaf, M.isSheaf⟩) (homOfLE hP) (homOfLE hQ) hc
    x 0 ?_ ?_
  · exact h1.trans (map_zero (mres M hP)).symm
  · exact h2.trans (map_zero (mres M hQ)).symm

/-- Gluing of two functions. -/
theorem glue {P Q R Ω : X.Opens} (hP : P ≤ Ω) (hQ : Q ≤ Ω) (hc : Ω ≤ P ⊔ Q) (hRP : R ≤ P)
    (hRQ : R ≤ Q) (hR : P ⊓ Q ≤ R) (a : Γ(X, P)) (b : Γ(X, Q)) (h : res hRP a = res hRQ b) :
    ∃ x : Γ(X, Ω), res hP x = a ∧ res hQ x = b := by
  have h' : res (inf_le_left : P ⊓ Q ≤ P) a = res (inf_le_right : P ⊓ Q ≤ Q) b := by
    have h1 := congrArg (res hR) h
    rwa [res_res, res_res] at h1
  have k1 := TopCat.Sheaf.objSupIsoProdEqLocus_inv_fst X.sheaf P Q ⟨(a, b), h'⟩
  have k2 := TopCat.Sheaf.objSupIsoProdEqLocus_inv_snd X.sheaf P Q ⟨(a, b), h'⟩
  refine ⟨res hc ((X.sheaf.objSupIsoProdEqLocus P Q).inv ⟨(a, b), h'⟩), ?_, ?_⟩
  · exact (res_res hP hc _).trans k1
  · exact (res_res hQ hc _).trans k2

end Sections

/-! ### The structure sheaf restricted to an open set and pushed forward again -/

section Extension

variable {X : Scheme.{u}}

/-- `Ω ∩ U`, in the form in which it comes up. -/
noncomputable def tr (U Ω : X.Opens) : X.Opens := U.ι ''ᵁ (U.ι ⁻¹ᵁ Ω)

theorem tr_eq (U Ω : X.Opens) : tr U Ω = U ⊓ Ω := by
  unfold tr
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

theorem tr_le (U Ω : X.Opens) : tr U Ω ≤ Ω := (tr_eq U Ω).trans_le inf_le_right

theorem tr_le' (U Ω : X.Opens) : tr U Ω ≤ U := (tr_eq U Ω).trans_le inf_le_left

theorem le_tr {U Ω P : X.Opens} (h : P ≤ U) (h' : P ≤ Ω) : P ≤ tr U Ω :=
  (le_inf h h').trans_eq (tr_eq U Ω).symm

theorem tr_mono (U : X.Opens) {P Q : X.Opens} (h : P ≤ Q) : tr U P ≤ tr U Q :=
  le_tr (tr_le' U P) ((tr_le U P).trans h)

/-- Restriction to `U` followed by the direct image. -/
noncomputable def J (U : X.Opens) : X.Modules ⥤ X.Modules :=
  Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pushforward U.ι

/-- The canonical map into it. -/
noncomputable def eta (U : X.Opens) (M : X.Modules) : M ⟶ (J U).obj M :=
  (Scheme.Modules.restrictAdjunction U.ι).unit.app M

/-- Sections of `J U M` over `Ω`. -/
noncomputable def jin (U : X.Opens) (M : X.Modules) (Ω : X.Opens) (x : Γ(M, tr U Ω)) :
    Γ((J U).obj M, Ω) := x

/-- Sections of `J U M` over `Ω`. -/
noncomputable def jout (U : X.Opens) (M : X.Modules) (Ω : X.Opens) (x : Γ((J U).obj M, Ω)) :
    Γ(M, tr U Ω) := x

theorem jin_smul (U : X.Opens) (M : X.Modules) (Ω : X.Opens) (c : Γ(X, Ω)) (x : Γ(M, tr U Ω)) :
    c • jin U M Ω x = jin U M Ω (res (tr_le U Ω) c • x) := by
  have h : (U.ι.appIso (U.ι ⁻¹ᵁ Ω)).inv.hom ((U.ι.app Ω).hom c) = res (tr_le U Ω) c :=
    congrArg (fun t : Γ(X, Ω) ⟶ Γ(X, tr U Ω) => t.hom c) (Scheme.Hom.app_appIso_inv U.ι Ω)
  exact congrArg (fun r : Γ(X, tr U Ω) => (r • x : Γ(M, tr U Ω))) h

theorem eta_ap (U : X.Opens) (M : X.Modules) (Ω : X.Opens) (x : Γ(M, Ω)) :
    ap (eta U M) Ω x = jin U M Ω (mres M (tr_le U Ω) x) := rfl

theorem J_ap (U : X.Opens) {M N : X.Modules} (f : M ⟶ N) (Ω : X.Opens) (x : Γ((J U).obj M, Ω)) :
    ap ((J U).map f) Ω x = jin U N Ω (ap f (tr U Ω) (jout U M Ω x)) := rfl

theorem J_res (U : X.Opens) (M : X.Modules) {P Q : X.Opens} (h : P ≤ Q) (x : Γ((J U).obj M, Q)) :
    mres ((J U).obj M) h x = jin U M P (mres M (tr_mono U h) (jout U M Q x)) := rfl

theorem eta_nat (U : X.Opens) {M N : X.Modules} (f : M ⟶ N) :
    f ≫ eta U N = eta U M ≫ (J U).map f :=
  (Scheme.Modules.restrictAdjunction U.ι).unit.naturality f

variable (U V : X.Opens) (g : Γ(X, U ⊓ V))

theorem trtr_le (Ω : X.Opens) : tr V (tr U Ω) ≤ U ⊓ V :=
  le_inf ((tr_le V _).trans (tr_le' U Ω)) (tr_le' V _)

/-- The target of the two restriction maps. -/
noncomputable abbrev KK : X.Modules := (J U).obj ((J V).obj (str X))

/-- The map `𝒪 ⟶ KK` given by the function `g`. -/
noncomputable def gam : str X ⟶ KK U V :=
  homOfSec (KK U V)
    (fun Ω => jin U _ Ω (jin V _ (tr U Ω) (sec (res (trtr_le U V Ω) g)))) fun P Q h => by
      change jin U _ P (jin V _ (tr U P) (sec (res (tr_mono V (tr_mono U h))
        (res (trtr_le U V Q) g)))) = _
      rw [res_res]

theorem gam_one (Ω : X.Opens) : ap (gam U V g) Ω (oneSec X Ω)
    = jin U _ Ω (jin V _ (tr U Ω) (sec (res (trtr_le U V Ω) g))) :=
  homOfSec_one _ _ _ Ω

/-- The sum of the two direct images and `𝒪`. -/
noncomputable abbrev PP : X.Modules := ((J U).obj (str X) ⊞ (J V).obj (str X)) ⊞ str X

/-- The map whose kernel is the extension: `(a, b, c) ↦ a - b - c g`. -/
noncomputable def del : PP U V ⟶ KK U V :=
  biprod.desc (biprod.desc ((J U).map (eta V (str X))) (-eta U ((J V).obj (str X)))) (-gam U V g)

/-- The element `(a, b, c)`. -/
noncomputable def trip (Ω : X.Opens) (a : Γ((J U).obj (str X), Ω)) (b : Γ((J V).obj (str X), Ω))
    (c : Γ(str X, Ω)) : Γ(PP U V, Ω) :=
  ap biprod.inl Ω (ap biprod.inl Ω a + ap biprod.inr Ω b) + ap biprod.inr Ω c

theorem trip_eq (Ω : X.Opens) (z : Γ(PP U V, Ω)) : ∃ a b, z = trip U V Ω a b (ap biprod.snd Ω z) := by
  refine ⟨ap (biprod.fst ≫ biprod.fst) Ω z, ap (biprod.fst ≫ biprod.snd) Ω z, ?_⟩
  have h1 : ∀ (M N : X.Modules) (t : Γ(M ⊞ N, Ω)),
      t = ap biprod.inl Ω (ap biprod.fst Ω t) + ap biprod.inr Ω (ap biprod.snd Ω t) := by
    intro M N t
    have h2 : ap (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) Ω t = ap (𝟙 (M ⊞ N)) Ω t := by
      rw [biprod.total]
    rw [ap_id, ap_add, ap_comp, ap_comp] at h2
    exact h2.symm
  unfold trip
  rw [ap_comp, ap_comp, ← h1, ← h1]

theorem trip_snd (Ω : X.Opens) (a b c) : ap biprod.snd Ω (trip U V Ω a b c) = c := by
  unfold trip
  rw [map_add, ← ap_comp, ← ap_comp, biprod.inl_snd, biprod.inr_snd, ap_zero, ap_id, zero_add]

theorem trip_res {P Q : X.Opens} (h : P ≤ Q) (a b c) : mres (PP U V) h (trip U V Q a b c)
    = trip U V P (mres _ h a) (mres _ h b) (mres _ h c) := by
  unfold trip
  rw [map_add, ← ap_res, ← ap_res, map_add, ← ap_res, ← ap_res]

theorem trip_sub (Ω : X.Opens) (a b c a' b' c') : trip U V Ω a b c - trip U V Ω a' b' c'
    = trip U V Ω (a - a') (b - b') (c - c') := by
  unfold trip
  simp only [map_sub, map_add]
  abel

theorem del_trip (Ω : X.Opens) (a : Γ(X, tr U Ω)) (b : Γ(X, tr V Ω)) (c : Γ(X, Ω)) :
    ap (del U V g) Ω (trip U V Ω (jin U _ Ω (sec a)) (jin V _ Ω (sec b)) (sec c))
      = jin U _ Ω (jin V _ (tr U Ω) (sec (res (tr_le V _) a
        - res (le_tr (tr_le' V _) ((tr_le V _).trans (tr_le U Ω))) b
        - res ((tr_le V _).trans (tr_le U Ω)) c * res (trtr_le U V Ω) g))) := by
  have h3 : ap (gam U V g) Ω (sec c) = jin U _ Ω (jin V _ (tr U Ω)
      (sec (res ((tr_le V _).trans (tr_le U Ω)) c * res (trtr_le U V Ω) g))) := by
    rw [sec_eq (sec c), ap_smul, gam_one]
    change c • jin U _ Ω (jin V _ (tr U Ω) (sec (res (trtr_le U V Ω) g))) = _
    rw [jin_smul, jin_smul, sec_smul, res_res]
  unfold del trip
  rw [map_add, ← ap_comp, ← ap_comp, biprod.inl_desc, biprod.inr_desc, map_add, ← ap_comp,
    ← ap_comp, biprod.inl_desc, biprod.inr_desc, ap_neg, ap_neg, h3, J_ap, eta_ap, eta_ap]
  change jin U _ Ω (jin V _ (tr U Ω) (sec (res (tr_le V _) a))) + -jin U _ Ω (jin V _ (tr U Ω)
    (sec (res _ b))) + -jin U _ Ω (jin V _ (tr U Ω) (sec _)) = _
  rw [← sub_eq_add_neg, ← sub_eq_add_neg]
  rfl

/-- The extension. -/
noncomputable abbrev EE : X.Modules := kernel (del U V g)

theorem ii_w : biprod.lift (biprod.lift (eta U (str X)) (eta V (str X))) (0 : str X ⟶ str X)
    ≫ del U V g = 0 := by
  unfold del
  rw [biprod.lift_desc, biprod.lift_desc, zero_comp, add_zero, Preadditive.comp_neg, eta_nat,
    add_neg_cancel]

/-- The inclusion of `𝒪`. -/
noncomputable def ii : str X ⟶ EE U V g := kernel.lift (del U V g) _ (ii_w U V g)

/-- The projection to `𝒪`. -/
noncomputable def qq : EE U V g ⟶ str X := kernel.ι (del U V g) ≫ biprod.snd

theorem ii_ker : ii U V g ≫ kernel.ι (del U V g)
    = biprod.lift (biprod.lift (eta U (str X)) (eta V (str X))) 0 := kernel.lift_ι _ _ _

theorem ii_qq : ii U V g ≫ qq U V g = 0 := by
  unfold qq
  rw [← Category.assoc, ii_ker, biprod.lift_snd]

theorem ii_ap (Ω : X.Opens) (x : Γ(X, Ω)) : ap (kernel.ι (del U V g)) Ω (ap (ii U V g) Ω (sec x))
    = trip U V Ω (jin U _ Ω (sec (res (tr_le U Ω) x))) (jin V _ Ω (sec (res (tr_le V Ω) x))) 0 := by
  have h1 : (biprod.lift (biprod.lift (eta U (str X)) (eta V (str X))) 0 : str X ⟶ PP U V)
      = (eta U (str X) ≫ biprod.inl + eta V (str X) ≫ biprod.inr) ≫ biprod.inl := by
    rw [biprod.lift_eq, biprod.lift_eq, zero_comp, add_zero]
  rw [← ap_comp, ii_ker, h1, ap_comp, ap_add, ap_comp, ap_comp, eta_ap, eta_ap]
  unfold trip
  rw [map_zero, add_zero]
  rfl

theorem jin_inj {W Ω : X.Opens} {x y : Γ(X, tr W Ω)}
    (h : jin W (str X) Ω (sec x) = jin W (str X) Ω (sec y)) : x = y := h

theorem trip_inj {Ω : X.Opens} {a b c a' b' c'} (h : trip U V Ω a b c = trip U V Ω a' b' c') :
    a = a' ∧ b = b' := by
  have h1 : ∀ a b c, ap (biprod.fst ≫ biprod.fst) Ω (trip U V Ω a b c) = a := by
    intro a b c
    unfold trip
    rw [map_add, ← ap_comp, ← ap_comp, biprod.inl_fst_assoc, biprod.inr_fst_assoc, zero_comp,
      ap_zero, add_zero, map_add, ← ap_comp, ← ap_comp, biprod.inl_fst, biprod.inr_fst, ap_zero,
      add_zero, ap_id]
  have h2 : ∀ a b c, ap (biprod.fst ≫ biprod.snd) Ω (trip U V Ω a b c) = b := by
    intro a b c
    unfold trip
    rw [map_add, ← ap_comp, ← ap_comp, biprod.inl_fst_assoc, biprod.inr_fst_assoc, zero_comp,
      ap_zero, add_zero, map_add, ← ap_comp, ← ap_comp, biprod.inl_snd, biprod.inr_snd, ap_zero,
      zero_add, ap_id]
  constructor
  · rw [← h1 a b c, h, h1]
  · rw [← h2 a b c, h, h2]

variable {U V} (hUV : U ⊔ V = ⊤)
include hUV

theorem tr_cover (Ω : X.Opens) : Ω ≤ tr U Ω ⊔ tr V Ω := by
  rw [tr_eq, tr_eq, ← inf_sup_right, hUV, top_inf_eq]

theorem ii_mono : Mono (ii U V g) := by
  refine Preadditive.mono_of_cancel_zero _ fun {T} t ht => hom_ext' fun Ω x => ?_
  have h1 : ap (kernel.ι (del U V g)) Ω (ap (ii U V g) Ω (sec (fn (ap t Ω x)))) = 0 := by
    change ap (kernel.ι (del U V g)) Ω (ap (t ≫ ii U V g) Ω x) = 0
    rw [ht, ap_zero, map_zero]
  have h0 : ap (kernel.ι (del U V g)) Ω (ap (ii U V g) Ω (sec (0 : Γ(X, Ω)))) = 0 := by
    change ap _ Ω (ap _ Ω 0) = 0
    rw [map_zero, map_zero]
  have h2 := h1.trans h0.symm
  rw [ii_ap, ii_ap, map_zero, map_zero] at h2
  obtain ⟨h3, h4⟩ := trip_inj U V h2
  rw [ap_zero]
  exact sec_zero (str X) (tr_le U Ω) (tr_le V Ω) (tr_cover hUV Ω) _ (jin_inj h3) (jin_inj h4)

omit hUV in
/-- The lift of `1` over `U`. -/
theorem lift_U : ∃ s : Γ(EE U V g, U), ap (qq U V g) U s = oneSec X U ∧
    ap (kernel.ι (del U V g)) U s = trip U V U (jin U _ U (sec 0))
      (jin V _ U (sec (-res (le_inf (tr_le V U) (tr_le' V U)) g))) (oneSec X U) := by
  obtain ⟨s, hs⟩ := kernel_sec (del U V g) U (trip U V U (jin U _ U (sec 0))
      (jin V _ U (sec (-res (le_inf (tr_le V U) (tr_le' V U)) g))) (sec 1)) (by
    rw [del_trip, map_zero, map_neg, map_one, one_mul, res_res, zero_sub, neg_neg, sub_self]
    rfl)
  refine ⟨s, ?_, hs⟩
  unfold qq
  rw [ap_comp, hs, trip_snd]
  rfl

omit hUV in
/-- The lift of `1` over `V`. -/
theorem lift_V : ∃ s : Γ(EE U V g, V), ap (qq U V g) V s = oneSec X V ∧
    ap (kernel.ι (del U V g)) V s = trip U V V
      (jin U _ V (sec (res (le_inf (tr_le' U V) (tr_le U V)) g))) (jin V _ V (sec 0))
      (oneSec X V) := by
  obtain ⟨s, hs⟩ := kernel_sec (del U V g) V (trip U V V
      (jin U _ V (sec (res (le_inf (tr_le' U V) (tr_le U V)) g))) (jin V _ V (sec 0)) (sec 1)) (by
    rw [del_trip, map_zero, map_one, one_mul, res_res, sub_zero, sub_self]
    rfl)
  refine ⟨s, ?_, hs⟩
  unfold qq
  rw [ap_comp, hs, trip_snd]
  rfl

theorem qq_epi : Epi (qq U V g) := by
  refine Preadditive.epi_of_cancel_zero _ fun {T} t ht => hom_ext' fun Ω x => ?_
  obtain ⟨s, hs, -⟩ := lift_U (U := U) (V := V) g
  obtain ⟨s', hs', -⟩ := lift_V (U := U) (V := V) g
  have key : ∀ (W : X.Opens) (r : Γ(EE U V g, W)), ap (qq U V g) W r = oneSec X W →
      mres T (tr_le W Ω) (ap t Ω x) = 0 := by
    intro W r hr
    rw [← ap_res, sec_eq (mres _ _ x), ap_smul, ← one_res (tr_le' W Ω), ← hr, ← ap_res, ← ap_comp,
      ht, ap_zero, smul_zero]
  rw [ap_zero]
  exact sec_zero T (tr_le U Ω) (tr_le V Ω) (tr_cover hUV Ω) _ (key U s hs) (key V s' hs')

theorem ext_exact : (ShortComplex.mk (ii U V g) (qq U V g) (ii_qq U V g)).ShortExact := by
  haveI := ii_mono g hUV
  haveI := qq_epi g hUV
  refine ShortComplex.ShortExact.mk' (exact_of_sec _ _ _ fun Ω y hy => ?_) ‹_› ‹_›
  obtain ⟨a, b, h1⟩ := trip_eq U V Ω (ap (kernel.ι (del U V g)) Ω y)
  have h2 : ap biprod.snd Ω (ap (kernel.ι (del U V g)) Ω y) = 0 := by
    rw [← ap_comp]
    exact hy
  rw [h2] at h1
  have h3 : ap (del U V g) Ω (trip U V Ω (jin U _ Ω (sec (fn (jout U _ Ω a))))
      (jin V _ Ω (sec (fn (jout V _ Ω b)))) (sec 0)) = 0 := by
    have h4 : ap (del U V g) Ω (ap (kernel.ι (del U V g)) Ω y) = 0 := by
      rw [← ap_comp, kernel.condition, ap_zero]
    rw [h1] at h4
    exact h4
  rw [del_trip, map_zero, zero_mul, sub_zero] at h3
  have h5 : res (tr_le V (tr U Ω)) (fn (jout U _ Ω a))
      - res (le_tr (tr_le' V _) ((tr_le V _).trans (tr_le U Ω))) (fn (jout V _ Ω b)) = 0 := h3
  obtain ⟨x, hx1, hx2⟩ := glue (tr_le U Ω) (tr_le V Ω) (tr_cover hUV Ω) (tr_le V (tr U Ω))
    (le_tr (tr_le' V _) ((tr_le V _).trans (tr_le U Ω)))
    (le_tr (inf_le_right.trans (tr_le' V Ω)) inf_le_left) _ _ (sub_eq_zero.1 h5)
  refine ⟨sec x, mono_inj (kernel.ι (del U V g)) Ω ?_⟩
  change ap (kernel.ι (del U V g)) Ω (ap (ii U V g) Ω (sec x)) = _
  rw [ii_ap, hx1, hx2, h1]
  rfl

omit hUV in
/-- Over `U ∩ V` the two lifts differ by `g`. -/
theorem lift_diff (s : Γ(EE U V g, U)) (s' : Γ(EE U V g, V))
    (hs : ap (kernel.ι (del U V g)) U s = trip U V U (jin U _ U (sec 0))
      (jin V _ U (sec (-res (le_inf (tr_le V U) (tr_le' V U)) g))) (oneSec X U))
    (hs' : ap (kernel.ι (del U V g)) V s' = trip U V V
      (jin U _ V (sec (res (le_inf (tr_le' U V) (tr_le U V)) g))) (jin V _ V (sec 0))
      (oneSec X V)) :
    mres (EE U V g) (inf_le_right : U ⊓ V ≤ V) s' - mres (EE U V g) (inf_le_left : U ⊓ V ≤ U) s
      = ap (ii U V g) (U ⊓ V) (sec g) := by
  apply mono_inj (kernel.ι (del U V g)) (U ⊓ V)
  rw [ii_ap, map_sub]
  have e1 := (ap_res (kernel.ι (del U V g)) (inf_le_left : U ⊓ V ≤ U) s).trans
    (congrArg (mres _ _) hs)
  have e2 := (ap_res (kernel.ι (del U V g)) (inf_le_right : U ⊓ V ≤ V) s').trans
    (congrArg (mres _ _) hs')
  refine (congrArg₂ (· - ·) e2 e1).trans ?_
  rw [trip_res, trip_res, trip_sub, one_res, one_res, sub_self]
  congr 1
  · refine (congrArg₂ (· - ·) (J_res U (str X) inf_le_right _)
      (J_res U (str X) inf_le_left _)).trans ?_
    change jin U (str X) (U ⊓ V) (sec (res (tr_mono U inf_le_right)
      (res (le_inf (tr_le' U V) (tr_le U V)) g) - res (tr_mono U inf_le_left) 0)) = _
    rw [res_res, map_zero]
    exact congrArg (fun t : Γ(X, tr U (U ⊓ V)) => jin U (str X) (U ⊓ V) (sec t)) (sub_zero _)
  · refine (congrArg₂ (· - ·) (J_res V (str X) inf_le_right _)
      (J_res V (str X) inf_le_left _)).trans ?_
    change jin V (str X) (U ⊓ V) (sec (res (tr_mono V inf_le_right) 0
      - res (tr_mono V inf_le_left) (-res (le_inf (tr_le V U) (tr_le' V U)) g))) = _
    rw [map_zero, map_neg, res_res]
    exact congrArg (fun t : Γ(X, tr V (U ⊓ V)) => jin V (str X) (U ⊓ V) (sec t))
      ((zero_sub _).trans (neg_neg _))

end Extension

/-! ### Frobenius -/

section Frobenius

variable {X : Scheme.{u}}

/-- The map `𝒪 ⟶ F_* 𝒪` that belongs to a morphism `F`. -/
noncomputable def phi (F : X ⟶ X) : str X ⟶ (Scheme.Modules.pushforward F).obj (str X) :=
  SheafOfModules.unitToPushforwardObjUnit F.toRingCatSheafHom

theorem nonsplit (hX : ∀ U : X.Opens, ((2 : ℕ) : Γ(X, U)) = 0) (e : ℕ) {E : X.Modules}
    (i : str X ⟶ E) {U V : X.Opens} (g : Γ(X, U ⊓ V)) (s : Γ(E, U)) (s' : Γ(E, V))
    (hd : mres E (inf_le_right : U ⊓ V ≤ V) s' - mres E (inf_le_left : U ⊓ V ≤ U) s
      = ap i (U ⊓ V) (sec g))
    (hg : ∀ (a : Γ(X, U)) (b : Γ(X, V)), g ^ 2 ^ e
      ≠ res (inf_le_right : U ⊓ V ≤ V) b - res (inf_le_left : U ⊓ V ≤ U) a) :
    ¬ IsSplitMono ((Scheme.Modules.pullback (frob X 2 hX e)).map i) := by
  rintro ⟨⟨r⟩⟩
  let F := frob X 2 hX e
  let adj := Scheme.Modules.pullbackPushforwardAdjunction F
  let psi : (Scheme.Modules.pullback F).obj (str X) ⟶ str X := (adj.homEquiv _ _).symm (phi F)
  let rho : E ⟶ (Scheme.Modules.pushforward F).obj (str X) := adj.homEquiv _ _ (r.retraction ≫ psi)
  have h1 : i ≫ rho = phi F := by
    have h2 := adj.homEquiv_naturality_left i (r.retraction ≫ psi)
    rw [← Category.assoc, r.id, Category.id_comp] at h2
    exact h2.symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
  have h3 := congrArg (ap rho (U ⊓ V)) hd
  rw [map_sub, ap_res, ap_res, ← ap_comp, h1] at h3
  exact hg (ap rho U s) (ap rho V s') h3.symm

theorem str_quasicoherent : (str X).IsQuasicoherent := by
  have e : (SheafOfModules.free PUnit.{u + 1} : X.Modules) ≅ str X :=
    Limits.coproductUniqueIso (fun _ : PUnit.{u + 1} => SheafOfModules.unit X.ringCatSheaf)
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e
    (inferInstance : (SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}).IsQuasicoherent)

theorem str_coherent : IsCoherent (str X) :=
  ⟨str_quasicoherent, fun U _ => (inferInstance : Module.Finite Γ(X, U) Γ(X, U))⟩

theorem coherent_iso {F G : X.Modules} (j : F ≅ G) (h : IsCoherent F) : IsCoherent G := by
  refine ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso j h.quasicoherent,
    fun U hU => ?_⟩
  haveI := h.finite U hU
  let f : Γ(F, U) →ₗ[Γ(X, U)] Γ(G, U) :=
    { toFun := ap j.hom U
      map_add' := map_add _
      map_smul' := fun r x => ap_smul j.hom U r x }
  refine Module.Finite.of_surjective f fun y => ⟨ap j.inv U y, ?_⟩
  change ap j.hom U (ap j.inv U y) = y
  rw [← ap_comp, j.inv_hom_id, ap_id]

instance opensMap_final {X Y : TopCat.{u}} (f : X ⟶ Y) : (TopologicalSpace.Opens.map f).Final where
  out V := by
    let T : StructuredArrow V (TopologicalSpace.Opens.map f) :=
      StructuredArrow.mk (Y := (⊤ : TopologicalSpace.Opens Y)) (homOfLE le_top)
    have hT : IsTerminal T := IsTerminal.ofUniqueHom
      (fun Z => StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _))
      (fun Z m => StructuredArrow.ext _ _ (Subsingleton.elim _ _))
    exact isConnected_of_isTerminal _ hT

/-- The pullback of the structure sheaf by an endomorphism is the structure sheaf. -/
theorem pullback_str (F : X ⟶ X) : Nonempty ((Scheme.Modules.pullback F).obj (str X) ≅ str X) := by
  haveI : (SheafOfModules.pushforward.{u} F.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward F).IsRightAdjoint
  haveI : (TopologicalSpace.Opens.map F.base).Final := opensMap_final F.base
  have e : (SheafOfModules.free PUnit.{u + 1} : X.Modules) ≅ str X :=
    Limits.coproductUniqueIso (fun _ : PUnit.{u + 1} => SheafOfModules.unit X.ringCatSheaf)
  have i₂ : (Scheme.Modules.pullback F).obj (SheafOfModules.free PUnit.{u + 1} : X.Modules) ≅
      (SheafOfModules.free PUnit.{u + 1} : X.Modules) :=
    SheafOfModules.pullbackObjFreeIso F.toRingCatSheafHom PUnit.{u + 1}
  exact ⟨(Scheme.Modules.pullback F).mapIso e.symm ≪≫ i₂ ≪≫ e⟩

theorem semistable_of_iso {rank : X.Modules → ℕ} {deg : X.Modules → ℤ} (h : IsRankDegree rank deg)
    {F : X.Modules} (j : F ≅ str X) : Semistable rank deg F := by
  have hF : IsCoherent F := coherent_iso j.symm str_coherent
  have h1 : rank F = 1 := by
    rw [← h.rank_str]
    exact le_antisymm (h.rank_le j.hom inferInstance hF str_coherent)
      (h.rank_le j.inv inferInstance str_coherent hF)
  refine ⟨by rw [h1]; exact one_pos, fun G f hf hG hr => ?_⟩
  have h2 : rank G = 1 := by
    have := h.rank_le f hf hG hF
    omega
  have h3 := h.deg_le f hf hG hF (h2.trans h1.symm)
  rw [h1, h2, Nat.cast_one, div_one, div_one]
  exact_mod_cast h3

end Frobenius


/-! ### Kernels and images of maps of coherent sheaves are coherent -/

section Coherent

theorem ck_smul {R : CommRingCat.{u}} {M N : (Spec R).Modules} (f : M ⟶ N) (U : (Spec R).Opens)
    (r : R) (x : Γ(M, U)) : ap f U (r • x) = r • ap f U x :=
  ap_smul f U (((Spec R).presheaf.map U.leTop.op) ((Scheme.ΓSpecIso R).inv r)) x

theorem ck_res {R : CommRingCat.{u}} (M : (Spec R).Modules) {P Q : (Spec R).Opens} (h : P ≤ Q)
    (r : R) (x : Γ(M, Q)) : mres M h (r • x) = r • mres M h x :=
  Scheme.Modules.map_smul_Spec (homOfLE h).op r x

/-- The basic open set of `f`, as an open set of the scheme `Spec R`. -/
def ck_D {R : CommRingCat.{u}} (f : R) : (Spec R).Opens := PrimeSpectrum.basicOpen f

theorem ck_loc {R : CommRingCat.{u}} (M : (Spec R).Modules) (hM : M.IsQuasicoherent) (f : R) :
    (∀ s : Γ(M, ck_D f), ∃ (n : ℕ) (t : Γ(M, ⊤)), mres M le_top t = f ^ n • s) ∧
    ∀ t : Γ(M, ⊤), mres M (le_top : ck_D f ≤ ⊤) t = 0 → ∃ n : ℕ, f ^ n • t = 0 := by
  have h1 := (isIso_fromTildeΓ_iff_isLocalizing M).1
    ((isQuasicoherent_iff_isIso_fromTildeΓ M).1 hM) f
  let φ := ((modulesSpecToSheaf.obj M).obj.map
    (PrimeSpectrum.basicOpen f : (Spec R).Opens).leTop.op).hom
  have hf : IsLocalizedModule.Away f φ := h1
  refine ⟨fun s => ?_, fun t ht => ?_⟩
  · obtain ⟨n, y, hy⟩ := hf.surj _ _ s
    exact ⟨n, y, hy.symm⟩
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers f) φ).1 ht
    exact ⟨n, hn⟩

/-- On an affine scheme the kernel of a map of quasi-coherent sheaves is quasi-coherent. -/
theorem ck_ker {R : CommRingCat.{u}} {K M N : (Spec R).Modules} (hM : M.IsQuasicoherent)
    (hN : N.IsQuasicoherent) (i : K ⟶ M) (g : M ⟶ N) (hi : ∀ U, Function.Injective (ap i U))
    (hw : ∀ U x, ap g U (ap i U x) = 0) (he : ∀ U y, ap g U y = 0 → ∃ x, ap i U x = y) :
    K.IsQuasicoherent := by
  refine (isQuasicoherent_iff_isIso_fromTildeΓ K).2
    ((isIso_fromTildeΓ_iff_isLocalizing K).2 fun f => ?_)
  obtain ⟨m1, m2⟩ := ck_loc M hM f
  obtain ⟨-, n2⟩ := ck_loc N hN f
  have a1 : ∀ x : Γ(K, ck_D f), ∃ (n : ℕ) (y : Γ(K, ⊤)), f ^ n • x = mres K le_top y := by
    intro x
    obtain ⟨n, m, hm⟩ := m1 (ap i _ x)
    have h1 : mres N (le_top : ck_D f ≤ ⊤) (ap g ⊤ m) = 0 := by
      rw [← ap_res, hm, ck_smul, hw, smul_zero]
    obtain ⟨l, hl⟩ := n2 _ h1
    obtain ⟨z, hz⟩ := he ⊤ (f ^ l • m) (by rw [ck_smul, hl])
    refine ⟨l + n, z, hi _ ?_⟩
    rw [ck_smul, ap_res, hz, ck_res, hm, pow_add, mul_smul]
  have a2 : ∀ x : Γ(K, ⊤), mres K (le_top : ck_D f ≤ ⊤) x = 0 → ∃ n : ℕ, f ^ n • x = 0 := by
    intro x hx
    have h1 : mres M (le_top : ck_D f ≤ ⊤) (ap i ⊤ x) = 0 := by
      rw [← ap_res, hx, map_zero]
    obtain ⟨n, hn⟩ := m2 _ h1
    refine ⟨n, hi _ ?_⟩
    rw [ck_smul, hn, map_zero]
  exact IsLocalizedModule.Away.mk_of_addCommGroup
    (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen f le_rfl) a1 a2

/-- On an affine scheme the cokernel of a map of quasi-coherent sheaves is quasi-coherent. -/
theorem ck_coker {R : CommRingCat.{u}} {A B : (Spec R).Modules} (hA : A.IsQuasicoherent)
    (hB : B.IsQuasicoherent) (a : A ⟶ B) : (cokernel a).IsQuasicoherent := by
  obtain ⟨A', ⟨eA⟩⟩ := isIso_fromTildeΓ_iff.1 ((isQuasicoherent_iff_isIso_fromTildeΓ A).1 hA)
  obtain ⟨B', ⟨eB⟩⟩ := isIso_fromTildeΓ_iff.1 ((isQuasicoherent_iff_isIso_fromTildeΓ B).1 hB)
  let a' := (tilde.functor R).preimage (eA.hom ≫ a ≫ eB.inv)
  have ha : (tilde.functor R).map a' ≫ eB.hom = eA.hom ≫ a := by
    rw [(tilde.functor R).map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  let e : cokernel ((tilde.functor R).map a') ≅ cokernel a := cokernel.mapIso _ _ eA eB ha
  exact (isQuasicoherent_iff_isIso_fromTildeΓ _).2
    (isIso_fromTildeΓ_iff.2 ⟨cokernel a', ⟨PreservesCokernel.iso (tilde.functor R) a' ≪≫ e⟩⟩)

/-- A quasi-coherent sheaf on an affine scheme has a presentation. -/
theorem ck_pres {R : CommRingCat.{u}} (M : (Spec R).Modules) (hM : M.IsQuasicoherent) :
    Nonempty (SheafOfModules.Presentation.{u} M) := by
  have h0 := (isQuasicoherent_iff_isIso_fromTildeΓ M).1 hM
  exact ⟨@SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ M.fromTildeΓ h0
    (presentationTilde.{u} _ .univ (by simp) _ (Submodule.span_eq _))⟩

/-- Quasi-coherence can be checked on the affine open sets. -/
theorem ck_glue {X : Scheme.{u}} (M : X.Modules)
    (h : ∀ (U : X.Opens) (hU : IsAffineOpen U), (M.restrict hU.fromSpec).IsQuasicoherent) :
    M.IsQuasicoherent := by
  have key : ∀ U : X.affineOpens,
      Nonempty (SheafOfModules.Presentation.{u} (SheafOfModules.over M U.1)) := by
    rintro ⟨U, hU'⟩
    have hU : IsAffineOpen U := hU'
    obtain ⟨p⟩ := ck_pres _ (h U hU)
    have e1 : hU.isoSpec.hom ≫ hU.fromSpec = U.ι := by
      rw [← hU.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
    let i1 : (M.restrict hU.fromSpec).restrict hU.isoSpec.hom ≅ M.restrict U.ι :=
      (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).symm.app M ≪≫
        (Scheme.Modules.restrictFunctorCongr e1).app M
    let E : SheafOfModules.{u} (X.ringCatSheaf.over U) ≌
        SheafOfModules.{u} (U : Scheme.{u}).ringCatSheaf := Scheme.Modules.overEquiv U
    let i2 : M.restrict U.ι ≅ E.functor.obj (SheafOfModules.over M U) :=
      ((Scheme.Modules.overFunctorEquiv U).app M).symm
    let i3 : @Iso (SheafOfModules.{u} (U : Scheme.{u}).ringCatSheaf) _
        ((M.restrict hU.fromSpec).restrict hU.isoSpec.hom)
        (E.functor.obj (SheafOfModules.over M U)) := i1 ≪≫ i2
    let p1 : SheafOfModules.Presentation.{u} (E.functor.obj (SheafOfModules.over M U)) :=
      @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ i3.hom (Iso.isIso_hom i3)
        (Scheme.Modules.presentationRestrict hU.isoSpec.hom p)
    have hE : PreservesColimitsOfSize.{u, u} E.inverse :=
      E.symm.toAdjunction.leftAdjoint_preservesColimits
    let p2 := p1.map E.inverse (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
    exact ⟨SheafOfModules.Presentation.ofIsIso.{u, u, u}
      (E.unitIso.app (SheafOfModules.over M U)).inv p2⟩
  let q : SheafOfModules.QuasicoherentData.{u} (R := X.ringCatSheaf) M :=
    { I := X.affineOpens
      X := fun U => U.1
      coversTop := (_root_.Opens.coversTop_iff _ _).2 (iSup_affineOpens_eq_top X)
      presentation := fun U => (key U).some }
  exact q.isQuasicoherent

theorem ck_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (h : M.IsQuasicoherent) :
    N.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e h

theorem ck_ker_qc {X : Scheme.{u}} {F G : X.Modules} (f : G ⟶ F) (hG : G.IsQuasicoherent)
    (hF : F.IsQuasicoherent) : (kernel f).IsQuasicoherent := by
  refine ck_glue _ fun U hU => ?_
  let j := hU.fromSpec
  have := hG
  have := hF
  exact ck_ker (Scheme.Modules.isQuasicoherent_restrictFunctor j G)
    (Scheme.Modules.isQuasicoherent_restrictFunctor j F)
    ((Scheme.Modules.restrictFunctor j).map (kernel.ι f)) ((Scheme.Modules.restrictFunctor j).map f)
    (fun V => mono_inj (kernel.ι f) (j ''ᵁ V))
    (fun V x => (ap_comp (kernel.ι f) f (j ''ᵁ V) x).symm.trans (by rw [kernel.condition]; rfl))
    (fun V y hy => kernel_sec f (j ''ᵁ V) y hy)

theorem ck_coker_qc {X : Scheme.{u}} {A B : X.Modules} (a : A ⟶ B) (hA : A.IsQuasicoherent)
    (hB : B.IsQuasicoherent) : (cokernel a).IsQuasicoherent := by
  refine ck_glue _ fun U hU => ?_
  let j := hU.fromSpec
  have := hA
  have := hB
  have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.restrictFunctor j) := inferInstance
  exact ck_iso (PreservesCokernel.iso (Scheme.Modules.restrictFunctor j) a).symm
    (ck_coker (Scheme.Modules.isQuasicoherent_restrictFunctor j A)
      (Scheme.Modules.isQuasicoherent_restrictFunctor j B)
      ((Scheme.Modules.restrictFunctor j).map a))

theorem ck_fin {X : Scheme.{u}} [IsLocallyNoetherian X] {F K : X.Modules} (i : K ⟶ F) [Mono i]
    (hF : IsCoherent F) (U : X.Opens) (hU : IsAffineOpen U) : Module.Finite Γ(X, U) Γ(K, U) := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := hF.finite U hU
  let l : Γ(K, U) →ₗ[Γ(X, U)] Γ(F, U) :=
    { toFun := ap i U
      map_add' := map_add (ap i U)
      map_smul' := ap_smul i U }
  exact Module.Finite.of_injective l (mono_inj i U)

theorem coherent_ker_im {X : Scheme.{u}} [IsLocallyNoetherian X] {F G : X.Modules} (f : G ⟶ F)
    (hG : IsCoherent G) (hF : IsCoherent F) :
    IsCoherent (Limits.kernel f) ∧ IsCoherent (Limits.image f) := by
  have hK := ck_ker_qc f hG.quasicoherent hF.quasicoherent
  refine ⟨⟨hK, fun U hU => ck_fin (kernel.ι f) hG U hU⟩, ⟨?_, fun U hU => ck_fin (image.ι f) hF U hU⟩⟩
  exact ck_iso (Abelian.coimageIsoImage' f) (ck_coker_qc (kernel.ι f) hK hG.quasicoherent)

end Coherent
/-! ### Strong semistability of the middle term -/

section Semistable

variable {X : Scheme.{u}}

/-- A morphism that kills no section is a monomorphism. -/
theorem ss_mono_of_inj {M N : X.Modules} (f : M ⟶ N)
    (hinj : ∀ (V : X.Opens) (x : Γ(M, V)), ap f V x = 0 → x = 0) : Mono f := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro Z g hg
  refine hom_ext' fun V x => ?_
  rw [ap_zero]
  refine hinj V (ap g V x) ?_
  rw [← ap_comp, hg, ap_zero]

/-- Being a monomorphism is local on `X`. -/
theorem ss_mono_of_cover {M N : X.Modules} (f : M ⟶ N) {I : Type u} (W : I → X.Opens)
    (hc : ∀ x : X, ∃ a, x ∈ W a)
    (hinj : ∀ (a : I) (V : X.Opens) (x : Γ(M, tr (W a) V)), ap f (tr (W a) V) x = 0 → x = 0) :
    Mono f := by
  refine ss_mono_of_inj f fun V x hx => ?_
  have hcov : V ≤ ⨆ a, tr (W a) V := by
    intro z hz
    obtain ⟨a, ha⟩ := hc z
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨a, ?_⟩
    rw [tr_eq]
    exact ⟨ha, hz⟩
  refine TopCat.Sheaf.eq_of_locally_eq' (F := ⟨M.presheaf, M.isSheaf⟩) (fun a => tr (W a) V) V
    (fun a => homOfLE (tr_le (W a) V)) hcov x 0 fun a => ?_
  have h1 : ap f (tr (W a) V) (mres M (tr_le (W a) V) x) = 0 := by
    rw [ap_res, hx, map_zero]
  exact (hinj a V _ h1).trans (map_zero (mres M (tr_le (W a) V))).symm

/-- In a short exact sequence the sections over any open set are exact in the middle. -/
theorem ss_exact_sec {M N K : X.Modules} {f : M ⟶ N} {g : N ⟶ K} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (V : X.Opens) (y : Γ(N, V)) (hy : ap g V y = 0) :
    ∃ x : Γ(M, V), ap f V x = y := by
  have := hS.mono_f
  have hepi : Epi (kernel.lift g f w) := by
    have h0 := hS.exact
    rw [ShortComplex.exact_iff_epi_kernel_lift] at h0
    exact h0
  have hmono : Mono (kernel.lift g f w) := mono_of_mono_fac (kernel.lift_ι g f w)
  have : IsIso (kernel.lift g f w) := isIso_of_mono_of_epi _
  obtain ⟨z, hz⟩ := kernel_sec g V y hy
  refine ⟨ap (inv (kernel.lift g f w)) V z, ?_⟩
  have h2 : ap (inv (kernel.lift g f w) ≫ f) V z = ap (kernel.ι g) V z :=
    congrArg (fun t => ap t V z) ((IsIso.inv_comp_eq _).2 (kernel.lift_ι g f w).symm)
  rw [ap_comp] at h2
  exact h2.trans hz

/-- A map out of the structure sheaf is determined by the images of the sections `1`. -/
theorem ss_hom_ext_str {M : X.Modules} {φ ψ : str X ⟶ M}
    (h : ∀ Ω : X.Opens, ap φ Ω (oneSec X Ω) = ap ψ Ω (oneSec X Ω)) : φ = ψ :=
  hom_ext' fun Ω x => by rw [sec_eq x, ap_smul, ap_smul, h Ω]

/-- Sections of the restriction to an open subscheme. -/
theorem ss_restrict_ap {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] {M N : X.Modules}
    (φ : M ⟶ N) (V : Y.Opens) (x : Γ((Scheme.Modules.restrictFunctor f).obj M, V)) :
    ap ((Scheme.Modules.restrictFunctor f).map φ) V x = ap φ (f ''ᵁ V) x := rfl

/-- Restriction to an open subscheme preserves the zero map. -/
theorem ss_restrict_zero {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] {M N : X.Modules} :
    (Scheme.Modules.restrictFunctor f).map (0 : M ⟶ N) = 0 :=
  hom_ext' fun V x => rfl

/-- Over an open set on which `q` has a section, the restricted extension splits. -/
theorem ss_split {E : X.Modules} {i : str X ⟶ E} {q : E ⟶ str X} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact) (U : X.Opens) (s : Γ(E, U))
    (hs : ap q U s = oneSec X U) :
    IsSplitMono ((Scheme.Modules.restrictFunctor U.ι).map i) := by
  have := hS.mono_f
  have hm : ∀ (P Q : X.Opens) (hPQ : P ≤ Q),
      mres ((J U).obj E) hPQ (jin U E Q (mres E (tr_le' U Q) s))
        = jin U E P (mres E (tr_le' U P) s) := by
    intro P Q hPQ
    rw [J_res]
    exact congrArg (jin U E P) (mres_res E (tr_mono U hPQ) (tr_le' U Q) s)
  have hkey : homOfSec ((J U).obj E) (fun Ω => jin U E Ω (mres E (tr_le' U Ω) s)) hm
      ≫ (J U).map q = eta U (str X) := by
    refine ss_hom_ext_str fun Ω => ?_
    rw [ap_comp, homOfSec_one, J_ap, eta_ap]
    refine congrArg (jin U (str X) Ω) ?_
    show ap q (tr U Ω) (mres E (tr_le' U Ω) s) = mres (str X) (tr_le U Ω) (oneSec X Ω)
    rw [ap_res, hs, one_res, one_res]
  have hsg : (((Scheme.Modules.restrictAdjunction U.ι).homEquiv (str X)
        ((Scheme.Modules.restrictFunctor U.ι).obj E)).symm
      (homOfSec ((J U).obj E) (fun Ω => jin U E Ω (mres E (tr_le' U Ω) s)) hm))
      ≫ (Scheme.Modules.restrictFunctor U.ι).map q = 𝟙 _ := by
    apply ((Scheme.Modules.restrictAdjunction U.ι).homEquiv (str X) _).injective
    refine (Adjunction.homEquiv_naturality_right _ _ _).trans ?_
    refine (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans ?_
    exact hkey.trans (Adjunction.homEquiv_id _ _).symm
  have wU : (Scheme.Modules.restrictFunctor U.ι).map i ≫
      (Scheme.Modules.restrictFunctor U.ι).map q = 0 := by
    rw [← Functor.map_comp, w, ss_restrict_zero]
  have hmono : Mono ((Scheme.Modules.restrictFunctor U.ι).map i) := by
    refine ss_mono_of_inj _ fun V x hx => ?_
    refine mono_inj i (U.ι ''ᵁ V) ?_
    exact hx.trans (map_zero (ap i (U.ι ''ᵁ V))).symm
  have hexact : (ShortComplex.mk ((Scheme.Modules.restrictFunctor U.ι).map i)
      ((Scheme.Modules.restrictFunctor U.ι).map q) wU).Exact := by
    refine exact_of_sec _ _ _ fun V y hy => ?_
    exact ss_exact_sec hS (U.ι ''ᵁ V) y hy
  exact (ShortComplex.Splitting.ofExactOfSection _ hexact _ hsg hmono).isSplitMono_f

/-- The pullback of `i` is a monomorphism over the preimage of an open set on which `q` has a
section. -/
theorem ss_mono_local {E : X.Modules} {i : str X ⟶ E} {q : E ⟶ str X} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact) (U : X.Opens) (s : Γ(E, U))
    (hs : ap q U s = oneSec X U) (F : X ⟶ X) :
    Mono ((Scheme.Modules.pullback F ⋙
      Scheme.Modules.restrictFunctor (F ⁻¹ᵁ U).ι).map i) := by
  have hsplit : IsSplitMono ((Scheme.Modules.restrictFunctor U.ι).map i) := ss_split hS U s hs
  have hfac : (F ⁻¹ᵁ U).ι ≫ F = (F ∣_ U) ≫ U.ι := (morphismRestrict_ι F U).symm
  have : (SheafOfModules.pushforward.{u} F.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward F).IsRightAdjoint
  have : (SheafOfModules.pushforward.{u} (F ∣_ U).toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward (F ∣_ U)).IsRightAdjoint
  have : (SheafOfModules.pushforward.{u} (F ⁻¹ᵁ U).ι.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward (F ⁻¹ᵁ U).ι).IsRightAdjoint
  have : (SheafOfModules.pushforward.{u} U.ι.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward U.ι).IsRightAdjoint
  have hps : IsSplitMono ((Scheme.Modules.pullback (F ∣_ U)).map
      ((Scheme.Modules.restrictFunctor U.ι).map i)) :=
    IsSplitMono.mk'
      { retraction := (Scheme.Modules.pullback (F ∣_ U)).map
          (retraction ((Scheme.Modules.restrictFunctor U.ι).map i))
        id := by
          rw [← CategoryTheory.Functor.map_comp, IsSplitMono.id,
            CategoryTheory.Functor.map_id] }
  have halpha : Scheme.Modules.pullback F ⋙ Scheme.Modules.restrictFunctor (F ⁻¹ᵁ U).ι ≅
      Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (F ∣_ U) :=
    Functor.isoWhiskerLeft (Scheme.Modules.pullback F)
        (Scheme.Modules.restrictFunctorIsoPullback (F ⁻¹ᵁ U).ι) ≪≫
      Scheme.Modules.pullbackComp (F ⁻¹ᵁ U).ι F ≪≫ Scheme.Modules.pullbackCongr hfac ≪≫
      (Scheme.Modules.pullbackComp (F ∣_ U) U.ι).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm
        (Scheme.Modules.pullback (F ∣_ U))
  have he : halpha.hom.app (str X) ≫
      (Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (F ∣_ U)).map i ≫
        halpha.inv.app E
      = (Scheme.Modules.pullback F ⋙ Scheme.Modules.restrictFunctor (F ⁻¹ᵁ U).ι).map i := by
    rw [← Category.assoc, ← halpha.hom.naturality i, Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id]
  have hm2 : Mono ((Scheme.Modules.restrictFunctor U.ι ⋙
      Scheme.Modules.pullback (F ∣_ U)).map i) :=
    inferInstanceAs (Mono ((Scheme.Modules.pullback (F ∣_ U)).map
      ((Scheme.Modules.restrictFunctor U.ι).map i)))
  rw [← he]
  exact mono_comp _ _

/-- The pullback of `i` by any morphism is a monomorphism. -/
theorem ss_mono_pullback {E : X.Modules} {i : str X ⟶ E} {q : E ⟶ str X} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact)
    (hloc : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Γ(E, U), ap q U s = oneSec X U) (F : X ⟶ X) :
    Mono ((Scheme.Modules.pullback F).map i) := by
  choose Uf hUf sf hsf using hloc
  refine ss_mono_of_cover _ (fun x : X => F ⁻¹ᵁ Uf (F x))
    (fun x => ⟨x, (Scheme.Hom.mem_preimage F).2 (hUf (F x))⟩)
    fun a V x hx => ?_
  have := ss_mono_local hS (Uf (F a)) (sf (F a)) (hsf (F a)) F
  refine mono_inj ((Scheme.Modules.pullback F ⋙
    Scheme.Modules.restrictFunctor (F ⁻¹ᵁ Uf (F a)).ι).map i)
    ((F ⁻¹ᵁ Uf (F a)).ι ⁻¹ᵁ V) ?_
  exact hx.trans (map_zero (ap _ _)).symm

/-- A sheaf that is zero has degree zero. -/
theorem ss_zero_deg {rank : X.Modules → ℕ} {deg : X.Modules → ℤ} (h : IsRankDegree rank deg)
    {Z : X.Modules} (hZ : IsZero Z) (hc : IsCoherent Z) : deg Z = 0 := by
  have : Mono (0 : Z ⟶ Z) := hZ.mono _
  have : Epi (0 : Z ⟶ Z) := hZ.epi _
  have hSE : (ShortComplex.mk (0 : Z ⟶ Z) (0 : Z ⟶ Z) (by rw [zero_comp])).ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ _ hZ
      mono_f := inferInstance
      epi_g := inferInstance }
  have h2 : deg Z = deg Z + deg Z := (h.add _ hSE hc hc).2
  omega

/-- A sheaf isomorphic to the structure sheaf has rank one. -/
theorem ss_rank_one {rank : X.Modules → ℕ} {deg : X.Modules → ℤ} (h : IsRankDegree rank deg)
    {A : X.Modules} (jiso : A ≅ str X) (hAc : IsCoherent A) : rank A = 1 := by
  rw [← h.rank_str]
  exact le_antisymm (h.rank_le jiso.hom inferInstance hAc str_coherent)
    (h.rank_le jiso.inv inferInstance str_coherent hAc)

/-- A coherent subsheaf of an invertible sheaf of degree `d` has degree at most `rank * d`. -/
theorem ss_bound {rank : X.Modules → ℕ} {deg : X.Modules → ℤ} (h : IsRankDegree rank deg)
    {A : X.Modules} (jiso : A ≅ str X) (hAc : IsCoherent A) {G : X.Modules} (f : G ⟶ A) [Mono f]
    (hG : IsCoherent G) : deg G ≤ (rank G : ℤ) * deg A := by
  have hA1 : rank A = 1 := ss_rank_one h jiso hAc
  have hle : rank G ≤ rank A := h.rank_le f inferInstance hG hAc
  rcases Nat.eq_zero_or_pos (rank G) with h0 | h0
  · have hz : IsZero G := h.rank_zero (f ≫ jiso.hom) inferInstance hG h0
    have hd0 : deg G = 0 := ss_zero_deg h hz hG
    rw [hd0, h0]
    simp
  · have hrr : rank G = rank A := by omega
    have hd := h.deg_le f inferInstance hG hAc hrr
    rw [hrr, hA1]
    simpa using hd

/-- The middle term of a short exact sequence whose outer terms are the structure sheaf is
semistable. -/
theorem ss_semistable_of_exact [IsLocallyNoetherian X] {rank : X.Modules → ℕ}
    {deg : X.Modules → ℤ}
    (h : IsRankDegree rank deg) {A B : X.Modules} {a : A ⟶ B} {b : B ⟶ A} {wab : a ≫ b = 0}
    (hSE : (ShortComplex.mk a b wab).ShortExact) (jiso : A ≅ str X) (hAc : IsCoherent A) :
    Semistable rank deg B := by
  have := hSE.mono_f
  have := hSE.epi_g
  have hA1 : rank A = 1 := ss_rank_one h jiso hAc
  have hr2 : rank B = rank A + rank A := (h.add _ hSE hAc hAc).1
  have hd2 : deg B = deg A + deg A := (h.add _ hSE hAc hAc).2
  refine ⟨by rw [hr2, hA1]; omega, fun G f hf hG hGr => ?_⟩
  have := hf
  have hk0 : (kernel.ι (f ≫ b) ≫ f) ≫ b = 0 := by
    rw [Category.assoc]
    exact kernel.condition (f ≫ b)
  have hlf : hSE.exact.lift (kernel.ι (f ≫ b) ≫ f) hk0 ≫ a = kernel.ι (f ≫ b) ≫ f :=
    hSE.exact.lift_f _ hk0
  have hkm : Mono (hSE.exact.lift (kernel.ι (f ≫ b) ≫ f) hk0) := mono_of_mono_fac hlf
  obtain ⟨hKc, hIc⟩ := coherent_ker_im (f ≫ b) hG hAc
  have hbK : deg (kernel (f ≫ b)) ≤ (rank (kernel (f ≫ b)) : ℤ) * deg A :=
    ss_bound h jiso hAc (hSE.exact.lift (kernel.ι (f ≫ b) ≫ f) hk0) hKc
  have hbI : deg (image (f ≫ b)) ≤ (rank (image (f ≫ b)) : ℤ) * deg A :=
    ss_bound h jiso hAc (image.ι (f ≫ b)) hIc
  have hz3 : kernel.ι (f ≫ b) ≫ factorThruImage (f ≫ b) = 0 := by
    refine zero_of_comp_mono (image.ι (f ≫ b)) ?_
    rw [Category.assoc, image.fac, kernel.condition]
  have hSE3 : (ShortComplex.mk (kernel.ι (f ≫ b)) (factorThruImage (f ≫ b)) hz3).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _
        (isKernelOfComp (f := factorThruImage (f ≫ b)) (image.ι (f ≫ b)) (f ≫ b)
          (kernelIsKernel (f ≫ b)) hz3 (image.fac (f ≫ b)))
      mono_f := inferInstance
      epi_g := inferInstance }
  have hr3 : rank G = rank (kernel (f ≫ b)) + rank (image (f ≫ b)) := (h.add _ hSE3 hKc hIc).1
  have hd3 : deg G = deg (kernel (f ≫ b)) + deg (image (f ≫ b)) := (h.add _ hSE3 hKc hIc).2
  have hfin : deg G ≤ (rank G : ℤ) * deg A := by
    rw [hd3, hr3]
    push_cast
    rw [add_mul]
    exact add_le_add hbK hbI
  have hq : (0 : ℚ) < (rank G : ℚ) := by exact_mod_cast hGr
  have hfinQ : (deg G : ℚ) ≤ (rank G : ℚ) * (deg A : ℚ) := by exact_mod_cast hfin
  have key : (deg G : ℚ) / (rank G : ℚ) ≤ (deg A : ℚ) := by
    rw [div_le_iff₀ hq]
    calc (deg G : ℚ) ≤ (rank G : ℚ) * (deg A : ℚ) := hfinQ
      _ = (deg A : ℚ) * (rank G : ℚ) := by ring
  have hrhs : (deg B : ℚ) / (rank B : ℚ) = (deg A : ℚ) := by
    rw [hr2, hd2, hA1]
    push_cast
    ring
  rw [hrhs]
  exact key

end Semistable

/-- The Frobenius pullbacks of the middle term of a locally split extension of the structure sheaf
by itself are semistable. -/
theorem semistable_ext {X : Scheme.{u}} [IsLocallyNoetherian X] {rank : X.Modules → ℕ}
    {deg : X.Modules → ℤ}
    (h : IsRankDegree rank deg) {E : X.Modules} (i : str X ⟶ E) (q : E ⟶ str X) (w : i ≫ q = 0)
    (hS : (ShortComplex.mk i q w).ShortExact)
    (hloc : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Γ(E, U), q.app U s = oneSec X U) (F : X ⟶ X) :
    Semistable rank deg ((Scheme.Modules.pullback F).obj E) := by
  obtain ⟨jiso⟩ := pullback_str F
  have := hS.mono_f
  have := hS.epi_g
  have hloc' : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ t : Γ(E, U), ap q U t = oneSec X U := by
    intro x
    obtain ⟨U, hU, t, ht⟩ := hloc x
    exact ⟨U, hU, t, ht⟩
  have hmono : Mono ((Scheme.Modules.pullback F).map i) := ss_mono_pullback hS hloc' F
  have hqe : Epi q := hS.epi_g
  have hSE : ((ShortComplex.mk i q w).map (Scheme.Modules.pullback F)).ShortExact :=
    { exact := hS.exact.map_of_epi_of_preservesCokernel (Scheme.Modules.pullback F)
        hS.epi_g inferInstance
      mono_f := hmono
      epi_g := inferInstanceAs (Epi ((Scheme.Modules.pullback F).map q)) }
  exact ss_semistable_of_exact h hSE jiso (coherent_iso jiso.symm str_coherent)

/-- What is needed from the curve. -/
theorem of_curve {X : Scheme.{u}} [IsLocallyNoetherian X] (hX : ∀ U : X.Opens, ((2 : ℕ) : Γ(X, U)) = 0) {U V : X.Opens}
    (hUV : U ⊔ V = ⊤) (g : Γ(X, U ⊓ V))
    (hg : ∀ (e : ℕ) (a : Γ(X, U)) (b : Γ(X, V)), g ^ 2 ^ e
      ≠ res (inf_le_right : U ⊓ V ≤ V) b - res (inf_le_left : U ⊓ V ≤ U) a) :
    ∃ (E : X.Modules) (i : str X ⟶ E) (q : E ⟶ str X) (w : i ≫ q = 0),
      (ShortComplex.mk i q w).ShortExact ∧
      (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Γ(E, U), q.app U s = oneSec X U) ∧
      (∀ (rank : X.Modules → ℕ) (deg : X.Modules → ℤ), IsRankDegree rank deg → ∀ e : ℕ,
        Semistable rank deg ((Scheme.Modules.pullback (frob X 2 hX e)).obj (str X)) ∧
        Semistable rank deg ((Scheme.Modules.pullback (frob X 2 hX e)).obj E)) ∧
      ∀ e : ℕ, ¬ IsSplitMono ((Scheme.Modules.pullback (frob X 2 hX e)).map i) := by
  obtain ⟨s, hs1, hs2⟩ := lift_U (U := U) (V := V) g
  obtain ⟨s', hs1', hs2'⟩ := lift_V (U := U) (V := V) g
  have hloc : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ ∃ s : Γ(EE U V g, W),
      (qq U V g).app W s = oneSec X W := by
    intro x
    have hx : x ∈ U ⊔ V := by
      rw [hUV]
      trivial
    rcases hx with hx | hx
    · exact ⟨U, hx, s, hs1⟩
    · exact ⟨V, hx, s', hs1'⟩
  refine ⟨EE U V g, ii U V g, qq U V g, ii_qq U V g, ext_exact g hUV, hloc,
    fun rank deg h e => ⟨?_, ?_⟩, fun e => ?_⟩
  · obtain ⟨j⟩ := pullback_str (frob X 2 hX e)
    exact semistable_of_iso h j
  · exact semistable_ext h _ _ _ (ext_exact g hUV) hloc _
  · exact nonsplit hX e (ii U V g) g s s' (lift_diff g s s' hs2 hs2') (hg e)

/-! ### Two quadratic algebras over a polynomial ring -/

section Charts

open Polynomial QuadraticAlgebra

variable {k : Type u} [Field k]

/-- Homomorphisms out of `k[x, y] / (y² - b y - a)`. -/
theorem exists_hom {a b : k[X]} {B : Type u} [CommRing B] [Algebra k B] (x y : B)
    (h : y * y = aeval x a + aeval x b * y) :
    ∃ f : QuadraticAlgebra k[X] a b →ₐ[k] B, ∀ z, f z = aeval x z.re + aeval x z.im * y := by
  let f : QuadraticAlgebra k[X] a b →+* B :=
    { toFun := fun z => aeval x z.re + aeval x z.im * y
      map_one' := by
        change aeval x (1 : k[X]) + aeval x (0 : k[X]) * y = 1
        rw [map_one, map_zero, zero_mul, add_zero]
      map_zero' := by
        change aeval x (0 : k[X]) + aeval x (0 : k[X]) * y = 0
        rw [map_zero, zero_mul, add_zero]
      map_add' := fun z w => by
        rw [re_add, im_add, map_add, map_add]
        ring
      map_mul' := fun z w => by
        rw [re_mul, im_mul]
        simp only [map_add, map_mul]
        linear_combination (-(aeval x z.im * aeval x w.im)) * h }
  refine ⟨{ f with commutes' := fun r => ?_ }, fun z => rfl⟩
  change aeval x (algebraMap k k[X] r) + aeval x (0 : k[X]) * y = algebraMap k B r
  rw [map_zero, zero_mul, add_zero, AlgHom.commutes]

theorem hom_eq {a b : k[X]} {B : Type u} [CommRing B] [Algebra k B]
    (f g : QuadraticAlgebra k[X] a b →ₐ[k] B)
    (h1 : f (algebraMap k[X] _ X) = g (algebraMap k[X] _ X)) (h2 : f ω = g ω) : f = g := by
  have h3 : ∀ p : k[X], f (algebraMap k[X] _ p) = g (algebraMap k[X] _ p) := by
    intro p
    have h4 : (f.comp (IsScalarTower.toAlgHom k k[X] (QuadraticAlgebra k[X] a b)))
        = g.comp (IsScalarTower.toAlgHom k k[X] (QuadraticAlgebra k[X] a b)) :=
      Polynomial.algHom_ext h1
    exact DFunLike.congr_fun h4 p
  refine AlgHom.ext fun z => ?_
  have h5 : z = algebraMap k[X] _ z.re + algebraMap k[X] _ z.im * ω := by
    have h6 := mk_eq_add_smul_omega (a := a) (b := b) z.re z.im
    rwa [Algebra.smul_def] at h6
  rw [h5, map_add, map_add, map_mul, map_mul, h3, h3, h2]

/-- Smoothness from a lifting rule. -/
theorem smooth_quad (a b : k[X])
    (H : ∀ (B : Type u) [CommRing B] [Algebra k B] (x y ε : B),
      ε = y * y - (aeval x a + aeval x b * y) → ε * ε = 0 → ∃ p q : B,
        (y + ε * q) * (y + ε * q)
          = aeval (x + ε * p) a + aeval (x + ε * p) b * (y + ε * q)) :
    Algebra.Smooth k (QuadraticAlgebra k[X] a b) := by
  haveI : Algebra.FiniteType k (QuadraticAlgebra k[X] a b) :=
    Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  refine ⟨Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_,
    Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f (algebraMap k[X] _ X))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (f ω)
  have hae : ∀ p : k[X], Ideal.Quotient.mk I (aeval x p) = f (algebraMap k[X] _ p) := by
    intro p
    have h4 : (Ideal.Quotient.mkₐ k I).comp (aeval x)
        = f.comp (IsScalarTower.toAlgHom k k[X] (QuadraticAlgebra k[X] a b)) := by
      refine Polynomial.algHom_ext ?_
      rw [AlgHom.comp_apply, aeval_X]
      exact hx
    exact DFunLike.congr_fun h4 p
  obtain ⟨ε, hε⟩ : ∃ ε, ε = y * y - (aeval x a + aeval x b * y) := ⟨_, rfl⟩
  have hεI : ε ∈ I := by
    rw [hε, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, map_mul, map_mul, hae, hae, hy,
      ← map_mul, ← map_mul, ← map_add, ← map_sub, omega_mul_omega_eq_algebraMap, sub_self, map_zero]
  have hsq : ε * ε = 0 := by
    have h5 : ε * ε ∈ I ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul hεI hεI
    rwa [hI, Ideal.mem_bot] at h5
  obtain ⟨p, q, hpq⟩ := H B x y ε hε hsq
  obtain ⟨F, hF⟩ := exists_hom _ _ hpq
  have hz : ∀ t : B, Ideal.Quotient.mk I (ε * t) = 0 := fun t =>
    Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_right t hεI)
  refine ⟨F, hom_eq _ _ ?_ ?_⟩
  · change Ideal.Quotient.mk I (F (algebraMap k[X] _ X)) = _
    rw [hF]
    change Ideal.Quotient.mk I (aeval _ X + aeval _ (0 : k[X]) * _) = _
    rw [map_zero, zero_mul, add_zero, aeval_X, map_add, hz, add_zero, hx]
  · change Ideal.Quotient.mk I (F ω) = _
    rw [hF]
    change Ideal.Quotient.mk I (aeval _ (0 : k[X]) + aeval _ (1 : k[X]) * _) = _
    rw [map_zero, map_one, zero_add, one_mul, map_add, hz, add_zero, hy]

/-- The coordinate ring of `y² = xy + x³ + 1`. -/
abbrev A1 (k : Type u) [Field k] : Type u := QuadraticAlgebra k[X] (X ^ 3 + 1) X

/-- The coordinate ring at infinity, `v² = uv + u⁴ + u`. -/
abbrev B1 (k : Type u) [Field k] : Type u := QuadraticAlgebra k[X] (X ^ 4 + X) X

theorem two_zero (k : Type u) [Field k] [CharP k 2] (B : Type u) [CommRing B] [Algebra k B] :
    (2 : B) = 0 := by
  have h : ((2 : ℕ) : k) = 0 := CharP.cast_eq_zero k 2
  have h1 := congrArg (algebraMap k B) h
  rw [map_natCast, map_zero] at h1
  exact_mod_cast h1

theorem A1_smooth [CharP k 2] : Algebra.Smooth k (A1 k) := by
  refine smooth_quad _ _ fun B _ _ x y ε hd hε => ⟨y + x ^ 2, x ^ 3 + y + x ^ 2, ?_⟩
  have h2 := two_zero k B
  simp only [map_add, map_pow, map_one, aeval_X] at hd ⊢
  linear_combination (-2 * ε * x ^ 4 + ε * x ^ 3 * y - ε * x ^ 2 * y + ε) * h2
    + (-ε * x ^ 6 - 3 * ε * x ^ 4 * y - 3 * ε * x ^ 2 * y ^ 2 - ε * y ^ 3 + x ^ 6 - 2 * x ^ 5 - 5 * x ^ 3 * y - 3 * x * y ^ 2 + 1) * hε
    + (-ε - 1) * hd

theorem B1_smooth [CharP k 2] : Algebra.Smooth k (B1 k) := by
  refine smooth_quad _ _ fun B _ _ x y ε hd hε => ⟨y + 1, y + 1 + x ^ 3, ?_⟩
  have h2 := two_zero k B
  simp only [map_add, map_pow, aeval_X] at hd ⊢
  linear_combination (-ε * x ^ 3 * y - 2 * ε * x ^ 3) * h2
    + (-ε ^ 2 * y ^ 4 - 4 * ε ^ 2 * y ^ 3 - 6 * ε ^ 2 * y ^ 2 - 4 * ε ^ 2 * y - ε ^ 2 - 4 * ε * x * y ^ 3 - 12 * ε * x * y ^ 2 - 12 * ε * x * y - 4 * ε * x + x ^ 6 + x ^ 3 * y + x ^ 3 - 6 * x ^ 2 * y ^ 2 - 12 * x ^ 2 * y - 6 * x ^ 2 + 1) * hε
    + (-ε - 1) * hd

/-! ### The coordinate ring is a domain -/

theorem norm_aux {p q : k[X]} (h : p * p + X * p * q = (X ^ 3 + 1) * q * q) : q = 0 := by
  by_contra hq
  have h3 : (X ^ 3 + 1 : k[X]).natDegree = 3 := by compute_degree!
  have h30 : (X ^ 3 + 1 : k[X]) ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at h3
    omega
  have hr : ((X ^ 3 + 1) * q * q).natDegree = 3 + 2 * q.natDegree := by
    rw [natDegree_mul (mul_ne_zero h30 hq) hq, natDegree_mul h30 hq, h3]
    ring
  have hr0 : (X ^ 3 + 1) * q * q ≠ 0 := mul_ne_zero (mul_ne_zero h30 hq) hq
  have hf : p * p + X * p * q = p * (p + X * q) := by ring
  rw [← h, hf] at hr hr0
  have hp := left_ne_zero_of_mul hr0
  have hs := right_ne_zero_of_mul hr0
  rw [natDegree_mul hp hs] at hr
  have hXq : (X * q).natDegree = q.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero hq, natDegree_X, add_comm]
  rcases lt_trichotomy p.natDegree (q.natDegree + 1) with h1 | h1 | h1
  · rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hXq] at hr
    omega
  · have h4 := natDegree_add_le p (X * q)
    rw [hXq, h1, max_self] at h4
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)] at hr
    omega

instance A1_domain : IsDomain (A1 k) := by
  have h1 : ∀ z : A1 k, norm z = 0 → z = 0 := by
    intro z hz
    rw [norm_def] at hz
    have h2 : z.im = 0 := norm_aux (p := z.re) (by linear_combination hz)
    rw [h2] at hz
    have h3 : z.re = 0 := by
      have h4 : z.re * z.re = 0 := by linear_combination hz
      exact mul_self_eq_zero.1 h4
    exact QuadraticAlgebra.ext h3 h2
  haveI : NoZeroDivisors (A1 k) := ⟨fun {z w} h => by
    have h2 : norm z * norm w = 0 := by rw [← map_mul, h, QuadraticAlgebra.norm_zero]
    exact (mul_eq_zero.1 h2).imp (h1 z) (h1 w)⟩
  exact NoZeroDivisors.to_isDomain _

/-! ### The filtration by the order of the pole -/

/-- Functions with a pole of order at most `n` (in units of the pole of `x`) at infinity. -/
def fil (n : ℕ) : Submodule k (A1 k) where
  carrier := {z | z.re.degree ≤ (n : WithBot ℕ) ∧ (z.im * X ^ 2).degree ≤ (n : WithBot ℕ)}
  add_mem' {z w} hz hw := by
    refine ⟨(degree_add_le _ _).trans (max_le hz.1 hw.1), ?_⟩
    rw [im_add, add_mul]
    exact (degree_add_le _ _).trans (max_le hz.2 hw.2)
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · rw [re_zero, degree_zero]
      exact bot_le
    · rw [im_zero, zero_mul, degree_zero]
      exact bot_le
  smul_mem' c z hz := by
    refine ⟨?_, ?_⟩
    · rw [re_smul]
      exact (degree_smul_le _ _).trans hz.1
    · rw [im_smul, smul_mul_assoc]
      exact (degree_smul_le _ _).trans hz.2

theorem deg_mul_le {p q : k[X]} {m n : ℕ} (hp : p.degree ≤ m) (hq : q.degree ≤ n) :
    (p * q).degree ≤ ((m + n : ℕ) : WithBot ℕ) := by
  rw [Nat.cast_add]
  exact (degree_mul_le _ _).trans (add_le_add hp hq)

theorem deg_shift {p q c : k[X]} {m n : ℕ} (hp : (p * X ^ 2).degree ≤ (m : WithBot ℕ))
    (hq : (q * X ^ 2).degree ≤ (n : WithBot ℕ)) (hc : c.degree ≤ 4) :
    (c * p * q).degree ≤ ((m + n : ℕ) : WithBot ℕ) := by
  have h1 := deg_mul_le hp hq
  have h2 : p * X ^ 2 * (q * X ^ 2) = X ^ 4 * (p * q) := by ring
  rw [h2, degree_mul, degree_X_pow] at h1
  rw [mul_assoc, degree_mul]
  exact (add_le_add hc le_rfl).trans h1

theorem fil_mul {m n : ℕ} {z w : A1 k} (hz : z ∈ fil m) (hw : w ∈ fil n) : z * w ∈ fil (m + n) := by
  have c1 : (X ^ 3 + 1 : k[X]).degree ≤ 4 := by
    compute_degree
    norm_num
  have c2 : (X ^ 3 : k[X]).degree ≤ 4 := by
    compute_degree
    norm_num
  refine ⟨?_, ?_⟩
  · rw [re_mul]
    exact (degree_add_le _ _).trans (max_le (deg_mul_le hz.1 hw.1) (deg_shift hz.2 hw.2 c1))
  · have e : (z * w).im * X ^ 2 = z.re * (w.im * X ^ 2) + (z.im * X ^ 2) * w.re
        + X ^ 3 * z.im * w.im := by
      rw [im_mul]
      ring
    rw [e]
    refine (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact deg_mul_le hz.1 hw.2
    · exact deg_mul_le hz.2 hw.1
    · exact deg_shift hz.2 hw.2 c2

/-- The function `x`. -/
noncomputable def xx : A1 k := algebraMap k[X] _ X

theorem alg_mem {p : k[X]} {n : ℕ} (h : p.degree ≤ n) : (algebraMap k[X] (A1 k) p) ∈ fil n := by
  refine ⟨h, ?_⟩
  rw [algebraMap_im, zero_mul, degree_zero]
  exact bot_le

theorem one_mem_fil (n : ℕ) : (1 : A1 k) ∈ fil n := by
  have h := alg_mem (k := k) (p := 1) (n := n) (degree_one_le.trans (by exact_mod_cast Nat.zero_le n))
  rwa [map_one] at h

theorem xx_pow_mem (n : ℕ) : (xx ^ n : A1 k) ∈ fil n := by
  have h := alg_mem (k := k) (p := X ^ n) (n := n) (degree_X_pow n).le
  rwa [map_pow] at h

theorem omega_mem : (ω : A1 k) ∈ fil 2 := by
  refine ⟨?_, ?_⟩
  · rw [omega_re, degree_zero]
    exact bot_le
  · rw [omega_im, one_mul, degree_X_pow]

theorem fil_mono {m n : ℕ} (h : m ≤ n) {z : A1 k} (hz : z ∈ fil m) : z ∈ fil n := by
  have h1 : ((m : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by exact_mod_cast h
  exact ⟨hz.1.trans h1, hz.2.trans h1⟩

theorem exists_fil (z : A1 k) : ∃ n, z ∈ fil n := by
  refine ⟨max z.re.natDegree (z.im * X ^ 2).natDegree, ?_, ?_⟩
  · exact (degree_le_natDegree (p := z.re)).trans (WithBot.coe_le_coe.2 (le_max_left _ _))
  · exact (degree_le_natDegree (p := z.im * X ^ 2)).trans
      (WithBot.coe_le_coe.2 (le_max_right _ _))

theorem xx_ne : (xx : A1 k) ≠ 0 := by
  intro h
  have h1 : (X : k[X]) = 0 := by
    have h2 := congrArg QuadraticAlgebra.re h
    rwa [re_zero] at h2
  exact X_ne_zero h1

theorem omega_sq : (ω : A1 k) * ω = xx ^ 3 + 1 + xx * ω := by
  rw [omega_mul_omega_eq_algebraMap, map_add, map_pow, map_one]
  rfl

/-- The function `y / x` is not a sum of a function regular on the affine part and one regular at
infinity. -/
theorem no_split {n : ℕ} {a b : A1 k} (hb : b ∈ fil n) : ω * xx ^ n ≠ a * xx ^ (n + 1) + b * xx := by
  intro h
  have h1 := congrArg QuadraticAlgebra.im h
  have h2 : ∀ (m : ℕ) (z : A1 k), (z * xx ^ m).im = z.im * X ^ m := by
    intro m z
    have h3 : (xx ^ m : A1 k) = algebraMap k[X] _ (X ^ m) := (map_pow _ _ _).symm
    rw [h3, im_mul, algebraMap_im, algebraMap_re]
    ring
  have h4 : (b * xx).im = b.im * X := by
    have h5 := h2 1 b
    rwa [pow_one, pow_one] at h5
  rw [im_add, h2, h2, h4, omega_im, one_mul] at h1
  have h6 : (X ^ (n + 1) : k[X]) = a.im * X ^ (n + 2) + b.im * X ^ 2 := by
    linear_combination X * h1
  have h7 := congrArg (fun p : k[X] => p.coeff (n + 1)) h6
  have h8 : (b.im * X ^ 2).coeff (n + 1) = 0 :=
    coeff_eq_zero_of_degree_lt (hb.2.trans_lt (by exact_mod_cast Nat.lt_succ_self n))
  simp only [coeff_add] at h7
  rw [coeff_X_pow_self, h8, coeff_mul_X_pow', if_neg (by omega), add_zero] at h7
  exact one_ne_zero h7

end Charts

/-! ### The graded ring of the curve -/

section Graded

open Polynomial QuadraticAlgebra

variable {k : Type u} [Field k]

/-- The graded ring `⨁ fil n · T ^ n`, as a subalgebra of the polynomial ring over the coordinate
ring. -/
def RS (k : Type u) [Field k] : Subalgebra k (A1 k)[X] where
  carrier := {p | ∀ n, p.coeff n ∈ fil n}
  mul_mem' {p q} hp hq n := by
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun ij h => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 h]
    exact fil_mul (hp _) (hq _)
  add_mem' {p q} hp hq n := by
    rw [coeff_add]
    exact Submodule.add_mem _ (hp n) (hq n)
  algebraMap_mem' r n := by
    rw [Polynomial.algebraMap_apply, coeff_C]
    split_ifs with h
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (one_mem_fil n)
    · exact Submodule.zero_mem _

/-- The graded ring as a type. -/
def RR (k : Type u) [Field k] : Type u := ↥(RS k)

noncomputable instance RR_ring : CommRing (RR k) := inferInstanceAs (CommRing (RS k))

noncomputable instance RR_alg : Algebra k (RR k) := inferInstanceAs (Algebra k (RS k))

instance RR_dom : IsDomain (RR k) := inferInstanceAs (IsDomain (RS k))

/-- The inclusion into the polynomial ring. -/
noncomputable def toP : RR k →+* (A1 k)[X] := (RS k).val.toRingHom

theorem toP_inj : Function.Injective (toP (k := k)) := Subtype.val_injective

theorem RR_coeff (z : RR k) (n : ℕ) : (toP z).coeff n ∈ fil n := z.2 n

/-- The homogeneous elements of degree `n`. -/
def gr (n : ℕ) : Submodule k (RR k) where
  carrier := {z | ∀ m, m ≠ n → (toP z).coeff m = 0}
  add_mem' {z w} hz hw m hm := by
    change ((toP z) + (toP w)).coeff m = 0
    rw [coeff_add, hz m hm, hw m hm, add_zero]
  zero_mem' m _ := coeff_zero m
  smul_mem' c z hz m hm := by
    change (c • (toP z)).coeff m = 0
    rw [coeff_smul, hz m hm, smul_zero]

/-- The element `a T ^ n`. -/
noncomputable def mon (n : ℕ) (a : A1 k) (ha : a ∈ fil n) : RR k :=
  ⟨monomial n a, fun m => by
    rw [coeff_monomial]
    split_ifs with h
    · exact h ▸ ha
    · exact Submodule.zero_mem _⟩

theorem mon_mem (n : ℕ) (a : A1 k) (ha : a ∈ fil n) : mon n a ha ∈ gr n := fun m hm => by
  change (monomial n a).coeff m = 0
  rw [coeff_monomial, if_neg hm.symm]

theorem gr_eq {n : ℕ} {z : RR k} (hz : z ∈ gr n) :
    z = mon n ((toP z).coeff n) (RR_coeff z n) := by
  refine toP_inj (Polynomial.ext fun m => ?_)
  change _ = (monomial n _).coeff m
  rw [coeff_monomial]
  split_ifs with h
  · rw [h]
  · exact hz m fun h' => h h'.symm

instance gr_monoid : SetLike.GradedMonoid (gr (k := k)) where
  one_mem m hm := by
    change (1 : (A1 k)[X]).coeff m = 0
    rw [coeff_one, if_neg hm]
  mul_mem i j z w hz hw m hm := by
    change ((toP z) * (toP w)).coeff m = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun ij h => ?_
    by_cases h1 : ij.1 = i
    · have h2 : ij.2 ≠ j := fun h2 => hm (by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 h, h1, h2])
      rw [hw _ h2, mul_zero]
    · rw [hz _ h1, zero_mul]

theorem coeff_coe (x : DirectSum ℕ fun n => gr (k := k) n) (m : ℕ) :
    (toP (DirectSum.coeAddMonoidHom (gr (k := k)) x)).coeff m
      = (toP (x m : RR k)).coeff m := by
  induction x using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    rfl
  | of i a =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases h : i = m
    · subst h
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      exact a.2 m (Ne.symm h)
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply]
    change ((toP (DirectSum.coeAddMonoidHom (gr (k := k)) x))
      + (toP (DirectSum.coeAddMonoidHom (gr (k := k)) y))).coeff m
        = ((toP (x m : RR k)) + (toP (y m : RR k))).coeff m
    rw [coeff_add, coeff_add, hx, hy]

theorem gr_internal : DirectSum.IsInternal (gr (k := k)) := by
  constructor
  · intro x y hxy
    refine DFinsupp.ext fun m => Subtype.ext (toP_inj (Polynomial.ext fun l => ?_))
    change (toP (x m : RR k)).coeff l = (toP (y m : RR k)).coeff l
    by_cases h : l = m
    · subst h
      rw [← coeff_coe, ← coeff_coe, hxy]
    · exact ((x m).2 l h).trans ((y m).2 l h).symm
  · intro z
    refine ⟨∑ n ∈ (toP z).support, DirectSum.of (fun n => gr (k := k) n) n
      ⟨mon n ((toP z).coeff n) (RR_coeff z n), mon_mem _ _ _⟩, ?_⟩
    rw [map_sum]
    refine toP_inj ?_
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [map_sum]
    exact (as_sum_support (toP z)).symm

noncomputable instance gr_ring : GradedRing (gr (k := k)) :=
  { gr_monoid, gr_internal.chooseDecomposition with }

/-- The element `T`. -/
noncomputable def tt : RR k := mon 1 1 (one_mem_fil 1)
/-- The element `x T`. -/
noncomputable def ss : RR k := mon 1 xx (by have h := xx_pow_mem (k := k) 1; rwa [pow_one] at h)
/-- The element `y T ^ 2`. -/
noncomputable def ww : RR k := mon 2 ω omega_mem

theorem ww_sq : (ww : RR k) * ww = ss * tt * ww + ss ^ 3 * tt + tt ^ 4 := by
  refine toP_inj ?_
  change monomial 2 (ω : A1 k) * monomial 2 ω = monomial 1 xx * monomial 1 1 * monomial 2 ω
    + monomial 1 xx ^ 3 * monomial 1 1 + monomial 1 1 ^ 4
  have h := congrArg (C : A1 k →+* (A1 k)[X]) omega_sq
  simp only [map_add, map_mul, map_pow, map_one] at h
  simp only [← C_mul_X_pow_eq_monomial, map_one]
  linear_combination X ^ 4 * h

theorem alg_monomial (i : ℕ) (c : k) :
    algebraMap k[X] (A1 k) (monomial i c) = algebraMap k (A1 k) c * xx ^ i := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  rfl

theorem adj_top : Algebra.adjoin (gr (k := k) 0) ({tt, ss, ww} : Set (RR k)) = ⊤ := by
  let Q := Algebra.adjoin (gr (k := k) 0) ({tt, ss, ww} : Set (RR k))
  have ht : tt ∈ Q := Algebra.subset_adjoin (by simp)
  have hs : ss ∈ Q := Algebra.subset_adjoin (by simp)
  have hw : ww ∈ Q := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : k, algebraMap k (RR k) c ∈ Q := fun c =>
    Q.algebraMap_mem ⟨algebraMap k (RR k) c, SetLike.algebraMap_mem_graded _ c⟩
  have h1 : ∀ (n : ℕ) (p : k[X]) (h : p.degree ≤ n),
      mon n (algebraMap k[X] (A1 k) p) (alg_mem h) ∈ Q := by
    intro n p h
    let N : AddSubmonoid (A1 k) :=
      { carrier := {a | ∃ h : a ∈ fil n, mon n a h ∈ Q}
        zero_mem' := by
          refine ⟨Submodule.zero_mem _, ?_⟩
          have e : mon n (0 : A1 k) (Submodule.zero_mem _) = 0 := toP_inj (monomial_zero_right n)
          rw [e]
          exact Q.zero_mem
        add_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          refine ⟨Submodule.add_mem _ ha hb, ?_⟩
          have e : mon n (a + b) (Submodule.add_mem _ ha hb) = mon n a ha + mon n b hb :=
            toP_inj (map_add (monomial n) a b)
          rw [e]
          exact Q.add_mem ha' hb' }
    have h2 : algebraMap k[X] (A1 k) p ∈ N := by
      rw [as_sum_range' p (n + 1) (Nat.lt_succ_of_le (natDegree_le_of_degree_le h)), map_sum]
      refine AddSubmonoid.sum_mem _ fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [alg_monomial]
      have h3 : algebraMap k (A1 k) (p.coeff i) * xx ^ i ∈ fil n := by
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (fil_mono hin (xx_pow_mem i))
      refine ⟨h3, ?_⟩
      have e : mon n _ h3 = algebraMap k (RR k) (p.coeff i) * ss ^ i * tt ^ (n - i) := by
        refine toP_inj ?_
        change monomial n _ = C (algebraMap k (A1 k) (p.coeff i)) * monomial 1 xx ^ i
          * monomial 1 1 ^ (n - i)
        rw [monomial_pow, monomial_pow, one_pow, one_mul, one_mul, C_mul_monomial,
          monomial_mul_monomial, mul_one, Nat.add_sub_cancel' hin]
      rw [e]
      exact Q.mul_mem (Q.mul_mem (hc _) (Q.pow_mem hs i)) (Q.pow_mem ht _)
    obtain ⟨_, h4⟩ := h2
    exact h4
  have h7 : ∀ (n : ℕ) (a : A1 k) (h3 : a ∈ fil n), mon n a h3 ∈ Q := by
    intro n a h3
    have ha : a = algebraMap k[X] _ a.re + algebraMap k[X] _ a.im * ω := by
      have h6 := mk_eq_add_smul_omega (a := (X ^ 3 + 1 : k[X])) (b := X) a.re a.im
      rwa [Algebra.smul_def] at h6
    by_cases hq : a.im = 0
    · have e : mon n a h3 = mon n (algebraMap k[X] (A1 k) a.re) (alg_mem h3.1) := by
        refine toP_inj (congrArg (monomial n) ?_)
        rw [hq, map_zero, zero_mul, add_zero] at ha
        exact ha
      rw [e]
      exact h1 _ _ h3.1
    · have h4 : a.im.natDegree + 2 ≤ n := by
        have h5 := natDegree_le_of_degree_le h3.2
        rwa [natDegree_mul_X_pow 2 hq] at h5
      have h5 : a.im.degree ≤ ((n - 2 : ℕ) : WithBot ℕ) := by
        have h6 : a.im.natDegree ≤ n - 2 := by omega
        exact degree_le_natDegree.trans (by exact_mod_cast h6)
      have e : mon n a h3 = mon n (algebraMap k[X] (A1 k) a.re) (alg_mem h3.1)
          + mon (n - 2) (algebraMap k[X] (A1 k) a.im) (alg_mem h5) * ww := by
        refine toP_inj ?_
        change monomial n a = monomial n (algebraMap k[X] (A1 k) a.re)
          + monomial (n - 2) (algebraMap k[X] (A1 k) a.im) * monomial 2 ω
        rw [monomial_mul_monomial, Nat.sub_add_cancel (by omega), ← map_add (monomial n), ← ha]
      rw [e]
      exact Q.add_mem (h1 _ _ h3.1) (Q.mul_mem (h1 _ _ h5) hw)
  refine eq_top_iff.2 fun z _ => ?_
  have h2 : z = ∑ n ∈ (toP z).support, mon n ((toP z).coeff n) (RR_coeff z n) := by
    refine toP_inj ?_
    rw [map_sum]
    exact as_sum_support (toP z)
  rw [h2]
  exact Q.sum_mem fun n _ => h7 _ _ _

instance RR_finite : Algebra.FiniteType (gr (k := k) 0) (RR k) := by
  classical
  refine ⟨⟨{tt, ss, ww}, ?_⟩⟩
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
  exact adj_top

theorem zero_bij : Function.Bijective (algebraMap k (gr (k := k) 0)) := by
  haveI : Nontrivial (gr (k := k) 0) := ⟨⟨1, 0, fun h => one_ne_zero (α := RR k)
    (congrArg Subtype.val h)⟩⟩
  refine ⟨(algebraMap k (gr (k := k) 0)).injective, fun z => ?_⟩
  have h1 := RR_coeff (z : RR k) 0
  have h2 : ((toP (z : RR k)).coeff 0).im = 0 := by
    by_contra hq
    have h5 := natDegree_le_of_degree_le h1.2
    rw [natDegree_mul_X_pow 2 hq] at h5
    omega
  refine ⟨((toP (z : RR k)).coeff 0).re.coeff 0, ?_⟩
  refine Subtype.ext (toP_inj (Polynomial.ext fun m => ?_))
  change (C (algebraMap k (A1 k) _)).coeff m = _
  rw [coeff_C]
  split_ifs with h
  · subst h
    refine QuadraticAlgebra.ext ?_ h2.symm
    exact (eq_C_of_degree_le_zero (h1.1.trans_eq Nat.cast_zero)).symm
  · exact (z.2 m h).symm

/-! ### The charts -/

/-- The function field. -/
abbrev LL (k : Type u) [Field k] : Type u := FractionRing (A1 k)

/-- Evaluation at `T = 1`. -/
noncomputable def evL : RR k →+* LL k :=
  (algebraMap (A1 k) (LL k)).comp ((evalRingHom 1).comp toP)

theorem evL_mon (n : ℕ) (a : A1 k) (ha : a ∈ fil n) :
    evL (mon n a ha) = algebraMap (A1 k) (LL k) a := by
  change algebraMap (A1 k) (LL k) (eval 1 (monomial n a)) = _
  rw [eval_monomial, one_pow, mul_one]

theorem evL_eq {n : ℕ} {z : RR k} (hz : z ∈ gr n) :
    ∃ a ∈ fil (k := k) n, evL z = algebraMap (A1 k) (LL k) a ∧ (a = 0 → z = 0) := by
  refine ⟨_, RR_coeff z n, (congrArg evL (gr_eq hz)).trans (evL_mon _ _ _), fun h => ?_⟩
  refine (gr_eq hz).trans (toP_inj ?_)
  change monomial n _ = 0
  rw [h, monomial_zero_right]

/-- The map from a homogeneous localization to the function field. -/
noncomputable def Th (f : RR k) (hf : evL f ≠ 0) :
    HomogeneousLocalization.Away (gr (k := k)) f →+* LL k :=
  (Localization.awayLift evL f (isUnit_iff_exists_inv.mpr ⟨(evL f)⁻¹, mul_inv_cancel₀ hf⟩)).comp
    (algebraMap (HomogeneousLocalization.Away (gr (k := k)) f) (Localization.Away f))

theorem Th_mk (f : RR k) (hf : evL f ≠ 0) {d : ℕ} (hd : f ∈ gr d) (n : ℕ) (a : RR k)
    (ha : a ∈ gr (n • d)) :
    Th f hf (HomogeneousLocalization.Away.mk (gr (k := k)) hd n a ha) = evL a * ((evL f)⁻¹) ^ n :=
  Localization.awayLift_mk evL f a _ (mul_inv_cancel₀ hf) n

theorem inj_L : Function.Injective (algebraMap (A1 k) (LL k)) := IsFractionRing.injective _ _

theorem Th_inj (f : RR k) (hf : evL f ≠ 0) {d : ℕ} (hd : f ∈ gr d) :
    Function.Injective (Th f hf) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (gr (k := k)) hd z
  rw [Th_mk] at hz
  have h1 : evL a = 0 := (mul_eq_zero.1 hz).resolve_right (pow_ne_zero _ (inv_ne_zero hf))
  obtain ⟨b, -, hb, hb0⟩ := evL_eq ha
  rw [hb] at h1
  have h2 : a = 0 := hb0 (inj_L (h1.trans (map_zero _).symm))
  subst h2
  refine HomogeneousLocalization.val_injective _ ?_
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_zero]

theorem Th_val (f : RR k) (hf : evL f ≠ 0)
    (z : HomogeneousLocalization.Away (gr (k := k)) f) :
    Th f hf z = Localization.awayLift evL f
      (isUnit_iff_exists_inv.mpr ⟨(evL f)⁻¹, mul_inv_cancel₀ hf⟩) z.val := rfl

theorem Th_const (f : RR k) (hf : evL f ≠ 0) (c : k) :
    Th f hf (HomogeneousLocalization.fromZeroRingHom (gr (k := k)) _ (algebraMap k (gr (k := k) 0) c))
      = algebraMap k (LL k) c := by
  have h1 : (HomogeneousLocalization.fromZeroRingHom (gr (k := k)) (Submonoid.powers f)
      (algebraMap k (gr (k := k) 0) c)).val = algebraMap (RR k) (Localization.Away f)
        (algebraMap k (RR k) c) := Localization.mk_one_eq_algebraMap _
  rw [Th_val, h1]
  refine (IsLocalization.Away.lift_eq f _ _).trans ?_
  change algebraMap (A1 k) (LL k) (eval 1 (C (algebraMap k (A1 k) c))) = _
  rw [eval_C]
  exact (IsScalarTower.algebraMap_apply k (A1 k) (LL k) c).symm

theorem equiv_of_range {R S L : Type u} [CommRing R] [CommRing S] [CommRing L] (f : R →+* L)
    (g : S →+* L) (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ x, ∃ y, g y = f x)
    (h' : ∀ y, ∃ x, f x = g y) : ∃ e : R ≃+* S, ∀ x, g (e x) = f x := by
  choose e he using h
  let E : R →+* S :=
    { toFun := e
      map_one' := hg (by rw [he, map_one, map_one])
      map_zero' := hg (by rw [he, map_zero, map_zero])
      map_add' := fun x y => hg (by rw [he, map_add, map_add, he, he])
      map_mul' := fun x y => hg (by rw [he, map_mul, map_mul, he, he]) }
  refine ⟨RingEquiv.ofBijective E ⟨fun x y hxy => hf ?_, fun y => ?_⟩, he⟩
  · have h1 : e x = e y := hxy
    rw [← he, ← he, h1]
  · obtain ⟨x, hx⟩ := h' y
    exact ⟨x, hg ((he x).trans hx)⟩

theorem smooth_of_range {B R : Type u} [CommRing B] [Algebra k B] [CommRing R]
    (hB : Algebra.Smooth k B) (f : B →ₐ[k] LL k) (g : R →+* LL k) (hf : Function.Injective f)
    (hg : Function.Injective g) (h : ∀ x, ∃ y, g y = f x) (h' : ∀ y, ∃ x, f x = g y) (r : k →+* R)
    (hr : ∀ c, g (r c) = algebraMap k (LL k) c) : r.Smooth := by
  obtain ⟨e, he⟩ := equiv_of_range f.toRingHom g hf hg h h'
  letI := r.toAlgebra
  have h1 : ∀ c, e (algebraMap k B c) = algebraMap k R c := fun c =>
    hg ((he _).trans ((f.commutes c).trans (hr c).symm))
  haveI := hB
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := e) h1)

/-- The function `x` in the function field. -/
noncomputable def xL : LL k := algebraMap (A1 k) (LL k) xx
/-- The function `y` in the function field. -/
noncomputable def yL : LL k := algebraMap (A1 k) (LL k) ω

theorem xL_ne : (xL : LL k) ≠ 0 := fun h => xx_ne (inj_L (h.trans (map_zero _).symm))

theorem yL_sq : (yL : LL k) * yL = xL ^ 3 + 1 + xL * yL := by
  unfold yL xL
  rw [← map_mul, omega_sq, map_add, map_add, map_mul, map_pow, map_one]

theorem evL_tt : evL (tt : RR k) = 1 := (evL_mon _ _ _).trans (map_one _)
theorem evL_ss : evL (ss : RR k) = xL := evL_mon _ _ _
theorem evL_ww : evL (ww : RR k) = yL := evL_mon _ _ _

theorem tt_ne : evL (tt : RR k) ≠ 0 := by
  rw [evL_tt]
  exact one_ne_zero

theorem ss_ne : evL (ss : RR k) ≠ 0 := by
  rw [evL_ss]
  exact xL_ne

theorem ts_ne : evL (tt * ss : RR k) ≠ 0 := by
  rw [map_mul]
  exact mul_ne_zero tt_ne ss_ne

theorem tt_mem : (tt : RR k) ∈ gr 1 := mon_mem _ _ _
theorem ss_mem : (ss : RR k) ∈ gr 1 := mon_mem _ _ _
theorem ww_mem : (ww : RR k) ∈ gr 2 := mon_mem _ _ _
theorem ts_mem : (tt * ss : RR k) ∈ gr 2 := SetLike.mul_mem_graded tt_mem ss_mem

theorem chart_t [CharP k 2] : ((HomogeneousLocalization.fromZeroRingHom (gr (k := k))
    (Submonoid.powers tt)).comp (algebraMap k (gr (k := k) 0))).Smooth := by
  refine smooth_of_range A1_smooth (IsScalarTower.toAlgHom k (A1 k) (LL k)) (Th tt tt_ne) inj_L
    (Th_inj _ _ tt_mem) (fun x => ?_) (fun y => ?_) _ (Th_const _ _)
  · obtain ⟨n, hn⟩ := exists_fil x
    have hn' : mon n x hn ∈ gr (n • 1) := by
      rw [smul_eq_mul, mul_one]
      exact mon_mem _ _ _
    refine ⟨HomogeneousLocalization.Away.mk _ tt_mem n _ hn', (Th_mk _ _ _ _ _ _).trans ?_⟩
    rw [evL_tt, inv_one, one_pow, mul_one]
    exact evL_mon _ _ _
  · obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (gr (k := k)) tt_mem y
    obtain ⟨b, -, hb, -⟩ := evL_eq ha
    refine ⟨b, Eq.symm ((Th_mk _ _ _ _ _ _).trans ?_)⟩
    rw [evL_tt, inv_one, one_pow, mul_one]
    exact hb

theorem reflect_eval (N : ℕ) (p : k[X]) (hp : p.natDegree ≤ N) {z : LL k} (hz : z ≠ 0) :
    aeval z⁻¹ (reflect N p) * z ^ N = aeval z p := by
  letI := invertibleOfNonzero hz
  have h := eval₂_reflect_mul_pow (algebraMap k (LL k)) z N p hp
  rwa [invOf_eq_inv] at h

theorem reflect_deg (N : ℕ) (p : k[X]) (hp : p.natDegree ≤ N) : (reflect N p).degree ≤ N := by
  refine (degree_le_iff_coeff_zero _ _).2 fun m hm => ?_
  have h1 : N < m := by exact_mod_cast hm
  rw [coeff_reflect, revAt_eq_self_of_lt h1]
  exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1)

theorem aeval_xL (p : k[X]) : aeval xL p = algebraMap (A1 k) (LL k) (algebraMap k[X] _ p) := by
  have h : aeval (xL : LL k) = (IsScalarTower.toAlgHom k (A1 k) (LL k)).comp
      (IsScalarTower.toAlgHom k k[X] (A1 k)) := by
    refine Polynomial.algHom_ext ?_
    rw [aeval_X]
    rfl
  exact DFunLike.congr_fun h p

theorem chart_s [CharP k 2] : ((HomogeneousLocalization.fromZeroRingHom (gr (k := k))
    (Submonoid.powers ss)).comp (algebraMap k (gr (k := k) 0))).Smooth := by
  have hx := xL_ne (k := k)
  have hu : (xL : LL k) * xL⁻¹ = 1 := mul_inv_cancel₀ hx
  obtain ⟨f, hf⟩ := exists_hom (a := (X ^ 4 + X : k[X])) (b := X) (xL⁻¹ : LL k) (yL * (xL⁻¹) ^ 2) (by
    simp only [map_add, map_pow, aeval_X]
    linear_combination (xL⁻¹) ^ 4 * yL_sq (k := k) + (xL⁻¹ * ((xL * xL⁻¹) ^ 2 + xL * xL⁻¹ + 1)
      + yL * (xL⁻¹) ^ 3) * hu)
  have key : ∀ z : B1 k, ∃ (n : ℕ) (a : A1 k), a ∈ fil n ∧
      f z = algebraMap (A1 k) (LL k) a * (xL⁻¹) ^ n ∧ (a = 0 → z = 0) := by
    intro z
    obtain ⟨N, h1, h2⟩ : ∃ N, z.re.natDegree ≤ N ∧ z.im.natDegree ≤ N :=
      ⟨max z.re.natDegree z.im.natDegree, le_max_left _ _, le_max_right _ _⟩
    have e1 := reflect_eval N z.re h1 (inv_ne_zero hx)
    have e2 := reflect_eval N z.im h2 (inv_ne_zero hx)
    rw [inv_inv, aeval_xL] at e1 e2
    refine ⟨N + 2, algebraMap k[X] _ (reflect N z.re) * xx ^ 2
      + algebraMap k[X] _ (reflect N z.im) * ω, ?_, ?_, fun h => ?_⟩
    · exact Submodule.add_mem _ (fil_mul (alg_mem (reflect_deg N _ h1)) (xx_pow_mem 2))
        (fil_mul (alg_mem (reflect_deg N _ h2)) omega_mem)
    · rw [hf, ← e1, ← e2, map_add, map_mul, map_mul, map_pow]
      change _ = (algebraMap (A1 k) (LL k) (algebraMap k[X] _ (reflect N z.re)) * xL ^ 2
        + algebraMap (A1 k) (LL k) (algebraMap k[X] _ (reflect N z.im)) * yL) * _
      rw [pow_add]
      linear_combination (-(algebraMap (A1 k) (LL k) (algebraMap k[X] _ (reflect N z.re))
        * (xL⁻¹) ^ N * (xL * xL⁻¹ + 1))) * hu
    · have h4 : (algebraMap k[X] (A1 k) (reflect N z.re) * xx ^ 2)
          = algebraMap k[X] (A1 k) (reflect N z.re * X ^ 2) := by
        rw [map_mul, map_pow]
        rfl
      rw [h4] at h
      have h5 := congrArg QuadraticAlgebra.im h
      have h6 := congrArg QuadraticAlgebra.re h
      simp only [im_add, im_mul, algebraMap_im, algebraMap_re, omega_re, omega_im, im_zero, mul_one,
        mul_zero, zero_mul, add_zero, zero_add] at h5
      simp only [re_add, re_mul, algebraMap_im, algebraMap_re, omega_re, omega_im, re_zero, mul_one,
        mul_zero, zero_mul, add_zero, zero_add] at h6
      refine QuadraticAlgebra.ext ?_ (reflect_eq_zero_iff.1 h5)
      exact reflect_eq_zero_iff.1 ((mul_eq_zero.1 h6).resolve_right (pow_ne_zero _ X_ne_zero))
  refine smooth_of_range B1_smooth f (Th ss ss_ne) ?_ (Th_inj _ _ ss_mem) (fun x => ?_) (fun y => ?_)
    _ (Th_const _ _)
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨n, a, -, h1, h2⟩ := key z
    rw [hz] at h1
    have h3 := (mul_eq_zero.1 h1.symm).resolve_right (pow_ne_zero _ (inv_ne_zero hx))
    exact h2 (inj_L (h3.trans (map_zero _).symm))
  · obtain ⟨n, a, ha, h1, -⟩ := key x
    have hn' : mon n a ha ∈ gr (n • 1) := by
      rw [smul_eq_mul, mul_one]
      exact mon_mem _ _ _
    refine ⟨HomogeneousLocalization.Away.mk _ ss_mem n _ hn', (Th_mk _ _ _ _ _ _).trans ?_⟩
    rw [evL_ss, evL_mon, h1]
  · obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (gr (k := k)) ss_mem y
    obtain ⟨b, hb, hb1, -⟩ := evL_eq ha
    rw [smul_eq_mul, mul_one] at hb
    have hb2 : algebraMap (A1 k) (LL k) b = aeval xL b.re + aeval xL b.im * yL := by
      have h6 := mk_eq_add_smul_omega (a := (X ^ 3 + 1 : k[X])) (b := X) b.re b.im
      rw [Algebra.smul_def] at h6
      rw [aeval_xL, aeval_xL]
      unfold yL
      rw [← map_mul, ← map_add]
      exact congrArg _ h6
    have hr : ∀ (N : ℕ) (p : k[X]), p.natDegree ≤ N →
        aeval (xL⁻¹ : LL k) (reflect N p) = aeval xL p * (xL⁻¹) ^ N := by
      intro N p hp
      rw [← reflect_eval N p hp hx, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
    have hval : Th ss ss_ne (HomogeneousLocalization.Away.mk (gr (k := k)) ss_mem n a ha)
        = (aeval xL b.re + aeval xL b.im * yL) * (xL⁻¹) ^ n := by
      rw [Th_mk, evL_ss, hb1, hb2]
    rw [hval]
    by_cases hq : b.im = 0
    · refine ⟨⟨reflect n b.re, 0⟩, ?_⟩
      rw [hf, hq]
      change aeval _ (reflect n b.re) + aeval _ (0 : k[X]) * _ = _
      rw [map_zero, map_zero, zero_mul, zero_mul, add_zero, add_zero,
        hr n _ (natDegree_le_of_degree_le hb.1)]
    · have h4 : b.im.natDegree + 2 ≤ n := by
        have h5 := natDegree_le_of_degree_le hb.2
        rwa [natDegree_mul_X_pow 2 hq] at h5
      refine ⟨⟨reflect n b.re, reflect (n - 2) b.im⟩, ?_⟩
      rw [hf]
      change aeval _ (reflect n b.re) + aeval _ (reflect (n - 2) b.im) * _ = _
      rw [hr n _ (natDegree_le_of_degree_le hb.1), hr (n - 2) _ (by omega)]
      have h5 : (xL⁻¹ : LL k) ^ (n - 2) * (xL⁻¹) ^ 2 = (xL⁻¹) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      linear_combination (aeval xL b.im * yL) * h5

/-! ### No power of `y / x` is a coboundary -/

theorem no_split_pow [CharP k 2] (e : ℕ) {n : ℕ} {a b : A1 k} (hb : b ∈ fil n) :
    (yL * xL⁻¹ : LL k) ^ 2 ^ e
      ≠ algebraMap (A1 k) (LL k) b * (xL⁻¹) ^ n - algebraMap (A1 k) (LL k) a := by
  have hx := xL_ne (k := k)
  have hu : (xL : LL k) * xL⁻¹ = 1 := mul_inv_cancel₀ hx
  have h2 := two_zero k (LL k)
  let R : LL k → Prop := fun z => ∃ (a : A1 k) (n : ℕ) (b : A1 k), b ∈ fil n ∧
    z = algebraMap (A1 k) (LL k) a + algebraMap (A1 k) (LL k) b * (xL⁻¹) ^ n
  have hxx : ∀ n : ℕ, algebraMap (A1 k) (LL k) (xx ^ n) * (xL⁻¹) ^ n = 1 := by
    intro n
    rw [map_pow]
    change xL ^ n * _ = 1
    rw [← mul_pow, hu, one_pow]
  have hadd : ∀ z w, R z → R w → R (z + w) := by
    rintro z w ⟨a, n, b, hb, rfl⟩ ⟨a', n', b', hb', rfl⟩
    refine ⟨a + a', n + n', b * xx ^ n' + b' * xx ^ n, Submodule.add_mem _ (fil_mul hb (xx_pow_mem n'))
      (by rw [add_comm n n']; exact fil_mul hb' (xx_pow_mem n)), ?_⟩
    rw [map_add, map_add, map_mul, map_mul, pow_add]
    linear_combination (-(algebraMap (A1 k) (LL k) b * (xL⁻¹) ^ n)) * hxx n'
      - (algebraMap (A1 k) (LL k) b' * (xL⁻¹) ^ n') * hxx n
  have hsq : ∀ z, R z → R (z ^ 2) := by
    rintro z ⟨a, n, b, hb, rfl⟩
    refine ⟨a ^ 2, n + n, b * b, fil_mul hb hb, ?_⟩
    rw [map_pow, map_mul, pow_add]
    linear_combination (algebraMap (A1 k) (LL k) a * algebraMap (A1 k) (LL k) b * (xL⁻¹) ^ n) * h2
  have hstep : (yL * xL⁻¹ : LL k) ^ 2 = yL * xL⁻¹ + (xL + (xL⁻¹) ^ 2) := by
    linear_combination (xL⁻¹) ^ 2 * yL_sq (k := k) + (xL * (xL * xL⁻¹ + 1) + yL * xL⁻¹) * hu
  have hr0 : R (xL + (xL⁻¹) ^ 2) := by
    refine ⟨xx, 2, 1, one_mem_fil 2, ?_⟩
    rw [map_one, one_mul]
    rfl
  have hall : ∀ e : ℕ, R ((yL * xL⁻¹ : LL k) ^ 2 ^ e - yL * xL⁻¹) := by
    intro e
    induction e with
    | zero =>
      refine ⟨0, 0, 0, Submodule.zero_mem _, ?_⟩
      rw [pow_zero, pow_one, sub_self, map_zero, zero_mul, add_zero]
    | succ e ih =>
      have h3 : (yL * xL⁻¹ : LL k) ^ 2 ^ (e + 1) - yL * xL⁻¹
          = ((yL * xL⁻¹) ^ 2 ^ e - yL * xL⁻¹) ^ 2 + (xL + (xL⁻¹) ^ 2) := by
        rw [pow_succ 2 e, pow_mul]
        generalize (yL * xL⁻¹ : LL k) ^ 2 ^ e = G
        linear_combination (G * (yL * xL⁻¹) - (yL * xL⁻¹) ^ 2) * h2 + hstep
      rw [h3]
      exact hadd _ _ (hsq _ ih) hr0
  intro h
  have h4 : R ((yL * xL⁻¹ : LL k) ^ 2 ^ e) := by
    refine ⟨-a, n, b, hb, ?_⟩
    rw [h, map_neg]
    ring
  have h5 : (yL * xL⁻¹ : LL k)
      = (yL * xL⁻¹) ^ 2 ^ e + ((yL * xL⁻¹) ^ 2 ^ e - yL * xL⁻¹) := by
    generalize (yL * xL⁻¹ : LL k) ^ 2 ^ e = G
    linear_combination (yL * xL⁻¹ - G) * h2
  have h6 : R (yL * xL⁻¹) := by
    rw [h5]
    exact hadd _ _ h4 (hall e)
  obtain ⟨a', n', b', hb', h6⟩ := h6
  refine no_split (a := a') hb' (inj_L ?_)
  rw [map_add, map_mul, map_mul, map_mul, map_pow, map_pow]
  change yL * xL ^ n' = algebraMap (A1 k) (LL k) a' * xL ^ (n' + 1) + algebraMap (A1 k) (LL k) b' * xL
  have h8 : (xL : LL k) ^ n' * (xL⁻¹) ^ n' = 1 := by rw [← mul_pow, hu, one_pow]
  linear_combination (xL ^ (n' + 1)) * h6 - (yL * xL ^ n') * hu
    + (algebraMap (A1 k) (LL k) b' * xL) * h8

end Graded

/-! ### The curve -/

section Curve

open QuadraticAlgebra

variable (k : Type u) [Field k]

/-- The projective curve. -/
noncomputable abbrev XX : Scheme.{u} := Proj (gr (k := k))

variable {k}

theorem cover_top : Proj.basicOpen (gr (k := k)) tt ⊔ Proj.basicOpen (gr (k := k)) ss = ⊤ := by
  have h := Proj.iSup_basicOpen_eq_top' (gr (k := k)) (ι := ({tt, ss, ww} : Set (RR k)))
    (fun i => i.1) (fun i => by
      rcases i with ⟨i, rfl | rfl | rfl⟩
      · exact ⟨1, tt_mem⟩
      · exact ⟨1, ss_mem⟩
      · exact ⟨2, ww_mem⟩) (by
      have e : Set.range (fun i : ({tt, ss, ww} : Set (RR k)) => i.1) = {tt, ss, ww} :=
        Subtype.range_coe
      rw [e]
      exact adj_top)
  refine top_le_iff.1 fun x hx => ?_
  rw [← h] at hx
  obtain ⟨⟨i, hi⟩, hxi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  have hxi' : i ∉ x.asHomogeneousIdeal.toIdeal := hxi
  by_contra hn
  have h1 : tt ∈ x.asHomogeneousIdeal.toIdeal := by
    by_contra h1
    exact hn (Or.inl h1)
  have h2 : ss ∈ x.asHomogeneousIdeal.toIdeal := by
    by_contra h2
    exact hn (Or.inr h2)
  have h3 : ww ∈ x.asHomogeneousIdeal.toIdeal := by
    have h4 : (ww : RR k) * ww ∈ x.asHomogeneousIdeal.toIdeal := by
      rw [ww_sq]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ h1)) ?_
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h1)
      · exact Ideal.pow_mem_of_mem _ h1 4 (by norm_num)
    exact (x.isPrime.mem_or_mem h4).elim id id
  rcases hi with rfl | rfl | rfl
  exacts [hxi' h1, hxi' h2, hxi' h3]

/-- The generic point. -/
noncomputable def genPt : ProjectiveSpectrum (gr (k := k)) where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le h := by
    have h1 : (tt : RR k) ∈ HomogeneousIdeal.irrelevant (gr (k := k)) :=
      HomogeneousIdeal.mem_irrelevant_of_mem (gr (k := k)) one_pos tt_mem
    have h2 : (tt : RR k) = 0 := h h1
    exact tt_ne (by rw [h2, map_zero])

theorem XX_irreducible : IrreducibleSpace (XX k) := by
  rw [irreducibleSpace_def]
  have h : closure ({(genPt : ProjectiveSpectrum (gr (k := k)))} : Set (XX k)) = ⊤ := by
    refine Set.eq_univ_of_forall fun x => mem_closure_iff.2 fun O hO hxO => ?_
    obtain ⟨_, ⟨f, rfl⟩, hxf, hfO⟩ :=
      (ProjectiveSpectrum.isTopologicalBasis_basic_opens (gr (k := k))).exists_subset_of_mem_open
        hxO hO
    refine ⟨genPt, hfO ?_, rfl⟩
    intro hf
    have h1 : f = 0 := hf
    exact hxf (h1 ▸ Submodule.zero_mem _)
  rw [← h]
  exact isIrreducible_singleton.closure

theorem XX_reduced : IsReduced (XX k) := by
  haveI : ∀ x : XX k, _root_.IsReduced ((XX k).presheaf.stalk x) := by
    intro x
    let p := x.asHomogeneousIdeal.toIdeal
    haveI : p.IsPrime := x.isPrime
    haveI : IsDomain (Localization p.primeCompl) :=
      IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
    haveI h1 : _root_.IsReduced (HomogeneousLocalization.AtPrime (gr (k := k)) p) :=
      isReduced_of_injective (algebraMap (HomogeneousLocalization.AtPrime (gr (k := k)) p)
        (Localization p.primeCompl)) (HomogeneousLocalization.val_injective _)
    exact isReduced_of_injective (Proj.stalkIso (gr (k := k)) x).hom.hom
      (Proj.stalkIso (gr (k := k)) x).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk _

theorem XX_integral : IsIntegral (XX k) := by
  haveI := XX_irreducible (k := k)
  haveI := XX_reduced (k := k)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The structure morphism. -/
noncomputable def ppi : XX k ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (gr (k := k)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (gr (k := k) 0)))

theorem ppi_proper : IsProper (ppi (k := k)) := by
  haveI h : IsIso (CommRingCat.ofHom (algebraMap k (gr (k := k) 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 zero_bij
  haveI : IsProper (Proj.toSpecZero (gr (k := k))) := inferInstance
  haveI : IsProper (Spec.map (CommRingCat.ofHom (algebraMap k (gr (k := k) 0)))) := inferInstance
  exact MorphismProperty.comp_mem _ _ _ ‹_› ‹_›

theorem ppi_chart {f : RR k} (hf : f ∈ gr 1) (h : ((HomogeneousLocalization.fromZeroRingHom
    (gr (k := k)) (Submonoid.powers f)).comp (algebraMap k (gr (k := k) 0))).Smooth) :
    Smooth ((Proj.basicOpen (gr (k := k)) f).ι ≫ ppi (k := k)) := by
  have e : Proj.awayι (gr (k := k)) f hf one_pos ≫ ppi (k := k)
      = Spec.map (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom
        (gr (k := k)) (Submonoid.powers f)).comp (algebraMap k (gr (k := k) 0)))) := by
    unfold ppi
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  have h1 : Smooth (Proj.awayι (gr (k := k)) f hf one_pos ≫ ppi (k := k)) := by
    rw [e]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).2 h
  have h2 : (Proj.basicOpen (gr (k := k)) f).ι ≫ ppi (k := k)
      = (Proj.basicOpenIsoSpec (gr (k := k)) f hf one_pos).hom ≫
        (Proj.awayι (gr (k := k)) f hf one_pos ≫ ppi (k := k)) := by
    unfold Proj.awayι
    rw [Category.assoc, Iso.hom_inv_id_assoc]
  rw [h2]
  exact MorphismProperty.comp_mem _ _ _ inferInstance h1

/-- Smoothness over an affine scheme can be checked on two affine open sets. -/
theorem smooth_two {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) (U : Bool → X.Opens)
    (hU : iSup U = ⊤) (hA : ∀ b, IsAffineOpen (U b)) (h : ∀ b, Smooth ((U b).ι ≫ f)) : Smooth f := by
  have hA' : ∀ b, IsAffine ((X.openCoverOfIsOpenCover U hU).X b) := fun b => hA b
  refine HasRingHomProperty.of_source_openCover (P := @Smooth) (X.openCoverOfIsOpenCover U hU)
    fun b => ?_
  haveI : IsAffine (U b : Scheme.{u}) := hA b
  exact HasRingHomProperty.appTop (P := @Smooth) ((U b).ι ≫ f) (h b)

theorem ppi_smooth [CharP k 2] : Smooth (ppi (k := k)) := by
  refine smooth_two _ (fun b : Bool => Proj.basicOpen (gr (k := k)) (if b then tt else ss)) ?_
    (fun b => ?_) fun b => ?_
  · refine top_le_iff.1 (cover_top.ge.trans (sup_le ?_ ?_))
    · exact le_iSup (fun b : Bool => Proj.basicOpen (gr (k := k)) (if b then tt else ss)) true
    · exact le_iSup (fun b : Bool => Proj.basicOpen (gr (k := k)) (if b then tt else ss)) false
  · cases b
    · exact Proj.isAffineOpen_basicOpen (gr (k := k)) ss ss_mem one_pos
    · exact Proj.isAffineOpen_basicOpen (gr (k := k)) tt tt_mem one_pos
  · cases b
    · exact ppi_chart ss_mem chart_s
    · exact ppi_chart tt_mem chart_t

theorem ppi_noetherian [CharP k 2] : IsLocallyNoetherian (XX k) := by
  haveI := ppi_smooth (k := k)
  haveI := ppi_proper (k := k)
  exact LocallyOfFiniteType.isLocallyNoetherian (ppi (k := k))

theorem XX_char [CharP k 2] (U : (XX k).Opens) : ((2 : ℕ) : Γ(XX k, U)) = 0 := by
  let f : k →+* Γ(XX k, U) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (ppi (k := k)).appTop ≫
    (XX k).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  rw [← map_natCast f 2, CharP.cast_eq_zero k 2, map_zero]

/-- Sections over a principal open set as elements of the homogeneous localization. -/
noncomputable def aS (f : RR k) : HomogeneousLocalization.Away (gr (k := k)) f →+*
    Γ(XX k, Proj.basicOpen (gr (k := k)) f) := (Proj.awayToSection (gr (k := k)) f).hom

theorem aS_bij {f : RR k} {n : ℕ} (hf : f ∈ gr n) (hn : 0 < n) : Function.Bijective (aS f) :=
  (Proj.basicOpenIsoAway (gr (k := k)) f hf hn).commRingCatIsoToRingEquiv.bijective

theorem aS_res {f g x : RR k} {n : ℕ} (hg : g ∈ gr n) (hx : x = f * g)
    (h : Proj.basicOpen (gr (k := k)) x ≤ Proj.basicOpen (gr (k := k)) f) (z) :
    res h (aS f z) = aS x (HomogeneousLocalization.awayMap (gr (k := k)) hg hx z) :=
  (congrArg (fun t : CommRingCat.of (HomogeneousLocalization.Away (gr (k := k)) f) ⟶
    Γ(XX k, Proj.basicOpen (gr (k := k)) x) => t.hom z)
    (Proj.awayMap_awayToSection (gr (k := k)) hg hx)).symm

theorem curve_exists (k : Type u) [Field k] [CharP k 2] :
    ∃ (X : Scheme.{u}) (π : X ⟶ Spec (CommRingCat.of k)) (_ : ∀ U : X.Opens, ((2 : ℕ) : Γ(X, U)) = 0)
      (U V : X.Opens) (g : Γ(X, U ⊓ V)), U ⊔ V = ⊤ ∧ IsLocallyNoetherian X ∧ IsIntegral X ∧
      IsProper π ∧ Smooth π ∧
      ∀ (e : ℕ) (a : Γ(X, U)) (b : Γ(X, V)), g ^ 2 ^ e
        ≠ res (inf_le_right : U ⊓ V ≤ V) b - res (inf_le_left : U ⊓ V ≤ U) a := by
  have hW : Proj.basicOpen (gr (k := k)) (tt * ss)
      = Proj.basicOpen (gr (k := k)) tt ⊓ Proj.basicOpen (gr (k := k)) ss :=
    Proj.basicOpen_mul _ _ _
  have hww : (ww : RR k) ∈ gr (1 • 2) := by
    rw [one_smul]
    exact ww_mem
  let g0 := HomogeneousLocalization.Away.mk (gr (k := k)) ts_mem 1 ww hww
  refine ⟨XX k, ppi, XX_char, Proj.basicOpen (gr (k := k)) tt, Proj.basicOpen (gr (k := k)) ss,
    res hW.ge (aS (tt * ss) g0), cover_top, ppi_noetherian, XX_integral, ppi_proper, ppi_smooth, fun e a b h => ?_⟩
  obtain ⟨za, rfl⟩ := (aS_bij tt_mem one_pos).2 a
  obtain ⟨zb, rfl⟩ := (aS_bij ss_mem one_pos).2 b
  have h1 := congrArg (res hW.le) h
  rw [map_pow, map_sub, res_res, res_res, res_res, res_self, aS_res ss_mem rfl,
    aS_res tt_mem (mul_comm tt ss), ← map_pow, ← map_sub] at h1
  have h2 := congrArg (Th (tt * ss) ts_ne) ((aS_bij ts_mem two_pos).1 h1)
  obtain ⟨n, a', ha', rfl⟩ := HomogeneousLocalization.Away.mk_surjective (gr (k := k)) tt_mem za
  obtain ⟨m, b', hb', rfl⟩ := HomogeneousLocalization.Away.mk_surjective (gr (k := k)) ss_mem zb
  have hts : (evL (tt * ss : RR k))⁻¹ = xL⁻¹ := by rw [map_mul, evL_tt, one_mul, evL_ss]
  obtain ⟨a2, -, ha3, -⟩ := evL_eq ha'
  obtain ⟨b2, hb2, hb3, -⟩ := evL_eq hb'
  rw [smul_eq_mul, mul_one] at hb2
  have e0 : Th (tt * ss : RR k) ts_ne g0 = yL * xL⁻¹ := by
    rw [Th_mk, hts, pow_one, evL_ww]
  have e1 : Th (tt * ss : RR k) ts_ne (HomogeneousLocalization.awayMap (gr (k := k)) ss_mem rfl
      (HomogeneousLocalization.Away.mk (gr (k := k)) tt_mem n a' ha')) = algebraMap (A1 k) (LL k) a2 := by
    rw [HomogeneousLocalization.awayMap_mk, Th_mk, hts, map_mul, map_pow, evL_ss, ha3, mul_assoc,
      ← mul_pow, mul_inv_cancel₀ xL_ne, one_pow, mul_one]
  have e2 : Th (tt * ss : RR k) ts_ne (HomogeneousLocalization.awayMap (gr (k := k)) tt_mem
      (mul_comm tt ss) (HomogeneousLocalization.Away.mk (gr (k := k)) ss_mem m b' hb'))
        = algebraMap (A1 k) (LL k) b2 * (xL⁻¹) ^ m := by
    rw [HomogeneousLocalization.awayMap_mk, Th_mk, hts, map_mul, map_pow, evL_tt, hb3, one_pow,
      mul_one]
  rw [map_pow, map_sub, e0, e1, e2] at h2
  exact no_split_pow e hb2 h2

end Curve

end OMA.mo_381045_proof

theorem OMA.solution : type_of% @OMA.S_mo_381045.main := by
  intro k _ _
  obtain ⟨X, π, hX, U, V, g, hUV, hN, h1, h2, h3, hg⟩ := OMA.mo_381045_proof.curve_exists k
  obtain ⟨E, i, q, w, hE⟩ := OMA.mo_381045_proof.of_curve hX hUV g hg
  exact ⟨X, π, hX, E, i, q, w, h1, h2, h3, hE⟩
