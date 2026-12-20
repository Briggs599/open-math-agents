import OMAStatements.S_mo_45362
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic

namespace OMA.S_mo_45362

section D219

theorem d219_mk {R : Type} [CommRing R] (S : Submonoid R)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (m : M) (s : S) :
    locMap S f (LocalizedModule.mk m s) = LocalizedModule.mk (f m) s := by
  first
  | exact LocalizedModule.liftOn_mk (f := fun p : M × S => LocalizedModule.mk (f p.1) p.2) _ m s
  | (simp only [locMap, LinearMap.coe_mk, AddHom.coe_mk]
     exact LocalizedModule.liftOn_mk _ m s)

theorem d219_divBy {R : Type} [CommRing R] (S : Submonoid R)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (s : S) (x : LocalizedModule S M) :
    locMap S f (LocalizedModule.divBy s x) = LocalizedModule.divBy s (locMap S f x) := by
  induction x using LocalizedModule.induction_on with
  | h m t =>
    simp only [LocalizedModule.divBy_apply, LocalizedModule.liftOn_mk, d219_mk]

theorem d219_ker {R : Type} [CommRing R] (S : Submonoid R)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (m : M) (s : S) (h : locMap S f (LocalizedModule.mk m s) = 0) :
    ∃ u : S, (u : R) • f m = 0 := by
  have h' : LocalizedModule.mk (f m) s = LocalizedModule.mk (0 : N) (1 : S) :=
    ((d219_mk S f m s).symm.trans h).trans (LocalizedModule.zero_mk (1 : S)).symm
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp h'
  refine ⟨u, ?_⟩
  simp only [one_smul, smul_zero, Submonoid.smul_def] at hu
  exact hu

theorem d219_exact {R : Type} [CommRing R] (S : Submonoid R)
    {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : IsExact f g) :
    IsExact (locMap S f) (locMap S g) := by
  unfold IsExact at h ⊢
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    induction x using LocalizedModule.induction_on with
    | h a s =>
      rw [d219_mk, d219_mk]
      have hfa : f a ∈ LinearMap.ker g := by
        rw [← h]; exact LinearMap.mem_range_self f a
      rw [LinearMap.mem_ker.mp hfa, LocalizedModule.zero_mk]
  · intro hy
    induction y using LocalizedModule.induction_on with
    | h b s =>
      obtain ⟨u, hu⟩ := d219_ker S g b s hy
      have hub : (u : R) • b ∈ LinearMap.range f := by
        rw [h, LinearMap.mem_ker, LinearMap.map_smul]; exact hu
      obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hub
      refine ⟨LocalizedModule.mk a (u * s), ?_⟩
      rw [d219_mk, ha]
      exact LocalizedModule.mk_cancel_common_left u s b

noncomputable def d219_psi {R : Type} [CommRing R] (S : Submonoid R)
    {M1 M2 : Type} [AddCommGroup M1] [Module R M1] [AddCommGroup M2] [Module R M2]
    (d1 : M1 →ₗ[R] M2) :
    LinearMap.ker d1 →ₗ[R] LinearMap.ker (locMap S d1) :=
  LinearMap.codRestrict (LinearMap.ker (locMap S d1))
    ((LocalizedModule.mkLinearMap S M1) ∘ₗ (LinearMap.ker d1).subtype)
    (fun x => by
      rw [LinearMap.mem_ker]
      show locMap S d1 (LocalizedModule.mk (x : M1) 1) = 0
      rw [d219_mk, LinearMap.mem_ker.mp x.2, LocalizedModule.zero_mk])

theorem d219_psi_val {R : Type} [CommRing R] (S : Submonoid R)
    {M1 M2 : Type} [AddCommGroup M1] [Module R M1] [AddCommGroup M2] [Module R M2]
    (d1 : M1 →ₗ[R] M2) (x : LinearMap.ker d1) :
    ((d219_psi S d1 x : LinearMap.ker (locMap S d1)) : LocalizedModule S M1) =
      LocalizedModule.mk (x : M1) 1 := rfl

theorem d219_psi_loc {R : Type} [CommRing R] (S : Submonoid R)
    {M1 M2 : Type} [AddCommGroup M1] [Module R M1] [AddCommGroup M2] [Module R M2]
    (d1 : M1 →ₗ[R] M2) : IsLocalizedModule S (d219_psi S d1) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      apply Subtype.ext
      have ha' : (s : R) • (a : LocalizedModule S M1) = 0 := congrArg Subtype.val ha
      calc (a : LocalizedModule S M1)
          = LocalizedModule.divBy s ((s : R) • (a : LocalizedModule S M1)) :=
            (LocalizedModule.divBy_mul_by s (a : LocalizedModule S M1)).symm
        _ = LocalizedModule.divBy s 0 := by rw [ha']
        _ = 0 := map_zero _
    · rintro ⟨x, hx⟩
      refine ⟨⟨LocalizedModule.divBy s x, ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, d219_divBy, LinearMap.mem_ker.mp hx, map_zero]
      · apply Subtype.ext
        exact LocalizedModule.mul_by_divBy s x
  surj := by
    rintro ⟨x, hx⟩
    induction x using LocalizedModule.induction_on with
    | h m u =>
      obtain ⟨c, hc⟩ := d219_ker S d1 m u (LinearMap.mem_ker.mp hx)
      refine ⟨(⟨(c : R) • m, ?_⟩, c * u), ?_⟩
      · rw [LinearMap.mem_ker, LinearMap.map_smul]; exact hc
      · apply Subtype.ext
        show ((c * u : S) : R) • LocalizedModule.mk m u = LocalizedModule.mk ((c : R) • m) 1
        rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [Submonoid.smul_def, Submonoid.coe_mul, OneMemClass.coe_one, one_smul,
          smul_smul, mul_comm (u : R) (c : R)]
  exists_of_eq := by
    intro a b hab
    have h1 : LocalizedModule.mk (a : M1) (1 : S) = LocalizedModule.mk (b : M1) 1 :=
      congrArg Subtype.val hab
    obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.mp h1
    refine ⟨c, Subtype.ext ?_⟩
    simp only [one_smul] at hc
    exact hc

noncomputable def d219_phi0 {R : Type} [CommRing R] (S : Submonoid R)
    {M0 M1 M2 : Type} [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1]
    [AddCommGroup M2] [Module R M2]
    (d0 : M0 →ₗ[R] M1) (d1 : M1 →ₗ[R] M2) :
    LinearMap.ker d1 →ₗ[R] (LinearMap.ker (locMap S d1) ⧸
      (LinearMap.range (locMap S d0)).comap (LinearMap.ker (locMap S d1)).subtype) :=
  Submodule.mkQ _ ∘ₗ d219_psi S d1

noncomputable def d219_phi {R : Type} [CommRing R] (S : Submonoid R)
    {M0 M1 M2 : Type} [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1]
    [AddCommGroup M2] [Module R M2]
    (d0 : M0 →ₗ[R] M1) (d1 : M1 →ₗ[R] M2) :
    (LinearMap.ker d1 ⧸ (LinearMap.range d0).comap (LinearMap.ker d1).subtype) →ₗ[R]
    (LinearMap.ker (locMap S d1) ⧸
      (LinearMap.range (locMap S d0)).comap (LinearMap.ker (locMap S d1)).subtype) :=
  Submodule.liftQ _ (d219_phi0 S d0 d1) (by
    intro x hx
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hx)
    rw [LinearMap.mem_ker, d219_phi0, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range]
    refine ⟨LocalizedModule.mk y 1, ?_⟩
    rw [d219_mk, hy]
    rfl)

theorem d219_phi_mk {R : Type} [CommRing R] (S : Submonoid R)
    {M0 M1 M2 : Type} [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1]
    [AddCommGroup M2] [Module R M2]
    (d0 : M0 →ₗ[R] M1) (d1 : M1 →ₗ[R] M2) (x : LinearMap.ker d1) :
    d219_phi S d0 d1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk (d219_psi S d1 x) := by
  rw [d219_phi, Submodule.liftQ_apply, d219_phi0, LinearMap.comp_apply, Submodule.mkQ_apply]

theorem d219_phi_loc {R : Type} [CommRing R] (S : Submonoid R)
    {M0 M1 M2 : Type} [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1]
    [AddCommGroup M2] [Module R M2]
    (d0 : M0 →ₗ[R] M1) (d1 : M1 →ₗ[R] M2) : IsLocalizedModule S (d219_phi S d0 d1) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro t ht
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      have ht' : Submodule.Quotient.mk ((s : R) • (⟨x, hx⟩ : LinearMap.ker (locMap S d1))) =
          (0 : LinearMap.ker (locMap S d1) ⧸
            (LinearMap.range (locMap S d0)).comap (LinearMap.ker (locMap S d1)).subtype) := by
        rw [Submodule.Quotient.mk_smul]; exact ht
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range] at ht'
      obtain ⟨y, hy⟩ := ht'
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨LocalizedModule.divBy s y, ?_⟩
      rw [d219_divBy, hy]
      exact LocalizedModule.divBy_mul_by s x
    · intro t
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      have hmem : LocalizedModule.divBy s x ∈ LinearMap.ker (locMap S d1) := by
        rw [LinearMap.mem_ker, d219_divBy, LinearMap.mem_ker.mp hx, map_zero]
      refine ⟨Submodule.Quotient.mk ⟨LocalizedModule.divBy s x, hmem⟩, ?_⟩
      rw [Module.algebraMap_end_apply, ← Submodule.Quotient.mk_smul]
      congr 1
      apply Subtype.ext
      exact LocalizedModule.mul_by_divBy s x
  surj := by
    intro t
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    induction x using LocalizedModule.induction_on with
    | h m u =>
      obtain ⟨c, hc⟩ := d219_ker S d1 m u (LinearMap.mem_ker.mp hx)
      have hmem : (c : R) • m ∈ LinearMap.ker d1 := by
        rw [LinearMap.mem_ker, LinearMap.map_smul]; exact hc
      refine ⟨(Submodule.Quotient.mk ⟨(c : R) • m, hmem⟩, c * u), ?_⟩
      rw [d219_phi_mk, Submonoid.smul_def, ← Submodule.Quotient.mk_smul]
      congr 1
      apply Subtype.ext
      show ((c * u : S) : R) • LocalizedModule.mk m u = LocalizedModule.mk ((c : R) • m) 1
      rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, Submonoid.coe_mul, OneMemClass.coe_one, one_smul,
        smul_smul, mul_comm (u : R) (c : R)]
  exists_of_eq := by
    intro a b hab
    have h0 : d219_phi S d0 d1 (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨⟨m, hm⟩, hz⟩ := Submodule.Quotient.mk_surjective _ (a - b)
    rw [← hz, d219_phi_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      LinearMap.mem_range] at h0
    obtain ⟨y, hy⟩ := h0
    induction y using LocalizedModule.induction_on with
    | h n t =>
      rw [d219_mk] at hy
      have hy' : LocalizedModule.mk (d0 n) t = LocalizedModule.mk m (1 : S) := hy
      obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.mp hy'
      refine ⟨c * t, ?_⟩
      rw [← sub_eq_zero, ← smul_sub, ← hz, Submonoid.smul_def, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨(c : R) • n, ?_⟩
      rw [LinearMap.map_smul]
      show (c : R) • d0 n = ((c * t : S) : R) • m
      simp only [Submonoid.smul_def, OneMemClass.coe_one, one_smul, smul_smul] at hc
      rw [Submonoid.coe_mul]
      exact hc

theorem d219_ex {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : IsExact f g) {x : B} (hx : g x = 0) :
    ∃ y, f y = x := by
  have hk : x ∈ LinearMap.ker g := LinearMap.mem_ker.mpr hx
  unfold IsExact at h
  rw [← h] at hk
  exact LinearMap.mem_range.mp hk

theorem d219_zero {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : IsExact f g) (y : A) : g (f y) = 0 := by
  have hk : f y ∈ LinearMap.ker g := by
    unfold IsExact at h
    rw [← h]; exact LinearMap.mem_range_self f y
  exact LinearMap.mem_ker.mp hk

theorem d219_five {R : Type} [CommRing R]
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    [AddCommGroup A₃] [Module R A₃] [AddCommGroup A₄] [Module R A₄]
    [AddCommGroup A₅] [Module R A₅]
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    [AddCommGroup B₃] [Module R B₃] [AddCommGroup B₄] [Module R B₄]
    [AddCommGroup B₅] [Module R B₅]
    {f₁ : A₁ →ₗ[R] A₂} {f₂ : A₂ →ₗ[R] A₃} {f₃ : A₃ →ₗ[R] A₄} {f₄ : A₄ →ₗ[R] A₅}
    {g₁ : B₁ →ₗ[R] B₂} {g₂ : B₂ →ₗ[R] B₃} {g₃ : B₃ →ₗ[R] B₄} {g₄ : B₄ →ₗ[R] B₅}
    {α₁ : A₁ →ₗ[R] B₁} {α₂ : A₂ →ₗ[R] B₂} {α₃ : A₃ →ₗ[R] B₃}
    {α₄ : A₄ →ₗ[R] B₄} {α₅ : A₅ →ₗ[R] B₅}
    (e1 : IsExact f₁ f₂) (e2 : IsExact f₂ f₃) (e3 : IsExact f₃ f₄)
    (e'1 : IsExact g₁ g₂) (e'2 : IsExact g₂ g₃) (e'3 : IsExact g₃ g₄)
    (c1 : ∀ x, g₁ (α₁ x) = α₂ (f₁ x))
    (c2 : ∀ x, g₂ (α₂ x) = α₃ (f₂ x))
    (c3 : ∀ x, g₃ (α₃ x) = α₄ (f₃ x))
    (c4 : ∀ x, g₄ (α₄ x) = α₅ (f₄ x))
    (s1 : Function.Surjective α₁) (b2 : Function.Bijective α₂)
    (b4 : Function.Bijective α₄) (i5 : Function.Injective α₅) :
    Function.Bijective α₃ := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h4 : α₄ (f₃ x) = 0 := by rw [← c3, hx, map_zero]
    have h4' : f₃ x = 0 := b4.1 (by rw [h4, map_zero])
    obtain ⟨y, rfl⟩ := d219_ex e2 h4'
    have h2 : g₂ (α₂ y) = 0 := by rw [c2, hx]
    obtain ⟨z, hz⟩ := d219_ex e'1 h2
    obtain ⟨w, rfl⟩ := s1 z
    have hyw : y = f₁ w := b2.1 (by rw [← c1, hz])
    rw [hyw]
    exact d219_zero e1 w
  · intro b
    obtain ⟨a, ha⟩ := b4.2 (g₃ b)
    have h5 : α₅ (f₄ a) = 0 := by rw [← c4, ha, d219_zero e'3 b]
    have h5' : f₄ a = 0 := i5 (by rw [h5, map_zero])
    obtain ⟨c, rfl⟩ := d219_ex e3 h5'
    have hb : g₃ (b - α₃ c) = 0 := by rw [map_sub, c3, ha, sub_self]
    obtain ⟨d, hd⟩ := d219_ex e'2 hb
    obtain ⟨e, rfl⟩ := b2.2 d
    refine ⟨c + f₂ e, ?_⟩
    rw [map_add, ← c2, hd]
    simp

theorem d219_cres {R : Type} [CommRing R] {X : Type} {F G : MVCohomology R X}
    (φ : MVMorphism F G) (U V : Set X) (i : ℕ) (x : F.H (U ∪ V) i) :
    G.res U V i (φ.map (U ∪ V) i x) =
      (φ.map U i (F.res U V i x).1, φ.map V i (F.res U V i x).2) :=
  φ.comm_res U V i x

theorem d219_cdiff {R : Type} [CommRing R] {X : Type} {F G : MVCohomology R X}
    (φ : MVMorphism F G) (U V : Set X) (i : ℕ) (a : F.H U i) (b : F.H V i) :
    G.diff U V i (φ.map U i a, φ.map V i b) = φ.map (U ∩ V) i (F.diff U V i (a, b)) :=
  φ.comm_diff U V i (a, b)

theorem d219_prodbij {R : Type} [CommRing R] {X : Type} {F G : MVCohomology R X}
    (φ : MVMorphism F G) (U V : Set X) (j : ℕ)
    (hU : Function.Bijective (φ.map U j)) (hV : Function.Bijective (φ.map V j)) :
    letI := F.addCommGroup U j; letI := F.module U j
    letI := F.addCommGroup V j; letI := F.module V j
    letI := G.addCommGroup U j; letI := G.module U j
    letI := G.addCommGroup V j; letI := G.module V j
    Function.Bijective ((φ.map U j).prodMap (φ.map V j)) := by
  letI := F.addCommGroup U j; letI := F.module U j
  letI := F.addCommGroup V j; letI := F.module V j
  letI := G.addCommGroup U j; letI := G.module U j
  letI := G.addCommGroup V j; letI := G.module V j
  constructor
  · intro x y hxy
    simp only [LinearMap.prodMap_apply, Prod.mk.injEq] at hxy
    exact Prod.ext (hU.1 hxy.1) (hV.1 hxy.2)
  · rintro ⟨a, b⟩
    obtain ⟨a', rfl⟩ := hU.2 a
    obtain ⟨b', rfl⟩ := hV.2 b
    exact ⟨(a', b'), rfl⟩

theorem d219_step {R : Type} [CommRing R] {X : Type} {F G : MVCohomology R X}
    (φ : MVMorphism F G) (U V : Set X)
    (hU : ∀ i, Function.Bijective (φ.map U i))
    (hV : ∀ i, Function.Bijective (φ.map V i))
    (hUV : ∀ i, Function.Bijective (φ.map (U ∩ V) i)) :
    ∀ i, Function.Bijective (φ.map (U ∪ V) i) := by
  intro i
  cases i with
  | zero =>
    letI := F.addCommGroup (U ∪ V) 0; letI := F.module (U ∪ V) 0
    letI := F.addCommGroup U 0; letI := F.module U 0
    letI := F.addCommGroup V 0; letI := F.module V 0
    letI := F.addCommGroup (U ∩ V) 0; letI := F.module (U ∩ V) 0
    letI := G.addCommGroup (U ∪ V) 0; letI := G.module (U ∪ V) 0
    letI := G.addCommGroup U 0; letI := G.module U 0
    letI := G.addCommGroup V 0; letI := G.module V 0
    letI := G.addCommGroup (U ∩ V) 0; letI := G.module (U ∩ V) 0
    have finj : Function.Injective (F.res U V 0) := F.res0_inj U V
    have ginj : Function.Injective (G.res U V 0) := G.res0_inj U V
    have eF : IsExact (F.res U V 0) (F.diff U V 0) := F.exact_res_diff U V 0
    have eG : IsExact (G.res U V 0) (G.diff U V 0) := G.exact_res_diff U V 0
    constructor
    · intro x y hxy
      have h := congrArg (G.res U V 0) hxy
      rw [d219_cres, d219_cres] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact finj (Prod.ext ((hU 0).1 h1) ((hV 0).1 h2))
    · intro y
      obtain ⟨a, ha⟩ := (hU 0).2 (G.res U V 0 y).1
      obtain ⟨b, hb⟩ := (hV 0).2 (G.res U V 0 y).2
      have hd : F.diff U V 0 (a, b) = 0 := by
        apply (hUV 0).1
        rw [map_zero, ← d219_cdiff, ha, hb]
        exact d219_zero eG y
      obtain ⟨x, hx⟩ := d219_ex eF hd
      refine ⟨x, ginj ?_⟩
      rw [d219_cres, hx]
      exact Prod.ext ha hb
  | succ i =>
    letI := F.addCommGroup U i; letI := F.module U i
    letI := F.addCommGroup V i; letI := F.module V i
    letI := F.addCommGroup (U ∩ V) i; letI := F.module (U ∩ V) i
    letI := F.addCommGroup (U ∪ V) (i + 1); letI := F.module (U ∪ V) (i + 1)
    letI := F.addCommGroup U (i + 1); letI := F.module U (i + 1)
    letI := F.addCommGroup V (i + 1); letI := F.module V (i + 1)
    letI := F.addCommGroup (U ∩ V) (i + 1); letI := F.module (U ∩ V) (i + 1)
    letI := G.addCommGroup U i; letI := G.module U i
    letI := G.addCommGroup V i; letI := G.module V i
    letI := G.addCommGroup (U ∩ V) i; letI := G.module (U ∩ V) i
    letI := G.addCommGroup (U ∪ V) (i + 1); letI := G.module (U ∪ V) (i + 1)
    letI := G.addCommGroup U (i + 1); letI := G.module U (i + 1)
    letI := G.addCommGroup V (i + 1); letI := G.module V (i + 1)
    letI := G.addCommGroup (U ∩ V) (i + 1); letI := G.module (U ∩ V) (i + 1)
    have e1 : IsExact (F.diff U V i) (F.conn U V i) := F.exact_diff_conn U V i
    have e2 : IsExact (F.conn U V i) (F.res U V (i + 1)) := F.exact_conn_res U V i
    have e3 : IsExact (F.res U V (i + 1)) (F.diff U V (i + 1)) := F.exact_res_diff U V (i + 1)
    have e'1 : IsExact (G.diff U V i) (G.conn U V i) := G.exact_diff_conn U V i
    have e'2 : IsExact (G.conn U V i) (G.res U V (i + 1)) := G.exact_conn_res U V i
    have e'3 : IsExact (G.res U V (i + 1)) (G.diff U V (i + 1)) :=
      G.exact_res_diff U V (i + 1)
    exact d219_five e1 e2 e3 e'1 e'2 e'3
      (α₁ := (φ.map U i).prodMap (φ.map V i)) (α₂ := φ.map (U ∩ V) i)
      (α₃ := φ.map (U ∪ V) (i + 1))
      (α₄ := (φ.map U (i + 1)).prodMap (φ.map V (i + 1))) (α₅ := φ.map (U ∩ V) (i + 1))
      (fun x => φ.comm_diff U V i x) (fun x => φ.comm_conn U V i x)
      (fun x => φ.comm_res U V (i + 1) x) (fun x => φ.comm_diff U V (i + 1) x)
      (d219_prodbij φ U V i (hU i) (hV i)).2 (hUV i)
      (d219_prodbij φ U V (i + 1) (hU (i + 1)) (hV (i + 1))) (hUV (i + 1)).1

theorem d219_inter_union {X : Type} (A : Set X) (L : List (Set X)) :
    A ∩ unionList L = unionList (L.map (fun B => A ∩ B)) := by
  induction L with
  | nil => simp [unionList]
  | cons B L ih =>
    simp only [unionList, List.foldr_cons, List.map_cons] at ih ⊢
    rw [Set.inter_union_distrib_left, ih]

theorem d219_union_append {X : Type} (L M : List (Set X)) :
    unionList (L ++ M) = unionList L ∪ unionList M := by
  induction L with
  | nil => simp [unionList]
  | cons B L ih =>
    simp only [unionList, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih]
    exact (Set.union_assoc _ _ _).symm

theorem d219_sub_union {X : Type} (L : List (Set X)) (C : Set X) (h : C ∈ L) :
    C ⊆ unionList L := by
  induction L with
  | nil => simp at h
  | cons B L ih =>
    simp only [unionList, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with h' | h'
    · rw [h']; exact Set.subset_union_left
    · exact (ih h').trans Set.subset_union_right

theorem d219_lemA {R : Type} [CommRing R] {X : Type} {F G : MVCohomology R X}
    (φ : MVMorphism F G) (IsAffine : Set X → Prop) (h0 : IsAffine ∅)
    (hsep : ∀ U₀ V₁ V₂, IsAffine U₀ → IsAffine V₁ → IsAffine V₂ →
      V₁ ⊆ U₀ → V₂ ⊆ U₀ → IsAffine (V₁ ∩ V₂))
    (haff : ∀ U, IsAffine U → ∀ i, Function.Bijective (φ.map U i))
    (U₀ : Set X) (hU₀ : IsAffine U₀) :
    ∀ n : ℕ, ∀ L : List (Set X), L.length ≤ n → (∀ A ∈ L, IsAffine A ∧ A ⊆ U₀) →
      ∀ i, Function.Bijective (φ.map (unionList L) i) := by
  intro n
  induction n with
  | zero =>
    intro L hL _
    cases L with
    | nil => exact haff ∅ h0
    | cons A L => simp at hL
  | succ n ih =>
    intro L hL hA
    cases L with
    | nil => exact haff ∅ h0
    | cons A L =>
      have hA0 : IsAffine A ∧ A ⊆ U₀ := hA A (by simp)
      have hrest : ∀ B ∈ L, IsAffine B ∧ B ⊆ U₀ := fun B hB => hA B (by simp [hB])
      have hlen : L.length ≤ n := by simp only [List.length_cons] at hL; omega
      have h1 := haff A hA0.1
      have h2 := ih L hlen hrest
      have h3 : ∀ i, Function.Bijective (φ.map (A ∩ unionList L) i) := by
        rw [d219_inter_union]
        apply ih
        · simpa using hlen
        · intro C hC
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
          exact ⟨hsep U₀ A B hU₀ hA0.1 (hrest B hB).1 hA0.2 (hrest B hB).2,
            Set.inter_subset_left.trans hA0.2⟩
      exact d219_step φ A (unionList L) h1 h2 h3

theorem d219_cover {X : Type} (IsAffine : Set X → Prop)
    (hqs : ∀ U V, IsAffine U → IsAffine V →
      ∃ W : List (Set X), unionList W = U ∩ V ∧ ∀ A ∈ W, IsAffine A)
    (A : Set X) (hA : IsAffine A) : ∀ L : List (Set X), (∀ B ∈ L, IsAffine B) →
    ∃ W : List (Set X), unionList W = A ∩ unionList L ∧ ∀ C ∈ W, IsAffine C ∧ C ⊆ A := by
  intro L
  induction L with
  | nil => intro _; exact ⟨[], by simp [unionList], by simp⟩
  | cons B L ih =>
    intro hL
    obtain ⟨W₁, hW₁, hA₁⟩ := hqs A B hA (hL B (by simp))
    obtain ⟨W₂, hW₂, hA₂⟩ := ih (fun C hC => hL C (by simp [hC]))
    refine ⟨W₁ ++ W₂, ?_, ?_⟩
    · rw [d219_union_append, hW₁, hW₂]
      show A ∩ B ∪ A ∩ unionList L = A ∩ (B ∪ unionList L)
      rw [Set.inter_union_distrib_left]
    · intro C hC
      rcases List.mem_append.mp hC with h | h
      · exact ⟨hA₁ C h, (d219_sub_union W₁ C h).trans (by rw [hW₁]; exact Set.inter_subset_left)⟩
      · exact hA₂ C h

end D219

end OMA.S_mo_45362

open OMA.S_mo_45362 in
theorem OMA.solution : type_of% @OMA.S_mo_45362.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ S A B C _ _ _ _ _ _ f g h
    exact d219_exact S f g h
  · intro R _ S C
    refine ⟨?_, ?_⟩
    · letI := C.addCommGroup 0; letI := C.module 0
      letI := C.addCommGroup 1; letI := C.module 1
      haveI := d219_psi_loc S (C.d 0)
      exact ⟨IsLocalizedModule.iso S (d219_psi S (C.d 0))⟩
    · intro i
      letI := C.addCommGroup i; letI := C.module i
      letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
      letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
      haveI := d219_phi_loc S (C.d i) (C.d (i + 1))
      exact ⟨IsLocalizedModule.iso S (d219_phi S (C.d i) (C.d (i + 1)))⟩
  · intro R _ A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α₁ α₂ α₃ α₄ α₅ e1 e2 e3 e'1 e'2 e'3 c1 c2 c3 c4 s1 b2 b4 i5
    exact d219_five e1 e2 e3 e'1 e'2 e'3 c1 c2 c3 c4 s1 b2 b4 i5
  · intro R _ X F G φ IsAffine h0 hsep hqs haff L hL
    induction L with
    | nil => exact haff ∅ h0
    | cons A L ih =>
      have hA : IsAffine A := hL A (by simp)
      have hLr : ∀ B ∈ L, IsAffine B := fun B hB => hL B (by simp [hB])
      have h2 := ih hLr
      obtain ⟨W, hW, hWA⟩ := d219_cover IsAffine hqs A hA L hLr
      have h3 : ∀ i, Function.Bijective (φ.map (A ∩ unionList L) i) := by
        rw [← hW]
        exact d219_lemA φ IsAffine h0 hsep haff A hA W.length W le_rfl hWA
      exact d219_step φ A (unionList L) (haff A hA) h2 h3
