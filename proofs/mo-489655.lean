import OMAStatements.S_mo_489655
import Mathlib

/-! Own proof of mo-489655 (lane D190). -/

namespace OMA.S_mo_489655.P190

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Part 1 -/

lemma memV (p : E × E) : p ∈ verticalSubspace E ↔ p.1 = 0 := by
  simp [verticalSubspace, tauPush]

lemma J_apply (p : E × E) : almostTangentJ E p = (0, p.1) := by
  simp [almostTangentJ]

lemma rangeJ : LinearMap.range (almostTangentJ E : E × E →ₗ[ℝ] E × E) = verticalSubspace E := by
  ext p
  rw [memV]
  constructor
  · rintro ⟨y, rfl⟩
    simp [J_apply]
  · intro hp
    refine ⟨(p.2, 0), ?_⟩
    show almostTangentJ E (p.2, 0) = p
    rw [J_apply]
    ext
    · exact hp.symm
    · rfl

lemma kerJ : LinearMap.ker (almostTangentJ E : E × E →ₗ[ℝ] E × E) = verticalSubspace E := by
  ext p
  rw [memV, LinearMap.mem_ker]
  show almostTangentJ E p = 0 ↔ p.1 = 0
  rw [J_apply, Prod.ext_iff]
  simp

lemma rangeInr : LinearMap.range (LinearMap.inr ℝ E E) = verticalSubspace E := by
  ext p
  rw [memV, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩; rfl
  · intro hp
    exact ⟨p.2, Prod.ext hp.symm rfl⟩

lemma KJ_iff (K : E × E →ₗ[ℝ] E) :
    K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) ↔
      ∀ u : E, K (0, u) = u := by
  constructor
  · intro h u
    have := LinearMap.congr_fun h (u, 0)
    simpa [J_apply, tauPush] using this
  · intro h
    refine LinearMap.ext fun p => ?_
    show K (almostTangentJ E p) = tauPush E p
    rw [J_apply, h]
    simp [tauPush]

lemma part1 :
    (almostTangentJ E).comp (almostTangentJ E) = 0 ∧
    LinearMap.range (almostTangentJ E : E × E →ₗ[ℝ] E × E) = verticalSubspace E ∧
    LinearMap.ker (almostTangentJ E : E × E →ₗ[ℝ] E × E) = verticalSubspace E ∧
    (∀ K : E × E →ₗ[ℝ] E,
      K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) →
      IsCompl (LinearMap.ker K) (verticalSubspace E)) ∧
    (∀ H : Submodule ℝ (E × E), IsCompl H (verticalSubspace E) →
      ∃! K : E × E →ₗ[ℝ] E,
        K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) ∧
        LinearMap.ker K = H) := by
  refine ⟨?_, rangeJ, kerJ, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun p => ?_
    simp [J_apply]
  · intro K hK
    have hJ := (KJ_iff K).1 hK
    constructor
    · rw [Submodule.disjoint_def]
      intro p hp hv
      rw [LinearMap.mem_ker] at hp
      rw [memV] at hv
      have e : p = (0, p.2) := Prod.ext hv rfl
      rw [e, hJ] at hp
      rw [e]
      simp [hp]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro p
      rw [Submodule.mem_sup]
      refine ⟨p - (0, K p), ?_, (0, K p), ?_, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, hJ, sub_self]
      · rw [memV]
      · abel
  · intro H hH
    have hi : Function.Injective (LinearMap.inr ℝ E E) := LinearMap.inr_injective
    have h' : IsCompl (LinearMap.range (LinearMap.inr ℝ E E)) H := by
      rw [rangeInr]; exact hH.symm
    set P := LinearMap.linearProjOfIsCompl H (LinearMap.inr ℝ E E) hi h' with hP
    have hP1 : ∀ u : E, P (0, u) = u := fun u =>
      LinearMap.linearProjOfIsCompl_apply_left H (LinearMap.inr ℝ E E) hi h' u
    have hPker : LinearMap.ker P = H := LinearMap.ker_linearProjOfIsCompl H _ hi h'
    refine ⟨P, ⟨(KJ_iff P).2 hP1, hPker⟩, ?_⟩
    rintro K' ⟨hK'J, hK'ker⟩
    have hJ' := (KJ_iff K').1 hK'J
    refine LinearMap.ext fun p => ?_
    have hp : p ∈ H ⊔ verticalSubspace E := by rw [hH.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
    rw [memV] at hz
    have ez : z = (0, z.2) := Prod.ext hz rfl
    have hyK' : K' y = 0 := by rw [← LinearMap.mem_ker, hK'ker]; exact hy
    have hyP : P y = 0 := by
      rw [← LinearMap.mem_ker, hPker]; exact hy
    rw [map_add, map_add, hyK', hyP, ez, hJ', hP1]

/-! ### Part 2 -/

lemma part2 (Γ : E → E →L[ℝ] E →L[ℝ] E) (X : E → E) (p W : E × E) :
    (dombrowskiK Γ p).comp (almostTangentJ E) = tauPush E ∧
    tauPush E (vertLift X p) = 0 ∧
    dombrowskiK Γ p (vertLift X p) = X p.1 ∧
    tauPush E (horizLift Γ X p) = X p.1 ∧
    dombrowskiK Γ p (horizLift Γ X p) = 0 ∧
    W = horizLift Γ (fun _ => tauPush E W) p + vertLift (fun _ => dombrowskiK Γ p W) p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext q <;> simp [dombrowskiK, J_apply, tauPush]
  · simp [tauPush, vertLift]
  · simp [dombrowskiK, vertLift]
  · simp [tauPush, horizLift]
  · simp [dombrowskiK, horizLift]
  · ext <;> simp [horizLift, vertLift, dombrowskiK, tauPush]

/-! ### Part 3 -/

lemma part3 (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ : ℝ × ℝ → E) (hγ : ContDiffAt ℝ 2 γ (0, 0))
    (hsym : ∀ u w : E, Γ (γ (0, 0)) u w = Γ (γ (0, 0)) w u) :
    fderiv ℝ (partialS γ) (0, 0) (0, 1) + Γ (γ (0, 0)) (partialT γ (0, 0)) (partialS γ (0, 0)) =
      dombrowskiK Γ (γ (0, 0), partialT γ (0, 0))
        (partialS γ (0, 0), fderiv ℝ (partialT γ) (0, 0) (1, 0)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ γ) (0, 0) :=
    (hγ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e1 : fderiv ℝ (partialS γ) (0, 0) = (fderiv ℝ γ (0, 0)).comp 0 +
      (fderiv ℝ (fderiv ℝ γ) (0, 0)).flip ((1, 0) : ℝ × ℝ) :=
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℝ) ((0, 0) : ℝ × ℝ))).fderiv
  have e2 : fderiv ℝ (partialT γ) (0, 0) = (fderiv ℝ γ (0, 0)).comp 0 +
      (fderiv ℝ (fderiv ℝ γ) (0, 0)).flip ((0, 1) : ℝ × ℝ) :=
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1) : ℝ × ℝ) ((0, 0) : ℝ × ℝ))).fderiv
  have hs := hγ.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [e1, e2]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.flip_apply, zero_add]
  rw [hs ((0, 1) : ℝ × ℝ) ((1, 0) : ℝ × ℝ), hsym]
  simp [dombrowskiK]

/-! ### Part 4 -/

lemma dH (Γ : E → E →L[ℝ] E →L[ℝ] E) (X : E → E) (x v : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hX : DifferentiableAt ℝ X x) (a b : E) :
    fderiv ℝ (horizLift Γ X) (x, v) (a, b) =
      (fderiv ℝ X x a,
        -(fderiv ℝ Γ x a (X x) v + Γ x (fderiv ℝ X x a) v + Γ x (X x) b)) := by
  have hfst : HasFDerivAt (Prod.fst : E × E → E) (ContinuousLinearMap.fst ℝ E E) (x, v) :=
    hasFDerivAt_fst
  have h1 : HasFDerivAt (fun p : E × E => X p.1)
      ((fderiv ℝ X x).comp (ContinuousLinearMap.fst ℝ E E)) (x, v) :=
    HasFDerivAt.comp (x, v) (hg := hX.hasFDerivAt) (hf := hfst)
  have hΓ' : HasFDerivAt Γ (fderiv ℝ Γ x) ((x, v) : E × E).1 := hΓ.hasFDerivAt
  have h2 : HasFDerivAt (fun p : E × E => Γ p.1)
      ((fderiv ℝ Γ x).comp (ContinuousLinearMap.fst ℝ E E)) (x, v) := by
    first
    | exact HasFDerivAt.comp (g := Γ) (f := (Prod.fst : E × E → E)) ((x, v) : E × E) hΓ' hfst
    | exact (HasFDerivAt.comp (g := Γ) (f := (Prod.fst : E × E → E)) ((x, v) : E × E) hΓ' hfst :)
    | (convert HasFDerivAt.comp (g := Γ) (f := (Prod.fst : E × E → E)) ((x, v) : E × E) hΓ' hfst
        using 1)
    | (have h := HasFDerivAt.comp (g := Γ) (f := (Prod.fst : E × E → E)) ((x, v) : E × E) hΓ' hfst
       exact h)
  have h3 := (h2.clm_apply h1).clm_apply (hasFDerivAt_snd (p := ((x, v) : E × E)))
  have h5 := h1.prodMk h3.neg
  have hf : fderiv ℝ (horizLift Γ X) (x, v) = _ := h5.fderiv
  rw [hf]
  ext
  · simp
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    first
    | abel
    | (simp; abel)
    | simp

lemma dV (Y : E → E) (x v : E) (hY : DifferentiableAt ℝ Y x) (a b : E) :
    fderiv ℝ (vertLift Y) (x, v) (a, b) = (0, fderiv ℝ Y x a) := by
  have hfst : HasFDerivAt (Prod.fst : E × E → E) (ContinuousLinearMap.fst ℝ E E) (x, v) :=
    hasFDerivAt_fst
  have h1 : HasFDerivAt (fun p : E × E => Y p.1)
      ((fderiv ℝ Y x).comp (ContinuousLinearMap.fst ℝ E E)) (x, v) :=
    HasFDerivAt.comp (x, v) (hg := hY.hasFDerivAt) (hf := hfst)
  have h5 := (hasFDerivAt_const (0 : E) ((x, v) : E × E)).prodMk h1
  have hf : fderiv ℝ (vertLift Y) (x, v) = _ := h5.fderiv
  rw [hf]
  ext <;> simp

lemma dC (Γ : E → E →L[ℝ] E →L[ℝ] E) (Y Z : E → E) (x : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) (hDZ : DifferentiableAt ℝ (fderiv ℝ Z) x) (a : E) :
    fderiv ℝ (covDeriv Γ Y Z) x a =
      fderiv ℝ (fderiv ℝ Z) x a (Y x) + fderiv ℝ Z x (fderiv ℝ Y x a) +
        (fderiv ℝ Γ x a (Y x) (Z x) + Γ x (fderiv ℝ Y x a) (Z x) + Γ x (Y x) (fderiv ℝ Z x a)) := by
  have h1 := hDZ.hasFDerivAt.clm_apply hY.hasFDerivAt
  have h2 := (hΓ.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt
  have h3 := h1.add h2
  have hf : fderiv ℝ (covDeriv Γ Y Z) x = _ := h3.fderiv
  rw [hf]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  first
  | abel
  | (simp; abel)
  | simp

lemma part4 (Γ : E → E →L[ℝ] E →L[ℝ] E) (X Y Z : E → E) (x v : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hZ2 : ContDiffAt ℝ 2 Z x) (hZv : Z x = v) :
    lieBracket (vertLift X) (vertLift Y) (x, v) = 0 ∧
    tauPush E (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v)) = lieBracket X Y x ∧
    lieBracket (horizLift Γ X) (vertLift Y) (x, v) = vertLift (covDeriv Γ X Y) (x, v) ∧
    dombrowskiK Γ (x, v) (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v)) =
      -riemannCurv Γ X Y Z x ∧
    lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v) =
      horizLift Γ (lieBracket X Y) (x, v) - vertLift (riemannCurv Γ X Y Z) (x, v) := by
  have hZ : DifferentiableAt ℝ Z x := hZ2.differentiableAt (by norm_num)
  have hDZ : DifferentiableAt ℝ (fderiv ℝ Z) x :=
    (hZ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs := hZ2.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  -- the bracket of horizontal lifts
  have hHH : lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v) =
      (lieBracket X Y x,
        -(fderiv ℝ Γ x (X x) (Y x) v) + fderiv ℝ Γ x (Y x) (X x) v -
          Γ x (lieBracket X Y x) v + Γ x (Y x) (Γ x (X x) v) - Γ x (X x) (Γ x (Y x) v)) := by
    unfold lieBracket
    rw [show horizLift Γ X (x, v) = (X x, -Γ x (X x) v) from rfl,
      show horizLift Γ Y (x, v) = (Y x, -Γ x (Y x) v) from rfl, dH Γ Y x v hΓ hY, dH Γ X x v hΓ hX]
    ext
    · simp
    · simp only [Prod.snd_sub, map_neg, map_sub, ContinuousLinearMap.sub_apply]
      abel
  -- covariant derivatives
  have hcY := dC Γ Y Z x hΓ hY hZ hDZ (X x)
  have hcX := dC Γ X Z x hΓ hX hZ hDZ (Y x)
  have hR : riemannCurv Γ X Y Z x =
      fderiv ℝ Γ x (X x) (Y x) v - fderiv ℝ Γ x (Y x) (X x) v +
        Γ x (X x) (Γ x (Y x) v) - Γ x (Y x) (Γ x (X x) v) := by
    unfold riemannCurv
    unfold covDeriv at hcY hcX ⊢
    rw [hcY, hcX, hs (X x) (Y x)]
    unfold lieBracket
    rw [hZv]
    simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold lieBracket
    rw [show vertLift X (x, v) = (0, X x) from rfl, show vertLift Y (x, v) = (0, Y x) from rfl,
      dV Y x v hY, dV X x v hX]
    simp
  · rw [hHH]; simp [tauPush]
  · unfold lieBracket
    rw [show vertLift Y (x, v) = (0, Y x) from rfl,
      show horizLift Γ X (x, v) = (X x, -Γ x (X x) v) from rfl, dV Y x v hY, dH Γ X x v hΓ hX]
    simp only [vertLift, covDeriv]
    ext
    · simp
    · simp
  · rw [hHH, hR]
    simp only [dombrowskiK, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.flip_apply]
    abel
  · rw [hHH]
    simp only [horizLift, vertLift]
    rw [hR]
    ext
    · simp
    · simp only [Prod.snd_sub]
      abel

end OMA.S_mo_489655.P190

open OMA.S_mo_489655 OMA.S_mo_489655.P190 in
theorem OMA.solution : type_of% @OMA.S_mo_489655.main := by
  refine ⟨fun E _ _ => part1, fun E _ _ Γ X p W => part2 Γ X p W,
    fun E _ _ Γ γ hγ hsym => part3 Γ γ hγ hsym,
    fun E _ _ Γ X Y Z x v hΓ hX hY hZ hZv => part4 Γ X Y Z x v hΓ hX hY hZ hZv⟩
