import OMAStatements.S_mo_303540
import Mathlib

namespace OMA.mo_303540_proof

open MeasureTheory OMA.S_mo_303540

section

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]

instance compactHaar_isHaar : (compactHaar H).IsHaarMeasure := by
  unfold compactHaar
  infer_instance

instance compactHaar_isProb : IsProbabilityMeasure (compactHaar H) :=
  ⟨by unfold compactHaar; exact Measure.haarMeasure_self⟩

lemma integ_of_cont {F : Type} [NormedAddCommGroup F] {f : H → F} (hf : Continuous f) :
    Integrable f (compactHaar H) :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

/-- Averaging a continuous action over the group gives invariant vectors. -/
lemma avg_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : H → E →L[ℂ] E) (hT : Continuous T)
    (hmul : ∀ g h x, T g (T h x) = T (g * h) x) (g : H) (x : E) :
    T g (∫ h, T h x ∂compactHaar H) = ∫ h, T h x ∂compactHaar H := by
  have hi : Integrable (fun h => T h x) (compactHaar H) :=
    integ_of_cont (hT.clm_apply continuous_const)
  rw [← ContinuousLinearMap.integral_comp_comm (T g) hi]
  simp_rw [hmul]
  exact integral_mul_left_eq_self (fun h => T h x) g

lemma avg_fix {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : H → E →L[ℂ] E) (x : E) (hx : ∀ h, T h x = x) :
    ∫ h, T h x ∂compactHaar H = x := by
  simp only [hx, integral_const, probReal_univ, one_smul]

/-- The two-sided action `f ↦ ρ h ∘ f ∘ σ h⁻¹` on continuous linear maps is continuous. -/
lemma exists_T {W V : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ H W) (ρ : Representation ℂ H V)
    (hσ : ContinuousAction σ) (hρ : ContinuousAction ρ) :
    ∃ T : H → (W →L[ℂ] V) →L[ℂ] (W →L[ℂ] V), Continuous T ∧
      ∀ h f w, T h f w = ρ h (f (σ h⁻¹ w)) := by
  have hA : Continuous fun h => (ρ h).toContinuousLinearMap := hρ
  have hB0 : Continuous fun h => (σ h).toContinuousLinearMap := hσ
  have hB : Continuous fun h => (σ h⁻¹).toContinuousLinearMap := hB0.comp continuous_inv
  refine ⟨fun h => (ContinuousLinearMap.compL ℂ W V V (ρ h).toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℂ W W V).flip (σ h⁻¹).toContinuousLinearMap), ?_, ?_⟩
  · exact ((ContinuousLinearMap.compL ℂ W V V).continuous.comp hA).clm_comp
      ((ContinuousLinearMap.compL ℂ W W V).flip.continuous.comp hB)
  · intro h f w
    first
      | (simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
          ContinuousLinearMap.flip_apply]; rfl)
      | rfl

/-- The integral of a character of a continuous finite-dimensional representation is the
dimension of the invariants. The representation `τ` lives on `E₀`; it is transported to a
normed space `E` by `e`, where the action is the continuous family `T`. -/
lemma integral_char_eq {E₀ : Type} [AddCommGroup E₀] [Module ℂ E₀]
    (τ : Representation ℂ H E₀)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (e : E₀ ≃ₗ[ℂ] E) (T : H → E →L[ℂ] E) (hT : Continuous T)
    (hcoe : ∀ h x, T h x = e (τ h (e.symm x))) :
    ∫ h, τ.character h ∂compactHaar H = (Module.finrank ℂ τ.invariants : ℂ) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hmul : ∀ g h x, T g (T h x) = T (g * h) x := by
    intro g h x
    simp only [hcoe, LinearEquiv.symm_apply_apply, map_mul, Module.End.mul_apply]
  have hS : ∀ x, x ∈ τ.invariants.map (e : E₀ →ₗ[ℂ] E) ↔ ∀ g, T g x = x := by
    intro x
    rw [Submodule.mem_map_equiv, Representation.mem_invariants]
    simp only [hcoe]
    constructor
    · intro hx g
      rw [hx g, LinearEquiv.apply_symm_apply]
    · intro hx g
      have := congrArg e.symm (hx g)
      rwa [LinearEquiv.symm_apply_apply] at this
  have hint : Integrable T (compactHaar H) := integ_of_cont hT
  have hP : LinearMap.IsProj (τ.invariants.map (e : E₀ →ₗ[ℂ] E))
      ((∫ h, T h ∂compactHaar H : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
    constructor
    · intro x
      show (∫ h, T h ∂compactHaar H) x ∈ τ.invariants.map (e : E₀ →ₗ[ℂ] E)
      rw [ContinuousLinearMap.integral_apply hint x, hS]
      exact fun g => avg_inv T hT hmul g x
    · intro x hx
      show (∫ h, T h ∂compactHaar H) x = x
      rw [ContinuousLinearMap.integral_apply hint x]
      exact avg_fix T x ((hS x).1 hx)
  let Ltr : (E →L[ℂ] E) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ E).comp (ContinuousLinearMap.coeLM ℂ))
  have hLtr : ∀ X : E →L[ℂ] E, Ltr X = LinearMap.trace ℂ E (X : E →ₗ[ℂ] E) := fun X => rfl
  have hch : ∀ h, τ.character h = Ltr (T h) := by
    intro h
    have h1 : ((T h : E →L[ℂ] E) : E →ₗ[ℂ] E) = e.conj (τ h) := LinearMap.ext fun x => hcoe h x
    rw [hLtr, h1, LinearMap.trace_conj']
    rfl
  calc ∫ h, τ.character h ∂compactHaar H = ∫ h, Ltr (T h) ∂compactHaar H := by
        simp only [hch]
    _ = Ltr (∫ h, T h ∂compactHaar H) := ContinuousLinearMap.integral_comp_comm Ltr hint
    _ = (Module.finrank ℂ (τ.invariants.map (e : E₀ →ₗ[ℂ] E)) : ℂ) := by
        rw [hLtr]
        exact hP.trace
    _ = (Module.finrank ℂ τ.invariants : ℂ) := by
        rw [LinearEquiv.finrank_map_eq]

/-- Continuous finite-dimensional representations of a compact group are semisimple. -/
lemma semisimple_of_cont {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ H V) (hρ : ContinuousAction ρ) :
    ρ.IsSemisimpleRepresentation := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  obtain ⟨T, hT, hTapp⟩ := exists_T ρ ρ hρ hρ
  have hinv : ∀ (g : H) (v : V), ρ g⁻¹ (ρ g v) = v := by
    intro g v
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hinv' : ∀ (g : H) (v : V), ρ g (ρ g⁻¹ v) = v := by
    intro g v
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hmul : ∀ g h f, T g (T h f) = T (g * h) f := by
    intro g h f
    ext v
    simp only [hTapp, mul_inv_rev, map_mul, Module.End.mul_apply]
  refine ⟨fun U => ?_⟩
  obtain ⟨g0, hg0⟩ :=
    U.toSubmodule.subtype.exists_leftInverse_of_injective U.toSubmodule.ker_subtype
  obtain ⟨p, hp_mem, hp_id⟩ : ∃ p : V →ₗ[ℂ] V,
      (∀ v, p v ∈ U.toSubmodule) ∧ ∀ u ∈ U.toSubmodule, p u = u :=
    ⟨U.toSubmodule.subtype ∘ₗ g0, fun v => (g0 v).2,
      fun u hu => congrArg Subtype.val (LinearMap.congr_fun hg0 ⟨u, hu⟩)⟩
  have hcv : ∀ (f : V →L[ℂ] V) (v : V), Integrable (fun h => T h f v) (compactHaar H) :=
    fun f v => integ_of_cont ((hT.clm_apply continuous_const).clm_apply continuous_const)
  have hci : ∀ f : V →L[ℂ] V, Integrable (fun h => T h f) (compactHaar H) :=
    fun f => integ_of_cont (hT.clm_apply continuous_const)
  obtain ⟨Q, hQinv, hQapp⟩ : ∃ Q : V →L[ℂ] V, (∀ g, T g Q = Q) ∧
      ∀ v, Q v = ∫ h, T h (LinearMap.toContinuousLinearMap p) v ∂compactHaar H :=
    ⟨∫ h, T h (LinearMap.toContinuousLinearMap p) ∂compactHaar H,
      fun g => avg_inv T hT hmul g _,
      fun v => ContinuousLinearMap.integral_apply (hci _) v⟩
  have hQint : ∀ (g : H) (v : V), Q (ρ g v) = ρ g (Q v) := by
    intro g v
    have h1 := congrArg (fun F : V →L[ℂ] V => F (ρ g v)) (hQinv g)
    simp only [hTapp, hinv] at h1
    exact h1.symm
  have hQmem : ∀ v, Q v ∈ U.toSubmodule := by
    intro v
    have e2 : (fun h => LinearMap.toContinuousLinearMap p (T h (LinearMap.toContinuousLinearMap p) v))
        = fun h => T h (LinearMap.toContinuousLinearMap p) v := by
      funext h
      rw [hTapp]
      simp only [LinearMap.coe_toContinuousLinearMap']
      exact hp_id _ (U.apply_mem_toSubmodule h (hp_mem (ρ h⁻¹ v)))
    have e1 : LinearMap.toContinuousLinearMap p (Q v) =
        ∫ h, LinearMap.toContinuousLinearMap p (T h (LinearMap.toContinuousLinearMap p) v)
          ∂compactHaar H := by
      rw [hQapp v]
      exact (ContinuousLinearMap.integral_comp_comm _ (hcv _ v)).symm
    rw [e2, ← hQapp v] at e1
    have e3 : p (Q v) = Q v := e1
    rw [← e3]
    exact hp_mem _
  have hQid : ∀ u ∈ U.toSubmodule, Q u = u := by
    intro u hu
    rw [hQapp u]
    have e3 : (fun h => T h (LinearMap.toContinuousLinearMap p) u) = fun _ => u := by
      funext h
      rw [hTapp]
      simp only [LinearMap.coe_toContinuousLinearMap']
      rw [hp_id _ (U.apply_mem_toSubmodule h⁻¹ hu), hinv']
    rw [e3, integral_const, probReal_univ, one_smul]
  have hProj : LinearMap.IsProj U.toSubmodule (Q : V →ₗ[ℂ] V) :=
    ⟨fun v => hQmem v, fun u hu => hQid u hu⟩
  have hc := hProj.isCompl
  let K : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker (Q : V →ₗ[ℂ] V)
      apply_mem_toSubmodule := by
        intro g v hv
        have hv' : Q v = 0 := LinearMap.mem_ker.mp hv
        exact LinearMap.mem_ker.mpr (show Q (ρ g v) = 0 by rw [hQint, hv', map_zero]) }
  refine ⟨K, IsCompl.of_eq ?_ ?_⟩
  · apply Subrepresentation.ext
    exact hc.inf_eq_bot
  · apply Subrepresentation.ext
    exact hc.sup_eq_top

end

end OMA.mo_303540_proof

theorem OMA.solution : type_of% @OMA.S_mo_303540.main := by
  intro G H _ _ _ _ _ _ i n ρ hρ
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  refine ⟨OMA.mo_303540_proof.semisimple_of_cont (ρ.comp i) hρ, ?_⟩
  intro m σ hσ _
  obtain ⟨T, hT, hTapp⟩ := OMA.mo_303540_proof.exists_T σ (ρ.comp i) hσ hρ
  have hcoe : ∀ h x, T h x = LinearMap.toContinuousLinearMap
      (Representation.linHom σ (ρ.comp i) h
        ((LinearMap.toContinuousLinearMap : ((Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ]
          ((Fin m → ℂ) →L[ℂ] (Fin n → ℂ))).symm x)) := by
    intro h x
    refine ContinuousLinearMap.ext fun w => ?_
    exact hTapp h x w
  have key := OMA.mo_303540_proof.integral_char_eq (Representation.linHom σ (ρ.comp i))
    LinearMap.toContinuousLinearMap T hT hcoe
  calc OMA.S_mo_303540.branchingCoefficient (ρ.comp i) σ
      = ∫ h, (Representation.linHom σ (ρ.comp i)).character h
          ∂OMA.S_mo_303540.compactHaar H := by
        show ∫ h, Representation.character (ρ.comp i) h * Representation.character σ h⁻¹
          ∂OMA.S_mo_303540.compactHaar H = _
        congr 1
        funext h
        rw [Representation.char_linHom, mul_comm]
    _ = _ := key
    _ = _ := by rw [(Representation.invariantsEquivIntertwiningMap σ (ρ.comp i)).finrank_eq]
