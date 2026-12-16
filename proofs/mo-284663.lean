import OMAStatements.S_mo_284663
import Mathlib

namespace OMA.mo_284663_proof

open scoped Manifold ContDiff
open Metric OMA.S_mo_284663

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard basis vectors of `ℝ³`. -/
noncomputable def ev (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- Rotation by `θ` about the third coordinate axis. -/
noncomputable def rotF (θ : ℝ) (x : E3) : E3 :=
  (Real.cos θ * x 0 - Real.sin θ * x 1) • ev 0 +
    (Real.sin θ * x 0 + Real.cos θ * x 1) • ev 1 + x 2 • ev 2

lemma rotF_0 (θ : ℝ) (x : E3) : rotF θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by
  simp [rotF, ev, EuclideanSpace.single_apply]

lemma rotF_1 (θ : ℝ) (x : E3) : rotF θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by
  simp [rotF, ev, EuclideanSpace.single_apply]

lemma rotF_2 (θ : ℝ) (x : E3) : rotF θ x 2 = x 2 := by
  simp [rotF, ev, EuclideanSpace.single_apply]

lemma ext3 {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma norm_sq3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

lemma norm_rotF (θ : ℝ) (x : E3) : ‖rotF θ x‖ = ‖x‖ := by
  have h : ‖rotF θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq3, norm_sq3, rotF_0, rotF_1, rotF_2]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma rotF_mem (θ : ℝ) (x : SphereTwo) : rotF θ (x : E3) ∈ sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_rotF]
  exact mem_sphere_zero_iff_norm.mp x.2

lemma rotF_zero (x : E3) : rotF 0 x = x := by
  apply ext3 <;> simp [rotF_0, rotF_1, rotF_2]

/-- Rotation by `π` about the third axis, as a continuous linear map. -/
noncomputable def RLin : E3 →ₗ[ℝ] E3 where
  toFun := rotF Real.pi
  map_add' x y := by
    simp only [rotF, PiLp.add_apply]
    module
  map_smul' c x := by
    simp only [rotF, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

noncomputable def RL : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap RLin

lemma RL_apply (x : E3) : RL x = rotF Real.pi x := by
  rw [RL, LinearMap.coe_toContinuousLinearMap']
  rfl

lemma RL_0 (x : E3) : RL x 0 = - x 0 := by
  rw [RL_apply, rotF_0, Real.cos_pi, Real.sin_pi]; ring

lemma RL_1 (x : E3) : RL x 1 = - x 1 := by
  rw [RL_apply, rotF_1, Real.cos_pi, Real.sin_pi]; ring

lemma RL_2 (x : E3) : RL x 2 = x 2 := by
  rw [RL_apply, rotF_2]

lemma RL_mem (x : SphereTwo) : RL (x : E3) ∈ sphere (0 : E3) 1 := rotF_mem Real.pi x

/-- The rotation by `π` of the two-sphere. -/
noncomputable def f0 : SphereTwo → SphereTwo :=
  Set.codRestrict (fun x : SphereTwo => RL (x : E3)) (sphere (0 : E3) 1) RL_mem

lemma f0_val (x : SphereTwo) : ((f0 x : SphereTwo) : E3) = RL (x : E3) := rfl

lemma f0_smooth {m : WithTop ℕ∞} : ContMDiff (𝓡 2) (𝓡 2) m f0 := by
  haveI : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere
    (RL.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 2))) RL_mem

noncomputable def fC : C(SphereTwo, SphereTwo) := ⟨f0, (f0_smooth (m := 0)).continuous⟩

noncomputable def NP : SphereTwo := ⟨ev 2, by simp [ev, EuclideanSpace.norm_single]⟩

noncomputable def SP : SphereTwo := ⟨-ev 2, by simp [ev, EuclideanSpace.norm_single]⟩

lemma ev2_0 : ev 2 0 = 0 := by simp [ev, EuclideanSpace.single_apply]
lemma ev2_1 : ev 2 1 = 0 := by simp [ev, EuclideanSpace.single_apply]
lemma ev2_2 : ev 2 2 = 1 := by simp [ev, EuclideanSpace.single_apply]

lemma NP_ne_SP : NP ≠ SP := by
  intro h
  have h2 := congrArg (fun x : SphereTwo => (x : E3) 2) h
  simp only [NP, SP, PiLp.neg_apply, ev2_2] at h2
  norm_num at h2

lemma fixed_iff (x : SphereTwo) : f0 x = x ↔ x = NP ∨ x = SP := by
  constructor
  · intro hx
    have hv : RL (x : E3) = (x : E3) := congrArg Subtype.val hx
    have h0 : (x : E3) 0 = 0 := by
      have := congrArg (fun y : E3 => y 0) hv
      simp only [RL_0] at this
      linarith
    have h1 : (x : E3) 1 = 0 := by
      have := congrArg (fun y : E3 => y 1) hv
      simp only [RL_1] at this
      linarith
    have hn : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hs := norm_sq3 (x : E3)
    rw [hn, h0, h1] at hs
    have h22 : ((x : E3) 2 - 1) * ((x : E3) 2 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h22 with h | h
    · left
      apply Subtype.ext
      apply ext3
      · simp [NP, h0, ev2_0]
      · simp [NP, h1, ev2_1]
      · simp only [NP, ev2_2]; linarith
    · right
      apply Subtype.ext
      apply ext3
      · simp [SP, h0, ev2_0]
      · simp [SP, h1, ev2_1]
      · simp only [SP, PiLp.neg_apply, ev2_2]; linarith
  · rintro (rfl | rfl)
    · apply Subtype.ext
      rw [f0_val]
      apply ext3
      · rw [RL_0]; simp [NP, ev2_0]
      · rw [RL_1]; simp [NP, ev2_1]
      · rw [RL_2]
    · apply Subtype.ext
      rw [f0_val]
      apply ext3
      · rw [RL_0]; simp [SP, ev2_0]
      · rw [RL_1]; simp [SP, ev2_1]
      · rw [RL_2]

/-- Vectors orthogonal to a pole lie in the first two coordinates, where `RL` acts by `-1`. -/
lemma RL_perp (p : SphereTwo) (hp : p = NP ∨ p = SP) (w : E3)
    (hw : w ∈ (ℝ ∙ (p : E3))ᗮ) : RL w = -w := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
  have hw2 : w 2 = 0 := by
    rcases hp with rfl | rfl
    · simpa [NP, ev, EuclideanSpace.inner_single_left] using hw
    · simpa [SP, ev, EuclideanSpace.inner_single_left, inner_neg_left] using hw
  apply ext3
  · rw [RL_0]; simp
  · rw [RL_1]; simp
  · rw [RL_2]; simp [hw2]

lemma mfderiv_f0 (p : SphereTwo) (hp : p = NP ∨ p = SP) (v : TangentSpace (𝓡 2) p) :
    mfderiv (𝓡 2) (𝓡 2) f0 p v = -v := by
  haveI : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hfix : f0 p = p := (fixed_iff p).mpr hp
  have hι : ∀ q : SphereTwo,
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) q :=
    fun q => (contMDiff_coe_sphere (m := 1) (n := 2) q).mdifferentiableAt one_ne_zero
  have hf : MDifferentiableAt (𝓡 2) (𝓡 2) f0 p :=
    (f0_smooth (m := 1) p).mdifferentiableAt one_ne_zero
  have hRL : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) RL (p : E3) :=
    RL.differentiableAt.mdifferentiableAt
  have e1 : mfderiv (𝓡 2) 𝓘(ℝ, E3) (((↑) : SphereTwo → E3) ∘ f0) p =
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) (f0 p)).comp
        (mfderiv (𝓡 2) (𝓡 2) f0 p) :=
    mfderiv_comp p (hι (f0 p)) hf
  have e2 : mfderiv (𝓡 2) 𝓘(ℝ, E3) ((⇑RL) ∘ ((↑) : SphereTwo → E3)) p =
      (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) RL (p : E3)).comp
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) p) :=
    mfderiv_comp p hRL (hι p)
  have e4 : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) RL (p : E3) = RL := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  have e5 : mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) (f0 p) =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) p := by
    rw [hfix]
  have key : (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) (f0 p)
        (mfderiv (𝓡 2) (𝓡 2) f0 p v) : E3) =
      (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) RL (p : E3)
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) p v) : E3) := by
    have e12 := e1.symm.trans
      (show mfderiv (𝓡 2) 𝓘(ℝ, E3) (((↑) : SphereTwo → E3) ∘ f0) p = _ from e2)
    have := congrArg (fun L => L v) e12
    simp only [ContinuousLinearMap.comp_apply] at this
    exact this
  have hw : mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) p v ∈ (ℝ ∙ (p : E3))ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := 2) p]
    exact LinearMap.mem_range_self _ v
  have h1 : (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) p
        (mfderiv (𝓡 2) (𝓡 2) f0 p v) : E3) =
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) (f0 p)
        (mfderiv (𝓡 2) (𝓡 2) f0 p v) : E3) := by
    rw [e5]
    rfl
  have h3 : (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) RL (p : E3)
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) p v) : E3) =
      (RL (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) p v) : E3) := by
    rw [e4]
    rfl
  have h4 : (RL (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) p v) : E3) =
      (-(mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) p v) : E3) :=
    RL_perp p hp _ hw
  have h5 : (-(mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) p v) : E3) =
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : SphereTwo → E3) p (-v) : E3) :=
    (map_neg _ v).symm
  exact mfderiv_coe_sphere_injective (n := 2) p (h1.trans (key.trans (h3.trans (h4.trans h5))))

lemma det_neg_id_sub (X : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hX : ∀ v, X v = -v) : LinearMap.det (X - LinearMap.id) = 4 := by
  have h : X - LinearMap.id = (-2 : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, hX]
    module
  rw [h, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

lemma localDet_pole (p : SphereTwo) (hp : p = NP ∨ p = SP) :
    localDet (n := 2) (⇑fC) p = 4 := by
  unfold localDet
  exact det_neg_id_sub _ (fun v => by exact mfderiv_f0 p hp v)

lemma homotopic_rot : (ContinuousMap.id SphereTwo).Homotopic fC := by
  refine ⟨{ toFun := fun q => ⟨rotF (Real.pi * (q.1 : ℝ)) (q.2 : E3), rotF_mem _ q.2⟩,
            continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
  · apply Continuous.subtype_mk
    unfold rotF
    fun_prop
  · intro x
    apply Subtype.ext
    show rotF (Real.pi * ((0 : unitInterval) : ℝ)) (x : E3) = (x : E3)
    rw [Set.Icc.coe_zero, mul_zero, rotF_zero]
  · intro x
    apply Subtype.ext
    show rotF (Real.pi * ((1 : unitInterval) : ℝ)) (x : E3) = RL (x : E3)
    rw [Set.Icc.coe_one, mul_one, RL_apply]

lemma pgi_sphere : PairGraphIntersection 2 SphereTwo 2 := by
  classical
  refine ⟨fC, {NP, SP}, f0_smooth, homotopic_rot, ?_, ?_, ?_⟩
  · intro x
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact (fixed_iff x).symm
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [localDet_pole x hx]
    norm_num
  · simp only [Finset.sum_pair NP_ne_SP]
    rw [localDet_pole NP (Or.inl rfl), localDet_pole SP (Or.inr rfl)]
    norm_num

/-- Multiplication by `-1` on the circle. -/
noncomputable def g0 : C(Circle, Circle) :=
  ⟨fun z => Circle.exp Real.pi * z, (continuous_const.mul continuous_id)⟩

lemma pgi_circle : PairGraphIntersection 1 Circle 0 := by
  classical
  refine ⟨g0, ∅, ?_, ?_, ?_, ?_, ?_⟩
  · exact contMDiff_mul_left
  · refine ⟨{ toFun := fun q => Circle.exp (Real.pi * (q.1 : ℝ)) * q.2,
              continuous_toFun := (Circle.exp.continuous.comp
                (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
                continuous_snd,
              map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro x
      simp [Circle.exp_zero]
    · intro x
      show Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) * x = Circle.exp Real.pi * x
      rw [Set.Icc.coe_one, mul_one]
  · intro x
    simp only [Finset.notMem_empty, false_iff]
    intro hx
    have h1 : Circle.exp Real.pi * x = 1 * x := by
      rw [one_mul]; exact hx
    exact Circle.exp_pi_ne_one (mul_right_cancel h1)
  · intro x hx
    simp at hx
  · simp

lemma ccp {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [CompactSpace M] [ConnectedSpace M] (h : ∃ x y : M, x ≠ y) :
    CompactConnectedPair n M :=
  ⟨inferInstance, inferInstance, inferInstance, h, contMDiff_snd, contMDiff_fst,
    contMDiff_id.prodMk contMDiff_id, contMDiff_snd.prodMk contMDiff_fst,
    contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)⟩

instance : ConnectedSpace SphereTwo := by
  apply Subtype.connectedSpace
  apply isConnected_sphere _ 0 zero_le_one
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (show (1 : ℕ) < 3 by norm_num)

lemma mk_E3 : Cardinal.mk E3 = Cardinal.continuum := by
  calc Cardinal.mk E3 = Cardinal.mk (Fin 3 → ℝ) := Cardinal.mk_congr (WithLp.equiv 2 (Fin 3 → ℝ))
    _ = Cardinal.mk ℝ ^ Cardinal.mk (Fin 3) := (Cardinal.power_def ℝ (Fin 3)).symm
    _ = Cardinal.continuum ^ ((3 : ℕ) : Cardinal) := by rw [Cardinal.mk_real, Cardinal.mk_fin]
    _ = Cardinal.continuum ^ 3 := Cardinal.power_natCast _ _
    _ = Cardinal.continuum := Cardinal.power_nat_eq Cardinal.aleph0_le_continuum (by norm_num)

lemma mk_Icc : Cardinal.mk (Set.Icc (-1 : ℝ) 1) = Cardinal.continuum :=
  Cardinal.mk_Icc_real (by norm_num)

lemma circle_surj : Function.Surjective
    (fun z : Circle => (⟨(z : ℂ).re, by
      have h := Complex.abs_re_le_norm (z : ℂ)
      rw [Circle.norm_coe] at h
      exact abs_le.mp h⟩ : Set.Icc (-1 : ℝ) 1)) := by
  rintro ⟨t, ht1, ht2⟩
  refine ⟨Circle.exp (Real.arccos t), ?_⟩
  apply Subtype.ext
  simp only [Circle.coe_exp]
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos ht1 ht2]

lemma sphere_surj : Function.Surjective
    (fun x : SphereTwo => (⟨(x : E3) 2, by
      have hn : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      have hs := norm_sq3 (x : E3)
      rw [hn] at hs
      constructor <;> nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]⟩ :
        Set.Icc (-1 : ℝ) 1)) := by
  rintro ⟨t, ht1, ht2⟩
  have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have c0 : (Real.sqrt (1 - t ^ 2) • ev 0 + t • ev 2) 0 = Real.sqrt (1 - t ^ 2) := by
    simp [ev, EuclideanSpace.single_apply]
  have c1 : (Real.sqrt (1 - t ^ 2) • ev 0 + t • ev 2) 1 = 0 := by
    simp [ev, EuclideanSpace.single_apply]
  have c2 : (Real.sqrt (1 - t ^ 2) • ev 0 + t • ev 2) 2 = t := by
    simp [ev, EuclideanSpace.single_apply]
  refine ⟨⟨Real.sqrt (1 - t ^ 2) • ev 0 + t • ev 2, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    have h : ‖Real.sqrt (1 - t ^ 2) • ev 0 + t • ev 2‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq3, c0, c1, c2, Real.sq_sqrt h0]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h
  · apply Subtype.ext
    exact c2

lemma sphere_equiv_circle : Nonempty (SphereTwo ≃ Circle) := by
  apply Cardinal.eq.mp
  apply le_antisymm
  · calc Cardinal.mk SphereTwo ≤ Cardinal.mk E3 := Cardinal.mk_set_le _
      _ = Cardinal.continuum := mk_E3
      _ = Cardinal.mk (Set.Icc (-1 : ℝ) 1) := mk_Icc.symm
      _ ≤ Cardinal.mk Circle := Cardinal.mk_le_of_surjective circle_surj
  · calc Cardinal.mk Circle ≤ Cardinal.mk ℝ := Cardinal.mk_le_of_surjective Circle.exp_surjective
      _ = Cardinal.continuum := Cardinal.mk_real
      _ = Cardinal.mk (Set.Icc (-1 : ℝ) 1) := mk_Icc.symm
      _ ≤ Cardinal.mk SphereTwo := Cardinal.mk_le_of_surjective sphere_surj

end OMA.mo_284663_proof

theorem OMA.solution : type_of% @OMA.S_mo_284663.main := by
  refine ⟨OMA.mo_284663_proof.ccp ⟨OMA.mo_284663_proof.NP, OMA.mo_284663_proof.SP,
      OMA.mo_284663_proof.NP_ne_SP⟩, OMA.mo_284663_proof.pgi_sphere,
    OMA.mo_284663_proof.ccp ⟨1, Circle.exp Real.pi, Circle.exp_pi_ne_one.symm⟩,
    OMA.mo_284663_proof.pgi_circle, ?_⟩
  rintro ⟨Q, hQ, h2, h0⟩
  have h := hQ _ _ OMA.mo_284663_proof.sphere_equiv_circle
  rw [h2, h0] at h
  norm_num at h
