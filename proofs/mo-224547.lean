import OMAStatements.S_mo_224547
import Mathlib

open scoped Manifold ContDiff

namespace OMA.mo_224547_proof

open OMA.S_mo_224547 Set Filter Topology

/-! ### The covering map `ℂ → Torus` -/

theorem isLocalHomeomorph_prodMap {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {f : X → Y} {g : X' → Y'}
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) : IsLocalHomeomorph (Prod.map f g) := by
  intro x
  obtain ⟨e1, h1, rfl⟩ := hf x.1
  obtain ⟨e2, h2, rfl⟩ := hg x.2
  exact ⟨e1.prod e2, ⟨h1, h2⟩, rfl⟩

/-- The projection `ℂ → Torus`, `z ↦ (re z mod 1, im z mod 1)`. -/
noncomputable def proj : ℂ → Torus :=
  Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) ((↑) : ℝ → AddCircle (1 : ℝ)) ∘
    Complex.equivRealProdCLM.toHomeomorph

theorem proj_apply (z : ℂ) : proj z = ((z.re : AddCircle (1 : ℝ)), (z.im : AddCircle (1 : ℝ))) :=
  rfl

theorem proj_isLocalHomeomorph : IsLocalHomeomorph proj :=
  (isLocalHomeomorph_prodMap (AddCircle.isLocalHomeomorph_coe (1 : ℝ))
    (AddCircle.isLocalHomeomorph_coe (1 : ℝ))).comp
    Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph

theorem proj_continuous : Continuous proj := proj_isLocalHomeomorph.continuous

theorem proj_surjective : Function.Surjective proj := by
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact ⟨⟨x, y⟩, rfl⟩

theorem int_of_coe_eq {a b : ℝ} (h : (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ))) :
    ∃ m : ℤ, a - b = m := by
  have h' : ((a - b : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h'
  obtain ⟨n, hn⟩ := h'
  refine ⟨n, ?_⟩
  rw [← hn, zsmul_eq_mul, mul_one]

theorem int_eq_of_close {m n : ℤ} (h : |(m : ℝ) - n| < 1 / 2) : m = n := by
  have h1 := (abs_lt.mp h).1
  have h2 := (abs_lt.mp h).2
  have h3 : ((m - n : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h4 : (-1 : ℝ) < ((m - n : ℤ) : ℝ) := by push_cast; linarith
  have h5 : m - n < 1 := by exact_mod_cast h3
  have h6 : -1 < m - n := by exact_mod_cast h4
  omega

/-- A continuous lift of an affine map through `proj` is locally affine. -/
theorem eventually_affine {k : ℂ} {g : ℂ → ℂ} {s : Set ℂ} {w0 : ℂ}
    (hg : ContinuousWithinAt g s w0) (hw0 : w0 ∈ s)
    (hπ : ∀ w ∈ s, proj (g w) = proj (k * w)) :
    g =ᶠ[𝓝[s] w0] fun w => k * w + (g w0 - k * w0) := by
  have hd : ContinuousWithinAt (fun w => g w - k * w) s w0 :=
    hg.sub ((continuous_const.mul continuous_id).continuousWithinAt)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hd (1 / 2) (by norm_num)
  filter_upwards [inter_mem_nhdsWithin s (Metric.ball_mem_nhds w0 hδ)] with w hw
  have h1 : dist (g w - k * w) (g w0 - k * w0) < 1 / 2 :=
    hball hw.1 (Metric.mem_ball.mp hw.2)
  rw [Complex.dist_eq] at h1
  have hre := (Complex.abs_re_le_norm (g w - k * w - (g w0 - k * w0))).trans_lt h1
  have him := (Complex.abs_im_le_norm (g w - k * w - (g w0 - k * w0))).trans_lt h1
  have e1 := hπ w hw.1
  have e0 := hπ w0 hw0
  rw [proj_apply, proj_apply, Prod.mk.injEq] at e1 e0
  obtain ⟨m, hm⟩ := int_of_coe_eq e1.1
  obtain ⟨n, hn⟩ := int_of_coe_eq e1.2
  obtain ⟨m0, hm0⟩ := int_of_coe_eq e0.1
  obtain ⟨n0, hn0⟩ := int_of_coe_eq e0.2
  simp only [Complex.sub_re, Complex.sub_im] at hre him
  have hmm : m = m0 := int_eq_of_close (by rw [← hm, ← hm0]; linarith [hre])
  have hnn : n = n0 := int_eq_of_close (by rw [← hn, ← hn0]; linarith [him])
  subst hmm hnn
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re]
    linarith
  · simp only [Complex.add_im, Complex.sub_im]
    linarith

/-! ### The complex structure on the torus -/

/-- Charts of the torus: local inverses of `proj`. -/
noncomputable def torusCharts : ChartedSpace ℂ Torus :=
  proj_isLocalHomeomorph.chartedSpace proj_surjective

theorem affine_contDiff (k c : ℂ) : ContDiff ℂ ω (fun w : ℂ => k * w + c) :=
  (contDiff_const.mul contDiff_id).add contDiff_const

theorem torus_isManifold : letI := torusCharts; IsManifold 𝓘(ℂ) ω Torus := by
  letI := torusCharts
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨q, rfl⟩ := he
  obtain ⟨q', rfl⟩ := he'
  intro w hw
  set L := proj_isLocalHomeomorph.localInverseAt (proj_surjective.hasRightInverse.choose q)
  set L' := proj_isLocalHomeomorph.localInverseAt (proj_surjective.hasRightInverse.choose q')
  have hsymm : ∀ v, L.symm v = proj v := fun v =>
    congrFun (proj_isLocalHomeomorph.localInverseAt_symm _) v
  have hF : ∀ v, (𝓘(ℂ) ∘ ((L.trans (chartAt ℂ (proj_surjective.hasRightInverse.choose q))).symm ≫ₕ
      L'.trans (chartAt ℂ (proj_surjective.hasRightInverse.choose q'))) ∘ 𝓘(ℂ).symm) v =
      L' (proj v) := by
    intro v
    change L' (L.symm v) = L' (proj v)
    rw [hsymm]
  have hmem : ∀ v ∈ (𝓘(ℂ).symm ⁻¹' ((L.trans (chartAt ℂ
      (proj_surjective.hasRightInverse.choose q))).symm ≫ₕ
      L'.trans (chartAt ℂ (proj_surjective.hasRightInverse.choose q'))).source ∩ range 𝓘(ℂ)),
      proj v ∈ L'.source := by
    intro v hv
    have h1 := hv.1.2
    have h2 : L.symm v ∈ L'.source := h1.1
    rwa [hsymm] at h2
  have hcont : ContinuousWithinAt (fun v => L' (proj v)) (𝓘(ℂ).symm ⁻¹' ((L.trans (chartAt ℂ
      (proj_surjective.hasRightInverse.choose q))).symm ≫ₕ
      L'.trans (chartAt ℂ (proj_surjective.hasRightInverse.choose q'))).source ∩ range 𝓘(ℂ)) w :=
    (L'.continuousOn.continuousWithinAt (hmem w hw)).comp proj_continuous.continuousWithinAt
      (fun v hv => hmem v hv)
  have hev := eventually_affine (k := 1) hcont hw (fun v hv => by
    rw [one_mul]
    exact proj_isLocalHomeomorph.apply_localInverseAt_of_mem (hmem v hv))
  refine ((affine_contDiff 1 (L' (proj w) - 1 * w)).contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev] with v hv
    simp only [hF v]
    exact hv
  · simp only [hF w]
    ring

theorem doubling_proj (w : ℂ) : doubling (proj w) = proj (2 * w) := by
  rw [proj_apply, proj_apply]
  change ((2 • (w.re : AddCircle (1 : ℝ))), (2 • (w.im : AddCircle (1 : ℝ)))) = _
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul]
  congr 2
  · simp [nsmul_eq_mul, Complex.mul_re]
  · simp [nsmul_eq_mul, Complex.mul_im]

theorem doubling_contMDiff : letI := torusCharts; ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω doubling := by
  letI := torusCharts
  haveI : IsManifold 𝓘(ℂ) ω Torus := torus_isManifold
  rw [contMDiff_iff]
  refine ⟨?_, fun x y => ?_⟩
  · change Continuous fun p : Torus => 2 • p
    exact continuous_id.nsmul 2
  intro w hw
  set L := proj_isLocalHomeomorph.localInverseAt (proj_surjective.hasRightInverse.choose x)
  set L' := proj_isLocalHomeomorph.localInverseAt (proj_surjective.hasRightInverse.choose y)
  have hsymm : ∀ v, L.symm v = proj v := fun v =>
    congrFun (proj_isLocalHomeomorph.localInverseAt_symm _) v
  have hF : ∀ v, (extChartAt 𝓘(ℂ) y ∘ doubling ∘ (extChartAt 𝓘(ℂ) x).symm) v =
      L' (proj (2 * v)) := by
    intro v
    change L' (doubling (L.symm v)) = L' (proj (2 * v))
    rw [hsymm, doubling_proj]
  have hmem : ∀ v ∈ (extChartAt 𝓘(ℂ) x).target ∩
      (extChartAt 𝓘(ℂ) x).symm ⁻¹' doubling ⁻¹' (extChartAt 𝓘(ℂ) y).source,
      proj (2 * v) ∈ L'.source := by
    intro v hv
    have h2 : doubling (L.symm v) ∈ L'.source := hv.2.1.1
    rwa [hsymm, doubling_proj] at h2
  have hcont : ContinuousWithinAt (fun v => L' (proj (2 * v)))
      ((extChartAt 𝓘(ℂ) x).target ∩
        (extChartAt 𝓘(ℂ) x).symm ⁻¹' doubling ⁻¹' (extChartAt 𝓘(ℂ) y).source) w :=
    ContinuousWithinAt.comp (f := fun v : ℂ => proj (2 * v))
      (L'.continuousOn.continuousWithinAt (hmem w hw))
      ((proj_continuous.comp (continuous_const.mul continuous_id)).continuousWithinAt)
      (fun v hv => hmem v hv)
  have hev := eventually_affine (k := 2) hcont hw (fun v hv =>
    proj_isLocalHomeomorph.apply_localInverseAt_of_mem (hmem v hv))
  refine ((affine_contDiff 2 (L' (proj (2 * w)) - 2 * w)).contDiffWithinAt).congr_of_eventuallyEq
    ?_ ?_
  · filter_upwards [hev] with v hv
    simp only [hF v]
    exact hv
  · simp only [hF w]
    ring

/-! ### The doubling covering -/

theorem torsion_finite : {x : AddCircle (1 : ℝ) | 2 • x = 0}.Finite := by
  have h := AddCircle.finite_torsion_of_isSMulRegular_int (1 : ℝ) 2 (by
    intro a b hab
    simp only [zsmul_eq_mul] at hab
    push_cast at hab
    linarith)
  have heq : {x : AddCircle (1 : ℝ) | 2 • x = 0} = {x : AddCircle (1 : ℝ) | (2 : ℤ) • x = 0} := by
    ext x
    rw [mem_setOf_eq, mem_setOf_eq, two_zsmul, two_nsmul]
  rw [heq]
  exact h

theorem ker_finite : (doubling.ker : Set Torus).Finite := by
  refine (torsion_finite.prod torsion_finite).subset ?_
  intro x hx
  have hx' : 2 • x = 0 := AddMonoidHom.mem_ker.mp hx
  exact ⟨congrArg Prod.fst hx', congrArg Prod.snd hx'⟩

theorem doubling_eq : (doubling : Torus → Torus) =
    Prod.map (fun a : AddCircle (1 : ℝ) => 2 • a) (fun a : AddCircle (1 : ℝ) => 2 • a) := by
  funext x
  rfl

theorem doubling_covering : IsAddQuotientCoveringMap doubling doubling.ker := by
  have h1 := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isOpenQuotientMap
  have hq : Topology.IsQuotientMap (doubling : Torus → Torus) := by
    rw [doubling_eq]
    exact (h1.prodMap h1).isQuotientMap
  exact hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom ker_finite.isDiscrete

/-! ### No continuous section -/

theorem no_section : ¬ ∃ t : Torus → Torus, Continuous t ∧ Function.RightInverse t doubling := by
  rintro ⟨t, ht, hinv⟩
  let k : ℝ → AddCircle (1 : ℝ) := fun r => (t ((r : AddCircle (1 : ℝ)), 0)).1
  have hkc : Continuous k :=
    continuous_fst.comp (ht.comp ((AddCircle.continuous_mk' (1 : ℝ)).prodMk continuous_const))
  have hk2 : ∀ r : ℝ, 2 • k r = (r : AddCircle (1 : ℝ)) := by
    intro r
    have := congrArg Prod.fst (hinv ((r : AddCircle (1 : ℝ)), 0))
    exact this
  let e : ℝ → AddCircle (1 : ℝ) := fun r => k r - k 0 - ((r / 2 : ℝ) : AddCircle (1 : ℝ))
  have hec : Continuous e :=
    (hkc.sub continuous_const).sub ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_id.div_const 2))
  have he2 : ∀ r, e r ∈ {x : AddCircle (1 : ℝ) | 2 • x = 0} := by
    intro r
    show 2 • (k r - k 0 - ((r / 2 : ℝ) : AddCircle (1 : ℝ))) = 0
    rw [smul_sub, smul_sub, hk2, hk2, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    rw [show ((2 : ℕ) : ℝ) * (r / 2) = r by push_cast; ring]
    simp
  have hconst : e 1 = e 0 :=
    isPreconnected_univ.constant_of_mapsTo torsion_finite.isDiscrete hec.continuousOn
      (fun r _ => he2 r) (mem_univ _) (mem_univ _)
  have he0 : e 0 = 0 := by
    show k 0 - k 0 - ((0 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0
    simp
  have hk1 : k 1 = k 0 := by
    show (t (((1 : ℝ) : AddCircle (1 : ℝ)), 0)).1 = (t (((0 : ℝ) : AddCircle (1 : ℝ)), 0)).1
    rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
  have he1 : e 1 = -(((1 / 2 : ℝ)) : AddCircle (1 : ℝ)) := by
    show k 1 - k 0 - ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = _
    rw [hk1, sub_self, zero_sub]
  rw [he1, he0, neg_eq_zero] at hconst
  rw [AddCircle.coe_eq_zero_iff] at hconst
  obtain ⟨n, hn⟩ := hconst
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; rw [hn]; norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-! ### The zero Lie algebra -/

theorem zero_semisimple {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Subsingleton L] :
    LieAlgebra.IsSemisimple ℂ L := by
  have hsub : ∀ I : LieIdeal ℂ L, I = ⊥ := fun I => by
    ext x
    rw [LieSubmodule.mem_bot]
    constructor
    · intro _
      exact Subsingleton.elim x 0
    · intro hx
      rw [hx]
      exact I.zero_mem
  have hatoms : {I : LieIdeal ℂ L | IsAtom I} = ∅ := by
    ext I
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    intro h
    exact h.1 (hsub I)
  refine ⟨?_, ?_, ?_⟩
  · rw [hatoms, sSup_empty]
    exact (hsub ⊤).symm
  · rw [hatoms]
    exact sSupIndep_empty
  · intro I hI
    exact absurd (hsub I) hI.1

theorem zero_regular {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module.Free ℂ L]
    [Module.Finite ℂ L] [Subsingleton L] (x : L) : LieAlgebra.IsRegular ℂ x := by
  rw [LieAlgebra.isRegular_def]
  have hfin : Module.finrank ℂ L = 0 := Module.finrank_zero_of_subsingleton
  have hrank : LieAlgebra.rank ℂ L = 0 := by
    show LieModule.rank ℂ L L = 0
    have := LieModule.rank_le_finrank ℂ L L
    rw [hfin] at this
    omega
  have hdeg : (LieAlgebra.ad ℂ L x).charpoly.natDegree = 0 := by
    rw [LinearMap.charpoly_natDegree, hfin]
  have hone : (LieAlgebra.ad ℂ L x).charpoly = 1 :=
    (Polynomial.Monic.natDegree_eq_zero (LinearMap.charpoly_monic _)).mp hdeg
  rw [hone, hrank, Polynomial.coeff_one_zero]
  exact one_ne_zero

end OMA.mo_224547_proof

open OMA.S_mo_224547 OMA.mo_224547_proof


theorem OMA.solution : type_of% @OMA.S_mo_224547.main := by
  letI : LieRing ZeroLieSpace := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ ZeroLieSpace := LieAlgebra.ofAssociativeAlgebra
  refine ⟨torusCharts, ?_⟩
  letI := torusCharts
  exact ⟨torus_isManifold, inferInstance, doubling_contMDiff, doubling_covering,
    ker_finite.to_subtype, zero_semisimple,
    ⟨fun _ => 0, contMDiff_const, fun _ => zero_regular _⟩, no_section⟩
