import OMAStatements.S_mo_297180

namespace P297180
open OMA.S_mo_297180 Complex

section G
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem nIX (X : E) : ‖I • X‖ = ‖X‖ := by rw [norm_smul, Complex.norm_I, one_mul]

theorem Wi (X Y : E) :
    (inner ℂ (I • X) Y).re ≤ (‖X‖ ^ 2 + ‖Y‖ ^ 2) / 2 ∧
    ((inner ℂ (I • X) Y).re = (‖X‖ ^ 2 + ‖Y‖ ^ 2) / 2 ↔ Y = I • X) ∧
    -((‖X‖ ^ 2 + ‖Y‖ ^ 2) / 2) ≤ (inner ℂ (I • X) Y).re ∧
    ((inner ℂ (I • X) Y).re = -((‖X‖ ^ 2 + ‖Y‖ ^ 2) / 2) ↔ Y = -(I • X)) := by
  have h1 := norm_sub_sq (𝕜 := ℂ) Y (I • X)
  have h2 := norm_add_sq (𝕜 := ℂ) Y (I • X)
  have hs : RCLike.re (inner ℂ Y (I • X)) = (inner ℂ (I • X) Y).re := by
    have := inner_re_symm (𝕜 := ℂ) Y (I • X)
    rw [this]
    rfl
  rw [hs, nIX] at h1 h2
  have p1 := sq_nonneg ‖Y - I • X‖
  have p2 := sq_nonneg ‖Y + I • X‖
  refine ⟨by nlinarith, ⟨fun h => ?_, fun h => ?_⟩, by nlinarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : ‖Y - I • X‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))
  · subst h
    rw [sub_self, norm_zero] at h1
    linarith
  · have : ‖Y + I • X‖ ^ 2 = 0 := by linarith
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))
  · subst h
    rw [neg_add_cancel, norm_zero] at h2
    linarith

theorem P1 [CompleteSpace E] (φ : ℂ → E) (U : Set ℂ) (hU : IsOpen U)
    (hd : DifferentiableOn ℂ φ U) :
    InnerProductSpace.HarmonicOnNhd φ U ∧ ∀ z ∈ U, IsConformalAt φ z := by
  refine ⟨fun z hz => (hd.analyticAt (hU.mem_nhds hz)).harmonicAt, fun z hz => ?_⟩
  have hc := (differentiableAt_complex_iff_differentiableAt_real.1
    ((hd z hz).differentiableAt (hU.mem_nhds hz))).2
  unfold IsConformalAt dX dY metric
  rw [hc, nIX]
  refine ⟨rfl, ?_⟩
  rw [inner_smul_right]
  have h0 := inner_self_im (𝕜 := ℂ) (fderiv ℝ φ z 1)
  simp only [RCLike.im_to_complex] at h0
  rw [Complex.mul_re, h0]
  simp

theorem P2 (φ : ℂ → E) (z : ℂ) :
    kahlerForm (dX φ z) (dY φ z) ≤ energy φ z ∧
    (kahlerForm (dX φ z) (dY φ z) = energy φ z ↔ IsComplexPoint φ z) ∧
    -energy φ z ≤ kahlerForm (dX φ z) (dY φ z) ∧
    (kahlerForm (dX φ z) (dY φ z) = -energy φ z ↔ IsAntiComplexPoint φ z) :=
  Wi (dX φ z) (dY φ z)

theorem dpart {u : ℂ → ℝ} {x : ℂ} (h : InnerProductSpace.HarmonicAt u x) :
    DifferentiableAt ℂ (fun z ↦ (fderiv ℝ u z 1 : ℂ) - I * fderiv ℝ u z I) x := by
  first
  | exact _root_.HarmonicAt.differentiableAt_complex_partial h
  | exact InnerProductSpace.HarmonicAt.differentiableAt_complex_partial h
  | exact h.differentiableAt_complex_partial

theorem P3a (φ : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hpc : IsPreconnected U)
    (hh : InnerProductSpace.HarmonicOnNhd φ U) (z₀ : ℂ) (hz₀ : z₀ ∈ U)
    (hfr : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, IsComplexPoint φ z) : DifferentiableOn ℂ φ U := by
  have hdR : ∀ z ∈ U, DifferentiableAt ℝ φ z := fun z hz =>
    (hh z hz).1.differentiableAt (by norm_num)
  have key : ∀ v : E, ∀ z ∈ U, inner ℂ v (dX φ z + I • dY φ z) = 0 := by
    intro v
    let L1 : E →L[ℝ] ℝ := reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
    let L2 : E →L[ℝ] ℝ := imCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
    let H : ℂ → ℂ := fun z => ((fderiv ℝ (⇑L1 ∘ φ) z 1 : ℂ) - I * fderiv ℝ (⇑L1 ∘ φ) z I) -
      I * ((fderiv ℝ (⇑L2 ∘ φ) z 1 : ℂ) - I * fderiv ℝ (⇑L2 ∘ φ) z I)
    have hH : DifferentiableOn ℂ H U := fun z hz =>
      ((dpart ((hh z hz).comp_CLM L1)).sub
        ((differentiableAt_const I).mul (dpart ((hh z hz).comp_CLM L2)))).differentiableWithinAt
    have hval : ∀ z ∈ U, H z = starRingEnd ℂ (inner ℂ v (dX φ z + I • dY φ z)) := by
      intro z hz
      have e1 : fderiv ℝ (⇑L1 ∘ φ) z = L1.comp (fderiv ℝ φ z) :=
        (L1.hasFDerivAt.comp z (hdR z hz).hasFDerivAt).fderiv
      have e2 : fderiv ℝ (⇑L2 ∘ φ) z = L2.comp (fderiv ℝ φ z) :=
        (L2.hasFDerivAt.comp z (hdR z hz).hasFDerivAt).fderiv
      simp only [H, e1, e2]
      simp only [L1, L2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        innerSL_apply_apply, reCLM_apply, imCLM_apply, dX, dY, inner_add_right, inner_smul_right]
      generalize inner ℂ v ((fderiv ℝ φ z) 1) = p
      generalize inner ℂ v ((fderiv ℝ φ z) I) = q
      apply Complex.ext <;> simp <;> ring_nf
    have hA : AnalyticOnNhd ℂ H U := hH.analyticOnNhd hU
    have hfr' : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, H z = 0 := by
      have hev : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, z ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hz₀)
      refine (hfr.and_eventually hev).mono fun z hz => ?_
      rw [hval z hz.2]
      have hc : dY φ z = I • dX φ z := hz.1
      rw [hc, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, inner_zero_right, map_zero]
    have h0 := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hpc hz₀ hfr'
    intro z hz
    have h1 := h0 hz
    rw [Pi.zero_apply, hval z hz] at h1
    exact (map_eq_zero (starRingEnd ℂ)).1 h1
  intro z hz
  have h0 : dX φ z + I • dY φ z = 0 := inner_self_eq_zero.1 (key _ z hz)
  have hY : dY φ z = I • dX φ z := by
    have : dY φ z - I • dX φ z = (-I) • (dX φ z + I • dY φ z) := by
      rw [smul_add, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul, neg_smul]
      abel
    rw [h0, smul_zero, sub_eq_zero] at this
    exact this
  exact (differentiableAt_complex_iff_differentiableAt_real.2 ⟨hdR z hz, hY⟩).differentiableWithinAt

theorem P3b (φ : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hpc : IsPreconnected U)
    (hh : InnerProductSpace.HarmonicOnNhd φ U)
    (hV : ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ DifferentiableOn ℂ φ V) :
    DifferentiableOn ℂ φ U := by
  obtain ⟨V, hVo, ⟨z₀, hz₀⟩, hVU, hVd⟩ := hV
  apply P3a φ U hU hpc hh z₀ (hVU hz₀)
  have hev : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, IsComplexPoint φ z := by
    filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hz₀)] with z hz
    exact (differentiableAt_complex_iff_differentiableAt_real.1
      ((hVd z hz).differentiableAt (hVo.mem_nhds hz))).2
  exact hev.frequently

end G

theorem pm (a b : ℂ) (h1 : ‖a‖ = ‖b‖) (h2 : (inner ℂ a b).re = 0) (h3 : a ≠ 0) :
    b = I * a ∨ b = -(I * a) := by
  have hr : a.re * b.re + a.im * b.im = 0 := by
    rw [RCLike.inner_apply'] at h2
    simpa [Complex.mul_re] using h2
  have hn : b.re ^ 2 + b.im ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    have := congrArg (· ^ 2) h1
    simp only [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith [this]
  have hN : a.re ^ 2 + a.im ^ 2 ≠ 0 := by
    intro h
    apply h3
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  have hsq : (a.re * b.im - a.im * b.re) ^ 2 = (a.re ^ 2 + a.im ^ 2) ^ 2 := by
    linear_combination (a.re ^ 2 + a.im ^ 2) * hn - (a.re * b.re + a.im * b.im) * hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hc | hc
  · left
    have h5 : (b.re + a.im) ^ 2 + (b.im - a.re) ^ 2 = 0 := by linear_combination hn - 2 * hc
    have h6 : b.re + a.im = 0 := by nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
    have h7 : b.im - a.re = 0 := by nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
    apply Complex.ext <;> simp <;> linarith
  · right
    have h5 : (b.re - a.im) ^ 2 + (b.im + a.re) ^ 2 = 0 := by linear_combination hn + 2 * hc
    have h6 : b.re - a.im = 0 := by nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
    have h7 : b.im + a.re = 0 := by nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
    apply Complex.ext <;> simp <;> linarith

theorem P4 (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hpc : IsPreconnected U)
    (hf : ContDiffOn ℝ 1 f U) (hc : ∀ z ∈ U, IsConformalAt f z ∧ dX f z ≠ 0) :
    DifferentiableOn ℂ f U ∨ DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f z)) U := by
  have hdR : ∀ z ∈ U, DifferentiableAt ℝ f z := fun z hz =>
    ((hf.differentiableOn one_ne_zero) z hz).differentiableAt (hU.mem_nhds hz)
  have hpt : ∀ z ∈ U, dY f z = I * dX f z ∨ dY f z = -(I * dX f z) := fun z hz =>
    pm _ _ (hc z hz).1.1 (hc z hz).1.2 (hc z hz).2
  have hcf : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have cX : ContinuousOn (fun z => dX f z) U := hcf.clm_apply continuousOn_const
  have cY : ContinuousOn (fun z => dY f z) U := hcf.clm_apply continuousOn_const
  let g : ℂ → ℂ := fun z => dY f z - I * dX f z
  let h : ℂ → ℂ := fun z => dY f z + I * dX f z
  have cg : ContinuousOn g U := cY.sub (continuousOn_const.mul cX)
  have ch : ContinuousOn h U := cY.add (continuousOn_const.mul cX)
  have oA := cg.isOpen_inter_preimage hU (isOpen_compl_singleton : IsOpen ({(0 : ℂ)}ᶜ))
  have oB := ch.isOpen_inter_preimage hU (isOpen_compl_singleton : IsOpen ({(0 : ℂ)}ᶜ))
  have hg0 : ∀ z ∈ U, g z = 0 ↔ dY f z = I * dX f z := fun z _ => sub_eq_zero
  have hh0 : ∀ z ∈ U, h z = 0 ↔ dY f z = -(I * dX f z) := fun z _ => add_eq_zero_iff_eq_neg
  have hnb : ∀ z ∈ U, ¬ (g z = 0 ∧ h z = 0) := by
    intro z hz ⟨e1, e2⟩
    have e3 : (2 * I) * dX f z = 0 := by
      have : (2 * I) * dX f z = h z - g z := by simp only [h, g]; ring
      rw [this, e1, e2, sub_zero]
    rcases mul_eq_zero.1 e3 with e | e
    · simp at e
    · exact (hc z hz).2 e
  by_cases hA : (U ∩ (U ∩ g ⁻¹' {0}ᶜ)).Nonempty
  · by_cases hB : (U ∩ (U ∩ h ⁻¹' {0}ᶜ)).Nonempty
    · exfalso
      have cov : U ⊆ (U ∩ g ⁻¹' {0}ᶜ) ∪ (U ∩ h ⁻¹' {0}ᶜ) := by
        intro z hz
        by_cases e : g z = 0
        · right
          exact ⟨hz, fun e' => hnb z hz ⟨e, e'⟩⟩
        · left
          exact ⟨hz, e⟩
      obtain ⟨z, hz, ⟨_, hz1⟩, ⟨_, hz2⟩⟩ := hpc _ _ oA oB cov hA hB
      rcases hpt z hz with e | e
      · exact hz1 ((hg0 z hz).2 e)
      · exact hz2 ((hh0 z hz).2 e)
    · right
      have hall : ∀ z ∈ U, dY f z = -(I * dX f z) := by
        intro z hz
        by_contra e
        exact hB ⟨z, hz, hz, fun e' => e ((hh0 z hz).1 e')⟩
      have hfun : (fun z => (starRingEnd ℂ) (f z)) = ⇑(conjCLE : ℂ ≃L[ℝ] ℂ) ∘ f := by
        funext z
        simp [conjCLE_apply]
      rw [hfun]
      intro z hz
      have hd2 := (conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp z (hdR z hz).hasFDerivAt
      refine (differentiableAt_complex_iff_differentiableAt_real.2
        ⟨hd2.differentiableAt, ?_⟩).differentiableWithinAt
      rw [hd2.fderiv]
      have e := hall z hz
      simp only [dX, dY] at e
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, e,
        map_neg, map_mul, conj_I, smul_eq_mul]
      try ring
  · left
    intro z hz
    have e : dY f z = I * dX f z := by
      by_contra e
      exact hA ⟨z, hz, hz, fun e' => e ((hg0 z hz).1 e')⟩
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hdR z hz, ?_⟩).differentiableWithinAt
    simp only [dX, dY] at e
    rw [e, smul_eq_mul]

noncomputable def ea : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
noncomputable def eb : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]

theorem zz_eq : zzbar = fun z => z • ea + (starRingEnd ℂ z) • eb := by
  funext z
  ext i
  fin_cases i <;> simp [zzbar, ea, eb]

noncomputable def LZ : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  (ContinuousLinearMap.id ℝ ℂ).smulRight ea +
    ((conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).smulRight eb

theorem zzL : zzbar = ⇑LZ := by
  rw [zz_eq]
  funext z
  simp [LZ, conjCLE_apply]

theorem fdZ (z : ℂ) : fderiv ℝ zzbar z = LZ := by
  rw [zzL]
  exact LZ.fderiv

theorem dXZ (z : ℂ) : dX zzbar z = WithLp.toLp 2 ![1, 1] := by
  unfold dX
  rw [fdZ]
  ext i
  fin_cases i <;> simp [LZ, ea, eb, conjCLE_apply]

theorem dYZ (z : ℂ) : dY zzbar z = WithLp.toLp 2 ![I, -I] := by
  unfold dY
  rw [fdZ]
  ext i
  fin_cases i <;> simp [LZ, ea, eb, conjCLE_apply]

theorem P5 : InnerProductSpace.HarmonicOnNhd zzbar Set.univ ∧
    ∀ z : ℂ, IsConformalAt zzbar z ∧ dX zzbar z ≠ 0 ∧
      ¬ IsComplexPoint zzbar z ∧ ¬ IsAntiComplexPoint zzbar z := by
  refine ⟨fun z _ => ?_, fun z => ?_⟩
  · have hid : InnerProductSpace.HarmonicAt (id : ℂ → ℂ) z := analyticAt_id.harmonicAt
    have := hid.comp_CLM LZ
    rw [zzL]
    exact this
  · unfold IsConformalAt IsComplexPoint IsAntiComplexPoint metric
    rw [dXZ, dYZ]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply']
    · intro h
      have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => (x 0).re) h
      norm_num [PiLp.toLp_apply] at h1
    · intro h
      have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => (x 1).im) h
      norm_num [PiLp.toLp_apply] at h1
    · intro h
      have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => (x 0).im) h
      norm_num [PiLp.toLp_apply] at h1

end P297180

theorem OMA.solution : type_of% @OMA.S_mo_297180.main := by
  refine ⟨fun φ U hU hd => P297180.P1 φ U hU hd, fun φ z => P297180.P2 φ z,
    fun φ U hU hpc hh => ⟨fun ⟨z₀, hz₀, hfr⟩ => P297180.P3a φ U hU hpc hh z₀ hz₀ hfr,
      fun hV => P297180.P3b φ U hU hpc hh hV⟩,
    fun f U hU hpc hf hc => P297180.P4 f U hU hpc hf hc, P297180.P5⟩
