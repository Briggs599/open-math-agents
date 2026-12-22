import OMAStatements.S_mo_143126

open Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_143126.main := by
  intro α β σ L hσ
  have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 * σ ^ 2 := fun x => by positivity
  have h1 : Continuous fun x : ℝ => ((1 + x ^ 2 * σ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.add ((continuous_pow 2).mul continuous_const))
  have h1' : ∀ x : ℝ, ((1 + x ^ 2 * σ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    fun x => Complex.ofReal_ne_zero.mpr (hpos x).ne'
  have h2 : Continuous fun x : ℝ => Real.rpow (1 + x ^ 2 * σ ^ 2) L :=
    (continuous_const.add ((continuous_pow 2).mul continuous_const)).rpow_const
      (fun x => Or.inl (hpos x).ne')
  have h2' : ∀ x : ℝ, ((Real.rpow (1 + x ^ 2 * σ ^ 2) L : ℝ) : ℂ) ≠ 0 :=
    fun x => Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hpos x) L).ne'
  have hnum : Continuous fun x => OMA.S_mo_143126.numerator α β σ L x := by
    unfold OMA.S_mo_143126.numerator
    exact (Complex.continuous_exp.comp ((continuous_const.sub
      ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)).div h1 h1')).div
      (Complex.continuous_ofReal.comp h2) h2'
  have hf : Continuous fun x => (OMA.S_mo_143126.numerator α β σ L x).re :=
    Complex.continuous_re.comp hnum
  have hf0 : (OMA.S_mo_143126.numerator α β σ L 0).re = Real.exp α := by
    have e1 : (1 + (0:ℝ) ^ 2 * σ ^ 2) = 1 := by ring
    have e2 : Real.rpow (1 + (0:ℝ) ^ 2 * σ ^ 2) L = 1 := by
      rw [e1]
      exact Real.one_rpow L
    unfold OMA.S_mo_143126.numerator
    rw [e2, e1]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_one, div_one]
    exact Complex.exp_ofReal_re α
  have hc : 0 < Real.exp α / 2 := by positivity
  have hev := (hf.tendsto 0).eventually
    (lt_mem_nhds (show Real.exp α / 2 < (OMA.S_mo_143126.numerator α β σ L 0).re by
      rw [hf0]; linarith [Real.exp_pos α]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hδ2 : 0 < δ / 2 := by positivity
  refine ⟨δ / 2, hδ2, ?_⟩
  have hre : ∀ x : ℝ, (OMA.S_mo_143126.integrand α β σ L x).re =
      (OMA.S_mo_143126.numerator α β σ L x).re / x := fun x => Complex.div_ofReal_re _ _
  have hlow : ∀ ε : ℝ, 0 < ε → ε ≤ δ / 2 →
      Real.exp α / 2 * Real.log ((δ / 2) / ε) ≤
        ∫ x in ε..δ / 2, (OMA.S_mo_143126.integrand α β σ L x).re := by
    intro ε hε hεδ
    simp only [hre]
    rw [← integral_inv_of_pos hε hδ2, ← intervalIntegral.integral_const_mul]
    have hsub : ∀ x ∈ Set.uIcc ε (δ / 2), x ≠ 0 := by
      intro x hx
      rw [Set.uIcc_of_le hεδ] at hx
      exact (lt_of_lt_of_le hε hx.1).ne'
    apply intervalIntegral.integral_mono_on hεδ
    · exact (continuousOn_const.mul (continuousOn_id.inv₀ hsub)).intervalIntegrable
    · exact (hf.continuousOn.div continuousOn_id hsub).intervalIntegrable
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hε hx.1
      have hxd : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
        linarith [hx.2]
      have hb := hball hxd
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hb.le (inv_nonneg.2 hx0.le)
  have hG : Tendsto (fun ε : ℝ => Real.exp α / 2 * (Real.log (δ / 2) + -Real.log ε))
      (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hc (tendsto_atTop_add_const_left _ _
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))
  refine tendsto_atTop_mono' _ ?_ hG
  have hε1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hε2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ / 2 :=
    nhdsWithin_le_nhds (eventually_lt_nhds hδ2)
  filter_upwards [hε1, hε2] with ε he1 he2
  have := hlow ε he1 he2.le
  rw [Real.log_div hδ2.ne' he1.ne', sub_eq_add_neg] at this
  exact this
