import OMAStatements.S_arxiv_2504_06297

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_06297.main := by
  intro ι l _ ε α N d m c hd hm hc hε hNα hlim
  dsimp only
  have hε0 : Tendsto ε l (𝓝 0) := (tendsto_nhdsWithin_iff.1 hε).1
  have hεpos : ∀ᶠ i in l, 0 < ε i := (tendsto_nhdsWithin_iff.1 hε).2
  have hrp : ∀ p : ℝ, 0 < p → Tendsto (fun i => ε i ^ p) l (𝓝 0) := by
    intro p hp
    have h := ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto).comp hε0
    rwa [Real.zero_rpow hp.ne'] at h
  -- part A
  have hA : ∀ᶠ i in l, (N i : ℝ) * ε i ^ d = α i * ε i := by
    filter_upwards [hNα] with i hi
    rw [← hi]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  -- part B
  have hB : Tendsto (fun i => (N i : ℝ) * ε i ^ d / ε i ^ (1 - m)) l (𝓝 c) := by
    refine hlim.congr' ?_
    filter_upwards [hA, hεpos] with i hi hp
    rw [hi, sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
    field_simp [hp.ne']
  -- part C
  have hC : Tendsto (fun i => (α i)⁻¹ / ε i ^ m) l (𝓝 c⁻¹) := by
    refine (hlim.inv₀ hc.ne').congr' ?_
    filter_upwards [hεpos] with i hp
    rw [Real.rpow_neg hp.le, div_inv_eq_mul, mul_inv, div_eq_mul_inv]
  -- part D
  have hD : Tendsto (fun i => (α i)⁻¹) l (𝓝 0) := by
    have h := hC.mul (hrp m hm)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hεpos] with i hp
    have : ε i ^ m ≠ 0 := (Real.rpow_pos_of_pos hp m).ne'
    field_simp
  refine ⟨hA, hB, hC, hD, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · have h := hB.mul (hrp (1 - m) (by linarith))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hεpos] with i hp
    have : ε i ^ (1 - m) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    field_simp
  · have hpos : Tendsto (fun i => ε i ^ (m - 1)) l (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hrp (m - 1) (by linarith), by
        filter_upwards [hεpos] with i hp
        exact Real.rpow_pos_of_pos hp _⟩
    have hinf := tendsto_inv_nhdsGT_zero.comp hpos
    have h := hB.pos_mul_atTop hc hinf
    refine h.congr' ?_
    filter_upwards [hεpos] with i hp
    have e : (ε i ^ (m - 1))⁻¹ = ε i ^ (1 - m) := by
      rw [← Real.rpow_neg hp.le, neg_sub]
    simp only [Function.comp, e]
    have : ε i ^ (1 - m) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    field_simp
  · subst h1
    simpa using hB
  · filter_upwards [hA, h1, hεpos] with i hi hα hp
    rw [hi, hα]
    field_simp [hp.ne']
