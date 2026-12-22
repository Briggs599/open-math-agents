import OMAStatements.S_mo_225260

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_225260

namespace OMA.D225260

/-- Success probability `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

lemma half_ne : half ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  simp [half] at this

lemma half_val : ((half : unitInterval) : ℝ) = 1 / 2 := rfl

/-- One-coordinate law: geometric with parameter `1/2`, i.e. `P(k) = 2^-(k+1)`. -/
noncomputable abbrev ν : Measure ℕ := geometricMeasure half

/-- Bernoulli-type product measure on `ℕ → ℕ`. -/
noncomputable abbrev μ : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ => ν)

/-- The left shift. -/
def T (ω : ℕ → ℕ) : ℕ → ℕ := fun i => ω (i + 1)

lemma T_mp : MeasurePreserving T μ μ := by
  refine ⟨by unfold T; fun_prop, ?_⟩
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν)
    (f := fun i : ℕ => i + 1) (add_left_injective 1)
  exact h

lemma iterate_T (n : ℕ) (x : ℕ → ℕ) : T^[n] x = fun i => x (i + n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    funext i
    rfl

/-- `g k = (√2)^k`: integrable for the geometric law but `g^2 = 2^k` is not. -/
noncomputable def g (k : ℕ) : ℝ := Real.sqrt 2 ^ k

lemma g_sq (k : ℕ) : g k * g k = 2 ^ k := by
  unfold g
  rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]

lemma g_nonneg (k : ℕ) : 0 ≤ g k := by
  unfold g; positivity

lemma sqrt2_lt : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma g_int : Integrable g ν := by
  rw [integrable_geometricMeasure_iff half_ne]
  have e : (fun n : ℕ => (1 - ((half : unitInterval) : ℝ)) ^ n * (half : ℝ) * ‖g n‖) =
      fun n : ℕ => (1 / 2) * (Real.sqrt 2 / 2) ^ n := by
    funext n
    rw [half_val, Real.norm_of_nonneg (g_nonneg n), g]
    ring
  rw [e]
  apply Summable.mul_left
  apply summable_geometric_of_lt_one (by positivity)
  rw [div_lt_one (by norm_num)]
  exact sqrt2_lt

/-- The test function `x ↦ g (x 0)`. -/
noncomputable def f (x : ℕ → ℕ) : ℝ := g (x 0)

lemma f_memLp : MemLp f (ENNReal.ofReal 1) μ := by
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0
  have h2 : Integrable (g ∘ Function.eval 0) μ :=
    (hmp.integrable_comp (measurable_of_countable g).aestronglyMeasurable).2 g_int
  exact h2

/-- Truncation of `g ^ 2` at level `2 ^ K`. -/
noncomputable def Y (K : ℕ) (k : ℕ) : ℝ := min (2 ^ k) (2 ^ K)

lemma Y_nonneg (K k : ℕ) : 0 ≤ Y K k :=
  le_min (by positivity) (by positivity)

lemma Y_le (K k : ℕ) : Y K k ≤ 2 ^ K := min_le_right _ _

/-- The truncated variables `X K i ω = Y K (ω (i+1))`. -/
noncomputable def Xv (K : ℕ) (i : ℕ) (ω : ℕ → ℕ) : ℝ := Y K (ω (i + 1))

lemma Xv_meas (K i : ℕ) : Measurable (Xv K i) :=
  (measurable_of_countable (Y K)).comp (measurable_pi_apply (i + 1))

lemma map_Xv (K i : ℕ) : μ.map (Xv K i) = ν.map (Y K) := by
  have h1 : Xv K i = Y K ∘ Function.eval (i + 1) := rfl
  rw [h1, ← Measure.map_map (measurable_of_countable (Y K)) (measurable_pi_apply (i + 1)),
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) (i + 1)).map_eq]

lemma slln (K : ℕ) : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, Xv K i ω) / n)
    atTop (𝓝 (∫ ω, Xv K 0 ω ∂μ)) := by
  apply strong_law_ae_real (Xv K)
  · refine Integrable.of_bound (Xv_meas K 0).aestronglyMeasurable (2 ^ K) ?_
    refine Eventually.of_forall fun ω => ?_
    show ‖Y K (ω (0 + 1))‖ ≤ 2 ^ K
    rw [Real.norm_of_nonneg (Y_nonneg _ _)]
    exact Y_le _ _
  · have hI := (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ (k : ℕ) => Y K k)
      (fun _ => measurable_of_countable (Y K))).precomp (add_left_injective 1)
    intro i j hij
    exact hI.indepFun hij
  · intro i
    exact ⟨(Xv_meas K i).aemeasurable, (Xv_meas K 0).aemeasurable, by
      rw [map_Xv, map_Xv]⟩

lemma E_ge (K : ℕ) : ((K : ℝ) + 1) / 2 ≤ ∫ ω, Xv K 0 ω ∂μ := by
  have h1 : ∫ ω, Xv K 0 ω ∂μ = ∫ k, Y K k ∂ν := by
    have hI : ∫ y, Y K y ∂(μ.map (fun f : ℕ → ℕ => f 1)) = ∫ x, Y K (x 1) ∂μ :=
      integral_map (measurable_pi_apply 1).aemeasurable
        (measurable_of_countable (Y K)).aestronglyMeasurable
    have hmap : μ.map (fun f : ℕ → ℕ => f 1) = ν :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 1).map_eq
    rw [hmap] at hI
    exact hI.symm
  rw [h1, integral_geometricMeasure half_ne]
  have hsum : Summable (fun n : ℕ => ((1 - ((half : unitInterval) : ℝ)) ^ n * (half : ℝ)) • Y K n) := by
    have hint : Integrable (Y K) ν := Integrable.of_bound
      (measurable_of_countable (Y K)).aestronglyMeasurable (2 ^ K)
      (Eventually.of_forall fun k => by
        rw [Real.norm_of_nonneg (Y_nonneg _ _)]
        exact Y_le _ _)
    have := (integrable_geometricMeasure_iff half_ne).1 hint
    refine this.congr fun n => ?_
    rw [smul_eq_mul, Real.norm_of_nonneg (Y_nonneg _ _)]
  have hle := hsum.sum_le_tsum (Finset.range (K + 1)) (fun n _ => by
    rw [smul_eq_mul, half_val]
    exact mul_nonneg (by positivity) (Y_nonneg _ _))
  have hterm : ∀ n ∈ Finset.range (K + 1),
      ((1 - ((half : unitInterval) : ℝ)) ^ n * (half : ℝ)) • Y K n = 1 / 2 := by
    intro n hn
    have hnK : n ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have hY : Y K n = 2 ^ n := by
      unfold Y
      exact min_eq_left (pow_le_pow_right₀ (by norm_num) hnK)
    rw [hY, smul_eq_mul, half_val]
    have h2 : ((1 : ℝ) - 1 / 2) ^ n * 2 ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    calc ((1 : ℝ) - 1 / 2) ^ n * (1 / 2) * 2 ^ n = (((1 : ℝ) - 1 / 2) ^ n * 2 ^ n) * (1 / 2) := by
          ring
      _ = 1 / 2 := by rw [h2, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  push_cast at hle
  linarith

lemma sum_Icc_shift (h : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, h n = ∑ i ∈ Finset.range N, h (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

lemma avg_ge (K N : ℕ) (x : ℕ → ℕ) :
    (∑ i ∈ Finset.range N, Xv K i x) / N ≤ doubleAverage T 1 1 f f x N := by
  unfold doubleAverage
  have hterm : ∀ n ∈ Finset.Icc 1 N, Y K (x n) ≤ f (T^[1 * n] x) * f (T^[1 * n] x) := by
    intro n _
    rw [one_mul, iterate_T]
    simp only [f, zero_add]
    rw [g_sq]
    exact min_le_left _ _
  have hS : ∑ i ∈ Finset.range N, Xv K i x ≤
      ∑ n ∈ Finset.Icc 1 N, f (T^[1 * n] x) * f (T^[1 * n] x) := by
    rw [sum_Icc_shift]
    apply Finset.sum_le_sum
    intro i hi
    have := hterm (i + 1) (Finset.mem_Icc.2 ⟨by omega, by
      have := Finset.mem_range.1 hi
      omega⟩)
    exact this
  rw [div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_left hS (by positivity)

end OMA.D225260

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225260.main) := by
  intro h
  have H := h 1 le_rfl (ℕ → ℕ) OMA.D225260.μ OMA.D225260.T OMA.D225260.T_mp 1 1
    OMA.D225260.f OMA.D225260.f OMA.D225260.f_memLp OMA.D225260.f_memLp
  have H2 : ∀ᵐ x ∂OMA.D225260.μ, ∀ K : ℕ,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, OMA.D225260.Xv K i x) / n) atTop
        (𝓝 (∫ ω, OMA.D225260.Xv K 0 ω ∂OMA.D225260.μ)) :=
    ae_all_iff.2 fun K => OMA.D225260.slln K
  obtain ⟨x, ⟨l, hl⟩, hx⟩ := (H.and H2).exists
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * l)
  have hle : ∫ ω, OMA.D225260.Xv K 0 ω ∂OMA.D225260.μ ≤ l :=
    le_of_tendsto_of_tendsto' (hx K) hl (fun N => OMA.D225260.avg_ge K N x)
  have hE := OMA.D225260.E_ge K
  linarith
