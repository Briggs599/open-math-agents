import OMAStatements.S_mo_272953
import Mathlib

/-!
Proof of `mo-272953`.

Write `G` for the standard normal law and `R = S^(1/2)` (the operator `root S`).

* By definition `multivariateGaussian m S` is the image of the standard Gaussian `η` on the
  Euclidean space under `η ↦ m + R η`. Since `R` is self-adjoint, `⟪m + R η, x⟫ = ⟪m, x⟫ + ⟪η, R x⟫`,
  and for a unit vector `u` the law of `⟪η, u⟫` is `G`. Hence the probability of `b ≤ ⟪ξ, x⟫`
  is `tail ((b - ⟪m, x⟫) / ‖R x‖)` when `R x ≠ 0`, and is `1` or `0` (according to `b ≤ ⟪m, x⟫`)
  when `R x = 0`.
* `tail` is strictly decreasing (the density of `G` is positive), `1`-Lipschitz (the density is at
  most `1`), tends to `1` at `-∞` and to `0` at `+∞` (through the distribution function of `G`),
  and `tail 0 = 1/2` by symmetry. This gives the unique quantile and the cone form.
* Convexity for `ε < 1/2`: if `ε ≤ 0` the feasible set is `{R x = 0, ⟪m, x⟫ < b}` (or empty); if
  `0 < ε < 1/2` then `ε = tail q` with `q > 0`, and the feasible set is
  `{q ‖R x‖ ≤ b - ⟪m, x⟫, and ⟪m, x⟫ < b if R x = 0}`, which is convex because `x ↦ ‖R x‖` is
  convex. For `1/2 ≤ ε < 1`, in dimension one with `m = 0`, `S = 1`, `b = 0`, both unit vectors
  are feasible (probability `1/2`) but their midpoint `0` is not (probability `1`).
* The exponential moment bound is Markov's inequality, since `1 ≤ exp (t (⟪ξ, x⟫ - b))` exactly
  when `b ≤ ⟪ξ, x⟫`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace MatrixOrder

namespace OMA.mo272953_proof

open OMA.S_mo_272953

/-! ### Elementary order facts -/

lemma sa_le {f : ℝ → ℝ} (hf : StrictAnti f) {a b : ℝ} : f a ≤ f b ↔ b ≤ a := by
  constructor
  · intro h
    rcases le_or_gt b a with h' | h'
    · exact h'
    · exact absurd h (not_le.mpr (hf h'))
  · intro h
    rcases h.lt_or_eq with h' | h'
    · exact (hf h').le
    · subst h'
      exact le_rfl

lemma sa_lt {f : ℝ → ℝ} (hf : StrictAnti f) {a b : ℝ} : f a < f b ↔ b < a := by
  constructor
  · intro h
    rcases le_or_gt a b with h' | h'
    · exact absurd h (not_lt.mpr ((sa_le hf).mpr h'))
    · exact h'
  · intro h
    exact hf h

lemma convex_lt {a c u v b : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) (hu : u < b)
    (hv : v < b) : a * u + c * v < b := by
  have hm : max u v < b := max_lt hu hv
  have h1 : a * u ≤ a * max u v := mul_le_mul_of_nonneg_left (le_max_left u v) ha
  have h2 : c * v ≤ c * max u v := mul_le_mul_of_nonneg_left (le_max_right u v) hc
  have h3 : a * max u v + c * max u v = max u v := by rw [← add_mul, hac, one_mul]
  linarith

lemma aux {a c q X cx cy b : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hq : 0 < q) (hX : 0 ≤ X)
    (h1 : q * X ≤ b - cx) (h2 : 0 ≤ b - cy) (hsum : b ≤ a * cx + c * cy) (hac : a + c = 1) :
    X = 0 ∧ b ≤ cx := by
  have e1 : a * (b - cx) + c * (b - cy) = b - (a * cx + c * cy) := by
    linear_combination b * hac
  have e2 : 0 ≤ c * (b - cy) := mul_nonneg hc h2
  have e3 : a * (b - cx) ≤ 0 := by linarith
  have e4 : b - cx ≤ 0 := by
    by_contra h
    exact absurd e3 (not_le.mpr (mul_pos ha (not_le.mp h)))
  have e5 : X ≤ 0 := by
    by_contra h
    have := mul_pos hq (not_le.mp h)
    linarith
  exact ⟨le_antisymm e5 hX, by linarith⟩

/-! ### The standard normal law -/

lemma pdf_le_one (x : ℝ) : gaussianPDF 0 1 x ≤ 1 := by
  rw [gaussianPDF, ENNReal.ofReal_le_one, gaussianPDFReal]
  have h2 : (0 : ℝ) < 2 * ((1 : NNReal) : ℝ) := by
    rw [NNReal.coe_one]
    norm_num
  have h1 : (1 : ℝ) ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) := by
    have h3 : (1 : ℝ) ≤ 2 * Real.pi * ((1 : NNReal) : ℝ) := by
      rw [NNReal.coe_one, mul_one]
      nlinarith [Real.pi_gt_three]
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) := Real.sqrt_le_sqrt h3
  refine le_trans (mul_le_mul (inv_le_one_of_one_le₀ h1) ?_ (Real.exp_pos _).le zero_le_one)
    (le_of_eq (one_mul (1 : ℝ)))
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) h2.le

lemma G_le_volume (s : Set ℝ) : gaussianReal 0 1 s ≤ volume s := by
  rw [gaussianReal_apply 0 (one_ne_zero : (1 : NNReal) ≠ 0) s]
  calc ∫⁻ x in s, gaussianPDF 0 1 x ≤ ∫⁻ _ in s, (1 : ENNReal) :=
        lintegral_mono (fun x => pdf_le_one x)
    _ = volume s := setLIntegral_one s

lemma G_singleton (a : ℝ) : (gaussianReal 0 1).real {a} = 0 := by
  have h := G_le_volume {a}
  rw [Real.volume_singleton, nonpos_iff_eq_zero] at h
  rw [measureReal_def, h, ENNReal.toReal_zero]

lemma G_Ico_le (p q : ℝ) (h : p ≤ q) : (gaussianReal 0 1).real (Ico p q) ≤ q - p := by
  have h1 := G_le_volume (Ico p q)
  rw [Real.volume_Ico] at h1
  rw [measureReal_def]
  calc (gaussianReal 0 1 (Ico p q)).toReal ≤ (ENNReal.ofReal (q - p)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = q - p := ENNReal.toReal_ofReal (by linarith)

lemma G_Ioo_pos {p q : ℝ} (h : p < q) : 0 < (gaussianReal 0 1).real (Ioo p q) := by
  rw [measureReal_def]
  apply ENNReal.toReal_pos
  · intro h0
    have h1 := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : NNReal) ≠ 0) h0
    rw [Real.volume_Ioo] at h1
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' h1
  · exact measure_ne_top _ _

lemma tail_split {p q : ℝ} (h : p ≤ q) :
    tail p = (gaussianReal 0 1).real (Ico p q) + tail q := by
  unfold tail
  rw [← Ico_union_Ici_eq_Ici h]
  exact measureReal_union (Set.disjoint_left.mpr fun x hx hx' => (not_le.mpr hx.2) hx')
    measurableSet_Ici

lemma tail_strictAnti : StrictAnti tail := by
  intro p q h
  rw [tail_split h.le]
  have h1 : (gaussianReal 0 1).real (Ioo p q) ≤ (gaussianReal 0 1).real (Ico p q) :=
    measureReal_mono Ioo_subset_Ico_self
  linarith [G_Ioo_pos h]

lemma tail_pos (q : ℝ) : 0 < tail q := by
  have h0 : 0 ≤ tail (q + 1) := by
    unfold tail
    exact measureReal_nonneg
  exact lt_of_le_of_lt h0 (tail_strictAnti (lt_add_one q))

lemma tail_lip (p q : ℝ) : dist (tail p) (tail q) ≤ dist p q := by
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total p q with h | h
  · have e := tail_split h
    have h1 := G_Ico_le p q h
    have h2 : 0 ≤ (gaussianReal 0 1).real (Ico p q) := measureReal_nonneg
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ tail p - tail q),
      abs_of_nonpos (by linarith : p - q ≤ 0)]
    linarith
  · have e := tail_split h
    have h1 := G_Ico_le q p h
    have h2 : 0 ≤ (gaussianReal 0 1).real (Ico q p) := measureReal_nonneg
    rw [abs_of_nonpos (by linarith : tail p - tail q ≤ 0),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ p - q)]
    linarith

lemma tail_cont : Continuous tail :=
  (LipschitzWith.of_dist_le_mul (f := tail) (K := 1) fun p q => by
    rw [NNReal.coe_one, one_mul]
    exact tail_lip p q).continuous

lemma tail_eq (q : ℝ) : tail q = 1 - (gaussianReal 0 1).real (Iio q) := by
  unfold tail
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]

lemma tail_half : tail 0 = 1 / 2 := by
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsymm : (gaussianReal 0 1).real (Iic 0) = tail 0 := by
    unfold tail
    conv_lhs => rw [← hm]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1
    ext y
    simp
  have hIio : (gaussianReal 0 1).real (Iic 0) = (gaussianReal 0 1).real (Iio 0) := by
    apply le_antisymm
    · rw [← Iio_union_right]
      calc (gaussianReal 0 1).real (Iio 0 ∪ {0})
          ≤ (gaussianReal 0 1).real (Iio 0) + (gaussianReal 0 1).real {0} :=
            measureReal_union_le _ _
        _ = (gaussianReal 0 1).real (Iio 0) := by rw [G_singleton, add_zero]
    · exact measureReal_mono Iio_subset_Iic_self
  have := tail_eq 0
  linarith

lemma exists_tail_gt {ε : ℝ} (h : ε < 1) : ∃ a, ε < tail a := by
  have h0 : ∀ᶠ x in atBot, cdf (gaussianReal 0 1) x < 1 - ε :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds (by linarith))
  obtain ⟨a, ha⟩ := h0.exists
  refine ⟨a, ?_⟩
  rw [cdf_eq_real] at ha
  have h1 : (gaussianReal 0 1).real (Iio a) ≤ (gaussianReal 0 1).real (Iic a) :=
    measureReal_mono Iio_subset_Iic_self
  rw [tail_eq]
  linarith

lemma exists_tail_lt {ε : ℝ} (h : 0 < ε) : ∃ b, tail b < ε := by
  have h0 : ∀ᶠ x in atTop, 1 - ε < cdf (gaussianReal 0 1) x :=
    (tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds (by linarith))
  obtain ⟨a, ha⟩ := h0.exists
  refine ⟨a + 1, ?_⟩
  rw [cdf_eq_real] at ha
  have h1 : (gaussianReal 0 1).real (Iic a) ≤ (gaussianReal 0 1).real (Iio (a + 1)) :=
    measureReal_mono fun y hy => by
      simp only [mem_Iic, mem_Iio] at hy ⊢
      linarith
  rw [tail_eq]
  linarith

lemma part1 : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃! q : ℝ, tail q = ε := by
  intro ε h0 h1
  obtain ⟨a, ha⟩ := exists_tail_gt h1
  obtain ⟨b, hb⟩ := exists_tail_lt h0
  have hab : a ≤ b := by
    rcases le_or_gt a b with h | h
    · exact h
    · exact (lt_irrefl _ ((tail_strictAnti h).trans (hb.trans ha))).elim
  obtain ⟨q, -, hq⟩ := intermediate_value_Icc' hab tail_cont.continuousOn ⟨hb.le, ha.le⟩
  exact ⟨q, hq, fun r hr => tail_strictAnti.injective (hr.trans hq.symm)⟩

/-! ### The law of `⟪ξ, x⟫` under `multivariateGaussian m S` -/

lemma root_symm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪root S u, v⟫ = ⟪u, root S v⟫ := by
  have hsa : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) :=
    (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  exact hsa.isSymmetric u v

lemma key {n : ℕ} (m x : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) :
    (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real {η | b - ⟪m, x⟫ ≤ ⟪η, root S x⟫} := by
  have hf : Measurable (fun η : EuclideanSpace ℝ (Fin n) =>
      m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) η) :=
    (continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous).measurable
  have hs : MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | b ≤ ⟪ξ, x⟫} :=
    measurableSet_le measurable_const (continuous_id.inner continuous_const).measurable
  rw [multivariateGaussian, map_measureReal_apply hf hs]
  congr 1
  ext η
  simp only [Set.mem_preimage, Set.mem_setOf_eq, inner_add_left]
  change b ≤ ⟪m, x⟫ + ⟪root S η, x⟫ ↔ b - ⟪m, x⟫ ≤ ⟪η, root S x⟫
  rw [root_symm S η x]
  constructor <;> intro hh <;> linarith

lemma std_unit {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (a : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {η | a ≤ ⟪η, u⟫} = tail a := by
  have hL : (fun η : EuclideanSpace ℝ (Fin n) => ⟪η, u⟫) = ⇑(innerSL ℝ u) := by
    funext η
    rw [innerSL_apply_apply, real_inner_comm]
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map (innerSL ℝ u) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin n))) (innerSL ℝ u),
      integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hu]
    norm_num
  have hs : {η : EuclideanSpace ℝ (Fin n) | a ≤ ⟪η, u⟫} = ⇑(innerSL ℝ u) ⁻¹' Ici a := by
    rw [← hL]
    rfl
  unfold tail
  rw [hs, ← map_measureReal_apply (innerSL ℝ u).continuous.measurable measurableSet_Ici, hmap]

lemma prob_ne {n : ℕ} (m x : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (b : ℝ)
    (hx : root S x ≠ 0) :
    (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} = tail ((b - ⟪m, x⟫) / ‖root S x‖) := by
  rw [key]
  have hσ : 0 < ‖root S x‖ := norm_pos_iff.mpr hx
  have hu1 : ‖(‖root S x‖⁻¹ • root S x)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hσ.ne']
  rw [← std_unit _ hu1]
  congr 1
  ext η
  simp only [Set.mem_setOf_eq]
  rw [real_inner_smul_right]
  constructor
  · intro h
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hσ.le)
  · intro h
    rw [div_eq_inv_mul] at h
    have h' := mul_le_mul_of_nonneg_left h hσ.le
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul, one_mul] at h'

lemma prob_zero {n : ℕ} (m x : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (b : ℝ)
    (hx : root S x = 0) :
    (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} = if b ≤ ⟪m, x⟫ then 1 else 0 := by
  rw [key, hx]
  simp only [inner_zero_right, sub_nonpos]
  split_ifs with h
  · simp [h]
  · simp [h]

/-! ### The five parts -/

lemma part2 : ∀ (n : ℕ) (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ),
    S.PosSemidef → ∀ (b q : ℝ) (x : EuclideanSpace ℝ (Fin n)), root S x ≠ 0 →
      (x ∈ feasible m S b (tail q) ↔ q * ‖root S x‖ ≤ b - ⟪m, x⟫) := by
  intro n m S _ b q x hx
  have hσ : 0 < ‖root S x‖ := norm_pos_iff.mpr hx
  show (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} ≤ tail q ↔ _
  rw [prob_ne m x S b hx, sa_le tail_strictAnti, le_div_iff₀ hσ]

lemma part3 : ∀ (n : ℕ) (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ),
    S.PosSemidef → ∀ (b ε : ℝ) (x : EuclideanSpace ℝ (Fin n)), 0 ≤ ε → ε < 1 → root S x = 0 →
      (x ∈ feasible m S b ε ↔ ⟪m, x⟫ < b) := by
  intro n m S _ b ε x h0 h1 hx
  show (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} ≤ ε ↔ _
  rw [prob_zero m x S b hx]
  split_ifs with h
  · constructor
    · intro h'
      linarith
    · intro h'
      linarith
  · constructor
    · intro _
      exact not_le.mp h
    · intro _
      exact h0

lemma part4 : ∀ ε : ℝ, ε < 1 →
    ((∀ (n : ℕ) (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ), S.PosSemidef →
      ∀ b : ℝ, Convex ℝ (feasible m S b ε)) ↔ ε < 1 / 2) := by
  intro ε hε1
  constructor
  · intro hconv
    by_contra hlt
    have hhalf : 1 / 2 ≤ ε := not_lt.mp hlt
    have hR : root (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
      unfold root
      rw [CFC.sqrt_one, map_one]
    have hmem : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ = 1 →
        y ∈ feasible (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ε := by
      intro y hy
      have hy0 : root (1 : Matrix (Fin 1) (Fin 1) ℝ) y ≠ 0 := by
        rw [hR, ContinuousLinearMap.one_apply]
        intro h
        rw [h, norm_zero] at hy
        exact zero_ne_one hy
      show (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (1 : Matrix (Fin 1) (Fin 1) ℝ)).real {ξ | (0 : ℝ) ≤ ⟪ξ, y⟫} ≤ ε
      rw [prob_ne 0 y 1 0 hy0, inner_zero_left, sub_zero, zero_div, tail_half]
      exact hhalf
    have he1 : ‖(EuclideanSpace.basisFun (Fin 1) ℝ) 0‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0
    have h1 := hmem _ he1
    have h2 := hmem (-(EuclideanSpace.basisFun (Fin 1) ℝ) 0) (by rw [norm_neg, he1])
    have h3 := hconv 1 0 1 Matrix.PosSemidef.one 0 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [smul_neg, add_neg_cancel] at h3
    have h4 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
          {ξ | (0 : ℝ) ≤ ⟪ξ, (0 : EuclideanSpace ℝ (Fin 1))⟫} ≤ ε := h3
    simp only [inner_zero_right, le_refl, Set.setOf_true, probReal_univ] at h4
    linarith
  · intro hε n m S hS b
    intro x hx y hy a c ha hc hac
    rcases le_or_gt ε 0 with hε0 | hε0
    · have deg : ∀ w, w ∈ feasible m S b ε → root S w = 0 ∧ ⟪m, w⟫ < b ∧ 0 ≤ ε := by
        intro w hw
        have hw' : (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, w⟫} ≤ ε := hw
        by_cases hRw : root S w = 0
        · rw [prob_zero m w S b hRw] at hw'
          split_ifs at hw' with h
          · linarith
          · exact ⟨hRw, not_le.mp h, hw'⟩
        · rw [prob_ne m w S b hRw] at hw'
          have := tail_pos ((b - ⟪m, w⟫) / ‖root S w‖)
          linarith
      obtain ⟨hx1, hx2, hx3⟩ := deg x hx
      obtain ⟨hy1, hy2, -⟩ := deg y hy
      have hz : root S (a • x + c • y) = 0 := by
        rw [map_add, map_smul, map_smul, hx1, hy1, smul_zero, smul_zero, add_zero]
      have hz2 : ⟪m, a • x + c • y⟫ < b := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact convex_lt ha hc hac hx2 hy2
      show (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, a • x + c • y⟫} ≤ ε
      rw [prob_zero m _ S b hz, if_neg (not_le.mpr hz2)]
      exact hx3
    · obtain ⟨q, hq, -⟩ := part1 ε hε0 (by linarith)
      have hq0 : 0 < q := by
        have h' : tail q < tail 0 := by
          rw [hq, tail_half]
          exact hε
        exact (sa_lt tail_strictAnti).mp h'
      have char : ∀ w, w ∈ feasible m S b ε ↔
          (q * ‖root S w‖ ≤ b - ⟪m, w⟫ ∧ (root S w = 0 → ⟪m, w⟫ < b)) := by
        intro w
        by_cases hRw : root S w = 0
        · rw [part3 n m S hS b ε w hε0.le (by linarith) hRw, hRw, norm_zero, mul_zero, sub_nonneg]
          constructor
          · intro h
            exact ⟨h.le, fun _ => h⟩
          · intro h
            exact h.2 rfl
        · rw [← hq, part2 n m S hS b q w hRw]
          constructor
          · intro h
            exact ⟨h, fun h' => absurd h' hRw⟩
          · intro h
            exact h.1
      rw [char] at hx hy ⊢
      have hcz : ⟪m, a • x + c • y⟫ = a * ⟪m, x⟫ + c * ⟪m, y⟫ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hZ : ‖root S (a • x + c • y)‖ ≤ a * ‖root S x‖ + c * ‖root S y‖ := by
        rw [map_add, map_smul, map_smul]
        calc ‖a • root S x + c • root S y‖ ≤ ‖a • root S x‖ + ‖c • root S y‖ := norm_add_le _ _
          _ = a * ‖root S x‖ + c * ‖root S y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
      have hbx : 0 ≤ b - ⟪m, x⟫ := le_trans (mul_nonneg hq0.le (norm_nonneg _)) hx.1
      have hby : 0 ≤ b - ⟪m, y⟫ := le_trans (mul_nonneg hq0.le (norm_nonneg _)) hy.1
      have hlt : ⟪m, a • x + c • y⟫ < b := by
        rw [hcz]
        by_contra hge
        have hge' : b ≤ a * ⟪m, x⟫ + c * ⟪m, y⟫ := not_lt.mp hge
        rcases ha.eq_or_lt with ha0 | ha0
        · have hc0 : 0 < c := by linarith
          obtain ⟨hY0, hb'⟩ := aux hc0 ha hq0 (norm_nonneg _) hy.1 hbx (by linarith)
            (by linarith)
          have := hy.2 (norm_eq_zero.mp hY0)
          linarith
        · obtain ⟨hX0, hb'⟩ := aux ha0 hc hq0 (norm_nonneg _) hx.1 hby hge' hac
          have := hx.2 (norm_eq_zero.mp hX0)
          linarith
      refine ⟨?_, fun _ => hlt⟩
      rw [hcz]
      calc q * ‖root S (a • x + c • y)‖ ≤ q * (a * ‖root S x‖ + c * ‖root S y‖) :=
            mul_le_mul_of_nonneg_left hZ hq0.le
        _ = a * (q * ‖root S x‖) + c * (q * ‖root S y‖) := by ring
        _ ≤ a * (b - ⟪m, x⟫) + c * (b - ⟪m, y⟫) :=
            add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hc)
        _ = b - (a * ⟪m, x⟫ + c * ⟪m, y⟫) := by linear_combination b * hac

lemma part5 : ∀ (n : ℕ) (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (b ε t : ℝ) (x : EuclideanSpace ℝ (Fin n)), 0 < t →
      Integrable (fun ξ => Real.exp (t * (⟪ξ, x⟫ - b))) P →
        ∫ ξ, Real.exp (t * (⟪ξ, x⟫ - b)) ∂P ≤ ε → P.real {ξ | b ≤ ⟪ξ, x⟫} ≤ ε := by
  intro n P _ b ε t x ht hint hle
  have hset : {ξ : EuclideanSpace ℝ (Fin n) | (1 : ℝ) ≤ Real.exp (t * (⟪ξ, x⟫ - b))} =
      {ξ | b ≤ ⟪ξ, x⟫} := by
    ext ξ
    simp only [Set.mem_setOf_eq, Real.one_le_exp_iff]
    constructor
    · intro h
      by_contra hneg
      have h' : ⟪ξ, x⟫ - b < 0 := by
        have := not_le.mp hneg
        linarith
      have := mul_neg_of_pos_of_neg ht h'
      linarith
    · intro h
      exact mul_nonneg ht.le (by linarith)
  calc P.real {ξ | b ≤ ⟪ξ, x⟫}
      = 1 * P.real {ξ : EuclideanSpace ℝ (Fin n) | (1 : ℝ) ≤ Real.exp (t * (⟪ξ, x⟫ - b))} := by
        rw [hset, one_mul]
    _ ≤ ∫ ξ, Real.exp (t * (⟪ξ, x⟫ - b)) ∂P :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ξ => le_of_lt (Real.exp_pos _)) hint 1
    _ ≤ ε := hle

end OMA.mo272953_proof

theorem OMA.solution : type_of% @OMA.S_mo_272953.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.mo272953_proof.part1
  · exact OMA.mo272953_proof.part2
  · exact OMA.mo272953_proof.part3
  · exact OMA.mo272953_proof.part4
  · exact OMA.mo272953_proof.part5
