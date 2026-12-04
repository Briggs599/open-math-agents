import OMAStatements.S_arxiv_2412_16883

namespace OMA.Aux2412

open MeasureTheory Filter OMA.S_arxiv_2412_16883
open scoped Topology

lemma phi_lip : LipschitzWith 1 (fun t : ℝ => Real.exp (-t^2/2)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t^2/2))
      (Real.exp (-t^2/2) * (-t)) t := by
    intro t
    refine HasDerivAt.congr_deriv (((hasDerivAt_pow 2 t).neg.div_const 2).exp) ?_
    simp only [Pi.neg_apply]
    norm_num
    try ring
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
  simp only [NNReal.coe_one]
  have h1 : |t| ≤ Real.exp (t^2/2) := by
    have := Real.add_one_le_exp (t^2/2)
    have h2 : |t| ≤ t^2/2 + 1 := by
      have : t^2 = |t|^2 := (sq_abs t).symm
      nlinarith [sq_nonneg (|t| - 1)]
    linarith
  have he : Real.exp (-t^2/2) * Real.exp (t^2/2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
  calc Real.exp (-t^2/2) * |t| ≤ Real.exp (-t^2/2) * Real.exp (t^2/2) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 1 := he

lemma like_lip {d : ℕ} (y g h : EuclideanSpace ℝ (Fin d)) :
    |Real.exp (-(‖y - g‖^2)/2) - Real.exp (-(‖y - h‖^2)/2)| ≤ ‖g - h‖ := by
  have := phi_lip.dist_le_mul (‖y - g‖) (‖y - h‖)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at this
  refine this.trans ?_
  calc _ ≤ ‖(y - g) - (y - h)‖ := abs_norm_sub_norm_le (y - g) (y - h)
    _ = ‖g - h‖ := by rw [sub_sub_sub_cancel_left, norm_sub_rev]

lemma sqrt_sub_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b)^2 ≤ |a - b| := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have s1 := Real.sqrt_nonneg a
  have s2 := Real.sqrt_nonneg b
  rcases le_total a b with h | h
  · have := Real.sqrt_le_sqrt h
    rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 this) s1]
  · have := Real.sqrt_le_sqrt h
    rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 this) s2]

lemma like_meas {X : Type} [MeasurableSpace X] {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (K : X → EuclideanSpace ℝ (Fin d)) (hK : Measurable K) : Measurable (likelihood y K) := by
  have hc : Continuous (fun v : EuclideanSpace ℝ (Fin d) => Real.exp (-(‖y - v‖^2)/2)) := by
    fun_prop
  exact hc.measurable.comp hK

lemma like_pos {X : Type} {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (K : X → EuclideanSpace ℝ (Fin d)) (w : X) : 0 < likelihood y K w := Real.exp_pos _

lemma like_le {X : Type} {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (K : X → EuclideanSpace ℝ (Fin d)) (w : X) : likelihood y K w ≤ 1 := by
  unfold likelihood
  rw [Real.exp_le_one_iff]
  have := sq_nonneg ‖y - K w‖
  linarith

lemma like_int {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d))
    (K : X → EuclideanSpace ℝ (Fin d)) (hK : Measurable K) : Integrable (likelihood y K) μ := by
  refine (integrable_const (1:ℝ)).mono' (like_meas y K hK).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (like_pos y K w)]
  exact like_le y K w

lemma ev_pos {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d))
    (K : X → EuclideanSpace ℝ (Fin d)) (hK : Measurable K) : 0 < evidence μ y K := by
  unfold evidence
  exact integral_exp_pos (like_int μ y K hK)

lemma key {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (G H : X → EuclideanSpace ℝ (Fin d))
    (hG : Measurable G) (hH : Measurable H) (ε : ℝ) (hε : 0 < ε)
    (hb : eLpNorm (H - G) 2 μ ≤ ENNReal.ofReal ε) (hsmall : 2 * ε ≤ evidence μ y G) :
    ∫ w, (Real.sqrt (likelihood y G w / evidence μ y G) -
          Real.sqrt (likelihood y H w / evidence μ y H)) ^ 2 ∂μ
      ≤ (2 / evidence μ y G + 2 / (evidence μ y G)^2) * ε := by
  set ZG := evidence μ y G with hZGdef
  set ZH := evidence μ y H with hZHdef
  have hZG : 0 < ZG := ev_pos μ y G hG
  have hZH : 0 < ZH := ev_pos μ y H hH
  have hm : AEStronglyMeasurable (H - G) μ := (hH.sub hG).aestronglyMeasurable
  have h1 : eLpNorm (H - G) 1 μ ≤ ENNReal.ofReal ε :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hm).trans hb
  have hmem : MemLp (H - G) 1 μ := ⟨hm, h1.trans_lt ENNReal.ofReal_lt_top⟩
  have hint : Integrable (H - G) μ := memLp_one_iff_integrable.mp hmem
  have hnint : Integrable (fun w => ‖(H - G) w‖) μ := hint.norm
  have hnorm : ∫ w, ‖(H - G) w‖ ∂μ ≤ ε := by
    rw [integral_norm_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_enorm]
    exact ENNReal.toReal_le_of_le_ofReal hε.le h1
  have hLG := like_int μ y G hG
  have hLH := like_int μ y H hH
  have hdint : Integrable (fun w => |likelihood y H w - likelihood y G w|) μ := (hLH.sub hLG).abs
  have hδ : ∫ w, |likelihood y H w - likelihood y G w| ∂μ ≤ ε := by
    refine le_trans (integral_mono hdint hnint fun w => ?_) hnorm
    exact like_lip y (H w) (G w)
  have hZdiff : |ZG - ZH| ≤ ε := by
    have : ZG - ZH = ∫ w, (likelihood y G w - likelihood y H w) ∂μ := by
      rw [integral_sub hLG hLH]; rfl
    rw [this]
    refine le_trans abs_integral_le_integral_abs (le_trans (le_of_eq ?_) hδ)
    congr 1; ext w; exact abs_sub_comm _ _
  have hZH2 : ZG / 2 ≤ ZH := by
    have := (abs_le.mp hZdiff).2
    linarith
  have hpt : ∀ w, (Real.sqrt (likelihood y G w / ZG) - Real.sqrt (likelihood y H w / ZH)) ^ 2
      ≤ |likelihood y H w - likelihood y G w| / ZH + |ZG - ZH| / (ZG * ZH) := by
    intro w
    have p1 := like_pos y G w
    have p2 := like_pos y H w
    have l1 := like_le y G w
    refine (sqrt_sub_sq _ _ (div_pos p1 hZG).le (div_pos p2 hZH).le).trans ?_
    have eq : likelihood y G w / ZG - likelihood y H w / ZH =
        (likelihood y G w - likelihood y H w) / ZH +
          likelihood y G w * (ZH - ZG) / (ZG * ZH) := by
      field_simp; ring
    rw [eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hZH, abs_sub_comm]
    · rw [abs_div, abs_mul, abs_of_pos p1, abs_of_pos (mul_pos hZG hZH), abs_sub_comm ZH ZG]
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) l1
  have hrint : Integrable (fun w => |likelihood y H w - likelihood y G w| / ZH
      + |ZG - ZH| / (ZG * ZH)) μ := (hdint.div_const ZH).add (integrable_const _)
  calc _ ≤ ∫ w, (|likelihood y H w - likelihood y G w| / ZH + |ZG - ZH| / (ZG * ZH)) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) hrint (ae_of_all _ hpt)
    _ = (∫ w, |likelihood y H w - likelihood y G w| ∂μ) / ZH + |ZG - ZH| / (ZG * ZH) := by
        rw [integral_add (hdint.div_const ZH) (integrable_const _), integral_div]
        simp
    _ ≤ ε / ZH + ε / (ZG * ZH) := by gcongr
    _ ≤ ε / (ZG / 2) + ε / (ZG * (ZG / 2)) := by gcongr
    _ = (2 / ZG + 2 / ZG ^ 2) * ε := by field_simp

end OMA.Aux2412

open MeasureTheory Filter OMA.S_arxiv_2412_16883 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16883.main := by
  intro X _ μ _ d y G Gε hG hGε hb
  have hZ : 0 < evidence μ y G := OMA.Aux2412.ev_pos μ y G hG
  set K := 2 / evidence μ y G + 2 / (evidence μ y G)^2 with hK
  have hKt : Tendsto (fun ε : ℝ => K * ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => K * ε) (𝓝 0) (𝓝 (K * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hI : Tendsto (fun ε => ∫ w, (Real.sqrt (likelihood y G w / evidence μ y G) -
          Real.sqrt (likelihood y (Gε ε) w / evidence μ y (Gε ε))) ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' _ _ hKt
    · filter_upwards with ε
      exact integral_nonneg (fun w => sq_nonneg _)
    · have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < evidence μ y G / 2 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hZ))
      filter_upwards [self_mem_nhdsWithin, hev] with ε h1 h2
      exact OMA.Aux2412.key μ y G (Gε ε) hG (hGε ε) ε h1 (hb ε h1) (by linarith)
  have := (hI.div_const 2).sqrt
  rw [zero_div, Real.sqrt_zero] at this
  exact this
