import OMAStatements.S_arxiv_1911_13095

namespace OMA.S_arxiv_1911_13095

open Set MeasureTheory ProbabilityTheory Filter

theorem d294_sup1 (z : ℝ) :
    sSup ((fun s : ℝ => |(if 1 ≤ min s 1 then (1 : ℝ) else 0) - (if 1 ≤ s then z else 0)|) ''
      Icc (0 : ℝ) 2) = |1 - z| := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨1, ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩
  rintro y ⟨s, ⟨hs0, hs2⟩, rfl⟩
  by_cases h : (1 : ℝ) ≤ s
  · have hm : (1 : ℝ) ≤ min s 1 := by rw [min_eq_right h]
    show |(if 1 ≤ min s 1 then (1 : ℝ) else 0) - (if 1 ≤ s then z else 0)| ≤ |1 - z|
    rw [if_pos hm, if_pos h]
  · have hm : ¬ (1 : ℝ) ≤ min s 1 := fun hh => h (le_trans hh (min_le_left _ _))
    show |(if 1 ≤ min s 1 then (1 : ℝ) else 0) - (if 1 ≤ s then z else 0)| ≤ |1 - z|
    rw [if_neg hm, if_neg h, sub_zero, abs_zero]
    exact abs_nonneg _

theorem d294_sup2 (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) (z : ℝ) :
    sSup ((fun s : ℝ => |(if 1 ≤ min s (1 + δ) then (1 : ℝ) else 0) -
      (if 1 + δ ≤ s then z else 0)|) '' Icc (0 : ℝ) 2) = max 1 |1 - z| := by
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · rcases le_total |1 - z| 1 with h | h
    · rw [max_eq_left h]
      refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
      have e1 : (1 : ℝ) ≤ min 1 (1 + δ) := le_min le_rfl (by linarith)
      have e2 : ¬ (1 + δ ≤ (1 : ℝ)) := by linarith
      show |(if 1 ≤ min 1 (1 + δ) then (1 : ℝ) else 0) - (if 1 + δ ≤ 1 then z else 0)| = 1
      rw [if_pos e1, if_neg e2, sub_zero, abs_one]
    · rw [max_eq_right h]
      refine ⟨1 + δ, ⟨by linarith, by linarith⟩, ?_⟩
      have e1 : (1 : ℝ) ≤ min (1 + δ) (1 + δ) := by rw [min_self]; linarith
      show |(if 1 ≤ min (1 + δ) (1 + δ) then (1 : ℝ) else 0) - (if 1 + δ ≤ 1 + δ then z else 0)| =
        |1 - z|
      rw [if_pos e1, if_pos le_rfl]
  · rintro y ⟨s, ⟨hs0, hs2⟩, rfl⟩
    show |(if 1 ≤ min s (1 + δ) then (1 : ℝ) else 0) - (if 1 + δ ≤ s then z else 0)| ≤
      max 1 |1 - z|
    by_cases ha : 1 + δ ≤ s
    · have hm : (1 : ℝ) ≤ min s (1 + δ) := le_min (by linarith) (by linarith)
      rw [if_pos hm, if_pos ha]
      exact le_max_right _ _
    · by_cases hb : (1 : ℝ) ≤ s
      · have hm : (1 : ℝ) ≤ min s (1 + δ) := le_min hb (by linarith)
        rw [if_pos hm, if_neg ha, sub_zero, abs_one]
        exact le_max_left _ _
      · have hm : ¬ (1 : ℝ) ≤ min s (1 + δ) := fun hh => hb (le_trans hh (min_le_left _ _))
        rw [if_neg hm, if_neg ha, sub_zero, abs_zero]
        exact le_trans zero_le_one (le_max_left _ _)

theorem d294_abs_int : Integrable (fun z : ℝ => |1 - z|) (gaussianReal 0 1) := by
  have hid : Integrable id (gaussianReal 0 1) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 (by simp))
  have := ((integrable_const (1 : ℝ)).sub hid).abs
  exact this

theorem d294_max_int : Integrable (fun z : ℝ => max 1 |1 - z|) (gaussianReal 0 1) := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add d294_abs_int)
    (continuous_const.max ((continuous_const.sub continuous_id).abs)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
  show max 1 |1 - z| ≤ 1 + |1 - z|
  exact max_le (by linarith [abs_nonneg (1 - z)]) (by linarith)

theorem d294_diff (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
    smoothedGauge (1 + δ) - smoothedGauge 1 =
      ∫ z in Ioo (0 : ℝ) 2, 1 - |1 - z| ∂gaussianReal 0 1 := by
  have hpt : (fun z : ℝ => max 1 |1 - z| - |1 - z|) =
      (Ioo (0 : ℝ) 2).indicator (fun z => 1 - |1 - z|) := by
    funext z
    by_cases hz : z ∈ Ioo (0 : ℝ) 2
    · rw [Set.indicator_of_mem hz]
      have hlt : |1 - z| < 1 := by
        rw [abs_sub_lt_iff]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [max_eq_left hlt.le]
    · rw [Set.indicator_of_notMem hz]
      have hge : 1 ≤ |1 - z| := by
        rcases le_or_gt z 0 with h | h
        · exact le_trans (by linarith) (le_abs_self (1 - z))
        · have h2 : 2 ≤ z := by
            by_contra hc
            exact hz ⟨h, by linarith⟩
          exact le_trans (by linarith) (neg_le_abs (1 - z))
      rw [max_eq_right hge, sub_self]
  unfold smoothedGauge
  simp only [d294_sup1, d294_sup2 δ h0 h1]
  calc (∫ z, max 1 |1 - z| ∂gaussianReal 0 1) - ∫ z, |z| ∂gaussianReal 0 1 -
        ((∫ z, |1 - z| ∂gaussianReal 0 1) - ∫ z, |z| ∂gaussianReal 0 1)
      = (∫ z, max 1 |1 - z| ∂gaussianReal 0 1) - ∫ z, |1 - z| ∂gaussianReal 0 1 := by ring
    _ = ∫ z, (max 1 |1 - z| - |1 - z|) ∂gaussianReal 0 1 :=
        (integral_sub d294_max_int d294_abs_int).symm
    _ = ∫ z, (Ioo (0 : ℝ) 2).indicator (fun z => 1 - |1 - z|) z ∂gaussianReal 0 1 := by
        rw [← hpt]
    _ = ∫ z in Ioo (0 : ℝ) 2, 1 - |1 - z| ∂gaussianReal 0 1 := integral_indicator measurableSet_Ioo

theorem d294_pos : 0 < ∫ z in Ioo (0 : ℝ) 2, 1 - |1 - z| ∂gaussianReal 0 1 := by
  have hint : IntegrableOn (fun z : ℝ => 1 - |1 - z|) (Ioo (0 : ℝ) 2) (gaussianReal 0 1) :=
    ((integrable_const (1 : ℝ)).sub d294_abs_int).integrableOn
  have hlt : ∀ z ∈ Ioo (0 : ℝ) 2, |1 - z| < 1 := by
    intro z hz
    rw [abs_sub_lt_iff]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hnn : 0 ≤ᵐ[(gaussianReal 0 1).restrict (Ioo (0 : ℝ) 2)] fun z : ℝ => 1 - |1 - z| := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun z hz => by
      have := hlt z hz
      show (0 : ℝ) ≤ 1 - |1 - z|
      linarith
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Function.support (fun z : ℝ => 1 - |1 - z|) ∩ Ioo (0 : ℝ) 2 = Ioo (0 : ℝ) 2 := by
    apply Set.inter_eq_right.2
    intro z hz
    have := hlt z hz
    rw [Function.mem_support]
    linarith
  rw [hsub, pos_iff_ne_zero]
  intro h0
  have h := gaussianReal_absolutelyContinuous' 0 (one_ne_zero) h0
  simp at h

theorem d294_main : ¬ ContinuousAt smoothedGauge 1 ∧
    ∃ ε : ℝ, 0 < ε ∧
      ε = (∫ z in Ioo (0 : ℝ) 2, 1 - |1 - z| ∂gaussianReal 0 1) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → smoothedGauge (1 + δ) - smoothedGauge 1 = ε := by
  refine ⟨?_, _, d294_pos, rfl, d294_diff⟩
  intro hc
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 hc _ d294_pos
  have hδ0 : 0 < min (η / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hδ1 : min (η / 2) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδη : min (η / 2) (1 / 2) < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd : dist (1 + min (η / 2) (1 / 2)) 1 < η := by
    rw [Real.dist_eq, show 1 + min (η / 2) (1 / 2) - 1 = min (η / 2) (1 / 2) by ring,
      abs_of_pos hδ0]
    exact hδη
  have := hη' hd
  rw [Real.dist_eq, d294_diff _ hδ0 hδ1, abs_of_pos d294_pos] at this
  exact lt_irrefl _ this

end OMA.S_arxiv_1911_13095

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_13095.main := OMA.S_arxiv_1911_13095.d294_main
