import OMAStatements.S_arxiv_2502_02989

open Filter Set MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ hd1 hd hz hM h
  have hp0 : 0 < (n:ℝ) - d := by linarith
  have hmap : Tendsto (fun r : ℝ => z * r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun r : ℝ => z * r) (𝓝 0) (𝓝 (z * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hz hr
  have h2 := h.comp hmap
  have h3 := (h2.const_mul (z ^ ((n:ℝ) - d))).sub (h.const_mul (z ^ ((n:ℝ) - d)))
  rw [sub_self] at h3
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0:ℝ) < r := hr
    have hrp : 0 < r ^ ((n:ℝ) - d) := Real.rpow_pos_of_pos hr' _
    have hzp : 0 < z ^ ((n:ℝ) - d) := Real.rpow_pos_of_pos hz _
    simp only [Function.comp_apply]
    rw [Real.mul_rpow hz.le hr'.le]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with r hr h0
    exact absurd h0 (Real.rpow_pos_of_pos hr _).ne'
