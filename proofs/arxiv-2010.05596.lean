import OMAStatements.S_arxiv_2010_05596

namespace SC2010
open OMA.S_arxiv_2010_05596

theorem par_left (m₁ M z : ℂ) (hz1 : z ^ 2 ≠ m₁ ^ 2) (hz2 : z ^ 2 ≠ M ^ 2) :
    parameter (parametrization m₁ M z) = z := by
  have a1 : z ^ 2 - M ^ 2 ≠ 0 := sub_ne_zero.2 hz2
  have a2 : z ^ 2 - m₁ ^ 2 ≠ 0 := sub_ne_zero.2 hz1
  simp only [parameter, parametrization]
  field_simp
  ring

theorem on_curve (m₁ M z : ℂ) (hsq : m₁ ^ 2 - M ^ 2 ≠ 0) (hz1 : z ^ 2 ≠ m₁ ^ 2)
    (hz2 : z ^ 2 ≠ M ^ 2) : parametrization m₁ M z ∈ spectralCurve m₁ M := by
  have a1 : z ^ 2 - M ^ 2 ≠ 0 := sub_ne_zero.2 hz2
  have a2 : z ^ 2 - m₁ ^ 2 ≠ 0 := sub_ne_zero.2 hz1
  have a3 : m₁ ^ 2 - z ^ 2 ≠ 0 := fun h => a2 (by linear_combination -h)
  have e1 : (m₁ ^ 2 - M ^ 2) / (z ^ 2 - M ^ 2) - 1 = (m₁ ^ 2 - z ^ 2) / (z ^ 2 - M ^ 2) := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · exact div_ne_zero hsq a1
  · intro h
    simp only [parametrization] at h
    rw [div_eq_one_iff_eq a1] at h
    exact hz1 (by linear_combination -h)
  · show (-(z * (z ^ 2 - M ^ 2)) / (z ^ 2 - m₁ ^ 2)) ^ 2 =
      (M ^ 2 * ((m₁ ^ 2 - M ^ 2) / (z ^ 2 - M ^ 2)) - (M ^ 2 - m₁ ^ 2)) /
        ((m₁ ^ 2 - M ^ 2) / (z ^ 2 - M ^ 2) * ((m₁ ^ 2 - M ^ 2) / (z ^ 2 - M ^ 2) - 1) ^ 2)
    rw [e1]
    field_simp
    ring

theorem par_right (m₁ M : ℂ) (hsq : m₁ ^ 2 - M ^ 2 ≠ 0) (p : ℂ × ℂ)
    (hp : p ∈ spectralCurve m₁ M) :
    parameter p ∈ parameterDomain m₁ M ∧ parametrization m₁ M (parameter p) = p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hx0, hx1, hy⟩ := hp
  simp only at hx0 hx1 hy
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hy' : y ^ 2 * (x * (x - 1) ^ 2) = M ^ 2 * x - (M ^ 2 - m₁ ^ 2) := by
    rw [hy]
    field_simp
  have R1 : x * (((x - 1) * y) ^ 2 - M ^ 2) = m₁ ^ 2 - M ^ 2 := by
    linear_combination hy'
  have R2 : x * (((x - 1) * y) ^ 2 - m₁ ^ 2) = (M ^ 2 - m₁ ^ 2) * (x - 1) := by
    linear_combination hy'
  have b1 : ((x - 1) * y) ^ 2 - M ^ 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at R1
    exact hsq R1.symm
  have b2 : ((x - 1) * y) ^ 2 - m₁ ^ 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at R2
    have : M ^ 2 - m₁ ^ 2 ≠ 0 := fun h' => hsq (by linear_combination -h')
    exact mul_ne_zero this hx1' R2.symm
  refine ⟨⟨sub_ne_zero.1 b2, sub_ne_zero.1 b1⟩, ?_⟩
  simp only [parameter, parametrization]
  refine Prod.ext ?_ ?_
  · show (m₁ ^ 2 - M ^ 2) / (((x - 1) * y) ^ 2 - M ^ 2) = x
    rw [div_eq_iff b1]
    linear_combination -R1
  · show -((x - 1) * y * (((x - 1) * y) ^ 2 - M ^ 2)) / (((x - 1) * y) ^ 2 - m₁ ^ 2) = y
    rw [div_eq_iff b2]
    apply mul_left_cancel₀ hx0
    linear_combination (-((x - 1) * y)) * R1 - y * R2

end SC2010

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_05596.main := by
  intro m₁ M hne
  have h3 : m₁ + M ≠ 0 := fun h => hne (by rw [h]; ring)
  have h4 : m₁ - M ≠ 0 := fun h => hne (by rw [h]; ring)
  have hsq : m₁ ^ 2 - M ^ 2 ≠ 0 := by
    have e : m₁ ^ 2 - M ^ 2 = (m₁ + M) * (m₁ - M) := by ring
    rw [e]
    exact mul_ne_zero h3 h4
  have hinv : InvOn OMA.S_arxiv_2010_05596.parameter (OMA.S_arxiv_2010_05596.parametrization m₁ M)
      (OMA.S_arxiv_2010_05596.parameterDomain m₁ M) (OMA.S_arxiv_2010_05596.spectralCurve m₁ M) :=
    ⟨fun z hz => SC2010.par_left m₁ M z hz.1 hz.2,
      fun p hp => (SC2010.par_right m₁ M hsq p hp).2⟩
  have hmaps : MapsTo (OMA.S_arxiv_2010_05596.parametrization m₁ M)
      (OMA.S_arxiv_2010_05596.parameterDomain m₁ M) (OMA.S_arxiv_2010_05596.spectralCurve m₁ M) :=
    fun z hz => SC2010.on_curve m₁ M z hsq hz.1 hz.2
  have hmaps2 : MapsTo OMA.S_arxiv_2010_05596.parameter
      (OMA.S_arxiv_2010_05596.spectralCurve m₁ M) (OMA.S_arxiv_2010_05596.parameterDomain m₁ M) :=
    fun p hp => (SC2010.par_right m₁ M hsq p hp).1
  refine ⟨hinv.bijOn hmaps hmaps2, hinv, ?_, ?_, ?_⟩
  · intro z hz
    have a1 : z ^ 2 - M ^ 2 ≠ 0 := sub_ne_zero.2 hz.2
    have a2 : z ^ 2 - m₁ ^ 2 ≠ 0 := sub_ne_zero.2 hz.1
    apply AnalyticAt.prod
    · exact analyticAt_const.div ((analyticAt_id.pow 2).sub analyticAt_const) a1
    · exact ((analyticAt_id.mul ((analyticAt_id.pow 2).sub analyticAt_const)).neg).div
        ((analyticAt_id.pow 2).sub analyticAt_const) a2
  · intro p _
    exact (analyticAt_fst.sub analyticAt_const).mul analyticAt_snd
  · intro z _
    simp only [OMA.S_arxiv_2010_05596.parametrization]
    refine Prod.ext ?_ ?_
    · simp only [neg_sq]
    · simp only [neg_sq]
      ring
