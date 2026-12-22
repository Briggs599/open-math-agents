import OMAStatements.S_arxiv_2305_07823

namespace Quad2305
open OMA.S_arxiv_2305_07823

theorem quad (c e : ℝ) (he : 0 ≤ c ^ 2 + 4 * e) (x : ℝ) :
    x ^ 2 - c * x - e = 0 ↔ x = lowerRoot c e ∨ x = upperRoot c e := by
  have hs := Real.sq_sqrt he
  have key : x ^ 2 - c * x - e = (x - lowerRoot c e) * (x - upperRoot c e) := by
    unfold lowerRoot upperRoot
    linear_combination (1 / 4 : ℝ) * hs
  rw [key, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end Quad2305

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_07823.main := by
  intro c r ε hc hr hε
  have hc2 := sq_nonneg c
  have h1 : 0 ≤ c ^ 2 + 4 * (r - 1) := by linarith
  have h2 : 0 ≤ c ^ 2 + 4 * ε := by linarith
  have hsq : Real.sqrt (c ^ 2) = c := Real.sqrt_sq hc.le
  have hlt : c < Real.sqrt (c ^ 2 + 4 * (r - 1)) := by
    have := Real.sqrt_lt_sqrt hc2 (show c ^ 2 < c ^ 2 + 4 * (r - 1) by linarith)
    rwa [hsq] at this
  have hle : c ≤ Real.sqrt (c ^ 2 + 4 * ε) := by
    have := Real.sqrt_le_sqrt (show c ^ 2 ≤ c ^ 2 + 4 * ε by linarith)
    rwa [hsq] at this
  have hn1 := Real.sqrt_nonneg (c ^ 2 + 4 * (r - 1))
  have hn2 := Real.sqrt_nonneg (c ^ 2 + 4 * ε)
  refine ⟨Quad2305.quad c (r - 1) h1, Quad2305.quad c ε h2, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_arxiv_2305_07823.lowerRoot
    linarith
  · unfold OMA.S_arxiv_2305_07823.upperRoot
    linarith
  · unfold OMA.S_arxiv_2305_07823.lowerRoot
    linarith
  · unfold OMA.S_arxiv_2305_07823.upperRoot
    linarith
