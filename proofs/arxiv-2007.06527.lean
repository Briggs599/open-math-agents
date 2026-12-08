import OMAStatements.S_arxiv_2007_06527
import Mathlib

namespace OMA.arxiv_2007_06527_proof

open OMA.S_arxiv_2007_06527

theorem main_proof : type_of% @OMA.S_arxiv_2007_06527.main := by
  intro m₁ m₂ h1 h12
  have hm1 : (1:ℝ) ≤ (m₁:ℝ) := by exact_mod_cast h1
  have hm12 : (m₁:ℝ) + 1 ≤ (m₂:ℝ) := by exact_mod_cast h12
  have hcast : ((m₁ + m₂ : ℕ) : ℝ) = (m₁:ℝ) + (m₂:ℝ) := by push_cast; ring
  have hS : 0 < scal m₁ m₂ := by
    unfold scal
    nlinarith
  have hpos : 0 < (m₁:ℝ) + (m₂:ℝ) := by linarith
  have hne : (m₁:ℝ) - (m₂:ℝ) ≠ 0 := by intro h; linarith
  have hF : 0 < fsq m₁ m₂ := by
    unfold fsq
    have : ((m₁:ℝ) - m₂) / ((m₁:ℝ) + m₂) ≠ 0 := div_ne_zero hne hpos.ne'
    positivity
  set Q : ℝ := ((m₁:ℝ) + m₂ + 8) * ((m₂:ℝ) - m₁) ^ 2 - 4 * ((m₁:ℝ) + m₂) * ((m₁:ℝ) + m₂ - 1)
    with hQ
  have hbi : bi m₁ m₂ = Q / ((m₁:ℝ) + m₂) * (scal m₁ m₂ * fsq m₁ m₂) := by
    have e : ((m₁ + m₂ : ℕ) : ℝ) * (((m₁ + m₂ : ℕ) : ℝ) + 8) * fsq m₁ m₂
        - 4 * (((m₁ + m₂ : ℕ) : ℝ) - 1) = Q / ((m₁:ℝ) + m₂) := by
      rw [hcast, hQ]
      unfold fsq
      field_simp
      ring
    unfold bi
    rw [e]
    ring
  have hSF : 0 < scal m₁ m₂ * fsq m₁ m₂ := mul_pos hS hF
  have iff1 : 0 ≤ bi m₁ m₂ ↔ 0 ≤ Q := by
    rw [hbi]
    constructor
    · intro h
      have h' : 0 ≤ Q / ((m₁:ℝ) + m₂) := nonneg_of_mul_nonneg_left h hSF
      exact (div_nonneg_iff.mp h').elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hpos))
    · intro h
      exact mul_nonneg (div_nonneg h hpos.le) hSF.le
  have iff2 : (m₁ : ℝ) ≤ ((m₁ + m₂ : ℕ) : ℝ) / 2 -
        Real.sqrt (((m₁ + m₂ : ℕ) : ℝ) * (((m₁ + m₂ : ℕ) : ℝ) - 1) / (((m₁ + m₂ : ℕ) : ℝ) + 8))
        ↔ 0 ≤ Q := by
    rw [hcast]
    have h8 : 0 < (m₁:ℝ) + m₂ + 8 := by linarith
    have step1 : (m₁ : ℝ) ≤ ((m₁:ℝ) + m₂) / 2 -
        Real.sqrt (((m₁:ℝ) + m₂) * ((m₁:ℝ) + m₂ - 1) / ((m₁:ℝ) + m₂ + 8)) ↔
        Real.sqrt (((m₁:ℝ) + m₂) * ((m₁:ℝ) + m₂ - 1) / ((m₁:ℝ) + m₂ + 8)) ≤
          ((m₂:ℝ) - m₁) / 2 := by
      constructor <;> intro h <;> linarith
    rw [step1, Real.sqrt_le_iff, div_le_iff₀ h8, hQ]
    constructor
    · rintro ⟨_, h⟩
      nlinarith
    · intro h
      refine ⟨by linarith, by nlinarith⟩
  refine ⟨iff1.trans iff2.symm, fun h2 => iff1.mpr ?_⟩
  have h2' : 2 * (m₁:ℝ) + 2 ≤ (m₂:ℝ) := by exact_mod_cast h2
  rw [hQ]
  obtain ⟨e, he, hm2e⟩ : ∃ e : ℝ, 0 ≤ e ∧ (m₂:ℝ) = 2 * m₁ + 2 + e :=
    ⟨(m₂:ℝ) - (2 * m₁ + 2), by linarith, by ring⟩
  rw [hm2e]
  have ha0 : (0:ℝ) ≤ (m₁:ℝ) - 1 := by linarith
  nlinarith [mul_nonneg ha0 (sq_nonneg ((m₁:ℝ) - 2)), sq_nonneg ((m₁:ℝ) - 4),
    mul_nonneg he (mul_nonneg ha0 ha0), mul_nonneg he ha0, mul_nonneg (mul_nonneg he he) ha0,
    mul_nonneg he he, mul_nonneg (mul_nonneg he he) he]

end OMA.arxiv_2007_06527_proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_06527.main := OMA.arxiv_2007_06527_proof.main_proof
