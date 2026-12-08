import OMAStatements.S_arxiv_2505_24387
import Mathlib

namespace OMA.arxiv_2505_24387_proof

open OMA.S_arxiv_2505_24387

theorem main_proof : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    (Cond ρ 1 ↔ 1 / 15 < ρ) ∧ (Cond ρ 5 ↔ 5 / 11 < ρ) := by
  intro ρ hρ hρ1
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have gen : ∀ c : ℝ, 0 < c → c < 8 → (Cond ρ c ↔ c / (16 - c) < ρ) := by
    intro c hc hc8
    constructor
    · intro h
      by_contra hn
      push_neg at hn
      have hn' : ρ * (16 - c) ≤ c := (le_div_iff₀ (by linarith)).mp hn
      obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = ρ ^ 2 + c * (1 - ρ ^ 2) / 16 := ⟨_, rfl⟩
      have hxρ : ρ ^ 2 < x := by
        rw [hxd]
        have : 0 < c * (1 - ρ ^ 2) := mul_pos hc hρ2
        linarith
      have hx1 : x < 1 := by
        rw [hxd]
        have : c * (1 - ρ ^ 2) < 16 * (1 - ρ ^ 2) := by nlinarith
        linarith
      have hxpos : 0 < x := by nlinarith [sq_nonneg ρ]
      have hr : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
      have hρr : ρ < Real.sqrt x := (Real.lt_sqrt hρ.le).mpr hxρ
      have hr1 : Real.sqrt x < 1 := by
        rw [Real.sqrt_lt' one_pos]
        linarith
      have hspos : 0 < Real.sqrt x := by linarith
      have key := h (Real.sqrt x) hρr hr1
      rw [div_lt_div_iff₀ (pow_pos hspos 2) (mul_pos (pow_pos hspos 4) hρ2)] at key
      have r4 : Real.sqrt x ^ 4 = x ^ 2 := by
        rw [show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 by ring, hr]
      rw [r4, hr] at key
      have e : 8 * ρ ^ 2 - 16 * ρ ^ 2 * x + 8 * x ^ 2 - c * x * (1 - ρ ^ 2) =
          ((1 - ρ) * (ρ * (16 - c) - c)) * (16 * ρ + (16 * ρ ^ 2 + c * (1 - ρ ^ 2))) / 32 := by
        rw [hxd]
        ring
      have hle : ((1 - ρ) * (ρ * (16 - c) - c)) * (16 * ρ + (16 * ρ ^ 2 + c * (1 - ρ ^ 2))) ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg
        · apply mul_nonpos_of_nonneg_of_nonpos <;> linarith
        · have : 0 < c * (1 - ρ ^ 2) := mul_pos hc hρ2
          nlinarith [sq_nonneg ρ]
      have hN : 8 * ρ ^ 2 - 16 * ρ ^ 2 * x + 8 * x ^ 2 - c * x * (1 - ρ ^ 2) ≤ 0 := by
        rw [e]
        linarith
      have h3 : x * (8 * ρ ^ 2 - 16 * ρ ^ 2 * x + 8 * x ^ 2 - c * x * (1 - ρ ^ 2)) ≤ 0 := by
        nlinarith
      nlinarith
    · intro hlt r hr1 hr2
      have hn' : c < ρ * (16 - c) := (div_lt_iff₀ (by linarith)).mp hlt
      have hrpos : 0 < r := by linarith
      have hx : 0 < r ^ 2 := pow_pos hrpos 2
      have hr21 : r ^ 2 < 1 := by nlinarith
      rw [div_lt_div_iff₀ hx (mul_pos (pow_pos hrpos 4) hρ2)]
      have hBA : 0 < (1 - ρ) * (ρ * (16 - c) - c) := mul_pos (by linarith) (by linarith)
      have hBA2 : 0 < 16 * ρ + (16 * ρ ^ 2 + c * (1 - ρ ^ 2)) := by
        have : 0 < c * (1 - ρ ^ 2) := mul_pos hc hρ2
        nlinarith [sq_nonneg ρ]
      have e : 32 * (8 * ρ ^ 2 - 16 * ρ ^ 2 * r ^ 2 + 8 * r ^ 4 - c * r ^ 2 * (1 - ρ ^ 2)) =
          (16 * r ^ 2 - (16 * ρ ^ 2 + c * (1 - ρ ^ 2))) ^ 2 +
            ((1 - ρ) * (ρ * (16 - c) - c)) * (16 * ρ + (16 * ρ ^ 2 + c * (1 - ρ ^ 2))) := by
        ring
      have key : 0 < 8 * ρ ^ 2 - 16 * ρ ^ 2 * r ^ 2 + 8 * r ^ 4 - c * r ^ 2 * (1 - ρ ^ 2) := by
        nlinarith [sq_nonneg (16 * r ^ 2 - (16 * ρ ^ 2 + c * (1 - ρ ^ 2))), mul_pos hBA hBA2]
      nlinarith [mul_pos hx key]
  refine ⟨(gen 1 (by norm_num) (by norm_num)).trans ?_, (gen 5 (by norm_num) (by norm_num)).trans ?_⟩
  · norm_num
  · norm_num

end OMA.arxiv_2505_24387_proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_24387.main := OMA.arxiv_2505_24387_proof.main_proof
