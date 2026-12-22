import OMAStatements.S_arxiv_1812_06588

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_06588.main := by
  intro n r ρ p q hp hq a α b β ha hα hb hβ
  have hpq1 : 1 < p * q := by nlinarith
  have hpq : p * q - 1 ≠ 0 := (sub_pos.2 hpq1).ne'
  have gen : ∀ (u : ℕ → ℝ) (C : ℝ), (∀ j, u (2 * j + 2) = C + p * q * u (2 * j)) →
      ∀ k, u (2 * k) = (C / (p * q - 1) + u 0) * (p * q) ^ k - C / (p * q - 1) := by
    intro u C hu k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, hu, ih, pow_succ]
      have hc : C / (p * q - 1) * (p * q - 1) = C := div_mul_cancel₀ C hpq
      linear_combination (-1 : ℝ) * hc
  dsimp only
  intro k
  refine ⟨gen a _ ?_ k, gen α _ ?_ k, gen b _ ?_ k, gen β _ ?_ k⟩
  · intro j
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, ha (2 * j + 1), hα (2 * j)]
    ring
  · intro j
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, hα (2 * j + 1), ha (2 * j)]
    ring
  · intro j
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, hb (2 * j + 1), hβ (2 * j)]
    ring
  · intro j
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, hβ (2 * j + 1), hb (2 * j)]
    ring
