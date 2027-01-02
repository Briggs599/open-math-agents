import OMAReductions.R_GoodmanConjecture_goodman_conjecture_R3

/-!
If `b₁ = coeff f 1` is neither `0` nor `1`, put `g = b₁⁻¹ • f`. It takes each value as often as
`f` takes the value `b₁ w`, so it is `p`-valent, it is normalized, its coefficients are
`b₁⁻¹ b_k`, so `coeff g 1 = 1`, and its Goodman bound is `‖b₁⁻¹‖` times that of `f`. The bound
for `g` divided by `‖b₁⁻¹‖ > 0` is the bound for `f`.
-/

theorem OMA.goodman_iter (c : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (fun z => c * f z) = fun z => c * iteratedDeriv k f z := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero, iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    exact deriv_const_mul_field' _

theorem OMA.goodman_coeff (c : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    GoodmanConjecture.coeff (fun z => c * f z) k = c * GoodmanConjecture.coeff f k := by
  unfold GoodmanConjecture.coeff
  rw [OMA.goodman_iter]
  exact mul_div_assoc _ _ _

theorem OMA.goodman_bound (c : ℂ) (f : ℂ → ℂ) (p n : ℕ) :
    GoodmanConjecture.goodmanBound (fun z => c * f z) p n =
      ‖c‖ * GoodmanConjecture.goodmanBound f p n := by
  unfold GoodmanConjecture.goodmanBound
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [OMA.goodman_coeff, norm_mul]
  ring

theorem OMA.goodman_pvalent (c : ℂ) (hc : c ≠ 0) (f : ℂ → ℂ) (p : ℕ)
    (hf : GoodmanConjecture.IsPValent f p) :
    GoodmanConjecture.IsPValent (fun z => c⁻¹ * f z) p := by
  have hset : ∀ w : ℂ, {z ∈ Metric.ball (0 : ℂ) 1 | c⁻¹ * f z = w} =
      {z ∈ Metric.ball (0 : ℂ) 1 | f z = c * w} := by
    intro w
    ext z
    exact and_congr_right (fun _ => ⟨fun e => by rw [← e, ← mul_assoc, mul_inv_cancel₀ hc, one_mul],
      fun e => by rw [e, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]⟩)
  refine ⟨hf.one_le_p, ?_, ?_, ?_⟩
  · first
    | exact analyticOn_const.mul hf.analyticOn
    | exact (analyticOn_const (v := c⁻¹)).mul hf.analyticOn
    | exact hf.analyticOn.const_smul
  · intro w
    show {z ∈ Metric.ball (0 : ℂ) 1 | c⁻¹ * f z = w}.encard ≤ p
    rw [hset w]
    exact hf.atMost (c * w)
  · obtain ⟨w, hw⟩ := hf.exactly
    refine ⟨c⁻¹ * w, ?_⟩
    show {z ∈ Metric.ball (0 : ℂ) 1 | c⁻¹ * f z = c⁻¹ * w}.encard = p
    rw [hset, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    exact hw

theorem OMA.solution : OMA.R_GoodmanConjecture_goodman_conjecture_R3.H1 := by
  intro h f p n hf hN hpn
  by_cases h01 : GoodmanConjecture.coeff f 1 = 0 ∨ GoodmanConjecture.coeff f 1 = 1
  · exact h f p n hf hN hpn h01
  obtain ⟨hc0, -⟩ := not_or.1 h01
  have hn0 : (fun z => (GoodmanConjecture.coeff f 1)⁻¹ * f z) 0 = 0 := by
    show (GoodmanConjecture.coeff f 1)⁻¹ * f 0 = 0
    rw [hN.map_zero, mul_zero]
  have hg := h (fun z => (GoodmanConjecture.coeff f 1)⁻¹ * f z) p n
    (OMA.goodman_pvalent _ hc0 f p hf) ⟨hn0⟩ hpn
    (Or.inr (by rw [OMA.goodman_coeff, inv_mul_cancel₀ hc0]))
  rw [OMA.goodman_coeff, norm_mul, OMA.goodman_bound] at hg
  exact le_of_mul_le_mul_left hg (norm_pos_iff.2 (inv_ne_zero hc0))
