import OMAStatements.S_mo_509459
import Mathlib

namespace OMA.Interp
open OMA.S_mo_509459
open scoped ENNReal
open ENNReal (ofReal)

/-! ### sequence norms with reciprocal exponent -/

noncomputable def lp (r : ℝ) (a : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  if r = 0 then ⨆ j : ℤ, a j else (∑' j : ℤ, (a j) ^ (1 / r)) ^ r

noncomputable def wt (s : ℝ) (x : ℤ → ℂ) (j : ℤ) : ℝ≥0∞ :=
  ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s))

theorem two_rpow_pos (y : ℝ) : 0 < (2 : ℝ) ^ y := Real.rpow_pos_of_pos two_pos y

theorem y_nonneg (s : ℝ) (x : ℤ → ℂ) (j : ℤ) : 0 ≤ ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s) :=
  mul_nonneg (norm_nonneg _) (two_rpow_pos _).le

theorem lp_zero (a : ℤ → ℝ≥0∞) : lp 0 a = ⨆ j : ℤ, a j := if_pos rfl

theorem lp_ne {r : ℝ} (h : r ≠ 0) (a : ℤ → ℝ≥0∞) :
    lp r a = (∑' j : ℤ, (a j) ^ (1 / r)) ^ r := if_neg h

theorem w_eq {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (x : ℤ → ℂ) :
    weightedSeqNorm r s x = lp r (wt s x) := by
  by_cases h : r = 0
  · unfold weightedSeqNorm
    rw [if_pos h, h, lp_zero]
    rfl
  · unfold weightedSeqNorm
    rw [if_neg h, lp_ne h]
    congr 1
    refine tsum_congr fun j => ?_
    exact (ENNReal.ofReal_rpow_of_nonneg (y_nonneg s x j) (one_div_nonneg.2 hr)).symm

theorem rr1 {r : ℝ} (h : r ≠ 0) (t : ℝ≥0∞) : (t ^ (1 / r)) ^ r = t := by
  rw [← ENNReal.rpow_mul, one_div_mul_cancel h, ENNReal.rpow_one]

theorem rr2 {r : ℝ} (h : r ≠ 0) (t : ℝ≥0∞) : (t ^ r) ^ (1 / r) = t := by
  rw [← ENNReal.rpow_mul, mul_one_div_cancel h, ENNReal.rpow_one]

theorem lp_pow {r : ℝ} (h : r ≠ 0) (a : ℤ → ℝ≥0∞) :
    (lp r a) ^ (1 / r) = ∑' j : ℤ, (a j) ^ (1 / r) := by
  rw [lp_ne h, rr2 h]

theorem lp_le_of {r : ℝ} (h : 0 < r) (a : ℤ → ℝ≥0∞) (M : ℝ≥0∞)
    (H : ∑' j : ℤ, (a j) ^ (1 / r) ≤ M ^ (1 / r)) : lp r a ≤ M := by
  rw [lp_ne h.ne']
  calc (∑' j : ℤ, (a j) ^ (1 / r)) ^ r ≤ (M ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow H h.le
    _ = M := rr1 h.ne' M

theorem lp_coord {r : ℝ} (hr : 0 ≤ r) (a : ℤ → ℝ≥0∞) (j : ℤ) : a j ≤ lp r a := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, lp_zero]
    exact le_iSup a j
  · rw [lp_ne h.ne']
    calc a j = ((a j) ^ (1 / r)) ^ r := (rr1 h.ne' _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow (ENNReal.le_tsum j) hr

theorem lp_mono {r : ℝ} (hr : 0 ≤ r) {a b : ℤ → ℝ≥0∞} (hab : ∀ j, a j ≤ b j) :
    lp r a ≤ lp r b := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, lp_zero, lp_zero]
    exact iSup_mono hab
  · rw [lp_ne h.ne', lp_ne h.ne']
    exact ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun j =>
      ENNReal.rpow_le_rpow (hab j) (one_div_nonneg.2 hr)) hr

theorem lp_smul {r : ℝ} (hr : 0 ≤ r) (c : ℝ≥0∞) (a : ℤ → ℝ≥0∞) :
    lp r (fun j => c * a j) = c * lp r a := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, lp_zero, lp_zero, ENNReal.mul_iSup]
  · rw [lp_ne h.ne', lp_ne h.ne']
    have h1 : ∀ j, (c * a j) ^ (1 / r) = c ^ (1 / r) * (a j) ^ (1 / r) := fun j =>
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr)
    rw [tsum_congr h1, ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ hr, rr1 h.ne']

theorem lp_zero_fun {r : ℝ} (hr : 0 ≤ r) (a : ℤ → ℝ≥0∞) (ha : ∀ j, a j = 0) : lp r a = 0 := by
  have h : a = fun j => 0 * a j := by
    funext j
    rw [ha j, zero_mul]
  rw [h, lp_smul hr, zero_mul]

theorem lp_one (a : ℤ → ℝ≥0∞) : lp 1 a = ∑' j : ℤ, a j := by
  rw [lp_ne one_ne_zero, ENNReal.rpow_one]
  refine tsum_congr fun j => ?_
  rw [one_div_one, ENNReal.rpow_one]

theorem lp_neg {r : ℝ} (a : ℤ → ℝ≥0∞) : lp r (fun j => a (-j)) = lp r a := by
  by_cases h : r = 0
  · rw [h, lp_zero, lp_zero]
    exact (Equiv.neg ℤ).iSup_comp (g := a)
  · rw [lp_ne h, lp_ne h]
    congr 1
    exact (Equiv.neg ℤ).tsum_eq fun j => (a j) ^ (1 / r)

theorem lp_anti {r r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r') (a : ℤ → ℝ≥0∞) : lp r a ≤ lp r' a := by
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0, lp_zero]
    exact iSup_le fun j => lp_coord (hr.trans h) a j
  · have h0' : 0 < r' := h0.trans_le h
    refine lp_le_of h0 a _ ?_
    have hp : 1 / r' ≤ 1 / r := one_div_le_one_div_of_le h0 h
    have hp0 : 0 ≤ 1 / r' := one_div_nonneg.2 h0'.le
    have h1 : ∀ j, (a j) ^ (1 / r) ≤ (a j) ^ (1 / r') * (lp r' a) ^ (1 / r - 1 / r') := by
      intro j
      calc (a j) ^ (1 / r) = (a j) ^ (1 / r' + (1 / r - 1 / r')) := by
            rw [add_sub_cancel]
        _ = (a j) ^ (1 / r') * (a j) ^ (1 / r - 1 / r') :=
            ENNReal.rpow_add_of_nonneg _ _ hp0 (sub_nonneg.2 hp)
        _ ≤ _ := mul_le_mul' le_rfl
            (ENNReal.rpow_le_rpow (lp_coord h0'.le a j) (sub_nonneg.2 hp))
    calc ∑' j : ℤ, (a j) ^ (1 / r)
        ≤ ∑' j : ℤ, (a j) ^ (1 / r') * (lp r' a) ^ (1 / r - 1 / r') := ENNReal.tsum_le_tsum h1
      _ = (lp r' a) ^ (1 / r') * (lp r' a) ^ (1 / r - 1 / r') := by
          rw [ENNReal.tsum_mul_right, lp_pow h0'.ne']
      _ = (lp r' a) ^ (1 / r) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hp0 (sub_nonneg.2 hp), add_sub_cancel]

theorem hold {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (a w : ℤ → ℝ≥0∞) (F : Finset ℤ) :
    ∑ j ∈ F, a j * (w j) ^ (1 - r) ≤ lp r a * (∑ j ∈ F, w j) ^ (1 - r) := by
  rcases hr0.eq_or_lt with h | h
  · have h1 : (1 : ℝ) - r = 1 := by rw [← h, sub_zero]
    rw [h1, ENNReal.rpow_one, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [ENNReal.rpow_one]
    exact mul_le_mul' (lp_coord hr0 a j) le_rfl
  · rcases hr1.eq_or_lt with h' | h'
    · have h1 : (1 : ℝ) - r = 0 := by rw [h', sub_self]
      rw [h1, ENNReal.rpow_zero, mul_one, h', lp_one]
      calc ∑ j ∈ F, a j * (w j) ^ (0 : ℝ) = ∑ j ∈ F, a j :=
            Finset.sum_congr rfl fun j _ => by rw [ENNReal.rpow_zero, mul_one]
        _ ≤ _ := ENNReal.sum_le_tsum F
    · have h1 : 0 < 1 - r := sub_pos.2 h'
      have H := ENNReal.inner_le_Lp_mul_Lq F a (fun j => (w j) ^ (1 - r))
        (Real.holderConjugate_one_div h h1 (by ring))
      have h2 : ∑ j ∈ F, ((w j) ^ (1 - r)) ^ (1 / (1 - r)) = ∑ j ∈ F, w j :=
        Finset.sum_congr rfl fun j _ => rr2 h1.ne' _
      rw [h2, one_div_one_div, one_div_one_div] at H
      refine H.trans (mul_le_mul' ?_ le_rfl)
      rw [lp_ne h.ne']
      exact ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum F) hr0

theorem young {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k a : ℤ → ℝ≥0∞) :
    lp r (fun n => ∑' j : ℤ, k (n + j) * a j) ≤ (∑' m : ℤ, k m) * lp r a := by
  have s1 : ∀ n : ℤ, ∑' j : ℤ, k (n + j) = ∑' m : ℤ, k m := fun n => (Equiv.addLeft n).tsum_eq k
  have s2 : ∀ j : ℤ, ∑' n : ℤ, k (n + j) = ∑' m : ℤ, k m := fun j => (Equiv.addRight j).tsum_eq k
  generalize hK : ∑' m : ℤ, k m = K at s1 s2 ⊢
  rcases hr0.eq_or_lt with h | h
  · rw [← h, lp_zero]
    refine iSup_le fun n => ?_
    calc ∑' j : ℤ, k (n + j) * a j ≤ ∑' j : ℤ, k (n + j) * lp 0 a :=
          ENNReal.tsum_le_tsum fun j => mul_le_mul' le_rfl (lp_coord le_rfl a j)
      _ = K * lp 0 a := by rw [ENNReal.tsum_mul_right, s1]
  · have h1 : 0 ≤ 1 - r := sub_nonneg.2 hr1
    have hq : 0 ≤ 1 / r := one_div_nonneg.2 hr0
    have step : ∀ n : ℤ, ∑' j : ℤ, k (n + j) * a j ≤
        (∑' j : ℤ, k (n + j) * (a j) ^ (1 / r)) ^ r * K ^ (1 - r) := by
      intro n
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun F => ?_
      have e1 : ∀ j, k (n + j) * a j = (k (n + j) ^ r * a j) * k (n + j) ^ (1 - r) := by
        intro j
        calc k (n + j) * a j = k (n + j) ^ (r + (1 - r)) * a j := by
              rw [add_sub_cancel, ENNReal.rpow_one]
          _ = _ := by
              rw [ENNReal.rpow_add_of_nonneg _ _ hr0 h1]
              ring
      have e2 : ∀ j, (k (n + j) ^ r * a j) ^ (1 / r) = k (n + j) * (a j) ^ (1 / r) := by
        intro j
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, rr2 h.ne']
      calc ∑ j ∈ F, k (n + j) * a j
          = ∑ j ∈ F, (k (n + j) ^ r * a j) * k (n + j) ^ (1 - r) :=
            Finset.sum_congr rfl fun j _ => e1 j
        _ ≤ lp r (fun j => k (n + j) ^ r * a j) * (∑ j ∈ F, k (n + j)) ^ (1 - r) :=
            hold hr0 hr1 (fun j => k (n + j) ^ r * a j) (fun j => k (n + j)) F
        _ ≤ (∑' j : ℤ, k (n + j) * (a j) ^ (1 / r)) ^ r * K ^ (1 - r) := by
            refine mul_le_mul' ?_ ?_
            · rw [lp_ne h.ne', tsum_congr e2]
            · rw [← s1 n]
              exact ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum F) h1
    refine lp_le_of h _ _ ?_
    have e3 : ∀ n : ℤ, (∑' j : ℤ, k (n + j) * a j) ^ (1 / r) ≤
        (∑' j : ℤ, k (n + j) * (a j) ^ (1 / r)) * (K ^ (1 - r)) ^ (1 / r) := by
      intro n
      calc _ ≤ ((∑' j : ℤ, k (n + j) * (a j) ^ (1 / r)) ^ r * K ^ (1 - r)) ^ (1 / r) :=
            ENNReal.rpow_le_rpow (step n) hq
        _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hq, rr2 h.ne']
    have e4 : K * (K ^ (1 - r)) ^ (1 / r) = K ^ (1 / r) := by
      calc K * (K ^ (1 - r)) ^ (1 / r) = K ^ (1 : ℝ) * K ^ ((1 - r) * (1 / r)) := by
            rw [ENNReal.rpow_one, ENNReal.rpow_mul]
        _ = K ^ (1 + (1 - r) * (1 / r)) :=
            (ENNReal.rpow_add_of_nonneg _ _ zero_le_one (mul_nonneg h1 hq)).symm
        _ = K ^ (1 / r) := by
            congr 1
            have := h.ne'
            field_simp
            ring
    calc ∑' n : ℤ, (∑' j : ℤ, k (n + j) * a j) ^ (1 / r)
        ≤ ∑' n : ℤ, (∑' j : ℤ, k (n + j) * (a j) ^ (1 / r)) * (K ^ (1 - r)) ^ (1 / r) :=
          ENNReal.tsum_le_tsum e3
      _ = (∑' j : ℤ, ∑' n : ℤ, k (n + j) * (a j) ^ (1 / r)) * (K ^ (1 - r)) ^ (1 / r) := by
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_comm]
      _ = (K * ∑' j : ℤ, (a j) ^ (1 / r)) * (K ^ (1 - r)) ^ (1 / r) := by
          congr 1
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun j => ?_
          rw [ENNReal.tsum_mul_right, s2]
      _ = K ^ (1 / r) * ∑' j : ℤ, (a j) ^ (1 / r) := by
          rw [← e4]
          ring
      _ = (K * lp r a) ^ (1 / r) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq, lp_pow h.ne']

/-! ### the complex method -/

theorem cal_mono {N₀ N₁ N₀' N₁' : (ℤ → ℂ) → ENNReal} {c : ENNReal} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (h0 : ∀ y, N₀ y ≤ c * N₀' y) (h1 : ∀ y, N₁ y ≤ c * N₁' y) (α : ℝ) (x : ℤ → ℂ) :
    calderonNorm N₀ N₁ α x ≤ c * calderonNorm N₀' N₁' α x := by
  rw [← ENNReal.inv_mul_le_iff hc hc']
  unfold calderonNorm
  refine le_sInf ?_
  rintro M ⟨f, hd, hb, h0', h1', hx⟩
  rw [ENNReal.inv_mul_le_iff hc hc']
  exact sInf_le ⟨f, hd, hb, fun t => (h0 _).trans (mul_le_mul' le_rfl (h0' t)),
    fun t => (h1 _).trans (mul_le_mul' le_rfl (h1' t)), hx⟩

theorem bnd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) (y : ℤ → ℂ) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hy : lp r (wt s y) ≤ M) (F : Finset ℤ) (v : ℤ → ℝ) (hv : ∀ j, 0 < v j) :
    ∑ j ∈ F, ‖y j‖ * (2 : ℝ) ^ ((j : ℝ) * s) * (v j) ^ (1 - r) ≤
      M.toReal * (∑ j ∈ F, v j) ^ (1 - r) := by
  have h1 : 0 ≤ 1 - r := sub_nonneg.2 hr1
  have hV : 0 ≤ ∑ j ∈ F, v j := Finset.sum_nonneg fun j _ => (hv j).le
  have hR : 0 ≤ M.toReal * (∑ j ∈ F, v j) ^ (1 - r) :=
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hV _)
  rw [← ENNReal.ofReal_le_ofReal_iff hR]
  calc ofReal (∑ j ∈ F, ‖y j‖ * (2 : ℝ) ^ ((j : ℝ) * s) * (v j) ^ (1 - r))
      = ∑ j ∈ F, ofReal (‖y j‖ * (2 : ℝ) ^ ((j : ℝ) * s) * (v j) ^ (1 - r)) :=
        ENNReal.ofReal_sum_of_nonneg fun j _ =>
          mul_nonneg (y_nonneg s y j) (Real.rpow_nonneg (hv j).le _)
    _ = ∑ j ∈ F, wt s y j * (ofReal (v j)) ^ (1 - r) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_mul (y_nonneg s y j), ENNReal.ofReal_rpow_of_pos (hv j)]
        rfl
    _ ≤ lp r (wt s y) * (∑ j ∈ F, ofReal (v j)) ^ (1 - r) :=
        hold hr0 hr1 (wt s y) (fun j => ofReal (v j)) F
    _ ≤ M * (∑ j ∈ F, ofReal (v j)) ^ (1 - r) := mul_le_mul' hy le_rfl
    _ = ofReal (M.toReal * (∑ j ∈ F, v j) ^ (1 - r)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM,
          ← ENNReal.ofReal_rpow_of_nonneg hV h1, ENNReal.ofReal_sum_of_nonneg fun j _ => (hv j).le]

theorem phase (x : ℂ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ u * x = ((‖x‖ : ℝ) : ℂ) := by
  by_cases h : x = 0
  · exact ⟨0, by rw [norm_zero]; exact zero_le_one, by rw [h, norm_zero, mul_zero]; rfl⟩
  · have hn : ((‖x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
    refine ⟨((‖x‖ : ℝ) : ℂ) / x, ?_, div_mul_cancel₀ _ h⟩
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

theorem dual {r₀ r₁ s₀ s₁ α : ℝ} (h00 : 0 ≤ r₀) (h01 : r₀ ≤ 1) (h10 : 0 ≤ r₁) (h11 : r₁ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x : ℤ → ℂ) {M : ℝ≥0∞} (hM : M ≠ ⊤) (f : ℂ → ℤ → ℂ)
    (hd : ∀ j : ℤ, DiffContOnCl ℂ (fun z => f z j) (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1))
    (hb : ∀ j : ℤ, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖f z j‖ ≤ B)
    (h0 : ∀ t : ℝ, lp r₀ (wt s₀ (f (Complex.I * (t : ℂ)))) ≤ M)
    (h1 : ∀ t : ℝ, lp r₁ (wt s₁ (f (1 + Complex.I * (t : ℂ)))) ≤ M)
    (hx : f (α : ℂ) = x) (F : Finset ℤ) (v : ℤ → ℝ) (hv : ∀ j, 0 < v j) :
    ∑ j ∈ F, ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * ((1 - α) * s₀ + α * s₁)) *
        (v j) ^ (1 - ((1 - α) * r₀ + α * r₁)) ≤
      M.toReal * (∑ j ∈ F, v j) ^ (1 - ((1 - α) * r₀ + α * r₁)) := by
  choose u hu1 hu2 using fun j => phase (x j)
  choose B hB using hb
  have expo : ∀ (j : ℤ) (s r : ℝ),
      Real.exp ((j : ℝ) * s * Real.log 2 + Real.log (v j) * (1 - r)) =
        (2 : ℝ) ^ ((j : ℝ) * s) * (v j) ^ (1 - r) := by
    intro j s r
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos (hv j), ← Real.exp_add]
    congr 1
    ring
  let a : ℤ → ℝ := fun j => (j : ℝ) * s₀ * Real.log 2 + Real.log (v j) * (1 - r₀)
  let b : ℤ → ℝ := fun j => (j : ℝ) * (s₁ - s₀) * Real.log 2 - Real.log (v j) * (r₁ - r₀)
  have eab : ∀ (j : ℤ) (t : ℝ), Real.exp (a j + t * b j) =
      (2 : ℝ) ^ ((j : ℝ) * ((1 - t) * s₀ + t * s₁)) * (v j) ^ (1 - ((1 - t) * r₀ + t * r₁)) := by
    intro j t
    rw [← expo]
    congr 1
    show ((j : ℝ) * s₀ * Real.log 2 + Real.log (v j) * (1 - r₀)) +
      t * ((j : ℝ) * (s₁ - s₀) * Real.log 2 - Real.log (v j) * (r₁ - r₀)) = _
    ring
  let h : ℂ → ℂ := fun z => ∑ j ∈ F, u j * f z j * Complex.exp ((a j : ℂ) + z * (b j : ℂ))
  have nt : ∀ z : ℂ, ‖h z‖ ≤ ∑ j ∈ F, ‖f z j‖ * Real.exp (a j + z.re * b j) := by
    intro z
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
      Complex.re_mul_ofReal]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hu1 j))
      (Real.exp_pos _).le
  have hentire : ∀ j : ℤ, Differentiable ℂ
      (fun z : ℂ => Complex.exp ((a j : ℂ) + z * (b j : ℂ))) := by
    intro j
    exact ((differentiable_id.mul_const _).const_add _).cexp
  have hdc : DiffContOnCl ℂ h (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    constructor
    · refine DifferentiableOn.fun_sum fun j _ => ?_
      exact ((hd j).differentiableOn.const_mul (u j)).mul (hentire j).differentiableOn
    · refine continuousOn_finset_sum F fun j _ => ?_
      exact (continuousOn_const.mul (hd j).continuousOn).mul (hentire j).continuous.continuousOn
  have hbd : BddAbove ((norm ∘ h) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ j ∈ F, |B j| * Real.exp (|a j| + |b j|), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ z.re := hz.1
    have hz1 : z.re ≤ 1 := hz.2
    refine (nt z).trans (Finset.sum_le_sum fun j _ => ?_)
    refine mul_le_mul ((hB j z hz0 hz1).trans (le_abs_self _)) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (abs_nonneg _)
    have e1 : z.re * b j ≤ |b j| := by
      calc z.re * b j ≤ |z.re * b j| := le_abs_self _
        _ = z.re * |b j| := by rw [abs_mul, abs_of_nonneg hz0]
        _ ≤ 1 * |b j| := mul_le_mul_of_nonneg_right hz1 (abs_nonneg _)
        _ = |b j| := one_mul _
    exact add_le_add (le_abs_self _) e1
  have hz0 : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖h z‖ ≤
      M.toReal * (∑ j ∈ F, v j) ^ (1 - r₀) := by
    intro z hz
    have hz' : z.re = 0 := hz
    have hzt : z = Complex.I * ((z.im : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hz']
      · simp
    refine (nt z).trans ?_
    have hle := bnd h00 h01 s₀ (f z) hM (by rw [hzt]; exact h0 z.im) F v hv
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hle
    rw [eab, hz', mul_assoc]
    congr 3 <;> ring
  have hz1 : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖h z‖ ≤
      M.toReal * (∑ j ∈ F, v j) ^ (1 - r₁) := by
    intro z hz
    have hz' : z.re = 1 := hz
    have hzt : z = 1 + Complex.I * ((z.im : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hz']
      · simp
    refine (nt z).trans ?_
    have hle := bnd h10 h11 s₁ (f z) hM (by rw [hzt]; exact h1 z.im) F v hv
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hle
    rw [eab, hz', mul_assoc]
    congr 3 <;> ring
  have hαm : (α : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    show (α : ℂ).re ∈ Set.Icc (0 : ℝ) 1
    rw [Complex.ofReal_re]
    exact ⟨hα0.le, hα1.le⟩
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' h hαm hdc
    hbd hz0 hz1
  rw [Complex.ofReal_re] at key
  have hval : h (α : ℂ) = ((∑ j ∈ F, ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * ((1 - α) * s₀ + α * s₁)) *
        (v j) ^ (1 - ((1 - α) * r₀ + α * r₁)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc (‖x j‖), ← eab, Complex.ofReal_mul, Complex.ofReal_exp, hx, hu2,
      Complex.ofReal_add (a j) (α * b j), Complex.ofReal_mul α (b j)]
  have hm : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hV : 0 ≤ ∑ j ∈ F, v j := Finset.sum_nonneg fun j _ => (hv j).le
  have hα1' : 0 ≤ 1 - α := (sub_pos.2 hα1).le
  have hfin : (M.toReal * (∑ j ∈ F, v j) ^ (1 - r₀)) ^ (1 - α) *
      (M.toReal * (∑ j ∈ F, v j) ^ (1 - r₁)) ^ α =
      M.toReal * (∑ j ∈ F, v j) ^ (1 - ((1 - α) * r₀ + α * r₁)) := by
    rw [Real.mul_rpow hm (Real.rpow_nonneg hV _), Real.mul_rpow hm (Real.rpow_nonneg hV _),
      ← Real.rpow_mul hV, ← Real.rpow_mul hV]
    have e1 : M.toReal ^ (1 - α) * M.toReal ^ α = M.toReal := by
      rw [← Real.rpow_add_of_nonneg hm hα1' hα0.le, sub_add_cancel, Real.rpow_one]
    have e2 : (∑ j ∈ F, v j) ^ ((1 - r₀) * (1 - α)) * (∑ j ∈ F, v j) ^ ((1 - r₁) * α) =
        (∑ j ∈ F, v j) ^ (1 - ((1 - α) * r₀ + α * r₁)) := by
      rw [← Real.rpow_add_of_nonneg hV (mul_nonneg (sub_nonneg.2 h01) hα1')
        (mul_nonneg (sub_nonneg.2 h11) hα0.le)]
      congr 1
      ring
    calc _ = (M.toReal ^ (1 - α) * M.toReal ^ α) *
          ((∑ j ∈ F, v j) ^ ((1 - r₀) * (1 - α)) * (∑ j ∈ F, v j) ^ ((1 - r₁) * α)) := by ring
      _ = _ := by rw [e1, e2]
  rw [hfin, hval, Complex.norm_real] at key
  exact (le_abs_self _).trans key

theorem lower {r₀ r₁ s₀ s₁ α : ℝ} (h00 : 0 ≤ r₀) (h01 : r₀ ≤ 1) (h10 : 0 ≤ r₁) (h11 : r₁ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x : ℤ → ℂ) :
    lp ((1 - α) * r₀ + α * r₁) (wt ((1 - α) * s₀ + α * s₁) x) ≤
      calderonNorm (weightedSeqNorm r₀ s₀) (weightedSeqNorm r₁ s₁) α x := by
  unfold calderonNorm
  refine le_sInf ?_
  rintro M ⟨f, hd, hb, h0, h1, hx⟩
  by_cases hM : M = ⊤
  · rw [hM]; exact le_top
  have D := dual h00 h01 h10 h11 hα0 hα1 x hM f hd hb
    (fun t => by rw [← w_eq h00]; exact h0 t) (fun t => by rw [← w_eq h10]; exact h1 t) hx
  have hα1' : 0 ≤ 1 - α := (sub_pos.2 hα1).le
  have hr : 0 ≤ (1 - α) * r₀ + α * r₁ := add_nonneg (mul_nonneg hα1' h00) (mul_nonneg hα0.le h10)
  generalize (1 - α) * r₀ + α * r₁ = r at D hr ⊢
  generalize (1 - α) * s₀ + α * s₁ = s at D ⊢
  have hm : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  rcases hr.eq_or_lt with hr' | hr'
  · rw [← hr', lp_zero]
    refine iSup_le fun j => ?_
    have := D {j} (fun _ => 1) fun _ => one_pos
    rw [Finset.sum_singleton, Finset.sum_singleton, Real.one_rpow, mul_one, mul_one] at this
    calc wt s x j ≤ ofReal M.toReal := ENNReal.ofReal_le_ofReal this
      _ = M := ENNReal.ofReal_toReal hM
  · refine lp_le_of hr' _ _ ?_
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    have hp : 0 < 1 / r := one_div_pos.2 hr'
    let y : ℤ → ℝ := fun j => ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)
    have hy : ∀ j, 0 ≤ y j := fun j => y_nonneg s x j
    classical
    let v : ℤ → ℝ := fun j => if y j = 0 then 1 else y j ^ (1 / r)
    have hv : ∀ j, 0 < v j := by
      intro j
      show 0 < (if y j = 0 then (1 : ℝ) else y j ^ (1 / r))
      split_ifs with hj
      · exact one_pos
      · exact Real.rpow_pos_of_pos (lt_of_le_of_ne (hy j) (Ne.symm hj)) _
    let G := F.filter fun j => y j ≠ 0
    have hvG : ∀ j ∈ G, v j = y j ^ (1 / r) := fun j hj => if_neg (Finset.mem_filter.1 hj).2
    have hS : ∑ j ∈ F, y j ^ (1 / r) = ∑ j ∈ G, y j ^ (1 / r) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj' => ?_
      have : y j = 0 := by
        by_contra hne
        exact hj' (Finset.mem_filter.2 ⟨hj, hne⟩)
      rw [this, Real.zero_rpow hp.ne']
    have D' := D G v hv
    have e1 : ∑ j ∈ G, ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s) * (v j) ^ (1 - r) =
        ∑ j ∈ G, y j ^ (1 / r) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : 0 < y j := lt_of_le_of_ne (hy j) (Ne.symm (Finset.mem_filter.1 hj).2)
      rw [hvG j hj, ← Real.rpow_mul hj0.le]
      calc y j * y j ^ (1 / r * (1 - r)) = y j ^ (1 : ℝ) * y j ^ (1 / r * (1 - r)) := by
            rw [Real.rpow_one]
        _ = y j ^ (1 + 1 / r * (1 - r)) := (Real.rpow_add hj0 _ _).symm
        _ = y j ^ (1 / r) := by
            congr 1
            have := hr'.ne'
            field_simp
            ring
    rw [e1, Finset.sum_congr rfl hvG] at D'
    have hSn : 0 ≤ ∑ j ∈ G, y j ^ (1 / r) :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hy j) _
    have hfin : ∑ j ∈ G, y j ^ (1 / r) ≤ M.toReal ^ (1 / r) := by
      generalize ∑ j ∈ G, y j ^ (1 / r) = S at D' hSn ⊢
      rcases hSn.eq_or_lt with hS0 | hS0
      · rw [← hS0]; exact Real.rpow_nonneg hm _
      · have h2 : 0 < S ^ (1 - r) := Real.rpow_pos_of_pos hS0 _
        have h3 : S ^ r * S ^ (1 - r) = S := by
          rw [← Real.rpow_add hS0, add_sub_cancel, Real.rpow_one]
        have h4 : S ^ r ≤ M.toReal := by
          refine le_of_mul_le_mul_right ?_ h2
          rw [h3]
          exact D'
        calc S = (S ^ r) ^ (1 / r) := by
              rw [← Real.rpow_mul hS0.le, mul_one_div_cancel hr'.ne', Real.rpow_one]
          _ ≤ M.toReal ^ (1 / r) := Real.rpow_le_rpow (Real.rpow_nonneg hS0.le _) h4 hp.le
    calc ∑ j ∈ F, (wt s x j) ^ (1 / r) = ∑ j ∈ F, ofReal (y j ^ (1 / r)) :=
          Finset.sum_congr rfl fun j _ => ENNReal.ofReal_rpow_of_nonneg (hy j) hp.le
      _ = ofReal (∑ j ∈ F, y j ^ (1 / r)) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ => Real.rpow_nonneg (hy j) _).symm
      _ ≤ ofReal (M.toReal ^ (1 / r)) := by
          rw [hS]
          exact ENNReal.ofReal_le_ofReal hfin
      _ = M ^ (1 / r) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg hm hp.le, ENNReal.ofReal_toReal hM]

theorem pt {X R p rα sα dr ds u j : ℝ} (hX : 0 < X) (hR : 0 < R) (hp : p * rα = 1) :
    X * Real.exp (u * (p * dr * Real.log (X * (2 : ℝ) ^ (j * sα) / R) - j * ds * Real.log 2)) *
        (2 : ℝ) ^ (j * (sα + u * ds)) =
      R ^ (1 - p * (rα + u * dr)) * (X * (2 : ℝ) ^ (j * sα)) ^ (p * (rα + u * dr)) := by
  have hY : 0 < X * (2 : ℝ) ^ (j * sα) := mul_pos hX (two_rpow_pos _)
  have hl2 : Real.log (X * (2 : ℝ) ^ (j * sα)) = Real.log X + j * sα * Real.log 2 := by
    rw [Real.log_mul hX.ne' (two_rpow_pos _).ne', Real.log_rpow two_pos]
  have hl1 : Real.log (X * (2 : ℝ) ^ (j * sα) / R) =
      Real.log X + j * sα * Real.log 2 - Real.log R := by
    rw [Real.log_div hY.ne' hR.ne', hl2]
  rw [hl1, Real.rpow_def_of_pos hR, Real.rpow_def_of_pos hY, hl2, Real.rpow_def_of_pos two_pos,
    ← Real.exp_add]
  calc X * Real.exp (u * (p * dr * (Real.log X + j * sα * Real.log 2 - Real.log R) -
          j * ds * Real.log 2)) * Real.exp (Real.log 2 * (j * (sα + u * ds)))
      = Real.exp (Real.log X) * Real.exp (u * (p * dr * (Real.log X + j * sα * Real.log 2 -
          Real.log R) - j * ds * Real.log 2)) * Real.exp (Real.log 2 * (j * (sα + u * ds))) := by
        rw [Real.exp_log hX]
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        linear_combination (-(Real.log X + j * sα * Real.log 2 - Real.log R)) * hp

theorem edge {r₀ r₁ s₀ s₁ α rα sα : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (h00 : 0 ≤ r₀) (h10 : 0 ≤ r₁)
    (hrα : rα = (1 - α) * r₀ + α * r₁) (x : ℤ → ℂ) (hA : lp rα (wt sα x) ≠ ⊤)
    (f : ℂ → ℤ → ℂ)
    (hf : ∀ z j, ‖f z j‖ = ‖x j‖ * Real.exp ((z.re - α) * (1 / rα * (r₁ - r₀) *
      Real.log (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * sα) / (lp rα (wt sα x)).toReal) -
        (j : ℝ) * (s₁ - s₀) * Real.log 2)))
    (z : ℂ) (r s : ℝ) (hr : 0 ≤ r) (hrz : r = rα + (z.re - α) * (r₁ - r₀))
    (hsz : s = sα + (z.re - α) * (s₁ - s₀)) :
    lp r (wt s (f z)) ≤ lp rα (wt sα x) := by
  have hα1' : 0 < 1 - α := sub_pos.2 hα1
  have hrα0 : 0 ≤ rα := by
    rw [hrα]
    exact add_nonneg (mul_nonneg hα1'.le h00) (mul_nonneg hα0.le h10)
  by_cases hA0 : lp rα (wt sα x) = 0
  · rw [hA0]
    refine le_of_eq (lp_zero_fun hr _ fun j => ?_)
    have h1 : wt sα x j ≤ 0 := hA0 ▸ lp_coord hrα0 _ j
    have h2 : ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * sα) ≤ 0 := ENNReal.ofReal_eq_zero.1 (le_zero_iff.1 h1)
    have h3 : ‖x j‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_left h2 (two_rpow_pos _))
      (norm_nonneg _)
    show ofReal (‖f z j‖ * _) = 0
    rw [hf, h3, zero_mul, zero_mul, ENNReal.ofReal_zero]
  · by_cases hz : rα = 0
    · have e0 : r₀ = 0 := by
        have h1 : (1 - α) * r₀ ≤ 0 := by nlinarith [mul_nonneg hα0.le h10, mul_nonneg hα1'.le h00]
        exact le_antisymm (nonpos_of_mul_nonpos_right h1 hα1') h00
      have e1 : r₁ = 0 := by
        have h1 : α * r₁ ≤ 0 := by nlinarith [mul_nonneg hα0.le h10, mul_nonneg hα1'.le h00]
        exact le_antisymm (nonpos_of_mul_nonpos_right h1 hα0) h10
      have er : r = 0 := by rw [hrz, hz, e0, e1]; ring
      rw [er, lp_zero]
      refine iSup_le fun j => ?_
      refine le_trans (le_of_eq ?_) (lp_coord hrα0 (wt sα x) j)
      show ofReal (‖f z j‖ * _) = ofReal _
      congr 1
      rw [hf, e0, e1, hsz, sub_self, mul_zero, zero_mul, zero_sub, mul_assoc]
      congr 1
      rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_add]
      congr 1
      ring
    · have hrα' : 0 < rα := lt_of_le_of_ne hrα0 (Ne.symm hz)
      have hR : 0 < (lp rα (wt sα x)).toReal := ENNReal.toReal_pos hA0 hA
      have hp : 1 / rα * rα = 1 := one_div_mul_cancel hz
      have hpr : 0 ≤ 1 / rα * r := mul_nonneg (one_div_nonneg.2 hrα0) hr
      have hpt : ∀ j, wt s (f z) j ≤
          (lp rα (wt sα x)) ^ (1 - 1 / rα * r) * (wt sα x j) ^ (1 / rα * r) := by
        intro j
        by_cases hx : x j = 0
        · have : wt s (f z) j = 0 := by
            show ofReal (‖f z j‖ * _) = 0
            rw [hf, hx, norm_zero, zero_mul, zero_mul, ENNReal.ofReal_zero]
          rw [this]
          exact bot_le
        · have hX : 0 < ‖x j‖ := norm_pos_iff.2 hx
          have hY : 0 < ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * sα) := mul_pos hX (two_rpow_pos _)
          refine le_of_eq ?_
          calc wt s (f z) j = ofReal ((lp rα (wt sα x)).toReal ^ (1 - 1 / rα * r) *
                (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * sα)) ^ (1 / rα * r)) := by
                show ofReal (‖f z j‖ * _) = _
                congr 1
                rw [hf, hsz, hrz]
                exact pt hX hR hp
            _ = _ := by
                rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
                  ← ENNReal.ofReal_rpow_of_pos hR, ← ENNReal.ofReal_rpow_of_pos hY,
                  ENNReal.ofReal_toReal hA]
                rfl
      refine (lp_mono hr hpt).trans ?_
      rw [lp_smul hr]
      have hsum : lp r (fun j => (wt sα x j) ^ (1 / rα * r)) ≤
          (lp rα (wt sα x)) ^ (1 / rα * r) := by
        rcases hr.eq_or_lt with h0 | h0
        · rw [← h0, lp_zero, mul_zero, ENNReal.rpow_zero]
          refine iSup_le fun j => ?_
          rw [ENNReal.rpow_zero]
        · have e : ∀ j, ((wt sα x j) ^ (1 / rα * r)) ^ (1 / r) = (wt sα x j) ^ (1 / rα) := by
            intro j
            rw [← ENNReal.rpow_mul, mul_assoc, mul_one_div_cancel h0.ne', mul_one]
          rw [lp_ne h0.ne', tsum_congr e, ← lp_pow hz, ← ENNReal.rpow_mul]
      calc _ ≤ (lp rα (wt sα x)) ^ (1 - 1 / rα * r) * (lp rα (wt sα x)) ^ (1 / rα * r) :=
            mul_le_mul' le_rfl hsum
        _ = (lp rα (wt sα x)) := by
            rw [← ENNReal.rpow_add _ _ hA0 hA, sub_add_cancel, ENNReal.rpow_one]

theorem upper {r₀ r₁ s₀ s₁ α : ℝ} (h00 : 0 ≤ r₀) (h10 : 0 ≤ r₁)
    (hα0 : 0 < α) (hα1 : α < 1) (x : ℤ → ℂ) :
    calderonNorm (weightedSeqNorm r₀ s₀) (weightedSeqNorm r₁ s₁) α x ≤
      lp ((1 - α) * r₀ + α * r₁) (wt ((1 - α) * s₀ + α * s₁) x) := by
  obtain ⟨rα, hrα⟩ : ∃ rα, rα = (1 - α) * r₀ + α * r₁ := ⟨_, rfl⟩
  obtain ⟨sα, hsα⟩ : ∃ sα, sα = (1 - α) * s₀ + α * s₁ := ⟨_, rfl⟩
  rw [← hrα, ← hsα]
  by_cases hA : lp rα (wt sα x) = ⊤
  · rw [hA]; exact le_top
  let c : ℤ → ℝ := fun j => 1 / rα * (r₁ - r₀) *
      Real.log (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * sα) / (lp rα (wt sα x)).toReal) -
        (j : ℝ) * (s₁ - s₀) * Real.log 2
  let f : ℂ → ℤ → ℂ := fun z j => x j * Complex.exp ((z - (α : ℂ)) * (c j : ℂ))
  have hf : ∀ z j, ‖f z j‖ = ‖x j‖ * Real.exp ((z.re - α) * c j) := by
    intro z j
    show ‖x j * Complex.exp ((z - (α : ℂ)) * (c j : ℂ))‖ = _
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.sub_re, Complex.ofReal_re]
  unfold calderonNorm
  refine sInf_le ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    apply Differentiable.diffContOnCl
    exact (((differentiable_id.sub_const _).mul_const _).cexp).const_mul _
  · intro j
    refine ⟨‖x j‖ * Real.exp |c j|, fun z hz0 hz1 => ?_⟩
    rw [hf]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    calc (z.re - α) * c j ≤ |(z.re - α) * c j| := le_abs_self _
      _ = |z.re - α| * |c j| := abs_mul _ _
      _ ≤ 1 * |c j| := mul_le_mul_of_nonneg_right
          (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      _ = |c j| := one_mul _
  · intro t
    rw [w_eq h00]
    refine edge hα0 hα1 h00 h10 hrα x hA f hf _ r₀ s₀ h00 ?_ ?_
    · have : (Complex.I * (t : ℂ)).re = 0 := by simp
      rw [this, hrα]; ring
    · have : (Complex.I * (t : ℂ)).re = 0 := by simp
      rw [this, hsα]; ring
  · intro t
    rw [w_eq h10]
    refine edge hα0 hα1 h00 h10 hrα x hA f hf _ r₁ s₁ h10 ?_ ?_
    · have : (1 + Complex.I * (t : ℂ)).re = 1 := by simp
      rw [this, hrα]; ring
    · have : (1 + Complex.I * (t : ℂ)).re = 1 := by simp
      rw [this, hsα]; ring
  · funext j
    show x j * Complex.exp (((α : ℂ) - (α : ℂ)) * (c j : ℂ)) = x j
    rw [sub_self, zero_mul, Complex.exp_zero, mul_one]

theorem part1 (r₀ r₁ s₀ s₁ α : ℝ) (h00 : 0 ≤ r₀) (h01 : r₀ ≤ 1) (h10 : 0 ≤ r₁) (h11 : r₁ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x : ℤ → ℂ) :
    calderonNorm (weightedSeqNorm r₀ s₀) (weightedSeqNorm r₁ s₁) α x =
      weightedSeqNorm ((1 - α) * r₀ + α * r₁) ((1 - α) * s₀ + α * s₁) x := by
  have hr : 0 ≤ (1 - α) * r₀ + α * r₁ :=
    add_nonneg (mul_nonneg (sub_pos.2 hα1).le h00) (mul_nonneg hα0.le h10)
  rw [w_eq hr]
  exact le_antisymm (upper h00 h10 hα0 hα1 x) (lower h00 h01 h10 h11 hα0 hα1 x)

/-! ### the real method -/

theorem ri_eq (N₀ N₁ : (ℤ → ℂ) → ENNReal) (θ r : ℝ) (x : ℤ → ℂ) :
    realInterpNorm N₀ N₁ θ r x = lp r (fun n : ℤ =>
      ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) * peetreK N₀ N₁ ((2 : ℝ) ^ n) x) := rfl

theorem zpow_rpow (n : ℤ) : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_intCast 2 n).symm

theorem ri_lower {rp θ rq : ℝ} (hp0 : 0 ≤ rp) (hq0 : 0 ≤ rq) (x : ℤ → ℂ) :
    weightedSeqNorm rq θ x ≤
      realInterpNorm (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) θ rq x := by
  rw [w_eq hq0, ri_eq, ← lp_neg (fun n : ℤ => ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
    peetreK (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) ((2 : ℝ) ^ n) x)]
  refine lp_mono hq0 fun j => ?_
  have hK : ofReal ‖x j‖ ≤
      peetreK (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) ((2 : ℝ) ^ (-j)) x := by
    unfold peetreK
    refine le_sInf ?_
    rintro v ⟨x₀, x₁, hx, rfl⟩
    have a0 : ofReal ‖x₀ j‖ ≤ weightedSeqNorm rp 0 x₀ := by
      rw [w_eq hp0]
      refine le_trans (le_of_eq ?_) (lp_coord hp0 (wt 0 x₀) j)
      show _ = ofReal (‖x₀ j‖ * (2 : ℝ) ^ ((j : ℝ) * 0))
      rw [mul_zero, Real.rpow_zero, mul_one]
    have a1 : ofReal ‖x₁ j‖ ≤
        ofReal ((2 : ℝ) ^ (-j)) * weightedSeqNorm rp 1 x₁ := by
      rw [w_eq hp0]
      refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (lp_coord hp0 (wt 1 x₁) j))
      show _ = ofReal ((2 : ℝ) ^ (-j)) *
        ofReal (‖x₁ j‖ * (2 : ℝ) ^ ((j : ℝ) * 1))
      rw [← ENNReal.ofReal_mul (zpow_nonneg two_pos.le _)]
      congr 1
      have e : (2 : ℝ) ^ (-j) * (2 : ℝ) ^ ((j : ℝ) * 1) = 1 := by
        rw [zpow_rpow, ← Real.rpow_add two_pos, Int.cast_neg, mul_one, neg_add_cancel,
          Real.rpow_zero]
      calc ‖x₁ j‖ = ‖x₁ j‖ * ((2 : ℝ) ^ (-j) * (2 : ℝ) ^ ((j : ℝ) * 1)) := by rw [e, mul_one]
        _ = _ := by ring
    calc ofReal ‖x j‖ ≤ ofReal (‖x₀ j‖ + ‖x₁ j‖) := by
          rw [hx j]
          exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
      _ = ofReal ‖x₀ j‖ + ofReal ‖x₁ j‖ :=
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := add_le_add a0 a1
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hK)
  show ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * θ)) =
    ofReal ((2 : ℝ) ^ (-((-j : ℤ) : ℝ) * θ)) * ofReal ‖x j‖
  rw [← ENNReal.ofReal_mul (two_rpow_pos _).le, Int.cast_neg, neg_neg, mul_comm]

noncomputable def kr (θ : ℝ) (m : ℤ) : ℝ :=
  if 0 ≤ m then (2 : ℝ) ^ (-((m : ℝ) * θ)) else (2 : ℝ) ^ ((m : ℝ) * (1 - θ))

theorem kr_nonneg (θ : ℝ) (m : ℤ) : 0 ≤ kr θ m := by
  unfold kr
  split_ifs <;> exact (two_rpow_pos _).le

theorem kr_summable {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : Summable (kr θ) := by
  have g : ∀ c : ℝ, 0 < c → Summable fun n : ℕ => ((2 : ℝ) ^ (-c)) ^ n := fun c hc =>
    summable_geometric_of_lt_one (two_rpow_pos _).le
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hc))
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine (g θ h0).congr fun n => ?_
    unfold kr
    rw [if_pos (Int.natCast_nonneg n), Int.cast_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 1
    ring
  · refine ((g (1 - θ) (sub_pos.2 h1)).mul_left ((2 : ℝ) ^ (-(1 - θ)))).congr fun n => ?_
    unfold kr
    rw [if_neg (by omega), ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring

theorem ri_upper {rp θ rq : ℝ} (hp0 : 0 ≤ rp) (hp1 : rp ≤ 1) (hq0 : 0 ≤ rq) (hq1 : rq ≤ 1)
    (x : ℤ → ℂ) :
    realInterpNorm (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) θ rq x ≤
      (∑' m : ℤ, ofReal (kr θ m)) * weightedSeqNorm rq θ x := by
  rw [w_eq hq0, ri_eq]
  refine le_trans (lp_mono hq0 fun n => ?_)
    (young hq0 hq1 (fun m => ofReal (kr θ m)) (wt θ x))
  let x₀ : ℤ → ℂ := fun j => if 0 ≤ n + j then x j else 0
  let x₁ : ℤ → ℂ := fun j => if 0 ≤ n + j then 0 else x j
  have hK : peetreK (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) ((2 : ℝ) ^ n) x ≤
      weightedSeqNorm rp 0 x₀ + ofReal ((2 : ℝ) ^ n) * weightedSeqNorm rp 1 x₁ := by
    unfold peetreK
    refine sInf_le ⟨x₀, x₁, fun j => ?_, rfl⟩
    show x j = (if 0 ≤ n + j then x j else 0) + (if 0 ≤ n + j then 0 else x j)
    split_ifs
    · rw [add_zero]
    · rw [zero_add]
  have b0 : weightedSeqNorm rp 0 x₀ ≤ ∑' j : ℤ, wt 0 x₀ j := by
    rw [w_eq hp0, ← lp_one]
    exact lp_anti hp0 hp1 _
  have b1 : weightedSeqNorm rp 1 x₁ ≤ ∑' j : ℤ, wt 1 x₁ j := by
    rw [w_eq hp0, ← lp_one]
    exact lp_anti hp0 hp1 _
  calc ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
        peetreK (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) ((2 : ℝ) ^ n) x
      ≤ ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) * (∑' j : ℤ, wt 0 x₀ j +
          ofReal ((2 : ℝ) ^ n) * ∑' j : ℤ, wt 1 x₁ j) :=
        mul_le_mul' le_rfl (hK.trans (add_le_add b0 (mul_le_mul' le_rfl b1)))
    _ = ∑' j : ℤ, ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
          (wt 0 x₀ j + ofReal ((2 : ℝ) ^ n) * wt 1 x₁ j) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ = ∑' j : ℤ, ofReal (kr θ (n + j)) * wt θ x j := by
        refine tsum_congr fun j => ?_
        have hwt : ofReal (kr θ (n + j)) * wt θ x j =
            ofReal (kr θ (n + j) * (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * θ))) :=
          (ENNReal.ofReal_mul (kr_nonneg _ _)).symm
        rw [hwt]
        by_cases hj : 0 ≤ n + j
        · have c0 : wt 0 x₀ j = ofReal ‖x j‖ := by
            show ofReal (‖(if 0 ≤ n + j then x j else 0 : ℂ)‖ * _) = _
            rw [if_pos hj, mul_zero, Real.rpow_zero, mul_one]
          have c1 : wt 1 x₁ j = 0 := by
            show ofReal (‖(if 0 ≤ n + j then 0 else x j : ℂ)‖ * _) = _
            rw [if_pos hj, norm_zero, zero_mul, ENNReal.ofReal_zero]
          rw [c0, c1, mul_zero, add_zero, ← ENNReal.ofReal_mul (two_rpow_pos _).le]
          congr 1
          unfold kr
          rw [if_pos hj]
          have e : (2 : ℝ) ^ (-(((n + j : ℤ) : ℝ) * θ)) * (2 : ℝ) ^ ((j : ℝ) * θ) =
              (2 : ℝ) ^ (-(n : ℝ) * θ) := by
            rw [← Real.rpow_add two_pos]
            congr 1
            push_cast
            ring
          rw [← e]
          ring
        · have c0 : wt 0 x₀ j = 0 := by
            show ofReal (‖(if 0 ≤ n + j then x j else 0 : ℂ)‖ * _) = _
            rw [if_neg hj, norm_zero, zero_mul, ENNReal.ofReal_zero]
          have c1 : wt 1 x₁ j = ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * 1)) := by
            show ofReal (‖(if 0 ≤ n + j then 0 else x j : ℂ)‖ * _) = _
            rw [if_neg hj]
          rw [c0, c1, zero_add, ← ENNReal.ofReal_mul (zpow_nonneg two_pos.le _),
            ← ENNReal.ofReal_mul (two_rpow_pos _).le]
          congr 1
          unfold kr
          rw [if_neg hj]
          have e : (2 : ℝ) ^ (((n + j : ℤ) : ℝ) * (1 - θ)) * (2 : ℝ) ^ ((j : ℝ) * θ) =
              (2 : ℝ) ^ (-(n : ℝ) * θ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ ((j : ℝ) * 1)) := by
            rw [zpow_rpow, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
              ← Real.rpow_add two_pos]
            congr 1
            push_cast
            ring
          calc _ = ‖x j‖ * ((2 : ℝ) ^ (-(n : ℝ) * θ) *
                ((2 : ℝ) ^ n * (2 : ℝ) ^ ((j : ℝ) * 1))) := by ring
            _ = _ := by rw [← e]; ring

theorem const_exists {K : ℝ≥0∞} (hK : K ≠ ⊤) : ∃ C : ℝ, 0 < C ∧ K ≤ ofReal C := by
  refine ⟨K.toReal + 1, add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos, ?_⟩
  calc K = ofReal K.toReal := (ENNReal.ofReal_toReal hK).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

theorem part2 (r_p θ r_q : ℝ) (hp0 : 0 ≤ r_p) (hp1 : r_p ≤ 1) (h0 : 0 < θ) (h1 : θ < 1)
    (hq0 : 0 ≤ r_q) (hq1 : r_q ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℤ → ℂ,
      weightedSeqNorm r_q θ x ≤
        realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ r_q x ∧
      realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ r_q x ≤
        ofReal C * weightedSeqNorm r_q θ x := by
  obtain ⟨C, hC, hKC⟩ := const_exists (kr_summable h0 h1).tsum_ofReal_ne_top
  exact ⟨C, hC, fun x => ⟨ri_lower hp0 hq0 x,
    (ri_upper hp0 hp1 hq0 hq1 x).trans (mul_le_mul' hKC le_rfl)⟩⟩

/-! ### the mixed iteration -/

noncomputable abbrev RI (p : ℝ) := realInterpNorm (weightedSeqNorm p 0) (weightedSeqNorm p 1)

noncomputable abbrev CM (p θ₀ θ₁ α r₀ : ℝ) (x : ℤ → ℂ) : ENNReal :=
  calderonNorm (RI p θ₀ r₀) (calderonNorm (weightedSeqNorm p 0) (weightedSeqNorm p 1) θ₁) α x

theorem mixed (r_p θ₀ θ₁ α r₀ : ℝ) (hp0 : 0 ≤ r_p) (hp1 : r_p ≤ 1) (h00 : 0 < θ₀) (h01 : θ₀ < 1)
    (h10 : 0 < θ₁) (h11 : θ₁ < 1) (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r₀) (hr1 : r₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℤ → ℂ,
      weightedSeqNorm ((1 - α) * r₀ + α * r_p) ((1 - α) * θ₀ + α * θ₁) x ≤
        CM r_p θ₀ θ₁ α r₀ x ∧
      CM r_p θ₀ θ₁ α r₀ x ≤
        ofReal C *
          weightedSeqNorm ((1 - α) * r₀ + α * r_p) ((1 - α) * θ₀ + α * θ₁) x := by
  obtain ⟨C, hC, H⟩ := part2 r_p θ₀ r₀ hp0 hp1 h00 h01 hr0.le hr1
  have hB : ∀ y, calderonNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₁ y =
      weightedSeqNorm r_p θ₁ y := by
    intro y
    rw [part1 r_p r_p 0 1 θ₁ hp0 hp1 hp0 hp1 h10 h11 y,
      show (1 - θ₁) * r_p + θ₁ * r_p = r_p by ring, show (1 - θ₁) * 0 + θ₁ * 1 = θ₁ by ring]
  have hP := part1 r₀ r_p θ₀ θ₁ α hr0.le hr1 hp0 hp1 hα0 hα1
  have hC1 : (1 : ℝ≥0∞) ≤ ofReal (C + 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hC.le)
  refine ⟨C + 1, add_pos hC one_pos, fun x => ⟨?_, ?_⟩⟩
  · unfold CM
    rw [← hP]
    refine le_trans (cal_mono one_ne_zero ENNReal.one_ne_top (fun y => ?_) (fun y => ?_) α x)
      (le_of_eq (one_mul _))
    · rw [one_mul]; exact (H y).1
    · rw [one_mul, hB]
  · unfold CM
    rw [← hP]
    refine cal_mono (ENNReal.ofReal_pos.2 (add_pos hC one_pos)).ne' ENNReal.ofReal_ne_top
      (fun y => ?_) (fun y => ?_) α x
    · exact (H y).2.trans (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) le_rfl)
    · rw [hB]
      exact le_mul_of_one_le_left bot_le hC1

theorem w_anti {r r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r') (s : ℝ) (x : ℤ → ℂ) :
    weightedSeqNorm r s x ≤ weightedSeqNorm r' s x := by
  rw [w_eq hr, w_eq (hr.trans h)]
  exact lp_anti hr h _

theorem part3 (r_p θ₀ θ₁ α r₀ : ℝ) (hp0 : 0 ≤ r_p) (hp1 : r_p ≤ 1) (h00 : 0 < θ₀) (h01 : θ₀ < 1)
    (h10 : 0 < θ₁) (h11 : θ₁ < 1) (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r₀) (hr1 : r₀ ≤ 1) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
      ofReal c₁ *
          weightedSeqNorm ((1 - α) * r₀ + α * r_p) ((1 - α) * θ₀ + α * θ₁) x ≤
        CM r_p θ₀ θ₁ α r₀ x ∧
      CM r_p θ₀ θ₁ α r₀ x ≤
        ofReal c₂ *
          weightedSeqNorm ((1 - α) * r₀ + α * r_p) ((1 - α) * θ₀ + α * θ₁) x) ∧
    (∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ x : ℤ → ℂ,
      ofReal d₁ * RI r_p
          ((1 - α) * θ₀ + α * θ₁) ((1 - α) * r₀) x ≤
        CM r_p θ₀ θ₁ α r₀ x ∧
      CM r_p θ₀ θ₁ α r₀ x ≤
        ofReal d₂ * RI r_p
          ((1 - α) * θ₀ + α * θ₁) ((1 - α) * r₀ + α) x) := by
  obtain ⟨C, hC, H⟩ := mixed r_p θ₀ θ₁ α r₀ hp0 hp1 h00 h01 h10 h11 hα0 hα1 hr0 hr1
  have hα1' : 0 < 1 - α := sub_pos.2 hα1
  have t0 : 0 < (1 - α) * θ₀ + α * θ₁ := add_pos (mul_pos hα1' h00) (mul_pos hα0 h10)
  have t1 : (1 - α) * θ₀ + α * θ₁ < 1 := by
    nlinarith [mul_lt_mul_of_pos_left h01 hα1', mul_lt_mul_of_pos_left h11 hα0]
  have q0 : 0 ≤ (1 - α) * r₀ := mul_nonneg hα1'.le hr0.le
  have q1 : (1 - α) * r₀ ≤ 1 - α := by
    simpa using mul_le_mul_of_nonneg_left hr1 hα1'.le
  have q2 : α * r_p ≤ α := by simpa using mul_le_mul_of_nonneg_left hp1 hα0.le
  have q3 : 0 ≤ α * r_p := mul_nonneg hα0.le hp0
  obtain ⟨C', hC', H'⟩ := part2 r_p ((1 - α) * θ₀ + α * θ₁) ((1 - α) * r₀) hp0 hp1 t0 t1 q0
    (by linarith)
  refine ⟨⟨1, C, one_pos, hC, fun x => ⟨?_, (H x).2⟩⟩, ⟨C'⁻¹, C, inv_pos.2 hC', hC, fun x => ⟨?_, ?_⟩⟩⟩
  · rw [ENNReal.ofReal_one, one_mul]
    exact (H x).1
  · rw [ENNReal.ofReal_inv_of_pos hC', ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hC').ne'
      ENNReal.ofReal_ne_top]
    refine (H' x).2.trans (mul_le_mul' le_rfl ?_)
    exact (w_anti q0 (by linarith) _ x).trans (H x).1
  · refine (H x).2.trans (mul_le_mul' le_rfl ?_)
    exact (w_anti (by linarith) (by linarith) _ x).trans (ri_lower hp0 (by linarith) x)

/-! ### test sequences -/

noncomputable def tst (θ : ℝ) (N : ℕ) (j : ℤ) : ℂ :=
  if j ∈ Finset.Ico (0 : ℤ) N then (((2 : ℝ) ^ (-((j : ℝ) * θ)) : ℝ) : ℂ) else 0

theorem wt_tst (θ : ℝ) (N : ℕ) (j : ℤ) :
    wt θ (tst θ N) j = if j ∈ Finset.Ico (0 : ℤ) N then 1 else 0 := by
  unfold wt tst
  by_cases h : j ∈ Finset.Ico (0 : ℤ) N
  · rw [if_pos h, if_pos h, Complex.norm_real, Real.norm_of_nonneg (two_rpow_pos _).le,
      ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  · rw [if_neg h, if_neg h, norm_zero, zero_mul, ENNReal.ofReal_zero]

theorem w_tst {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) {N : ℕ} (hN : 0 < N) :
    weightedSeqNorm r θ (tst θ N) = ofReal ((N : ℝ) ^ r) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [w_eq hr, show wt θ (tst θ N) = fun j => if j ∈ Finset.Ico (0 : ℤ) N then 1 else 0 from
    funext (wt_tst θ N)]
  rcases hr.eq_or_lt with h | h
  · rw [← h, lp_zero, Real.rpow_zero, ENNReal.ofReal_one]
    refine le_antisymm (iSup_le fun j => ?_) ?_
    · split_ifs
      · exact le_rfl
      · exact zero_le_one
    · refine le_trans (le_of_eq ?_)
        (le_iSup (fun j : ℤ => if j ∈ Finset.Ico (0 : ℤ) N then (1 : ℝ≥0∞) else 0) 0)
      exact (if_pos (Finset.mem_Ico.2 ⟨le_rfl, by exact_mod_cast hN⟩)).symm
  · rw [lp_ne h.ne', ← ENNReal.ofReal_rpow_of_pos hN', ENNReal.ofReal_natCast]
    congr 1
    rw [tsum_eq_sum (s := Finset.Ico (0 : ℤ) N) (fun j hj => by
      rw [if_neg hj, ENNReal.zero_rpow_of_pos (one_div_pos.2 h)])]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) (fun j hj => by
      rw [if_pos hj, ENNReal.one_rpow])]
    simp

theorem compare {r r' c : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (θ : ℝ) (hc : 0 < c)
    (H : ∀ x : ℤ → ℂ, weightedSeqNorm r θ x ≤ ofReal c * weightedSeqNorm r' θ x) :
    r ≤ r' := by
  by_contra hlt
  have hd : 0 < r - r' := sub_pos.2 (not_le.1 hlt)
  obtain ⟨N, hN⟩ := exists_nat_gt (c ^ (1 / (r - r')))
  have hcp : 0 < c ^ (1 / (r - r')) := Real.rpow_pos_of_pos hc _
  have hN0 : (0 : ℝ) < N := hcp.trans hN
  have h1 := H (tst θ N)
  rw [w_tst hr θ (Nat.cast_pos.1 hN0), w_tst hr' θ (Nat.cast_pos.1 hN0),
    ← ENNReal.ofReal_mul hc.le, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hc.le (Real.rpow_nonneg hN0.le _))] at h1
  have h2 : (N : ℝ) ^ (r - r') * (N : ℝ) ^ r' = (N : ℝ) ^ r := by
    rw [← Real.rpow_add hN0, sub_add_cancel]
  have h3 : (N : ℝ) ^ (r - r') ≤ c := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hN0 r')
    rw [h2]
    exact h1
  have h4 : c < (N : ℝ) ^ (r - r') := by
    calc c = (c ^ (1 / (r - r'))) ^ (r - r') := by
          rw [← Real.rpow_mul hc.le, one_div_mul_cancel hd.ne', Real.rpow_one]
      _ < _ := Real.rpow_lt_rpow hcp.le hN hd
  exact absurd h3 (not_le.2 h4)

theorem expo_unique (r_p θ₀ θ₁ α r₀ r : ℝ) (hp0 : 0 ≤ r_p) (hp1 : r_p ≤ 1) (h00 : 0 < θ₀)
    (h01 : θ₀ < 1) (h10 : 0 < θ₁) (h11 : θ₁ < 1) (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r₀)
    (hr1 : r₀ ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (H : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
      ofReal c₁ * RI r_p
          ((1 - α) * θ₀ + α * θ₁) r x ≤
        CM r_p θ₀ θ₁ α r₀ x ∧
      CM r_p θ₀ θ₁ α r₀ x ≤
        ofReal c₂ * RI r_p
          ((1 - α) * θ₀ + α * θ₁) r x) :
    r = (1 - α) * r₀ + α * r_p := by
  obtain ⟨c₁, c₂, hc1, hc2, H⟩ := H
  obtain ⟨C, hC, hm⟩ := mixed r_p θ₀ θ₁ α r₀ hp0 hp1 h00 h01 h10 h11 hα0 hα1 hr0 hr1
  have hα1' : 0 < 1 - α := sub_pos.2 hα1
  have t0 : 0 < (1 - α) * θ₀ + α * θ₁ := add_pos (mul_pos hα1' h00) (mul_pos hα0 h10)
  have t1 : (1 - α) * θ₀ + α * θ₁ < 1 := by
    nlinarith [mul_lt_mul_of_pos_left h01 hα1', mul_lt_mul_of_pos_left h11 hα0]
  have q0 : 0 ≤ (1 - α) * r₀ + α * r_p :=
    add_nonneg (mul_nonneg hα1'.le hr0.le) (mul_nonneg hα0.le hp0)
  obtain ⟨C', hC', H'⟩ := part2 r_p ((1 - α) * θ₀ + α * θ₁) r hp0 hp1 t0 t1 hr hr'
  refine le_antisymm (compare hr q0 ((1 - α) * θ₀ + α * θ₁) (mul_pos (inv_pos.2 hc1) hC) fun x => ?_)
    (compare q0 hr ((1 - α) * θ₀ + α * θ₁) (mul_pos hc2 hC') fun x => ?_)
  · rw [ENNReal.ofReal_mul (inv_pos.2 hc1).le, mul_assoc, ENNReal.ofReal_inv_of_pos hc1]
    have e := (mul_le_mul' le_rfl (H' x).1).trans ((H x).1.trans (hm x).2)
    have hne : ofReal c₁ ≠ 0 := (ENNReal.ofReal_pos.2 hc1).ne'
    calc weightedSeqNorm r ((1 - α) * θ₀ + α * θ₁) x
        = (ofReal c₁)⁻¹ * (ofReal c₁ *
            weightedSeqNorm r ((1 - α) * θ₀ + α * θ₁) x) :=
          (ENNReal.inv_mul_cancel_left hne ENNReal.ofReal_ne_top).symm
      _ ≤ _ := mul_le_mul' le_rfl e
  · rw [ENNReal.ofReal_mul hc2.le, mul_assoc]
    exact (hm x).1.trans ((H x).2.trans (mul_le_mul' le_rfl (H' x).2))

end OMA.Interp

theorem OMA.solution : type_of% @OMA.S_mo_509459.main := by
  refine ⟨OMA.Interp.part1, OMA.Interp.part2, ?_, ?_⟩
  · intro r_p θ₀ θ₁ α r₀ hp0 hp1 h00 h01 h10 h11 hα0 hα1 hr0 hr1
    exact OMA.Interp.part3 r_p θ₀ θ₁ α r₀ hp0 hp1 h00 h01 h10 h11 hα0 hα1 hr0 hr1
  · intro θ₀ θ₁ α r₀ h00 h01 h10 h11 hα0 hα1 hr0 hr1
    refine ⟨?_, ?_⟩
    · intro r_p hp0 hp1 hne E₀ E₁ H
      have h := OMA.Interp.expo_unique r_p θ₀ θ₁ α r₀ r₀ hp0 hp1 h00 h01 h10 h11 hα0 hα1 hr0 hr1
        hr0.le hr1 H
      apply hne
      have h2 : α * (r_p - r₀) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hα0.ne'
      · linarith
    · rintro ⟨r, hr, hr', H⟩
      have a0 := OMA.Interp.expo_unique 0 θ₀ θ₁ α r₀ r le_rfl zero_le_one h00 h01 h10 h11 hα0 hα1
        hr0 hr1 hr hr' (H 0 le_rfl zero_le_one)
      have a1 := OMA.Interp.expo_unique 1 θ₀ θ₁ α r₀ r zero_le_one le_rfl h00 h01 h10 h11 hα0 hα1
        hr0 hr1 hr hr' (H 1 zero_le_one le_rfl)
      linarith
