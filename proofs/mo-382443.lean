import OMAStatements.S_mo_382443

namespace OMA.S_mo_382443

open MeasureTheory Set
open scoped ENNReal BigOperators

lemma ball_subset_domain (k : ℕ) (c : coordinateDomain k) (r : ℝ) :
    ball k c r ⊆ coordinateDomain k :=
  fun x hx => (show x ∈ coordinateDomain k ∧ ‖x - c.val‖ ≤ r from hx).1

lemma mem_ball_iff' {k : ℕ} (c : coordinateDomain k) {r : ℝ} (hr : 0 < r)
    (x : Coordinates k) :
    x ∈ ball k c r ↔ x ∈ coordinateDomain k ∧ ∀ j, |x j - c.val j| ≤ r := by
  show (x ∈ coordinateDomain k ∧ ‖x - c.val‖ ≤ r) ↔ _
  rw [pi_norm_le_iff_of_nonneg hr.le]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- Lower corner of the box containing the ball. -/
noncomputable def lo (k : ℕ) (c : coordinateDomain k) (r : ℝ) (j : Fin k ⊕ Fin k) : ℝ :=
  Sum.elim (fun i => max 0 (c.val (Sum.inl i) - r)) (fun i => c.val (Sum.inr i) - r) j

/-- Upper corner of the box containing the ball. -/
noncomputable def hi (k : ℕ) (c : coordinateDomain k) (r : ℝ) (j : Fin k ⊕ Fin k) : ℝ :=
  c.val j + r

lemma ball_subset_Icc {k : ℕ} (c : coordinateDomain k) {r : ℝ} (hr : 0 < r) :
    ball k c r ⊆ Icc (lo k c r) (hi k c r) := by
  intro x hx
  rw [mem_ball_iff' c hr] at hx
  obtain ⟨hD, hb⟩ := hx
  have hD' : ∀ i : Fin k, 0 ≤ x (Sum.inl i) ∧ (x (Sum.inl i) = 0 → 0 ≤ x (Sum.inr i)) := hD
  rw [Set.mem_Icc]
  constructor
  · rw [Pi.le_def]
    intro j
    rcases j with i | i
    · have h := abs_le.1 (hb (Sum.inl i))
      show max 0 (c.val (Sum.inl i) - r) ≤ x (Sum.inl i)
      exact max_le (hD' i).1 (by linarith [h.1])
    · have h := abs_le.1 (hb (Sum.inr i))
      show c.val (Sum.inr i) - r ≤ x (Sum.inr i)
      linarith [h.1]
  · rw [Pi.le_def]
    intro j
    have h := abs_le.1 (hb j)
    show x j ≤ c.val j + r
    linarith [h.2]

lemma Icc_diff_ball_subset {k : ℕ} (c : coordinateDomain k) {r : ℝ} (hr : 0 < r) :
    Icc (lo k c r) (hi k c r) \ ball k c r ⊆
      ⋃ i : Fin k, {x : Coordinates k | x (Sum.inl i) = 0} := by
  intro x hx
  obtain ⟨hx, hnb⟩ := hx
  rw [Set.mem_Icc] at hx
  obtain ⟨h1, h2⟩ := hx
  rw [Pi.le_def] at h1 h2
  by_contra hne
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists] at hne
  apply hnb
  rw [mem_ball_iff' c hr]
  have hD : ∀ i : Fin k, 0 ≤ x (Sum.inl i) ∧ (x (Sum.inl i) = 0 → 0 ≤ x (Sum.inr i)) := by
    intro i
    have a : max 0 (c.val (Sum.inl i) - r) ≤ x (Sum.inl i) := h1 (Sum.inl i)
    exact ⟨le_trans (le_max_left _ _) a, fun h0 => absurd h0 (hne i)⟩
  refine ⟨hD, ?_⟩
  intro j
  rw [abs_le]
  rcases j with i | i
  · have a : max 0 (c.val (Sum.inl i) - r) ≤ x (Sum.inl i) := h1 (Sum.inl i)
    have b : x (Sum.inl i) ≤ c.val (Sum.inl i) + r := h2 (Sum.inl i)
    have a' := le_trans (le_max_right _ _) a
    constructor <;> linarith
  · have a : c.val (Sum.inr i) - r ≤ x (Sum.inr i) := h1 (Sum.inr i)
    have b : x (Sum.inr i) ≤ c.val (Sum.inr i) + r := h2 (Sum.inr i)
    constructor <;> linarith

lemma null_hyper {k : ℕ} (i : Fin k) :
    volume {x : Coordinates k | x (Sum.inl i) = 0} = 0 :=
  Measure.pi_hyperplane (fun _ : Fin k ⊕ Fin k => (volume : Measure ℝ)) (Sum.inl i) (0 : ℝ)

lemma vol_ball_eq_Icc {k : ℕ} (c : coordinateDomain k) {r : ℝ} (hr : 0 < r) :
    volume (ball k c r) = volume (Icc (lo k c r) (hi k c r)) := by
  apply measure_congr
  rw [ae_eq_set]
  constructor
  · rw [Set.diff_eq_empty.2 (ball_subset_Icc c hr)]
    exact measure_empty
  · exact measure_mono_null (Icc_diff_ball_subset c hr)
      (measure_iUnion_null fun i => null_hyper i)

lemma vol_Icc {k : ℕ} (c : coordinateDomain k) {r : ℝ} (hr : 0 < r) :
    volume (Icc (lo k c r) (hi k c r)) =
      ENNReal.ofReal (2 * r) ^ k *
        ∏ i : Fin k, ENNReal.ofReal (r + min r (c.val (Sum.inl i))) := by
  have hcD : ∀ j : Fin k, 0 ≤ c.val (Sum.inl j) ∧
      (c.val (Sum.inl j) = 0 → 0 ≤ c.val (Sum.inr j)) := c.2
  have h1 : ∀ i : Fin k, ENNReal.ofReal (hi k c r (Sum.inl i) - lo k c r (Sum.inl i)) =
      ENNReal.ofReal (r + min r (c.val (Sum.inl i))) := by
    intro i
    congr 1
    have hc : 0 ≤ c.val (Sum.inl i) := (hcD i).1
    show c.val (Sum.inl i) + r - max 0 (c.val (Sum.inl i) - r) = r + min r (c.val (Sum.inl i))
    rcases le_total (c.val (Sum.inl i)) r with h | h
    · rw [max_eq_left (by linarith), min_eq_right h]
      ring
    · rw [max_eq_right (by linarith), min_eq_left h]
      ring
  have h2 : ∀ i : Fin k, ENNReal.ofReal (hi k c r (Sum.inr i) - lo k c r (Sum.inr i)) =
      ENNReal.ofReal (2 * r) := by
    intro i
    congr 1
    show c.val (Sum.inr i) + r - (c.val (Sum.inr i) - r) = 2 * r
    ring
  rw [Real.volume_Icc_pi, Fintype.prod_sum_type]
  simp only [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma thurston_ball {k : ℕ} (scale : ℝ≥0∞) (c : coordinateDomain k) {r : ℝ} (hr : 0 < r) :
    thurstonMeasure k scale (ball k c r) =
      scale * (ENNReal.ofReal (2 * r) ^ k *
        ∏ i : Fin k, ENNReal.ofReal (r + min r (c.val (Sum.inl i)))) := by
  unfold thurstonMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_eq_self _ (ball_subset_domain k c r),
    vol_ball_eq_Icc c hr, vol_Icc c hr]

theorem mainProof : type_of% @main := by
  intro k scale center r _ _ hr
  refine ⟨by rw [thurston_ball scale center hr]; ring, ?_⟩
  rw [thurston_ball scale center hr, thurston_ball scale (zeroCenter k) one_pos]
  have hz : ∀ i : Fin k,
      ENNReal.ofReal (1 + min 1 ((zeroCenter k).val (Sum.inl i))) = 1 := by
    intro i
    show ENNReal.ofReal (1 + min 1 (0 : ℝ)) = 1
    rw [min_eq_right zero_le_one, add_zero, ENNReal.ofReal_one]
  simp only [hz, Finset.prod_const_one, mul_one]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
  ring

end OMA.S_mo_382443

theorem OMA.solution : type_of% @OMA.S_mo_382443.main := OMA.S_mo_382443.mainProof
