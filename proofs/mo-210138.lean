import OMAStatements.S_mo_210138
import Mathlib

namespace OMA.mo_210138_proof

open MeasureTheory ProbabilityTheory OMA.S_mo_210138
open scoped BigOperators

/-! ## Arithmetic of a single corner -/

theorem key1 (I J W : ℕ) : min I J + (W + (I - J) - (W + (J - I))) = I := by
  rcases le_total I J with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

theorem key2 (I J W : ℕ) : min I J + (W + (J - I) - (W + (I - J))) = J := by
  rcases le_total I J with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

theorem key3 (I J W : ℕ) : min (W + (I - J)) (W + (J - I)) = W := by
  rcases le_total I J with h | h
  · rw [min_eq_left (show W + (I - J) ≤ W + (J - I) by omega)]; omega
  · rw [min_eq_right (show W + (J - I) ≤ W + (I - J) by omega)]; omega

theorem key4 (I J W : ℕ) :
    (W + (I - J)) + (W + (J - I)) + 2 * min I J = I + J + 2 * W := by
  rcases le_total I J with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

theorem key5 (g I J W : ℕ) : max (g + J) (g + I) + W = g + J + (W + (I - J)) := by
  rcases le_total I J with h | h
  · rw [max_eq_left (show g + I ≤ g + J by omega)]; omega
  · rw [max_eq_right (show g + J ≤ g + I by omega)]; omega

theorem key6 (g I J W : ℕ) : max (g + J) (g + I) + W = g + I + (W + (J - I)) := by
  rcases le_total I J with h | h
  · rw [max_eq_left (show g + I ≤ g + J by omega)]; omega
  · rw [max_eq_right (show g + J ≤ g + I by omega)]; omega

theorem sum_upd {ι : Type*} [Fintype ι] [DecidableEq ι] (g h : ι → ℕ) (a : ι)
    (hga : ∀ x, x ≠ a → h x = g x) : (∑ x, h x) + g a = (∑ x, g x) + h a := by
  rw [← Finset.add_sum_erase Finset.univ h (Finset.mem_univ a),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a),
    Finset.sum_congr rfl (fun x hx => hga x (Finset.ne_of_mem_erase hx))]
  ring

section sweep

variable {m n : ℕ}

/-! ## The corner flip

At cell `(a, b)` the slot `inl a` holds the horizontal increment `I` below the cell, the slot
`inr (inl b)` holds the vertical increment `J` left of the cell and the interior slot holds the
cell weight `W`. The flip replaces them by the two increments above / right of the cell and
by `min I J`. It is an involution and preserves `I + J + 2 W`. -/

def cornerFlip (a b : ℕ) (w : Weights m n) : Slot m n → ℕ
  | .inl a' => if (a' : ℕ) = a then
      OMA.S_mo_210138.interior w a b + (axisH w a - axisV w b) else w (.inl a')
  | .inr (.inl b') => if (b' : ℕ) = b then
      OMA.S_mo_210138.interior w a b + (axisV w b - axisH w a) else w (.inr (.inl b'))
  | .inr (.inr p) => if (p.1 : ℕ) = a ∧ (p.2 : ℕ) = b then
      min (axisH w a) (axisV w b) else w (.inr (.inr p))

theorem axisH_cf (a b a' : ℕ) (w : Weights m n) (ha : a < m) :
    axisH (cornerFlip a b w) a' =
      if a' = a then OMA.S_mo_210138.interior w a b + (axisH w a - axisV w b)
      else axisH w a' := by
  by_cases h : a' < m
  · have e1 : axisH (cornerFlip a b w) a' = cornerFlip a b w (.inl ⟨a', h⟩) := by
      unfold axisH; rw [dif_pos h]
    have e2 : axisH w a' = w (.inl ⟨a', h⟩) := by
      unfold axisH; rw [dif_pos h]
    rw [e1, e2]
    all_goals rfl
  · have e1 : axisH (cornerFlip a b w) a' = 0 := by
      unfold axisH; rw [dif_neg h]
    have e2 : axisH w a' = 0 := by
      unfold axisH; rw [dif_neg h]
    have hne : a' ≠ a := by omega
    rw [e1, if_neg hne, e2]

theorem axisV_cf (a b b' : ℕ) (w : Weights m n) (hb : b < n) :
    axisV (cornerFlip a b w) b' =
      if b' = b then OMA.S_mo_210138.interior w a b + (axisV w b - axisH w a)
      else axisV w b' := by
  by_cases h : b' < n
  · have e1 : axisV (cornerFlip a b w) b' = cornerFlip a b w (.inr (.inl ⟨b', h⟩)) := by
      unfold axisV; rw [dif_pos h]
    have e2 : axisV w b' = w (.inr (.inl ⟨b', h⟩)) := by
      unfold axisV; rw [dif_pos h]
    rw [e1, e2]
    all_goals rfl
  · have e1 : axisV (cornerFlip a b w) b' = 0 := by
      unfold axisV; rw [dif_neg h]
    have e2 : axisV w b' = 0 := by
      unfold axisV; rw [dif_neg h]
    have hne : b' ≠ b := by omega
    rw [e1, if_neg hne, e2]

theorem interior_cf (a b a' b' : ℕ) (w : Weights m n) (ha : a < m) (hb : b < n) :
    OMA.S_mo_210138.interior (cornerFlip a b w) a' b' =
      if a' = a ∧ b' = b then min (axisH w a) (axisV w b)
      else OMA.S_mo_210138.interior w a' b' := by
  by_cases h1 : a' < m
  · by_cases h2 : b' < n
    · have e1 : OMA.S_mo_210138.interior (cornerFlip a b w) a' b' =
          cornerFlip a b w (.inr (.inr (⟨a', h1⟩, ⟨b', h2⟩))) := by
        unfold OMA.S_mo_210138.interior; rw [dif_pos h1, dif_pos h2]
      have e2 : OMA.S_mo_210138.interior w a' b' = w (.inr (.inr (⟨a', h1⟩, ⟨b', h2⟩))) := by
        unfold OMA.S_mo_210138.interior; rw [dif_pos h1, dif_pos h2]
      rw [e1, e2]
      all_goals rfl
    · have e1 : OMA.S_mo_210138.interior (cornerFlip a b w) a' b' = 0 := by
        unfold OMA.S_mo_210138.interior; rw [dif_pos h1, dif_neg h2]
      have e2 : OMA.S_mo_210138.interior w a' b' = 0 := by
        unfold OMA.S_mo_210138.interior; rw [dif_pos h1, dif_neg h2]
      rw [e1, e2, if_neg (show ¬ (a' = a ∧ b' = b) by omega)]
  · have e1 : OMA.S_mo_210138.interior (cornerFlip a b w) a' b' = 0 := by
      unfold OMA.S_mo_210138.interior; rw [dif_neg h1]
    have e2 : OMA.S_mo_210138.interior w a' b' = 0 := by
      unfold OMA.S_mo_210138.interior; rw [dif_neg h1]
    rw [e1, e2, if_neg (show ¬ (a' = a ∧ b' = b) by omega)]

theorem cf_cf (a b : ℕ) (ha : a < m) (hb : b < n) (w : Weights m n) :
    cornerFlip a b (cornerFlip a b w) = w := by
  funext s
  rcases s with a' | b' | ⟨a', b'⟩
  · show (if (a' : ℕ) = a then
        OMA.S_mo_210138.interior (cornerFlip a b w) a b +
          (axisH (cornerFlip a b w) a - axisV (cornerFlip a b w) b)
        else cornerFlip a b w (.inl a')) = w (.inl a')
    rw [interior_cf a b a b w ha hb, axisH_cf a b a w ha, axisV_cf a b b w hb,
      if_pos (⟨rfl, rfl⟩ : a = a ∧ b = b), if_pos (rfl : a = a), if_pos (rfl : b = b)]
    by_cases h : (a' : ℕ) = a
    · rw [if_pos h, key1]
      subst h
      unfold axisH
      rw [dif_pos a'.isLt]
      all_goals rfl
    · rw [if_neg h]
      exact if_neg h
  · show (if (b' : ℕ) = b then
        OMA.S_mo_210138.interior (cornerFlip a b w) a b +
          (axisV (cornerFlip a b w) b - axisH (cornerFlip a b w) a)
        else cornerFlip a b w (.inr (.inl b'))) = w (.inr (.inl b'))
    rw [interior_cf a b a b w ha hb, axisH_cf a b a w ha, axisV_cf a b b w hb,
      if_pos (⟨rfl, rfl⟩ : a = a ∧ b = b), if_pos (rfl : a = a), if_pos (rfl : b = b)]
    by_cases h : (b' : ℕ) = b
    · rw [if_pos h, key2]
      subst h
      unfold axisV
      rw [dif_pos b'.isLt]
      all_goals rfl
    · rw [if_neg h]
      exact if_neg h
  · show (if (a' : ℕ) = a ∧ (b' : ℕ) = b then
        min (axisH (cornerFlip a b w) a) (axisV (cornerFlip a b w) b)
        else cornerFlip a b w (.inr (.inr (a', b')))) = w (.inr (.inr (a', b')))
    rw [axisH_cf a b a w ha, axisV_cf a b b w hb, if_pos (rfl : a = a), if_pos (rfl : b = b)]
    by_cases h : (a' : ℕ) = a ∧ (b' : ℕ) = b
    · rw [if_pos h, key3]
      obtain ⟨h1, h2⟩ := h
      subst h1
      subst h2
      unfold OMA.S_mo_210138.interior
      rw [dif_pos a'.isLt, dif_pos b'.isLt]
      all_goals rfl
    · rw [if_neg h]
      exact if_neg h

/-! ## Weights of single configurations -/

noncomputable def slotCoef : Slot m n → ENNReal
  | .inl _ => ENNReal.ofReal (1 / 2)
  | .inr (.inl _) => ENNReal.ofReal (1 / 2)
  | .inr (.inr _) => ENNReal.ofReal (3 / 4)

def slotExpo : Slot m n → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem boundary_coe : ((boundaryProb : unitInterval) : ℝ) = 1 / 2 := rfl

theorem bulk_coe : ((bulkProb : unitInterval) : ℝ) = 3 / 4 := rfl

theorem boundary_ne_zero : boundaryProb ≠ 0 := by
  intro h
  have h2 : ((boundaryProb : unitInterval) : ℝ) = 1 / 2 := rfl
  rw [h] at h2
  norm_num at h2

theorem bulk_ne_zero : bulkProb ≠ 0 := by
  intro h
  have h2 : ((bulkProb : unitInterval) : ℝ) = 3 / 4 := rfl
  rw [h] at h2
  norm_num at h2

instance siteLaw_isProb (s : Slot m n) : IsProbabilityMeasure (siteLaw s) := by
  rcases s with a | b | p
  · show IsProbabilityMeasure (geometricMeasure boundaryProb)
    infer_instance
  · show IsProbabilityMeasure (geometricMeasure boundaryProb)
    infer_instance
  · show IsProbabilityMeasure (geometricMeasure bulkProb)
    infer_instance

theorem bdry_single (k : ℕ) :
    geometricMeasure boundaryProb {k} = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) ^ (1 * k) := by
  rw [geometricMeasure_singleton boundary_ne_zero, one_mul,
    ← ENNReal.ofReal_pow (show (0 : ℝ) ≤ 1 / 2 by norm_num),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 2 by norm_num), boundary_coe]
  congr 1
  ring

theorem bulk_single (k : ℕ) :
    geometricMeasure bulkProb {k} = ENNReal.ofReal (3 / 4) * ENNReal.ofReal (1 / 2) ^ (2 * k) := by
  rw [geometricMeasure_singleton bulk_ne_zero,
    ← ENNReal.ofReal_pow (show (0 : ℝ) ≤ 1 / 2 by norm_num),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 3 / 4 by norm_num), bulk_coe]
  congr 1
  rw [pow_mul]
  ring

theorem siteLaw_single (s : Slot m n) (k : ℕ) :
    siteLaw s {k} = slotCoef s * ENNReal.ofReal (1 / 2) ^ (slotExpo s * k) := by
  rcases s with a | b | p
  · exact bdry_single k
  · exact bdry_single k
  · exact bulk_single k

theorem rect_single (w : Weights m n) :
    rectangleLaw m n {w} = (∏ s : Slot m n, slotCoef s) *
      ENNReal.ofReal (1 / 2) ^ (∑ s : Slot m n, slotExpo s * w s) := by
  rw [rectangleLaw, Measure.pi_singleton]
  simp_rw [siteLaw_single]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem E_split (w : Weights m n) :
    ∑ s, slotExpo s * w s =
      ∑ a, w (.inl a) + ∑ b, w (.inr (.inl b)) + 2 * ∑ p, w (.inr (.inr p)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.mul_sum]
  simp only [slotExpo, one_mul]
  ring

theorem cf_inl_ne (a b : ℕ) (w : Weights m n) (x : Fin m) (h : (x : ℕ) ≠ a) :
    cornerFlip a b w (.inl x) = w (.inl x) := by
  show (if (x : ℕ) = a then
      OMA.S_mo_210138.interior w a b + (axisH w a - axisV w b) else w (.inl x)) = w (.inl x)
  exact if_neg h

theorem cf_v_ne (a b : ℕ) (w : Weights m n) (x : Fin n) (h : (x : ℕ) ≠ b) :
    cornerFlip a b w (.inr (.inl x)) = w (.inr (.inl x)) := by
  show (if (x : ℕ) = b then
      OMA.S_mo_210138.interior w a b + (axisV w b - axisH w a) else w (.inr (.inl x))) =
    w (.inr (.inl x))
  exact if_neg h

theorem cf_w_ne (a b : ℕ) (w : Weights m n) (x : Fin m × Fin n)
    (h : ¬ ((x.1 : ℕ) = a ∧ (x.2 : ℕ) = b)) :
    cornerFlip a b w (.inr (.inr x)) = w (.inr (.inr x)) := by
  show (if (x.1 : ℕ) = a ∧ (x.2 : ℕ) = b then
      min (axisH w a) (axisV w b) else w (.inr (.inr x))) = w (.inr (.inr x))
  exact if_neg h

theorem E_flip (a b : ℕ) (ha : a < m) (hb : b < n) (w : Weights m n) :
    ∑ s, slotExpo s * cornerFlip a b w s = ∑ s, slotExpo s * w s := by
  rw [E_split, E_split]
  have hH : (∑ x, cornerFlip a b w (.inl x)) + w (.inl ⟨a, ha⟩) =
      (∑ x, w (.inl x)) + cornerFlip a b w (.inl ⟨a, ha⟩) :=
    sum_upd (fun x => w (.inl x)) (fun x => cornerFlip a b w (.inl x)) ⟨a, ha⟩
      (fun x hx => cf_inl_ne a b w x (fun h => hx (Fin.ext h)))
  have hV : (∑ x, cornerFlip a b w (.inr (.inl x))) + w (.inr (.inl ⟨b, hb⟩)) =
      (∑ x, w (.inr (.inl x))) + cornerFlip a b w (.inr (.inl ⟨b, hb⟩)) :=
    sum_upd (fun x => w (.inr (.inl x))) (fun x => cornerFlip a b w (.inr (.inl x))) ⟨b, hb⟩
      (fun x hx => cf_v_ne a b w x (fun h => hx (Fin.ext h)))
  have hW : (∑ x, cornerFlip a b w (.inr (.inr x))) + w (.inr (.inr (⟨a, ha⟩, ⟨b, hb⟩))) =
      (∑ x, w (.inr (.inr x))) + cornerFlip a b w (.inr (.inr (⟨a, ha⟩, ⟨b, hb⟩))) :=
    sum_upd (fun x => w (.inr (.inr x))) (fun x => cornerFlip a b w (.inr (.inr x)))
      (⟨a, ha⟩, ⟨b, hb⟩)
      (fun x hx => cf_w_ne a b w x (fun h => hx (Prod.ext (Fin.ext h.1) (Fin.ext h.2))))
  have e1 : w (.inl ⟨a, ha⟩) = axisH w a := by
    unfold axisH; rw [dif_pos ha]
  have e2 : cornerFlip a b w (.inl ⟨a, ha⟩) =
      OMA.S_mo_210138.interior w a b + (axisH w a - axisV w b) := by
    first
      | exact if_pos rfl
      | simp [cornerFlip]
  have e3 : w (.inr (.inl ⟨b, hb⟩)) = axisV w b := by
    unfold axisV; rw [dif_pos hb]
  have e4 : cornerFlip a b w (.inr (.inl ⟨b, hb⟩)) =
      OMA.S_mo_210138.interior w a b + (axisV w b - axisH w a) := by
    first
      | exact if_pos rfl
      | simp [cornerFlip]
  have e5 : w (.inr (.inr (⟨a, ha⟩, ⟨b, hb⟩))) = OMA.S_mo_210138.interior w a b := by
    unfold OMA.S_mo_210138.interior; rw [dif_pos ha, dif_pos hb]
  have e6 : cornerFlip a b w (.inr (.inr (⟨a, ha⟩, ⟨b, hb⟩))) =
      min (axisH w a) (axisV w b) := by
    first
      | exact if_pos ⟨rfl, rfl⟩
      | simp [cornerFlip]
  rw [e1, e2] at hH
  rw [e3, e4] at hV
  rw [e5, e6] at hW
  have k := key4 (axisH w a) (axisV w b) (OMA.S_mo_210138.interior w a b)
  omega

theorem map_cornerFlip (a b : ℕ) (ha : a < m) (hb : b < n) :
    (rectangleLaw m n).map (cornerFlip a b) = rectangleLaw m n := by
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (measurable_of_countable (cornerFlip (m := m) (n := n) a b))
    (MeasurableSet.singleton w)]
  have hpre : cornerFlip a b ⁻¹' {w} = {cornerFlip a b w} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← h, cf_cf a b ha hb]
    · intro h
      rw [h, cf_cf a b ha hb]
  rw [hpre, rect_single, rect_single, E_flip a b ha hb]

/-! ## Sweeping the rectangle row by row -/

def rowSweep (b : ℕ) : ℕ → Weights m n → Weights m n
  | 0 => id
  | x + 1 => fun w => cornerFlip x b (rowSweep b x w)

def fullSweep : ℕ → Weights m n → Weights m n
  | 0 => id
  | y + 1 => fun w => rowSweep y m (fullSweep y w)

theorem map_rowSweep (b : ℕ) (hb : b < n) (x : ℕ) (hx : x ≤ m) :
    (rectangleLaw m n).map (rowSweep b x) = rectangleLaw m n := by
  induction x with
  | zero => exact Measure.map_id
  | succ x ih =>
    have h : (rowSweep b (x + 1) : Weights m n → Weights m n) =
        cornerFlip x b ∘ rowSweep b x := rfl
    rw [h, ← Measure.map_map (measurable_of_countable (cornerFlip (m := m) (n := n) x b))
      (measurable_of_countable (rowSweep (m := m) (n := n) b x)), ih (by omega),
      map_cornerFlip x b (by omega) hb]

theorem map_fullSweep (y : ℕ) (hy : y ≤ n) :
    (rectangleLaw m n).map (fullSweep y) = rectangleLaw m n := by
  induction y with
  | zero => exact Measure.map_id
  | succ y ih =>
    have h : (fullSweep (y + 1) : Weights m n → Weights m n) =
        rowSweep y m ∘ fullSweep y := rfl
    rw [h, ← Measure.map_map (measurable_of_countable (rowSweep (m := m) (n := n) y m))
      (measurable_of_countable (fullSweep (m := m) (n := n) y)), ih (by omega),
      map_rowSweep y (by omega) m le_rfl]

/-! ## The sweep computes the passage-time increments -/

theorem G_succ_zero (w : Weights m n) (a : ℕ) :
    lastPassage w (a + 1) 0 = lastPassage w a 0 + axisH w a := by
  unfold lastPassage
  first
    | (rw [passage]; done)
    | (simp only [passage]; done)
    | (simp [passage]; done)

theorem G_zero_succ (w : Weights m n) (b : ℕ) :
    lastPassage w 0 (b + 1) = lastPassage w 0 b + axisV w b := by
  unfold lastPassage
  first
    | (rw [passage]; done)
    | (simp only [passage]; done)
    | (simp [passage]; done)

theorem G_succ_succ (w : Weights m n) (a b : ℕ) :
    lastPassage w (a + 1) (b + 1) =
      max (lastPassage w a (b + 1)) (lastPassage w (a + 1) b) +
        OMA.S_mo_210138.interior w a b := by
  unfold lastPassage
  first
    | (rw [passage]; done)
    | (simp only [passage]; done)
    | (simp [passage]; done)

theorem row_inv (w : Weights m n) (y : ℕ) (hy : y < n) (S : Weights m n)
    (hA : ∀ a, a < m → lastPassage w (a + 1) y = lastPassage w a y + axisH S a)
    (hC : axisV S y = axisV w y)
    (hD : ∀ a, OMA.S_mo_210138.interior S a y = OMA.S_mo_210138.interior w a y)
    (x : ℕ) (hx : x ≤ m) :
    (∀ a, a < x → lastPassage w (a + 1) (y + 1) =
        lastPassage w a (y + 1) + axisH (rowSweep y x S) a) ∧
    (∀ a, x ≤ a → axisH (rowSweep y x S) a = axisH S a) ∧
    lastPassage w x (y + 1) = lastPassage w x y + axisV (rowSweep y x S) y ∧
    (∀ b, b ≠ y → axisV (rowSweep y x S) b = axisV S b) ∧
    (∀ a b, (y < b ∨ (b = y ∧ x ≤ a)) →
        OMA.S_mo_210138.interior (rowSweep y x S) a b = OMA.S_mo_210138.interior S a b) := by
  induction x with
  | zero =>
    refine ⟨fun a ha => absurd ha (Nat.not_lt_zero a), fun a _ => rfl, ?_,
      fun b _ => rfl, fun a b _ => rfl⟩
    rw [G_zero_succ w y]
    show lastPassage w 0 y + axisV w y = lastPassage w 0 y + axisV S y
    rw [hC]
  | succ x ih =>
    obtain ⟨iA1, iA2, iJ, iV, iW⟩ := ih (by omega)
    have hxm : x < m := by omega
    have hstep : rowSweep y (x + 1) S = cornerFlip x y (rowSweep y x S) := rfl
    have hI : axisH (rowSweep y x S) x = axisH S x := iA2 x le_rfl
    have hWv : OMA.S_mo_210138.interior (rowSweep y x S) x y =
        OMA.S_mo_210138.interior w x y := by
      rw [iW x y (Or.inr ⟨rfl, le_rfl⟩), hD x]
    have hGx : lastPassage w (x + 1) y = lastPassage w x y + axisH S x := hA x hxm
    have hGs := G_succ_succ w x y
    rw [hstep]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases (show a < x ∨ a = x by omega) with h | h
      · rw [axisH_cf x y a _ hxm, if_neg (show a ≠ x by omega)]
        exact iA1 a h
      · rw [h, axisH_cf x y x _ hxm, if_pos rfl, hWv, hI, hGs, iJ, hGx]
        exact key5 _ _ _ _
    · intro a ha
      rw [axisH_cf x y a _ hxm, if_neg (show a ≠ x by omega)]
      exact iA2 a (by omega)
    · rw [axisV_cf x y y _ hy, if_pos rfl, hWv, hI, hGs, iJ, hGx]
      exact key6 _ _ _ _
    · intro b hb
      rw [axisV_cf x y b _ hy, if_neg hb]
      exact iV b hb
    · intro a b hab
      rw [interior_cf x y a b _ hxm hy, if_neg (show ¬ (a = x ∧ b = y) by omega)]
      exact iW a b (by omega)

theorem sweep_inv (w : Weights m n) (y : ℕ) (hy : y ≤ n) :
    (∀ a, a < m → lastPassage w (a + 1) y = lastPassage w a y + axisH (fullSweep y w) a) ∧
    (∀ b, b < y → lastPassage w m (b + 1) = lastPassage w m b + axisV (fullSweep y w) b) ∧
    (∀ b, y ≤ b → axisV (fullSweep y w) b = axisV w b) ∧
    (∀ a b, y ≤ b →
      OMA.S_mo_210138.interior (fullSweep y w) a b = OMA.S_mo_210138.interior w a b) := by
  induction y with
  | zero =>
    exact ⟨fun a _ => G_succ_zero w a, fun b hb => absurd hb (Nat.not_lt_zero b),
      fun b _ => rfl, fun a b _ => rfl⟩
  | succ y ih =>
    obtain ⟨hA, hB, hC, hD⟩ := ih (by omega)
    have hyn : y < n := by omega
    obtain ⟨rA1, -, rJ, rV, rW⟩ := row_inv w y hyn (fullSweep y w) hA (hC y le_rfl)
      (fun a => hD a y le_rfl) m le_rfl
    have hs : fullSweep (y + 1) w = rowSweep y m (fullSweep y w) := rfl
    rw [hs]
    refine ⟨fun a ha => rA1 a ha, ?_, ?_, ?_⟩
    · intro b hb
      by_cases h : b = y
      · rw [h]
        exact rJ
      · rw [rV b h]
        exact hB b (by omega)
    · intro b hb
      rw [rV b (by omega), hC b (by omega)]
    · intro a b hb
      rw [rW a b (Or.inl (by omega)), hD a b (by omega)]

end sweep

/-! ## Reading off the two boundary segments -/

def lppEmb (i j d : ℕ) : Fin d ⊕ Fin d → Slot (i + d) (j + d)
  | .inl t => .inl ⟨i + (t : ℕ), Nat.add_lt_add_left t.isLt i⟩
  | .inr t => .inr (.inl ⟨j + (t : ℕ), Nat.add_lt_add_left t.isLt j⟩)

def lppProj (i j d : ℕ) (S : Weights (i + d) (j + d)) : Fin d ⊕ Fin d → ℕ :=
  fun t => S (lppEmb i j d t)

def lppBox (i j d : ℕ) (z : Fin d ⊕ Fin d → ℕ) (s : Slot (i + d) (j + d)) : Set ℕ :=
  {k | ∀ t, lppEmb i j d t = s → k = z t}

theorem lppEmb_inj (i j d : ℕ) : Function.Injective (lppEmb i j d) := by
  intro t1 t2 h
  rcases t1 with t1 | t1 <;> rcases t2 with t2 | t2 <;> simp [lppEmb] at h
  all_goals first
    | exact congrArg Sum.inl (Fin.ext (by omega))
    | exact congrArg Sum.inr (Fin.ext (by omega))
    | simp_all [Fin.ext_iff]
    | omega

theorem lppBox_emb (i j d : ℕ) (z : Fin d ⊕ Fin d → ℕ) (t : Fin d ⊕ Fin d) :
    lppBox i j d z (lppEmb i j d t) = {z t} := by
  ext k
  simp only [lppBox, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    exact h t rfl
  · intro h t' ht'
    rw [lppEmb_inj i j d ht', h]

theorem map_lppProj (i j d : ℕ) :
    (rectangleLaw (i + d) (j + d)).map (lppProj i j d) =
      Measure.pi (fun _ : Fin d ⊕ Fin d => geometricMeasure boundaryProb) := by
  apply Measure.ext_of_singleton
  intro z
  have hpre : lppProj i j d ⁻¹' {z} = Set.univ.pi (lppBox i j d z) := by
    ext S
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, lppBox,
      Set.mem_setOf_eq]
    constructor
    · intro h s t hts
      rw [← hts]
      exact congrFun h t
    · intro h
      funext t
      exact h (lppEmb i j d t) t rfl
  rw [Measure.map_apply (measurable_of_countable (lppProj i j d)) (MeasurableSet.singleton z),
    hpre, Measure.pi_singleton]
  calc rectangleLaw (i + d) (j + d) (Set.univ.pi (lppBox i j d z))
      = ∏ s, siteLaw s (lppBox i j d z s) := by
        rw [rectangleLaw, Measure.pi_pi]
    _ = ∏ s ∈ Finset.univ.image (lppEmb i j d), siteLaw s (lppBox i j d z s) := by
        refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
        intro s _ hs
        show siteLaw s (lppBox i j d z s) = 1
        have hu : lppBox i j d z s = Set.univ := by
          ext k
          simp only [lppBox, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          intro t ht
          exact absurd (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩) hs
        rw [hu, measure_univ]
    _ = ∏ t, siteLaw (lppEmb i j d t) (lppBox i j d z (lppEmb i j d t)) :=
        Finset.prod_image (lppEmb_inj i j d).injOn
    _ = ∏ t, geometricMeasure boundaryProb {z t} := by
        refine Finset.prod_congr rfl (fun t _ => ?_)
        show siteLaw (lppEmb i j d t) (lppBox i j d z (lppEmb i j d t)) =
          geometricMeasure boundaryProb {z t}
        rw [lppBox_emb]
        rcases t with t | t <;> rfl

theorem final_id (i j d : ℕ) (w : Weights (i + d) (j + d)) :
    (lastPassage w (i + d) j : ℤ) - (lastPassage w i (j + d) : ℤ) =
      signedSum d (lppProj i j d (fullSweep (j + d) w)) := by
  obtain ⟨hA, hB, -, -⟩ := sweep_inv w (j + d) le_rfl
  have tH : ∀ k, k ≤ d → (lastPassage w (i + k) (j + d) : ℤ) =
      (lastPassage w i (j + d) : ℤ) +
        ∑ t ∈ Finset.range k, ((axisH (fullSweep (j + d) w) (i + t) : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hA (i + k) (by omega)
      rw [show i + (k + 1) = i + k + 1 by omega, h2, Finset.sum_range_succ]
      push_cast
      linarith
  have tV : ∀ k, k ≤ d → (lastPassage w (i + d) (j + k) : ℤ) =
      (lastPassage w (i + d) j : ℤ) +
        ∑ t ∈ Finset.range k, ((axisV (fullSweep (j + d) w) (j + t) : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hB (j + k) (by omega)
      rw [show j + (k + 1) = j + k + 1 by omega, h2, Finset.sum_range_succ]
      push_cast
      linarith
  have hH := tH d le_rfl
  have hV := tV d le_rfl
  have s1 : ∑ a : Fin d, ((lppProj i j d (fullSweep (j + d) w) (Sum.inl a) : ℕ) : ℤ) =
      ∑ t ∈ Finset.range d, ((axisH (fullSweep (j + d) w) (i + t) : ℕ) : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => ((axisH (fullSweep (j + d) w) (i + t) : ℕ) : ℤ)) d]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have e : axisH (fullSweep (j + d) w) (i + (a : ℕ)) =
        fullSweep (j + d) w (Sum.inl ⟨i + (a : ℕ), Nat.add_lt_add_left a.isLt i⟩) := by
      unfold axisH; rw [dif_pos (Nat.add_lt_add_left a.isLt i)]
    show ((fullSweep (j + d) w (lppEmb i j d (Sum.inl a)) : ℕ) : ℤ) =
      ((axisH (fullSweep (j + d) w) (i + (a : ℕ)) : ℕ) : ℤ)
    rw [e]
    all_goals rfl
  have s2 : ∑ b : Fin d, ((lppProj i j d (fullSweep (j + d) w) (Sum.inr b) : ℕ) : ℤ) =
      ∑ t ∈ Finset.range d, ((axisV (fullSweep (j + d) w) (j + t) : ℕ) : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => ((axisV (fullSweep (j + d) w) (j + t) : ℕ) : ℤ)) d]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have e : axisV (fullSweep (j + d) w) (j + (b : ℕ)) =
        fullSweep (j + d) w (Sum.inr (Sum.inl ⟨j + (b : ℕ), Nat.add_lt_add_left b.isLt j⟩)) := by
      unfold axisV; rw [dif_pos (Nat.add_lt_add_left b.isLt j)]
    show ((fullSweep (j + d) w (lppEmb i j d (Sum.inr b)) : ℕ) : ℤ) =
      ((axisV (fullSweep (j + d) w) (j + (b : ℕ)) : ℕ) : ℤ)
    rw [e]
    all_goals rfl
  unfold signedSum
  rw [s1, s2]
  linarith

theorem solution_core (i j d : ℕ) :
    (rectangleLaw (i + d) (j + d)).map
      (fun w => (lastPassage w (i + d) j : ℤ) - (lastPassage w i (j + d) : ℤ)) =
      differenceLaw d := by
  calc (rectangleLaw (i + d) (j + d)).map
        (fun w => (lastPassage w (i + d) j : ℤ) - (lastPassage w i (j + d) : ℤ))
      = (rectangleLaw (i + d) (j + d)).map
          ((signedSum d ∘ lppProj i j d) ∘ fullSweep (j + d)) := by
        congr 1
        funext w
        exact final_id i j d w
    _ = differenceLaw d := by
        show _ = Measure.map (signedSum d)
          (Measure.pi (fun _ : Fin d ⊕ Fin d => geometricMeasure boundaryProb))
        rw [← Measure.map_map (measurable_of_countable (signedSum d ∘ lppProj i j d))
            (measurable_of_countable (fullSweep (m := i + d) (n := j + d) (j + d))),
          map_fullSweep (m := i + d) (n := j + d) (j + d) le_rfl,
          ← Measure.map_map (measurable_of_countable (signedSum d))
            (measurable_of_countable (lppProj i j d)),
          map_lppProj]

end OMA.mo_210138_proof

theorem OMA.solution : type_of% @OMA.S_mo_210138.main := by
  intro i j d
  exact OMA.mo_210138_proof.solution_core i j d
