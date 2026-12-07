import OMAStatements.S_mo_288863
import Mathlib

namespace OMA.mo_288863_proof

open scoped BigOperators
open OMA.S_mo_288863

/-! Basic evaluations. -/

lemma hhalf : Real.negMulLog (1 / 2) = Real.log 2 / 2 := by
  show -(1 / 2 : ℝ) * Real.log (1 / 2) = Real.log 2 / 2
  rw [one_div, Real.log_inv]
  ring

lemma h10 : (1 : Bit) ≠ 0 := by decide
lemma h01 : (0 : Bit) ≠ 1 := by decide

lemma source0 : source 0 = 15 / 16 := by
  unfold source; rw [if_pos rfl]
lemma source1 : source 1 = 1 / 16 := by
  unfold source; rw [if_neg h10]

lemma source_nonneg (x : Bit) : 0 ≤ source x := by
  unfold source; split_ifs <;> norm_num

lemma hE_none (b : Bit) : halfErasure b none = 1 / 2 := by
  unfold halfErasure; rw [if_pos (Or.inl rfl)]
lemma hE_self (b : Bit) : halfErasure b (some b) = 1 / 2 := by
  unfold halfErasure; rw [if_pos (Or.inr rfl)]
lemma hE_other (b c : Bit) (h : c ≠ b) : halfErasure b (some c) = 0 := by
  unfold halfErasure
  rw [if_neg]
  rintro (h1 | h1)
  · cases h1
  · exact h (Option.some.inj h1)
lemma hE01 : halfErasure 0 (some 1) = 0 := hE_other 0 1 h10
lemma hE10 : halfErasure 1 (some 0) = 0 := hE_other 1 0 h01

lemma halfErasure_nonneg (b : Bit) (y : Option Bit) : 0 ≤ halfErasure b y := by
  unfold halfErasure; split_ifs <;> norm_num

lemma nl00 : noiseless 0 0 = 1 := by unfold noiseless; rw [if_pos rfl]
lemma nl11 : noiseless 1 1 = 1 := by unfold noiseless; rw [if_pos rfl]
lemma nl01 : noiseless 0 1 = 0 := by unfold noiseless; rw [if_neg h01]
lemma nl10 : noiseless 1 0 = 0 := by unfold noiseless; rw [if_neg h10]

/-! Entropy computations. -/

lemma entropy_half0 : entropy (halfErasure 0) = Real.log 2 := by
  show ∑ y : Option Bit, Real.negMulLog (halfErasure 0 y) = Real.log 2
  rw [Fintype.sum_option, Fin.sum_univ_two, hE_none, hE_self, hE01, Real.negMulLog_zero, hhalf]
  ring

lemma entropy_half1 : entropy (halfErasure 1) = Real.log 2 := by
  show ∑ y : Option Bit, Real.negMulLog (halfErasure 1 y) = Real.log 2
  rw [Fintype.sum_option, Fin.sum_univ_two, hE_none, hE_self, hE10, Real.negMulLog_zero, hhalf]
  ring

lemma info_half (p : Bit → ℝ) (hp : p 0 + p 1 = 1) :
    information halfErasure p = (Real.negMulLog (p 0) + Real.negMulLog (p 1)) / 2 := by
  have o_none : output halfErasure p none = 1 / 2 := by
    show ∑ x : Bit, p x * halfErasure x none = 1 / 2
    rw [Fin.sum_univ_two, hE_none, hE_none]
    linear_combination (1 / 2 : ℝ) * hp
  have o_some0 : output halfErasure p (some 0) = p 0 * (1 / 2) := by
    show ∑ x : Bit, p x * halfErasure x (some 0) = p 0 * (1 / 2)
    rw [Fin.sum_univ_two, hE_self, hE10]
    ring
  have o_some1 : output halfErasure p (some 1) = p 1 * (1 / 2) := by
    show ∑ x : Bit, p x * halfErasure x (some 1) = p 1 * (1 / 2)
    rw [Fin.sum_univ_two, hE_self, hE01]
    ring
  have hE : ∑ x : Bit, p x * entropy (halfErasure x) = Real.log 2 := by
    rw [Fin.sum_univ_two, entropy_half0, entropy_half1]
    linear_combination (Real.log 2) * hp
  show entropy (output halfErasure p) - ∑ x : Bit, p x * entropy (halfErasure x) = _
  rw [hE]
  show ∑ y : Option Bit, Real.negMulLog (output halfErasure p y) - Real.log 2 = _
  rw [Fintype.sum_option, Fin.sum_univ_two, o_none, o_some0, o_some1,
    Real.negMulLog_mul (p 0) (1 / 2), Real.negMulLog_mul (p 1) (1 / 2), hhalf]
  linear_combination (Real.log 2 / 2) * hp

/-! The distortion bound. -/

lemma sq0 (c : ℝ) : squaredError 0 c = c ^ 2 := by
  show (((0 : ℕ) : ℝ) - c) ^ 2 = c ^ 2
  rw [Nat.cast_zero]; ring

lemma sq1 (c : ℝ) : squaredError 1 c = (1 - c) ^ 2 := by
  show (((1 : ℕ) : ℝ) - c) ^ 2 = (1 - c) ^ 2
  rw [Nat.cast_one]

lemma inner_ge (e : Bit → Bit) (d : Option Bit → ℝ) :
    (15 / 512 : ℝ) ≤ ∑ x, source x * ∑ y, halfErasure (e x) y * squaredError x (d y) := by
  have key : ∀ x b : Bit, halfErasure b none * squaredError x (d none) ≤
      ∑ y, halfErasure b y * squaredError x (d y) := by
    intro x b
    rw [Fintype.sum_option]
    have : 0 ≤ ∑ a : Bit, halfErasure b (some a) * squaredError x (d (some a)) :=
      Finset.sum_nonneg (fun a _ => mul_nonneg (halfErasure_nonneg _ _) (sq_nonneg _))
    linarith
  have base : (15 / 512 : ℝ) ≤
      ∑ x : Bit, source x * (halfErasure (e x) none * squaredError x (d none)) := by
    rw [Fin.sum_univ_two, hE_none, hE_none, source0, source1, sq0, sq1]
    have hsq := sq_nonneg (d none - 1 / 16)
    have hid : (15 / 16 : ℝ) * (1 / 2 * d none ^ 2) + 1 / 16 * (1 / 2 * (1 - d none) ^ 2)
        - 15 / 512 = 1 / 2 * (d none - 1 / 16) ^ 2 := by ring
    linarith
  calc (15 / 512 : ℝ)
      ≤ ∑ x : Bit, source x * (halfErasure (e x) none * squaredError x (d none)) := base
    _ ≤ ∑ x, source x * ∑ y, halfErasure (e x) y * squaredError x (d y) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (key x (e x)) (source_nonneg x))

noncomputable def dec (y : Option Bit) : ℝ := Option.elim y (1 / 16) (fun b => (b.val : ℝ))

lemma e1 : squaredError 0 (dec none) = 1 / 256 := by
  show (((0 : ℕ) : ℝ) - 1 / 16) ^ 2 = 1 / 256
  norm_num
lemma e2 : squaredError 1 (dec none) = 225 / 256 := by
  show (((1 : ℕ) : ℝ) - 1 / 16) ^ 2 = 225 / 256
  norm_num
lemma e3 : squaredError 0 (dec (some 0)) = 0 := by
  show (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ^ 2 = 0
  norm_num
lemma e4 : squaredError 1 (dec (some 1)) = 0 := by
  show (((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) ^ 2 = 0
  norm_num

lemma inner_eq :
    ∑ x, source x * ∑ y, halfErasure x y * squaredError x (dec y) = (15 / 512 : ℝ) := by
  rw [Fin.sum_univ_two, Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_two,
    Fin.sum_univ_two, source0, source1, hE_none, hE_none, hE_self, hE_self, hE01, hE10,
    e1, e2, e3, e4]
  norm_num

/-! Assembly. -/

theorem main' : type_of% @OMA.S_mo_288863.main := by
  refine ⟨⟨source_nonneg, ?_⟩, ⟨fun _ => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- source sums to one
    rw [Fin.sum_univ_two, source0, source1]; norm_num
  · show (0 : ℝ) ≤ 1 / 2
    norm_num
  · -- uniform sums to one
    rw [Fin.sum_univ_two]
    show (1 / 2 : ℝ) + 1 / 2 = 1
    norm_num
  · -- channels are laws
    refine Fin.forall_fin_two.2 ⟨⟨⟨fun y => ?_, ?_⟩, ⟨halfErasure_nonneg 0, ?_⟩⟩,
      ⟨⟨fun y => ?_, ?_⟩, ⟨halfErasure_nonneg 1, ?_⟩⟩⟩
    · unfold noiseless; split_ifs <;> norm_num
    · rw [Fin.sum_univ_two, nl00, nl01]; norm_num
    · rw [Fintype.sum_option, Fin.sum_univ_two, hE_none, hE_self, hE01]; norm_num
    · unfold noiseless; split_ifs <;> norm_num
    · rw [Fin.sum_univ_two, nl10, nl11]; norm_num
    · rw [Fintype.sum_option, Fin.sum_univ_two, hE_none, hE_self, hE10]; norm_num
  · -- noiseless channel
    have h1 : output noiseless source = source := by
      funext y
      revert y
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · show ∑ x : Bit, source x * noiseless x 0 = source 0
        rw [Fin.sum_univ_two, nl00, nl10]; ring
      · show ∑ x : Bit, source x * noiseless x 1 = source 1
        rw [Fin.sum_univ_two, nl01, nl11]; ring
    have h2 : ∀ x : Bit, entropy (noiseless x) = 0 := by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · show ∑ y : Bit, Real.negMulLog (noiseless 0 y) = 0
        rw [Fin.sum_univ_two, nl00, nl01, Real.negMulLog_one, Real.negMulLog_zero]; ring
      · show ∑ y : Bit, Real.negMulLog (noiseless 1 y) = 0
        rw [Fin.sum_univ_two, nl10, nl11, Real.negMulLog_one, Real.negMulLog_zero]; ring
    show entropy (output noiseless source) - ∑ x : Bit, source x * entropy (noiseless x) =
      entropy source
    rw [h1, Fin.sum_univ_two, h2 0, h2 1]
    ring
  · -- perfect reconstruction
    intro x
    show (((x.val : ℕ) : ℝ) - ((x.val : ℕ) : ℝ)) ^ 2 = 0
    rw [sub_self]; ring
  · -- entropy of the source
    show ∑ x : Bit, Real.negMulLog (source x) < Real.log 2 / 2
    rw [Fin.sum_univ_two, source0, source1]
    show -(15 / 16 : ℝ) * Real.log (15 / 16) + -(1 / 16) * Real.log (1 / 16) < Real.log 2 / 2
    have hl1 : Real.log (1 / 16 : ℝ) = -(4 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have hl2 : 1 - (15 / 16 : ℝ)⁻¹ ≤ Real.log (15 / 16) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    have hl2' : 1 - (15 / 16 : ℝ)⁻¹ = -(1 / 15) := by norm_num
    have h2 : 1 - (2 : ℝ)⁻¹ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
    have h2' : 1 - (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    rw [hl1]
    rw [hl2'] at hl2
    rw [h2'] at h2
    linarith
  · -- information of the erasure channel at the uniform law
    rw [info_half uniform (by show (1 / 2 : ℝ) + 1 / 2 = 1; norm_num)]
    show (Real.negMulLog (1 / 2) + Real.negMulLog (1 / 2)) / 2 = Real.log 2 / 2
    rw [hhalf]; ring
  · -- capacity bound
    intro p hp
    have hs : p 0 + p 1 = 1 := by
      have h := hp.2
      rw [Fin.sum_univ_two] at h
      exact h
    rw [info_half p hs]
    have hc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 (hp.1 0)) (Set.mem_Ici.2 (hp.1 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    have e : 1 / 2 * p 0 + 1 / 2 * p 1 = (1 / 2 : ℝ) := by linear_combination (1 / 2 : ℝ) * hs
    rw [e, hhalf] at hc
    linarith
  · -- the zero-delay distortion bound
    intro H _ history hH
    refine ⟨?_, ?_, by norm_num⟩
    · intro encoder decoder
      show (15 / 512 : ℝ) ≤ ∑ h, history h * ∑ x, source x *
        ∑ y, halfErasure (encoder h x) y * squaredError x (decoder h y)
      calc (15 / 512 : ℝ) = ∑ h, history h * (15 / 512) := by
            rw [← Finset.sum_mul, hH.2, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun h _ =>
            mul_le_mul_of_nonneg_left (inner_ge (encoder h) (decoder h)) (hH.1 h))
    · refine ⟨fun _ x => x, fun _ y => dec y, ?_⟩
      show ∑ h, history h * ∑ x, source x * ∑ y, halfErasure x y * squaredError x (dec y)
        = 15 / 512
      rw [inner_eq, ← Finset.sum_mul, hH.2, one_mul]

end OMA.mo_288863_proof

theorem OMA.solution : type_of% @OMA.S_mo_288863.main := OMA.mo_288863_proof.main'
