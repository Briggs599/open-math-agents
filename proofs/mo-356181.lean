import OMAStatements.S_mo_356181
import Mathlib

/-! Own proof of mo-356181 (lane D188).
(1) If `J` is the unique maximal one-sided ideal, a non-element `r` generates the whole ring as
a left and as a right ideal, so it has a left and a right inverse, which coincide; conversely
proper one-sided ideals contain no units.
(2) In a commutative ring left linearity is right linearity.
(3) The twisted dual numbers `ℂ[x; conj]/(x²)`, realised as the matrices `[[a, b], [0, conj a]]`:
`J = {a = 0}` is both the unique maximal and the unique minimal ideal; `a + bx ↦ ax` and
`a + bx ↦ x a = conj(a) x` are one-sided isomorphisms `R/J ≅ J`, but a bimodule isomorphism `f`
would give `i · f(1) = f(1) · i = -i · f(1)`, forcing `f(1) = 0`. -/

namespace OMA.S_mo_356181.Proof

open OMA.S_mo_356181

theorem part1 (R : Type) [Ring R] (J : R → Prop) (hJ : IsTwoSidedIdeal J) (h1 : ¬ J 1) :
    IsUniqueMaxIdeal J ↔ ∀ r : R, ¬ J r → ∃ s : R, r * s = 1 ∧ s * r = 1 := by
  constructor
  · rintro ⟨_, _, hL, hR⟩ r hr
    have hIL : IsLeftIdeal (fun x : R => ∃ t, x = t * r) :=
      ⟨⟨0, (zero_mul r).symm⟩, fun x y ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, add_mul]⟩,
        fun x ⟨a, ha⟩ => ⟨-a, by rw [ha, neg_mul]⟩,
        fun c x ⟨a, ha⟩ => ⟨c * a, by rw [ha, mul_assoc]⟩⟩
    have hIR : IsRightIdeal (fun x : R => ∃ t, x = r * t) :=
      ⟨⟨0, (mul_zero r).symm⟩, fun x y ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, mul_add]⟩,
        fun x ⟨a, ha⟩ => ⟨-a, by rw [ha, mul_neg]⟩,
        fun c x ⟨a, ha⟩ => ⟨a * c, by rw [ha, mul_assoc]⟩⟩
    have hl : ∃ t, (1 : R) = t * r := by
      by_contra hc
      exact hr (hL _ hIL hc r ⟨1, (one_mul r).symm⟩)
    have hr' : ∃ t, (1 : R) = r * t := by
      by_contra hc
      exact hr (hR _ hIR hc r ⟨1, (mul_one r).symm⟩)
    obtain ⟨s, hs⟩ := hl
    obtain ⟨s', hs'⟩ := hr'
    have e : s = s' := by
      calc s = s * (r * s') := by rw [← hs', mul_one]
        _ = (s * r) * s' := by rw [mul_assoc]
        _ = s' := by rw [← hs, one_mul]
    refine ⟨s, ?_, hs.symm⟩
    rw [e]
    exact hs'.symm
  · intro hu
    refine ⟨hJ, h1, fun I hI hI1 x hx => ?_, fun I hI hI1 x hx => ?_⟩
    · by_contra hxJ
      obtain ⟨s, _, hsx⟩ := hu x hxJ
      exact hI1 (hsx ▸ hI.2.2.2 s x hx)
    · by_contra hxJ
      obtain ⟨s, hxs, _⟩ := hu x hxJ
      exact hI1 (hxs ▸ hI.2.2.2 s x hx)

theorem part2 (A : Type) [CommRing A] (J S : A → Prop) (f : A → A)
    (h : IsLeftQuotIso J S f) : IsBimoduleQuotIso J S f := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h1, h2, fun r x => ?_, h4, h5⟩⟩
  rw [mul_comm, h3, mul_comm]

/-! ## The twisted dual numbers -/

/-- Matrices `[[a, b], [0, conj a]]`. -/
def Sr : Subring (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 1 0 = 0 ∧ M 1 1 = starRingEnd ℂ (M 0 0)}
  mul_mem' := by
    intro M N hM hN
    obtain ⟨hM1, hM2⟩ := hM
    obtain ⟨hN1, hN2⟩ := hN
    refine ⟨?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hM1, hN1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hM1, hN1, hM2, hN2]
  one_mem' := by
    refine ⟨?_, ?_⟩ <;> simp
  add_mem' := by
    intro M N hM hN
    obtain ⟨hM1, hM2⟩ := hM
    obtain ⟨hN1, hN2⟩ := hN
    refine ⟨?_, ?_⟩
    · simp [hM1, hN1]
    · simp [hM2, hN2]
  zero_mem' := by
    refine ⟨?_, ?_⟩ <;> simp
  neg_mem' := by
    intro M hM
    obtain ⟨hM1, hM2⟩ := hM
    refine ⟨?_, ?_⟩
    · simp [hM1]
    · simp [hM2]

theorem mem_Sr (r : Sr) : r.val 1 0 = 0 ∧ r.val 1 1 = starRingEnd ℂ (r.val 0 0) := r.2

theorem Sr_ext (r s : Sr) (h0 : r.val 0 0 = s.val 0 0) (h1 : r.val 0 1 = s.val 0 1) :
    r = s := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h1
  · show r.val 1 0 = s.val 1 0
    rw [(mem_Sr r).1, (mem_Sr s).1]
  · show r.val 1 1 = s.val 1 1
    rw [(mem_Sr r).2, (mem_Sr s).2, h0]

theorem mul00 (r s : Sr) : (r * s).val 0 0 = r.val 0 0 * s.val 0 0 := by
  show (r.val * s.val) 0 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, (mem_Sr s).1]

theorem mul01 (r s : Sr) :
    (r * s).val 0 1 = r.val 0 0 * s.val 0 1 + r.val 0 1 * starRingEnd ℂ (s.val 0 0) := by
  show (r.val * s.val) 0 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, (mem_Sr s).2]

theorem one00 : (1 : Sr).val 0 0 = 1 := by
  show (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
  simp

theorem one01 : (1 : Sr).val 0 1 = 0 := by
  show (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0
  simp

theorem zero_val (i j : Fin 2) : (0 : Sr).val i j = 0 := rfl

theorem add_val (r s : Sr) (i j : Fin 2) : (r + s).val i j = r.val i j + s.val i j := rfl

theorem neg_val (r : Sr) (i j : Fin 2) : (-r).val i j = -r.val i j := rfl

/-- The element `a + b x`. -/
def mkR (a b : ℂ) : Sr :=
  ⟨Matrix.of ![![a, b], ![0, starRingEnd ℂ a]], by refine ⟨?_, ?_⟩ <;> simp⟩

theorem mk00 (a b : ℂ) : (mkR a b).val 0 0 = a := by
  show (Matrix.of ![![a, b], ![0, starRingEnd ℂ a]] : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = a
  simp

theorem mk01 (a b : ℂ) : (mkR a b).val 0 1 = b := by
  show (Matrix.of ![![a, b], ![0, starRingEnd ℂ a]] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = b
  simp

theorem J_ideal : IsTwoSidedIdeal (fun r : Sr => r.val 0 0 = 0) := by
  refine ⟨⟨zero_val 0 0, fun x y hx hy => ?_, fun x hx => ?_, fun r x hx => ?_⟩,
    ⟨zero_val 0 0, fun x y hx hy => ?_, fun x hx => ?_, fun r x hx => ?_⟩⟩
  · show (x + y).val 0 0 = 0
    rw [add_val, hx, hy, add_zero]
  · show (-x).val 0 0 = 0
    rw [neg_val, hx, neg_zero]
  · show (r * x).val 0 0 = 0
    rw [mul00, hx, mul_zero]
  · show (x + y).val 0 0 = 0
    rw [add_val, hx, hy, add_zero]
  · show (-x).val 0 0 = 0
    rw [neg_val, hx, neg_zero]
  · show (x * r).val 0 0 = 0
    rw [mul00, hx, zero_mul]

theorem J_one : ¬ (1 : Sr).val 0 0 = 0 := by
  rw [one00]
  exact one_ne_zero

theorem units (r : Sr) (hr : ¬ r.val 0 0 = 0) : ∃ s : Sr, r * s = 1 ∧ s * r = 1 := by
  have hc : starRingEnd ℂ (r.val 0 0) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hr
  refine ⟨mkR (r.val 0 0)⁻¹ (-((r.val 0 0)⁻¹ * r.val 0 1 * (starRingEnd ℂ (r.val 0 0))⁻¹)),
    ?_, ?_⟩
  · apply Sr_ext
    · rw [mul00, mk00, one00, mul_inv_cancel₀ hr]
    · rw [mul01, mk00, mk01, one01, map_inv₀, mul_neg, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ hr, one_mul, neg_add_cancel]
  · apply Sr_ext
    · rw [mul00, mk00, one00, inv_mul_cancel₀ hr]
    · rw [mul01, mk00, mk01, one01, neg_mul, mul_assoc ((r.val 0 0)⁻¹ * r.val 0 1),
        inv_mul_cancel₀ hc, mul_one, add_neg_cancel]

theorem nonzero_cases (x : Sr) (hx0 : x ≠ 0) (ha : x.val 0 0 = 0) : x.val 0 1 ≠ 0 := by
  intro hb
  apply hx0
  apply Sr_ext
  · rw [ha, zero_val]
  · rw [hb, zero_val]

theorem part3 : ∃ (R : Type) (_ : Ring R) (J : R → Prop),
      IsUniqueMaxIdeal J ∧
      IsUniqueMinIdeal J ∧
      (∃ fL : R → R, IsLeftQuotIso J J fL) ∧
      (∃ fR : R → R, IsRightQuotIso J J fR) ∧
      ¬ ∃ fBi : R → R, IsBimoduleQuotIso J J fBi := by
  refine ⟨Sr, inferInstance, fun r => r.val 0 0 = 0, ?_, ?_, ?_, ?_, ?_⟩
  · exact (part1 Sr _ J_ideal J_one).mpr units
  · refine ⟨J_ideal, ⟨mkR 0 1, mk00 0 1, fun h => ?_⟩, fun I hI ⟨x, hx, hx0⟩ s hs => ?_,
      fun I hI ⟨x, hx, hx0⟩ s hs => ?_⟩
    · have e := congrArg (fun r : Sr => r.val 0 1) h
      simp only [mk01, zero_val] at e
      exact one_ne_zero e
    · by_cases ha : x.val 0 0 = 0
      · have hb := nonzero_cases x hx0 ha
        have hseq : s = mkR (s.val 0 1 / x.val 0 1) 0 * x := by
          apply Sr_ext
          · rw [mul00, mk00, ha, mul_zero]
            exact hs
          · rw [mul01, mk00, mk01, ha, map_zero, mul_zero, add_zero, div_mul_cancel₀ _ hb]
        rw [hseq]
        exact hI.2.2.2 _ x hx
      · obtain ⟨t, _, htx⟩ := units x ha
        have h1 : I 1 := htx ▸ hI.2.2.2 t x hx
        have := hI.2.2.2 s 1 h1
        rwa [mul_one] at this
    · by_cases ha : x.val 0 0 = 0
      · have hb := nonzero_cases x hx0 ha
        have hseq : s = x * mkR (starRingEnd ℂ (s.val 0 1 / x.val 0 1)) 0 := by
          apply Sr_ext
          · rw [mul00, ha, zero_mul]
            exact hs
          · rw [mul01, mk00, mk01, ha, zero_mul, zero_add, Complex.conj_conj,
              mul_div_cancel₀ _ hb]
        rw [hseq]
        exact hI.2.2.2 _ x hx
      · obtain ⟨t, hxt, _⟩ := units x ha
        have h1 : I 1 := hxt ▸ hI.2.2.2 t x hx
        have := hI.2.2.2 s 1 h1
        rwa [one_mul] at this
  · refine ⟨fun r => mkR 0 (r.val 0 0), fun x => mk00 0 _, fun x y => ?_, fun r x => ?_,
      fun x => ⟨fun h => ?_, fun h => ?_⟩, fun s hs => ⟨mkR (s.val 0 1) 0, ?_⟩⟩
    · apply Sr_ext
      · rw [mk00, add_val, mk00, mk00, add_zero]
      · simp only [mk01, add_val]
    · apply Sr_ext
      · rw [mk00, mul00, mk00, mul_zero]
      · rw [mk01, mul01, mk00, mk01, map_zero, mul_zero, add_zero, mul00]
    · have e := congrArg (fun r : Sr => r.val 0 1) h
      simp only [mk01, zero_val] at e
      exact e
    · show mkR 0 (x.val 0 0) = 0
      apply Sr_ext
      · rw [mk00, zero_val]
      · rw [mk01, zero_val]
        exact h
    · apply Sr_ext
      · rw [mk00]
        exact hs.symm
      · rw [mk01, mk00]
  · refine ⟨fun r => mkR 0 (starRingEnd ℂ (r.val 0 0)), fun x => mk00 0 _, fun x y => ?_,
      fun r x => ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩,
      fun s hs => ⟨mkR (starRingEnd ℂ (s.val 0 1)) 0, ?_⟩⟩
    · apply Sr_ext
      · rw [mk00, add_val, mk00, mk00, add_zero]
      · simp only [mk01, add_val, map_add]
    · apply Sr_ext
      · rw [mk00, mul00, mk00, zero_mul]
      · rw [mk01, mul01, mk00, mk01, mul00, map_mul, zero_mul, zero_add]
    · have e := congrArg (fun r : Sr => r.val 0 1) h
      simp only [mk01, zero_val] at e
      exact (map_eq_zero (starRingEnd ℂ)).mp e
    · show mkR 0 (starRingEnd ℂ (x.val 0 0)) = 0
      apply Sr_ext
      · rw [mk00, zero_val]
      · rw [mk01, zero_val, h, map_zero]
    · apply Sr_ext
      · rw [mk00]
        exact hs.symm
      · rw [mk01, mk00, Complex.conj_conj]
  · rintro ⟨f, ⟨hS, hadd, hl, hker, hsurj⟩, ⟨_, _, hr, _, _⟩⟩
    have he0 : (f 1).val 0 0 = 0 := hS 1
    have hβ : (f 1).val 0 1 ≠ 0 := by
      intro hb
      apply J_one
      apply (hker 1).mp
      apply Sr_ext
      · rw [he0, zero_val]
      · rw [hb, zero_val]
    have h1 := hl (mkR Complex.I 0) 1
    have h2 := hr (mkR Complex.I 0) 1
    rw [mul_one] at h1
    rw [one_mul, h1] at h2
    have e := congrArg (fun r : Sr => r.val 0 1) h2
    simp only [mul01, mk00, mk01, he0, Complex.conj_I, zero_mul, add_zero, zero_add,
      mul_zero] at e
    apply hβ
    have e2 : (2 * Complex.I) * (f 1).val 0 1 = 0 := by linear_combination e
    rcases mul_eq_zero.mp e2 with h | h
    · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · exact h

end OMA.S_mo_356181.Proof

open OMA.S_mo_356181.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_356181.main :=
  ⟨fun R _ J hJ h1 => part1 R J hJ h1, fun A _ J S f h => part2 A J S f h, part3⟩
