import OMAStatements.S_mo_424095
import Mathlib

namespace OMA.mo_424095_proof

open scoped ComplexConjugate
open OMA.S_mo_424095

theorem disc_norm (x : Disc) : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2

theorem circ_norm (x : Circ) : ‖(x : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2

theorem cm (z : ℂ) (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [Complex.conj_mul', hz]
  simp

theorem mc (z : ℂ) (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj', hz]
  simp

/-! ### Points of the projective plane -/

theorem mk_eq_iff {a b c a' b' c' : ℂ} (h : (![a, b, c] : Fin 3 → ℂ) ≠ 0)
    (h' : (![a', b', c'] : Fin 3 → ℂ) ≠ 0) :
    (Projectivization.mk ℂ _ h : CP2) = Projectivization.mk ℂ _ h' ↔
      ∃ t : ℂ, t * a' = a ∧ t * b' = b ∧ t * c' = c := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, congrFun ht 0, congrFun ht 1, congrFun ht 2⟩
  · rintro ⟨t, h0, h1, h2⟩
    refine ⟨t, ?_⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem ne0 (b c : ℂ) : (![1, b, c] : Fin 3 → ℂ) ≠ 0 :=
  fun h => one_ne_zero (α := ℂ) (congrFun h 0)

theorem ne1 (a c : ℂ) : (![a, 1, c] : Fin 3 → ℂ) ≠ 0 :=
  fun h => one_ne_zero (α := ℂ) (congrFun h 1)

theorem ne2 (a b : ℂ) : (![a, b, 1] : Fin 3 → ℂ) ≠ 0 :=
  fun h => one_ne_zero (α := ℂ) (congrFun h 2)

theorem cont_mk {X : Type*} [TopologicalSpace X] {a b c : X → ℂ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hn : ∀ x, (![a x, b x, c x] : Fin 3 → ℂ) ≠ 0) :
    Continuous (fun x => (Projectivization.mk ℂ (![a x, b x, c x]) (hn x) : CP2)) := by
  have h1 : Continuous (fun x => (![a x, b x, c x] : Fin 3 → ℂ)) := by
    refine continuous_pi (fun i => ?_)
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have h2 : Continuous
      (fun x => (⟨![a x, b x, c x], hn x⟩ : {v : Fin 3 → ℂ // v ≠ 0})) := h1.subtype_mk hn
  have h3 : Continuous
      (Quotient.mk (projectivizationSetoid ℂ (Fin 3 → ℂ))) := continuous_quot_mk
  exact h3.comp h2

noncomputable def inv0 (v : {v : Fin 3 → ℂ // v ≠ 0}) : Fin 3 × Fin 3 → ℂ :=
  fun q => v.1 q.1 * conj (v.1 q.2) / ((‖v.1‖ : ℂ) ^ 2)

noncomputable def inv1 : CP2 → Fin 3 × Fin 3 → ℂ :=
  Projectivization.lift inv0 (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t h
    simp only at h
    subst h
    have ht : t ≠ 0 := by
      rintro rfl
      exact ha (zero_smul _ _)
    funext q
    have hb' : (‖b‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr hb
    have ht' : (‖t‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr ht
    have key : t * conj t = (‖t‖ : ℂ) ^ 2 := Complex.mul_conj' t
    show (t * b q.1) * conj (t * b q.2) / ((‖t • b‖ : ℝ) : ℂ) ^ 2
      = b q.1 * conj (b q.2) / ((‖b‖ : ℂ) ^ 2)
    rw [norm_smul, Complex.ofReal_mul, map_mul, div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero ht' hb'))
      (pow_ne_zero 2 hb')]
    calc t * b q.1 * (conj t * conj (b q.2)) * (‖b‖ : ℂ) ^ 2
        = (t * conj t) * (b q.1 * conj (b q.2)) * (‖b‖ : ℂ) ^ 2 := by ring
      _ = b q.1 * conj (b q.2) * ((‖t‖ : ℂ) * (‖b‖ : ℂ)) ^ 2 := by
          rw [key]
          ring)

theorem inv0_cont : Continuous inv0 := by
  refine continuous_pi (fun q => ?_)
  have h1 : Continuous (fun v : {v : Fin 3 → ℂ // v ≠ 0} => v.1 q.1) :=
    (continuous_apply q.1).comp continuous_subtype_val
  have h2 : Continuous (fun v : {v : Fin 3 → ℂ // v ≠ 0} => v.1 q.2) :=
    (continuous_apply q.2).comp continuous_subtype_val
  have h3 : Continuous (fun v : {v : Fin 3 → ℂ // v ≠ 0} => ((‖v.1‖ : ℝ) : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).pow 2
  refine (h1.mul (Complex.continuous_conj.comp h2)).div h3 (fun v => ?_)
  exact pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr v.2)

theorem inv1_cont : Continuous inv1 := by
  have h : Continuous (Quotient.lift inv0 (fun a b (h : (projectivizationSetoid ℂ
      (Fin 3 → ℂ)) a b) => congrArg inv1 (Quotient.sound h :
        Quotient.mk (projectivizationSetoid ℂ (Fin 3 → ℂ)) a = Quotient.mk _ b))) :=
    inv0_cont.quotient_lift _
  have e : inv1 = Quotient.lift inv0 (fun a b (h : (projectivizationSetoid ℂ
      (Fin 3 → ℂ)) a b) => congrArg inv1 (Quotient.sound h :
        Quotient.mk (projectivizationSetoid ℂ (Fin 3 → ℂ)) a = Quotient.mk _ b)) := by
    funext p
    induction p using Projectivization.ind with
    | h v hv => rfl
  rw [e]
  exact h

theorem inv1_inj : Function.Injective inv1 := by
  intro p q h
  induction p using Projectivization.ind with
  | h v hv =>
  induction q using Projectivization.ind with
  | h w hw =>
  rw [Projectivization.mk_eq_mk_iff']
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw (funext hcon)
  have hv' : ((‖v‖ : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr hv)
  have hw' : ((‖w‖ : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr hw)
  have hh : ∀ i, v i * conj (v j) * ((‖w‖ : ℂ)) ^ 2 = w i * conj (w j) * ((‖v‖ : ℂ)) ^ 2 := by
    intro i
    have h1 : v i * conj (v j) / ((‖v‖ : ℂ)) ^ 2 = w i * conj (w j) / ((‖w‖ : ℂ)) ^ 2 :=
      congrFun h (i, j)
    rwa [div_eq_div_iff hv' hw'] at h1
  have hcj : conj (w j) ≠ 0 := (map_ne_zero _).mpr hj
  have hvj : conj (v j) ≠ 0 := by
    intro h0
    have h1 := hh j
    rw [h0, mul_zero, zero_mul] at h1
    exact mul_ne_zero (mul_ne_zero hj hcj) hv' h1.symm
  refine ⟨conj (w j) * ((‖v‖ : ℂ)) ^ 2 / (conj (v j) * ((‖w‖ : ℂ)) ^ 2), ?_⟩
  funext i
  show conj (w j) * ((‖v‖ : ℂ)) ^ 2 / (conj (v j) * ((‖w‖ : ℂ)) ^ 2) * w i = v i
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hvj hw')]
  have h1 := hh i
  linear_combination -h1

theorem t2CP2 : T2Space CP2 := T2Space.of_injective_continuous inv1_inj inv1_cont

/-! ### The chart at the removed point -/

noncomputable def P (v : Fin 2 → ℂ) : CP2 := Projectivization.mk ℂ (![1, v 0, v 1]) (ne0 _ _)

theorem P_cont : Continuous P :=
  cont_mk continuous_const (continuous_apply 0) (continuous_apply 1) _

theorem P_inj : Function.Injective P := by
  intro v w h
  obtain ⟨t, h0, h1, h2⟩ := (mk_eq_iff _ _).mp h
  have ht : t = 1 := by rwa [mul_one] at h0
  subst ht
  funext i
  fin_cases i
  · exact (h1.symm.trans (one_mul _))
  · exact (h2.symm.trans (one_mul _))

/-! ### The trace -/

noncomputable def f0 : (Disc × Disc) ⊕ (Disc × Disc) → CP2 :=
  Sum.elim (fun q => Projectivization.mk ℂ (![(q.1 : ℂ), q.2, 1]) (ne2 _ _))
    (fun q => Projectivization.mk ℂ (![(q.2 : ℂ), 1, conj (q.1 : ℂ)]) (ne1 _ _))

theorem f0_cont : Continuous f0 := by
  refine Continuous.sumElim ?_ ?_
  · exact cont_mk (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd) continuous_const _
  · exact cont_mk (continuous_subtype_val.comp continuous_snd) continuous_const
      (Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst)) _

theorem f0_rel : ∀ a b, TraceRel a b → f0 a = f0 b := by
  rintro _ _ ⟨x, y, p, hx, h1, h2⟩
  refine (mk_eq_iff _ _).mpr ⟨conj (x : ℂ), ?_, ?_, ?_⟩
  · rw [h1, ← mul_assoc, cm _ hx, one_mul]
  · rw [h2, cm _ hx]
  · rw [mul_one]

noncomputable def f1 : Trace → CP2 := Quot.lift f0 f0_rel

theorem f1_cont : Continuous f1 := continuous_quot_lift f0_rel f0_cont

theorem mixed (x y a b : Disc)
    (h : f0 (.inr (x, y)) = f0 (.inl (a, b))) :
    TraceRel (.inr (x, y)) (.inl (a, b)) := by
  obtain ⟨t, h0, h1, h2⟩ := (mk_eq_iff _ _).mp h
  rw [mul_one] at h2
  subst h2
  have hn : ‖(x : ℂ)‖ * ‖(b : ℂ)‖ = 1 := by
    have := congrArg norm h1
    rwa [norm_mul, Complex.norm_conj, norm_one] at this
  have hx1 : ‖(x : ℂ)‖ = 1 := by
    refine le_antisymm (disc_norm x) ?_
    calc (1 : ℝ) = ‖(x : ℂ)‖ * ‖(b : ℂ)‖ := hn.symm
      _ ≤ ‖(x : ℂ)‖ * 1 := mul_le_mul_of_nonneg_left (disc_norm b) (norm_nonneg _)
      _ = ‖(x : ℂ)‖ := mul_one _
  refine TraceRel.glue x y (a, b) hx1 ?_ ?_
  · show (a : ℂ) = x * y
    rw [← h0, ← mul_assoc, mc _ hx1, one_mul]
  · show (b : ℂ) = x
    calc (b : ℂ) = (x * conj (x : ℂ)) * b := by rw [mc _ hx1, one_mul]
      _ = x * (conj (x : ℂ) * b) := by ring
      _ = x := by rw [h1, mul_one]

theorem f1_inj : Function.Injective f1 := by
  intro p q
  induction p using Quot.ind with
  | mk p =>
  induction q using Quot.ind with
  | mk q =>
  intro h
  rcases p with ⟨a, b⟩ | ⟨x, y⟩ <;> rcases q with ⟨a', b'⟩ | ⟨x', y'⟩
  · obtain ⟨t, h0, h1, h2⟩ := (mk_eq_iff _ _).mp h
    rw [mul_one] at h2
    subst h2
    rw [one_mul] at h0 h1
    have ea : a = a' := Subtype.ext h0.symm
    have eb : b = b' := Subtype.ext h1.symm
    rw [ea, eb]
  · exact (Quot.sound (mixed x' y' a b h.symm)).symm
  · exact Quot.sound (mixed x y a' b' h)
  · obtain ⟨t, h0, h1, h2⟩ := (mk_eq_iff _ _).mp h
    rw [mul_one] at h1
    subst h1
    rw [one_mul] at h0 h2
    have ex : x = x' := Subtype.ext ((starRingEnd ℂ).injective h2.symm)
    have ey : y = y' := Subtype.ext h0.symm
    rw [ex, ey]

theorem f1_avoid (p : Trace) (v : Fin 2 → ℂ) (hv : ‖v‖ < 1) : f1 p ≠ P v := by
  have hv0 : ‖v 0‖ < 1 := (norm_le_pi_norm v 0).trans_lt hv
  have hv1 : ‖v 1‖ < 1 := (norm_le_pi_norm v 1).trans_lt hv
  have key : ∀ t z : ℂ, ‖t‖ ≤ 1 → ‖z‖ < 1 → t * z ≠ 1 := by
    intro t z ht hz h
    have h1 : ‖t‖ * ‖z‖ = 1 := by
      rw [← norm_mul, h, norm_one]
    have h2 : ‖t‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    linarith
  induction p using Quot.ind with
  | mk p =>
  intro h
  rcases p with ⟨a, b⟩ | ⟨x, y⟩
  · obtain ⟨t, h0, h1, h2⟩ := (mk_eq_iff _ _).mp h
    rw [mul_one] at h0
    subst h0
    exact key _ _ (disc_norm a) hv1 h2
  · obtain ⟨t, h0, h1, h2⟩ := (mk_eq_iff _ _).mp h
    rw [mul_one] at h0
    subst h0
    exact key _ _ (disc_norm y) hv0 h1

theorem f1_surj (p : CP2) (hp : ∀ v : Fin 2 → ℂ, ‖v‖ < 1 → p ≠ P v) : ∃ q, f1 q = p := by
  induction p using Projectivization.ind with
  | h v hv =>
  have ev : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  have hv' : (![v 0, v 1, v 2] : Fin 3 → ℂ) ≠ 0 := by rwa [← ev]
  have emk : (Projectivization.mk ℂ v hv : CP2) = Projectivization.mk ℂ _ hv' := by
    congr 1
  rw [emk] at hp ⊢
  have hmax : ‖v 0‖ ≤ max ‖v 1‖ ‖v 2‖ := by
    by_contra hcon
    rw [not_le, max_lt_iff] at hcon
    have h0 : 0 < ‖v 0‖ := (norm_nonneg _).trans_lt hcon.1
    have h0' : v 0 ≠ 0 := norm_pos_iff.mp h0
    refine hp ![v 1 / v 0, v 2 / v 0] ?_ ?_
    · rw [pi_norm_lt_iff one_pos]
      intro i
      fin_cases i
      · show ‖v 1 / v 0‖ < 1
        rw [norm_div, div_lt_one h0]
        exact hcon.1
      · show ‖v 2 / v 0‖ < 1
        rw [norm_div, div_lt_one h0]
        exact hcon.2
    · refine (mk_eq_iff _ _).mpr ⟨v 0, mul_one _, ?_, ?_⟩
      · exact mul_div_cancel₀ _ h0'
      · exact mul_div_cancel₀ _ h0'
  by_cases h12 : ‖v 1‖ ≤ ‖v 2‖
  · rw [max_eq_right h12] at hmax
    have h2 : v 2 ≠ 0 := by
      intro h
      rw [h, norm_zero] at h12 hmax
      apply hv'
      rw [h, norm_le_zero_iff.mp h12, norm_le_zero_iff.mp hmax]
      funext i
      fin_cases i <;> rfl
    have h2p : 0 < ‖v 2‖ := norm_pos_iff.mpr h2
    refine ⟨Quot.mk _ (.inl (⟨v 0 / v 2, ?_⟩, ⟨v 1 / v 2, ?_⟩)), ?_⟩
    · rw [mem_closedBall_zero_iff, norm_div, div_le_one h2p]
      exact hmax
    · rw [mem_closedBall_zero_iff, norm_div, div_le_one h2p]
      exact h12
    · refine Eq.symm ((mk_eq_iff _ _).mpr ⟨v 2, ?_, ?_, mul_one _⟩)
      · exact mul_div_cancel₀ _ h2
      · exact mul_div_cancel₀ _ h2
  · rw [not_le] at h12
    rw [max_eq_left h12.le] at hmax
    have h1p : 0 < ‖v 1‖ := (norm_nonneg _).trans_lt h12
    have h1 : v 1 ≠ 0 := norm_pos_iff.mp h1p
    refine ⟨Quot.mk _ (.inr (⟨conj (v 2 / v 1), ?_⟩, ⟨v 0 / v 1, ?_⟩)), ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_conj, norm_div, div_le_one h1p]
      exact h12.le
    · rw [mem_closedBall_zero_iff, norm_div, div_le_one h1p]
      exact hmax
    · refine Eq.symm ((mk_eq_iff _ _).mpr ⟨v 1, ?_, mul_one _, ?_⟩)
      · exact mul_div_cancel₀ _ h1
      · show v 1 * conj (conj (v 2 / v 1)) = v 2
        rw [Complex.conj_conj]
        exact mul_div_cancel₀ _ h1

/-! ### The surgery -/

noncomputable def k0 : (Circ × Disc) ⊕ (Disc × Circ) → Fin 2 → ℂ :=
  Sum.elim (fun q => ![(q.2 : ℂ) * conj (q.1 : ℂ), conj (q.1 : ℂ)])
    (fun q => ![conj (q.2 : ℂ), conj (q.1 : ℂ) * conj (q.2 : ℂ)])

theorem k0_cont : Continuous k0 := by
  have c1 : Continuous (fun q : Circ × Disc => conj (q.1 : ℂ)) :=
    Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst)
  have c2 : Continuous (fun q : Circ × Disc => (q.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have c3 : Continuous (fun q : Disc × Circ => conj (q.1 : ℂ)) :=
    Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst)
  have c4 : Continuous (fun q : Disc × Circ => conj (q.2 : ℂ)) :=
    Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd)
  refine Continuous.sumElim ?_ ?_
  · refine continuous_pi (fun i => ?_)
    fin_cases i
    · exact c2.mul c1
    · exact c1
  · refine continuous_pi (fun i => ?_)
    fin_cases i
    · exact c4
    · exact c3.mul c4

theorem norm_vec {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a‖ = 1 ∨ ‖b‖ = 1) :
    ‖(![a, b] : Fin 2 → ℂ)‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    · exact ha
    · exact hb
  · rcases h with h | h
    · rw [← h]
      exact norm_le_pi_norm (![a, b] : Fin 2 → ℂ) 0
    · rw [← h]
      exact norm_le_pi_norm (![a, b] : Fin 2 → ℂ) 1

theorem k0_norm (q : (Circ × Disc) ⊕ (Disc × Circ)) : ‖k0 q‖ = 1 := by
  rcases q with ⟨u, v⟩ | ⟨x, v⟩
  · refine norm_vec ?_ ?_ (Or.inr ?_)
    · rw [norm_mul, Complex.norm_conj, circ_norm, mul_one]
      exact disc_norm v
    · rw [Complex.norm_conj, circ_norm]
    · rw [Complex.norm_conj, circ_norm]
  · refine norm_vec ?_ ?_ (Or.inl ?_)
    · rw [Complex.norm_conj, circ_norm]
    · rw [norm_mul, Complex.norm_conj, Complex.norm_conj, circ_norm, mul_one]
      exact disc_norm x
    · rw [Complex.norm_conj, circ_norm]

theorem vec_eq {a b a' b' : ℂ} (h0 : a = a') (h1 : b = b') :
    (![a, b] : Fin 2 → ℂ) = ![a', b'] := by rw [h0, h1]

theorem k0_rel : ∀ a b, SurgeryRel a b → k0 a = k0 b := by
  rintro _ _ ⟨x, y, p, hx, h1, h2⟩
  refine vec_eq ?_ ?_
  · rw [h1, h2, map_mul, ← mul_assoc, mc _ hx, one_mul]
  · rw [h1, map_mul]

noncomputable def k1 : Surgery → Fin 2 → ℂ := Quot.lift k0 k0_rel

theorem k1_cont : Continuous k1 := continuous_quot_lift k0_rel k0_cont

theorem k1_norm (m : Surgery) : ‖k1 m‖ = 1 := by
  induction m using Quot.ind with
  | mk m => exact k0_norm m

theorem k0_mixed (x : Disc) (y u : Circ) (v : Disc) (h : k0 (.inr (x, y)) = k0 (.inl (u, v))) :
    SurgeryRel (.inr (x, y)) (.inl (u, v)) := by
  have h0 : conj (y : ℂ) = v * conj (u : ℂ) := congrFun h 0
  have h1 : conj (x : ℂ) * conj (y : ℂ) = conj (u : ℂ) := congrFun h 1
  have hu : (u : ℂ) = x * y := by
    apply (starRingEnd ℂ).injective
    rw [← h1, map_mul]
  have hx : ‖(x : ℂ)‖ = 1 := by
    have := congrArg norm hu
    rw [norm_mul, circ_norm, circ_norm, mul_one] at this
    exact this.symm
  refine SurgeryRel.glue x y (u, v) hx hu ?_
  show (v : ℂ) = x
  calc (v : ℂ) = v * (conj (u : ℂ) * u) := by rw [cm _ (circ_norm u), mul_one]
    _ = (v * conj (u : ℂ)) * u := by ring
    _ = conj (y : ℂ) * (x * y) := by rw [← h0, hu]
    _ = (conj (y : ℂ) * y) * x := by ring
    _ = x := by rw [cm _ (circ_norm y), one_mul]

theorem k1_inj : Function.Injective k1 := by
  intro p q
  induction p using Quot.ind with
  | mk p =>
  induction q using Quot.ind with
  | mk q =>
  intro h
  have h : k0 p = k0 q := h
  rcases p with ⟨u, v⟩ | ⟨x, y⟩ <;> rcases q with ⟨u', v'⟩ | ⟨x', y'⟩
  · have h0 : (v : ℂ) * conj (u : ℂ) = v' * conj (u' : ℂ) := congrFun h 0
    have h1 : conj (u : ℂ) = conj (u' : ℂ) := congrFun h 1
    have eu : u = u' := Subtype.ext ((starRingEnd ℂ).injective h1)
    subst eu
    have ev : v = v' := by
      apply Subtype.ext
      calc (v : ℂ) = v * (conj (u : ℂ) * u) := by rw [cm _ (circ_norm u), mul_one]
        _ = (v * conj (u : ℂ)) * u := by ring
        _ = (v' * conj (u : ℂ)) * u := by rw [h0]
        _ = v' * (conj (u : ℂ) * u) := by ring
        _ = v' := by rw [cm _ (circ_norm u), mul_one]
    rw [ev]
  · exact (Quot.sound (k0_mixed x' y' u v h.symm)).symm
  · exact Quot.sound (k0_mixed x y u' v' h)
  · have h0 : conj (y : ℂ) = conj (y' : ℂ) := congrFun h 0
    have h1 : conj (x : ℂ) * conj (y : ℂ) = conj (x' : ℂ) * conj (y' : ℂ) := congrFun h 1
    have ey : y = y' := Subtype.ext ((starRingEnd ℂ).injective h0)
    subst ey
    have ex : x = x' := by
      apply Subtype.ext
      apply (starRingEnd ℂ).injective
      have hy : conj (y : ℂ) ≠ 0 := by
        intro hz
        have := cm _ (circ_norm y)
        rw [hz, zero_mul] at this
        exact zero_ne_one this
      exact mul_right_cancel₀ hy h1
    rw [ex]

theorem k1_surj (w : Fin 2 → ℂ) (hw : ‖w‖ = 1) : ∃ m, k1 m = w := by
  have h0 : ‖w 0‖ ≤ 1 := hw ▸ norm_le_pi_norm w 0
  have h1 : ‖w 1‖ ≤ 1 := hw ▸ norm_le_pi_norm w 1
  by_cases h : ‖w 1‖ = 1
  · refine ⟨Quot.mk _ (.inl (⟨conj (w 1), ?_⟩, ⟨w 0 * conj (w 1), ?_⟩)), ?_⟩
    · rw [mem_sphere_zero_iff_norm, Complex.norm_conj]
      exact h
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_conj, h, mul_one]
      exact h0
    · funext i
      fin_cases i
      · show w 0 * conj (w 1) * conj (conj (w 1)) = w 0
        rw [Complex.conj_conj, mul_assoc, cm _ h, mul_one]
      · show conj (conj (w 1)) = w 1
        rw [Complex.conj_conj]
  · have h' : ‖w 0‖ = 1 := by
      refine le_antisymm h0 ?_
      by_contra hcon
      rw [not_le] at hcon
      have : ‖w‖ < 1 := by
        rw [pi_norm_lt_iff one_pos]
        intro i
        fin_cases i
        · exact hcon
        · exact lt_of_le_of_ne h1 h
      exact absurd hw this.ne
    refine ⟨Quot.mk _ (.inr (⟨w 0 * conj (w 1), ?_⟩, ⟨conj (w 0), ?_⟩)), ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_conj, h', one_mul]
      exact h1
    · rw [mem_sphere_zero_iff_norm, Complex.norm_conj]
      exact h'
    · funext i
      fin_cases i
      · show conj (conj (w 0)) = w 0
        rw [Complex.conj_conj]
      · show conj (w 0 * conj (w 1)) * conj (conj (w 0)) = w 1
        rw [map_mul, Complex.conj_conj, Complex.conj_conj]
        calc conj (w 0) * w 1 * w 0 = (conj (w 0) * w 0) * w 1 := by ring
          _ = w 1 := by rw [cm _ h', one_mul]

theorem f1_toTrace (m : Surgery) : f1 m.toTrace = P (k1 m) := by
  induction m using Quot.ind with
  | mk m =>
  rcases m with ⟨u, v⟩ | ⟨x, y⟩
  · refine Eq.symm ((mk_eq_iff _ _).mpr ⟨conj (u : ℂ), cm _ (circ_norm u), ?_, mul_one _⟩)
    exact mul_comm _ _
  · refine Eq.symm ((mk_eq_iff _ _).mpr ⟨conj (y : ℂ), cm _ (circ_norm y), mul_one _, ?_⟩)
    exact mul_comm _ _

/-! ### The round ball and the bidisc -/

theorem exists_g : ∃ g : E4 ≃ₜ (Fin 2 → ℂ),
    (∀ x, ‖g x‖ < 1 ↔ ‖x‖ < 1) ∧ (∀ x, ‖g x‖ ≤ 1 ↔ ‖x‖ ≤ 1) := by
  let L : E4 ≃ₜ (Fin 2 → ℂ) := (EuclideanSpace.equiv (Fin 2) ℂ).toHomeomorph
  let s : Set E4 := L ⁻¹' Metric.closedBall 0 1
  have hint : interior s = L ⁻¹' Metric.ball 0 1 := by
    rw [← L.preimage_interior, interior_closedBall _ one_ne_zero]
  have hcl : closure s = s := (Metric.isClosed_closedBall.preimage L.continuous).closure_eq
  have hc : Convex ℝ s := by
    intro x hx y hy a b ha hb hab
    have h1 := convex_closedBall (0 : Fin 2 → ℂ) 1 hx hy ha hb hab
    have h2 : L (a • x + b • y) = a • L x + b • L y := by
      funext i
      rfl
    show L (a • x + b • y) ∈ Metric.closedBall (0 : Fin 2 → ℂ) 1
    rw [h2]
    exact h1
  have hL0 : L 0 = 0 := by
    funext i
    rfl
  have hne : (interior s).Nonempty := by
    refine ⟨0, ?_⟩
    rw [hint]
    show L 0 ∈ Metric.ball (0 : Fin 2 → ℂ) 1
    rw [hL0]
    exact Metric.mem_ball_self one_pos
  have hb : Bornology.IsBounded s :=
    (L.isCompact_preimage.mpr (isCompact_closedBall _ _)).isBounded
  obtain ⟨h, h1, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  rw [hint] at h1
  rw [hcl] at h2
  have aux : ∀ (A : Set E4) (x : E4), h.symm x ∈ A ↔ x ∈ h '' A := by
    intro A x
    constructor
    · intro hx
      exact ⟨h.symm x, hx, h.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [h.symm_apply_apply]
  refine ⟨h.symm.trans L, fun x => ?_, fun x => ?_⟩
  · rw [← mem_ball_zero_iff, ← mem_ball_zero_iff, ← h1, ← aux]
    exact Iff.rfl
  · rw [← mem_closedBall_zero_iff, ← mem_closedBall_zero_iff, ← h2, ← aux]
    exact Iff.rfl

theorem all : type_of% @main := by
  obtain ⟨g, hlt, hle⟩ := exists_g
  haveI := t2CP2
  haveI cD : CompactSpace Disc := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI cC : CompactSpace Circ := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  haveI cB : CompactSpace (Metric.closedBall (0 : E4) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have heq : ∀ x, ‖g x‖ = 1 ↔ ‖x‖ = 1 := by
    intro x
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, hlt, hle]
  let β : C(Metric.closedBall (0 : E4) 1, CP2) :=
    ⟨fun x => P (g x.1), P_cont.comp (g.continuous.comp continuous_subtype_val)⟩
  have hβinj : Function.Injective β := by
    intro x y h
    exact Subtype.ext (g.injective (P_inj h))
  have hβ : Topology.IsEmbedding β := (β.continuous.isClosedEmbedding hβinj).isEmbedding
  have hmem : ∀ p : CP2, p ∈ β '' {x | ‖(x : E4)‖ < 1} ↔ ∃ v : Fin 2 → ℂ, ‖v‖ < 1 ∧ p = P v := by
    intro p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g x.1, (hlt _).mpr hx, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have h1 : ‖g.symm v‖ < 1 := by
        rw [← hlt, g.apply_symm_apply]
        exact hv
      refine ⟨⟨g.symm v, mem_closedBall_zero_iff.mpr h1.le⟩, h1, ?_⟩
      show P (g (g.symm v)) = P v
      rw [g.apply_symm_apply]
  have hav : ∀ q : Trace, f1 q ∉ β '' {x | ‖(x : E4)‖ < 1} := by
    intro q hq
    obtain ⟨v, hv, h⟩ := (hmem _).mp hq
    exact f1_avoid q v hv h
  let F : Trace → {p : CP2 // p ∉ β '' {x | ‖(x : E4)‖ < 1}} := fun q => ⟨f1 q, hav q⟩
  have hF : Function.Bijective F := by
    constructor
    · intro p q h
      exact f1_inj (congrArg Subtype.val h)
    · rintro ⟨p, hp⟩
      obtain ⟨q, hq⟩ := f1_surj p (fun v hv h => hp ((hmem p).mpr ⟨v, hv, h⟩))
      exact ⟨q, Subtype.ext hq⟩
  have hFc : Continuous (Equiv.ofBijective F hF) := f1_cont.subtype_mk hav
  have hk : ∀ m : Surgery, g.symm (k1 m) ∈ Metric.sphere (0 : E4) 1 := by
    intro m
    rw [mem_sphere_zero_iff_norm, ← heq, g.apply_symm_apply]
    exact k1_norm m
  let K : Surgery → Metric.sphere (0 : E4) 1 := fun m => ⟨g.symm (k1 m), hk m⟩
  have hK : Function.Bijective K := by
    constructor
    · intro p q h
      exact k1_inj (g.symm.injective (congrArg Subtype.val h))
    · rintro ⟨w, hw⟩
      obtain ⟨m, hm⟩ := k1_surj (g w) ((heq w).mpr (mem_sphere_zero_iff_norm.mp hw))
      refine ⟨m, Subtype.ext ?_⟩
      show g.symm (k1 m) = w
      rw [hm, g.symm_apply_apply]
  have hKc : Continuous (Equiv.ofBijective K hK) :=
    (g.symm.continuous.comp k1_cont).subtype_mk hk
  refine ⟨β, hFc.homeoOfEquivCompactToT2, hKc.homeoOfEquivCompactToT2, hβ, ?_, ?_, ?_⟩
  · intro m
    show f1 m.toTrace = P (g (g.symm (k1 m)))
    rw [g.apply_symm_apply]
    exact f1_toTrace m
  · intro a b
    exact ⟨ne2 _ _, rfl⟩
  · intro x y
    exact ⟨ne1 _ _, rfl⟩

end OMA.mo_424095_proof

theorem OMA.solution : type_of% @OMA.S_mo_424095.main := @OMA.mo_424095_proof.all
