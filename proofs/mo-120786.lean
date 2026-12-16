import OMAStatements.S_mo_120786
import Mathlib

/-! Own disproof. The tropicalization hypothesis does not see the value of the coefficient: for
every `t ≥ 0` and every nonzero `r`, the tropical curve of `r T^t + x + y + xy = 0` is the local
smoothing `L_t`. (Orders: from `(1 + x)(1 + y) = 1 - c` and `x + y (1 + x) = -c` one reads off the
possible pairs; conversely `x = T^p`, `y = -(c + x)/(1 + x)` realises every point.) Hence the
constant coefficient `a ≡ 2` satisfies all hypotheses, but `HasNode 2` would force
`2 = 1`. -/

namespace OMA.P_mo_120786
open OMA.S_mo_120786 HahnSeries

lemma oT {z : Series} (hz : z ≠ 0) : z.orderTop = (z.order : WithTop ℝ) :=
  (order_eq_orderTop_of_ne_zero hz).symm

lemma ord_eq {z : Series} (hz : z ≠ 0) {r : ℝ} (h : z.orderTop = (r : WithTop ℝ)) :
    z.order = r :=
  WithTop.coe_inj.mp ((order_eq_orderTop_of_ne_zero hz).trans h)

lemma ne_of_oT {z : Series} {r : ℝ} (h : z.orderTop = (r : WithTop ℝ)) : z ≠ 0 := by
  intro hz
  rw [hz, orderTop_zero] at h
  exact WithTop.top_ne_coe h

lemma v_one : (1 : Series).orderTop = 0 := orderTop_one

lemma v_single (a : ℝ) {r : ℂ} (hr : r ≠ 0) : (single a r : Series).orderTop = (a : WithTop ℝ) :=
  orderTop_single hr

/-- `v(-c) = t` for `c = 2 T^t`. -/
lemma v_negc (t : ℝ) : (-(single t (2 : ℂ)) : Series).orderTop = (t : WithTop ℝ) := by
  rw [orderTop_neg, v_single t two_ne_zero]

lemma v_one_sub_c {t : ℝ} (ht : 0 ≤ t) : ((1 : Series) - single t (2 : ℂ)).orderTop = 0 := by
  rcases ht.lt_or_eq with ht | ht
  · rw [sub_eq_add_neg, orderTop_add_eq_left (by rw [v_one, v_negc]; exact_mod_cast ht), v_one]
  · subst ht
    rw [← single_zero_one, ← single_sub]
    have : ((1 : ℂ) - 2) ≠ 0 := by norm_num
    rw [v_single 0 this]
    try rfl

/-- Adding a term of order `≥ ↑q` with `0 < q` to `1`. -/
lemma v_one_add_pos {x : Series} {p : ℝ} (hx : x.orderTop = (p : WithTop ℝ)) (hp : 0 < p) :
    ((1 : Series) + x).orderTop = 0 := by
  rw [orderTop_add_eq_left (by rw [v_one, hx]; exact_mod_cast hp), v_one]

lemma v_one_add_nonneg {x : Series} {p : ℝ} (hx : x.orderTop = (p : WithTop ℝ)) (hp : 0 ≤ p) :
    0 ≤ ((1 : Series) + x).orderTop := by
  have h := min_orderTop_le_orderTop_add (x := (1 : Series)) (y := x)
  rw [v_one, hx] at h
  have h0 : (0 : WithTop ℝ) ≤ (p : WithTop ℝ) := by exact_mod_cast hp
  rwa [min_eq_left h0] at h

/-! ### The inclusion `tropicalization ⊆ localSmoothing`. -/

section Subset
variable {t : ℝ} {x y : Series}

lemma case_neg (ht : 0 ≤ t) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : single t (2 : ℂ) + x + y + x * y = 0) (hp : x.order < 0) : y.order = 0 := by
  have hvx := oT hx
  have h1x : ((1 : Series) + x).orderTop = (x.order : WithTop ℝ) := by
    rw [orderTop_add_eq_right (by rw [v_one, hvx]; exact_mod_cast hp), hvx]
  have hE3 : ((1 : Series) + x) * (1 + y) = 1 - single t (2 : ℂ) := by linear_combination h
  have hm := congrArg orderTop hE3
  rw [orderTop_mul, h1x, v_one_sub_c ht] at hm
  have h1y : ((1 : Series) + y).orderTop = ((-x.order : ℝ) : WithTop ℝ) := by
    cases h1 : ((1 : Series) + y).orderTop using WithTop.recTopCoe with
    | top =>
      rw [h1] at hm
      simp at hm
    | coe r =>
      rw [h1] at hm
      have : x.order + r = 0 := by exact_mod_cast hm
      congr 1
      linarith
  have hneg1 : (-1 : Series).orderTop = 0 := by rw [orderTop_neg, v_one]
  have hy' : ((1 : Series) + y + -1).orderTop = 0 := by
    rw [orderTop_add_eq_right (by rw [hneg1, h1y]; exact_mod_cast (by linarith : (0 : ℝ) < -x.order)),
      hneg1]
  have : (1 : Series) + y + -1 = y := by ring
  rw [this] at hy'
  exact ord_eq hy hy'

lemma case_zero_pos (hx : x ≠ 0) (hy : y ≠ 0)
    (h : single t (2 : ℂ) + x + y + x * y = 0) (hp : x.order = 0) (hq : 0 < y.order)
    (ht : 0 < t) : False := by
  have hvx : x.orderTop = ((0 : ℝ) : WithTop ℝ) := by rw [oT hx, hp]
  have hvy := oT hy
  have h1x := v_one_add_nonneg hvx le_rfl
  have hE1 : x + y * (1 + x) = -(single t (2 : ℂ)) := by linear_combination h
  have hlt : x.orderTop < (y * (1 + x)).orderTop := by
    rw [orderTop_mul, hvx, hvy]
    calc ((0 : ℝ) : WithTop ℝ) < (y.order : WithTop ℝ) := by exact_mod_cast hq
      _ ≤ (y.order : WithTop ℝ) + (1 + x).orderTop := le_add_of_nonneg_right h1x
  have h2 := orderTop_add_eq_left hlt
  rw [hE1, v_negc, hvx] at h2
  have : t = 0 := by exact_mod_cast h2
  linarith

lemma case_lt (hx : x ≠ 0) (hy : y ≠ 0)
    (h : single t (2 : ℂ) + x + y + x * y = 0) (hp : 0 < x.order) (hpq : x.order < y.order) :
    x.order = t := by
  have hvx := oT hx
  have hvy := oT hy
  have h1x := v_one_add_pos hvx hp
  have hE1 : x + y * (1 + x) = -(single t (2 : ℂ)) := by linear_combination h
  have hlt : x.orderTop < (y * (1 + x)).orderTop := by
    rw [orderTop_mul, hvx, hvy, h1x, add_zero]
    exact_mod_cast hpq
  have h2 := orderTop_add_eq_left hlt
  rw [hE1, v_negc, hvx] at h2
  exact_mod_cast h2.symm

lemma case_eq (hx : x ≠ 0) (hy : y ≠ 0)
    (h : single t (2 : ℂ) + x + y + x * y = 0) (hp : 0 < x.order) (hpq : x.order = y.order) :
    x.order ≤ t := by
  have hvx := oT hx
  have hvy := oT hy
  have h1x := v_one_add_pos hvx hp
  have hE1 : x + y * (1 + x) = -(single t (2 : ℂ)) := by linear_combination h
  have h2 := min_orderTop_le_orderTop_add (x := x) (y := y * (1 + x))
  rw [hE1, v_negc, orderTop_mul, hvx, hvy, h1x, add_zero, ← hpq, min_self] at h2
  exact_mod_cast h2

lemma ls_swap {t a b : ℝ} (h : (a, b) ∈ localSmoothing t) : (b, a) ∈ localSmoothing t := by
  simp only [localSmoothing, Set.mem_setOf_eq] at h ⊢
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith [h.1], by linarith [h.2.1], h.2.2.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))

lemma subset_main (ht : 0 ≤ t) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : single t (2 : ℂ) + x + y + x * y = 0) : (x.order, y.order) ∈ localSmoothing t := by
  have h' : single t (2 : ℂ) + y + x + y * x = 0 := by linear_combination h
  simp only [localSmoothing, Set.mem_setOf_eq]
  rcases lt_trichotomy x.order 0 with hp | hp | hp
  · exact Or.inl ⟨hp.le, case_neg ht hx hy h hp⟩
  · rcases lt_trichotomy y.order 0 with hq | hq | hq
    · exact Or.inr (Or.inl ⟨hp, hq.le⟩)
    · exact Or.inl ⟨hp.le, hq⟩
    · have ht0 : t = 0 := by
        by_contra hne
        exact case_zero_pos hx hy h hp hq (lt_of_le_of_ne ht (Ne.symm hne))
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hp, ht0], by rw [ht0]; exact hq.le⟩)))
  · rcases lt_trichotomy y.order 0 with hq | hq | hq
    · have := case_neg ht hy hx h' hq
      linarith
    · have ht0 : t = 0 := by
        by_contra hne
        exact case_zero_pos hy hx h' hq hp (lt_of_le_of_ne ht (Ne.symm hne))
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [ht0]; exact hp.le, by rw [hq, ht0]⟩)))
    · rcases lt_trichotomy x.order y.order with hpq | hpq | hpq
      · have := case_lt hx hy h hp hpq
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨this, by rw [← this]; exact hpq.le⟩)))
      · have := case_eq hx hy h hp hpq
        exact Or.inr (Or.inr (Or.inl ⟨hp.le, this, hpq.symm⟩))
      · have := case_lt hy hx h' hq hpq
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [← this]; exact hpq.le, this⟩)))

end Subset

/-! ### The inclusion `localSmoothing ⊆ tropicalization`. -/

lemma half {t : ℝ} (ht : 0 ≤ t) (p : ℝ) :
    ∃ x y : Series, x ≠ 0 ∧ y ≠ 0 ∧ single t (2 : ℂ) + x + y + x * y = 0 ∧
      x.order = p ∧ y.order = max 0 (min p t) := by
  set c : Series := single t (2 : ℂ) with hc
  set x : Series := single p (1 : ℂ) with hxdef
  have hvx : x.orderTop = (p : WithTop ℝ) := v_single p one_ne_zero
  have hx0 : x ≠ 0 := ne_of_oT hvx
  have hvc : c.orderTop = (t : WithTop ℝ) := v_single t two_ne_zero
  -- orders of `1 + x` and `c + x`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ((1 : Series) + x).orderTop = (a : WithTop ℝ) ∧ a = min p 0 := by
    rcases lt_trichotomy p 0 with hp | hp | hp
    · refine ⟨p, ?_, (min_eq_left hp.le).symm⟩
      rw [orderTop_add_eq_right (by rw [v_one, hvx]; exact_mod_cast hp), hvx]
    · refine ⟨0, ?_, by rw [hp, min_self]⟩
      have : (1 : Series) + x = single 0 (2 : ℂ) := by
        rw [hxdef, hp, ← single_zero_one, ← single_add]
        norm_num
      rw [this, v_single 0 two_ne_zero]
      try rfl
    · exact ⟨0, v_one_add_pos hvx hp, (min_eq_right hp.le).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, (c + x).orderTop = (b : WithTop ℝ) ∧ b = min p t := by
    rcases lt_trichotomy p t with hp | hp | hp
    · refine ⟨p, ?_, (min_eq_left hp.le).symm⟩
      rw [orderTop_add_eq_right (by rw [hvc, hvx]; exact_mod_cast hp), hvx]
    · refine ⟨t, ?_, by rw [hp, min_self]⟩
      have : c + x = single t (3 : ℂ) := by
        rw [hc, hxdef, hp, ← single_add]
        norm_num
      rw [this, v_single t (by norm_num : (3 : ℂ) ≠ 0)]
    · refine ⟨t, ?_, (min_eq_right hp.le).symm⟩
      rw [orderTop_add_eq_left (by rw [hvc, hvx]; exact_mod_cast hp), hvc]
  have h1x : (1 : Series) + x ≠ 0 := ne_of_oT ha.1
  have hcx : c + x ≠ 0 := ne_of_oT hb.1
  set y : Series := -(c + x) * ((1 : Series) + x)⁻¹ with hydef
  have hy1 : y * (1 + x) = -(c + x) := by
    rw [hydef, mul_assoc, inv_mul_cancel₀ h1x, mul_one]
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hy1
    exact hcx (neg_eq_zero.mp hy1.symm)
  refine ⟨x, y, hx0, hy0, by linear_combination hy1, ord_eq hx0 hvx, ?_⟩
  have hm := congrArg orderTop hy1
  rw [orderTop_mul, orderTop_neg, oT hy0, ha.1, hb.1] at hm
  have hsum : y.order + a = b := by exact_mod_cast hm
  rw [ha.2] at hsum
  rw [hb.2] at hsum
  rcases le_total p 0 with hp | hp
  · rw [min_eq_left hp] at hsum
    have : min p t = p := min_eq_left (le_trans hp ht)
    rw [this] at hsum
    rw [max_eq_left (by rw [this]; exact hp)]
    linarith
  · rw [min_eq_right hp] at hsum
    rw [max_eq_right (le_min hp ht)]
    linarith

lemma trop_eq {t : ℝ} (ht : 0 ≤ t) :
    tropicalization (single t (2 : ℂ)) = localSmoothing t := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨x, y, hx, hy, h, hxy⟩
    have h1 : x.order = a := congrArg Prod.fst hxy
    have h2 : y.order = b := congrArg Prod.snd hxy
    rw [← h1, ← h2]
    exact subset_main ht hx hy h
  · intro hab
    have hab' := hab
    simp only [localSmoothing, Set.mem_setOf_eq] at hab'
    -- points produced by `half` and by its mirror image
    have direct : ∀ p, (∃ x y : Series, x ≠ 0 ∧ y ≠ 0 ∧ single t (2 : ℂ) + x + y + x * y = 0 ∧
        x.order = p ∧ y.order = max 0 (min p t)) := half ht
    rcases hab' with h | h | h | h | h
    · obtain ⟨x, y, hx, hy, he, hxo, hyo⟩ := direct a
      refine ⟨x, y, hx, hy, he, ?_⟩
      rw [hxo, hyo, h.2, min_eq_left (le_trans h.1 ht), max_eq_left h.1]
    · obtain ⟨x, y, hx, hy, he, hxo, hyo⟩ := direct b
      refine ⟨y, x, hy, hx, by linear_combination he, ?_⟩
      rw [hxo, hyo, h.1, min_eq_left (le_trans h.2 ht), max_eq_left h.2]
    · obtain ⟨x, y, hx, hy, he, hxo, hyo⟩ := direct a
      refine ⟨x, y, hx, hy, he, ?_⟩
      rw [hxo, hyo, h.2.2, min_eq_left h.2.1, max_eq_right h.1]
    · obtain ⟨x, y, hx, hy, he, hxo, hyo⟩ := direct a
      refine ⟨x, y, hx, hy, he, ?_⟩
      rw [hxo, hyo, h.2, min_eq_right h.1, max_eq_right ht]
    · obtain ⟨x, y, hx, hy, he, hxo, hyo⟩ := direct b
      refine ⟨y, x, hy, hx, by linear_combination he, ?_⟩
      rw [hxo, hyo, h.1, min_eq_right h.2, max_eq_right ht]

end OMA.P_mo_120786

open OMA.P_mo_120786 OMA.S_mo_120786 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120786.main) := by
  intro H
  have hcont : ∀ s : ℝ, 0 < s →
      ContinuousWithinAt (complexCoeff (fun _ => (2 : ℂ)) s) (Set.Ici 0) 0 := by
    intro s _
    have : Continuous (complexCoeff (fun _ => (2 : ℂ)) s) := by
      unfold complexCoeff
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    exact this.continuousWithinAt
  obtain ⟨x, y, _, _, h1, h2, h3⟩ :=
    H (fun _ => (2 : ℂ)) (fun _ _ => two_ne_zero) hcont (fun t ht => trop_eq ht)
  have : (1 : ℂ) = 0 := by linear_combination h1 - (1 + y) * h3
  exact one_ne_zero this
