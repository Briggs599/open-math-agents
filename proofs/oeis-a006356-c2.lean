import OMAStatements.S_oeis_a006356_c2
import Mathlib

namespace R9A006356

open Polynomial

/-! ### The polynomials -/

noncomputable def e (k j : ℕ) : ℝ := (-1) ^ ((j + 1) / 2) * (((k + j) / 2).choose j : ℝ)

theorem e_zero_of_lt {k j : ℕ} (h : k < j) : e k j = 0 := by
  unfold e
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem e_col_zero (k : ℕ) : e k 0 = 1 := by
  unfold e
  simp

theorem e_rec (k j : ℕ) : e (k + 2) (j + 1) = e k (j + 1) - (-1) ^ j * e (k + 1) j := by
  unfold e
  have h1 : (k + 2 + (j + 1)) / 2 = (k + (j + 1)) / 2 + 1 := by omega
  have h2 : (k + 1 + j) / 2 = (k + (j + 1)) / 2 := by omega
  have h3 : (-1 : ℝ) ^ ((j + 1 + 1) / 2) = -((-1) ^ j * (-1) ^ ((j + 1) / 2)) := by
    rcases Nat.even_or_odd' j with ⟨i, hi | hi⟩
    · have a1 : (j + 1 + 1) / 2 = i + 1 := by omega
      have a2 : (j + 1) / 2 = i := by omega
      have a3 : (-1 : ℝ) ^ j = 1 := by rw [hi, pow_mul]; norm_num
      rw [a1, a2, a3, pow_succ]; ring
    · have a1 : (j + 1 + 1) / 2 = i + 1 := by omega
      have a2 : (j + 1) / 2 = i + 1 := by omega
      have a3 : (-1 : ℝ) ^ j = -1 := by rw [hi, pow_succ, pow_mul]; norm_num
      rw [a1, a2, a3]; ring
  rw [h1, h2, h3, Nat.choose_succ_succ']
  push_cast
  ring

noncomputable def E (k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), e k j * x ^ j

theorem E_ext (k M : ℕ) (x : ℝ) (h : k + 1 ≤ M) :
    ∑ j ∈ Finset.range M, e k j * x ^ j = E k x := by
  unfold E
  symm
  apply Finset.sum_subset
  · intro a ha
    rw [Finset.mem_range] at ha ⊢
    omega
  · intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    rw [e_zero_of_lt (by omega), zero_mul]

theorem E_rec (k : ℕ) (x : ℝ) : E (k + 2) x = E k x - x * E (k + 1) (-x) := by
  have b1 : E (k + 2) x = ∑ j ∈ Finset.range (k + 2 + 1), e (k + 2) j * x ^ j := rfl
  have b2 : E (k + 1) (-x) = ∑ j ∈ Finset.range (k + 2), e (k + 1) j * (-x) ^ j := rfl
  have a1 : ∑ j ∈ Finset.range (k + 2 + 1), e (k + 2) j * x ^ j =
      ∑ j ∈ Finset.range (k + 2), e (k + 2) (j + 1) * x ^ (j + 1) + e (k + 2) 0 * x ^ 0 :=
    Finset.sum_range_succ' (fun j => e (k + 2) j * x ^ j) (k + 2)
  have a2 : ∑ j ∈ Finset.range (k + 2 + 1), e k j * x ^ j =
      ∑ j ∈ Finset.range (k + 2), e k (j + 1) * x ^ (j + 1) + e k 0 * x ^ 0 :=
    Finset.sum_range_succ' (fun j => e k j * x ^ j) (k + 2)
  have a3 : ∑ j ∈ Finset.range (k + 2), e (k + 2) (j + 1) * x ^ (j + 1) =
      ∑ j ∈ Finset.range (k + 2), e k (j + 1) * x ^ (j + 1) -
        x * ∑ j ∈ Finset.range (k + 2), e (k + 1) j * (-x) ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e_rec, neg_pow x j]
    ring
  rw [b1, b2, ← E_ext k (k + 2 + 1) x (by omega), a1, a2, a3, e_col_zero, e_col_zero]
  ring

theorem E_at_zero (k : ℕ) : E k 0 = 1 := by
  unfold E
  rw [Finset.sum_range_succ', Finset.sum_eq_zero, e_col_zero]
  · norm_num
  · intro j _
    rw [pow_succ, mul_zero, mul_zero]

theorem E_zero (x : ℝ) : E 0 x = 1 := by
  unfold E
  rw [Finset.sum_range_one, e_col_zero]
  norm_num

theorem E_one (x : ℝ) : E 1 x = 1 - x := by
  unfold E
  have h : e 1 1 = -1 := by
    unfold e
    norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_one, e_col_zero, h]
  ring

theorem T1 (b t : ℝ) : Real.cos (b + t) = Real.cos (b - t) - 2 * Real.sin b * Real.sin t := by
  rw [Real.cos_add, Real.cos_sub]; ring

theorem T2 (d t : ℝ) : Real.sin (d + t) = Real.sin (d - t) + 2 * Real.cos d * Real.sin t := by
  rw [Real.sin_add, Real.sin_sub]; ring

theorem E_trig (m : ℕ) : ∀ t : ℝ,
    E (2 * m) (2 * Real.sin t) * Real.cos t =
      Real.cos ((2 * (m : ℝ) + 1) * t) - Real.sin (2 * (m : ℝ) * t) ∧
    E (2 * m + 1) (2 * Real.sin t) * Real.cos t =
      Real.cos ((2 * (m : ℝ) + 1) * t) - Real.sin ((2 * (m : ℝ) + 2) * t) := by
  induction m with
  | zero =>
    intro t
    have h0 : E (2 * 0) (2 * Real.sin t) = 1 := E_zero _
    have h1 : E (2 * 0 + 1) (2 * Real.sin t) = 1 - 2 * Real.sin t := E_one _
    have c1 : (2 * ((0 : ℕ) : ℝ) + 1) * t = t := by push_cast; ring
    have c2 : 2 * ((0 : ℕ) : ℝ) * t = 0 := by push_cast; ring
    have c3 : (2 * ((0 : ℕ) : ℝ) + 2) * t = 2 * t := by push_cast; ring
    rw [h0, h1, c1, c2, c3, Real.sin_zero, Real.sin_two_mul]
    constructor <;> ring
  | succ m ih =>
    have c1 : ∀ t : ℝ, Real.cos ((2 * ((m + 1 : ℕ) : ℝ) + 1) * t) =
        Real.cos ((2 * (m : ℝ) + 1) * t) - 2 * Real.sin ((2 * (m : ℝ) + 2) * t) * Real.sin t := by
      intro t
      have d1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * t = (2 * (m : ℝ) + 2) * t + t := by push_cast; ring
      have d2 : (2 * (m : ℝ) + 2) * t - t = (2 * (m : ℝ) + 1) * t := by ring
      rw [d1, T1, d2]
    have c2 : ∀ t : ℝ, Real.sin (2 * ((m + 1 : ℕ) : ℝ) * t) = Real.sin ((2 * (m : ℝ) + 2) * t) := by
      intro t
      have d1 : 2 * ((m + 1 : ℕ) : ℝ) * t = (2 * (m : ℝ) + 2) * t := by push_cast; ring
      rw [d1]
    have c3 : ∀ t : ℝ, Real.sin ((2 * (m : ℝ) + 2) * t) =
        Real.sin (2 * (m : ℝ) * t) + 2 * Real.cos ((2 * (m : ℝ) + 1) * t) * Real.sin t := by
      intro t
      have d1 : (2 * (m : ℝ) + 2) * t = (2 * (m : ℝ) + 1) * t + t := by ring
      have d2 : (2 * (m : ℝ) + 1) * t - t = 2 * (m : ℝ) * t := by ring
      rw [d1, T2, d2]
    have c4 : ∀ t : ℝ, Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 2) * t) =
        Real.sin ((2 * (m : ℝ) + 2) * t) +
          2 * Real.cos ((2 * ((m + 1 : ℕ) : ℝ) + 1) * t) * Real.sin t := by
      intro t
      have d1 : (2 * ((m + 1 : ℕ) : ℝ) + 2) * t = (2 * ((m + 1 : ℕ) : ℝ) + 1) * t + t := by ring
      have d2 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * t - t = (2 * (m : ℝ) + 2) * t := by push_cast; ring
      rw [d1, T2, d2]
    have s1 : ∀ t : ℝ, E (2 * (m + 1)) (2 * Real.sin t) * Real.cos t =
        Real.cos ((2 * ((m + 1 : ℕ) : ℝ) + 1) * t) - Real.sin (2 * ((m + 1 : ℕ) : ℝ) * t) := by
      intro t
      have h1 : E (2 * (m + 1)) (2 * Real.sin t) =
          E (2 * m) (2 * Real.sin t) - 2 * Real.sin t * E (2 * m + 1) (-(2 * Real.sin t)) :=
        E_rec (2 * m) _
      have h2 := (ih t).1
      have h3 := (ih (-t)).2
      have d1 : (2 * (m : ℝ) + 1) * -t = -((2 * (m : ℝ) + 1) * t) := by ring
      have d2 : (2 * (m : ℝ) + 2) * -t = -((2 * (m : ℝ) + 2) * t) := by ring
      have d3 : 2 * -Real.sin t = -(2 * Real.sin t) := by ring
      rw [Real.sin_neg, Real.cos_neg, d1, d2, d3, Real.cos_neg, Real.sin_neg] at h3
      rw [h1, c1, c2]
      linear_combination h2 - 2 * Real.sin t * h3 + c3 t
    intro t
    refine ⟨s1 t, ?_⟩
    have h1 : E (2 * (m + 1) + 1) (2 * Real.sin t) =
        E (2 * m + 1) (2 * Real.sin t) - 2 * Real.sin t * E (2 * (m + 1)) (-(2 * Real.sin t)) :=
      E_rec (2 * m + 1) _
    have h2 := (ih t).2
    have h3 := s1 (-t)
    have d1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * -t = -((2 * ((m + 1 : ℕ) : ℝ) + 1) * t) := by ring
    have d2 : 2 * ((m + 1 : ℕ) : ℝ) * -t = -(2 * ((m + 1 : ℕ) : ℝ) * t) := by ring
    have d3 : 2 * -Real.sin t = -(2 * Real.sin t) := by ring
    rw [Real.sin_neg, Real.cos_neg, d1, d2, d3, Real.cos_neg, Real.sin_neg, c2] at h3
    rw [h1, c4]
    linear_combination h2 - 2 * Real.sin t * h3 - c1 t

noncomputable def G (k : ℕ) : ℝ[X] := ∑ j ∈ Finset.range (k + 1), C (e k j) * X ^ j

noncomputable def Hp (k : ℕ) : ℝ[X] := ∑ j ∈ Finset.range (k + 1), C (e k j * (-1) ^ j) * X ^ j

theorem G_eval (k : ℕ) (x : ℝ) : (G k).eval x = E k x := by
  unfold G E
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]

theorem Hp_eval (k : ℕ) (x : ℝ) : (Hp k).eval x = E k (-x) := by
  unfold Hp E
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, neg_pow x j]
  ring

theorem G_coeff (k n : ℕ) : (G k).coeff n = if n ≤ k then e k n else 0 := by
  unfold G
  rw [finset_sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem Hp_coeff (k n : ℕ) : (Hp k).coeff n = if n ≤ k then e k n * (-1) ^ n else 0 := by
  unfold Hp
  rw [finset_sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem G_natDegree (k : ℕ) : (G k).natDegree ≤ k := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [G_coeff, if_neg (by omega)]

theorem Hp_degree (k : ℕ) : (Hp k).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro n hn
  rw [Hp_coeff, if_neg (by omega)]

/-! ### Data at the roots -/

theorem G_deriv_trig (k : ℕ) (t g' : ℝ) (g : ℝ → ℝ)
    (hg : ∀ s, E k (2 * Real.sin s) * Real.cos s = g s) (hgd : HasDerivAt g g' t)
    (h0 : E k (2 * Real.sin t) = 0) :
    (G k).derivative.eval (2 * Real.sin t) * (2 * Real.cos t ^ 2) = g' := by
  have h1 : HasDerivAt (fun s => 2 * Real.sin s) (2 * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul 2
  have h2 : HasDerivAt (fun s => (G k).eval (2 * Real.sin s))
      ((G k).derivative.eval (2 * Real.sin t) * (2 * Real.cos t)) t :=
    by
      have h7 : HasDerivAt (fun y => (G k).eval y) ((G k).derivative.eval (2 * Real.sin t))
          (2 * Real.sin t) := (G k).hasDerivAt _
      have h8 := HasDerivAt.comp t (h₂ := fun y => (G k).eval y)
        (h := fun s => 2 * Real.sin s) h7 h1
      exact h8
  have h3 := h2.mul (Real.hasDerivAt_cos t)
  have h4 : ((fun s => (G k).eval (2 * Real.sin s)) * Real.cos) = g := by
    funext s
    change (G k).eval (2 * Real.sin s) * Real.cos s = g s
    rw [G_eval, hg]
  have h5 := h3
  rw [h4] at h5
  have h6 := h5.unique hgd
  rw [G_eval, h0] at h6
  rw [← h6]
  ring

theorem lin_cos (a t : ℝ) : HasDerivAt (fun s => Real.cos (a * s)) (-Real.sin (a * t) * a) t := by
  have h : HasDerivAt (fun s : ℝ => a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  exact h.cos

theorem lin_sin (a t : ℝ) : HasDerivAt (fun s => Real.sin (a * s)) (Real.cos (a * t) * a) t := by
  have h : HasDerivAt (fun s : ℝ => a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  exact h.sin

theorem root_data (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (hs : Real.sin ((2 * (k : ℝ) + 1) * t) = 1)
    (hc : Real.cos ((2 * (k : ℝ) + 1) * t) = 0) (hct : Real.cos t ≠ 0) :
    E k (2 * Real.sin t) = 0 ∧ ∃ w : ℝ, E (k - 1) (-(2 * Real.sin t)) = 2 * w ∧
      (G k).derivative.eval (2 * Real.sin t) * (2 * Real.cos t ^ 2) = -(2 * (k : ℝ) + 1) * w := by
  rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    subst hm
    have tr := fun s => (E_trig (l + 1) s).1
    have q1 : Real.cos ((2 * ((l + 1 : ℕ) : ℝ) + 1) * t) = Real.sin (2 * ((l + 1 : ℕ) : ℝ) * t) := by
      have d : (2 * ((l + 1 : ℕ) : ℝ) + 1) * t =
          (2 * ((2 * (l + 1) : ℕ) : ℝ) + 1) * t - 2 * ((l + 1 : ℕ) : ℝ) * t := by push_cast; ring
      rw [d, Real.cos_sub, hs, hc]; ring
    have q2 : Real.sin ((2 * ((l + 1 : ℕ) : ℝ) + 1) * t) = Real.cos (2 * ((l + 1 : ℕ) : ℝ) * t) := by
      have d : (2 * ((l + 1 : ℕ) : ℝ) + 1) * t =
          (2 * ((2 * (l + 1) : ℕ) : ℝ) + 1) * t - 2 * ((l + 1 : ℕ) : ℝ) * t := by push_cast; ring
      rw [d, Real.sin_sub, hs, hc]; ring
    have h0 : E (2 * (l + 1)) (2 * Real.sin t) = 0 := by
      have h := tr t
      rw [q1, sub_self] at h
      exact (mul_eq_zero.1 h).resolve_right hct
    refine ⟨h0, Real.cos (2 * ((l + 1 : ℕ) : ℝ) * t), ?_, ?_⟩
    · have h := (E_trig l (-t)).2
      have d1 : (2 * (l : ℝ) + 1) * -t = -(2 * ((l + 1 : ℕ) : ℝ) * t - t) := by push_cast; ring
      have d2 : (2 * (l : ℝ) + 2) * -t = -(2 * ((l + 1 : ℕ) : ℝ) * t) := by push_cast; ring
      have d3 : 2 * -Real.sin t = -(2 * Real.sin t) := by ring
      have d4 : (2 * ((l + 1 : ℕ) : ℝ) + 1) * t = 2 * ((l + 1 : ℕ) : ℝ) * t + t := by ring
      rw [Real.sin_neg, Real.cos_neg, d1, d2, d3, Real.cos_neg, Real.sin_neg, ← q1, d4,
        Real.cos_sub, Real.cos_add] at h
      have e1 : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
      rw [e1]
      apply mul_right_cancel₀ hct
      rw [h]; ring
    · have hd := (lin_cos (2 * ((l + 1 : ℕ) : ℝ) + 1) t).sub (lin_sin (2 * ((l + 1 : ℕ) : ℝ)) t)
      rw [G_deriv_trig (2 * (l + 1)) t _ _ (fun s => tr s) hd h0, q2]
      push_cast
      ring
  · subst hm
    have tr := fun s => (E_trig m s).2
    have q1 : Real.cos ((2 * (m : ℝ) + 1) * t) = Real.sin ((2 * (m : ℝ) + 2) * t) := by
      have d : (2 * (m : ℝ) + 1) * t =
          (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * t - (2 * (m : ℝ) + 2) * t := by push_cast; ring
      rw [d, Real.cos_sub, hs, hc]; ring
    have q2 : Real.cos ((2 * (m : ℝ) + 2) * t) = Real.sin ((2 * (m : ℝ) + 1) * t) := by
      have d : (2 * (m : ℝ) + 2) * t =
          (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * t - (2 * (m : ℝ) + 1) * t := by push_cast; ring
      rw [d, Real.cos_sub, hs, hc]; ring
    have h0 : E (2 * m + 1) (2 * Real.sin t) = 0 := by
      have h := tr t
      rw [q1, sub_self] at h
      exact (mul_eq_zero.1 h).resolve_right hct
    refine ⟨h0, Real.sin ((2 * (m : ℝ) + 1) * t), ?_, ?_⟩
    · have h := (E_trig m (-t)).1
      have d1 : (2 * (m : ℝ) + 1) * -t = -((2 * (m : ℝ) + 1) * t) := by ring
      have d2 : 2 * (m : ℝ) * -t = -((2 * (m : ℝ) + 1) * t - t) := by ring
      have d3 : 2 * -Real.sin t = -(2 * Real.sin t) := by ring
      have d4 : (2 * (m : ℝ) + 2) * t = (2 * (m : ℝ) + 1) * t + t := by ring
      rw [Real.sin_neg, Real.cos_neg, d1, d2, d3, Real.cos_neg, Real.sin_neg, q1, d4,
        Real.sin_sub, Real.sin_add] at h
      have e1 : 2 * m + 1 - 1 = 2 * m := by omega
      rw [e1]
      apply mul_right_cancel₀ hct
      rw [h]; ring
    · have hd := (lin_cos (2 * (m : ℝ) + 1) t).sub (lin_sin (2 * (m : ℝ) + 2) t)
      rw [G_deriv_trig (2 * m + 1) t _ _ (fun s => tr s) hd h0, q2]
      push_cast
      ring

/-! ### Partial fractions -/

theorem geom_ps (a : ℝ) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun n => a ^ n) = 1 := by
  have h : (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun n => a ^ n) =
      PowerSeries.mk (fun n => a ^ n) -
        PowerSeries.C a * (PowerSeries.X * PowerSeries.mk (fun n => a ^ n)) := by ring
  rw [h]
  ext n
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul]; simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n), pow_succ]
    ring

theorem lin_natDegree (a : ℝ) : (1 - C a * X : ℝ[X]).natDegree ≤ 1 := by
  compute_degree

theorem pf (k : ℕ) (x : ℕ → ℝ) (hx0 : ∀ i ∈ Finset.range k, x i ≠ 0)
    (inj : Set.InjOn x (Finset.range k)) (P H : ℝ[X]) (hP : P.natDegree ≤ k)
    (hP0 : P.eval 0 = 1) (hroot : ∀ i ∈ Finset.range k, P.eval (x i) = 0)
    (hH : H.degree < (k : WithBot ℕ)) (c : PowerSeries ℝ)
    (hc : c * (P : PowerSeries ℝ) = (H : PowerSeries ℝ)) :
    P = ∏ i ∈ Finset.range k, (1 - C (x i)⁻¹ * X) ∧
    ∀ n, PowerSeries.coeff n c = ∑ i ∈ Finset.range k,
      H.eval (x i) / (∏ j ∈ (Finset.range k).erase i, (1 - (x j)⁻¹ * x i)) * (x i)⁻¹ ^ n := by
  have hQ : P = ∏ i ∈ Finset.range k, (1 - C (x i)⁻¹ * X) := by
    have hQd : (∏ i ∈ Finset.range k, (1 - C (x i)⁻¹ * X) : ℝ[X]).natDegree ≤ k := by
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum (fun i _ => lin_natDegree (x i)⁻¹)).trans ?_
      simp
    have hdeg : ∀ q : ℝ[X], q.natDegree ≤ k → q.degree < ((Finset.range (k + 1)).card : WithBot ℕ) := by
      intro q hq
      rw [Finset.card_range]
      refine lt_of_le_of_lt degree_le_natDegree ?_
      exact_mod_cast Nat.lt_succ_of_le hq
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.range (k + 1))
      (v := fun i => if i < k then x i else 0) ?_ (hdeg _ hP) (hdeg _ hQd) ?_
    · intro i hi j hj hij
      have hi' : i < k + 1 := by simpa using hi
      have hj' : j < k + 1 := by simpa using hj
      have hij' : (if i < k then x i else 0) = (if j < k then x j else 0) := hij
      by_cases h1 : i < k
      · by_cases h2 : j < k
        · rw [if_pos h1, if_pos h2] at hij'
          exact inj (by simpa using h1) (by simpa using h2) hij'
        · rw [if_pos h1, if_neg h2] at hij'
          exact absurd hij' (hx0 i (Finset.mem_range.2 h1))
      · by_cases h2 : j < k
        · rw [if_neg h1, if_pos h2] at hij'
          exact absurd hij'.symm (hx0 j (Finset.mem_range.2 h2))
        · omega
    · intro i _
      change P.eval (if i < k then x i else 0) = (∏ l ∈ Finset.range k, (1 - C (x l)⁻¹ * X)).eval
        (if i < k then x i else 0)
      rw [eval_prod]
      by_cases h1 : i < k
      · rw [if_pos h1, hroot i (Finset.mem_range.2 h1)]
        symm
        apply Finset.prod_eq_zero (Finset.mem_range.2 h1)
        rw [eval_sub, eval_one, eval_mul, eval_C, eval_X,
          inv_mul_cancel₀ (hx0 i (Finset.mem_range.2 h1)), sub_self]
      · rw [if_neg h1, hP0]
        symm
        apply Finset.prod_eq_one
        intro l _
        rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_zero, sub_zero]
  refine ⟨hQ, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun i =>
      H.eval (x i) / (∏ j ∈ (Finset.range k).erase i, (1 - (x j)⁻¹ * x i)) := ⟨_, rfl⟩
  have hN : H = ∑ i ∈ Finset.range k,
      C (A i) * ∏ j ∈ (Finset.range k).erase i, (1 - C (x j)⁻¹ * X) := by
    have hNd : (∑ i ∈ Finset.range k,
        C (A i) * ∏ j ∈ (Finset.range k).erase i, (1 - C (x j)⁻¹ * X) : ℝ[X]).degree <
        ((Finset.range k).card : WithBot ℕ) := by
      rw [Finset.card_range, ← mem_degreeLT]
      refine Submodule.sum_mem _ fun i hi => ?_
      rw [mem_degreeLT]
      have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le i) (Finset.mem_range.1 hi)
      have h1 : (C (A i) * ∏ j ∈ (Finset.range k).erase i, (1 - C (x j)⁻¹ * X) : ℝ[X]).natDegree
          ≤ k - 1 := by
        refine (natDegree_C_mul_le _ _).trans ?_
        refine (natDegree_prod_le _ _).trans ?_
        refine (Finset.sum_le_sum (fun j _ => lin_natDegree (x j)⁻¹)).trans ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_range, smul_eq_mul, mul_one]
      refine lt_of_le_of_lt degree_le_natDegree ?_
      exact_mod_cast (by omega : (C (A i) * ∏ j ∈ (Finset.range k).erase i,
        (1 - C (x j)⁻¹ * X) : ℝ[X]).natDegree < k)
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.range k) (v := x) inj
      (by rw [Finset.card_range]; exact hH) hNd ?_
    intro i hi
    rw [eval_finset_sum, Finset.sum_eq_single i]
    · rw [eval_mul, eval_C, eval_prod]
      have h1 : ∏ j ∈ (Finset.range k).erase i, (1 - C (x j)⁻¹ * X : ℝ[X]).eval (x i) =
          ∏ j ∈ (Finset.range k).erase i, (1 - (x j)⁻¹ * x i) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      have h2 : ∏ j ∈ (Finset.range k).erase i, (1 - (x j)⁻¹ * x i) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj h3
        have hj1 := Finset.mem_erase.1 hj
        have h4 : x j ≠ 0 := hx0 j hj1.2
        have h5 : x i = x j := by
          have h6 : (x j)⁻¹ * x i = 1 := by linarith
          calc x i = x j * ((x j)⁻¹ * x i) := by rw [← mul_assoc, mul_inv_cancel₀ h4, one_mul]
            _ = x j := by rw [h6, mul_one]
        exact hj1.1 (inj (Finset.mem_coe.2 hj1.2) (Finset.mem_coe.2 hi) h5.symm)
      rw [h1, hA]
      exact (div_mul_cancel₀ _ h2).symm
    · intro l _ hl
      rw [eval_mul, eval_prod]
      have h1 : ∏ j ∈ (Finset.range k).erase l, (1 - C (x j)⁻¹ * X : ℝ[X]).eval (x i) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun h => hl h.symm, hi⟩)
        rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, inv_mul_cancel₀ (hx0 i hi), sub_self]
      rw [h1, mul_zero]
    · intro h
      exact absurd hi h
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ[X] →+* PowerSeries ℝ, ∀ q : ℝ[X], φ q = (q : PowerSeries ℝ) :=
    ⟨coeToPowerSeries.ringHom, fun _ => rfl⟩
  have hφl : ∀ a : ℝ, φ (1 - C a * X) = 1 - PowerSeries.C a * PowerSeries.X := by
    intro a
    rw [map_sub, map_one, map_mul, hφ, hφ, coe_C, coe_X]
  have hT : (∑ i ∈ Finset.range k, PowerSeries.C (A i) * PowerSeries.mk (fun n => (x i)⁻¹ ^ n)) *
      (P : PowerSeries ℝ) = (H : PowerSeries ℝ) := by
    rw [← hφ P, ← hφ H, hN, hQ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_prod_erase (Finset.range k) _ hi, map_mul, map_mul, hφl, hφ (C (A i)), coe_C]
    have h := geom_ps (x i)⁻¹
    linear_combination (PowerSeries.C (A i) *
      φ (∏ j ∈ (Finset.range k).erase i, (1 - C (x j)⁻¹ * X))) * h
  have hPne : (P : PowerSeries ℝ) ≠ 0 := by
    intro h
    have h1 : P = 0 := by
      ext n
      rw [← coeff_coe, h]
      simp
    rw [h1, eval_zero] at hP0
    exact zero_ne_one hP0
  have hcT := mul_right_cancel₀ hPne (hc.trans hT.symm)
  intro n
  rw [hcT, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hA]

/-! ### The leading asymptotic -/

theorem asym (k : ℕ) (hk : 0 < k) (A y : ℕ → ℝ) (hA : A 0 ≠ 0) (hy : 0 < y 0)
    (hlt : ∀ i ∈ Finset.range k, i ≠ 0 → |y i| < y 0) :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ∑ i ∈ Finset.range k, A i * y i ^ n)
      (fun n => A 0 * y 0 ^ n) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h1 : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range k, A i / A 0 * (y i / y 0) ^ n)
      Filter.atTop (nhds (∑ i ∈ Finset.range k, if i = 0 then (1 : ℝ) else 0)) := by
    apply tendsto_finset_sum
    intro i hi
    by_cases h : i = 0
    · rw [if_pos h, h]
      simp only [div_self hA, div_self hy.ne', one_pow, mul_one]
      exact tendsto_const_nhds
    · rw [if_neg h]
      have h2 : |y i / y 0| < 1 := by
        rw [abs_div, abs_of_pos hy, div_lt_one hy]
        exact hlt i hi h
      have h3 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h2).const_mul (A i / A 0)
      rwa [mul_zero] at h3
  rw [Finset.sum_ite_eq' (Finset.range k) 0, if_pos (Finset.mem_range.2 hk)] at h1
  refine h1.congr fun n => ?_
  change _ = (∑ i ∈ Finset.range k, A i * y i ^ n) / (A 0 * y 0 ^ n)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow, div_mul_div_comm]

/-! ### Transfer matrix and generating function -/

/-- Closed form of the numerators of all generating functions of the transfer matrix. -/
noncomputable def W (k i : ℕ) : ℝ[X] := if k ≤ 2 * i then G (2 * i - k) else Hp (k - 1 - 2 * i)

theorem W_step (k i : ℕ) (hi : i < k) : W k i = W k (i + 1) + X * W k (k - 1 - i) := by
  apply Polynomial.funext
  intro x
  rw [eval_add, eval_mul, eval_X]
  unfold W
  by_cases h1 : k ≤ 2 * i
  · obtain ⟨m, hm⟩ : ∃ m, 2 * i = k + m := ⟨2 * i - k, by omega⟩
    have a1 : 2 * i - k = m := by omega
    have a2 : 2 * (i + 1) - k = m + 2 := by omega
    have a3 : k - 1 - 2 * (k - 1 - i) = m + 1 := by omega
    rw [if_pos h1, if_pos (by omega : k ≤ 2 * (i + 1)),
      if_neg (by omega : ¬ k ≤ 2 * (k - 1 - i)), a1, a2, a3, G_eval, G_eval, Hp_eval, E_rec]
    ring
  · by_cases h2 : k ≤ 2 * (i + 1)
    · rw [if_neg h1, if_pos h2]
      by_cases h3 : k = 2 * i + 1
      · have a1 : k - 1 - 2 * i = 0 := by omega
        have a2 : 2 * (i + 1) - k = 1 := by omega
        have a3 : k - 1 - 2 * (k - 1 - i) = 0 := by omega
        rw [if_neg (by omega : ¬ k ≤ 2 * (k - 1 - i)), a1, a2, a3, G_eval, Hp_eval, E_zero, E_one]
        ring
      · have a1 : k - 1 - 2 * i = 1 := by omega
        have a2 : 2 * (i + 1) - k = 0 := by omega
        have a3 : 2 * (k - 1 - i) - k = 0 := by omega
        rw [if_pos (by omega : k ≤ 2 * (k - 1 - i)), a1, a2, a3, G_eval, Hp_eval, E_zero, E_one]
        ring
    · obtain ⟨m, hm⟩ : ∃ m, k = 2 * i + 3 + m := ⟨k - (2 * i + 3), by omega⟩
      have a1 : k - 1 - 2 * i = m + 2 := by omega
      have a2 : k - 1 - 2 * (i + 1) = m := by omega
      have a3 : 2 * (k - 1 - i) - k = m + 1 := by omega
      rw [if_neg h1, if_neg h2, if_pos (by omega : k ≤ 2 * (k - 1 - i)), a1, a2, a3, Hp_eval,
        Hp_eval, G_eval, E_rec, neg_neg]
      ring

theorem W_sum (k : ℕ) (d : ℕ) : d ≤ k →
    W k (k - d) = G k + X * ∑ j ∈ Finset.range d, W k j := by
  induction d with
  | zero =>
    intro _
    have a1 : 2 * (k - 0) - k = k := by omega
    unfold W
    rw [if_pos (by omega : k ≤ 2 * (k - 0)), a1, Finset.sum_range_zero, mul_zero, add_zero]
  | succ d ih =>
    intro hd
    have a1 : k - (d + 1) + 1 = k - d := by omega
    have a2 : k - 1 - (k - (d + 1)) = d := by omega
    rw [W_step k (k - (d + 1)) (by omega), a1, a2, ih (by omega), Finset.sum_range_succ]
    ring

open OMA.S_oeis_a006356_c2 in
theorem series_eq (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.mk (fun n => ((glassSequence k n : ℕ) : ℝ)) * ((G k : ℝ[X]) : PowerSeries ℝ) =
      ((Hp (k - 1) : ℝ[X]) : PowerSeries ℝ) := by
  obtain ⟨g, hg⟩ : ∃ g : PowerSeries ℝ, g = ((G k : ℝ[X]) : PowerSeries ℝ) := ⟨_, rfl⟩
  have h0 : PowerSeries.constantCoeff g ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, coeff_coe, G_coeff,
      if_pos (Nat.zero_le k), e_col_zero]
    exact one_ne_zero
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ[X] →+* PowerSeries ℝ, ∀ q : ℝ[X], φ q = (q : PowerSeries ℝ) :=
    ⟨coeToPowerSeries.ringHom, fun _ => rfl⟩
  have hrec : ∀ d, d ≤ k → φ (W k (k - d)) * g⁻¹ =
      1 + PowerSeries.X * ∑ j ∈ Finset.range d, φ (W k j) * g⁻¹ := by
    intro d hd
    rw [W_sum k d hd, map_add, map_mul, map_sum, hφ (G k), hφ X, coe_X, ← hg, add_mul,
      PowerSeries.mul_inv_cancel g h0, mul_assoc, Finset.sum_mul]
  have hco : ∀ n d, d ≤ k →
      PowerSeries.coeff n (φ (W k (k - d)) * g⁻¹) = (glassPaths k n (k - d) : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro d hd
      have h1 : glassPaths k 0 (k - d) = 1 := rfl
      rw [hrec d hd, map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, if_pos rfl, h1]
      norm_num
    | succ n ih =>
      intro d hd
      have h1 : glassPaths k (n + 1) (k - d) =
          ∑ j ∈ Finset.range (k - (k - d)), glassPaths k n j := rfl
      have h2 : k - (k - d) = d := by omega
      rw [hrec d hd, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
        if_neg (Nat.succ_ne_zero n), zero_add, map_sum, h1, h2, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have h3 := ih (k - j) (by omega)
      have h4 : k - (k - j) = j := by omega
      rw [h4] at h3
      exact h3
  have hW : W k 0 = Hp (k - 1) := by
    unfold W
    rw [if_neg (by omega : ¬ k ≤ 2 * 0), Nat.mul_zero, Nat.sub_zero]
  have hs : PowerSeries.mk (fun n => ((glassSequence k n : ℕ) : ℝ)) =
      φ (Hp (k - 1)) * g⁻¹ := by
    ext n
    have h1 := hco n k le_rfl
    rw [Nat.sub_self, hW] at h1
    rw [PowerSeries.coeff_mk, h1]
    rfl
  rw [hs, ← hg, mul_assoc, PowerSeries.inv_mul_cancel g h0, mul_one, hφ]

/-! ### The exact degree -/

theorem deg_le_two (L : IntermediateField ℚ ℂ) (N : ℕ) (hN : N ≠ 0) (y : ℂ) (hy : y ^ N = 1)
    (x : ℝ) (hx0 : 0 < x) (hx2 : x < 2) (ε : ℂ) (hε : ε ^ 2 = 1) (hεL : ε ∈ L)
    (hyx : y + y⁻¹ = ε * (x : ℂ)) (c : ℂ) (hc : c ∈ L)
    (hcx : (x : ℂ) ^ 2 + c * (x : ℂ) - 4 = 0) : (minpoly L y).natDegree ≤ 2 := by
  have hyN : ∀ r : ℂ, r ^ N = 1 → r ≠ 0 := by
    intro r hr h
    rw [h, zero_pow hN] at hr
    exact zero_ne_one hr
  obtain ⟨d, hd⟩ : ∃ d : L, algebraMap L ℂ d = c * ε := ⟨⟨c * ε, mul_mem hc hεL⟩, rfl⟩
  have four : (4 : ℂ) ∈ L := by
    have h7 : (4 : ℂ) = 1 + 1 + 1 + 1 := by norm_num
    rw [h7]
    exact add_mem (add_mem (add_mem (one_mem _) (one_mem _)) (one_mem _)) (one_mem _)
  obtain ⟨f, hf⟩ : ∃ f : L, algebraMap L ℂ f = 4 := ⟨⟨4, four⟩, rfl⟩
  have ev1 : ∀ r : ℂ, aeval r (X ^ N - 1 : L[X]) = r ^ N - 1 := by
    intro r
    rw [map_sub, map_pow, aeval_X, map_one]
  have ev2 : ∀ r : ℂ, aeval r ((X ^ 2 + 1) ^ 2 + C d * (X * (X ^ 2 + 1)) - C f * X ^ 2 : L[X]) =
      (r ^ 2 + 1) ^ 2 + c * ε * (r * (r ^ 2 + 1)) - 4 * r ^ 2 := by
    intro r
    simp only [map_sub, map_add, map_mul, map_pow, map_one, aeval_X, aeval_C, hd, hf]
  have hy0 := hyN y hy
  have hyi : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0
  have hyq : y ^ 2 + 1 = y * (ε * (x : ℂ)) := by
    rw [← hyx, mul_add, hyi]; ring
  have d1 : minpoly L y ∣ X ^ N - 1 := by
    apply minpoly.dvd
    rw [ev1, hy, sub_self]
  have d2 : minpoly L y ∣ (X ^ 2 + 1) ^ 2 + C d * (X * (X ^ 2 + 1)) - C f * X ^ 2 := by
    apply minpoly.dvd
    rw [ev2, hyq]
    linear_combination (y ^ 2 * ((x : ℂ) ^ 2 + c * (x : ℂ))) * hε + y ^ 2 * hcx
  have hint : IsIntegral L y := by
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero hN)
    rw [hy]
    exact isIntegral_one
  have key : ∀ r : ℂ, aeval r (minpoly L y) = 0 → r = y ∨ r = y⁻¹ := by
    intro r hr
    have e1 := aeval_eq_zero_of_dvd_aeval_eq_zero d1 hr
    have e2 := aeval_eq_zero_of_dvd_aeval_eq_zero d2 hr
    rw [ev1] at e1
    rw [ev2] at e2
    have hrN : r ^ N = 1 := sub_eq_zero.1 e1
    have hr0 := hyN r hrN
    have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
    have hnr : ‖r‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hrN hN
    obtain ⟨u, hu⟩ : ∃ u : ℂ, u = r + r⁻¹ := ⟨_, rfl⟩
    have hru : r ^ 2 + 1 = r * u := by rw [hu, mul_add, hri]; ring
    have hun : ‖u‖ ≤ 2 := by
      rw [hu]
      refine (norm_add_le _ _).trans ?_
      rw [norm_inv, hnr]
      norm_num
    have e3 : u ^ 2 + c * ε * u - 4 = 0 := by
      rw [hru] at e2
      have h1 : r ^ 2 * (u ^ 2 + c * ε * u - 4) = 0 := by linear_combination e2
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hr0)
    have e4 : (u - ε * (x : ℂ)) * (u * (x : ℂ) + 4 * ε) = 0 := by
      linear_combination (x : ℂ) * e3 - ε * u * hcx - 4 * (x : ℂ) * hε
    have e5 : u = ε * (x : ℂ) := by
      rcases mul_eq_zero.1 e4 with h | h
      · exact sub_eq_zero.1 h
      · exfalso
        have hεn : ‖ε‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hε two_ne_zero
        have h1 : u * (x : ℂ) = -(4 * ε) := by linear_combination h
        have h2 : ‖u‖ * x = 4 := by
          have h3 := congrArg norm h1
          rw [norm_mul, norm_neg, norm_mul, hεn, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hx0] at h3
          rw [h3]
          norm_num
        nlinarith
    have e6 : (r - y) * (r - y⁻¹) = 0 := by
      have h1 : r ^ 2 + 1 = r * (y + y⁻¹) := by rw [hru, e5, hyx]
      linear_combination h1 + hyi
    rcases mul_eq_zero.1 e6 with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  have hsep : (minpoly L y).Separable := (minpoly.irreducible hint).separable
  have hnd : ((minpoly L y).map (algebraMap L ℂ)).roots.Nodup := nodup_roots hsep.map
  have hcard := (IsAlgClosed.splits ((minpoly L y).map (algebraMap L ℂ))).natDegree_eq_card_roots
  rw [natDegree_map] at hcard
  rw [hcard, ← Multiset.toFinset_card_of_nodup hnd]
  refine (Finset.card_le_card (t := ({y, y⁻¹} : Finset ℂ)) ?_).trans Finset.card_le_two
  intro r hr
  rw [Multiset.mem_toFinset, mem_roots', IsRoot.def, eval_map_algebraMap] at hr
  rw [Finset.mem_insert, Finset.mem_singleton]
  exact key r hr.2

theorem tower_aux {K A B F : Type*} [Field K] [Field A] [Field B] [Field F] [Algebra K A]
    [Algebra A B] [Algebra K B] [IsScalarTower K A B] [Algebra B F] [Algebra K F]
    [IsScalarTower K B F] [FiniteDimensional K A] [FiniteDimensional A B] (b : B) :
    (minpoly K (algebraMap B F b)).natDegree ≤ Module.finrank K A * Module.finrank A B := by
  have h1 : FiniteDimensional K B := Module.Finite.trans A B
  have h2 : minpoly K (algebraMap B F b) = minpoly K b :=
    minpoly.algebraMap_eq (algebraMap B F).injective b
  have h3 : Module.finrank K A * Module.finrank A B = Module.finrank K B :=
    Module.finrank_mul_finrank K A B
  rw [h2, h3]
  exact minpoly.natDegree_le b

theorem tower_two {K A F : Type*} [Field K] [Field A] [Field F] [Algebra K A] [Algebra A F]
    [Algebra K F] [IsScalarTower K A F] [FiniteDimensional K A] (y : F) (hy : IsIntegral A y) :
    (minpoly K y).natDegree ≤ Module.finrank K A * (minpoly A y).natDegree := by
  have h1 : FiniteDimensional A (IntermediateField.adjoin A {y}) :=
    IntermediateField.adjoin.finiteDimensional hy
  have h2 : IsScalarTower K (IntermediateField.adjoin A {y}) F := by
    first
    | exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    | exact ⟨fun a b c => smul_mul_assoc a (b : F) c⟩
  have h3 := tower_aux (K := K) (A := A) (B := IntermediateField.adjoin A {y}) (F := F)
    ⟨y, IntermediateField.mem_adjoin_simple_self A y⟩
  rw [IntermediateField.adjoin.finrank hy] at h3
  exact h3

theorem tower_deg {K F : Type*} [Field K] [Field F] [Algebra K F] (z y : F) (hz : IsIntegral K z)
    (hy : IsIntegral K y) : (minpoly K y).natDegree ≤
      (minpoly K z).natDegree * (minpoly (IntermediateField.adjoin K {z}) y).natDegree := by
  have h1 : FiniteDimensional K (IntermediateField.adjoin K {z}) :=
    IntermediateField.adjoin.finiteDimensional hz
  have hyL : IsIntegral (IntermediateField.adjoin K {z}) y := hy.tower_top
  have h3 := tower_two (K := K) (A := IntermediateField.adjoin K {z}) y hyL
  rw [IntermediateField.adjoin.finrank hz] at h3
  exact h3

/-! ### The algebraic degree -/

theorem alg_deg (k : ℕ) (hk : 1 ≤ k) (z x : ℝ) (hx0 : 0 < x) (hx2 : x < 2)
    (hzx : x ^ 2 + (2 * (k : ℝ) + 1) * z * x - 4 = 0)
    (hxe : (x : ℂ) = (-1) ^ k *
      (Complex.exp (2 * Real.pi * Complex.I / ((2 * k + 1 : ℕ) : ℂ)) ^ (k * (k + 1)) +
        (Complex.exp (2 * Real.pi * Complex.I / ((2 * k + 1 : ℕ) : ℂ)) ^ (k * (k + 1)))⁻¹))
    (hz : (z : ℂ) ∈ IntermediateField.adjoin ℚ
      {Complex.exp (2 * Real.pi * Complex.I / ((2 * k + 1 : ℕ) : ℂ))}) :
    IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree = Nat.totient (2 * k + 1) / 2 ∧
    ∃ p : Polynomial ℤ, p.natDegree = Nat.totient (2 * k + 1) / 2 ∧
      p.eval₂ (Int.castRingHom ℝ) z = 0 := by
  have hN : 2 * k + 1 ≠ 0 := by omega
  have hζ := Complex.isPrimitiveRoot_exp (2 * k + 1) hN
  generalize Complex.exp (2 * Real.pi * Complex.I / ((2 * k + 1 : ℕ) : ℂ)) = ζ at hz hζ hxe
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral (by omega)).tower_top
  have hK : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) = Nat.totient (2 * k + 1) := by
    rw [IntermediateField.adjoin.finrank hint, ← cyclotomic_eq_minpoly_rat hζ (by omega),
      natDegree_cyclotomic]
  have hLK : IntermediateField.adjoin ℚ {(z : ℂ)} ≤ IntermediateField.adjoin ℚ {ζ} :=
    IntermediateField.adjoin_simple_le_iff.2 hz
  have hmul := IntermediateField.finrank_bot_mul_relfinrank hLK
  rw [hK] at hmul
  have hφ : 0 < Nat.totient (2 * k + 1) := Nat.totient_pos.2 (by omega)
  have hL0 : 0 < Module.finrank ℚ (IntermediateField.adjoin ℚ {(z : ℂ)}) := by
    rcases Nat.eq_zero_or_pos (Module.finrank ℚ (IntermediateField.adjoin ℚ {(z : ℂ)})) with h | h
    · rw [h, zero_mul] at hmul; omega
    · exact h
  have hzint : IsIntegral ℚ (z : ℂ) := by
    haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(z : ℂ)}) :=
      FiniteDimensional.of_finrank_pos hL0
    have h := IsIntegral.of_finite ℚ (⟨(z : ℂ), IntermediateField.mem_adjoin_simple_self ℚ (z : ℂ)⟩ :
      IntermediateField.adjoin ℚ {(z : ℂ)})
    exact h.map (IntermediateField.adjoin ℚ {(z : ℂ)}).val
  have hrel : IntermediateField.relfinrank (IntermediateField.adjoin ℚ {(z : ℂ)})
      (IntermediateField.adjoin ℚ {ζ}) ≠ 1 := by
    intro h
    rw [IntermediateField.relfinrank_eq_one_iff] at h
    have h1 : ζ ∈ IntermediateField.adjoin ℚ {(z : ℂ)} :=
      h (IntermediateField.mem_adjoin_simple_self ℚ ζ)
    have h2 : IntermediateField.adjoin ℚ {(z : ℂ)} ≤
        (Complex.ofRealAm.restrictScalars ℚ).fieldRange := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨z, rfl⟩
    obtain ⟨r, hr⟩ := h2 h1
    have hr' : (r : ℂ) = ζ := hr
    have h3 : r ^ (2 * k + 1) = 1 := by
      have h4 := hζ.pow_eq_one
      rw [← hr'] at h4
      exact_mod_cast h4
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have h5 : r = 1 := hodd.strictMono_pow.injective (by
      change r ^ (2 * k + 1) = 1 ^ (2 * k + 1)
      rw [h3, one_pow])
    rw [← hr', h5, Complex.ofReal_one] at hζ
    have h6 := hζ.unique IsPrimitiveRoot.one
    omega
  have hd : (minpoly ℚ (z : ℂ)).natDegree ≤ Nat.totient (2 * k + 1) / 2 := by
    rw [← IntermediateField.adjoin.finrank hzint, Nat.le_div_iff_mul_le (by norm_num), ← hmul]
    apply Nat.mul_le_mul_left
    have h0 : IntermediateField.relfinrank (IntermediateField.adjoin ℚ {(z : ℂ)})
        (IntermediateField.adjoin ℚ {ζ}) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmul
      omega
    omega
  have hlow : Nat.totient (2 * k + 1) ≤ (minpoly ℚ (z : ℂ)).natDegree * 2 := by
    have c1 : Nat.Coprime k (2 * k + 1) :=
      Nat.isCoprime_iff_coprime.1 ⟨-2, 1, by push_cast; ring⟩
    have c2 : Nat.Coprime (k + 1) (2 * k + 1) :=
      Nat.isCoprime_iff_coprime.1 ⟨2, -1, by push_cast; ring⟩
    have hy : IsPrimitiveRoot (ζ ^ (k * (k + 1))) (2 * k + 1) :=
      hζ.pow_of_coprime _ (Nat.Coprime.mul_left c1 c2)
    generalize ζ ^ (k * (k + 1)) = y at hy hxe
    have hyint : IsIntegral ℚ y := (hy.isIntegral (by omega)).tower_top
    have hε : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h1 := tower_deg (K := ℚ) (z : ℂ) y hzint hyint
    rw [← cyclotomic_eq_minpoly_rat hy (by omega), natDegree_cyclotomic] at h1
    refine h1.trans (Nat.mul_le_mul_left _ ?_)
    refine deg_le_two (IntermediateField.adjoin ℚ {(z : ℂ)}) (2 * k + 1) hN y hy.pow_eq_one x hx0 hx2
      ((-1) ^ k) hε (pow_mem (neg_mem (one_mem _)) k) ?_ (((2 * k + 1 : ℕ) : ℂ) * (z : ℂ))
      (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self ℚ (z : ℂ))) ?_
    · rw [hxe]
      linear_combination (-(y + y⁻¹)) * hε
    · have h2 : ((x ^ 2 + (2 * (k : ℝ) + 1) * z * x - 4 : ℝ) : ℂ) = 0 := by
        rw [hzx, Complex.ofReal_zero]
      push_cast at h2 ⊢
      exact h2
  have hmin : minpoly ℚ (z : ℂ) = minpoly ℚ z :=
    minpoly.algebraMap_eq (A := ℚ) (B := ℝ) (B' := ℂ) (algebraMap ℝ ℂ).injective z
  have hdeg : (minpoly ℚ z).natDegree = Nat.totient (2 * k + 1) / 2 := by
    rw [hmin] at hd hlow
    omega
  have halg : IsAlgebraic ℚ z := by
    refine ⟨minpoly ℚ (z : ℂ), minpoly.ne_zero hzint, ?_⟩
    rw [hmin]
    exact minpoly.aeval ℚ z
  refine ⟨halg, hdeg, ?_⟩
  obtain ⟨b, hb1, hb2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (minpoly ℚ (z : ℂ))
  generalize IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (z : ℂ)) = q at hb2
  have hb0 : (b : ℚ) ≠ 0 := by
    have h := nonZeroDivisors.ne_zero hb1
    exact_mod_cast h
  have hb3 : q.map (algebraMap ℤ ℚ) = C (b : ℚ) * minpoly ℚ (z : ℂ) := by
    rw [hb2]
    ext n
    rw [coeff_smul, coeff_C_mul, zsmul_eq_mul]
  have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  have hq : q.natDegree = (minpoly ℚ (z : ℂ)).natDegree := by
    rw [← natDegree_map_eq_of_injective hinj q, hb3, natDegree_C_mul hb0]
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hb3
    exact mul_ne_zero (C_ne_zero.2 hb0) (minpoly.ne_zero hzint) hb3.symm
  have hev : q.eval₂ (Int.castRingHom ℝ) z = 0 := by
    have h1 : q.eval₂ (Int.castRingHom ℂ) (z : ℂ) = 0 := by
      have h2 : (q.map (algebraMap ℤ ℚ)).eval₂ (algebraMap ℚ ℂ) (z : ℂ) = 0 := by
        rw [hb3, eval₂_mul, ← aeval_def (z : ℂ) (minpoly ℚ (z : ℂ)), minpoly.aeval, mul_zero]
      rw [eval₂_map] at h2
      rw [← h2]
      congr 1
    have h3 : Complex.ofRealHom (q.eval₂ (Int.castRingHom ℝ) z) = 0 := by
      rw [hom_eval₂]
      have h4 : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
        RingHom.ext_int _ _
      rw [h4]
      exact h1
    have h5 : ((q.eval₂ (Int.castRingHom ℝ) z : ℝ) : ℂ) = 0 := h3
    exact_mod_cast h5
  refine ⟨q * X ^ (Nat.totient (2 * k + 1) / 2 - (minpoly ℚ (z : ℂ)).natDegree), ?_, ?_⟩
  · rw [natDegree_mul_X_pow _ hq0, hq]
    omega
  · rw [eval₂_mul, hev, zero_mul]

theorem cos_eq (k : ℕ) (x : ℝ) (hx : x = 2 * Real.cos ((k : ℝ) * Real.pi / (2 * (k : ℝ) + 1))) :
    (x : ℂ) = (-1) ^ k *
      (Complex.exp (2 * Real.pi * Complex.I / ((2 * k + 1 : ℕ) : ℂ)) ^ (k * (k + 1)) +
        (Complex.exp (2 * Real.pi * Complex.I / ((2 * k + 1 : ℕ) : ℂ)) ^ (k * (k + 1)))⁻¹) := by
  have hN : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hNc : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have h1 : Real.cos ((k : ℝ) * Real.pi / (2 * (k : ℝ) + 1)) =
      (-1) ^ k * Real.cos (((k * (k + 1) : ℕ) : ℝ) * (2 * Real.pi / (2 * (k : ℝ) + 1))) := by
    rw [← Real.cos_add_nat_mul_pi, ← Real.cos_add_nat_mul_two_pi _ k]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : (x : ℂ) = (-1) ^ k *
      (Complex.exp (2 * Real.pi * Complex.I / ((2 * k + 1 : ℕ) : ℂ)) ^ (k * (k + 1)) +
        (Complex.exp (2 * Real.pi * Complex.I / ((2 * k + 1 : ℕ) : ℂ)) ^ (k * (k + 1)))⁻¹) := by
    rw [hx, h1]
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    push_cast
    have h3 : ∀ w : ℂ, Complex.cos w =
        (Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2 := fun w => rfl
    rw [h3]
    have h4 : (k : ℂ) * ((k : ℂ) + 1) * (2 * (Real.pi : ℂ) / (2 * (k : ℂ) + 1)) * Complex.I =
        (k : ℂ) * ((k : ℂ) + 1) * (2 * (Real.pi : ℂ) * Complex.I / (2 * (k : ℂ) + 1)) := by ring
    have h5 : -((k : ℂ) * ((k : ℂ) + 1) * (2 * (Real.pi : ℂ) / (2 * (k : ℂ) + 1))) * Complex.I =
        -((k : ℂ) * ((k : ℂ) + 1) * (2 * (Real.pi : ℂ) * Complex.I / (2 * (k : ℂ) + 1))) := by ring
    rw [h4, h5]
    ring
  exact h2

theorem cos_mem (k : ℕ) (x : ℝ) (hx : x = 2 * Real.cos ((k : ℝ) * Real.pi / (2 * (k : ℝ) + 1))) :
    (x : ℂ) ∈ IntermediateField.adjoin ℚ
      {Complex.exp (2 * Real.pi * Complex.I / ((2 * k + 1 : ℕ) : ℂ))} := by
  have h2 := cos_eq k x hx
  have hm := IntermediateField.mem_adjoin_simple_self ℚ
    (Complex.exp (2 * Real.pi * Complex.I / ((2 * k + 1 : ℕ) : ℂ)))
  rw [h2]
  have hp := pow_mem hm (k * (k + 1))
  exact mul_mem (pow_mem (neg_mem (one_mem _)) k) (add_mem hp (inv_mem hp))

/-! ### Assembly -/

open OMA.S_oeis_a006356_c2 in
theorem final (k : ℕ) (hk : 2 ≤ k) : ∃ z : ℝ,
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (glassSequence k n : ℝ))
      (fun n => z * growthRate k ^ n) ∧
    1 < z ∧ z < 2 ∧ IsAlgebraic ℚ z ∧
    (minpoly ℚ z).natDegree = Nat.totient (2 * k + 1) / 2 ∧
    ∃ p : Polynomial ℤ, p.natDegree = Nat.totient (2 * k + 1) / 2 ∧
      p.eval₂ (Int.castRingHom ℝ) z = 0 := by
  have hpi := Real.pi_pos
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 * (k : ℝ) + 1 := ⟨_, rfl⟩
  have hN5 : 5 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → ℝ, ∀ i, ψ i = (2 * (i : ℝ) + 1) * (Real.pi / (2 * N)) :=
    ⟨fun i => (2 * (i : ℝ) + 1) * (Real.pi / (2 * N)), fun _ => rfl⟩
  have hu : 0 < Real.pi / (2 * N) := by positivity
  have hNu : N * (Real.pi / (2 * N)) = Real.pi / 2 := by
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have hψ0 : ∀ i, 0 < ψ i := by
    intro i
    rw [hψ]
    positivity
  have hψ1 : ∀ i, i < k → ψ i < Real.pi / 2 := by
    intro i hi
    have h1 : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hi
    rw [hψ, ← hNu]
    apply mul_lt_mul_of_pos_right _ hu
    linarith
  have hψm : ∀ i j, i < j → j < k → Real.sin (ψ i) < Real.sin (ψ j) := by
    intro i j hij hj
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
    · have := hψ0 i; linarith
    · exact (hψ1 j hj).le
    · rw [hψ, hψ]
      apply mul_lt_mul_of_pos_right _ hu
      have h1 : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
      linarith
  have hsp : ∀ i, i < k → 0 < Real.sin (ψ i) := fun i hi =>
    Real.sin_pos_of_pos_of_lt_pi (hψ0 i) (by have := hψ1 i hi; linarith)
  have hcp : ∀ i, i < k → 0 < Real.cos (ψ i) := fun i hi =>
    Real.cos_pos_of_mem_Ioo ⟨by have := hψ0 i; linarith, hψ1 i hi⟩
  -- the roots
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ i, t i = (-1) ^ i * ψ i := ⟨fun i => (-1) ^ i * ψ i, fun _ => rfl⟩
  have hts : ∀ i, Real.sin (t i) = (-1) ^ i * Real.sin (ψ i) := by
    intro i
    rw [ht]
    rcases neg_one_pow_eq_or ℝ i with h | h
    · rw [h, one_mul, one_mul]
    · rw [h, neg_one_mul, neg_one_mul, Real.sin_neg]
  have htc : ∀ i, Real.cos (t i) = Real.cos (ψ i) := by
    intro i
    rw [ht]
    rcases neg_one_pow_eq_or ℝ i with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, Real.cos_neg]
  have hNt : ∀ i, Real.sin ((2 * (k : ℝ) + 1) * t i) = 1 ∧
      Real.cos ((2 * (k : ℝ) + 1) * t i) = 0 := by
    intro i
    rw [← hN]
    have h1 : N * t i = (-1) ^ i * ((2 * (i : ℝ) + 1) * (Real.pi / 2)) := by
      rw [ht, hψ, ← hNu]; ring
    rw [h1]
    rcases Nat.even_or_odd' i with ⟨l, h | h⟩
    · have h2 : (-1 : ℝ) ^ i * ((2 * (i : ℝ) + 1) * (Real.pi / 2)) =
          Real.pi / 2 + (l : ℝ) * (2 * Real.pi) := by
        have h3 : (-1 : ℝ) ^ i = 1 := by rw [h, pow_mul]; norm_num
        rw [h3, h]; push_cast; ring
      rw [h2, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_pi_div_two,
        Real.cos_pi_div_two]
      exact ⟨rfl, rfl⟩
    · have h2 : (-1 : ℝ) ^ i * ((2 * (i : ℝ) + 1) * (Real.pi / 2)) =
          Real.pi / 2 - ((l + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        have h3 : (-1 : ℝ) ^ i = -1 := by rw [h, pow_succ, pow_mul]; norm_num
        rw [h3, h]; push_cast; ring
      rw [h2, Real.sin_sub_nat_mul_two_pi, Real.cos_sub_nat_mul_two_pi, Real.sin_pi_div_two,
        Real.cos_pi_div_two]
      exact ⟨rfl, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ i, x i = 2 * Real.sin (t i) := ⟨fun i => 2 * Real.sin (t i), fun _ => rfl⟩
  have hxa : ∀ i, i < k → |x i| = 2 * Real.sin (ψ i) := by
    intro i hi
    have h1 := hsp i hi
    rw [hx, hts, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos h1,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hxne : ∀ i ∈ Finset.range k, x i ≠ 0 := by
    intro i hi
    have h1 := hsp i (Finset.mem_range.1 hi)
    rw [← abs_pos, hxa i (Finset.mem_range.1 hi)]
    linarith
  have hinj : Set.InjOn x (Finset.range k) := by
    intro i hi j hj hij
    have hi' : i < k := by simpa using hi
    have hj' : j < k := by simpa using hj
    have h1 : Real.sin (ψ i) = Real.sin (ψ j) := by
      have h2 := hxa i hi'
      have h3 := hxa j hj'
      rw [hij] at h2
      linarith
    rcases lt_trichotomy i j with h | h | h
    · exact absurd h1 (hψm i j h hj').ne
    · exact h
    · exact absurd h1.symm (hψm j i h hi').ne
  have hct : ∀ i, i < k → Real.cos (t i) ≠ 0 := by
    intro i hi
    rw [htc]
    exact (hcp i hi).ne'
  have hroot : ∀ i ∈ Finset.range k, (G k).eval (x i) = 0 := by
    intro i hi
    rw [G_eval, hx]
    exact (root_data k (by omega) (t i) (hNt i).1 (hNt i).2 (hct i (Finset.mem_range.1 hi))).1
  have hHd : (Hp (k - 1)).degree < (k : WithBot ℕ) := by
    have h := Hp_degree (k - 1)
    have e1 : k - 1 + 1 = k := by omega
    rwa [e1] at h
  obtain ⟨hprod, hcoef⟩ := pf k x hxne hinj (G k) (Hp (k - 1)) (G_natDegree k)
    (by rw [G_eval, E_at_zero]) hroot hHd _ (series_eq k (by omega))
  have h0k : 0 < k := by omega
  have h0m : 0 ∈ Finset.range k := Finset.mem_range.2 h0k
  -- the first root
  have ht0 : t 0 = ψ 0 := by rw [ht, pow_zero, one_mul]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sin (ψ 0) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact hsp 0 h0k
  have hx0 : x 0 = 2 * s := by rw [hx, ht0, hs]
  have hc2 : Real.cos (ψ 0) ^ 2 = 1 - s ^ 2 := by
    have := Real.sin_sq_add_cos_sq (ψ 0)
    rw [hs]; linarith
  have hψ00 : ψ 0 = Real.pi / (2 * N) := by
    rw [hψ]; push_cast; ring
  have hsle : s < Real.pi / (2 * N) := by
    rw [hs, ← hψ00]; exact Real.sin_lt (hψ0 0)
  have hNs1 : 1 ≤ N * s := by
    have h1 := Real.mul_le_sin (hψ0 0).le (hψ1 0 h0k).le
    rw [← hs, hψ00] at h1
    have h2 : 2 / Real.pi * (Real.pi / (2 * N)) = 1 / N := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) hN0.ne']
      ring
    rw [h2, div_le_iff₀ hN0] at h1
    linarith
  have hNs2 : N * s < Real.pi / 2 := by
    rw [← hNu]; exact mul_lt_mul_of_pos_left hsle hN0
  have hsmall : s < 0.315 := by
    have h1 := Real.pi_lt_d2
    have h2 : 5 * s ≤ N * s := mul_le_mul_of_nonneg_right hN5 hs0.le
    linarith
  have hc2pos : 0 < 1 - s ^ 2 := by nlinarith
  -- the leading coefficient
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 2 * (1 - s ^ 2) / (N * s) := ⟨_, rfl⟩
  have hNspos : 0 < N * s := mul_pos hN0 hs0
  have hA0 : (Hp (k - 1)).eval (x 0) /
      (∏ j ∈ (Finset.range k).erase 0, (1 - (x j)⁻¹ * x 0)) = z := by
    obtain ⟨w, hw1, hw2⟩ :=
      (root_data k (by omega) (t 0) (hNt 0).1 (hNt 0).2 (hct 0 h0k)).2
    rw [← hx 0, ← hN] at hw2
    rw [← hx 0] at hw1
    rw [htc, hc2] at hw2
    obtain ⟨R', hR⟩ : ∃ R' : ℝ, R' = ∏ j ∈ (Finset.range k).erase 0, (1 - (x j)⁻¹ * x 0) :=
      ⟨_, rfl⟩
    have hder : (G k).derivative.eval (x 0) = -(x 0)⁻¹ * R' := by
      rw [hprod, ← Finset.mul_prod_erase (Finset.range k) _ h0m, derivative_mul, eval_add, eval_mul,
        eval_mul]
      have b1 : (1 - C (x 0)⁻¹ * X : ℝ[X]).eval (x 0) = 0 := by
        rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, inv_mul_cancel₀ (hxne 0 h0m), sub_self]
      have b2 : (derivative (1 - C (x 0)⁻¹ * X : ℝ[X])).eval (x 0) = -(x 0)⁻¹ := by
        rw [derivative_sub, derivative_one, derivative_C_mul, derivative_X, zero_sub, mul_one,
          eval_neg, eval_C]
      have b3 : (∏ j ∈ (Finset.range k).erase 0, (1 - C (x j)⁻¹ * X : ℝ[X])).eval (x 0) = R' := by
        rw [eval_prod, hR]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      rw [b1, b2, b3, zero_mul, add_zero]
    have hR0 : R' ≠ 0 := by
      rw [hR, Finset.prod_ne_zero_iff]
      intro j hj h3
      have hj1 := Finset.mem_erase.1 hj
      have h4 : x j ≠ 0 := hxne j hj1.2
      have h5 : x 0 = x j := by
        have h6 : (x j)⁻¹ * x 0 = 1 := by linarith
        calc x 0 = x j * ((x j)⁻¹ * x 0) := by rw [← mul_assoc, mul_inv_cancel₀ h4, one_mul]
          _ = x j := by rw [h6, mul_one]
      exact hj1.1 (hinj (Finset.mem_coe.2 hj1.2) (Finset.mem_coe.2 h0m) h5.symm)
    rw [← hR, Hp_eval, hw1, div_eq_iff hR0, hz]
    rw [hder, hx0] at hw2
    have h7 : (2 * s)⁻¹ * (2 * s) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero hs0.ne')
    have h8 : R' * (1 - s ^ 2) = N * s * w := by
      linear_combination (-s) * hw2 - R' * (1 - s ^ 2) * h7
    rw [div_mul_eq_mul_div, eq_div_iff hNspos.ne']
    linear_combination (-2) * h8
  have hz1 : 1 < z := by
    rw [hz, lt_div_iff₀ hNspos]
    have h1 := Real.pi_lt_d2
    have h2 : s ^ 2 < 0.1 := by nlinarith
    linarith
  have hz2 : z < 2 := by
    rw [hz, div_lt_iff₀ hNspos]
    have h1 : 0 < s ^ 2 := by positivity
    linarith
  have hg : growthRate k = (x 0)⁻¹ := by
    unfold growthRate
    have h1 : (k : ℝ) * Real.pi / (2 * (k : ℝ) + 1) = Real.pi / 2 - ψ 0 := by
      rw [hψ00, hN]
      field_simp
      try ring
    rw [h1, Real.cos_pi_div_two_sub, ← hs, hx0, mul_inv]
    ring
  refine ⟨z, ?_, hz1, hz2, ?_⟩
  · have h1 := asym k h0k
      (fun i => (Hp (k - 1)).eval (x i) /
        (∏ j ∈ (Finset.range k).erase i, (1 - (x j)⁻¹ * x i))) (fun i => (x i)⁻¹)
      (by
        change (Hp (k - 1)).eval (x 0) /
          (∏ j ∈ (Finset.range k).erase 0, (1 - (x j)⁻¹ * x 0)) ≠ 0
        rw [hA0]; linarith)
      (by
        change 0 < (x 0)⁻¹
        rw [hx0]; positivity)
      (by
        intro i hi h
        change |(x i)⁻¹| < (x 0)⁻¹
        have hi' := Finset.mem_range.1 hi
        rw [abs_inv, hxa i hi', hx0]
        apply inv_strictAnti₀ (by linarith)
        have h2 := hψm 0 i (Nat.pos_of_ne_zero h) hi'
        rw [← hs] at h2
        linarith)
    have h2 : (fun n : ℕ => ((glassSequence k n : ℕ) : ℝ)) = fun n : ℕ => ∑ i ∈ Finset.range k,
        (Hp (k - 1)).eval (x i) /
          (∏ j ∈ (Finset.range k).erase i, (1 - (x j)⁻¹ * x i)) * (x i)⁻¹ ^ n := by
      funext n
      have h3 := hcoef n
      rw [PowerSeries.coeff_mk] at h3
      exact h3
    rw [h2, hg]
    have h4 : (fun n : ℕ => z * (x 0)⁻¹ ^ n) = fun n : ℕ => (Hp (k - 1)).eval (x 0) /
          (∏ j ∈ (Finset.range k).erase 0, (1 - (x j)⁻¹ * x 0)) * (x 0)⁻¹ ^ n := by
      rw [hA0]
    rw [h4]
    exact h1
  · have h1 : 2 * s = 2 * Real.cos ((k : ℝ) * Real.pi / (2 * (k : ℝ) + 1)) := by
      have h2 : (k : ℝ) * Real.pi / (2 * (k : ℝ) + 1) = Real.pi / 2 - ψ 0 := by
        rw [hψ00, hN]
        field_simp
        try ring
      rw [h2, Real.cos_pi_div_two_sub, hs]
    have h3 := cos_mem k (2 * s) h1
    refine alg_deg k (by omega) z (2 * s) (by linarith) (by linarith) ?_ (cos_eq k (2 * s) h1) ?_
    · have h8 : z * (N * s) = 2 * (1 - s ^ 2) := by rw [hz, div_mul_cancel₀ _ hNspos.ne']
      rw [← hN]
      linear_combination 2 * h8
    have h4 : (z : ℂ) = (4 * ((2 * s : ℝ) : ℂ)⁻¹ - ((2 * s : ℝ) : ℂ)) * ((2 * k + 1 : ℕ) : ℂ)⁻¹ := by
      have h5 : z = (4 * (2 * s)⁻¹ - 2 * s) * ((2 * k + 1 : ℕ) : ℝ)⁻¹ := by
        have h6 : ((2 * k + 1 : ℕ) : ℝ) = N := by rw [hN]; push_cast; ring
        rw [hz, h6]
        field_simp
        try ring
      rw [h5]
      push_cast
      ring
    rw [h4]
    have n4 : (4 : ℂ) ∈ IntermediateField.adjoin ℚ
        {Complex.exp (2 * Real.pi * Complex.I / ((2 * k + 1 : ℕ) : ℂ))} := by
      have h7 : (4 : ℂ) = 1 + 1 + 1 + 1 := by norm_num
      rw [h7]
      exact add_mem (add_mem (add_mem (one_mem _) (one_mem _)) (one_mem _)) (one_mem _)
    exact mul_mem (sub_mem (mul_mem n4 (inv_mem h3)) h3) (inv_mem (natCast_mem _ _))

end R9A006356

theorem OMA.solution : type_of% @OMA.S_oeis_a006356_c2.main := by
  intro k hk
  exact R9A006356.final k (by omega)
