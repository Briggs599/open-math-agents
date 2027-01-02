import OMAStatements.S_oeis_a377097_c2
import Mathlib

namespace P21A377097

open PowerSeries

theorem even_part {f : PowerSeries ℚ} (h : rescale (-1 : ℚ) f = f) (n : ℕ) :
    coeff (2 * n + 1) f = 0 := by
  have e : (-1 : ℚ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have h1 := congrArg (coeff (2 * n + 1)) h
  rw [coeff_rescale, e] at h1
  linarith

theorem odd_part {f : PowerSeries ℚ} (h : rescale (-1 : ℚ) f = -f) (n : ℕ) :
    coeff (2 * n) f = 0 := by
  have e : (-1 : ℚ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  have h1 := congrArg (coeff (2 * n)) h
  rw [coeff_rescale, e, map_neg] at h1
  linarith

theorem rescale_deriv (f : PowerSeries ℚ) :
    rescale (-1 : ℚ) (derivative ℚ f) = -(derivative ℚ (rescale (-1 : ℚ) f)) := by
  ext n
  have h1 : coeff n (-(derivative ℚ (rescale (-1 : ℚ) f))) =
      -(coeff n (derivative ℚ (rescale (-1 : ℚ) f))) := map_neg _ _
  rw [h1, coeff_rescale, coeff_derivative, coeff_derivative, coeff_rescale, pow_succ]
  ring

theorem deriv_mul (f g : PowerSeries ℚ) :
    derivative ℚ (f * g) = f * derivative ℚ g + g * derivative ℚ f := by
  have h := (derivative ℚ).leibniz f g
  simpa only [smul_eq_mul] using h

theorem coeff_five (k : ℕ) (f : PowerSeries ℚ) : coeff k (5 * f) = 5 * coeff k f := by
  have h : (5 : PowerSeries ℚ) = C (5 : ℚ) := (map_ofNat (C (R := ℚ)) 5).symm
  rw [h, coeff_C_mul]

theorem coeff_half (k : ℕ) (a b c : PowerSeries ℚ) (h : a + a = (b + b) + (c + c)) :
    coeff k a = coeff k b + coeff k c := by
  have h1 := congrArg (coeff k) h
  rw [map_add, map_add, map_add, map_add] at h1
  linarith

/-- Residue computation behind Lagrange inversion. -/
theorem key (u v : PowerSeries ℚ) (hu : v * u = 1) (j : ℕ) :
    coeff j (derivative ℚ (X * u) * v ^ (j + 1)) = if j = 0 then 1 else 0 := by
  have hd : derivative ℚ (X * u) = u + X * derivative ℚ u := by
    rw [deriv_mul, derivative_X]; ring
  have h' : v * derivative ℚ u + u * derivative ℚ v = 0 := by
    have h := congrArg (derivative ℚ) hu
    rw [deriv_mul, derivative_one] at h
    exact h
  rw [hd]
  rcases j with _ | i
  · have e : (u + X * derivative ℚ u) * v ^ (0 + 1) = 1 + X * (derivative ℚ u * v) := by
      linear_combination hu
    rw [e, map_add, coeff_zero_X_mul, coeff_one]
    simp
  · have e : (u + X * derivative ℚ u) * v ^ (i + 1 + 1) =
        v ^ (i + 1) - X * (v ^ i * derivative ℚ v) := by
      linear_combination (v ^ (i + 1) - X * v ^ i * derivative ℚ v) * hu + X * v ^ (i + 1) * h'
    rw [e, map_sub, coeff_succ_X_mul, if_neg (Nat.succ_ne_zero i)]
    have h1 : derivative ℚ (v ^ (i + 1)) = C ((i + 1 : ℕ) : ℚ) * (v ^ i * derivative ℚ v) := by
      rw [derivative_pow, Nat.add_sub_cancel, map_natCast]
      ring
    have h2 := congrArg (coeff i) h1
    rw [coeff_derivative, coeff_C_mul] at h2
    have h3 : ((i : ℚ) + 1) ≠ 0 := by positivity
    have h4 : ((i : ℚ) + 1) * (coeff (i + 1) (v ^ (i + 1)) - coeff i (v ^ i * derivative ℚ v)) = 0 := by
      push_cast at h2
      linear_combination h2
    exact (mul_eq_zero.1 h4).resolve_left h3

/-- Lagrange inversion in the change of variables form. -/
theorem lagrange (u v : PowerSeries ℚ) (hu : v * u = 1) (m : ℕ) :
    ∀ F : PowerSeries ℚ, coeff m F =
      coeff m (F.subst (X * u) * derivative ℚ (X * u) * v ^ (m + 1)) := by
  have hG : HasSubst (X * u : PowerSeries ℚ) := HasSubst.of_constantCoeff_zero' (by simp)
  have step : ∀ (F : PowerSeries ℚ), ∃ (F1 : PowerSeries ℚ) (c : ℚ), F = X * F1 + C c ∧
      F.subst (X * u) = X * u * F1.subst (X * u) + C c := by
    intro F
    refine ⟨mk fun p => coeff (p + 1) F, constantCoeff F, eq_X_mul_shift_add_const F, ?_⟩
    have hC : (C (constantCoeff F)).subst (X * u : PowerSeries ℚ) = C (constantCoeff F) :=
      subst_C (constantCoeff F)
    have h := congrArg (fun f : PowerSeries ℚ => f.subst (X * u : PowerSeries ℚ))
      (eq_X_mul_shift_add_const F)
    try simp only at h
    rw [subst_add hG, subst_mul hG, subst_X hG, hC] at h
    exact h
  induction m with
  | zero =>
    intro F
    obtain ⟨F1, c, h1, h2⟩ := step F
    have e : (X * u * F1.subst (X * u : PowerSeries ℚ) + C c) * derivative ℚ (X * u) * v ^ (0 + 1) =
        X * (u * F1.subst (X * u : PowerSeries ℚ) * derivative ℚ (X * u) * v ^ (0 + 1)) +
          C c * (derivative ℚ (X * u) * v ^ (0 + 1)) := by ring
    rw [h2, e, map_add, coeff_zero_X_mul, coeff_C_mul, key u v hu 0, h1, map_add,
      coeff_zero_X_mul, coeff_C]
    simp
  | succ m ih =>
    intro F
    obtain ⟨F1, c, h1, h2⟩ := step F
    have e : (X * u * F1.subst (X * u : PowerSeries ℚ) + C c) * derivative ℚ (X * u) *
        v ^ (m + 1 + 1) =
        X * (F1.subst (X * u : PowerSeries ℚ) * derivative ℚ (X * u) * v ^ (m + 1)) +
          C c * (derivative ℚ (X * u) * v ^ (m + 1 + 1)) := by
      linear_combination
        (X * F1.subst (X * u : PowerSeries ℚ) * derivative ℚ (X * u) * v ^ (m + 1)) * hu
    rw [h2, e, map_add, coeff_succ_X_mul, coeff_C_mul, key u v hu (m + 1), ← ih F1, h1, map_add,
      coeff_succ_X_mul, coeff_C]
    simp

theorem core (T W : PowerSeries ℚ) (hTW : T * W = 1) (hT0 : constantCoeff T = 1) :
    ∃ D : PowerSeries ℚ, ∀ e m : ℕ, coeff m ((D ^ 2) ^ e) =
      coeff m ((T ^ 2) ^ e * (T ^ 5 + X * (5 * T ^ 4 * derivative ℚ T)) * (W ^ 5) ^ (m + 1)) := by
  have hu : W ^ 5 * T ^ 5 = 1 := by
    have h : W ^ 5 * T ^ 5 = (T * W) ^ 5 := by ring
    rw [h, hTW, one_pow]
  have h0 : constantCoeff (X * T ^ 5 : PowerSeries ℚ) = 0 := by simp
  have hG : HasSubst (X * T ^ 5 : PowerSeries ℚ) := HasSubst.of_constantCoeff_zero' h0
  have h1 : IsUnit (coeff 1 (X * T ^ 5 : PowerSeries ℚ)) := by
    have h : coeff (0 + 1) (X * T ^ 5 : PowerSeries ℚ) = 1 := by
      rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_pow, hT0, one_pow]
    have h' : coeff 1 (X * T ^ 5 : PowerSeries ℚ) = 1 := h
    rw [h']
    exact isUnit_one
  obtain ⟨D, hDd⟩ : ∃ D : PowerSeries ℚ,
      D = PowerSeries.subst (substInvOfIsUnit (X * T ^ 5) h1) T := ⟨_, rfl⟩
  have hD : PowerSeries.subst (X * T ^ 5 : PowerSeries ℚ) D = T := by
    rw [hDd, subst_comp_subst_apply (HasSubst.substInvOfIsUnit (X * T ^ 5) h1) hG,
      subst_substInvOfIsUnit_left (X * T ^ 5) h0 h1, X_subst]
  have hd : derivative ℚ (X * T ^ 5) = T ^ 5 + X * (5 * T ^ 4 * derivative ℚ T) := by
    rw [deriv_mul, derivative_X, derivative_pow]
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    ring
  refine ⟨D, fun e m => ?_⟩
  rw [lagrange (T ^ 5) (W ^ 5) hu m, subst_pow hG, subst_pow hG, hD, hd]

theorem exists_sqrt (P : PowerSeries ℚ) (hP : constantCoeff P = 1) :
    ∃ V : PowerSeries ℚ, V * V = P ∧ constantCoeff V = 1 := by
  have hS : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      (1 + X : PowerSeries ℚ) := by
    have e : (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) := by norm_num
    rw [← PowerSeries.binomialSeries_add, e, PowerSeries.binomialSeries_nat, pow_one]
  have h : HasSubst (P - 1 : PowerSeries ℚ) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_sub, hP, map_one, sub_self])
  have h1 : (1 : PowerSeries ℚ).subst (P - 1 : PowerSeries ℚ) = (1 : PowerSeries ℚ) := by
    rw [← coe_substAlgHom h, map_one]
  obtain ⟨V, hVd⟩ : ∃ V : PowerSeries ℚ,
      V = (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (P - 1 : PowerSeries ℚ) := ⟨_, rfl⟩
  have h2 : V * V = P := by
    rw [hVd, ← subst_mul h, hS, subst_add h, h1, subst_X h]
    ring
  have h3 : constantCoeff V * constantCoeff V = 1 := by rw [← map_mul, h2, hP]
  rcases mul_self_eq_one_iff.1 h3 with h4 | h4
  · exact ⟨V, h2, h4⟩
  · exact ⟨-V, by rw [neg_mul_neg, h2], by rw [map_neg, h4, neg_neg]⟩

/-- the coefficients `(-1)^n * 7 * 12 * ... * (5n+2) / 2` -/
noncomputable def o (n : ℕ) : ℚ :=
  (-1) ^ n * (∏ k ∈ Finset.Icc 1 n, ((5 * k + 2 : ℕ) : ℚ)) / 2

theorem o_succ (n : ℕ) : o (n + 1) = -(5 * (n + 1) + 2) * o n := by
  unfold o
  rw [Finset.prod_Icc_succ_top (by omega), pow_succ]
  push_cast
  ring

theorem exists_T : ∃ T W : PowerSeries ℚ, T * W = 1 ∧ constantCoeff T = 1 ∧
    (∀ n, coeff (2 * n + 1) T = o n) ∧
    coeff 1 W = - o 0 ∧
    (∀ n, coeff (2 * (n + 1) + 1) W = - o (n + 1) + o n) ∧
    (∀ n, coeff (2 * (n + 1)) (X * (derivative ℚ T * W)) = 1) := by
  obtain ⟨O, hO⟩ : ∃ O : PowerSeries ℚ, O = mk fun m => if Even m then 0 else o (m / 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : PowerSeries ℚ, Q = mk fun m => if Even m then (1 : ℚ) else 0 := ⟨_, rfl⟩
  have hO1 : ∀ n, coeff (2 * n + 1) O = o n := by
    intro n
    have e1 : ¬ Even (2 * n + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩
    have e2 : (2 * n + 1) / 2 = n := by omega
    rw [hO, coeff_mk, if_neg e1, e2]
  have hQ1 : ∀ n, coeff (2 * n) Q = 1 := by
    intro n
    rw [hQ, coeff_mk, if_pos (even_two_mul n)]
  have hO0 : constantCoeff O = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hO, coeff_mk, if_pos (by decide)]
  have hQ0 : constantCoeff Q = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hQ, coeff_mk, if_pos (by decide)]
  have sO : rescale (-1 : ℚ) O = -O := by
    ext m
    have h1 : coeff m (-O) = -(coeff m O) := map_neg _ _
    rw [h1, coeff_rescale, hO, coeff_mk]
    by_cases hm : Even m
    · rw [if_pos hm]; simp
    · rw [if_neg hm, (Nat.not_even_iff_odd.1 hm).neg_one_pow]; ring
  have sQ : rescale (-1 : ℚ) Q = Q := by
    ext m
    rw [coeff_rescale, hQ, coeff_mk]
    by_cases hm : Even m
    · rw [if_pos hm, hm.neg_one_pow]; ring
    · rw [if_neg hm]; ring
  have hQX : Q * (1 - X ^ 2) = 1 := by
    have e : Q * (1 - X ^ 2) = Q - Q * X ^ 2 := by ring
    rw [e]
    ext n
    rw [map_sub, coeff_mul_X_pow', coeff_one]
    rcases n with _ | _ | n
    · have := hQ1 0
      simp at this ⊢
      exact this
    · rw [hQ, coeff_mk]; simp
    · have e1 : n + 1 + 1 - 2 = n := by omega
      rw [if_pos (by omega), if_neg (by omega), e1, hQ, coeff_mk, coeff_mk]
      by_cases hm : Even n
      · rw [if_pos hm, if_pos (by rw [Nat.even_add_one, Nat.even_add_one, not_not]; exact hm)]
        ring
      · rw [if_neg hm, if_neg (by rw [Nat.even_add_one, Nat.even_add_one, not_not]; exact hm)]
        ring
  obtain ⟨V, hV, hV0⟩ := exists_sqrt (Q + O * O) (by rw [map_add, map_mul, hO0, hQ0]; norm_num)
  have sV : rescale (-1 : ℚ) V = V := by
    have h : (rescale (-1 : ℚ) V) ^ 2 = V ^ 2 := by
      rw [pow_two, pow_two, ← map_mul, hV, map_add, map_mul, sO, sQ]; ring
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h1 | h1
    · exact h1
    · exfalso
      have h2 := congrArg (coeff 0) h1
      have h3 : coeff 0 (-V) = -(coeff 0 V) := map_neg _ _
      rw [h3, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, hV0] at h2
      norm_num at h2
  have hTW : (V + O) * ((V - O) * (1 - X ^ 2)) = 1 := by
    linear_combination (1 - X ^ 2) * hV + hQX
  refine ⟨V + O, (V - O) * (1 - X ^ 2), hTW, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_add, hV0, hO0]; norm_num
  · intro n
    rw [map_add, hO1, even_part sV, zero_add]
  · have e : (V - O) * (1 - X ^ 2) = V - O - X ^ 2 * (V - O) := by ring
    have h1 := even_part sV 0
    have h2 := hO1 0
    have h1' : coeff 1 V = 0 := h1
    have h2' : coeff 1 O = o 0 := h2
    rw [e, map_sub, map_sub, coeff_X_pow_mul', if_neg (by norm_num), h1', h2']
    ring
  · intro n
    have e : (V - O) * (1 - X ^ 2) = V - O - X ^ 2 * (V - O) := by ring
    have e1 : 2 * (n + 1) + 1 - 2 = 2 * n + 1 := by omega
    rw [e, map_sub, map_sub, coeff_X_pow_mul', if_pos (by omega), e1, map_sub, hO1, hO1,
      even_part sV, even_part sV]
    ring
  · intro n
    have h2 : derivative ℚ (V * V) = derivative ℚ (Q + O * O) := by rw [hV]
    rw [map_add, deriv_mul, deriv_mul] at h2
    have hX : derivative ℚ (1 - X ^ 2 : PowerSeries ℚ) = -(2 * X) := by
      rw [map_sub, derivative_one, pow_two, deriv_mul, derivative_X]; ring
    have h3 : derivative ℚ (Q * (1 - X ^ 2)) = 0 := by rw [hQX, derivative_one]
    rw [deriv_mul, hX] at h3
    have sO' : rescale (-1 : ℚ) (derivative ℚ O) = derivative ℚ O := by
      rw [rescale_deriv, sO, map_neg, neg_neg]
    have sV' : rescale (-1 : ℚ) (derivative ℚ V) = -(derivative ℚ V) := by
      rw [rescale_deriv, sV]
    have sK : rescale (-1 : ℚ)
        (X * (derivative ℚ O * V - derivative ℚ V * O) * (1 - X ^ 2)) =
        -(X * (derivative ℚ O * V - derivative ℚ V * O) * (1 - X ^ 2)) := by
      simp only [map_mul, map_sub, map_pow, map_one, sO', sV', sO, sV, rescale_neg_one_X]
      ring
    have hK := odd_part sK (n + 1)
    have e : X * (derivative ℚ (V + O) * ((V - O) * (1 - X ^ 2))) +
        X * (derivative ℚ (V + O) * ((V - O) * (1 - X ^ 2))) =
        (X ^ 2 * Q + X ^ 2 * Q) +
        (X * (derivative ℚ O * V - derivative ℚ V * O) * (1 - X ^ 2) +
          X * (derivative ℚ O * V - derivative ℚ V * O) * (1 - X ^ 2)) := by
      rw [map_add]
      linear_combination X * (1 - X ^ 2) * h2 + X * h3
    have e1 : 2 * (n + 1) - 2 = 2 * n := by omega
    rw [coeff_half _ _ _ _ e, hK, coeff_X_pow_mul', if_pos (by omega), e1, hQ1, add_zero]

theorem final : ∃ A : PowerSeries ℚ, constantCoeff A = 1 ∧ coeff 1 A = 1 ∧
    (∀ n : ℕ, 1 ≤ n → coeff (2 * n) (A ^ (5 * n)) = 5) ∧
    (∀ n : ℕ, 1 ≤ n → coeff (2 * n + 1) (A ^ (5 * n + 2)) =
      coeff (2 * n + 1) (A ^ (5 * n + 3))) ∧
    (∀ n : ℕ, 1 ≤ n → coeff (2 * n + 1) (A ^ (5 * n + 2)) =
      (-1 : ℚ) ^ n * ((5 * n + 3 : ℕ) : ℚ) * ∏ k ∈ Finset.Icc 1 n, ((5 * k + 2 : ℕ) : ℚ)) := by
  obtain ⟨T, W, hTW, hT0, hT, hW1, hW, hE⟩ := exists_T
  obtain ⟨D, hD⟩ := core T W hTW hT0
  have hW0 : constantCoeff W = 1 := by
    have h := congrArg constantCoeff hTW
    rw [map_mul, hT0, one_mul, map_one] at h
    exact h
  have h' : T * derivative ℚ W + W * derivative ℚ T = 0 := by
    have h := congrArg (derivative ℚ) hTW
    rw [deriv_mul, derivative_one] at h
    exact h
  have hA : ∀ n, coeff (2 * n + 1) ((D ^ 2) ^ (5 * n + 2)) =
      -(10 * n + 4) * coeff (2 * n + 1) W := by
    intro n
    have e1 : (T ^ 2) ^ (5 * n + 2) * (T ^ 5 + X * (5 * T ^ 4 * derivative ℚ T)) *
        (W ^ 5) ^ (2 * n + 1 + 1) = (T * W) ^ (10 * n + 4) *
          ((T * W) ^ 5 * W + 5 * X * (T * W) ^ 4 * (derivative ℚ T * W) * W) := by ring
    have e2 : (1 : PowerSeries ℚ) ^ (10 * n + 4) *
          (1 ^ 5 * W + 5 * X * 1 ^ 4 * (derivative ℚ T * W) * W) =
        W - 5 * (X * derivative ℚ W) := by
      simp only [one_pow]
      linear_combination (5 * X * W) * h' - 5 * X * derivative ℚ W * hTW
    rw [hD, e1, hTW, e2, map_sub, coeff_five, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring
  have hB : ∀ n, coeff (2 * n + 1) ((D ^ 2) ^ (5 * n + 3)) =
      (10 * n + 6) * coeff (2 * n + 1) T := by
    intro n
    have e1 : (T ^ 2) ^ (5 * n + 3) * (T ^ 5 + X * (5 * T ^ 4 * derivative ℚ T)) *
        (W ^ 5) ^ (2 * n + 1 + 1) = (T * W) ^ (10 * n + 10) *
          (T + 5 * (X * derivative ℚ T)) := by ring
    rw [hD, e1, hTW, one_pow, one_mul, map_add, coeff_five, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring
  have hC : ∀ n, coeff (2 * (n + 1)) ((D ^ 2) ^ (5 * (n + 1))) = 5 := by
    intro n
    have e1 : (T ^ 2) ^ (5 * (n + 1)) * (T ^ 5 + X * (5 * T ^ 4 * derivative ℚ T)) *
        (W ^ 5) ^ (2 * (n + 1) + 1) = (T * W) ^ (10 * n + 10) *
          ((T * W) ^ 5 + 5 * ((T * W) ^ 4 * (X * (derivative ℚ T * W)))) := by ring
    rw [hD, e1, hTW, one_pow, one_pow, one_pow, one_mul, one_mul, map_add, coeff_five, hE,
      coeff_one, if_neg (by omega)]
    norm_num
  have hA0 : constantCoeff (D ^ 2) = 1 := by
    have h := hD 1 0
    rw [pow_one, pow_one, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at h
    rw [h]
    simp [hT0, hW0]
  have hA1 : coeff 1 (D ^ 2) = 1 := by
    have h : coeff 1 ((D ^ 2) ^ 2) = 2 := by
      have h1 := hA 0
      have h2 : coeff 1 ((D ^ 2) ^ 2) = -(10 * ((0 : ℕ) : ℚ) + 4) * coeff 1 W := h1
      rw [h2, hW1]
      unfold o
      norm_num
    rw [pow_two (D ^ 2), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_zero, Nat.sub_self] at h
    rw [coeff_zero_eq_constantCoeff_apply, hA0] at h
    linarith
  refine ⟨D ^ 2, hA0, hA1, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact hC k
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hA, hB, hT, hW, o_succ]
    push_cast
    ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : (-1 : ℚ) ^ (k + 1) * ((5 * (k + 1) + 3 : ℕ) : ℚ) *
        ∏ j ∈ Finset.Icc 1 (k + 1), ((5 * j + 2 : ℕ) : ℚ) =
        ((5 * (k + 1) + 3 : ℕ) : ℚ) * (2 * o (k + 1)) := by
      unfold o
      ring
    rw [h1, hA, hW, o_succ]
    push_cast
    ring

end P21A377097

theorem OMA.solution : type_of% @OMA.S_oeis_a377097_c2.main := by
  obtain ⟨A, h0, h1, h2, h3, h4⟩ := P21A377097.final
  exact ⟨A, h0, h1, h2, h3, fun n hn => (h4 n hn).trans (by ring)⟩
