import OMAStatements.S_oeis_a202438_c2
import Mathlib


/-!
The congruence modulo 7: modulo 7 we have `A = A^7 * B^2`, and `B^2` has no terms with exponent
`5` modulo `7`, because a triangular number `T(n)` with `2n+1` prime to `7` is `0, 1, 3` modulo `7`.

The congruence modulo 25: after `x → -x` the series `B` is `∑ 9^n (2n+1) x^T(n)`, and modulo 25 it
is `J - 10 S` with `J = ∑ (-1)^n (2n+1) x^T(n)` and `S = ∑ (-1)^n n (2n+1) x^T(n)`. By Jacobi's
identity (proved here from a finite form) `J = E^3` with Euler's product `E`. This leads to
`A = 1/E + 20 S / E^4`. The second term has no exponents `4` modulo `5`, and the first one is
Ramanujan's congruence `p(25n+24) ≡ 0 (mod 25)`, proved here by the 5-dissection of `E`.
-/

namespace OMA.P38_a202438
open PowerSeries Finset

/-! ### Triangular numbers and the series attached to them -/

/-- Triangular numbers. -/
def T (n : ℕ) : ℕ := n * (n + 1) / 2

theorem T_zero : T 0 = 0 := rfl

theorem T_succ (n : ℕ) : T (n + 1) = T n + (n + 1) := by
  unfold T
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num)]

theorem two_T (n : ℕ) : 2 * T n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [T_succ, mul_add, ih]; ring

theorem le_T (n : ℕ) : n ≤ T n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [T_succ]; omega

theorem T_mod5 (k : ℕ) : (k % 5 = 2 ∧ T k % 5 = 3) ∨ T k % 5 = 0 ∨ T k % 5 = 1 := by
  have h1 : k * (k + 1) % 5 = (k % 5) * (k % 5 + 1) % 5 :=
    Nat.ModEq.mul (Nat.mod_modEq k 5).symm ((Nat.mod_modEq k 5).symm.add_right 1)
  have h2 := two_T k
  rw [← h2] at h1
  have h3 : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize k % 5 = r at h1 h3 ⊢
  generalize T k = t at h1 ⊢
  interval_cases r <;> omega

theorem T_mod7 (k : ℕ) : k % 7 = 3 ∨ T k % 7 = 0 ∨ T k % 7 = 1 ∨ T k % 7 = 3 := by
  have h1 : k * (k + 1) % 7 = (k % 7) * (k % 7 + 1) % 7 :=
    Nat.ModEq.mul (Nat.mod_modEq k 7).symm ((Nat.mod_modEq k 7).symm.add_right 1)
  have h2 := two_T k
  rw [← h2] at h1
  have h3 : k % 7 < 7 := Nat.mod_lt _ (by norm_num)
  generalize k % 7 = r at h1 h3 ⊢
  generalize T k = t at h1 ⊢
  interval_cases r <;> omega

section general
variable {R : Type*} [CommRing R]

/-- The series `∑ f(n) x^T(n)`. -/
noncomputable def ser (f : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun m => ∑ n ∈ Finset.range (m + 1), if T n = m then f n else 0

theorem coeff_ser (f : ℕ → R) (m : ℕ) :
    coeff m (ser f) = ∑ n ∈ Finset.range (m + 1), if T n = m then f n else 0 := by
  unfold ser
  rw [coeff_mk]

theorem coeff_ser_zero (f : ℕ → R) (m : ℕ) (h : ∀ k, T k = m → f k = 0) :
    coeff m (ser f) = 0 := by
  rw [coeff_ser]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : T k = m
  · rw [if_pos hk, h k hk]
  · rw [if_neg hk]

theorem ser_trunc (f : ℕ → R) (N K : ℕ) (hK : N ≤ K) :
    (X : R⟦X⟧) ^ N ∣ (∑ k ∈ Finset.range K, C (f k) * X ^ (T k)) - ser f := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_ser, map_sum, sub_eq_zero]
  have h1 : ∀ k ∈ Finset.range K, coeff m (C (f k) * X ^ (T k) : R⟦X⟧)
      = if T k = m then f k else 0 := by
    intro k _
    rw [coeff_C_mul_X_pow]
    by_cases h : T k = m
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun e => h e.symm)]
  rw [Finset.sum_congr rfl h1]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k _ hk
    rw [Finset.mem_range] at hk
    have h2 := le_T k
    rw [if_neg (by omega)]

/-! ### Jacobi's identity -/

/-- The finite Euler product. -/
noncomputable def P (n : ℕ) : R⟦X⟧ := ∏ i ∈ Finset.range n, (1 - X ^ (i + 1))

theorem P_succ (n : ℕ) : (P (n + 1) : R⟦X⟧) = P n * (1 - X ^ (n + 1)) := by
  unfold P
  rw [Finset.prod_range_succ]

theorem P_zero : (P 0 : R⟦X⟧) = 1 := by
  unfold P
  rw [Finset.prod_range_zero]

theorem const_P (n : ℕ) : constantCoeff (P n : R⟦X⟧) = 1 := by
  induction n with
  | zero => rw [P_zero, map_one]
  | succ n ih =>
    rw [P_succ, map_mul, ih, map_sub, map_one, map_pow, constantCoeff_X, zero_pow (by omega)]
    ring

/-- The inverse of the finite Euler product. -/
noncomputable def I (n : ℕ) : R⟦X⟧ := invOfUnit (P n) 1

theorem P_mul_I (n : ℕ) : (P n : R⟦X⟧) * I n = 1 :=
  mul_invOfUnit _ _ (by rw [const_P, Units.val_one])

/-- The shifted inverse, with value `0` at `0`. -/
noncomputable def u : ℕ → R⟦X⟧
  | 0 => 0
  | n + 1 => I n

theorem u_rec (m : ℕ) : (u m : R⟦X⟧) = (1 - X ^ m) * u (m + 1) := by
  cases m with
  | zero => simp [u]
  | succ m =>
    change (I m : R⟦X⟧) = (1 - X ^ (m + 1)) * I (m + 1)
    have h1 := P_mul_I (R := R) m
    have h2 := P_mul_I (R := R) (m + 1)
    rw [P_succ] at h2
    linear_combination (1 - X ^ (m + 1)) * I (m + 1) * h1 - I m * h2

theorem u_pred (m : ℕ) :
    (X : R⟦X⟧) * u (m - 1) = (X - X ^ m) * (1 - X ^ m) * u (m + 1) := by
  cases m with
  | zero => simp [u]
  | succ m =>
    have h1 := u_rec (R := R) m
    have h2 := u_rec (R := R) (m + 1)
    have e : m + 1 - 1 = m := by omega
    rw [e, h1, h2]
    ring

/-- The quotient of `q`-binomial type. -/
noncomputable def d (n k : ℕ) : R⟦X⟧ := u (n + 1 - k) * u (n + k + 2)

/-- The signed power. -/
noncomputable def v (k : ℕ) : R⟦X⟧ := (-1) ^ k * X ^ (T k)

theorem v_succ (k : ℕ) : (v (k + 1) : R⟦X⟧) = - (v k * X ^ k * X) := by
  unfold v
  rw [T_succ]
  ring

theorem tele (n K : ℕ) (hK : K ≤ n + 1) :
    ∑ k ∈ Finset.range (K + 1), ((2 * (k : R⟦X⟧) + 1) * v k *
      (d (n + 1) k * ((1 - X ^ (2 * n + 2)) * (1 - X ^ (2 * n + 3)))
        - (1 - X ^ (n + 1)) ^ 2 * d n k))
    = X ^ (n + 1) * ((2 * (K : R⟦X⟧) + 3) * (v K * d n K)
        - (2 * (K : R⟦X⟧) + 1) * (v (K + 1) * d n (K + 1))) := by
  induction K with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, v_succ]
    have hv : (v 0 : R⟦X⟧) = 1 := by
      unfold v
      rw [T_zero]
      ring
    have d1 : (d (n + 1) 0 : R⟦X⟧) = u (n + 2) * u (n + 3) := rfl
    have d2 : (d n 0 : R⟦X⟧) = u (n + 1) * u (n + 2) := rfl
    have d3 : (d n (0 + 1) : R⟦X⟧) = u n * u (n + 3) := rfl
    have h0 := u_rec (R := R) n
    have h1 := u_rec (R := R) (n + 1)
    have h2 := u_rec (R := R) (n + 2)
    have h1' : (u (n + 1) : R⟦X⟧) = (1 - X ^ (n + 1)) * u (n + 2) := h1
    have h2' : (u (n + 2) : R⟦X⟧) = (1 - X ^ (n + 2)) * u (n + 3) := h2
    rw [d1, d2, d3, h0, h1', h2', hv, Nat.cast_zero]
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = K + m := ⟨n - K, by omega⟩
    have d1 : (d (K + m + 1) (K + 1) : R⟦X⟧) = u (m + 1) * u (2 * K + m + 4) := by
      unfold d
      rw [show K + m + 1 + 1 - (K + 1) = m + 1 by omega,
        show K + m + 1 + (K + 1) + 2 = 2 * K + m + 4 by omega]
    have d2 : (d (K + m) K : R⟦X⟧) = u (m + 1) * u (2 * K + m + 2) := by
      unfold d
      rw [show K + m + 1 - K = m + 1 by omega, show K + m + K + 2 = 2 * K + m + 2 by omega]
    have d3 : (d (K + m) (K + 1) : R⟦X⟧) = u m * u (2 * K + m + 3) := by
      unfold d
      rw [show K + m + 1 - (K + 1) = m by omega,
        show K + m + (K + 1) + 2 = 2 * K + m + 3 by omega]
    have d4 : (d (K + m) (K + 1 + 1) : R⟦X⟧) = u (m - 1) * u (2 * K + m + 4) := by
      unfold d
      rw [show K + m + 1 - (K + 1 + 1) = m - 1 by omega,
        show K + m + (K + 1 + 1) + 2 = 2 * K + m + 4 by omega]
    have h0 := u_rec (R := R) m
    have h1 : (u (2 * K + m + 2) : R⟦X⟧) = (1 - X ^ (2 * K + m + 2)) * u (2 * K + m + 3) :=
      u_rec (2 * K + m + 2)
    have h2 : (u (2 * K + m + 3) : R⟦X⟧) = (1 - X ^ (2 * K + m + 3)) * u (2 * K + m + 4) :=
      u_rec (2 * K + m + 3)
    have h3 := u_pred (R := R) m
    rw [d1, d2, d3, d4, h0, h1, h2, v_succ (K + 1), v_succ K]
    push_cast
    linear_combination (X ^ (K + m + 1) * (2 * (K : R⟦X⟧) + 3) * v K * X ^ (2 * K + 2)
      * u (2 * K + m + 4)) * h3

/-- The finite form of the left side of Jacobi's identity. -/
noncomputable def S (n : ℕ) : R⟦X⟧ :=
  ∑ k ∈ Finset.range (n + 1), (2 * (k : R⟦X⟧) + 1) * v k * d n k

theorem S_step (n : ℕ) :
    (S (n + 1) : R⟦X⟧) * ((1 - X ^ (2 * n + 2)) * (1 - X ^ (2 * n + 3)))
      = (1 - X ^ (n + 1)) ^ 2 * S n := by
  have h := tele (R := R) n (n + 1) le_rfl
  have d1 : (d n (n + 1) : R⟦X⟧) = 0 := by
    unfold d
    rw [show n + 1 - (n + 1) = 0 by omega]
    simp [u]
  have d2 : (d n (n + 1 + 1) : R⟦X⟧) = 0 := by
    unfold d
    rw [show n + 1 - (n + 1 + 1) = 0 by omega]
    simp [u]
  have e1 : (S n : R⟦X⟧)
      = ∑ k ∈ Finset.range (n + 1 + 1), (2 * (k : R⟦X⟧) + 1) * v k * d n k := by
    unfold S
    rw [Finset.sum_range_succ _ (n + 1), d1]
    ring
  have e2 : (S (n + 1) : R⟦X⟧)
      = ∑ k ∈ Finset.range (n + 1 + 1), (2 * (k : R⟦X⟧) + 1) * v k * d (n + 1) k := rfl
  rw [d1, d2] at h
  rw [← sub_eq_zero, e1, e2, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (h.trans ?_)
  · ring
  · ring

theorem finite_jacobi (n : ℕ) : (P (2 * n + 1) : R⟦X⟧) * S n = P n ^ 2 := by
  induction n with
  | zero =>
    have h1 : (S 0 : R⟦X⟧) = I 0 * I 1 := by
      unfold S
      rw [Finset.sum_range_succ, Finset.sum_range_zero]
      have hv : (v 0 : R⟦X⟧) = 1 := by
        unfold v
        rw [T_zero]
        ring
      have hd : (d 0 0 : R⟦X⟧) = I 0 * I 1 := rfl
      rw [hv, hd, Nat.cast_zero]
      ring
    have h2 := P_mul_I (R := R) 0
    have h3 := P_mul_I (R := R) 1
    rw [P_zero] at h2
    rw [h1, P_zero]
    change (P 1 : R⟦X⟧) * (I 0 * I 1) = 1 ^ 2
    linear_combination I 0 * h3 + h2
  | succ n ih =>
    have h1 : (P (2 * (n + 1) + 1) : R⟦X⟧)
        = P (2 * n + 1) * (1 - X ^ (2 * n + 2)) * (1 - X ^ (2 * n + 3)) := by
      have e1 : (P (2 * (n + 1) + 1) : R⟦X⟧) = P (2 * n + 2) * (1 - X ^ (2 * n + 3)) :=
        P_succ (2 * n + 2)
      have e2 : (P (2 * n + 2) : R⟦X⟧) = P (2 * n + 1) * (1 - X ^ (2 * n + 2)) :=
        P_succ (2 * n + 1)
      rw [e1, e2]
    have h2 := S_step (R := R) n
    rw [h1, P_succ n]
    linear_combination P (2 * n + 1) * h2 + (1 - X ^ (n + 1)) ^ 2 * ih

/-- Euler's product, as the pentagonal series. -/
noncomputable def E : R⟦X⟧ := pentagonalSeries R

theorem const_E : constantCoeff (E : R⟦X⟧) = 1 := by
  have h := coeff_pentagonalSeries_pentagonal R 0
  have h0 : pentagonal 0 = 0 := by simp [pentagonal_def]
  rw [h0, coeff_zero_eq_constantCoeff_apply] at h
  unfold E
  rw [h]
  simp

theorem P_lim (N : ℕ) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → (X : R⟦X⟧) ^ N ∣ P n - E := by
  have st : ∀ᶠ s : Finset ℕ in Filter.atTop, ∀ i ∈ Finset.range N,
      coeff i (∏ k ∈ s, (1 - X ^ (k + 1) : R⟦X⟧)) = coeff i (pentagonalSeries R) :=
    (Filter.eventually_all_finset _).mpr
      (fun i _ => coeff_prod_one_sub_X_pow_eventually_eq R i)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp st
  refine ⟨s₀.sup id + 1, fun n hn => ?_⟩
  have hsub : s₀ ⊆ Finset.range n := by
    intro i hi
    have h1 : i ≤ s₀.sup id := Finset.le_sup (f := id) hi
    rw [Finset.mem_range]
    omega
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero]
  exact hs₀ _ hsub m (Finset.mem_range.mpr hm)

/-- The inverse of Euler's product. -/
noncomputable def G : R⟦X⟧ := invOfUnit E 1

theorem E_mul_G : (E : R⟦X⟧) * G = 1 :=
  mul_invOfUnit _ _ (by rw [const_E, Units.val_one])

theorem u_lim (N : ℕ) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → (X : R⟦X⟧) ^ N ∣ u n - G := by
  obtain ⟨n₀, h⟩ := P_lim (R := R) N
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, hc⟩ := h m (by omega)
  have h1 := P_mul_I (R := R) m
  have h2 := E_mul_G (R := R)
  change (X : R⟦X⟧) ^ N ∣ I m - G
  refine ⟨- (c * I m * G), ?_⟩
  linear_combination G * h1 - I m * h2 - I m * G * hc

/-- The series of Jacobi's identity. -/
noncomputable def J : R⟦X⟧ := ser fun k => (-1) ^ k * (2 * (k : R) + 1)

theorem S_lim (N : ℕ) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → (X : R⟦X⟧) ^ N ∣ S n - J * G ^ 2 := by
  obtain ⟨M, hM⟩ := u_lim (R := R) N
  refine ⟨M + N, fun n hn => ?_⟩
  have h1 : (X : R⟦X⟧) ^ N ∣ S n
      - (∑ k ∈ Finset.range (n + 1), (2 * (k : R⟦X⟧) + 1) * v k) * G ^ 2 := by
    unfold S
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    by_cases hk : k < N
    · obtain ⟨c, hc⟩ := hM (n + 1 - k) (by omega)
      obtain ⟨c', hc'⟩ := hM (n + k + 2) (by omega)
      refine ⟨(2 * (k : R⟦X⟧) + 1) * v k * (c * u (n + k + 2) + G * c'), ?_⟩
      unfold d
      linear_combination (2 * (k : R⟦X⟧) + 1) * v k * (u (n + k + 2) * hc + G * hc')
    · have h2 : (X : R⟦X⟧) ^ N ∣ v k := by
        unfold v
        exact Dvd.dvd.mul_left (pow_dvd_pow _ (le_trans (Nat.le_of_not_lt hk) (le_T k))) _
      obtain ⟨c, hc⟩ := h2
      refine ⟨(2 * (k : R⟦X⟧) + 1) * c * (d n k - G ^ 2), ?_⟩
      linear_combination (2 * (k : R⟦X⟧) + 1) * (d n k - G ^ 2) * hc
  have h3 : (∑ k ∈ Finset.range (n + 1), (2 * (k : R⟦X⟧) + 1) * v k)
      = ∑ k ∈ Finset.range (n + 1), C ((-1) ^ k * (2 * (k : R) + 1)) * X ^ (T k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold v
    have e : (C ((-1) ^ k * (2 * (k : R) + 1)) : R⟦X⟧)
        = (-1) ^ k * (2 * (k : R⟦X⟧) + 1) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast, map_ofNat]
    rw [e]
    ring
  have h4 : (X : R⟦X⟧) ^ N ∣
      (∑ k ∈ Finset.range (n + 1), C ((-1) ^ k * (2 * (k : R) + 1)) * X ^ (T k)) - J :=
    ser_trunc _ N (n + 1) (by omega)
  rw [h3] at h1
  obtain ⟨c, hc⟩ := h1
  obtain ⟨c', hc'⟩ := h4
  refine ⟨c + c' * G ^ 2, ?_⟩
  linear_combination hc + G ^ 2 * hc'

/-- **Jacobi's identity.** -/
theorem jacobi : (J : R⟦X⟧) = E ^ 3 := by
  have h : (E : R⟦X⟧) * (J * G ^ 2) = E ^ 2 := by
    rw [← sub_eq_zero]
    ext m
    rw [map_zero]
    have key : (X : R⟦X⟧) ^ (m + 1) ∣ E * (J * G ^ 2) - E ^ 2 := by
      obtain ⟨n₁, h1⟩ := P_lim (R := R) (m + 1)
      obtain ⟨n₂, h2⟩ := S_lim (R := R) (m + 1)
      obtain ⟨c₁, hc₁⟩ := h1 (n₁ + n₂) (by omega)
      obtain ⟨c₂, hc₂⟩ := h1 (2 * (n₁ + n₂) + 1) (by omega)
      obtain ⟨c₃, hc₃⟩ := h2 (n₁ + n₂) (by omega)
      have hP := finite_jacobi (R := R) (n₁ + n₂)
      refine ⟨c₁ * (E + P (n₁ + n₂)) - c₂ * S (n₁ + n₂) - E * c₃, ?_⟩
      linear_combination hP + (E + P (n₁ + n₂)) * hc₁ - S (n₁ + n₂) * hc₂ - E * hc₃
    exact (X_pow_dvd_iff.mp key) m (by omega)
  have e := E_mul_G (R := R)
  linear_combination E * h - J * (E * G + 1) * e

/-! ### Supports in residue classes -/

/-- All exponents of `f` are `i` modulo `M`. -/
def Sup (M i : ℕ) (f : R⟦X⟧) : Prop := ∀ n, n % M ≠ i % M → coeff n f = 0

theorem Sup.mul {M i j : ℕ} {f g : R⟦X⟧} (hf : Sup M i f) (hg : Sup M j g) :
    Sup M (i + j) (f * g) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero ?_
  rintro ⟨p, q⟩ h
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
  have h' : p + q = n := h
  change coeff p f * coeff q g = 0
  by_cases hp : p % M = i % M
  · by_cases hq : q % M = j % M
    · exfalso
      apply hn
      rw [← h', Nat.add_mod, hp, hq, ← Nat.add_mod]
    · rw [hg q hq, mul_zero]
  · rw [hf p hp, zero_mul]

theorem Sup.add {M i : ℕ} {f g : R⟦X⟧} (hf : Sup M i f) (hg : Sup M i g) :
    Sup M i (f + g) := by
  intro n hn
  rw [map_add, hf n hn, hg n hn, add_zero]

theorem Sup.neg {M i : ℕ} {f : R⟦X⟧} (hf : Sup M i f) : Sup M i (-f) := by
  intro n hn
  rw [map_neg, hf n hn, neg_zero]

theorem Sup.congr {M i j : ℕ} {f : R⟦X⟧} (hf : Sup M i f) (h : i % M = j % M) :
    Sup M j f := by
  intro n hn
  exact hf n (by rw [h]; exact hn)

theorem Sup.const (M : ℕ) (r : R) : Sup M 0 (C r : R⟦X⟧) := by
  intro n hn
  rw [coeff_C, if_neg]
  rintro rfl
  exact hn rfl

theorem Sup.pow {M i : ℕ} {f : R⟦X⟧} (hf : Sup M i f) (k : ℕ) : Sup M (k * i) (f ^ k) := by
  induction k with
  | zero =>
    have h := Sup.const M (1 : R)
    rw [map_one] at h
    rw [pow_zero, zero_mul]
    exact h
  | succ k ih =>
    rw [pow_succ]
    exact (ih.mul hf).congr (by rw [Nat.add_mul, Nat.one_mul])

/-- The part of `f` with exponents `i` modulo `5`. -/
noncomputable def prt (i : ℕ) (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => if n % 5 = i then coeff n f else 0

theorem coeff_prt (i n : ℕ) (f : R⟦X⟧) :
    coeff n (prt i f) = if n % 5 = i then coeff n f else 0 := by
  unfold prt
  rw [coeff_mk]

theorem prt_add (i : ℕ) (f g : R⟦X⟧) : prt i (f + g) = prt i f + prt i g := by
  ext n
  rw [map_add, coeff_prt, coeff_prt, coeff_prt, map_add]
  by_cases h : n % 5 = i
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

theorem prt_add5 (i : ℕ) (x₀ x₁ x₂ x₃ x₄ : R⟦X⟧) : prt i (x₀ + x₁ + x₂ + x₃ + x₄)
    = prt i x₀ + prt i x₁ + prt i x₂ + prt i x₃ + prt i x₄ := by
  rw [prt_add, prt_add, prt_add, prt_add]

theorem prt_self {i j : ℕ} {f : R⟦X⟧} (hf : Sup 5 j f) (h : j % 5 = i) : prt i f = f := by
  ext n
  rw [coeff_prt]
  by_cases hn : n % 5 = i
  · rw [if_pos hn]
  · rw [if_neg hn, hf n (by rw [h]; exact hn)]

theorem prt_other {i j : ℕ} {f : R⟦X⟧} (hf : Sup 5 j f) (h : j % 5 ≠ i) : prt i f = 0 := by
  ext n
  rw [coeff_prt, map_zero]
  by_cases hn : n % 5 = i
  · rw [if_pos hn, hf n (by rw [hn]; exact fun e => h e.symm)]
  · rw [if_neg hn]

theorem sup_prt (i : ℕ) (hi : i < 5) (f : R⟦X⟧) : Sup 5 i (prt i f) := by
  intro n hn
  rw [coeff_prt, if_neg]
  rw [Nat.mod_eq_of_lt hi] at hn
  exact hn

theorem prt_mul (i : ℕ) (f g : R⟦X⟧) (hg : Sup 5 0 g) : prt i (f * g) = prt i f * g := by
  ext n
  rw [coeff_prt, coeff_mul, coeff_mul]
  by_cases hn : n % 5 = i
  · rw [if_pos hn]
    refine Finset.sum_congr rfl ?_
    rintro ⟨p, q⟩ h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
    have h' : p + q = n := h
    change coeff p f * coeff q g = coeff p (prt i f) * coeff q g
    by_cases hq : q % 5 = 0
    · rw [coeff_prt, if_pos (by omega)]
    · rw [hg q hq, mul_zero, mul_zero]
  · rw [if_neg hn]
    symm
    refine Finset.sum_eq_zero ?_
    rintro ⟨p, q⟩ h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
    have h' : p + q = n := h
    change coeff p (prt i f) * coeff q g = 0
    by_cases hq : q % 5 = 0
    · rw [coeff_prt, if_neg (by omega), zero_mul]
    · rw [hg q hq, mul_zero]

end general

/-! ### The Frobenius map -/

theorem frob (p : ℕ) [Fact p.Prime] (g : (ZMod p)⟦X⟧) (n : ℕ) :
    coeff n (g ^ p) = if p ∣ n then coeff (n / p) g else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h1 : coeff n (g ^ p) = (trunc (n + 1) (g ^ p)).coeff n := by
    rw [coeff_trunc, if_pos (Nat.lt_succ_self n)]
  have h2 : (trunc (n + 1) (((trunc (n + 1) g : Polynomial (ZMod p)) : (ZMod p)⟦X⟧) ^ p)).coeff n
      = ((trunc (n + 1) g) ^ p).coeff n := by
    rw [coeff_trunc, if_pos (Nat.lt_succ_self n), ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [h1, ← trunc_trunc_pow, h2, ← ZMod.expand_card, Polynomial.coeff_expand hp]
  by_cases h : p ∣ n
  · rw [if_pos h, if_pos h, coeff_trunc, if_pos (Nat.lt_succ_of_le (Nat.div_le_self n p))]
  · rw [if_neg h, if_neg h]

theorem lift5 : ∀ x y : ZMod 25, (ZMod.castHom (by norm_num : 5 ∣ 25) (ZMod 5)) x
    = (ZMod.castHom (by norm_num : 5 ∣ 25) (ZMod 5)) y → 5 * x = 5 * y := by
  intro x y h
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  rw [map_intCast, map_intCast] at h
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b 5).mp h
  have hb : b = a + 5 * c := by
    push_cast at hc
    omega
  have z : (25 : ZMod 25) = 0 := by decide
  rw [hb]
  push_cast
  linear_combination (-(c : ZMod 25)) * z

theorem frob25 (f : (ZMod 25)⟦X⟧) (n : ℕ) :
    5 * coeff n (f ^ 5) = if 5 ∣ n then 5 * coeff (n / 5) f else 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := frob 5 (PowerSeries.map (ZMod.castHom (by norm_num : 5 ∣ 25) (ZMod 5)) f) n
  rw [← map_pow, coeff_map, coeff_map] at h
  by_cases h5 : 5 ∣ n
  · rw [if_pos h5] at h ⊢
    exact lift5 _ _ h
  · rw [if_neg h5] at h ⊢
    have h' := lift5 (coeff n (f ^ 5)) 0 (by rw [h, map_zero])
    rw [h', mul_zero]

/-! ### Ramanujan's congruence modulo 25 -/

theorem pent_class (z : ℤ) :
    pentagonal z % 5 = 0 ∨ pentagonal z % 25 = 1 ∨ pentagonal z % 5 = 2 := by
  have h := two_mul_natCast_pentagonal z
  have h1 : z * (3 * z - 1) % 25 = (z % 25) * (3 * (z % 25) - 1) % 25 := by
    have e : z % 25 ≡ z [ZMOD 25] := Int.mod_modEq z 25
    exact (Int.ModEq.mul e ((e.mul_left 3).sub_right 1)).symm
  rw [← h] at h1
  have h2 : 0 ≤ z % 25 := Int.emod_nonneg _ (by norm_num)
  have h3 : z % 25 < 25 := Int.emod_lt_of_pos _ (by norm_num)
  generalize z % 25 = r at h1 h2 h3
  generalize pentagonal z = t at h1 ⊢
  interval_cases r <;> omega

theorem E_coeff (n : ℕ) (h0 : n % 5 ≠ 0) (h1 : n % 25 ≠ 1) (h2 : n % 5 ≠ 2) :
    coeff n (E : (ZMod 25)⟦X⟧) = 0 := by
  refine coeff_pentagonalSeries_eq_zero _ ?_
  rintro ⟨z, rfl⟩
  rcases pent_class z with h | h | h
  · exact h0 h
  · exact h1 h
  · exact h2 h

theorem h25 : (25 : (ZMod 25)⟦X⟧) = 0 := by
  have h : ((25 : ZMod 25)) = 0 := by decide
  have h' : (C (25 : ZMod 25) : (ZMod 25)⟦X⟧) = 25 := map_ofNat _ 25
  rw [← h', h, map_zero]

theorem sup_num (r : ZMod 25) (x : (ZMod 25)⟦X⟧) (h : C r = x) : Sup 5 0 x := by
  rw [← h]
  exact Sup.const 5 r

theorem dissect_rel (a b c : (ZMod 25)⟦X⟧) (hE : E = a + b + c) (sa : Sup 5 0 a) (sb : Sup 5 1 b)
    (sc : Sup 5 2 c) (ha1 : constantCoeff a = 1) : a * c + b ^ 2 = 0 := by
  have hJ : prt 2 (J : (ZMod 25)⟦X⟧) = 0 := by
    ext n
    rw [coeff_prt, map_zero]
    by_cases hn : n % 5 = 2
    · rw [if_pos hn]
      refine coeff_ser_zero _ _ fun k hk => ?_
      exfalso
      have := T_mod5 k
      rw [hk] at this
      omega
    · rw [if_neg hn]
  rw [jacobi] at hJ
  have s3 : Sup 5 0 (3 : (ZMod 25)⟦X⟧) := sup_num 3 3 (map_ofNat _ 3)
  have s6 : Sup 5 0 (6 : (ZMod 25)⟦X⟧) := sup_num 6 6 (map_ofNat _ 6)
  have e : (E : (ZMod 25)⟦X⟧) ^ 3 = (a ^ 3 + 3 * (b * c ^ 2)) + (c ^ 3 + 3 * (a ^ 2 * b))
      + 3 * a * (a * c + b ^ 2) + (b ^ 3 + 6 * (a * b * c)) + (3 * (b ^ 2 * c) + 3 * (a * c ^ 2)) := by
    rw [hE]
    ring
  have t0 : Sup 5 0 (a ^ 3 + 3 * (b * c ^ 2)) :=
    Sup.add ((sa.pow 3).congr (by norm_num)) ((s3.mul (sb.mul (sc.pow 2))).congr (by norm_num))
  have t1 : Sup 5 1 (c ^ 3 + 3 * (a ^ 2 * b)) :=
    Sup.add ((sc.pow 3).congr (by norm_num)) ((s3.mul ((sa.pow 2).mul sb)).congr (by norm_num))
  have t2 : Sup 5 2 (3 * a * (a * c + b ^ 2)) :=
    ((s3.mul sa).mul (Sup.add ((sa.mul sc).congr (j := 2) (by norm_num))
      ((sb.pow 2).congr (by norm_num)))).congr (by norm_num)
  have t3 : Sup 5 3 (b ^ 3 + 6 * (a * b * c)) :=
    Sup.add ((sb.pow 3).congr (by norm_num)) ((s6.mul ((sa.mul sb).mul sc)).congr (by norm_num))
  have t4 : Sup 5 4 (3 * (b ^ 2 * c) + 3 * (a * c ^ 2)) :=
    Sup.add ((s3.mul ((sb.pow 2).mul sc)).congr (by norm_num))
      ((s3.mul (sa.mul (sc.pow 2))).congr (by norm_num))
  rw [e, prt_add5, prt_other (i := 2) t0 (by norm_num), prt_other (i := 2) t1 (by norm_num),
    prt_self (i := 2) t2 (by norm_num), prt_other (i := 2) t3 (by norm_num),
    prt_other (i := 2) t4 (by norm_num)] at hJ
  simp only [add_zero, zero_add] at hJ
  have hu : IsUnit (3 * a) := by
    rw [isUnit_iff_constantCoeff, map_mul, ha1, map_ofNat, mul_one]
    exact IsUnit.of_mul_eq_one (17 : ZMod 25) (by decide)
  exact (IsUnit.mul_right_eq_zero hu).mp hJ

theorem dissect : ∃ a b c : (ZMod 25)⟦X⟧, E = a + b + c ∧ Sup 5 0 a ∧ Sup 5 1 b ∧ Sup 5 2 c ∧
    Sup 25 1 b ∧ a * c + b ^ 2 = 0 := by
  have sa := sup_prt 0 (by norm_num) (E : (ZMod 25)⟦X⟧)
  have sb := sup_prt 1 (by norm_num) (E : (ZMod 25)⟦X⟧)
  have sc := sup_prt 2 (by norm_num) (E : (ZMod 25)⟦X⟧)
  have hE : (E : (ZMod 25)⟦X⟧) = prt 0 E + prt 1 E + prt 2 E := by
    ext n
    rw [map_add, map_add, coeff_prt, coeff_prt, coeff_prt]
    by_cases h0 : n % 5 = 0
    · rw [if_pos h0, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
    · by_cases h1 : n % 5 = 1
      · rw [if_neg h0, if_pos h1, if_neg (by omega), add_zero, zero_add]
      · by_cases h2 : n % 5 = 2
        · rw [if_neg h0, if_neg h1, if_pos h2, add_zero, zero_add]
        · rw [if_neg h0, if_neg h1, if_neg h2, add_zero, add_zero]
          exact E_coeff n h0 (by omega) h2
  have sb' : Sup 25 1 (prt 1 (E : (ZMod 25)⟦X⟧)) := by
    intro n hn
    rw [coeff_prt]
    by_cases h1 : n % 5 = 1
    · rw [if_pos h1]
      exact E_coeff n (by omega) (by omega) (by omega)
    · rw [if_neg h1]
  have ha1 : constantCoeff (prt 0 (E : (ZMod 25)⟦X⟧)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_prt, if_pos rfl,
      coeff_zero_eq_constantCoeff_apply, const_E]
  refine ⟨prt 0 E, prt 1 E, prt 2 E, hE, sa, sb, sc, sb',
    dissect_rel _ _ _ hE sa sb sc ha1⟩

theorem alg4 {A : Type*} [CommRing A] {e G N L g b : A} (z : (25 : A) = 0)
    (hK : e ^ 5 * G ^ 5 = 1) (hL : e ^ 5 - N = 5 * L) (h4 : g * N = 5 * b ^ 4) :
    g = 5 * b ^ 4 * G ^ 5 := by
  have h5 : 5 * g = 0 := by
    linear_combination (-5 * g) * hK + (5 * g * G ^ 5) * hL + (5 * G ^ 5) * h4
      + (g * L * G ^ 5 + b ^ 4 * G ^ 5) * z
  linear_combination (- g) * hK + (g * G ^ 5) * hL + G ^ 5 * h4 + L * G ^ 5 * h5

/-- The facts about `1/E` that we need: the part of `1/E` with exponents `4` modulo `5`. -/
theorem part4 : ∃ b : (ZMod 25)⟦X⟧, Sup 25 1 b ∧
    prt 4 (G : (ZMod 25)⟦X⟧) = 5 * b ^ 4 * G ^ 5 := by
  obtain ⟨a, b, c, hE, sa, sb, sc, sb', hr⟩ := dissect
  refine ⟨b, sb', ?_⟩
  have hG := E_mul_G (R := ZMod 25)
  have n2 : Sup 5 0 (2 : (ZMod 25)⟦X⟧) := sup_num 2 2 (map_ofNat _ 2)
  have n3 : Sup 5 0 (3 : (ZMod 25)⟦X⟧) := sup_num 3 3 (map_ofNat _ 3)
  have n5 : Sup 5 0 (5 : (ZMod 25)⟦X⟧) := sup_num 5 5 (map_ofNat _ 5)
  have n11 : Sup 5 0 (11 : (ZMod 25)⟦X⟧) := sup_num 11 11 (map_ofNat _ 11)
  have sN : Sup 5 0 (a ^ 5 + c ^ 5 + 11 * b ^ 5) :=
    Sup.add (Sup.add ((sa.pow 5).congr (by norm_num)) ((sc.pow 5).congr (by norm_num)))
      ((n11.mul (sb.pow 5)).congr (by norm_num))
  have t0 : Sup 5 0 (a ^ 4 + -(3 * (b ^ 3 * c))) :=
    Sup.add ((sa.pow 4).congr (by norm_num))
      (Sup.neg ((n3.mul ((sb.pow 3).mul sc)).congr (by norm_num)))
  have t1 : Sup 5 1 (-(a ^ 3 * b) + 2 * (b ^ 2 * c ^ 2)) :=
    Sup.add (Sup.neg (((sa.pow 3).mul sb).congr (by norm_num)))
      ((n2.mul ((sb.pow 2).mul (sc.pow 2))).congr (by norm_num))
  have t2 : Sup 5 2 (2 * (a ^ 2 * b ^ 2) + -(b * c ^ 3)) :=
    Sup.add ((n2.mul ((sa.pow 2).mul (sb.pow 2))).congr (by norm_num))
      (Sup.neg ((sb.mul (sc.pow 3)).congr (by norm_num)))
  have t3 : Sup 5 3 (-(3 * (a * b ^ 3)) + c ^ 4) :=
    Sup.add (Sup.neg ((n3.mul (sa.mul (sb.pow 3))).congr (by norm_num)))
      ((sc.pow 4).congr (by norm_num))
  have t4 : Sup 5 4 (5 * b ^ 4) := (n5.mul (sb.pow 4)).congr (by norm_num)
  have hGN : (G : (ZMod 25)⟦X⟧) * (a ^ 5 + c ^ 5 + 11 * b ^ 5)
      = (a ^ 4 + -(3 * (b ^ 3 * c))) + (-(a ^ 3 * b) + 2 * (b ^ 2 * c ^ 2))
        + (2 * (a ^ 2 * b ^ 2) + -(b * c ^ 3)) + (-(3 * (a * b ^ 3)) + c ^ 4) + 5 * b ^ 4 := by
    rw [hE] at hG
    linear_combination ((a ^ 4 + -(3 * (b ^ 3 * c))) + (-(a ^ 3 * b) + 2 * (b ^ 2 * c ^ 2))
        + (2 * (a ^ 2 * b ^ 2) + -(b * c ^ 3)) + (-(3 * (a * b ^ 3)) + c ^ 4) + 5 * b ^ 4) * hG
      - G * (a ^ 3 - a ^ 2 * b + 2 * a * b ^ 2 - 6 * b ^ 3 + 2 * b ^ 2 * c - b * c ^ 2 + c ^ 3) * hr
  have h4 : prt 4 (G : (ZMod 25)⟦X⟧) * (a ^ 5 + c ^ 5 + 11 * b ^ 5) = 5 * b ^ 4 := by
    rw [← prt_mul 4 _ _ sN, hGN, prt_add5, prt_other (i := 4) t0 (by norm_num),
      prt_other (i := 4) t1 (by norm_num), prt_other (i := 4) t2 (by norm_num),
      prt_other (i := 4) t3 (by norm_num), prt_self (i := 4) t4 (by norm_num)]
    simp only [zero_add]
  have hL : ∃ L : (ZMod 25)⟦X⟧, (E : (ZMod 25)⟦X⟧) ^ 5 - (a ^ 5 + c ^ 5 + 11 * b ^ 5) = 5 * L := by
    refine ⟨a^4*b + a^4*c + 2*a^3*b^2 + 4*a^3*b*c + 2*a^3*c^2 + 2*a^2*b^3 + 6*a^2*b^2*c
      + 6*a^2*b*c^2 + 2*a^2*c^3 + a*b^4 + 4*a*b^3*c + 6*a*b^2*c^2 + 4*a*b*c^3 + a*c^4 - 2*b^5
      + b^4*c + 2*b^3*c^2 + 2*b^2*c^3 + b*c^4, ?_⟩
    rw [hE]
    ring
  obtain ⟨L, hL⟩ := hL
  have hK : (E : (ZMod 25)⟦X⟧) ^ 5 * G ^ 5 = 1 := by
    rw [← mul_pow, hG, one_pow]
  exact alg4 h25 hK hL h4

theorem G_mod5 (n : ℕ) (hn : n % 5 = 4) : 5 * coeff n (G : (ZMod 25)⟦X⟧) = 0 := by
  obtain ⟨b, _, h⟩ := part4
  have h1 : (C (5 : ZMod 25) : (ZMod 25)⟦X⟧) = 5 := map_ofNat _ 5
  have h2 : coeff n (C (5 : ZMod 25) * prt 4 (G : (ZMod 25)⟦X⟧)) = 0 := by
    have e : C (5 : ZMod 25) * prt 4 (G : (ZMod 25)⟦X⟧) = 0 := by
      rw [h1, h]
      linear_combination (b ^ 4 * G ^ 5) * h25
    rw [e, map_zero]
  rw [coeff_C_mul, coeff_prt, if_pos hn] at h2
  exact h2

/-- **Ramanujan's congruence** modulo 25. -/
theorem ramanujan (n : ℕ) : coeff (25 * n + 24) (G : (ZMod 25)⟦X⟧) = 0 := by
  obtain ⟨b, sb, h⟩ := part4
  have h1 : (C (5 : ZMod 25) : (ZMod 25)⟦X⟧) = 5 := map_ofNat _ 5
  have h2 : coeff (25 * n + 24) (prt 4 (G : (ZMod 25)⟦X⟧)) = 0 := by
    have e : 5 * b ^ 4 * G ^ 5 = b ^ 4 * (C (5 : ZMod 25) * G ^ 5) := by
      rw [h1]
      ring
    rw [h, e, coeff_mul]
    refine Finset.sum_eq_zero ?_
    rintro ⟨p, q⟩ hpq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    have hpq' : p + q = 25 * n + 24 := hpq
    change coeff p (b ^ 4) * coeff q (C (5 : ZMod 25) * G ^ 5) = 0
    by_cases hp : p % 25 = 4
    · have h3 : 5 ∣ q := by omega
      have h4 : q / 5 % 5 = 4 := by omega
      rw [coeff_C_mul, frob25, if_pos h3, G_mod5 _ h4, mul_zero]
    · rw [(sb.pow 4) p (by omega), zero_mul]
  rw [coeff_prt, if_pos (show (25 * n + 24) % 5 = 4 by omega)] at h2
  exact h2

/-! ### The series of the entry modulo 25 -/

/-- The correction term. -/
noncomputable def Sg : (ZMod 25)⟦X⟧ :=
  ser fun k => (-1) ^ k * ((k : ZMod 25) * (2 * (k : ZMod 25) + 1))

theorem nine_pow (k : ℕ) : (9 : ZMod 25) ^ k = (-1) ^ k * (1 - 10 * (k : ZMod 25)) := by
  have z : (25 : ZMod 25) = 0 := by decide
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (-4 * (k : ZMod 25) * (-1) ^ k) * z

theorem B_split : (ser fun k => (9 : ZMod 25) ^ k * (2 * (k : ZMod 25) + 1))
    = J - C 10 * Sg := by
  ext m
  unfold J Sg
  rw [map_sub, coeff_C_mul, coeff_ser, coeff_ser, coeff_ser, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : T k = m
  · rw [if_pos h, if_pos h, if_pos h, nine_pow]
    ring
  · rw [if_neg h, if_neg h, if_neg h]
    ring

theorem Sg_coeff (i : ℕ) (h0 : i % 5 ≠ 0) (h1 : i % 5 ≠ 1) :
    5 * coeff i Sg = 0 := by
  have e : 5 * coeff i Sg = coeff i (ser fun k =>
      5 * ((-1) ^ k * ((k : ZMod 25) * (2 * (k : ZMod 25) + 1)))) := by
    unfold Sg
    rw [coeff_ser, coeff_ser, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : T k = i
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [e]
  refine coeff_ser_zero _ _ fun k hk => ?_
  have h3 := T_mod5 k
  rw [hk] at h3
  have h4 : k % 5 = 2 := by omega
  obtain ⟨q, rfl⟩ : ∃ q, k = 5 * q + 2 := ⟨k / 5, by omega⟩
  have z : (25 : ZMod 25) = 0 := by decide
  push_cast
  linear_combination ((-1) ^ (5 * q + 2) * ((5 * (q : ZMod 25) + 2) * (2 * (q : ZMod 25) + 1))) * z

theorem SgE_coeff (n : ℕ) (hn : n % 5 = 4) :
    5 * coeff n (Sg * (E : (ZMod 25)⟦X⟧)) = 0 := by
  rw [coeff_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero ?_
  rintro ⟨p, q⟩ h
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
  have h' : p + q = n := h
  change 5 * (coeff p Sg * coeff q (E : (ZMod 25)⟦X⟧)) = 0
  by_cases h3 : p % 5 = 0 ∨ p % 5 = 1
  · rw [E_coeff q (by omega) (by omega) (by omega), mul_zero, mul_zero]
  · rw [← mul_assoc, Sg_coeff p (by omega) (by omega), zero_mul]

theorem cube_one : ∀ x : ZMod 25, x ^ 3 = 1 → x = 1 := by decide

theorem alg25 {A : Type*} [CommRing A] {F e g s W : A} (z : (25 : A) = 0)
    (hF : F ^ 3 * (e ^ 3 - 10 * s) = 1) (hG : e * g = 1)
    (hW : ((F * e) ^ 2 + F * e + 1) * W = 1) : F = g + 20 * s * g ^ 4 := by
  have h1 : (F * e - 1) * ((F * e) ^ 2 + F * e + 1) = 10 * s * F ^ 3 := by
    linear_combination hF
  have h2 : F * e - 1 = 10 * s * F ^ 3 * W := by
    linear_combination W * h1 - (F * e - 1) * hW
  have h3 : 5 * (F * e - 1) = 0 := by
    linear_combination 5 * h2 + (2 * s * F ^ 3 * W) * z
  have h4 : 10 * W = 20 := by
    linear_combination 20 * hW - (4 * W * (F * e + 2)) * h3 - (2 * W) * z
  have h5 : F * e - 1 = 20 * s * F ^ 3 := by
    linear_combination h2 + (s * F ^ 3) * h4
  have h6 : 5 * F = 5 * g := by
    linear_combination g * h3 - 5 * F * hG
  linear_combination g * h5 - F * hG
    + (4 * s * g * (F ^ 2 + F * g + g ^ 2)) * h6

/-- A cube root of the inverse of `B`, modulo 25. -/
theorem root25 (F : (ZMod 25)⟦X⟧)
    (hF : F ^ 3 * (ser fun k => (9 : ZMod 25) ^ k * (2 * (k : ZMod 25) + 1)) = 1) :
    F = G + 20 * Sg * G ^ 4 := by
  have c10 : (C (10 : ZMod 25) : (ZMod 25)⟦X⟧) = 10 := map_ofNat _ 10
  have hB0 : constantCoeff (ser fun k => (9 : ZMod 25) ^ k * (2 * (k : ZMod 25) + 1)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_ser, Finset.sum_range_succ,
      Finset.sum_range_zero, if_pos T_zero]
    simp
  have hF0 : constantCoeff F = 1 := by
    have h := congrArg constantCoeff hF
    rw [map_mul, map_pow, hB0, map_one, mul_one] at h
    exact cube_one _ h
  rw [B_split, jacobi, c10] at hF
  have hG := E_mul_G (R := ZMod 25)
  have hE0 := const_E (R := ZMod 25)
  have z := h25
  have hu : IsUnit ((F * E) ^ 2 + F * E + 1) := by
    rw [isUnit_iff_constantCoeff]
    simp only [map_add, map_mul, map_pow, map_one, hF0, hE0]
    exact IsUnit.of_mul_eq_one (17 : ZMod 25) (by decide)
  obtain ⟨W, hW⟩ := hu.exists_right_inv
  exact alg25 z hF hG hW

theorem part25 (F : (ZMod 25)⟦X⟧)
    (hF : F ^ 3 * (ser fun k => (9 : ZMod 25) ^ k * (2 * (k : ZMod 25) + 1)) = 1) (n : ℕ) :
    coeff (25 * n + 24) F = 0 := by
  have hG := E_mul_G (R := ZMod 25)
  have c4 : (C (4 : ZMod 25) : (ZMod 25)⟦X⟧) = 4 := map_ofNat _ 4
  have c5 : (C (5 : ZMod 25) : (ZMod 25)⟦X⟧) = 5 := map_ofNat _ 5
  have e : 20 * Sg * (G : (ZMod 25)⟦X⟧) ^ 4 = C 4 * (C 5 * ((Sg * E) * G ^ 5)) := by
    rw [c4, c5]
    linear_combination (-20 * Sg * G ^ 4) * hG
  rw [root25 F hF, map_add, ramanujan, zero_add, e, coeff_C_mul, coeff_C_mul, coeff_mul,
    Finset.mul_sum]
  have h0 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (25 * n + 24),
      5 * (coeff x.1 (Sg * (E : (ZMod 25)⟦X⟧)) * coeff x.2 ((G : (ZMod 25)⟦X⟧) ^ 5)) = 0 := by
    refine Finset.sum_eq_zero ?_
    rintro ⟨p, q⟩ h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
    have h' : p + q = 25 * n + 24 := h
    change 5 * (coeff p (Sg * (E : (ZMod 25)⟦X⟧)) * coeff q ((G : (ZMod 25)⟦X⟧) ^ 5)) = 0
    by_cases hq : 5 ∣ q
    · rw [← mul_assoc, SgE_coeff p (by omega), zero_mul]
    · rw [mul_left_comm, frob25, if_neg hq, mul_zero]
  rw [h0, mul_zero]

/-! ### The series of the entry modulo 7 -/

theorem B7_coeff (i : ℕ) (h0 : i % 7 ≠ 0) (h1 : i % 7 ≠ 1) (h3 : i % 7 ≠ 3) :
    coeff i (ser fun k => (9 : ZMod 7) ^ k * (2 * (k : ZMod 7) + 1)) = 0 := by
  refine coeff_ser_zero _ _ fun k hk => ?_
  have h := T_mod7 k
  rw [hk] at h
  have h4 : k % 7 = 3 := by omega
  obtain ⟨q, rfl⟩ : ∃ q, k = 7 * q + 3 := ⟨k / 7, by omega⟩
  have z : (7 : ZMod 7) = 0 := by decide
  push_cast
  linear_combination (9 ^ (7 * q + 3) * (2 * (q : ZMod 7) + 1)) * z

theorem part7_aux (F b : (ZMod 7)⟦X⟧) (hF : F ^ 3 * b = 1)
    (hB : ∀ i : ℕ, i % 7 ≠ 0 → i % 7 ≠ 1 → i % 7 ≠ 3 → coeff i b = 0) (n : ℕ) :
    coeff (7 * n + 5) F = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have e : F = F ^ 7 * (b * b) := by
    linear_combination (- F * (F ^ 3 * b + 1)) * hF
  rw [e, coeff_mul]
  refine Finset.sum_eq_zero ?_
  rintro ⟨p, q⟩ h
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
  have h' : p + q = 7 * n + 5 := h
  change coeff p (F ^ 7) * coeff q (b * b) = 0
  by_cases hp : 7 ∣ p
  · have hq : q % 7 = 5 := by omega
    have h2 : coeff q (b * b) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero ?_
      rintro ⟨i, j⟩ hij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      have hij' : i + j = q := hij
      change coeff i b * coeff j b = 0
      by_cases hi : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 3
      · rw [hB j (by omega) (by omega) (by omega), mul_zero]
      · rw [hB i (by omega) (by omega) (by omega), zero_mul]
    rw [h2, mul_zero]
  · rw [frob 7, if_neg hp, zero_mul]

theorem part7 (F : (ZMod 7)⟦X⟧)
    (hF : F ^ 3 * (ser fun k => (9 : ZMod 7) ^ k * (2 * (k : ZMod 7) + 1)) = 1) (n : ℕ) :
    coeff (7 * n + 5) F = 0 :=
  part7_aux F _ hF B7_coeff n

/-! ### Reduction of the integer series -/

theorem reduce (M : ℕ) (a : ℕ → ℤ)
    (h : (PowerSeries.mk a) ^ 3 * (PowerSeries.mk fun m => ∑ n ∈ Finset.range (m + 1),
      if n * (n + 1) / 2 = m then (9 : ℤ) ^ n * (2 * (n : ℤ) + 1) * (-1 : ℤ) ^ m else 0) = 1) :
    (PowerSeries.mk fun m => (-1 : ZMod M) ^ m * (a m : ZMod M)) ^ 3
      * (ser fun k => (9 : ZMod M) ^ k * (2 * (k : ZMod M) + 1)) = 1 := by
  have h1 := congrArg (fun f => PowerSeries.map (Int.castRingHom (ZMod M)) (rescale (-1 : ℤ) f)) h
  simp only [map_mul, map_pow, map_one] at h1
  have e1 : PowerSeries.map (Int.castRingHom (ZMod M)) (rescale (-1 : ℤ) (PowerSeries.mk a))
      = PowerSeries.mk fun m => (-1 : ZMod M) ^ m * (a m : ZMod M) := by
    ext m
    rw [coeff_map, coeff_rescale, coeff_mk, coeff_mk]
    simp
  have e2 : PowerSeries.map (Int.castRingHom (ZMod M)) (rescale (-1 : ℤ)
      (PowerSeries.mk fun m => ∑ n ∈ Finset.range (m + 1),
        if n * (n + 1) / 2 = m then (9 : ℤ) ^ n * (2 * (n : ℤ) + 1) * (-1 : ℤ) ^ m else 0))
      = ser fun k => (9 : ZMod M) ^ k * (2 * (k : ZMod M) + 1) := by
    ext m
    rw [coeff_map, coeff_rescale, coeff_mk, coeff_ser, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hT : T k = k * (k + 1) / 2 := rfl
    rw [hT]
    by_cases hk : k * (k + 1) / 2 = m
    · rw [if_pos hk, if_pos hk]
      have s : (-1 : ℤ) ^ m * (9 ^ k * (2 * (k : ℤ) + 1) * (-1) ^ m)
          = 9 ^ k * (2 * (k : ℤ) + 1) := by
        have s1 : (-1 : ℤ) ^ m * (-1) ^ m = 1 := by
          rw [← mul_pow]
          norm_num
        linear_combination (9 ^ k * (2 * (k : ℤ) + 1)) * s1
      rw [s]
      simp
    · rw [if_neg hk, if_neg hk, mul_zero, map_zero]
  rw [e1, e2] at h1
  exact h1

theorem cast_zero (M m : ℕ) (x : ℤ) (h : (-1 : ZMod M) ^ m * (x : ZMod M) = 0) :
    (M : ℤ) ∣ x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd x M]
  have s1 : (-1 : ZMod M) ^ m * (-1) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-1 : ZMod M) ^ m * h - (x : ZMod M) * s1

end OMA.P38_a202438

theorem OMA.solution : type_of% @OMA.S_oeis_a202438_c2.main := by
  intro a h
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have h1 := OMA.P38_a202438.part25 _ (OMA.P38_a202438.reduce 25 a h) n
    rw [PowerSeries.coeff_mk] at h1
    exact_mod_cast OMA.P38_a202438.cast_zero 25 _ _ h1
  · have h1 := OMA.P38_a202438.part7 _ (OMA.P38_a202438.reduce 7 a h) n
    rw [PowerSeries.coeff_mk] at h1
    exact_mod_cast OMA.P38_a202438.cast_zero 7 _ _ h1
