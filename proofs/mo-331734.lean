import OMAStatements.S_mo_331734

namespace P331734
open OMA.S_mo_331734 PowerSeries

section
variable {k : Type} [Field k]

noncomputable def G (c : k) (d : ℕ) : PowerSeries k :=
  PowerSeries.mk fun m => (-1 : k) ^ m * ((Nat.choose (m + d) d : ℕ) : k) * c⁻¹ ^ (m + d + 1)

theorem step0 (c : k) (hc : c ≠ 0) : (X + C c) * G c 0 = 1 := by
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  ext m
  rw [add_mul, map_add, coeff_C_mul]
  rcases m with _ | m
  · rw [coeff_zero_X_mul, G, coeff_mk, coeff_zero_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, add_zero, zero_add, pow_one,
      mul_one, one_mul]
    linear_combination hcc
  · rw [coeff_succ_X_mul, G, coeff_mk, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega)]
    simp only [Nat.choose_zero_right, Nat.cast_one, add_zero, mul_one]
    linear_combination ((-1 : k) ^ (m + 1) * c⁻¹ ^ (m + 1)) * hcc

theorem stepS (c : k) (hc : c ≠ 0) (d : ℕ) : (X + C c) * G c (d + 1) = G c d := by
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  ext m
  rw [add_mul, map_add, coeff_C_mul]
  rcases m with _ | m
  · rw [coeff_zero_X_mul, G, G, coeff_mk, coeff_mk]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, one_mul]
    linear_combination (c⁻¹ ^ (d + 1)) * hcc
  · rw [coeff_succ_X_mul, G, G, coeff_mk, coeff_mk, coeff_mk]
    have hP : (m + 1 + (d + 1)).choose (d + 1) = (m + 1 + d).choose d + (m + (d + 1)).choose (d + 1) := by
      rw [show m + 1 + (d + 1) = (m + 1 + d) + 1 by omega, Nat.choose_succ_succ',
        show m + 1 + d = m + (d + 1) by omega]
    have hPk : (((m + 1 + (d + 1)).choose (d + 1) : ℕ) : k) =
        (((m + 1 + d).choose d : ℕ) : k) + (((m + (d + 1)).choose (d + 1) : ℕ) : k) := by
      rw [hP, Nat.cast_add]
    linear_combination ((-1 : k) ^ (m + 1) * c * c⁻¹ ^ (m + 1 + (d + 1) + 1)) * hPk +
      ((-1 : k) ^ (m + 1) * ((((m + 1 + d).choose d : ℕ) : k) + (((m + (d + 1)).choose (d + 1) : ℕ) : k)) *
        c⁻¹ ^ (m + 1 + (d + 1))) * hcc

theorem powmul (c : k) (hc : c ≠ 0) (d : ℕ) : (X + C c) ^ (d + 1) * G c d = 1 := by
  induction d with
  | zero => rw [zero_add, pow_one]; exact step0 c hc
  | succ d ih => rw [pow_succ, mul_assoc, stepS c hc d, ih]

theorem invG (c : k) (hc : c ≠ 0) (d : ℕ) : ((X + C c) ^ (d + 1))⁻¹ = G c d := by
  have h : constantCoeff ((X + C c) ^ (d + 1)) ≠ 0 := by
    simp [map_pow, hc]
  rw [PowerSeries.inv_eq_iff_mul_eq_one h, mul_comm]
  exact powmul c hc d

theorem coeffG_zero_iff (c : k) (hc : c ≠ 0) (m d : ℕ) :
    coeff m (G c d) = 0 ↔ (((m + d).choose d : ℕ) : k) = 0 := by
  rw [G, coeff_mk]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      · exact h
    · exact absurd h (pow_ne_zero _ (inv_ne_zero hc))
  · intro h
    rw [h, mul_zero, zero_mul]

theorem coeff0G (c : k) (d : ℕ) : coeff 0 (G c d) = c⁻¹ ^ (d + 1) := by
  rw [G, coeff_mk, zero_add, Nat.choose_self]
  first | ring | (push_cast; ring) | simp

theorem coeff1G (c : k) (d : ℕ) : coeff 1 (G c d) = -((d : k) + 1) * c⁻¹ ^ (d + 2) := by
  rw [G, coeff_mk, Nat.add_comm 1 d, Nat.choose_succ_self_right]
  first | (push_cast; ring) | ring

theorem c0mul (φ ψ : PowerSeries k) : coeff 0 (φ * ψ) = coeff 0 φ * coeff 0 ψ := by
  simp only [coeff_zero_eq_constantCoeff_apply, map_mul]

theorem c1mul (φ ψ : PowerSeries k) :
    coeff 1 (φ * ψ) = coeff 0 φ * coeff 1 ψ + coeff 1 φ * coeff 0 ψ := by
  first
  | (rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]; done)
  | (rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]; rfl)
  | (rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide)])

theorem res2_0 (e : Fin 2 → ℕ) (P : Fin 2 → k) (hne : P 0 - P 1 ≠ 0) (h1 : 1 ≤ e 1) :
    res e P 0 = coeff (e 0 - 1) (G (P 0 - P 1) (e 1 - 1)) := by
  unfold res
  rw [show (Finset.univ.erase (0 : Fin 2)) = {1} by first | decide | (ext i; fin_cases i <;> simp), Finset.prod_singleton,
    ← invG (P 0 - P 1) hne, Nat.sub_add_cancel h1]

theorem res2_1 (e : Fin 2 → ℕ) (P : Fin 2 → k) (hne : P 1 - P 0 ≠ 0) (h0 : 1 ≤ e 0) :
    res e P 1 = coeff (e 1 - 1) (G (P 1 - P 0) (e 0 - 1)) := by
  unfold res
  rw [show (Finset.univ.erase (1 : Fin 2)) = {0} by first | decide | (ext i; fin_cases i <;> simp), Finset.prod_singleton,
    ← invG (P 1 - P 0) hne, Nat.sub_add_cancel h0]

theorem resN (a b c : k) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : coeff 1 (((X + C a) ^ 2)⁻¹ * (((X + C b) ^ 2)⁻¹ * ((X + C c) ^ 4)⁻¹)) = 0) :
    2 * b * c + 2 * a * c + 4 * a * b = 0 := by
  have e1 : ((X + C a) ^ 2)⁻¹ = G a 1 := invG a ha 1
  have e2 : ((X + C b) ^ 2)⁻¹ = G b 1 := invG b hb 1
  have e3 : ((X + C c) ^ 4)⁻¹ = G c 3 := invG c hc 3
  rw [e1, e2, e3] at h
  rw [c1mul, c1mul, c0mul, coeff0G, coeff0G, coeff0G, coeff1G, coeff1G, coeff1G] at h
  have h' : (a⁻¹ ^ 2 * b⁻¹ ^ 2 * c⁻¹ ^ 4) * (2 * a⁻¹ + 2 * b⁻¹ + 4 * c⁻¹) = 0 := by
    try push_cast at h
    linear_combination -h
  have hs : 2 * a⁻¹ + 2 * b⁻¹ + 4 * c⁻¹ = 0 := by
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha))
        (pow_ne_zero _ (inv_ne_zero hb))) (pow_ne_zero _ (inv_ne_zero hc)))
    · exact h''
  have hxa : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hxb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  have hxc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination (a * b * c) * hs + (-2 * b * c) * hxa + (-2 * a * c) * hxb +
    (-4 * a * b) * hxc

end

theorem choose_dvd_iff {p : ℕ} (hp : p.Prime) {r s : ℕ} (hr : r < p) (hs : s < p) :
    p ∣ (r + s).choose s ↔ p ≤ r + s := by
  have key := Nat.add_choose_mul_factorial_mul_factorial r s
  constructor
  · intro h
    have h2 : p ∣ (r + s).factorial := by
      rw [← key]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
    exact (Nat.Prime.dvd_factorial hp).1 h2
  · intro h
    have h1 : p ∣ (r + s).factorial := (Nat.Prime.dvd_factorial hp).2 h
    rw [← key] at h1
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
      · exact h3
      · exact absurd ((Nat.Prime.dvd_factorial hp).1 h3) (by omega)
    · exact absurd ((Nat.Prime.dvd_factorial hp).1 h2) (by omega)

end P331734

open P331734 PowerSeries OMA.S_mo_331734 in
theorem OMA.solution : type_of% @OMA.S_mo_331734.main := by
  intro p hp k _ _ _
  refine ⟨?_, ?_⟩
  · intro e he
    have h0 := he 0
    have h1 := he 1
    constructor
    · rintro ⟨P, hP, hr⟩
      have hne : P 0 - P 1 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
      have h := hr 0
      rw [res2_0 e P hne (by omega), coeffG_zero_iff _ hne, CharP.cast_eq_zero_iff k p] at h
      have := (choose_dvd_iff hp (r := e 0 - 1) (s := e 1 - 1) (by omega) (by omega)).1 h
      omega
    · intro hle
      have hn0 : (![0, 1] : Fin 2 → k) 0 - ![0, 1] 1 ≠ 0 := by simp
      have hn1 : (![0, 1] : Fin 2 → k) 1 - ![0, 1] 0 ≠ 0 := by simp
      refine ⟨![0, 1], ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij)
      · show res e (![0, 1] : Fin 2 → k) 0 = 0
        rw [res2_0 e _ hn0 (by omega), coeffG_zero_iff _ hn0, CharP.cast_eq_zero_iff k p]
        exact (choose_dvd_iff hp (by omega) (by omega)).2 (by omega)
      · show res e (![0, 1] : Fin 2 → k) 1 = 0
        rw [res2_1 e _ hn1 (by omega), coeffG_zero_iff _ hn1, CharP.cast_eq_zero_iff k p]
        exact (choose_dvd_iff hp (by omega) (by omega)).2 (by omega)
  · intro hp5
    refine ⟨by omega, ?_⟩
    rintro ⟨P, hP, hr⟩
    have h5 : (5 : k) = 0 := by
      have := CharP.cast_eq_zero k p
      rw [hp5] at this
      exact_mod_cast this
    have d01 : P 0 - P 1 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
    have d02 : P 0 - P 2 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
    have d03 : P 0 - P 3 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
    have d20 : P 2 - P 0 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
    have d21 : P 2 - P 1 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
    have d23 : P 2 - P 3 ≠ 0 := sub_ne_zero.2 (hP.ne (by decide))
    have r0 : res ![2, 2, 2, 4] P 0 = coeff 1 (((X + C (P 0 - P 1)) ^ 2)⁻¹ *
        (((X + C (P 0 - P 2)) ^ 2)⁻¹ * ((X + C (P 0 - P 3)) ^ 4)⁻¹)) := by
      unfold res
      rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by first | decide | (ext i; fin_cases i <;> simp),
        Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.prod_singleton]
      rfl
    have r2 : res ![2, 2, 2, 4] P 2 = coeff 1 (((X + C (P 2 - P 0)) ^ 2)⁻¹ *
        (((X + C (P 2 - P 1)) ^ 2)⁻¹ * ((X + C (P 2 - P 3)) ^ 4)⁻¹)) := by
      unfold res
      rw [show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by first | decide | (ext i; fin_cases i <;> simp),
        Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
        Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.prod_singleton]
      rfl
    have n0 := resN _ _ _ d01 d02 d03 (by rw [← r0]; exact hr 0)
    have n2 := resN _ _ _ d20 d21 d23 (by rw [← r2]; exact hr 2)
    have hT : (P 2 - P 3) ^ 2 * (P 0 - P 2) = 0 := by
      linear_combination (-2 * P 1 - 2 * P 2 - P 3) * n0 + (-P 0 + 2 * P 1 - 2 * P 2 + P 3) * n2 +
        (4*(P 0)^2*(P 1) + 2*(P 0)^2*(P 2) + 2*(P 0)^2*(P 3) - 4*(P 0)*(P 1)^2 - 2*(P 0)*(P 1)*(P 2) - 4*(P 0)*(P 1)*(P 3) - 3*(P 0)*(P 2)^2 - 2*(P 0)*(P 2)*(P 3) - (P 0)*(P 3)^2 + 4*(P 1)^2*(P 2) - 4*(P 1)*(P 2)^2 + 6*(P 1)*(P 2)*(P 3) + 3*(P 2)^3 - 2*(P 2)^2*(P 3) + (P 2)*(P 3)^2) * h5
    exact mul_ne_zero (pow_ne_zero 2 d23) d02 hT
