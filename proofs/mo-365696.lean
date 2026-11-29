import OMAStatements.S_mo_365696

/-! Disproof of the real Riesz-Thorin inequality with constant one (MathOverflow 365696).

Counterexample: the real Hadamard map `T (a, b) = (a + b, a - b)` on `ℝ²`.
* `‖T x‖₂ = √2 ‖x‖₂` for all `x`;
* `‖T x‖₁ = 2 ‖x‖_∞` for all `x`;
* interpolating with `θ = 1/2` gives `p = 4`, `q = 4/3` and the predicted bound
  `√2 ^ (1/2) * 2 ^ (1/2) = 2 ^ (3/4)`, but at `x = (9/2, 7/2)` one has `T x = (8, 1)`,
  `‖T x‖_{4/3} = 17 ^ (3/4) = 4913 ^ (1/4)` while `2 ^ (3/4) ‖x‖₄ = 4481 ^ (1/4)`.
The counterexample was found independently by a numerical search over small matrices. -/

open scoped ENNReal

namespace OMA.Disproof365696

open OMA.S_mo_365696

/-- The real Hadamard map. -/
def T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 0 + x 1, x 0 - x 1]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

theorem T_zero (x : Fin 2 → ℝ) : T x 0 = x 0 + x 1 := by simp [T]
theorem T_one (x : Fin 2 → ℝ) : T x 1 = x 0 - x 1 := by simp [T]

theorem norm_two (x : Fin 2 → ℝ) : lpNorm 2 x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  unfold lpNorm
  rw [PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_two]

theorem norm_one (x : Fin 2 → ℝ) : lpNorm 1 x = |x 0| + |x 1| := by
  unfold lpNorm
  rw [PiLp.norm_eq_of_L1]
  simp [Fin.sum_univ_two]

theorem le_norm_top (x : Fin 2 → ℝ) (i : Fin 2) : |x i| ≤ lpNorm ∞ x := by
  unfold lpNorm
  have h := PiLp.norm_apply_le (WithLp.toLp ∞ x : PiLp ∞ (fun _ : Fin 2 => ℝ)) i
  simpa using h

theorem norm_ofReal (r : ℝ) (hr : 0 < r) (x : Fin 2 → ℝ) :
    lpNorm (ENNReal.ofReal r) x = (|x 0| ^ r + |x 1| ^ r) ^ (1 / r) := by
  unfold lpNorm
  have h : 0 < (ENNReal.ofReal r).toReal := by
    rw [ENNReal.toReal_ofReal hr.le]; exact hr
  rw [PiLp.norm_eq_sum h]
  simp [Fin.sum_univ_two, ENNReal.toReal_ofReal hr.le]

theorem bound_two (x : Fin 2 → ℝ) : lpNorm 2 (T x) ≤ Real.sqrt 2 * lpNorm 2 x := by
  rw [norm_two, norm_two, T_zero, T_one, ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  apply le_of_eq
  ring

theorem bound_one (x : Fin 2 → ℝ) : lpNorm 1 (T x) ≤ 2 * lpNorm ∞ x := by
  rw [norm_one, T_zero, T_one]
  obtain ⟨a1, a2⟩ := abs_le.mp (le_norm_top x 0)
  obtain ⟨b1, b2⟩ := abs_le.mp (le_norm_top x 1)
  rcases abs_cases (x 0 + x 1) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases (x 0 - x 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1, e2] <;> linarith

theorem two_inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

theorem hp : (ENNReal.ofReal 4)⁻¹ =
    ENNReal.ofReal (1 - 1 / 2) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (1 / 2) * (∞ : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.inv_top, mul_zero, add_zero, two_inv, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  congr 1
  norm_num

theorem hq : (ENNReal.ofReal (4 / 3))⁻¹ =
    ENNReal.ofReal (1 - 1 / 2) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (1 / 2) * (1 : ℝ≥0∞)⁻¹ := by
  rw [inv_one, mul_one, two_inv, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  congr 1
  norm_num

/-- `(a ^ (1/4)) ^ 4 = a` for nonnegative `a`. -/
theorem fourth (a : ℝ) (ha : 0 ≤ a) : (a ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

theorem lhs_val : lpNorm (ENNReal.ofReal (4 / 3)) (T ![9 / 2, 7 / 2]) ^ (4 : ℕ) = 4913 := by
  rw [norm_ofReal _ (by norm_num), T_zero, T_one]
  have e0 : (![(9 : ℝ) / 2, 7 / 2] : Fin 2 → ℝ) 0 + (![(9 : ℝ) / 2, 7 / 2] : Fin 2 → ℝ) 1 = 8 := by
    simp; norm_num
  have e1 : (![(9 : ℝ) / 2, 7 / 2] : Fin 2 → ℝ) 0 - (![(9 : ℝ) / 2, 7 / 2] : Fin 2 → ℝ) 1 = 1 := by
    simp; norm_num
  rw [e0, e1]
  have h8 : |(8 : ℝ)| ^ ((4 : ℝ) / 3) = 16 := by
    rw [abs_of_pos (by norm_num), show (8 : ℝ) = (2 : ℝ) ^ ((3 : ℕ) : ℝ) by
      rw [Real.rpow_natCast]; norm_num, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((4 : ℝ) / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h1 : |(1 : ℝ)| ^ ((4 : ℝ) / 3) = 1 := by
    rw [abs_one, Real.one_rpow]
  rw [h8, h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show (1 : ℝ) / (4 / 3) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem rhs_val : (Real.sqrt 2 ^ ((1 : ℝ) - 1 / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) *
    lpNorm (ENNReal.ofReal 4) ![9 / 2, 7 / 2]) ^ (4 : ℕ) = 4481 := by
  rw [norm_ofReal _ (by norm_num), mul_pow, mul_pow]
  have a : (Real.sqrt 2 ^ ((1 : ℝ) - 1 / 2)) ^ (4 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg 2),
      show ((1 : ℝ) - 1 / 2) * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt (by norm_num)]
  have b : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((1 : ℝ) / 2) * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have c : ((|(![(9 : ℝ) / 2, 7 / 2] : Fin 2 → ℝ) 0| ^ (4 : ℝ) +
      |(![(9 : ℝ) / 2, 7 / 2] : Fin 2 → ℝ) 1| ^ (4 : ℝ)) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 4481 / 8 := by
    rw [fourth _ (by positivity)]
    have e : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast, Real.rpow_natCast]
    simp
    norm_num [abs_of_pos]
  rw [a, b, c]
  norm_num

end OMA.Disproof365696

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365696.main) := by
  intro h
  have key := h 2 2 OMA.Disproof365696.T 2 2 ∞ 1 (ENNReal.ofReal 4) (ENNReal.ofReal (4 / 3))
    (1 / 2) one_le_two one_le_two le_top le_rfl (by norm_num) (by norm_num)
    OMA.Disproof365696.hp OMA.Disproof365696.hq (Real.sqrt 2) 2 (Real.sqrt_nonneg 2)
    (by norm_num) OMA.Disproof365696.bound_two OMA.Disproof365696.bound_one ![9 / 2, 7 / 2]
  have hl : (0 : ℝ) ≤ OMA.S_mo_365696.lpNorm (ENNReal.ofReal (4 / 3))
      (OMA.Disproof365696.T ![9 / 2, 7 / 2]) := by
    rw [OMA.Disproof365696.norm_ofReal _ (by norm_num)]
    positivity
  have h4 := pow_le_pow_left₀ hl key 4
  rw [OMA.Disproof365696.lhs_val, OMA.Disproof365696.rhs_val] at h4
  norm_num at h4
