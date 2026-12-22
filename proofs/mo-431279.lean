import OMAStatements.S_mo_431279

namespace P431279

open OMA.S_mo_431279

def N (z : R) : ℤ := z.re ^ 2 + 30 * z.im ^ 2

theorem N_mul (z w : R) : N (z * w) = N z * N w := by
  simp only [N, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

theorem N_nonneg (z : R) : 0 ≤ N z := by
  unfold N; positivity

theorem N_one : N (1 : R) = 1 := by
  unfold N
  rw [show (1 : R).re = 1 from rfl, show (1 : R).im = 0 from rfl]
  norm_num

theorem unit_of_N (z : R) (h : N z = 1) : IsUnit z := by
  unfold N at h
  have hy : z.im ^ 2 = 0 := by
    have := sq_nonneg z.re
    have := sq_nonneg z.im
    generalize z.re ^ 2 = X at *
    generalize z.im ^ 2 = Y at *
    omega
  have hi : z.im = 0 := by simpa using hy
  have hr : z.re * z.re = 1 := by rw [hy] at h; nlinarith
  have hzz : z * z = 1 := by
    apply QuadraticAlgebra.ext
    · show z.re * z.re + (-30) * z.im * z.im = 1
      rw [hi, hr]; ring
    · show z.re * z.im + z.im * z.re + 0 * z.im * z.im = 0
      rw [hi]; ring
  exact ⟨⟨z, z, hzz, hzz⟩, rfl⟩

theorem N_of_unit (z : R) (h : IsUnit z) : N z = 1 := by
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp h
  have := congrArg N hw
  rw [N_mul, N_one] at this
  exact Int.eq_one_of_mul_eq_one_right (N_nonneg z) this

theorem norm_list (z : R) (h : N z ≤ 33) :
    N z = 0 ∨ N z = 1 ∨ N z = 4 ∨ N z = 9 ∨ N z = 16 ∨ N z = 25 ∨ N z = 30 ∨ N z = 31 := by
  unfold N at *
  have hx := sq_nonneg z.re
  have hy := sq_nonneg z.im
  have h1 : z.im ^ 2 ≤ 1 := by
    generalize z.re ^ 2 = X at *
    generalize z.im ^ 2 = Y at *
    omega
  have h2 : z.re ^ 2 ≤ 33 := by
    generalize z.re ^ 2 = X at *
    generalize z.im ^ 2 = Y at *
    omega
  have hi1 : -1 ≤ z.im := by nlinarith
  have hi2 : z.im ≤ 1 := by nlinarith
  have hr1 : -5 ≤ z.re := by nlinarith
  have hr2 : z.re ≤ 5 := by nlinarith
  obtain ⟨x, y⟩ := z
  simp only at *
  clear h1 h2 hx hy
  revert h
  interval_cases x <;> interval_cases y <;> norm_num

theorem irr (x : R) (n : ℤ) (hn : N x = n) (h0 : n ≠ 0) (h1 : n ≠ 1)
    (hg : ∀ a b : R, 2 ≤ N a → 2 ≤ N b → N a * N b = n → False) : Irreducible x := by
  refine ⟨fun hu => h1 (by rw [← hn]; exact N_of_unit x hu), fun a b hab => ?_⟩
  have hab' : N a * N b = n := by rw [← N_mul, ← hab, hn]
  by_contra hc
  simp only [not_or] at hc
  have ha1 : N a ≠ 1 := fun e => hc.1 (unit_of_N a e)
  have hb1 : N b ≠ 1 := fun e => hc.2 (unit_of_N b e)
  have ha0 : N a ≠ 0 := fun e => h0 (by rw [← hab', e, zero_mul])
  have hb0 : N b ≠ 0 := fun e => h0 (by rw [← hab', e, mul_zero])
  have := N_nonneg a
  have := N_nonneg b
  exact hg a b (by omega) (by omega) hab'

theorem small (n : ℤ) (hn : n = 4 ∨ n = 9 ∨ n = 66) :
    ∀ a b : R, 2 ≤ N a → 2 ≤ N b → N a * N b = n → False := by
  intro a b ha hb hab
  have h33 : N a ≤ 33 := by rcases hn with rfl | rfl | rfl <;> nlinarith [N_nonneg a, N_nonneg b]
  rcases norm_list a h33 with h | h | h | h | h | h | h | h <;> rw [h] at hab ha <;>
    rcases hn with rfl | rfl | rfl <;> omega

theorem big : ∀ a b : R, 2 ≤ N a → 2 ≤ N b → N a * N b = 121 → False := by
  intro a b ha hb hab
  have key : ∀ A B : ℤ, 2 ≤ A → 2 ≤ B → A * B = 121 → A = 11 := by
    intro A B h1 h2 h3
    have : A ≤ 61 := by nlinarith
    interval_cases A <;> omega
  have h11 := key _ _ ha hb hab
  rcases norm_list a (by omega) with h | h | h | h | h | h | h | h <;> omega

theorem main' : type_of% @OMA.S_mo_431279.main := by
  dsimp only
  have hp : N (⟨6, 1⟩ : R) = 66 := by norm_num [N]
  have hq : N (⟨6, -1⟩ : R) = 66 := by norm_num [N]
  have h2 : N (2 : R) = 4 := by
    unfold N
    rw [show (2 : R).re = 2 from rfl, show (2 : R).im = 0 from rfl]
    norm_num
  have h3 : N (3 : R) = 9 := by
    unfold N
    rw [show (3 : R).re = 3 from rfl, show (3 : R).im = 0 from rfl]
    norm_num
  have h11 : N (11 : R) = 121 := by
    unfold N
    rw [show (11 : R).re = 11 from rfl, show (11 : R).im = 0 from rfl]
    norm_num
  refine ⟨by norm_num, ?_, irr _ 4 h2 (by norm_num) (by norm_num) (small 4 (by norm_num)),
    irr _ 9 h3 (by norm_num) (by norm_num) (small 9 (by norm_num)),
    irr _ 121 h11 (by norm_num) (by norm_num) big,
    irr _ 66 hp (by norm_num) (by norm_num) (small 66 (by norm_num)),
    irr _ 66 hq (by norm_num) (by norm_num) (small 66 (by norm_num)), ?_⟩
  · first | decide | rfl | (apply QuadraticAlgebra.ext <;> norm_num)
  · have s2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have s3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have s5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hu : ((Real.sqrt 2 : ℝ) * Complex.I) ^ 2 = -2 := by
      rw [mul_pow, s2, Complex.I_sq]; ring
    have hv : ((Real.sqrt 3 : ℝ) * Complex.I) ^ 2 = -3 := by
      rw [mul_pow, s3, Complex.I_sq]; ring
    have hw : ((Real.sqrt 5 : ℝ) * Complex.I) ^ 2 = -5 := by
      rw [mul_pow, s5, Complex.I_sq]; ring
    refine ⟨_, _, _, hu, hv, hw, ?_⟩
    generalize ((Real.sqrt 2 : ℝ) * Complex.I) = u at *
    generalize ((Real.sqrt 3 : ℝ) * Complex.I) = v at *
    generalize ((Real.sqrt 5 : ℝ) * Complex.I) = w at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (v ^ 2 * w ^ 2) * hu + (-2 * w ^ 2) * hv + 6 * hw
    · linear_combination (-(u ^ 2 * v ^ 2 + 11) * v ^ 2) * hu
        + (2 * (u ^ 2 * v ^ 2 + 11)) * hv + (u ^ 2 * v ^ 2) * hw
    · linear_combination -hu
    · linear_combination -hv
    · linear_combination (v ^ 2) * hu + (-2) * hv - hw
    · linear_combination (v ^ 2) * hu + (-2) * hv
    · linear_combination (v ^ 2) * hu + (-2) * hv

end P431279

theorem OMA.solution : type_of% @OMA.S_mo_431279.main := P431279.main'
