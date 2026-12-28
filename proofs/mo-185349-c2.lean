import OMAStatements.S_mo_185349_c2
import Mathlib

namespace OMA.mo_185349_c2_proof

open MvPolynomial

/-- The quartic `(x^2 + x y - y^2 - z^2)(x^2 + x y + y^2) + z^4`. -/
noncomputable def Fp : MvPolynomial (Fin 3) ℚ :=
  (X 0 * X 0 + X 0 * X 1 - X 1 * X 1 - X 2 * X 2) * (X 0 * X 0 + X 0 * X 1 + X 1 * X 1) +
    X 2 * X 2 * X 2 * X 2

theorem hsub {p q : MvPolynomial (Fin 3) ℚ} {n : ℕ} (hp : p.IsHomogeneous n)
    (hq : q.IsHomogeneous n) : (p - q).IsHomogeneous n := by
  first
  | exact hp.sub hq
  | (rw [sub_eq_add_neg]; exact hp.add hq.neg)
  | exact (mem_homogeneousSubmodule n (p - q)).mp
      (Submodule.sub_mem _ ((mem_homogeneousSubmodule n p).mpr hp)
        ((mem_homogeneousSubmodule n q).mpr hq))

theorem Fp_hom : Fp.IsHomogeneous 4 := by
  have h1 : ∀ i : Fin 3, (X i : MvPolynomial (Fin 3) ℚ).IsHomogeneous 1 := fun i => by
    first
    | exact isHomogeneous_X ℚ i
    | exact isHomogeneous_X i
    | exact isHomogeneous_X _ i
  have h2 : ∀ i j : Fin 3, (X i * X j : MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 := fun i j =>
    (h1 i).mul (h1 j)
  have hA : (X 0 * X 0 + X 0 * X 1 - X 1 * X 1 - X 2 * X 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 :=
    hsub (hsub ((h2 0 0).add (h2 0 1)) (h2 1 1)) (h2 2 2)
  have hB : (X 0 * X 0 + X 0 * X 1 + X 1 * X 1 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 :=
    ((h2 0 0).add (h2 0 1)).add (h2 1 1)
  have hC : (X 2 * X 2 * X 2 * X 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 4 :=
    (((h1 2).mul (h1 2)).mul (h1 2)).mul (h1 2)
  exact (hA.mul hB).add hC

theorem Fp_eval (v : Fin 3 → ℚ) :
    eval v Fp = (v 0 * v 0 + v 0 * v 1 - v 1 * v 1 - v 2 * v 2) * (v 0 * v 0 + v 0 * v 1 + v 1 * v 1) +
      v 2 * v 2 * v 2 * v 2 := by
  first
  | (simp [Fp]; done)
  | (simp [Fp] <;> ring1)
  | (simp only [Fp, map_add, map_sub, map_mul, eval_X])

/-- Modulo `2` the quartic only vanishes at the origin. -/
theorem mod_two : ∀ p q r : ZMod 2,
    (p * p + p * q - q * q - r * r) * (p * p + p * q + q * q) + r * r * r * r = 0 →
      p = 0 ∧ q = 0 ∧ r = 0 := by
  first
  | decide
  | (intro p q r h; fin_cases p <;> fin_cases q <;> fin_cases r <;> revert h <;> decide)

theorem two_dvd_of_cast {a : ℤ} (h : (a : ZMod 2) = 0) : (2 : ℤ) ∣ a := by
  first
  | exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).1 h
  | exact (CharP.intCast_eq_zero_iff (ZMod 2) 2 a).1 h
  | exact (ZMod.intCast_eq_zero_iff_dvd a 2).1 h

/-- The only integer zero of the quartic is the origin (descent modulo `2`). -/
theorem int_zero : ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs = n →
    (a * a + a * b - b * b - c * c) * (a * a + a * b + b * b) + c * c * c * c = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hn h
    have hz : ((((a * a + a * b - b * b - c * c) * (a * a + a * b + b * b) + c * c * c * c : ℤ)) :
        ZMod 2) = 0 := by rw [h]; simp
    obtain ⟨ha, hb, hc⟩ := mod_two (a : ZMod 2) (b : ZMod 2) (c : ZMod 2) (by
      first
      | exact_mod_cast hz
      | (push_cast at hz; exact hz)
      | simpa using hz)
    obtain ⟨a', rfl⟩ := two_dvd_of_cast ha
    obtain ⟨b', rfl⟩ := two_dvd_of_cast hb
    obtain ⟨c', rfl⟩ := two_dvd_of_cast hc
    have h' : (a' * a' + a' * b' - b' * b' - c' * c') * (a' * a' + a' * b' + b' * b') +
        c' * c' * c' * c' = 0 := by
      have h16 : (16 : ℤ) * ((a' * a' + a' * b' - b' * b' - c' * c') * (a' * a' + a' * b' + b' * b') +
          c' * c' * c' * c') = 0 := by linear_combination h
      rcases mul_eq_zero.mp h16 with h0 | h0
      · norm_num at h0
      · exact h0
    have e1 : (2 * a').natAbs = 2 * a'.natAbs := by
      first
      | (simp [Int.natAbs_mul]; done)
      | omega
      | (rw [Int.natAbs_mul]; rfl)
    have e2 : (2 * b').natAbs = 2 * b'.natAbs := by
      first
      | (simp [Int.natAbs_mul]; done)
      | omega
      | (rw [Int.natAbs_mul]; rfl)
    have e3 : (2 * c').natAbs = 2 * c'.natAbs := by
      first
      | (simp [Int.natAbs_mul]; done)
      | omega
      | (rw [Int.natAbs_mul]; rfl)
    rw [e1, e2, e3] at hn
    by_cases hlt : a'.natAbs + b'.natAbs + c'.natAbs < n
    · obtain ⟨h1, h2, h3⟩ := ih _ hlt a' b' c' rfl h'
      subst h1; subst h2; subst h3
      simp
    · have s0 : a'.natAbs + b'.natAbs + c'.natAbs = 0 := by omega
      have z1 : a' = 0 := Int.natAbs_eq_zero.mp (by omega)
      have z2 : b' = 0 := Int.natAbs_eq_zero.mp (by omega)
      have z3 : c' = 0 := Int.natAbs_eq_zero.mp (by omega)
      subst z1; subst z2; subst z3
      simp

theorem den_ne (q : ℚ) : (q.den : ℚ) ≠ 0 := by
  first
  | exact_mod_cast q.den_nz
  | exact_mod_cast q.den_ne_zero
  | exact_mod_cast q.pos.ne'
  | simp

theorem num_eq (q : ℚ) : (q.num : ℚ) = q * q.den := by
  first
  | exact (Rat.mul_den_eq_num q).symm
  | (have h := Rat.num_div_den q; rw [div_eq_iff (den_ne q)] at h; linarith)

theorem Fp_norat : ∀ v : Fin 3 → ℚ, eval v Fp = 0 → v = 0 := by
  intro v hv
  rw [Fp_eval] at hv
  have d0 := den_ne (v 0)
  have d1 := den_ne (v 1)
  have d2 := den_ne (v 2)
  have hD : ((v 0).den : ℚ) * (v 1).den * (v 2).den ≠ 0 := mul_ne_zero (mul_ne_zero d0 d1) d2
  obtain ⟨A, hA⟩ : ∃ A : ℤ, (A : ℚ) = v 0 * (((v 0).den : ℚ) * (v 1).den * (v 2).den) :=
    ⟨(v 0).num * (v 1).den * (v 2).den, by push_cast; rw [num_eq (v 0)]; ring⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (B : ℚ) = v 1 * (((v 0).den : ℚ) * (v 1).den * (v 2).den) :=
    ⟨(v 1).num * (v 0).den * (v 2).den, by push_cast; rw [num_eq (v 1)]; ring⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ, (C : ℚ) = v 2 * (((v 0).den : ℚ) * (v 1).den * (v 2).den) :=
    ⟨(v 2).num * (v 0).den * (v 1).den, by push_cast; rw [num_eq (v 2)]; ring⟩
  have hq : (((A * A + A * B - B * B - C * C) * (A * A + A * B + B * B) + C * C * C * C : ℤ) : ℚ) = 0 := by
    push_cast
    rw [hA, hB, hC]
    linear_combination (((v 0).den : ℚ) * (v 1).den * (v 2).den) ^ 4 * hv
  have hz : (A * A + A * B - B * B - C * C) * (A * A + A * B + B * B) + C * C * C * C = 0 := by
    exact_mod_cast hq
  obtain ⟨h1, h2, h3⟩ := int_zero _ A B C rfl hz
  subst h1; subst h2; subst h3
  have z0 : v 0 = 0 := by
    have : v 0 * (((v 0).den : ℚ) * (v 1).den * (v 2).den) = 0 := by
      first
      | (rw [← hA]; simp)
      | rw [← hA]
      | exact hA.symm.trans (by simp)
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hD
  have z1 : v 1 = 0 := by
    have : v 1 * (((v 0).den : ℚ) * (v 1).den * (v 2).den) = 0 := by
      first
      | (rw [← hB]; simp)
      | rw [← hB]
      | exact hB.symm.trans (by simp)
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hD
  have z2 : v 2 = 0 := by
    have : v 2 * (((v 0).den : ℚ) * (v 1).den * (v 2).den) = 0 := by
      first
      | (rw [← hC]; simp)
      | rw [← hC]
      | exact hC.symm.trans (by simp)
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hD
  funext i
  fin_cases i <;> first | exact z0 | exact z1 | exact z2 | simp [z0, z1, z2]

theorem d0 (v : Fin 3 → ℂ) : aeval v (pderiv 0 Fp) =
    4*(v 0)^3 + 6*(v 0)^2*(v 1) + 2*(v 0)*(v 1)^2 - 2*(v 0)*(v 2)^2 - (v 1)*(v 2)^2 := by
  first
  | (simp [Fp] <;> ring1)
  | (simp [Fp, Pi.single_apply] <;> ring1)
  | (simp [Fp, Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul] <;> ring1)

theorem d1 (v : Fin 3 → ℂ) : aeval v (pderiv 1 Fp) =
    2*(v 0)^3 + 2*(v 0)^2*(v 1) - (v 0)*(v 2)^2 - 4*(v 1)^3 - 2*(v 1)*(v 2)^2 := by
  first
  | (simp [Fp] <;> ring1)
  | (simp [Fp, Pi.single_apply] <;> ring1)
  | (simp [Fp, Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul] <;> ring1)

theorem d2 (v : Fin 3 → ℂ) : aeval v (pderiv 2 Fp) =
    -2*(v 0)^2*(v 2) - 2*(v 0)*(v 1)*(v 2) - 2*(v 1)^2*(v 2) + 4*(v 2)^3 := by
  first
  | (simp [Fp] <;> ring1)
  | (simp [Fp, Pi.single_apply] <;> ring1)
  | (simp [Fp, Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul] <;> ring1)

/-- The curve is smooth: the three partial derivatives have no common nonzero complex zero
(explicit Nullstellensatz certificates for `x^7`, `y^7`, `z^7`). -/
theorem Fp_smooth : OMA.S_mo_185349_c2.IsSmoothPlaneCurve Fp := by
  intro v hv _
  by_contra hcon
  push_neg at hcon
  have e0 := hcon 0
  have e1 := hcon 1
  have e2 := hcon 2
  rw [d0] at e0
  rw [d1] at e1
  rw [d2] at e2
  have hx : (v 0) ^ 7 = 0 := by
    linear_combination
      ((v 0)^4/4 - 3*(v 0)^3*(v 1)/8 + 23*(v 0)^2*(v 1)^2/120 - 611*(v 0)^2*(v 2)^2/3680 - 7*(v 0)*(v 1)^3/15 - 947*(v 0)*(v 1)*(v 2)^2/5520 + 29*(v 1)^4/60 + 1583*(v 1)^2*(v 2)^2/2760 + 229*(v 2)^4/1380) * e0 +
      (59*(v 0)^2*(v 1)^2/120 + 1071*(v 0)^2*(v 2)^2/1840 + 29*(v 0)*(v 1)^3/120 + 101*(v 0)*(v 1)*(v 2)^2/11040 - 11*(v 1)^2*(v 2)^2/138 - 19*(v 2)^4/115) * e1 +
      (7*(v 0)*(v 1)^2*(v 2)/48 + (v 0)*(v 2)^3/24 - 227*(v 1)^3*(v 2)/2760 - 227*(v 1)*(v 2)^3/5520) * e2
  have hy : (v 1) ^ 7 = 0 := by
    linear_combination
      (-(v 0)^2*(v 1)^2/30 + 119*(v 0)^2*(v 2)^2/1840 - (v 0)*(v 1)^3/60 + 119*(v 0)*(v 1)*(v 2)^2/3680 + 2*(v 1)^4/15 - 103*(v 1)^2*(v 2)^2/5520 - 17*(v 2)^4/230) * e0 +
      ((v 0)^2*(v 1)^2/15 - 119*(v 0)^2*(v 2)^2/920 + (v 0)*(v 1)^3/15 - 119*(v 0)*(v 1)*(v 2)^2/920 - (v 1)^4/4 + 11*(v 1)^2*(v 2)^2/2208 + 17*(v 2)^4/115) * e1 +
      (319*(v 1)^3*(v 2)/1840 + 51*(v 1)*(v 2)^3/920) * e2
  have hz : (v 2) ^ 7 = 0 := by
    linear_combination
      (-2*(v 0)^2*(v 1)*(v 2)/23 - (v 0)*(v 1)^2*(v 2)/23 + (v 0)*(v 2)^3/12 - 2*(v 1)^3*(v 2)/23 + 20*(v 1)*(v 2)^3/69) * e0 +
      (4*(v 0)^2*(v 1)*(v 2)/23 + 4*(v 0)*(v 1)^2*(v 2)/23 + 5*(v 1)^3*(v 2)/23 - 137*(v 1)*(v 2)^3/276) * e1 +
      ((v 0)^2*(v 2)^2/6 + (v 0)*(v 1)*(v 2)^2/6 - 10*(v 1)^4/23 - 7*(v 1)^2*(v 2)^2/138 + (v 2)^4/4) * e2
  have z0 : v 0 = 0 := by
    first
    | exact pow_eq_zero_iff (by norm_num) |>.mp hx
    | exact pow_eq_zero hx
    | exact pow_eq_zero_iff (n := 7) (by norm_num) |>.mp hx
  have z1 : v 1 = 0 := by
    first
    | exact pow_eq_zero_iff (by norm_num) |>.mp hy
    | exact pow_eq_zero hy
    | exact pow_eq_zero_iff (n := 7) (by norm_num) |>.mp hy
  have z2 : v 2 = 0 := by
    first
    | exact pow_eq_zero_iff (by norm_num) |>.mp hz
    | exact pow_eq_zero hz
    | exact pow_eq_zero_iff (n := 7) (by norm_num) |>.mp hz
  apply hv
  funext i
  fin_cases i <;> first | exact z0 | exact z1 | exact z2 | simp [z0, z1, z2]

/-- Infinitely many integer points on the conic `x^2 + x y - y^2 = 1`. -/
theorem conic_pts : ∀ N : ℕ, ∃ x y : ℤ, x * x + x * y - y * y = 1 ∧ (N : ℤ) ≤ x ∧ 1 ≤ y := by
  intro N
  induction N with
  | zero => exact ⟨1, 1, by norm_num, by norm_num, le_refl 1⟩
  | succ n ih =>
    obtain ⟨x, y, h1, h2, h3⟩ := ih
    have hn0 : (0 : ℤ) ≤ n := by positivity
    refine ⟨x + y, x + 2 * y, by linear_combination h1, ?_, by linarith⟩
    push_cast
    linarith

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_185349_c2.main) := by
  intro h
  obtain ⟨g, hg, c, hc, hb⟩ := h 4 Fp (le_refl 4) Fp_hom Fp_smooth Fp_norat
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hg (1 / c + 1))
  obtain ⟨x, y, hxy, hx, hy⟩ := conic_pts N
  have hb' := hb ![x, y, 1]
  have hev : eval (fun i => ((![x, y, 1] i : ℤ) : ℚ)) Fp = 1 := by
    rw [Fp_eval]
    have e0 : (![x, y, 1] : Fin 3 → ℤ) 0 = x := rfl
    have e1 : (![x, y, 1] : Fin 3 → ℤ) 1 = y := rfl
    have e2 : (![x, y, 1] : Fin 3 → ℤ) 2 = 1 := rfl
    simp only [e0, e1, e2]
    have hq : (x : ℚ) * x + x * y - y * y = 1 := by exact_mod_cast hxy
    push_cast
    linear_combination ((x : ℚ) * x + x * y + y * y) * hq
  rw [hev] at hb'
  have hH : N ≤ OMA.S_mo_185349_c2.H ![x, y, 1] := by
    have e0 : (![x, y, 1] : Fin 3 → ℤ) 0 = x := rfl
    have h0 : N ≤ x.natAbs := by
      have hle : x ≤ (x.natAbs : ℤ) := by
        first
        | exact Int.le_natAbs
        | omega
        | exact le_abs_self x |>.trans (by simp)
      have : (N : ℤ) ≤ (x.natAbs : ℤ) := le_trans hx hle
      exact_mod_cast this
    unfold OMA.S_mo_185349_c2.H
    rw [e0]
    exact le_trans h0 (le_max_left _ _)
  have hg' := hN _ hH
  have h1 : c * (1 / c + 1) ≤ c * g (OMA.S_mo_185349_c2.H ![x, y, 1]) :=
    mul_le_mul_of_nonneg_left hg' hc.le
  have hc0 : c ≠ 0 := hc.ne'
  have h2 : c * (1 / c + 1) = 1 + c := by
    first
    | rw [mul_add, mul_one_div_cancel hc0, mul_one]
    | (field_simp; done)
    | (field_simp; ring1)
  have hb'' : c * g (OMA.S_mo_185349_c2.H ![x, y, 1]) ≤ 1 := by
    first
    | (simpa using hb')
    | (norm_num at hb'; exact hb')
  linarith

end OMA.mo_185349_c2_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349_c2.main) :=
  OMA.mo_185349_c2_proof.disproof_aux
