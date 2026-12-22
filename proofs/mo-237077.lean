import OMAStatements.S_mo_237077
import Mathlib

namespace D261M237077

open OMA.S_mo_237077

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℝ

noncomputable def R1 (x y : ℝ) : ℝ := 1 / (x * x + y * y)
noncomputable def R2 (x y : ℝ) : ℝ := (-2 * (x * x) + 2 * (y * y)) / ((x * x + y * y) * (x * x + y * y))
noncomputable def R3 (x y : ℝ) : ℝ := -2 * (x * y) / ((x * x + y * y) * (x * x + y * y))
noncomputable def Pxy (x y : ℝ) : ℝ := x * y
noncomputable def Sq1 (x _y : ℝ) : ℝ := x * x
noncomputable def Sq2 (_x y : ℝ) : ℝ := y * y

theorem rowH (g : SL) (t : ℝ) : (g * expH t) 0 0 = g 0 0 * Real.exp t ∧
    (g * expH t) 0 1 = g 0 1 * Real.exp (-t) := by
  have e1 : (g * expH t) 0 0 =
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * (expH t : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := rfl
  have e2 : (g * expH t) 0 1 =
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * (expH t : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 := rfl
  have h00 : (expH t : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = Real.exp t := rfl
  have h01 : (expH t : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have h10 : (expH t : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
  have h11 : (expH t : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = Real.exp (-t) := rfl
  constructor
  · rw [e1, Matrix.mul_apply, Fin.sum_univ_two, h00, h10, mul_zero, add_zero]
    try rfl
  · rw [e2, Matrix.mul_apply, Fin.sum_univ_two, h01, h11, mul_zero, zero_add]
    try rfl

theorem rowE (g : SL) (t : ℝ) : (g * expE t) 0 0 = g 0 0 ∧
    (g * expE t) 0 1 = g 0 0 * t + g 0 1 := by
  have e1 : (g * expE t) 0 0 =
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * (expE t : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := rfl
  have e2 : (g * expE t) 0 1 =
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * (expE t : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 := rfl
  have h00 : (expE t : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
  have h01 : (expE t : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = t := rfl
  have h10 : (expE t : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
  have h11 : (expE t : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := rfl
  constructor
  · rw [e1, Matrix.mul_apply, Fin.sum_univ_two, h00, h10, mul_zero, add_zero, mul_one]
    try rfl
  · rw [e2, Matrix.mul_apply, Fin.sum_univ_two, h01, h11, mul_one]
    try rfl

theorem rowF (g : SL) (t : ℝ) : (g * expF t) 0 0 = g 0 0 + g 0 1 * t ∧
    (g * expF t) 0 1 = g 0 1 := by
  have e1 : (g * expF t) 0 0 =
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * (expF t : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := rfl
  have e2 : (g * expF t) 0 1 =
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * (expF t : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 := rfl
  have h00 : (expF t : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
  have h01 : (expF t : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have h10 : (expF t : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = t := rfl
  have h11 : (expF t : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := rfl
  constructor
  · rw [e1, Matrix.mul_apply, Fin.sum_univ_two, h00, h10, mul_one]
    try rfl
  · rw [e2, Matrix.mul_apply, Fin.sum_univ_two, h01, h11, mul_zero, zero_add, mul_one]
    try rfl

theorem row_ne (g : SL) : g 0 0 * g 0 0 + g 0 1 * g 0 1 ≠ 0 := by
  intro h
  have ha : g 0 0 = 0 := by nlinarith [mul_self_nonneg (g 0 0), mul_self_nonneg (g 0 1)]
  have hb : g 0 1 = 0 := by nlinarith [mul_self_nonneg (g 0 0), mul_self_nonneg (g 0 1)]
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact this
  rw [ha, hb] at hd
  simp at hd

theorem lieH_row (f : SL → ℝ) (R : ℝ → ℝ → ℝ) (hf : ∀ h, f h = R (h 0 0) (h 0 1)) (g : SL) :
    lie expH f g = deriv (fun t => R (g 0 0 * Real.exp t) (g 0 1 * Real.exp (-t))) 0 := by
  unfold lie
  congr 1
  funext t
  rw [hf, (rowH g t).1, (rowH g t).2]

theorem lieE_row (f : SL → ℝ) (R : ℝ → ℝ → ℝ) (hf : ∀ h, f h = R (h 0 0) (h 0 1)) (g : SL) :
    lie expE f g = deriv (fun t => R (g 0 0) (g 0 0 * t + g 0 1)) 0 := by
  unfold lie
  congr 1
  funext t
  rw [hf, (rowE g t).1, (rowE g t).2]

theorem lieF_row (f : SL → ℝ) (R : ℝ → ℝ → ℝ) (hf : ∀ h, f h = R (h 0 0) (h 0 1)) (g : SL) :
    lie expF f g = deriv (fun t => R (g 0 0 + g 0 1 * t) (g 0 1)) 0 := by
  unfold lie
  congr 1
  funext t
  rw [hf, (rowF g t).1, (rowF g t).2]

theorem cH (a b : ℝ) : HasDerivAt (fun t => a * Real.exp t) a 0 ∧
    HasDerivAt (fun t => b * Real.exp (-t)) (-b) 0 := by
  constructor
  · simpa using (Real.hasDerivAt_exp 0).const_mul a
  · simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_mul b

theorem cE (a b : ℝ) : HasDerivAt (fun _ : ℝ => a) 0 0 ∧
    HasDerivAt (fun t => a * t + b) a 0 := by
  constructor
  · exact hasDerivAt_const 0 a
  · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).add_const b

theorem cF (a b : ℝ) : HasDerivAt (fun t => a + b * t) b 0 ∧
    HasDerivAt (fun _ : ℝ => b) 0 0 := by
  constructor
  · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a
  · exact hasDerivAt_const 0 b

noncomputable def f1 : SL → ℝ := fun h => R1 (h 0 0) (h 0 1)

theorem LH1 : lie expH f1 = fun h => R2 (h 0 0) (h 0 1) := by
  funext g
  have h0 := row_ne g
  rw [lieH_row f1 R1 (fun _ => rfl)]
  obtain ⟨hx, hy⟩ := cH (g 0 0) (g 0 1)
  have hq := (hx.mul hx).add (hy.mul hy)
  have key : HasDerivAt (fun t => R1 (g 0 0 * Real.exp t) (g 0 1 * Real.exp (-t))) _ 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hq
      (by simp only [Real.exp_zero, neg_zero, mul_one]; exact h0)
  rw [key.deriv]
  unfold R2
  simp only [Real.exp_zero, neg_zero, mul_one]
  rw [div_eq_div_iff (pow_ne_zero 2 h0) (mul_ne_zero h0 h0)]
  ring

theorem LE1 : lie expE f1 = fun h => R3 (h 0 0) (h 0 1) := by
  funext g
  have h0 := row_ne g
  rw [lieE_row f1 R1 (fun _ => rfl)]
  obtain ⟨hx, hy⟩ := cE (g 0 0) (g 0 1)
  have hq := (hx.mul hx).add (hy.mul hy)
  have key : HasDerivAt (fun t => R1 (g 0 0) (g 0 0 * t + g 0 1)) _ 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hq
      (by simp only [mul_zero, zero_add]; exact h0)
  rw [key.deriv]
  unfold R3
  simp only [mul_zero, zero_add]
  rw [div_eq_div_iff (pow_ne_zero 2 h0) (mul_ne_zero h0 h0)]
  ring

theorem LF1 : lie expF f1 = fun h => R3 (h 0 0) (h 0 1) := by
  funext g
  have h0 := row_ne g
  rw [lieF_row f1 R1 (fun _ => rfl)]
  obtain ⟨hx, hy⟩ := cF (g 0 0) (g 0 1)
  have hq := (hx.mul hx).add (hy.mul hy)
  have key : HasDerivAt (fun t => R1 (g 0 0 + g 0 1 * t) (g 0 1)) _ 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hq
      (by simp only [mul_zero, add_zero]; exact h0)
  rw [key.deriv]
  unfold R3
  simp only [mul_zero, add_zero]
  rw [div_eq_div_iff (pow_ne_zero 2 h0) (mul_ne_zero h0 h0)]
  ring

theorem VH (g : SL) : lie expH (fun h => R2 (h 0 0) (h 0 1)) g =
    4 * (g 0 0 * g 0 0 - 2 * g 0 0 * g 0 1 - g 0 1 * g 0 1) *
      (g 0 0 * g 0 0 + 2 * g 0 0 * g 0 1 - g 0 1 * g 0 1) /
      (g 0 0 * g 0 0 + g 0 1 * g 0 1) ^ 3 := by
  have h0 := row_ne g
  rw [lieH_row (fun h => R2 (h 0 0) (h 0 1)) R2 (fun _ => rfl)]
  obtain ⟨hx, hy⟩ := cH (g 0 0) (g 0 1)
  have hq := (hx.mul hx).add (hy.mul hy)
  have hn := ((hasDerivAt_const (0 : ℝ) (-2 : ℝ)).mul (hx.mul hx)).add
    ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).mul (hy.mul hy))
  have key : HasDerivAt (fun t => R2 (g 0 0 * Real.exp t) (g 0 1 * Real.exp (-t))) _ 0 :=
    hn.div (hq.mul hq)
      (by simp only [Real.exp_zero, neg_zero, mul_one]; exact mul_ne_zero h0 h0)
  rw [key.deriv]
  try beta_reduce
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Real.exp_zero, neg_zero, mul_one, mul_zero, zero_mul, zero_add, add_zero]
  first
    | (rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h0 h0)) (pow_ne_zero 3 h0)]; ring1)
    | (field_simp; ring1)
    | (rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h0 h0)) (pow_ne_zero 3 h0)]; ring_nf)

theorem VE (g : SL) : lie expE (fun h => R3 (h 0 0) (h 0 1)) g =
    -2 * (g 0 0 * g 0 0) * (g 0 0 * g 0 0 - 3 * (g 0 1 * g 0 1)) /
      (g 0 0 * g 0 0 + g 0 1 * g 0 1) ^ 3 := by
  have h0 := row_ne g
  rw [lieE_row (fun h => R3 (h 0 0) (h 0 1)) R3 (fun _ => rfl)]
  obtain ⟨hx, hy⟩ := cE (g 0 0) (g 0 1)
  have hq := (hx.mul hx).add (hy.mul hy)
  have hn := (hasDerivAt_const (0 : ℝ) (-2 : ℝ)).mul (hx.mul hy)
  have key : HasDerivAt (fun t => R3 (g 0 0) (g 0 0 * t + g 0 1)) _ 0 :=
    hn.div (hq.mul hq)
      (by simp only [mul_zero, zero_add]; exact mul_ne_zero h0 h0)
  rw [key.deriv]
  try beta_reduce
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Real.exp_zero, neg_zero, mul_one, mul_zero, zero_mul, zero_add, add_zero]
  first
    | (rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h0 h0)) (pow_ne_zero 3 h0)]; ring1)
    | (field_simp; ring1)
    | (rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h0 h0)) (pow_ne_zero 3 h0)]; ring_nf)

theorem VF (g : SL) : lie expF (fun h => R3 (h 0 0) (h 0 1)) g =
    2 * (g 0 1 * g 0 1) * (3 * (g 0 0 * g 0 0) - g 0 1 * g 0 1) /
      (g 0 0 * g 0 0 + g 0 1 * g 0 1) ^ 3 := by
  have h0 := row_ne g
  rw [lieF_row (fun h => R3 (h 0 0) (h 0 1)) R3 (fun _ => rfl)]
  obtain ⟨hx, hy⟩ := cF (g 0 0) (g 0 1)
  have hq := (hx.mul hx).add (hy.mul hy)
  have hn := (hasDerivAt_const (0 : ℝ) (-2 : ℝ)).mul (hx.mul hy)
  have key : HasDerivAt (fun t => R3 (g 0 0 + g 0 1 * t) (g 0 1)) _ 0 :=
    hn.div (hq.mul hq)
      (by simp only [mul_zero, add_zero]; exact mul_ne_zero h0 h0)
  rw [key.deriv]
  try beta_reduce
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Real.exp_zero, neg_zero, mul_one, mul_zero, zero_mul, zero_add, add_zero]
  first
    | (rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h0 h0)) (pow_ne_zero 3 h0)]; ring1)
    | (field_simp; ring1)
    | (rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h0 h0)) (pow_ne_zero 3 h0)]; ring_nf)

theorem cas1 (g : SL) : casimir f1 g = 0 := by
  have h0 := row_ne g
  unfold casimir
  rw [LH1, LE1, LF1, VH, VE, VF]
  first
    | (rw [← mul_div_assoc, ← add_div, ← add_div, div_eq_zero_iff]; left; ring1)
    | (field_simp; ring1)

theorem one00 : (1 : SL) 0 0 = 1 := by first | rfl | simp
theorem one01 : (1 : SL) 0 1 = 0 := by first | rfl | simp

theorem lap1 : laplacian f1 1 ≠ 0 := by
  unfold laplacian
  rw [LH1, LE1, LF1]
  have a1 := VH 1
  have a2 := VE 1
  have a3 := VF 1
  rw [one00, one01] at a1 a2 a3
  norm_num at a1 a2 a3
  rw [a1, a2, a3]
  norm_num

noncomputable def f2 : SL → ℝ := fun h => Pxy (h 0 0) (h 0 1)

theorem LH2 : lie expH f2 = fun _ => 0 := by
  funext g
  rw [lieH_row f2 Pxy (fun _ => rfl)]
  have e : (fun t => Pxy (g 0 0 * Real.exp t) (g 0 1 * Real.exp (-t))) =
      fun _ => g 0 0 * g 0 1 := by
    funext t
    unfold Pxy
    rw [mul_mul_mul_comm, ← Real.exp_add]
    simp
  rw [e]
  simp

theorem LE2 : lie expE f2 = fun h => Sq1 (h 0 0) (h 0 1) := by
  funext g
  rw [lieE_row f2 Pxy (fun _ => rfl)]
  obtain ⟨hx, hy⟩ := cE (g 0 0) (g 0 1)
  have key : HasDerivAt (fun t => Pxy (g 0 0) (g 0 0 * t + g 0 1)) _ 0 := hx.mul hy
  rw [key.deriv]
  unfold Sq1
  ring

theorem LF2 : lie expF f2 = fun h => Sq2 (h 0 0) (h 0 1) := by
  funext g
  rw [lieF_row f2 Pxy (fun _ => rfl)]
  obtain ⟨hx, hy⟩ := cF (g 0 0) (g 0 1)
  have key : HasDerivAt (fun t => Pxy (g 0 0 + g 0 1 * t) (g 0 1)) _ 0 := hx.mul hy
  rw [key.deriv]
  unfold Sq2
  ring

theorem lie_zero (c : ℝ → SL) (g : SL) : lie c (fun _ => 0) g = 0 := by
  unfold lie
  simp

theorem EE2 (g : SL) : lie expE (fun h => Sq1 (h 0 0) (h 0 1)) g = 0 := by
  rw [lieE_row (fun h => Sq1 (h 0 0) (h 0 1)) Sq1 (fun _ => rfl)]
  unfold Sq1
  simp

theorem FF2 (g : SL) : lie expF (fun h => Sq2 (h 0 0) (h 0 1)) g = 0 := by
  rw [lieF_row (fun h => Sq2 (h 0 0) (h 0 1)) Sq2 (fun _ => rfl)]
  unfold Sq2
  simp

theorem EF2 (g : SL) : lie expE (fun h => Sq2 (h 0 0) (h 0 1)) g = 2 * (g 0 0 * g 0 1) := by
  rw [lieE_row (fun h => Sq2 (h 0 0) (h 0 1)) Sq2 (fun _ => rfl)]
  obtain ⟨_, hy⟩ := cE (g 0 0) (g 0 1)
  have key : HasDerivAt (fun t => Sq2 (g 0 0) (g 0 0 * t + g 0 1)) _ 0 := hy.mul hy
  rw [key.deriv]
  ring

theorem FE2 (g : SL) : lie expF (fun h => Sq1 (h 0 0) (h 0 1)) g = 2 * (g 0 0 * g 0 1) := by
  rw [lieF_row (fun h => Sq1 (h 0 0) (h 0 1)) Sq1 (fun _ => rfl)]
  obtain ⟨hx, _⟩ := cF (g 0 0) (g 0 1)
  have key : HasDerivAt (fun t => Sq1 (g 0 0 + g 0 1 * t) (g 0 1)) _ 0 := hx.mul hx
  rw [key.deriv]
  ring

theorem lap2 (g : SL) : laplacian f2 g = 0 := by
  unfold laplacian
  rw [LH2, LE2, LF2, lie_zero, EE2, FF2]
  ring

theorem cas2 (g : SL) : casimir f2 g = 4 * (g 0 0 * g 0 1) := by
  unfold casimir
  rw [LH2, LE2, LF2, lie_zero, EF2, FE2]
  ring

theorem e00 : (expE 1) 0 0 = 1 := by first | rfl | simp [expE]
theorem e01 : (expE 1) 0 1 = 1 := by first | rfl | simp [expE]

theorem cas2ne : casimir f2 (expE 1) ≠ 0 := by
  rw [cas2, e00, e01]
  norm_num

end D261M237077

open D261M237077 in
theorem OMA.solution : type_of% @OMA.S_mo_237077.main := by
  refine ⟨⟨fun m => R1 (m 0 0) (m 0 1), ?_, fun g => cas1 g, ⟨1, lap1⟩⟩,
    ⟨fun m => Pxy (m 0 0) (m 0 1), ?_, fun g => lap2 g, ⟨OMA.S_mo_237077.expE 1, cas2ne⟩⟩⟩
  · unfold R1
    refine ContDiffOn.div contDiffOn_const ?_ ?_
    · first
        | fun_prop
        | exact (((contDiff_apply_apply ℝ ℝ (0 : Fin 2) (0 : Fin 2)).mul
            (contDiff_apply_apply ℝ ℝ (0 : Fin 2) (0 : Fin 2))).add
            ((contDiff_apply_apply ℝ ℝ (0 : Fin 2) (1 : Fin 2)).mul
            (contDiff_apply_apply ℝ ℝ (0 : Fin 2) (1 : Fin 2)))).contDiffOn
    · intro m hm
      have hm' : m 0 0 ^ 2 + m 0 1 ^ 2 ≠ 0 := hm
      simpa [sq] using hm'
  · unfold Pxy
    first
      | fun_prop
      | exact (contDiff_apply_apply ℝ ℝ (0 : Fin 2) (0 : Fin 2)).mul
          (contDiff_apply_apply ℝ ℝ (0 : Fin 2) (1 : Fin 2))
