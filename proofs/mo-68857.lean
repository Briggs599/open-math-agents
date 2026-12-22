import OMAStatements.S_mo_68857
import Mathlib

namespace OMA.mo_68857_proof

open scoped LinearAlgebra.Projectivization
open MvPolynomial Metric Set OMA.S_mo_68857

/-! ### Points of the projective plane -/

theorem fin3 {P : Fin (2 + 1) → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨k + 3, h⟩ => absurd h (by omega)

theorem fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨k + 2, h⟩ => absurd h (by omega)

theorem fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨k + 4, h⟩ => absurd h (by omega)

theorem mk_congr {v w : Fin (2 + 1) → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) (h : v = w) :
    (Projectivization.mk ℂ v hv : PSp 2) = Projectivization.mk ℂ w hw := by
  subst h
  rfl

theorem rep_mk {v : Fin (2 + 1) → ℂ} (hv : v ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ i, (Projectivization.mk ℂ v hv : PSp 2).rep i = a * v i := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  exact ⟨(a : ℂ), a.ne_zero, fun i => (congrFun ha i).symm⟩

theorem mk_eq {v w : Fin (2 + 1) → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) (a : ℂ)
    (h : ∀ i, a * w i = v i) :
    (Projectivization.mk ℂ v hv : PSp 2) = Projectivization.mk ℂ w hw :=
  (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).2 ⟨a, funext fun i => h i⟩

theorem mk_eq_rep {v : Fin (2 + 1) → ℂ} (hv : v ≠ 0) (p : PSp 2) (a : ℂ)
    (h : ∀ i, a * p.rep i = v i) : (Projectivization.mk ℂ v hv : PSp 2) = p :=
  (mk_eq hv p.rep_nonzero a h).trans p.mk_rep

theorem eq_of_rep (p q : PSp 2) (a : ℂ) (h : ∀ i, a * q.rep i = p.rep i) : p = q :=
  p.mk_rep.symm.trans (mk_eq_rep p.rep_nonzero q a h)

/-! ### Ratios of coordinates are continuous -/

theorem isQuot : Topology.IsQuotientMap
    (Projectivization.mk' ℂ : {v : Fin (2 + 1) → ℂ // v ≠ 0} → PSp 2) :=
  ⟨⟨rfl⟩, fun p => ⟨⟨p.rep, p.rep_nonzero⟩, p.mk_rep⟩⟩

noncomputable def rt (i j : Fin (2 + 1)) (p : PSp 2) : ℂ := p.rep i / p.rep j

theorem continuousOn_rt (i j : Fin (2 + 1)) :
    ContinuousOn (rt i j) {p : PSp 2 | p.rep j ≠ 0} := by
  have hpre : (Projectivization.mk' ℂ : {v : Fin (2 + 1) → ℂ // v ≠ 0} → PSp 2) ⁻¹'
      {p : PSp 2 | p.rep j ≠ 0} = {v | v.1 j ≠ 0} := by
    ext v
    obtain ⟨a, ha, h⟩ := rep_mk v.2
    show (Projectivization.mk ℂ v.1 v.2 : PSp 2).rep j ≠ 0 ↔ v.1 j ≠ 0
    rw [h j]
    exact ⟨fun h1 h2 => h1 (by rw [h2, mul_zero]), fun h1 => mul_ne_zero ha h1⟩
  have hc : ∀ k : Fin (2 + 1),
      Continuous fun v : {v : Fin (2 + 1) → ℂ // v ≠ 0} => v.1 k :=
    fun k => (continuous_apply k).comp continuous_subtype_val
  have hopen : IsOpen {p : PSp 2 | p.rep j ≠ 0} := by
    rw [← isQuot.isOpen_preimage, hpre]
    exact isOpen_ne_fun (hc j) continuous_const
  rw [isQuot.continuousOn_isOpen_iff hopen, hpre]
  have hdiv : ContinuousOn (fun v : {v : Fin (2 + 1) → ℂ // v ≠ 0} => v.1 i / v.1 j)
      {v | v.1 j ≠ 0} :=
    (hc i).continuousOn.div (hc j).continuousOn (fun v hv => hv)
  refine hdiv.congr fun v hv => ?_
  obtain ⟨a, ha, h⟩ := rep_mk v.2
  show (Projectivization.mk ℂ v.1 v.2 : PSp 2).rep i /
    (Projectivization.mk ℂ v.1 v.2 : PSp 2).rep j = v.1 i / v.1 j
  rw [h i, h j]
  exact mul_div_mul_left _ _ ha

/-! ### Cells -/

/-- The vector `c + t e_j`. -/
noncomputable def w (c : Fin (2 + 1) → ℂ) (j : Fin (2 + 1)) (t : ℝ) : Fin (2 + 1) → ℂ :=
  fun i => c i + if i = j then (t : ℂ) else 0

theorem w_piv {c : Fin (2 + 1) → ℂ} {j : Fin (2 + 1)} (h : c j = 0) (t : ℝ) :
    w c j t j = (t : ℂ) := by
  unfold w
  rw [if_pos rfl, h, zero_add]

theorem w_ne {c : Fin (2 + 1) → ℂ} {i j : Fin (2 + 1)} (h : i ≠ j) (t : ℝ) :
    w c j t i = c i := by
  unfold w
  rw [if_neg h, add_zero]

theorem mul_w_piv {a : ℂ} {c : Fin (2 + 1) → ℂ} {j : Fin (2 + 1)} {t : ℝ} (h : c j = 0) :
    a * w c j t j = a * (t : ℂ) := by
  rw [w_piv h]

theorem mul_w_ne {a : ℂ} {c : Fin (2 + 1) → ℂ} {i j : Fin (2 + 1)} {t : ℝ} (h : i ≠ j) :
    a * w c j t i = a * c i := by
  rw [w_ne h]

theorem mul_w_zero {a : ℂ} {c : Fin (2 + 1) → ℂ} {i j : Fin (2 + 1)} {t : ℝ} (h : i ≠ j)
    (hc : c i = 0) : a * w c j t i = 0 := by
  rw [w_ne h, hc, mul_zero]

theorem n01 : (0 : Fin (2 + 1)) ≠ 1 := by decide

theorem n02 : (0 : Fin (2 + 1)) ≠ 2 := by decide

theorem n10 : (1 : Fin (2 + 1)) ≠ 0 := by decide

theorem n12 : (1 : Fin (2 + 1)) ≠ 2 := by decide

theorem n20 : (2 : Fin (2 + 1)) ≠ 0 := by decide

theorem n21 : (2 : Fin (2 + 1)) ≠ 1 := by decide

theorem mul_ofReal_one (a : ℂ) : a * ((1 : ℝ) : ℂ) = a := by
  rw [Complex.ofReal_one, mul_one]

theorem sc {x : ℝ} (h : 1 - x ≠ 0) : (1 + (1 - x)⁻¹ * x)⁻¹ * (1 - x)⁻¹ = 1 := by
  have h1 := inv_mul_cancel₀ h
  have e : 1 + (1 - x)⁻¹ * x = (1 - x)⁻¹ := by linear_combination (-1) * h1
  rw [e]
  exact inv_mul_cancel₀ (inv_ne_zero h)

/-- The data of an affine cell of real dimension `n` in the projective plane. -/
structure CellData (n : ℕ) where
  c : (Fin n → ℝ) → Fin (2 + 1) → ℂ
  j : Fin (2 + 1)
  r : PSp 2 → Fin n → ℝ
  S : Set (PSp 2)
  hsm : ∀ (t : ℝ) (v : Fin n → ℝ) (i : Fin (2 + 1)), c (t • v) i = (t : ℂ) * c v i
  hcont : ∀ i, Continuous fun v => c v i
  hinj : ∀ v, (∀ i, c v i = 0) → v = 0
  hpiv : ∀ v, c v j = 0
  hr : ∀ (p : PSp 2) (a : ℂ) (v : Fin n → ℝ) (t : ℝ), a ≠ 0 → t ≠ 0 →
    (∀ i, p.rep i = a * w (c v) j t i) → r p = t⁻¹ • v
  hrc : ContinuousOn r S
  hS1 : ∀ (p : PSp 2) (a : ℂ) (v : Fin n → ℝ) (t : ℝ), a ≠ 0 → t ≠ 0 →
    (∀ i, p.rep i = a * w (c v) j t i) → p ∈ S
  hS2 : ∀ p ∈ S, ∃ a : ℂ, a ≠ 0 ∧ ∀ i, p.rep i = a * w (c (r p)) j 1 i

section
variable {n : ℕ} (D : CellData n)

theorem w_nonzero (v : Fin n → ℝ) : w (D.c v) D.j (1 - ‖v‖) ≠ 0 := by
  intro h
  have h1 := congrFun h D.j
  rw [w_piv (D.hpiv v)] at h1
  have h2 : (1 - ‖v‖ : ℝ) = 0 := Complex.ofReal_eq_zero.1 h1
  have h3 : v = 0 := by
    refine D.hinj v fun i => ?_
    by_cases hi : i = D.j
    · rw [hi]
      exact D.hpiv v
    · have h4 := congrFun h i
      rw [w_ne hi] at h4
      exact h4
  rw [h3, norm_zero, sub_zero] at h2
  exact one_ne_zero h2

theorem norm_scaled (r : Fin n → ℝ) :
    ‖(1 + ‖r‖)⁻¹ • r‖ = (1 + ‖r‖)⁻¹ * ‖r‖ := by
  have h : 0 ≤ (1 + ‖r‖)⁻¹ := by positivity
  rw [norm_smul, Real.norm_of_nonneg h]

theorem one_sub_scaled (r : Fin n → ℝ) :
    1 - ‖(1 + ‖r‖)⁻¹ • r‖ = (1 + ‖r‖)⁻¹ := by
  rw [norm_scaled]
  have h : (1 + ‖r‖) ≠ 0 := by positivity
  have h1 := inv_mul_cancel₀ h
  linear_combination (-1) * h1

theorem ball_sub_ne {v : Fin n → ℝ} (hv : v ∈ ball (0 : Fin n → ℝ) 1) : 1 - ‖v‖ ≠ 0 := by
  have h := mem_ball_zero_iff.1 hv
  intro h2
  linarith

/-- The characteristic map of a cell. -/
noncomputable def CellData.pe : PartialEquiv (Fin n → ℝ) (PSp 2) where
  toFun v := Projectivization.mk ℂ (w (D.c v) D.j (1 - ‖v‖)) (w_nonzero D v)
  invFun p := (1 + ‖D.r p‖)⁻¹ • D.r p
  source := ball 0 1
  target := D.S
  map_source' v hv := by
    obtain ⟨a, ha, h⟩ := rep_mk (w_nonzero D v)
    exact D.hS1 _ a v _ ha (ball_sub_ne hv) h
  map_target' p hp := by
    refine mem_ball_zero_iff.2 ?_
    show ‖(1 + ‖D.r p‖)⁻¹ • D.r p‖ < 1
    have h1 := one_sub_scaled (D.r p)
    have h2 : 0 < (1 + ‖D.r p‖)⁻¹ := by positivity
    linarith
  left_inv' v hv := by
    obtain ⟨a, ha, h⟩ := rep_mk (w_nonzero D v)
    have hne := ball_sub_ne hv
    have hpos : 0 ≤ (1 - ‖v‖)⁻¹ := by
      have := mem_ball_zero_iff.1 hv
      exact inv_nonneg.2 (by linarith)
    have hr := D.hr _ a v _ ha hne h
    show (1 + ‖D.r (Projectivization.mk ℂ (w (D.c v) D.j (1 - ‖v‖)) (w_nonzero D v))‖)⁻¹ •
      D.r (Projectivization.mk ℂ (w (D.c v) D.j (1 - ‖v‖)) (w_nonzero D v)) = v
    rw [hr, norm_smul, Real.norm_of_nonneg hpos, smul_smul, sc hne, one_smul]
  right_inv' p hp := by
    obtain ⟨a, ha, h⟩ := D.hS2 p hp
    show Projectivization.mk ℂ (w (D.c ((1 + ‖D.r p‖)⁻¹ • D.r p)) D.j
      (1 - ‖(1 + ‖D.r p‖)⁻¹ • D.r p‖)) (w_nonzero D _) = p
    refine mk_eq_rep _ p (((1 + ‖D.r p‖)⁻¹ : ℝ) * a⁻¹) fun i => ?_
    rw [one_sub_scaled, h i]
    by_cases hi : i = D.j
    · rw [hi, w_piv (D.hpiv _), w_piv (D.hpiv _), Complex.ofReal_one, mul_one, mul_assoc,
        inv_mul_cancel₀ ha, mul_one]
    · rw [w_ne hi, w_ne hi, D.hsm]
      rw [mul_assoc, ← mul_assoc a⁻¹, inv_mul_cancel₀ ha, one_mul]

theorem pe_rep (v : Fin n → ℝ) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ i, (D.pe v).rep i = a * w (D.c v) D.j (1 - ‖v‖) i :=
  rep_mk (w_nonzero D v)

theorem pe_image : D.pe '' ball 0 1 = D.S := D.pe.image_source_eq_target

theorem pe_continuousOn : ContinuousOn D.pe (closedBall 0 1) := by
  have h1 : Continuous fun v : Fin n → ℝ => w (D.c v) D.j (1 - ‖v‖) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = D.j
    · subst hi
      have h0 : Continuous fun v : Fin n → ℝ => (((1 - ‖v‖ : ℝ)) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_const.sub continuous_norm)
      exact h0.congr fun v => (w_piv (D.hpiv v) _).symm
    · exact (D.hcont i).congr fun v => (w_ne hi _).symm
  have h2 : Continuous fun v : Fin n → ℝ =>
      (⟨w (D.c v) D.j (1 - ‖v‖), w_nonzero D v⟩ : {u : Fin (2 + 1) → ℂ // u ≠ 0}) :=
    h1.subtype_mk _
  have h3 : Continuous D.pe := isQuot.continuous.comp h2
  exact h3.continuousOn

theorem pe_continuousOn_symm : ContinuousOn D.pe.symm D.pe.target := by
  have h1 : ContinuousOn (fun p => (1 + ‖D.r p‖)⁻¹ • D.r p) D.S := by
    refine ContinuousOn.smul (ContinuousOn.inv₀ (continuousOn_const.add D.hrc.norm) ?_) D.hrc
    intro p _
    exact (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne'
  exact h1

theorem pe_sphere {v : Fin n → ℝ} (hv : v ∈ sphere (0 : Fin n → ℝ) 1) :
    (D.pe v).rep D.j = 0 := by
  obtain ⟨a, ha, h⟩ := pe_rep D v
  rw [h, w_piv (D.hpiv v), mem_sphere_zero_iff_norm.1 hv, sub_self, Complex.ofReal_zero, mul_zero]

end

theorem cz_cont {n : ℕ} (a b : Fin n) :
    Continuous fun v : Fin n → ℝ => ((v a : ℝ) : ℂ) + ((v b : ℝ) : ℂ) * Complex.I :=
  (Complex.continuous_ofReal.comp (continuous_apply a)).add
    ((Complex.continuous_ofReal.comp (continuous_apply b)).mul continuous_const)

theorem cz_re (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp

theorem cz_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

theorem cz_zero {x y : ℝ} (h : (x : ℂ) + (y : ℂ) * Complex.I = 0) : x = 0 ∧ y = 0 := by
  constructor
  · rw [← cz_re x y, h, Complex.zero_re]
  · rw [← cz_im x y, h, Complex.zero_im]

theorem cz_smul (t x y : ℝ) : (((t * x : ℝ)) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I =
    (t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) := by
  push_cast
  ring

theorem cz_ratio {a : ℂ} {t : ℝ} (x y : ℝ) (ha : a ≠ 0) (ht : t ≠ 0) :
    (a * ((x : ℂ) + (y : ℂ) * Complex.I)) / (a * (t : ℂ)) =
      ((t⁻¹ * x : ℝ) : ℂ) + ((t⁻¹ * y : ℝ) : ℂ) * Complex.I := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  rw [mul_div_mul_left _ _ ha, cz_smul, Complex.ofReal_inv, div_eq_inv_mul]

theorem coord_ratio (p : PSp 2) (i j : Fin (2 + 1)) (h : p.rep j ≠ 0) :
    p.rep i = p.rep j * (((rt i j p).re : ℂ) + ((rt i j p).im : ℂ) * Complex.I) := by
  rw [Complex.re_add_im]
  unfold rt
  field_simp

/-- The point cell. -/
noncomputable def D0 : CellData 0 where
  c _ _ := 0
  j := 2
  r _ := 0
  S := {p | p.rep 0 = 0 ∧ p.rep 1 = 0}
  hsm _ _ _ := Eq.symm (mul_zero _)
  hcont _ := continuous_const
  hinj _ _ := Subsingleton.elim _ _
  hpiv _ := rfl
  hr _ _ _ _ _ _ _ := Subsingleton.elim _ _
  hrc := continuousOn_const
  hS1 p a v t _ _ h :=
    ⟨(h 0).trans (mul_w_zero n02 rfl),
      (h 1).trans (mul_w_zero n12 rfl)⟩
  hS2 p hp := by
    have h0 : p.rep 0 = 0 := hp.1
    have h1 : p.rep 1 = 0 := hp.2
    refine ⟨p.rep 2, fun h2 => p.rep_nonzero (funext (fin3 h0 h1 h2)), fin3 ?_ ?_ ?_⟩
    · exact h0.trans (Eq.symm (mul_w_zero n02 rfl))
    · exact h1.trans (Eq.symm (mul_w_zero n12 rfl))
    · exact Eq.symm (Eq.trans (mul_w_piv rfl) (mul_ofReal_one _))

/-- The cell of real dimension two. -/
noncomputable def D1 : CellData 2 where
  c v := ![0, 0, ((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I]
  j := 1
  r p := ![(rt 2 1 p).re, (rt 2 1 p).im]
  S := {p | p.rep 0 = 0 ∧ p.rep 1 ≠ 0}
  hsm t v := fin3 (Eq.symm (mul_zero _)) (Eq.symm (mul_zero _)) (cz_smul t (v 0) (v 1))
  hcont := by
    refine fin3 ?_ ?_ ?_
    · show Continuous fun _ : Fin 2 → ℝ => (0 : ℂ)
      exact continuous_const
    · show Continuous fun _ : Fin 2 → ℝ => (0 : ℂ)
      exact continuous_const
    · exact cz_cont 0 1
  hinj v h := by
    have h2 : ((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I = 0 := h 2
    exact funext (fin2 (cz_zero h2).1 (cz_zero h2).2)
  hpiv _ := rfl
  hr p a v t ha ht h := by
    have e1 : p.rep 1 = a * (t : ℂ) := (h 1).trans (mul_w_piv rfl)
    have e2 : p.rep 2 = a * (((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I) :=
      (h 2).trans (mul_w_ne n21)
    have e : rt 2 1 p = ((t⁻¹ * v 0 : ℝ) : ℂ) + ((t⁻¹ * v 1 : ℝ) : ℂ) * Complex.I := by
      unfold rt
      rw [e2, e1]
      exact cz_ratio _ _ ha ht
    refine funext (fin2 ?_ ?_)
    · show (rt 2 1 p).re = t⁻¹ * v 0
      rw [e, cz_re]
    · show (rt 2 1 p).im = t⁻¹ * v 1
      rw [e, cz_im]
  hrc := by
    have h : ContinuousOn (rt 2 1) {p : PSp 2 | p.rep 0 = 0 ∧ p.rep 1 ≠ 0} :=
      (continuousOn_rt 2 1).mono fun p hp => hp.2
    exact continuousOn_pi.2 (fin2 (Complex.continuous_re.comp_continuousOn h)
      (Complex.continuous_im.comp_continuousOn h))
  hS1 p a v t ha ht h := by
    have e0 : p.rep 0 = 0 := (h 0).trans (mul_w_zero n01 rfl)
    have e1 : p.rep 1 = a * (t : ℂ) := (h 1).trans (mul_w_piv rfl)
    refine ⟨e0, ?_⟩
    rw [e1]
    exact mul_ne_zero ha (Complex.ofReal_ne_zero.2 ht)
  hS2 p hp := by
    have h0 : p.rep 0 = 0 := hp.1
    have h1 : p.rep 1 ≠ 0 := hp.2
    refine ⟨p.rep 1, h1, fin3 ?_ ?_ ?_⟩
    · exact h0.trans (Eq.symm (mul_w_zero n01 rfl))
    · exact Eq.symm (Eq.trans (mul_w_piv rfl) (mul_ofReal_one _))
    · refine (coord_ratio p 2 1 h1).trans ?_
      rw [mul_w_ne n21]
      rfl

/-- The cell of real dimension four. -/
noncomputable def D2 : CellData 4 where
  c v := ![0, ((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I,
    ((v 2 : ℝ) : ℂ) + ((v 3 : ℝ) : ℂ) * Complex.I]
  j := 0
  r p := ![(rt 1 0 p).re, (rt 1 0 p).im, (rt 2 0 p).re, (rt 2 0 p).im]
  S := {p | p.rep 0 ≠ 0}
  hsm t v := fin3 (Eq.symm (mul_zero _)) (cz_smul t (v 0) (v 1)) (cz_smul t (v 2) (v 3))
  hcont := by
    refine fin3 ?_ ?_ ?_
    · show Continuous fun _ : Fin 4 → ℝ => (0 : ℂ)
      exact continuous_const
    · exact cz_cont 0 1
    · exact cz_cont 2 3
  hinj v h := by
    have h1 : ((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I = 0 := h 1
    have h2 : ((v 2 : ℝ) : ℂ) + ((v 3 : ℝ) : ℂ) * Complex.I = 0 := h 2
    exact funext (fin4 (cz_zero h1).1 (cz_zero h1).2 (cz_zero h2).1 (cz_zero h2).2)
  hpiv _ := rfl
  hr p a v t ha ht h := by
    have e0 : p.rep 0 = a * (t : ℂ) := (h 0).trans (mul_w_piv rfl)
    have e1 : p.rep 1 = a * (((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I) :=
      (h 1).trans (mul_w_ne n10)
    have e2 : p.rep 2 = a * (((v 2 : ℝ) : ℂ) + ((v 3 : ℝ) : ℂ) * Complex.I) :=
      (h 2).trans (mul_w_ne n20)
    have f1 : rt 1 0 p = ((t⁻¹ * v 0 : ℝ) : ℂ) + ((t⁻¹ * v 1 : ℝ) : ℂ) * Complex.I := by
      unfold rt
      rw [e1, e0]
      exact cz_ratio _ _ ha ht
    have f2 : rt 2 0 p = ((t⁻¹ * v 2 : ℝ) : ℂ) + ((t⁻¹ * v 3 : ℝ) : ℂ) * Complex.I := by
      unfold rt
      rw [e2, e0]
      exact cz_ratio _ _ ha ht
    refine funext (fin4 ?_ ?_ ?_ ?_)
    · show (rt 1 0 p).re = t⁻¹ * v 0
      rw [f1, cz_re]
    · show (rt 1 0 p).im = t⁻¹ * v 1
      rw [f1, cz_im]
    · show (rt 2 0 p).re = t⁻¹ * v 2
      rw [f2, cz_re]
    · show (rt 2 0 p).im = t⁻¹ * v 3
      rw [f2, cz_im]
  hrc := by
    have h1 : ContinuousOn (rt 1 0) {p : PSp 2 | p.rep 0 ≠ 0} := continuousOn_rt 1 0
    have h2 : ContinuousOn (rt 2 0) {p : PSp 2 | p.rep 0 ≠ 0} := continuousOn_rt 2 0
    exact continuousOn_pi.2 (fin4 (Complex.continuous_re.comp_continuousOn h1)
      (Complex.continuous_im.comp_continuousOn h1) (Complex.continuous_re.comp_continuousOn h2)
      (Complex.continuous_im.comp_continuousOn h2))
  hS1 p a v t ha ht h := by
    have e0 : p.rep 0 = a * (t : ℂ) := (h 0).trans (mul_w_piv rfl)
    show p.rep 0 ≠ 0
    rw [e0]
    exact mul_ne_zero ha (Complex.ofReal_ne_zero.2 ht)
  hS2 p hp := by
    have h0 : p.rep 0 ≠ 0 := hp
    refine ⟨p.rep 0, h0, fin3 ?_ ?_ ?_⟩
    · exact Eq.symm (Eq.trans (mul_w_piv rfl) (mul_ofReal_one _))
    · refine (coord_ratio p 1 0 h0).trans ?_
      rw [mul_w_ne n10]
      rfl
    · refine (coord_ratio p 2 0 h0).trans ?_
      rw [mul_w_ne n20]
      rfl

theorem mem_S0 {p : PSp 2} (h : p.rep 0 = 0 ∧ p.rep 1 = 0) : p ∈ D0.S := h

theorem mem_S1 {p : PSp 2} (h : p.rep 0 = 0 ∧ p.rep 1 ≠ 0) : p ∈ D1.S := h

theorem mem_S2 {p : PSp 2} (h : p.rep 0 ≠ 0) : p ∈ D2.S := h

/-! ### The CW structure -/

/-- The index types of the cells. -/
def cel : ℕ → Type
  | 0 => Unit
  | 1 => Empty
  | 2 => Unit
  | 3 => Empty
  | 4 => Unit
  | _ + 5 => Empty

/-- The characteristic maps. -/
noncomputable def cmap : (n : ℕ) → cel n → PartialEquiv (Fin n → ℝ) (PSp 2)
  | 0, _ => D0.pe
  | 1, x => Empty.elim x
  | 2, _ => D1.pe
  | 3, x => Empty.elim x
  | 4, _ => D2.pe
  | _ + 5, x => Empty.elim x

theorem cell_cases {P : (n : ℕ) → cel n → Prop} (h0 : ∀ u, P 0 u) (h2 : ∀ u, P 2 u)
    (h4 : ∀ u, P 4 u) : ∀ n i, P n i
  | 0, u => h0 u
  | 1, x => Empty.elim x
  | 2, u => h2 u
  | 3, x => Empty.elim x
  | 4, u => h4 u
  | _ + 5, x => Empty.elim x

theorem cel_sub : ∀ (n : ℕ) (i k : cel n), i = k
  | 0, _, _ => rfl
  | 1, x, _ => Empty.elim x
  | 2, _, _ => rfl
  | 3, x, _ => Empty.elim x
  | 4, _, _ => rfl
  | _ + 5, x, _ => Empty.elim x

theorem cel_finite : ∀ n : ℕ, Finite (cel n)
  | 0 => inferInstanceAs (Finite Unit)
  | 1 => inferInstanceAs (Finite Empty)
  | 2 => inferInstanceAs (Finite Unit)
  | 3 => inferInstanceAs (Finite Empty)
  | 4 => inferInstanceAs (Finite Unit)
  | _ + 5 => inferInstanceAs (Finite Empty)

theorem cel_empty : ∀ᶠ n in Filter.atTop, IsEmpty (cel n) := by
  refine Filter.eventually_atTop.2 ⟨5, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨fun x => Empty.elim x⟩

/-- The dimension of the open cell that contains a point. -/
noncomputable def lvl (p : PSp 2) : ℕ := by
  classical
  exact if p.rep 0 ≠ 0 then 4 else if p.rep 1 ≠ 0 then 2 else 0

theorem lvl_cell : ∀ (n : ℕ) (i : cel n) (q : PSp 2), q ∈ cmap n i '' ball 0 1 → lvl q = n := by
  refine cell_cases ?_ ?_ ?_
  · intro _ q hq
    have h' : q ∈ D0.S := by
      rw [← pe_image D0]
      exact hq
    have h : q.rep 0 = 0 ∧ q.rep 1 = 0 := h'
    have h0 : q.rep 0 = 0 := h.1
    have h1 : q.rep 1 = 0 := h.2
    unfold lvl
    rw [if_neg (not_not.2 h0), if_neg (not_not.2 h1)]
  · intro _ q hq
    have h' : q ∈ D1.S := by
      rw [← pe_image D1]
      exact hq
    have h : q.rep 0 = 0 ∧ q.rep 1 ≠ 0 := h'
    have h0 : q.rep 0 = 0 := h.1
    have h1 : q.rep 1 ≠ 0 := h.2
    unfold lvl
    rw [if_neg (not_not.2 h0), if_pos h1]
  · intro _ q hq
    have h : q ∈ D2.S := by
      rw [← pe_image D2]
      exact hq
    have h0 : q.rep 0 ≠ 0 := h
    unfold lvl
    rw [if_pos h0]

theorem mem_closed {n : ℕ} (D : CellData n) {p : PSp 2} (h : p ∈ D.S) :
    p ∈ D.pe '' closedBall 0 1 := by
  rw [← pe_image D] at h
  obtain ⟨v, hv, hvp⟩ := h
  exact ⟨v, ball_subset_closedBall hv, hvp⟩

theorem cmap_source : ∀ (n : ℕ) (i : cel n), (cmap n i).source = ball 0 1 :=
  cell_cases (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem cmap_cont : ∀ (n : ℕ) (i : cel n), ContinuousOn (cmap n i) (closedBall 0 1) :=
  cell_cases (fun _ => pe_continuousOn D0) (fun _ => pe_continuousOn D1)
    (fun _ => pe_continuousOn D2)

theorem cmap_cont_symm : ∀ (n : ℕ) (i : cel n),
    ContinuousOn (cmap n i).symm (cmap n i).target :=
  cell_cases (fun _ => pe_continuousOn_symm D0) (fun _ => pe_continuousOn_symm D1)
    (fun _ => pe_continuousOn_symm D2)

theorem cmap_disj :
    (univ : Set (Σ n, cel n)).PairwiseDisjoint (fun ni => cmap ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨n, i⟩ _ ⟨m, k⟩ _ hne
  show Disjoint (cmap n i '' ball 0 1) (cmap m k '' ball 0 1)
  refine Set.disjoint_left.2 fun q hq hq' => hne ?_
  have h1 : lvl q = n := lvl_cell n i q hq
  have h2 : lvl q = m := lvl_cell m k q hq'
  obtain rfl : n = m := h1.symm.trans h2
  rw [cel_sub n i k]

theorem cmap_mapsTo : ∀ (n : ℕ) (i : cel n),
    MapsTo (cmap n i) (sphere 0 1)
      (⋃ (m < n) (j : cel m), cmap m j '' closedBall 0 1) := by
  refine cell_cases ?_ ?_ ?_
  · intro _ v hv
    have h0 : v = 0 := Subsingleton.elim _ _
    have h1 := mem_sphere_zero_iff_norm.1 hv
    rw [h0, norm_zero] at h1
    exact absurd h1 zero_ne_one
  · intro _ v hv
    have h1 : (D1.pe v).rep 1 = 0 := pe_sphere D1 hv
    have h0 : (D1.pe v).rep 0 = 0 := by
      obtain ⟨a, ha, h⟩ := pe_rep D1 v
      rw [h 0]
      have e : w (D1.c v) D1.j (1 - ‖v‖) 0 = 0 := w_ne n01 _
      rw [e, mul_zero]
    have h2 : D1.pe v ∈ D0.S := mem_S0 ⟨h0, h1⟩
    exact mem_iUnion₂.2 ⟨0, by norm_num, mem_iUnion.2 ⟨Unit.unit, mem_closed D0 h2⟩⟩
  · intro _ v hv
    have h0 : (D2.pe v).rep 0 = 0 := pe_sphere D2 hv
    by_cases h1 : (D2.pe v).rep 1 = 0
    · have h2 : D2.pe v ∈ D0.S := mem_S0 ⟨h0, h1⟩
      exact mem_iUnion₂.2 ⟨0, by norm_num, mem_iUnion.2 ⟨Unit.unit, mem_closed D0 h2⟩⟩
    · have h2 : D2.pe v ∈ D1.S := mem_S1 ⟨h0, h1⟩
      exact mem_iUnion₂.2 ⟨2, by norm_num, mem_iUnion.2 ⟨Unit.unit, mem_closed D1 h2⟩⟩

theorem cmap_union : ⋃ (n : ℕ) (j : cel n), cmap n j '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun p => ?_
  by_cases h0 : p.rep 0 = 0
  · by_cases h1 : p.rep 1 = 0
    · have h2 : p ∈ D0.S := mem_S0 ⟨h0, h1⟩
      exact mem_iUnion₂.2 ⟨0, Unit.unit, mem_closed D0 h2⟩
    · have h2 : p ∈ D1.S := mem_S1 ⟨h0, h1⟩
      exact mem_iUnion₂.2 ⟨2, Unit.unit, mem_closed D1 h2⟩
  · have h2 : p ∈ D2.S := mem_S2 h0
    exact mem_iUnion₂.2 ⟨4, Unit.unit, mem_closed D2 h2⟩

theorem cel_card : ∀ k : ℕ, k ≠ 0 → k ≠ 2 → k ≠ 4 → Nat.card (cel k) = 0
  | 0, h, _, _ => absurd rfl h
  | 1, _, _, _ => Nat.card_of_isEmpty (α := Empty)
  | 2, _, h, _ => absurd rfl h
  | 3, _, _, _ => Nat.card_of_isEmpty (α := Empty)
  | 4, _, _, h => absurd rfl h
  | _ + 5, _, _, _ => Nat.card_of_isEmpty (α := Empty)

theorem cel_sum : ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * (Nat.card (cel k) : ℤ) = 3 := by
  have hu : Nat.card Unit = 1 := Nat.card_unique
  have h0 : Nat.card (cel 0) = 1 := hu
  have h2 : Nat.card (cel 2) = 1 := hu
  have h4 : Nat.card (cel 4) = 1 := hu
  have hs : Function.support (fun k : ℕ => (-1 : ℤ) ^ k * (Nat.card (cel k) : ℤ)) ⊆
      (({0, 2, 4} : Finset ℕ) : Set ℕ) := by
    intro k hk
    by_contra hk2
    have hk3 : k ∉ ({0, 2, 4} : Finset ℕ) := fun h => hk2 (Finset.mem_coe.2 h)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk3
    refine Function.mem_support.1 hk ?_
    show (-1 : ℤ) ^ k * (Nat.card (cel k) : ℤ) = 0
    rw [cel_card k hk3.1 hk3.2.1 hk3.2.2, Nat.cast_zero, mul_zero]
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h0, h2, h4]
  norm_num

theorem plane_euler : HasEulerChar (univ : Set (PSp 2)) 3 :=
  ⟨Topology.CWComplex.mkFinite univ cel cmap cel_empty cel_finite cmap_source cmap_cont
      cmap_cont_symm cmap_disj cmap_mapsTo cmap_union,
    Topology.CWComplex.finite_mkFinite univ cel cmap cel_empty cel_finite cmap_source cmap_cont
      cmap_cont_symm cmap_disj cmap_mapsTo cmap_union,
    cel_sum.symm⟩

/-! ### The projective plane as a surface -/

theorem plane_dim : ringKrullDim (MvPolynomial (Fin (2 + 1)) ℂ ⧸
    (⊥ : Ideal (MvPolynomial (Fin (2 + 1)) ℂ))) = 3 := by
  have h1 := ringKrullDim_eq_of_ringEquiv
    (RingEquiv.quotientBot (MvPolynomial (Fin (2 + 1)) ℂ))
  have h2 := MvPolynomial.ringKrullDim_of_isNoetherianRing (R := ℂ) (ι := Fin (2 + 1))
  rw [ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  exact h1.trans (h2.trans rfl)

/-- The projective plane. -/
noncomputable def Pl : ProjSurface 2 where
  I := ⊥
  homogeneous F hF d := by
    have h : F = 0 := Ideal.mem_bot.1 hF
    rw [h, map_zero]
    exact Ideal.zero_mem _
  prime := Ideal.isPrime_bot
  dim := plane_dim

theorem mem_pts (p : PSp 2) : p ∈ Pl.points := by
  intro F hF
  have h : F = 0 := Ideal.mem_bot.1 hF
  rw [h, map_zero]

theorem pts_univ : Pl.points = univ := eq_univ_of_forall mem_pts

theorem pl_euler : HasEulerChar Pl.points 3 := by
  rw [pts_univ]
  exact plane_euler

theorem pl_smooth : Pl.Smooth := by
  intro p _
  have h : Pl.coneTangent p = ⊤ := by
    refine eq_top_iff.2 ?_
    refine le_iInf fun F => le_iInf fun hF => ?_
    have h0 : F = 0 := Ideal.mem_bot.1 hF
    intro v _
    refine LinearMap.mem_ker.2 ?_
    rw [h0]
    simp
  rw [h]
  simp

/-! ### The involution -/

/-- The sign change on vectors. -/
def sv (u : Fin (2 + 1) → ℂ) : Fin (2 + 1) → ℂ := ![u 0, u 1, -u 2]

theorem sv_ne {u : Fin (2 + 1) → ℂ} (h : u ≠ 0) : sv u ≠ 0 := by
  intro h1
  refine h (funext (fin3 (congrFun h1 0) (congrFun h1 1) ?_))
  have h2 : -u 2 = 0 := congrFun h1 2
  exact neg_eq_zero.1 h2

noncomputable def sg (p : PSp 2) : PSp 2 := Projectivization.mk ℂ (sv p.rep) (sv_ne p.rep_nonzero)

theorem sg_rep (p : PSp 2) : ∃ a : ℂ, a ≠ 0 ∧ (sg p).rep 0 = a * p.rep 0 ∧
    (sg p).rep 1 = a * p.rep 1 ∧ (sg p).rep 2 = a * -p.rep 2 := by
  obtain ⟨a, ha, h⟩ := rep_mk (sv_ne p.rep_nonzero)
  exact ⟨a, ha, h 0, h 1, h 2⟩

theorem sg_invol (p : PSp 2) : sg (sg p) = p := by
  obtain ⟨a, ha, h0, h1, h2⟩ := sg_rep p
  refine mk_eq_rep _ p a (fin3 h0.symm h1.symm ?_)
  show a * p.rep 2 = -(sg p).rep 2
  rw [h2]
  ring

noncomputable def tau : Equiv.Perm Pl.points :=
  Function.Involutive.toPerm (fun p => ⟨sg p.1, mem_pts _⟩) fun p => Subtype.ext (sg_invol p.1)

theorem tau_val (p : Pl.points) : (tau p).1 = sg p.1 := rfl

theorem tau_sq : tau * tau = 1 := Equiv.ext fun p => Subtype.ext (sg_invol p.1)

theorem tau_ne : tau ≠ 1 := by
  intro h
  have hv : (![1, 0, 1] : Fin (2 + 1) → ℂ) ≠ 0 := fun h1 => one_ne_zero (congrFun h1 0)
  obtain ⟨a, ha, h1⟩ := rep_mk hv
  obtain ⟨b, hb, e0, e1, e2⟩ := sg_rep (Projectivization.mk ℂ _ hv)
  let P0 : Pl.points := ⟨Projectivization.mk ℂ _ hv, mem_pts _⟩
  have h3 : sg (Projectivization.mk ℂ _ hv) = Projectivization.mk ℂ _ hv :=
    congrArg (fun s : Pl.points => s.1) (DFunLike.congr_fun h P0)
  have f0 : (Projectivization.mk ℂ _ hv : PSp 2).rep 0 = a := (h1 0).trans (mul_one a)
  have f2 : (Projectivization.mk ℂ _ hv : PSp 2).rep 2 = a := (h1 2).trans (mul_one a)
  rw [h3, f0] at e0
  rw [h3, f2] at e2
  have h4 : a + a = 0 := by linear_combination e0 + e2
  exact ha (by linear_combination h4 / 2)

theorem z2 : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide

theorem z2_ne : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide

theorem z2_mul :
    (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
  decide

/-- The action of the group of order two. -/
noncomputable def rho : Multiplicative (ZMod 2) →* Equiv.Perm Pl.points :=
  MonoidHom.mk' (fun g => if g = 1 then 1 else tau) (by
    intro a b
    show (if a * b = 1 then (1 : Equiv.Perm Pl.points) else tau) =
      (if a = 1 then 1 else tau) * (if b = 1 then 1 else tau)
    rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl
    · rw [mul_one, if_pos rfl, mul_one]
    · rw [one_mul, if_pos rfl, one_mul]
    · rw [mul_one, if_pos rfl, mul_one]
    · rw [z2_mul, if_pos rfl, if_neg z2_ne, tau_sq])

theorem rho_one : rho 1 = 1 := map_one rho

theorem rho_gen : rho (Multiplicative.ofAdd 1) = tau :=
  if_neg (α := Equiv.Perm Pl.points) (t := 1) z2_ne

theorem rho_inj : Function.Injective rho := by
  intro a b h
  rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl
  · rfl
  · rw [rho_one, rho_gen] at h
    exact absurd h.symm tau_ne
  · rw [rho_one, rho_gen] at h
    exact absurd h tau_ne
  · rfl

theorem rho_regular : IsRegularAction Pl rho := by
  intro g
  rcases z2 g with rfl | rfl
  · intro p
    refine ⟨1, fun i => X i, fun i => isHomogeneous_X ℂ i, ?_, ?_⟩
    · by_contra hc
      refine p.1.rep_nonzero (funext fun i => ?_)
      by_contra hi
      refine hc ⟨i, ?_⟩
      show eval p.1.rep (X i : MvPolynomial (Fin (2 + 1)) ℂ) ≠ 0
      rw [eval_X]
      exact hi
    · intro q h
      have e : (rho 1 q).1 = q.1 :=
        congrArg (fun s : Equiv.Perm Pl.points => (s q).1) rho_one
      refine e.trans ((q.1.mk_rep).symm.trans (mk_congr _ _ (funext fun i => ?_)))
      exact (eval_X (R := ℂ) i).symm
  · intro p
    refine ⟨1, ![X 0, X 1, -X 2], fin3 (isHomogeneous_X ℂ 0) (isHomogeneous_X ℂ 1)
      (isHomogeneous_X ℂ 2).neg, ?_, ?_⟩
    · by_contra hc
      have hz : ∀ i, eval p.1.rep ((![X 0, X 1, -X 2] :
          Fin (2 + 1) → MvPolynomial (Fin (2 + 1)) ℂ) i) = 0 := by
        intro i
        by_contra hi
        exact hc ⟨i, hi⟩
      refine sv_ne p.1.rep_nonzero (funext (fin3 ?_ ?_ ?_))
      · exact (eval_X (R := ℂ) (f := p.1.rep) 0).symm.trans (hz 0)
      · exact (eval_X (R := ℂ) (f := p.1.rep) 1).symm.trans (hz 1)
      · have h2 : eval p.1.rep (-X 2 : MvPolynomial (Fin (2 + 1)) ℂ) = 0 := hz 2
        rw [map_neg, eval_X] at h2
        exact h2
    · intro q h
      have e : (rho (Multiplicative.ofAdd 1) q).1 = sg q.1 :=
        congrArg (fun s : Equiv.Perm Pl.points => (s q).1) rho_gen
      refine e.trans (mk_congr _ _ (funext (fin3 ?_ ?_ ?_)))
      · exact (eval_X (R := ℂ) (f := q.1.rep) 0).symm
      · exact (eval_X (R := ℂ) (f := q.1.rep) 1).symm
      · show -q.1.rep 2 = eval q.1.rep (-X 2 : MvPolynomial (Fin (2 + 1)) ℂ)
        rw [map_neg, eval_X]

/-! ### The quotient map -/

/-- The chart where the first coordinate does not vanish. -/
def Ch : Set (PSp 2) := {p | p.rep 0 ≠ 0}

theorem ch_open : Pl.ZariskiOpen Ch := by
  refine ⟨{X 0}, ?_, ?_⟩
  · intro G hG
    have h : G = X 0 := hG
    rw [h]
    exact ⟨1, isHomogeneous_X ℂ 0⟩
  · ext p
    constructor
    · intro hp
      refine ⟨mem_pts p, X 0, Set.mem_singleton _, ?_⟩
      rw [eval_X]
      exact hp
    · rintro ⟨_, G, hG, h⟩
      have hG' : G = X 0 := hG
      rw [hG', eval_X] at h
      exact h

def qv (u : Fin (2 + 1) → ℂ) : Fin (2 + 1) → ℂ := ![u 0 ^ 2, u 0 * u 1, u 2 ^ 2]

theorem qv_ne {u : Fin (2 + 1) → ℂ} (h : u 0 ≠ 0) : qv u ≠ 0 := by
  intro h1
  have h2 : u 0 ^ 2 = 0 := congrFun h1 0
  exact pow_ne_zero 2 h h2

theorem ph_ne (p : Ch) : qv p.1.rep ≠ 0 := qv_ne (u := p.1.rep) p.2

noncomputable def ph (p : Ch) : PSp 2 := Projectivization.mk ℂ (qv p.1.rep) (ph_ne p)

/-- The polynomials of the quotient map. -/
noncomputable def qF : Fin (2 + 1) → MvPolynomial (Fin (2 + 1)) ℂ :=
  ![X 0 ^ 2, X 0 * X 1, X 2 ^ 2]

theorem qF_eval (u : Fin (2 + 1) → ℂ) : (fun i => eval u (qF i)) = qv u := by
  refine funext (fin3 ?_ ?_ ?_)
  · show eval u (X 0 ^ 2 : MvPolynomial (Fin (2 + 1)) ℂ) = u 0 ^ 2
    rw [map_pow, eval_X]
  · show eval u (X 0 * X 1 : MvPolynomial (Fin (2 + 1)) ℂ) = u 0 * u 1
    rw [map_mul, eval_X, eval_X]
  · show eval u (X 2 ^ 2 : MvPolynomial (Fin (2 + 1)) ℂ) = u 2 ^ 2
    rw [map_pow, eval_X]

theorem ph_regular : IsRegular ph := by
  intro p
  refine ⟨2, qF, fin3 (isHomogeneous_X_pow 0 2) ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1))
    (isHomogeneous_X_pow 2 2), ⟨0, ?_⟩, ?_⟩
  · have h : eval p.1.rep (qF 0) = p.1.rep 0 ^ 2 := congrFun (qF_eval p.1.rep) 0
    rw [h]
    exact pow_ne_zero 2 p.2
  · intro q h
    exact mk_congr _ _ (qF_eval q.1.rep).symm

theorem ph_rep (p : Ch) : ∃ a : ℂ, a ≠ 0 ∧ (ph p).rep 0 = a * p.1.rep 0 ^ 2 ∧
    (ph p).rep 1 = a * (p.1.rep 0 * p.1.rep 1) ∧ (ph p).rep 2 = a * p.1.rep 2 ^ 2 := by
  obtain ⟨a, ha, h⟩ := rep_mk (ph_ne p)
  exact ⟨a, ha, h 0, h 1, h 2⟩

theorem ph_range : range ph = Ch := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨a, ha, h0, _, _⟩ := ph_rep q
    show (ph q).rep 0 ≠ 0
    rw [h0]
    exact mul_ne_zero ha (pow_ne_zero 2 q.2)
  · intro hp
    have hx : p.rep 0 ≠ 0 := hp
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p.rep 2 / p.rep 0) (n := 2) (by norm_num)
    have hv : (![1, p.rep 1 / p.rep 0, z] : Fin (2 + 1) → ℂ) ≠ 0 :=
      fun h => one_ne_zero (congrFun h 0)
    obtain ⟨b, hb, hr⟩ := rep_mk hv
    have r0 : (Projectivization.mk ℂ _ hv : PSp 2).rep 0 = b := (hr 0).trans (mul_one b)
    have r1 : (Projectivization.mk ℂ _ hv : PSp 2).rep 1 = b * (p.rep 1 / p.rep 0) := hr 1
    have r2 : (Projectivization.mk ℂ _ hv : PSp 2).rep 2 = b * z := hr 2
    have hq : (Projectivization.mk ℂ _ hv : PSp 2) ∈ Ch := by
      show (Projectivization.mk ℂ _ hv : PSp 2).rep 0 ≠ 0
      rw [r0]
      exact hb
    refine ⟨⟨_, hq⟩, mk_eq_rep _ p (b ^ 2 / p.rep 0) (fin3 ?_ ?_ ?_)⟩
    · show b ^ 2 / p.rep 0 * p.rep 0 = (Projectivization.mk ℂ _ hv : PSp 2).rep 0 ^ 2
      rw [r0, div_mul_cancel₀ _ hx]
    · show b ^ 2 / p.rep 0 * p.rep 1 = (Projectivization.mk ℂ _ hv : PSp 2).rep 0 *
        (Projectivization.mk ℂ _ hv : PSp 2).rep 1
      rw [r0, r1]
      ring
    · show b ^ 2 / p.rep 0 * p.rep 2 = (Projectivization.mk ℂ _ hv : PSp 2).rep 2 ^ 2
      rw [r2, mul_pow, hz]
      ring

theorem ph_fibre (p q : Ch) : ph p = ph q ↔ (p.1 = q.1 ∨ sg p.1 = q.1) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ (ph_ne p) (ph_ne q)).1 h
    have h0 : a * q.1.rep 0 ^ 2 = p.1.rep 0 ^ 2 := congrFun ha 0
    have h1 : a * (q.1.rep 0 * q.1.rep 1) = p.1.rep 0 * p.1.rep 1 := congrFun ha 1
    have h2 : a * q.1.rep 2 ^ 2 = p.1.rep 2 ^ 2 := congrFun ha 2
    have hp : p.1.rep 0 ≠ 0 := p.2
    have hq : q.1.rep 0 ≠ 0 := q.2
    obtain ⟨b, hb⟩ : ∃ b, b * q.1.rep 0 = p.1.rep 0 :=
      ⟨p.1.rep 0 / q.1.rep 0, div_mul_cancel₀ _ hq⟩
    have hab : a = b ^ 2 := by
      have h3 : (a - b ^ 2) * q.1.rep 0 ^ 2 = 0 := by
        rw [← hb] at h0
        linear_combination h0
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact sub_eq_zero.1 h4
      · exact absurd h4 (pow_ne_zero 2 hq)
    have hy : b * q.1.rep 1 = p.1.rep 1 := by
      have h3 : p.1.rep 0 * (b * q.1.rep 1 - p.1.rep 1) = 0 := by
        rw [hab] at h1
        linear_combination h1 - b * q.1.rep 1 * hb
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hp
      · exact sub_eq_zero.1 h4
    have hz : (b * q.1.rep 2 - p.1.rep 2) * (b * q.1.rep 2 + p.1.rep 2) = 0 := by
      rw [hab] at h2
      linear_combination h2
    rcases mul_eq_zero.1 hz with h4 | h4
    · exact Or.inl (eq_of_rep p.1 q.1 b (fin3 hb hy (sub_eq_zero.1 h4)))
    · refine Or.inr (mk_eq_rep _ q.1 b (fin3 hb hy ?_))
      show b * q.1.rep 2 = -p.1.rep 2
      linear_combination h4
  · rintro (h | h)
    · exact congrArg ph (Subtype.ext h)
    · obtain ⟨a, ha, h0, h1, h2⟩ := sg_rep p.1
      rw [h] at h0 h1 h2
      refine (mk_eq (ph_ne q) (ph_ne p) (a ^ 2) (fin3 ?_ ?_ ?_)).symm
      · show a ^ 2 * p.1.rep 0 ^ 2 = q.1.rep 0 ^ 2
        rw [h0]
        ring
      · show a ^ 2 * (p.1.rep 0 * p.1.rep 1) = q.1.rep 0 * q.1.rep 1
        rw [h0, h1]
        ring
      · show a ^ 2 * p.1.rep 2 ^ 2 = q.1.rep 2 ^ 2
        rw [h2]
        ring

theorem pl_birational : BirationalToQuotient Pl rho Pl := by
  refine ⟨Ch, fun p _ => mem_pts p, ph, ?_, ch_open, ?_, ph_regular, ?_, ?_⟩
  · have hv : (![1, 0, 0] : Fin (2 + 1) → ℂ) ≠ 0 := fun h1 => one_ne_zero (congrFun h1 0)
    obtain ⟨a, ha, h1⟩ := rep_mk hv
    refine ⟨Projectivization.mk ℂ _ hv, ?_⟩
    show (Projectivization.mk ℂ _ hv : PSp 2).rep 0 ≠ 0
    rw [h1 0]
    exact mul_ne_zero ha one_ne_zero
  · intro g p hp
    rcases z2 g with rfl | rfl
    · rw [rho_one]
      exact hp
    · rw [rho_gen]
      obtain ⟨a, ha, h0, _, _⟩ := sg_rep p.1
      show (sg p.1).rep 0 ≠ 0
      rw [h0]
      exact mul_ne_zero ha hp
  · rw [ph_range]
    exact ch_open
  · intro p q
    rw [ph_fibre]
    constructor
    · rintro (h | h)
      · refine ⟨1, ?_⟩
        rw [rho_one]
        exact Subtype.ext h
      · refine ⟨Multiplicative.ofAdd 1, ?_⟩
        rw [rho_gen]
        exact Subtype.ext h
    · rintro ⟨g, hg⟩
      rcases z2 g with rfl | rfl
      · rw [rho_one] at hg
        have h := congrArg (fun s : Pl.points => s.1) hg
        exact Or.inl h
      · rw [rho_gen] at hg
        have h := congrArg (fun s : Pl.points => s.1) hg
        exact Or.inr h

theorem main_disproof (h : type_of% @OMA.S_mo_68857.main) : False := by
  have h1 := h 2 le_rfl 2 2 Pl Pl rho pl_smooth rho_regular rho_inj pl_birational 3 3
    pl_euler pl_euler
  norm_num at h1

end OMA.mo_68857_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68857.main) := OMA.mo_68857_proof.main_disproof
