import OMAStatements.S_mo_56242
import Mathlib

namespace OMA.mo_56242_proof

open Matrix UpperHalfPlane ModularForm CongruenceSubgroup Filter Topology OMA.S_mo_56242
open scoped MatrixGroups ModularForm Manifold

/-! ### The quadratic character modulo 5 -/

/-- The Legendre symbol `(· / 5)` on `ZMod 5`. -/
def χ5 (y : ZMod 5) : ℤ := if y = 1 ∨ y = 4 then 1 else if y = 0 then 0 else -1

lemma χ5_mul : ∀ y d : ZMod 5, d ≠ 0 → χ5 y = χ5 d * χ5 (y * d) := by
  decide

lemma χ5_inv : ∀ a d : ZMod 5, a * d = 1 → χ5 a = χ5 d := by
  decide

lemma jacobi5 (n : ℤ) : jacobiSym n 5 = χ5 (n : ZMod 5) := by
  rw [jacobiSym.mod_left, ← ZMod.intCast_mod n 5]
  have h0 : 0 ≤ n % ((5 : ℕ) : ℤ) := Int.emod_nonneg n (by norm_num)
  have h1 : n % ((5 : ℕ) : ℤ) < 5 := Int.emod_lt_of_pos n (by norm_num)
  generalize n % ((5 : ℕ) : ℤ) = t at h0 h1 ⊢
  interval_cases t <;> norm_num <;> decide

lemma character_five (n : ℤ) : character {5} n = jacobiSym n 5 := by
  simp [character, localChar]

/-! ### Level-5 Eisenstein series -/

/-- `E_{(0,y)}` of weight 4 and level `Γ(5)` (Mathlib's coprime-pair Eisenstein series). -/
noncomputable def eis (y : ZMod 5) : ℍ → ℂ :=
  eisensteinSeries (![0, y] : Fin 2 → ZMod 5) 4

/-- The weight-4 Eisenstein series with nebentypus `(·/5)`. -/
noncomputable def F : ℍ → ℂ := ∑ y : ZMod 5, (χ5 y : ℂ) • eis y

lemma ad_one (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 5) :
    ((γ 0 0 : ℤ) : ZMod 5) * ((γ 1 1 : ℤ) : ZMod 5) = 1 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  have h := congrArg (fun z : ℤ => (z : ZMod 5)) hdet
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, Gamma0_mem.mp hγ, mul_zero,
    sub_zero] at h
  exact h

lemma d_ne_zero (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 5) : ((γ 1 1 : ℤ) : ZMod 5) ≠ 0 := by
  intro h0
  have h := ad_one γ hγ
  rw [h0, mul_zero] at h
  exact absurd h (by decide)

lemma eis_slash (y : ZMod 5) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 5) :
    eis y ∣[(4 : ℤ)] γ = eis (y * ((γ 1 1 : ℤ) : ZMod 5)) := by
  have h10 : ((γ 1 0 : ℤ) : ZMod 5) = 0 := Gamma0_mem.mp hγ
  unfold eis
  rw [EisensteinSeries.eisensteinSeries_slash_apply]
  congr 1
  funext j
  fin_cases j <;> simp [Matrix.vecMul, Matrix.vec2_dotProduct, Matrix.vecHead, Matrix.vecTail, h10]

lemma sum_reindex (d : ZMod 5) (hd : d ≠ 0) :
    ∑ y : ZMod 5, (χ5 y : ℂ) • eis (y * d) = (χ5 d : ℂ) • F := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  unfold F
  rw [Finset.smul_sum]
  refine Fintype.sum_bijective _ (Equiv.mulRight₀ d hd).bijective _ _ (fun y => ?_)
  show (χ5 y : ℂ) • eis (y * d) = (χ5 d : ℂ) • ((χ5 (y * d) : ℂ) • eis (y * d))
  rw [smul_smul, ← Int.cast_mul, ← χ5_mul y d hd]

lemma F_slash (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 5) :
    F ∣[(4 : ℤ)] γ = (χ5 ((γ 1 1 : ℤ) : ZMod 5) : ℂ) • F := by
  have h := sum_reindex _ (d_ne_zero γ hγ)
  rw [← h]
  unfold F
  rw [SlashAction.sum_slash]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [ModularForm.SL_smul_slash, eis_slash y γ hγ]

/-! ### Holomorphy and boundedness at the cusps -/

/-- Holomorphic and bounded at every cusp, in weight 4. -/
def Good' (h : ℍ → ℂ) : Prop :=
  MDiff h ∧ ∀ c : OnePoint ℝ, IsCusp c 𝒮ℒ → c.IsBoundedAt h 4

lemma bdd_smul {c : OnePoint ℝ} {h : ℍ → ℂ} (a : ℂ) (hb : c.IsBoundedAt h 4) :
    c.IsBoundedAt (a • h) 4 := by
  intro g hg
  rw [ModularForm.smul_slash]
  exact (hb g hg).const_smul_left _

lemma bdd_zero (c : OnePoint ℝ) : c.IsBoundedAt (0 : ℍ → ℂ) 4 := by
  intro g _
  rw [SlashAction.zero_slash]
  exact UpperHalfPlane.zero_form_isBoundedAtImInfty

lemma Good'.add {h₁ h₂ : ℍ → ℂ} (h1 : Good' h₁) (h2 : Good' h₂) : Good' (h₁ + h₂) :=
  ⟨h1.1.add h2.1, fun c hc => (h1.2 c hc).add (h2.2 c hc)⟩

lemma Good'.smul {h : ℍ → ℂ} (a : ℂ) (h1 : Good' h) : Good' (a • h) :=
  ⟨h1.1.const_smul a, fun _ hc => bdd_smul a (h1.2 _ hc)⟩

lemma good'_zero : Good' (0 : ℍ → ℂ) :=
  ⟨fun _ => mdifferentiableAt_const, fun c _ => bdd_zero c⟩

lemma good'_eis (y : ZMod 5) : Good' (eis y) := by
  refine ⟨?_, fun c hc => ?_⟩
  · exact EisensteinSeries.eisensteinSeriesSIF_mdifferentiable (k := 4) (by norm_num)
      (![0, y] : Fin 2 → ZMod 5)
  · rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ => EisensteinSeries.isBoundedAtImInfty_eisensteinSeriesSIF
      (![0, y] : Fin 2 → ZMod 5) (k := 4) (by norm_num) γ

lemma good'_F : Good' F := by
  unfold F
  refine Finset.sum_induction _ Good' (fun a b ha hb => ha.add hb) good'_zero ?_
  intro y _
  exact (good'_eis y).smul _

/-! ### The Atkin–Lehner matrix `W = [[0,-1],[5,0]]` and a second representative -/

noncomputable def Wq : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 5, 0] (by norm_num [Matrix.det_fin_two_of])

noncomputable def W'q : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-5, -2; 15, 5] (by norm_num [Matrix.det_fin_two_of])

lemma Wq_val : (Wq : Matrix (Fin 2) (Fin 2) ℚ) = !![0, -1; 5, 0] := rfl

lemma W'q_val : (W'q : Matrix (Fin 2) (Fin 2) ℚ) = !![-5, -2; 15, 5] := rfl

lemma realGL_val (g : GL (Fin 2) ℚ) (i j : Fin 2) :
    (realGL g : Matrix (Fin 2) (Fin 2) ℝ) i j = ((g : Matrix (Fin 2) (Fin 2) ℚ) i j : ℝ) := rfl

lemma W_ent : (realGL Wq : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 5, 0] := by
  ext i j
  rw [realGL_val, Wq_val]
  fin_cases i <;> fin_cases j <;> simp

lemma W'_ent : (realGL W'q : Matrix (Fin 2) (Fin 2) ℝ) = !![-5, -2; 15, 5] := by
  ext i j
  rw [realGL_val, W'q_val]
  fin_cases i <;> fin_cases j <;> simp

lemma W_det : (realGL Wq).det.val = 5 := by
  change (realGL Wq : Matrix (Fin 2) (Fin 2) ℝ).det = 5
  rw [W_ent, Matrix.det_fin_two_of]
  norm_num

lemma σW (z : ℂ) : σ (realGL Wq) z = z := by
  have h5 : (realGL Wq : Matrix (Fin 2) (Fin 2) ℝ).det = 5 := W_det
  have h : (0 : ℝ) < (realGL Wq : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [h5]; norm_num
  simp [σ, h]

lemma isCusp_smul (c : OnePoint ℝ) (hc : IsCusp c 𝒮ℒ) (g : GL (Fin 2) ℚ) :
    IsCusp (realGL g • c) 𝒮ℒ := by
  rw [isCusp_SL2Z_iff] at hc ⊢
  obtain ⟨q, rfl⟩ := hc
  refine ⟨g • q, ?_⟩
  rw [← Rat.coe_castHom, OnePoint.map_smul]
  try rfl

lemma sqrt_five_zpow : ((Real.sqrt ((5 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((2 : ℤ) - 4) = 1 / 5 := by
  have hs : ((Real.sqrt ((5 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_num
  rw [show (2 : ℤ) - 4 = -((2 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast, hs]
  norm_num

lemma atkin_eq (g : GL (Fin 2) ℚ) (h : ℍ → ℂ) :
    atkinSlash 4 5 g h = (1 / 5 : ℂ) • (h ∣[(4 : ℤ)] realGL g) := by
  unfold atkinSlash
  rw [sqrt_five_zpow]

/-- `U = (1/5) · |_4 W`, the normalized Atkin–Lehner operator for the representative `W`. -/
noncomputable abbrev U (h : ℍ → ℂ) : ℍ → ℂ := atkinSlash 4 5 Wq h

lemma U_add (h₁ h₂ : ℍ → ℂ) : U (h₁ + h₂) = U h₁ + U h₂ := by
  simp only [U, atkin_eq, SlashAction.add_slash, smul_add]

lemma WW : realGL Wq * realGL Wq =
    Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (-5 : ℝ) (by norm_num)) := by
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, W_ent, Matrix.GeneralLinearGroup.coe_scalar]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma slash_WW (h : ℍ → ℂ) :
    h ∣[(4 : ℤ)] (realGL Wq * realGL Wq) = (25 : ℂ) • h := by
  rw [WW]
  set u : ℝˣ := Units.mk0 (-5 : ℝ) (by norm_num) with hu
  have hdet : (Matrix.GeneralLinearGroup.scalar (Fin 2) u).det.val = 25 := by
    rw [Matrix.GeneralLinearGroup.det_scalar]
    norm_num [hu]
  have hu2 : (0 : ℝ) < (u : ℝ) ^ 2 := by rw [hu, Units.val_mk0]; norm_num
  have hσ : ∀ z, σ (Matrix.GeneralLinearGroup.scalar (Fin 2) u) z = z := by
    intro z
    simp [σ, hu2]
  funext τ
  rw [ModularForm.slash_apply, hσ, UpperHalfPlane.glScalar_smul, UpperHalfPlane.denom_scalar, hdet]
  simp only [Pi.smul_apply, smul_eq_mul, hu, Units.val_mk0]
  norm_num <;> ring

lemma U_U (h : ℍ → ℂ) : U (U h) = h := by
  simp only [U, atkin_eq]
  rw [ModularForm.smul_slash, σW, ← SlashAction.slash_mul, slash_WW, smul_smul, smul_smul]
  norm_num

/-- Conjugating `Γ₀(5)` by `W`. -/
lemma conj_W (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 5) :
    ∃ γ' : SL(2, ℤ), γ' ∈ Gamma0 5 ∧
      ((γ' 1 1 : ℤ) : ZMod 5) * ((γ 1 1 : ℤ) : ZMod 5) = 1 ∧
      realGL Wq * Matrix.SpecialLinearGroup.mapGL ℝ γ = Matrix.SpecialLinearGroup.mapGL ℝ γ' * realGL Wq := by
  obtain ⟨c, hc⟩ : (5 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (Gamma0_mem.mp hγ)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  let γ' : SL(2, ℤ) := ⟨!![γ 1 1, -c; -(5 * γ 0 1), γ 0 0], by
    rw [Matrix.det_fin_two_of]
    rw [hc] at hdet
    linear_combination hdet⟩
  have hγ' : (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 1 1, -c; -(5 * γ 0 1), γ 0 0] := rfl
  refine ⟨γ', ?_, ?_, ?_⟩
  · rw [Gamma0_mem]
    show ((-(5 * γ 0 1) : ℤ) : ZMod 5) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-(γ 0 1), by ring⟩
  · show ((γ 0 0 : ℤ) : ZMod 5) * ((γ 1 1 : ℤ) : ZMod 5) = 1
    exact ad_one γ hγ
  · have hcR : ((γ 1 0 : ℤ) : ℝ) = 5 * (c : ℝ) := by exact_mod_cast hc
    ext i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, W_ent,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, hγ',
        Matrix.mul_apply, Fin.sum_univ_two, hcR] <;> ring

/-- Weight 4, holomorphic, bounded at cusps, nebentypus `(·/5)` on `Γ₀(5)`. -/
def Good (h : ℍ → ℂ) : Prop :=
  Good' h ∧ ∀ γ : SL(2, ℤ), γ ∈ Gamma0 5 → h ∣[(4 : ℤ)] γ = (χ5 ((γ 1 1 : ℤ) : ZMod 5) : ℂ) • h

lemma Good.add {h₁ h₂ : ℍ → ℂ} (h1 : Good h₁) (h2 : Good h₂) : Good (h₁ + h₂) := by
  refine ⟨h1.1.add h2.1, fun γ hγ => ?_⟩
  rw [SlashAction.add_slash, h1.2 γ hγ, h2.2 γ hγ, smul_add]

lemma good_F : Good F := ⟨good'_F, F_slash⟩

lemma Good.atk {h : ℍ → ℂ} (hh : Good h) : Good (U h) := by
  refine ⟨⟨?_, fun c hc => ?_⟩, fun γ hγ => ?_⟩
  · simp only [U]; rw [atkin_eq]
    exact (hh.1.1.slash 4 (realGL Wq)).const_smul _
  · simp only [U]; rw [atkin_eq]
    have hb := hh.1.2 (realGL Wq • c) (isCusp_smul c hc Wq)
    exact bdd_smul _ (OnePoint.IsBoundedAt.smul_iff.mp hb)
  · obtain ⟨γ', hγ', hdd, hcomm⟩ := conj_W γ hγ
    have key : (h ∣[(4 : ℤ)] realGL Wq) ∣[(4 : ℤ)] γ =
        (χ5 ((γ' 1 1 : ℤ) : ZMod 5) : ℂ) • (h ∣[(4 : ℤ)] realGL Wq) := by
      change (h ∣[(4 : ℤ)] realGL Wq) ∣[(4 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ) = _
      rw [← SlashAction.slash_mul, hcomm, SlashAction.slash_mul]
      change (h ∣[(4 : ℤ)] γ') ∣[(4 : ℤ)] realGL Wq = _
      rw [hh.2 γ' hγ', ModularForm.smul_slash, σW]
    simp only [U]
    rw [atkin_eq, ModularForm.SL_smul_slash, key, smul_comm, χ5_inv _ _ hdd]

lemma isForm_of_good {h : ℍ → ℂ} (hh : Good h) : IsForm 5 {5} 4 h := by
  refine ⟨hh.1.1, hh.1.2, fun γ hγ => ?_⟩
  rw [hh.2 γ hγ, character_five, jacobi5]

/-! ### `F` is not identically zero: its limit at `i∞` is `2` -/

noncomputable def zz (n : ℕ) : ℍ :=
  ⟨Complex.I * ((n : ℂ) + 1), by
    have : (Complex.I * ((n : ℂ) + 1)).im = (n : ℝ) + 1 := by simp
    rw [this]; positivity⟩

lemma zz_coe (n : ℕ) : ((zz n : ℍ) : ℂ) = Complex.I * ((n : ℂ) + 1) := rfl

lemma zz_mem (n : ℕ) : zz n ∈ verticalStrip 1 1 := by
  rw [mem_verticalStrip_iff]
  have hre : (zz n).re = 0 := by
    change ((zz n : ℍ) : ℂ).re = 0
    rw [zz_coe]; simp
  have him : (zz n).im = (n : ℝ) + 1 := by
    change ((zz n : ℍ) : ℂ).im = _
    rw [zz_coe]; simp
  rw [hre, him]
  constructor
  · simp
  · have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith

noncomputable def limv (x : Fin 2 → ℤ) : ℂ := if x 0 = 0 then ((x 1 : ℤ) : ℂ) ^ (-(4 : ℤ)) else 0

lemma term_tendsto (x : Fin 2 → ℤ) :
    Tendsto (fun n => EisensteinSeries.eisSummand 4 x (zz n)) atTop (𝓝 (limv x)) := by
  by_cases h0 : x 0 = 0
  · have : ∀ n, EisensteinSeries.eisSummand 4 x (zz n) = limv x := by
      intro n
      simp [EisensteinSeries.eisSummand, limv, h0]
    simp_rw [this]
    exact tendsto_const_nhds
  · have hl : limv x = 0 := by simp [limv, h0]
    rw [hl]
    refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hx : (1 : ℝ) ≤ |((x 0 : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |x 0| := Int.one_le_abs h0
      exact_mod_cast this
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    set w : ℂ := ((x 0 : ℤ) : ℂ) * ((zz n : ℍ) : ℂ) + ((x 1 : ℤ) : ℂ) with hw
    have him : w.im = ((x 0 : ℤ) : ℝ) * ((n : ℝ) + 1) := by
      rw [hw, zz_coe]; simp <;> ring
    have hwn : (n : ℝ) + 1 ≤ ‖w‖ := by
      calc (n : ℝ) + 1 ≤ |((x 0 : ℤ) : ℝ)| * ((n : ℝ) + 1) := by nlinarith
        _ = |w.im| := by rw [him, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
        _ ≤ ‖w‖ := Complex.abs_im_le_norm w
    have hw1 : 1 ≤ ‖w‖ := le_trans hn1 hwn
    have he : EisensteinSeries.eisSummand 4 x (zz n) = w ^ (-(4 : ℤ)) := rfl
    rw [he, norm_zpow, _root_.zpow_neg, ← one_div]
    have h4 : ‖w‖ ≤ ‖w‖ ^ (4 : ℤ) := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
      exact le_self_pow₀ hw1 (by norm_num)
    exact one_div_le_one_div_of_le (by linarith) (le_trans hwn h4)

lemma eis_tendsto (a : Fin 2 → ZMod 5) :
    Tendsto (fun n => eisensteinSeries a 4 (zz n)) atTop
      (𝓝 (∑' x : EisensteinSeries.gammaSet 5 1 a, limv x)) := by
  have hk' : (2 : ℝ) < ((4 : ℤ) : ℝ) := by norm_num
  have p_sum : Summable fun x : EisensteinSeries.gammaSet 5 1 a ↦ ‖x.val‖ ^ (-((4 : ℤ) : ℝ)) :=
    (EisensteinSeries.summable_one_div_norm_rpow hk').subtype _
  have hrw : (fun n => eisensteinSeries a 4 (zz n)) =
      fun n => ∑' x : EisensteinSeries.gammaSet 5 1 a, EisensteinSeries.eisSummand 4 x (zz n) :=
    rfl
  rw [hrw]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n (x : EisensteinSeries.gammaSet 5 1 a) => EisensteinSeries.eisSummand 4 x (zz n))
    (g := fun x => limv x)
    (p_sum.mul_left (EisensteinSeries.r ⟨⟨1, 1⟩, one_pos⟩ ^ (-((4 : ℤ) : ℝ))))
    (fun x => term_tendsto x.val) ?_
  refine Eventually.of_forall fun n x => ?_
  simpa only [EisensteinSeries.eisSummand, norm_zpow, ← Real.rpow_intCast, Int.cast_neg] using
    EisensteinSeries.summand_bound_of_mem_verticalStrip (k := ((4 : ℤ) : ℝ)) (by norm_num)
      x.val one_pos (zz_mem n)

lemma gam_x0 (a : Fin 2 → ZMod 5) (x : Fin 2 → ℤ) (hx : x ∈ EisensteinSeries.gammaSet 5 1 a)
    (h0 : x 0 = 0) : (x 1 = 1 ∨ x 1 = -1) ∧ ((x 1 : ℤ) : ZMod 5) = a 1 := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, congrFun h1 1⟩
  rw [h0, Int.gcd_zero_left] at h2
  rcases Int.natAbs_eq_iff.mp h2 with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

/-- The constant term of `E_{(0,y)}`. -/
def L5 (y : ZMod 5) : ℤ := if y = 1 ∨ y = 4 then 1 else 0

lemma lim_val (y : ZMod 5) :
    ∑' x : EisensteinSeries.gammaSet 5 1 (![0, y] : Fin 2 → ZMod 5), limv x = (L5 y : ℂ) := by
  by_cases hy1 : y = 1
  · subst hy1
    have hm : (![0, 1] : Fin 2 → ℤ) ∈ EisensteinSeries.gammaSet 5 1 (![0, 1] : Fin 2 → ZMod 5) := by
      refine ⟨?_, by simp⟩
      funext j
      fin_cases j <;> simp
    rw [tsum_eq_single ⟨_, hm⟩]
    · norm_num [limv, L5]
    · intro x hx
      simp only [limv]
      split_ifs with h0
      · exfalso
        apply hx
        obtain ⟨h1 | h1, h2⟩ := gam_x0 _ _ x.2 h0
        · apply Subtype.ext
          funext j
          fin_cases j <;> simp [h0, h1]
        · rw [h1] at h2
          have : ((-1 : ℤ) : ZMod 5) = 1 := by simpa using h2
          exact absurd this (by decide)
      · rfl
  by_cases hy4 : y = 4
  · subst hy4
    have hm : (![0, -1] : Fin 2 → ℤ) ∈
        EisensteinSeries.gammaSet 5 1 (![0, 4] : Fin 2 → ZMod 5) := by
      refine ⟨?_, by simp⟩
      funext j
      fin_cases j
      · simp
      · show (((-1 : ℤ)) : ZMod 5) = 4
        decide
    rw [tsum_eq_single ⟨_, hm⟩]
    · norm_num [limv, L5]
    · intro x hx
      simp only [limv]
      split_ifs with h0
      · exfalso
        apply hx
        obtain ⟨h1 | h1, h2⟩ := gam_x0 _ _ x.2 h0
        · rw [h1] at h2
          have : ((1 : ℤ) : ZMod 5) = 4 := by simpa using h2
          exact absurd this (by decide)
        · apply Subtype.ext
          funext j
          fin_cases j <;> simp [h0, h1]
      · rfl
  have hz : ∀ x : EisensteinSeries.gammaSet 5 1 (![0, y] : Fin 2 → ZMod 5), limv x = 0 := by
    intro x
    simp only [limv]
    split_ifs with h0
    · exfalso
      obtain ⟨h1 | h1, h2⟩ := gam_x0 _ _ x.2 h0
      · rw [h1] at h2
        have : (1 : ZMod 5) = y := by simpa using h2
        exact hy1 this.symm
      · rw [h1] at h2
        have : ((-1 : ℤ) : ZMod 5) = y := by simpa using h2
        apply hy4
        rw [← this]
        decide
    · rfl
  rw [tsum_congr hz, tsum_zero]
  simp [L5, hy1, hy4]

lemma sum_const : ∑ y : ZMod 5, χ5 y * L5 y = 2 := by
  decide

lemma F_tendsto : Tendsto (fun n => F (zz n)) atTop (𝓝 2) := by
  have h : (fun n => F (zz n)) =
      fun n => ∑ y : ZMod 5, (χ5 y : ℂ) * eisensteinSeries (![0, y] : Fin 2 → ZMod 5) 4 (zz n) := by
    funext n
    simp [F, eis, Finset.sum_apply]
  have h2 : (2 : ℂ) = ∑ y : ZMod 5, (χ5 y : ℂ) * (L5 y : ℂ) := by
    have := congrArg (fun z : ℤ => (z : ℂ)) sum_const
    push_cast at this
    exact this.symm
  rw [h, h2]
  refine tendsto_finsetSum _ (fun y _ => ?_)
  rw [← lim_val y]
  exact (eis_tendsto _).const_mul _

lemma F_ne : F ≠ 0 := by
  intro hF
  have h0 : Tendsto (fun n => F (zz n)) atTop (𝓝 0) := by
    simp only [hF, Pi.zero_apply]
    exact tendsto_const_nhds
  exact two_ne_zero (tendsto_nhds_unique F_tendsto h0)

/-! ### The disproof -/

def γ0 : SL(2, ℤ) := ⟨!![3, 1; 5, 2], by norm_num [Matrix.det_fin_two_of]⟩

lemma γ0_mem : γ0 ∈ Gamma0 5 := by
  rw [Gamma0_mem]
  decide

lemma γ0_coe : (γ0 : Matrix (Fin 2) (Fin 2) ℤ) = !![3, 1; 5, 2] := rfl

lemma W'_eq : realGL W'q = realGL Wq * Matrix.SpecialLinearGroup.mapGL ℝ γ0 := by
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, W'_ent, W_ent, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, γ0_coe]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma fac5 : Factorization {5} 5 := by
  refine ⟨by norm_num, by simp, ?_, ?_⟩
  · intro P hP
    rw [Finset.mem_singleton] at hP
    subst hP
    right; right; right
    exact ⟨by show Nat.Prime 5; norm_num, by norm_num⟩
  · intro P hP Q hQ hne
    rw [Finset.mem_singleton] at hP hQ
    exact absurd (hP.trans hQ.symm) hne

lemma rep_W : IsRepresentative 5 5 Wq := by
  refine ⟨!![0, -1; 5, 0], ?_, ?_, ?_, ?_, ?_⟩
  · rw [Wq_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.det_fin_two_of]
  · simp
  · simp
  · simp

lemma rep_W' : IsRepresentative 5 5 W'q := by
  refine ⟨!![-5, -2; 15, 5], ?_, ?_, ?_, ?_, ?_⟩
  · rw [W'q_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.det_fin_two_of]
  · simp
  · simp
  · norm_num

theorem not_main (H : ∀ (D : ℕ) (ps : Finset ℤ), Factorization ps D →
    ∀ (k : ℤ) (g : ℤ → GL (Fin 2) ℚ),
      (∀ P ∈ ps, IsRepresentative D P.natAbs (g P)) →
    ∀ (δ : ℤ → ℤ), (∀ P ∈ ps, δ P = 1 ∨ δ P = -1) →
    ∀ (f : ℍ → ℂ), IsForm D ps k f →
      ((∀ P ∈ ps, atkinSlash k P.natAbs (g P) f = (δ P : ℂ) • f) ↔
      (∀ P ∈ ps, ∀ n : ℕ, localChar P n = -δ P →
        (UpperHalfPlane.qExpansion 1 f).coeff n = 0))) : False := by
  have key : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ f : ℍ → ℂ, Good f → f ≠ 0 →
      atkinSlash 4 5 Wq f = (ε : ℂ) • f → False := by
    intro ε hε f hf hf0 hU
    have hform := isForm_of_good hf
    have hrep1 : ∀ P ∈ ({5} : Finset ℤ), IsRepresentative 5 P.natAbs ((fun _ => Wq) P) := by
      intro P hP
      rw [Finset.mem_singleton] at hP
      subst hP
      exact rep_W
    have hrep2 : ∀ P ∈ ({5} : Finset ℤ), IsRepresentative 5 P.natAbs ((fun _ => W'q) P) := by
      intro P hP
      rw [Finset.mem_singleton] at hP
      subst hP
      exact rep_W'
    have h1 := H 5 {5} fac5 4 (fun _ => Wq) hrep1 (fun _ => ε) (fun _ _ => hε) f hform
    have h2 := H 5 {5} fac5 4 (fun _ => W'q) hrep2 (fun _ => ε) (fun _ _ => hε) f hform
    have hL1 : ∀ P ∈ ({5} : Finset ℤ),
        atkinSlash 4 P.natAbs ((fun _ => Wq) P) f = (((fun _ => ε) P : ℤ) : ℂ) • f := by
      intro P hP
      rw [Finset.mem_singleton] at hP
      subst hP
      exact hU
    have hL2 : atkinSlash 4 5 W'q f = (ε : ℂ) • f :=
      h2.mpr (h1.mp hL1) 5 (Finset.mem_singleton_self 5)
    have hcalc : atkinSlash 4 5 W'q f = -((ε : ℂ) • f) := by
      rw [atkin_eq, W'_eq, SlashAction.slash_mul]
      rw [show (f ∣[(4 : ℤ)] realGL Wq) ∣[(4 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ0 =
        (f ∣[(4 : ℤ)] realGL Wq) ∣[(4 : ℤ)] γ0 from rfl]
      rw [← ModularForm.SL_smul_slash (4 : ℤ) γ0 (f ∣[(4 : ℤ)] realGL Wq) (1 / 5 : ℂ),
        ← atkin_eq, hU, ModularForm.SL_smul_slash, hf.2 γ0 γ0_mem]
      have hχ : χ5 ((γ0 1 1 : ℤ) : ZMod 5) = -1 := by decide
      rw [hχ]
      simp
    have hneg : (ε : ℂ) • f = -((ε : ℂ) • f) := hL2.symm.trans hcalc
    obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hf0
    have hτ' := congrFun hneg τ
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hτ'
    have hz : (ε : ℂ) * f τ = 0 := by linear_combination (1 / 2 : ℂ) * hτ'
    rcases mul_eq_zero.mp hz with h | h
    · have : ε = 0 := by exact_mod_cast h
      rcases hε with h' | h' <;> omega
    · exact hτ h
  by_cases hsum : F + U F = 0
  · have hUF : U F = -F := by
      rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
      exact hsum
    refine key (-1) (Or.inr rfl) F good_F F_ne ?_
    change U F = _
    rw [hUF]
    simp
  · refine key 1 (Or.inl rfl) (F + U F) (good_F.add good_F.atk) hsum ?_
    change U (F + U F) = _
    rw [U_add, U_U, add_comm]
    simp

end OMA.mo_56242_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56242.main) := fun H => OMA.mo_56242_proof.not_main H
