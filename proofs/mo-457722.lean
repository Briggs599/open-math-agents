import OMAStatements.S_mo_457722
import Mathlib

namespace OMA.mo_457722_proof

open OMA.S_mo_457722 MeasureTheory
open scoped Quaternion ComplexConjugate

noncomputable section


/-! ### Measure-theoretic set-up -/

instance instHaarK : MeasureTheory.Measure.IsHaarMeasure OMA.S_mo_457722.haar :=
  MeasureTheory.Measure.isHaarMeasure_haarMeasure _

instance instProbK : IsProbabilityMeasure OMA.S_mo_457722.haar :=
  ⟨MeasureTheory.Measure.haarMeasure_self⟩

instance instRightK : MeasureTheory.Measure.IsMulRightInvariant OMA.S_mo_457722.haar := by
  constructor
  intro g
  haveI : IsProbabilityMeasure (Measure.map (· * g) OMA.S_mo_457722.haar) :=
    Measure.isProbabilityMeasure_map (continuous_mul_right g).measurable.aemeasurable
  exact MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem integ {f : K → ℂ} (hf : Continuous f) : Integrable f OMA.S_mo_457722.haar :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

/-! ### Complex coordinates on the quaternions -/

def ca (x : ℍ) : ℂ := ⟨x.re, x.imI⟩

def cb (x : ℍ) : ℂ := ⟨x.imJ, x.imK⟩

theorem ca_mul (x y : ℍ) : ca (x * y) = ca x * ca y - cb x * conj (cb y) := by
  apply Complex.ext <;>
    simp [ca, cb, Quaternion.re_mul, Quaternion.imI_mul] <;> ring

theorem cb_mul (x y : ℍ) : cb (x * y) = ca x * cb y + cb x * conj (ca y) := by
  apply Complex.ext <;>
    simp [ca, cb, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem α_mul (g x : K) : α (g * x) = α g * α x - β g * conj (β x) :=
  ca_mul (g : ℍ) (x : ℍ)

theorem β_mul (g x : K) : β (g * x) = α g * β x + β g * conj (α x) :=
  cb_mul (g : ℍ) (x : ℍ)

def qmk (a b : ℂ) : ℍ := QuaternionAlgebra.mk a.re a.im b.re b.im

theorem mk_mem (a b : ℂ) (h : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1) :
    qmk a b ∈ unitary ℍ := by
  have hn : Quaternion.normSq (qmk a b) = 1 := by
    rw [Quaternion.normSq_def']
    exact h
  rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, hn]
  simp

def mkK (a b : ℂ) (h : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1) : K :=
  ⟨qmk a b, mk_mem a b h⟩

theorem α_mkK (a b : ℂ) (h : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1) :
    α (mkK a b h) = a :=
  Complex.ext rfl rfl

theorem β_mkK (a b : ℂ) (h : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1) :
    β (mkK a b h) = b :=
  Complex.ext rfl rfl

theorem normSq_K (q : K) : Quaternion.normSq (q : ℍ) = 1 := by
  have h := (Unitary.mem_iff.mp q.2).1
  rw [Quaternion.star_mul_self] at h
  have h2 := congrArg (fun z : ℍ => z.re) h
  simpa using h2

theorem norm_one (q : K) : α q * conj (α q) + β q * conj (β q) = 1 := by
  have h := normSq_K q
  rw [Quaternion.normSq_def'] at h
  apply Complex.ext <;> simp [α, β] <;> nlinarith [h]

/-! ### Continuity -/

@[fun_prop]
theorem cont_conj_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f) :
    Continuous fun x => conj (f x) :=
  Complex.continuous_conj.comp hf

@[fun_prop]
theorem cont_ofReal_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous fun x => (f x : ℂ) :=
  Complex.continuous_ofReal.comp hf

theorem α_eq' (q : K) : α q = (((q : ℍ).re : ℝ) : ℂ) + (((q : ℍ).imI : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [α]

theorem β_eq' (q : K) : β q = (((q : ℍ).imJ : ℝ) : ℂ) + (((q : ℍ).imK : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [β]

@[fun_prop]
theorem cont_α : Continuous α := by
  have : α = fun q : K => (((q : ℍ).re : ℝ) : ℂ) + (((q : ℍ).imI : ℝ) : ℂ) * Complex.I :=
    funext α_eq'
  rw [this]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_re.comp continuous_subtype_val)).add
    ((Complex.continuous_ofReal.comp
      (Quaternion.continuous_imI.comp continuous_subtype_val)).mul continuous_const)

@[fun_prop]
theorem cont_β : Continuous β := by
  have : β = fun q : K => (((q : ℍ).imJ : ℝ) : ℂ) + (((q : ℍ).imK : ℝ) : ℂ) * Complex.I :=
    funext β_eq'
  rw [this]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_imJ.comp continuous_subtype_val)).add
    ((Complex.continuous_ofReal.comp
      (Quaternion.continuous_imK.comp continuous_subtype_val)).mul continuous_const)

/-! ### Monomials and their moments -/

def mono (p q r s : ℕ) (x : K) : ℂ :=
  α x ^ p * conj (α x) ^ q * β x ^ r * conj (β x) ^ s

@[fun_prop]
theorem cont_mono (p q r s : ℕ) : Continuous (mono p q r s) := by
  unfold mono
  fun_prop

def M (p q r s : ℕ) : ℂ := ∫ x, mono p q r s x ∂OMA.S_mo_457722.haar

/-- A phase that is a nontrivial power of a root of `-1` kills the moment. -/
theorem phase_aux (n d : ℕ) (hd : 0 < d) (X : ℂ)
    (h : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ ^ n * X = ζ ^ (n + d) * X) : X = 0 := by
  obtain ⟨ζ, h1, h2⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ ^ d = -1 := by
    refine ⟨Complex.exp (((Real.pi / d : ℝ) : ℂ) * Complex.I),
      Complex.norm_exp_ofReal_mul_I _, ?_⟩
    rw [← Complex.exp_nat_mul]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hx : (d : ℂ) * (((Real.pi / d : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
      push_cast
      field_simp
    rw [hx, Complex.exp_pi_mul_I]
  have hz : ζ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have h3 := h ζ h1
  rw [pow_add, h2] at h3
  have h4 : ζ ^ n * X = 0 := by linear_combination h3 / 2
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact absurd h5 (pow_ne_zero _ hz)
  · exact h5

theorem phase_zero (m n : ℕ) (X : ℂ)
    (hX : ∀ ζ : ℂ, ‖ζ‖ = 1 → X = ζ ^ m * conj ζ ^ n * X) (hmn : m ≠ n) : X = 0 := by
  have key : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ ^ n * X = ζ ^ m * X := by
    intro ζ hζ
    have hz : conj ζ * ζ = 1 := by
      rw [Complex.conj_mul', hζ]
      simp
    have hzn : conj ζ ^ n * ζ ^ n = 1 := by rw [← mul_pow, hz, one_pow]
    linear_combination ζ ^ n * hX ζ hζ + ζ ^ m * X * hzn
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · apply phase_aux m (n - m) (by omega) X
    intro ζ hζ
    rw [show m + (n - m) = n by omega]
    exact (key ζ hζ).symm
  · apply phase_aux n (m - n) (by omega) X
    intro ζ hζ
    rw [show n + (m - n) = m by omega]
    exact key ζ hζ

theorem unit_sq (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ζ.re ^ 2 + ζ.im ^ 2 + (0 : ℂ).re ^ 2 + (0 : ℂ).im ^ 2 = 1 := by
  have h2 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hζ, one_pow]
  simp only [Complex.zero_re, Complex.zero_im]
  linear_combination h2

def uK (ζ : ℂ) (hζ : ‖ζ‖ = 1) : K := mkK ζ 0 (unit_sq ζ hζ)

theorem mono_left (p q r s : ℕ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (x : K) :
    mono p q r s (uK ζ hζ * x) = (ζ ^ (p + r) * conj ζ ^ (q + s)) * mono p q r s x := by
  have ha : α (uK ζ hζ) = ζ := α_mkK _ _ _
  have hb : β (uK ζ hζ) = 0 := β_mkK _ _ _
  simp only [mono, α_mul, β_mul, ha, hb, zero_mul, sub_zero, add_zero, map_mul]
  ring

theorem mono_right (p q r s : ℕ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (x : K) :
    mono p q r s (x * uK ζ hζ) = (ζ ^ (p + s) * conj ζ ^ (q + r)) * mono p q r s x := by
  have ha : α (uK ζ hζ) = ζ := α_mkK _ _ _
  have hb : β (uK ζ hζ) = 0 := β_mkK _ _ _
  simp only [mono, α_mul, β_mul, ha, hb, map_zero, mul_zero, sub_zero, zero_add, map_mul,
    Complex.conj_conj]
  ring

theorem M_left (p q r s : ℕ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    M p q r s = ζ ^ (p + r) * conj ζ ^ (q + s) * M p q r s := by
  unfold M
  calc ∫ x, mono p q r s x ∂OMA.S_mo_457722.haar = ∫ x, mono p q r s (uK ζ hζ * x) ∂OMA.S_mo_457722.haar :=
        (integral_mul_left_eq_self (fun x => mono p q r s x) (uK ζ hζ)).symm
    _ = ∫ x, (ζ ^ (p + r) * conj ζ ^ (q + s)) * mono p q r s x ∂OMA.S_mo_457722.haar := by
        congr 1
        funext x
        exact mono_left p q r s ζ hζ x
    _ = _ := integral_const_mul _ _

theorem M_right (p q r s : ℕ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    M p q r s = ζ ^ (p + s) * conj ζ ^ (q + r) * M p q r s := by
  unfold M
  calc ∫ x, mono p q r s x ∂OMA.S_mo_457722.haar = ∫ x, mono p q r s (x * uK ζ hζ) ∂OMA.S_mo_457722.haar :=
        (integral_mul_right_eq_self (fun x => mono p q r s x) (uK ζ hζ)).symm
    _ = ∫ x, (ζ ^ (p + s) * conj ζ ^ (q + r)) * mono p q r s x ∂OMA.S_mo_457722.haar := by
        congr 1
        funext x
        exact mono_right p q r s ζ hζ x
    _ = _ := integral_const_mul _ _

theorem M_zero (p q r s : ℕ) (h : p ≠ q ∨ r ≠ s) : M p q r s = 0 := by
  by_contra hne
  have h1 : p + r = q + s := by
    by_contra hc
    exact hne (phase_zero (p + r) (q + s) _ (fun ζ hζ => M_left p q r s ζ hζ) hc)
  have h2 : p + s = q + r := by
    by_contra hc
    exact hne (phase_zero (p + s) (q + r) _ (fun ζ hζ => M_right p q r s ζ hζ) hc)
  omega

theorem M00 : M 0 0 0 0 = 1 := by
  simp [M, mono]

theorem rec1 (a c : ℕ) : M a a c c = M (a + 1) (a + 1) c c + M a a (c + 1) (c + 1) := by
  unfold M
  rw [← integral_add (integ (cont_mono _ _ _ _)) (integ (cont_mono _ _ _ _))]
  congr 1
  funext x
  have h := norm_one x
  simp only [mono]
  linear_combination (-(α x ^ a * conj (α x) ^ a * β x ^ c * conj (β x) ^ c)) * h

/-! ### The rotation argument -/

theorem rot_sq (t : ℝ) :
    ((Real.cos t : ℂ)).re ^ 2 + ((Real.cos t : ℂ)).im ^ 2 + ((Real.sin t : ℂ)).re ^ 2 +
      ((Real.sin t : ℂ)).im ^ 2 = 1 := by
  have := Real.cos_sq_add_sin_sq t
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  linear_combination this

def G (t : ℝ) : K := mkK (Real.cos t) (Real.sin t) (rot_sq t)

def A (t : ℝ) (x : K) : ℂ := (Real.cos t : ℂ) * α x - (Real.sin t : ℂ) * conj (β x)
def Ab (t : ℝ) (x : K) : ℂ := (Real.cos t : ℂ) * conj (α x) - (Real.sin t : ℂ) * β x
def B (t : ℝ) (x : K) : ℂ := (Real.cos t : ℂ) * β x + (Real.sin t : ℂ) * conj (α x)
def Bb (t : ℝ) (x : K) : ℂ := (Real.cos t : ℂ) * conj (β x) + (Real.sin t : ℂ) * α x
def dA (t : ℝ) (x : K) : ℂ := -(Real.sin t : ℂ) * α x - (Real.cos t : ℂ) * conj (β x)
def dAb (t : ℝ) (x : K) : ℂ := -(Real.sin t : ℂ) * conj (α x) - (Real.cos t : ℂ) * β x
def dB (t : ℝ) (x : K) : ℂ := -(Real.sin t : ℂ) * β x + (Real.cos t : ℂ) * conj (α x)
def dBb (t : ℝ) (x : K) : ℂ := -(Real.sin t : ℂ) * conj (β x) + (Real.cos t : ℂ) * α x

def F (a c : ℕ) (t : ℝ) (x : K) : ℂ :=
  A t x ^ (a + 1) * Ab t x ^ a * B t x ^ (c + 1) * Bb t x ^ c

def F' (a c : ℕ) (t : ℝ) (x : K) : ℂ :=
  ((a + 1 : ℕ) : ℂ) * A t x ^ a * dA t x * Ab t x ^ a * B t x ^ (c + 1) * Bb t x ^ c +
  A t x ^ (a + 1) * ((a : ℂ) * Ab t x ^ (a - 1) * dAb t x) * B t x ^ (c + 1) * Bb t x ^ c +
  A t x ^ (a + 1) * Ab t x ^ a * (((c + 1 : ℕ) : ℂ) * B t x ^ c * dB t x) * Bb t x ^ c +
  A t x ^ (a + 1) * Ab t x ^ a * B t x ^ (c + 1) * ((c : ℂ) * Bb t x ^ (c - 1) * dBb t x)

theorem α_G (t : ℝ) (x : K) : α (G t * x) = A t x := by
  rw [α_mul]
  simp only [G, α_mkK, β_mkK, A]

theorem β_G (t : ℝ) (x : K) : β (G t * x) = B t x := by
  rw [β_mul]
  simp only [G, α_mkK, β_mkK, B]

theorem conj_A (t : ℝ) (x : K) : conj (A t x) = Ab t x := by
  simp only [A, Ab, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj]

theorem conj_B (t : ℝ) (x : K) : conj (B t x) = Bb t x := by
  simp only [B, Bb, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]

theorem F_eq (a c : ℕ) (t : ℝ) (x : K) : F a c t x = mono (a + 1) a (c + 1) c (G t * x) := by
  simp only [F, mono, α_G, β_G, conj_A, conj_B]

theorem hcos (t : ℝ) : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin t : ℂ)) t :=
  (Real.hasDerivAt_cos t).ofReal_comp.congr_deriv (Complex.ofReal_neg _)

theorem hsin (t : ℝ) : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos t : ℂ) t :=
  (Real.hasDerivAt_sin t).ofReal_comp

theorem hF (a c : ℕ) (x : K) (t : ℝ) : HasDerivAt (fun t => F a c t x) (F' a c t x) t := by
  have hA : HasDerivAt (fun t => A t x) (dA t x) t :=
    ((hcos t).mul_const (α x)).fun_sub ((hsin t).mul_const (conj (β x)))
  have hAb : HasDerivAt (fun t => Ab t x) (dAb t x) t :=
    ((hcos t).mul_const (conj (α x))).fun_sub ((hsin t).mul_const (β x))
  have hB : HasDerivAt (fun t => B t x) (dB t x) t :=
    ((hcos t).mul_const (β x)).fun_add ((hsin t).mul_const (conj (α x)))
  have hBb : HasDerivAt (fun t => Bb t x) (dBb t x) t :=
    ((hcos t).mul_const (conj (β x))).fun_add ((hsin t).mul_const (α x))
  have h := (((hA.fun_pow (a + 1)).fun_mul (hAb.fun_pow a)).fun_mul
    (hB.fun_pow (c + 1))).fun_mul (hBb.fun_pow c)
  refine h.congr_deriv ?_
  simp only [F', Nat.add_sub_cancel]
  ring

theorem cont_F (a c : ℕ) (t : ℝ) : Continuous (F a c t) := by
  unfold F A Ab B Bb
  fun_prop

theorem cont_F'2 (a c : ℕ) : Continuous (fun p : ℝ × K => F' a c p.1 p.2) := by
  unfold F' A Ab B Bb dA dAb dB dBb
  fun_prop

theorem cont_F'0 (a c : ℕ) : Continuous (F' a c 0) := by
  unfold F' A Ab B Bb dA dAb dB dBb
  fun_prop

theorem F'_zero (a c : ℕ) (x : K) :
    F' a c 0 x = ((c : ℂ) + 1) * mono (a + 1) (a + 1) c c x - ((a : ℂ) + 1) * mono a a (c + 1) (c + 1) x
      - (a : ℂ) * mono (a + 1) (a - 1) (c + 2) c x + (c : ℂ) * mono (a + 2) a (c + 1) (c - 1) x := by
  simp only [F', A, Ab, B, Bb, dA, dAb, dB, dBb, mono, Real.cos_zero, Real.sin_zero,
    Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, sub_zero, add_zero, zero_add,
    neg_zero, zero_sub]
  push_cast
  ring

theorem int_F'0 (a c : ℕ) :
    ∫ x, F' a c 0 x ∂OMA.S_mo_457722.haar = ((c : ℂ) + 1) * M (a + 1) (a + 1) c c - ((a : ℂ) + 1) * M a a (c + 1) (c + 1)
      - (a : ℂ) * M (a + 1) (a - 1) (c + 2) c + (c : ℂ) * M (a + 2) a (c + 1) (c - 1) := by
  have : (fun x => F' a c 0 x) = fun x => ((c : ℂ) + 1) * mono (a + 1) (a + 1) c c x
      - ((a : ℂ) + 1) * mono a a (c + 1) (c + 1) x
      - (a : ℂ) * mono (a + 1) (a - 1) (c + 2) c x + (c : ℂ) * mono (a + 2) a (c + 1) (c - 1) x :=
    funext (F'_zero a c)
  rw [this]
  unfold M
  rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
  all_goals exact integ (by fun_prop)

theorem int_F'0_zero (a c : ℕ) : ∫ x, F' a c 0 x ∂OMA.S_mo_457722.haar = 0 := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_univ : IsCompact (Set.univ : Set K))).exists_bound_of_continuousOn
    (cont_F'2 a c).continuousOn
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := OMA.S_mo_457722.haar) (F := F a c)
    (F' := F' a c) (x₀ := (0 : ℝ)) (bound := fun _ => C)
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.Eventually.of_forall fun t => (cont_F a c t).aestronglyMeasurable)
    (integ (cont_F a c 0)) ((cont_F'0 a c).aestronglyMeasurable)
    (ae_of_all _ fun x t ht => hC (t, x) ⟨Metric.ball_subset_closedBall ht, Set.mem_univ _⟩)
    (integrable_const C) (ae_of_all _ fun x t _ => hF a c x t)
  have hconst : ∀ t : ℝ, ∫ x, F a c t x ∂OMA.S_mo_457722.haar = M (a + 1) a (c + 1) c := by
    intro t
    simp only [F_eq]
    exact integral_mul_left_eq_self (fun x => mono (a + 1) a (c + 1) c x) (G t)
  have hd3 : HasDerivAt (fun _ : ℝ => M (a + 1) a (c + 1) c) (∫ x, F' a c 0 x ∂OMA.S_mo_457722.haar) 0 :=
    hd.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hconst t).symm)
  exact hd3.unique (hasDerivAt_const _ _)

theorem rec2 (a c : ℕ) :
    ((c : ℂ) + 1) * M (a + 1) (a + 1) c c = ((a : ℂ) + 1) * M a a (c + 1) (c + 1) := by
  have h0 := int_F'0_zero a c
  rw [int_F'0] at h0
  have h3 : (a : ℂ) * M (a + 1) (a - 1) (c + 2) c = 0 := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · simp [ha]
    · rw [M_zero _ _ _ _ (Or.inl (by omega)), mul_zero]
  have h4 : (c : ℂ) * M (a + 2) a (c + 1) (c - 1) = 0 := by
    rcases Nat.eq_zero_or_pos c with hc | hc
    · simp [hc]
    · rw [M_zero _ _ _ _ (Or.inr (by omega)), mul_zero]
  linear_combination h0 + h3 - h4

/-! ### Closed form -/

theorem closed (n : ℕ) : ∀ a c : ℕ, a + c = n →
    M a a c c * ((a + c + 1).factorial : ℂ) = (a.factorial : ℂ) * (c.factorial : ℂ) := by
  induction n with
  | zero =>
    intro a c h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := by omega
    rw [M00]
    simp
  | succ n ih =>
    intro a c h
    rcases Nat.eq_zero_or_pos a with ha | ha
    · -- a = 0, c = c' + 1
      subst ha
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have IH := ih 0 c' (by omega)
      have r1 : M 0 0 c' c' = M 1 1 c' c' + M 0 0 (c' + 1) (c' + 1) := rec1 0 c'
      have r2 : ((c' : ℂ) + 1) * M 1 1 c' c' = M 0 0 (c' + 1) (c' + 1) := by
        have := rec2 0 c'
        simpa using this
      have key2 : ((c' : ℂ) + 2) * M 0 0 (c' + 1) (c' + 1) = ((c' : ℂ) + 1) * M 0 0 c' c' := by
        linear_combination -r2 - ((c' : ℂ) + 1) * r1
      rw [show 0 + c' + 1 = c' + 1 by omega, Nat.factorial_succ c'] at IH
      rw [show 0 + (c' + 1) + 1 = (c' + 1) + 1 by omega, Nat.factorial_succ (c' + 1),
        Nat.factorial_succ c']
      push_cast at IH ⊢
      linear_combination ((c' : ℂ) + 1) * (c'.factorial : ℂ) * key2 + ((c' : ℂ) + 1) * IH
    · -- a = a' + 1
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have IH := ih a c (by omega)
      have r1 := rec1 a c
      have r2 := rec2 a c
      have key : ((a : ℂ) + c + 2) * M (a + 1) (a + 1) c c = ((a : ℂ) + 1) * M a a c c := by
        linear_combination r2 - ((a : ℂ) + 1) * r1
      rw [show a + 1 + c + 1 = (a + c + 1) + 1 by omega, Nat.factorial_succ (a + c + 1),
        Nat.factorial_succ a]
      push_cast
      linear_combination ((a + c + 1).factorial : ℂ) * key + ((a : ℂ) + 1) * IH

theorem M_val (a c : ℕ) :
    M a a c c = (a.factorial : ℂ) * (c.factorial : ℂ) / ((a + c + 1).factorial : ℂ) := by
  have hne : ((a + c + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  exact (eq_div_iff hne).mpr (closed (a + c) a c rfl)

/-! ### Assembly -/

def v (x : K) : Fin 4 → ℂ := ![α x, conj (α x), β x, conj (β x)]

theorem prod_eq_mono (e : Fin 4 →₀ ℕ) (x : K) :
    ∏ i, v x i ^ e i = mono (e 0) (e 1) (e 2) (e 3) x := by
  rw [Fin.prod_univ_four]
  simp [v, mono]

theorem moment (e : Fin 4 →₀ ℕ) : ∫ x, ∏ i, v x i ^ e i ∂OMA.S_mo_457722.haar = weight e := by
  rw [show (fun x => ∏ i, v x i ^ e i) = mono (e 0) (e 1) (e 2) (e 3) from
    funext (prod_eq_mono e)]
  change M (e 0) (e 1) (e 2) (e 3) = weight e
  unfold weight
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    rw [← h1, ← h2, M_val]
  · exact M_zero _ _ _ _ (not_and_or.mp h)

theorem phi_eq {n : ℕ} (i j : Fin (n + 1)) (q : K) :
    phi i j q = MvPolynomial.eval (v q) (formalPhi i j) := by
  have hs : ∀ z : ℂ, star z = conj z := fun z => rfl
  unfold phi formalPhi
  rw [← Polynomial.coeff_map]
  congr 1
  simp [v, hs]

theorem main_proof {n₀ n₁ n₂ : ℕ} (i₀ j₀ : Fin (n₀ + 1)) (i₁ j₁ : Fin (n₁ + 1))
    (i₂ j₂ : Fin (n₂ + 1)) :
    (∫ q, phi i₀ j₀ q * phi i₁ j₁ q * phi i₂ j₂ q ∂OMA.S_mo_457722.haar) =
      ∑ e ∈ (formalPhi i₀ j₀ * formalPhi i₁ j₁ * formalPhi i₂ j₂).support,
        (formalPhi i₀ j₀ * formalPhi i₁ j₁ * formalPhi i₂ j₂).coeff e * weight e := by
  set P := formalPhi i₀ j₀ * formalPhi i₁ j₁ * formalPhi i₂ j₂ with hP
  have hpt : ∀ q : K, phi i₀ j₀ q * phi i₁ j₁ q * phi i₂ j₂ q =
      ∑ e ∈ P.support, P.coeff e * ∏ i, v q i ^ e i := by
    intro q
    rw [phi_eq, phi_eq, phi_eq, ← map_mul, ← map_mul, MvPolynomial.eval_eq', hP]
  have hint : ∀ e : Fin 4 →₀ ℕ, Integrable (fun q => P.coeff e * ∏ i, v q i ^ e i) OMA.S_mo_457722.haar := by
    intro e
    have : (fun q => P.coeff e * ∏ i, v q i ^ e i) =
        fun q => P.coeff e * mono (e 0) (e 1) (e 2) (e 3) q :=
      funext fun q => by rw [prod_eq_mono]
    rw [this]
    exact (integ (cont_mono _ _ _ _)).const_mul _
  calc ∫ q, phi i₀ j₀ q * phi i₁ j₁ q * phi i₂ j₂ q ∂OMA.S_mo_457722.haar
      = ∫ q, ∑ e ∈ P.support, P.coeff e * ∏ i, v q i ^ e i ∂OMA.S_mo_457722.haar := by
        congr 1
        funext q
        exact hpt q
    _ = ∑ e ∈ P.support, ∫ q, P.coeff e * ∏ i, v q i ^ e i ∂OMA.S_mo_457722.haar :=
        integral_finsetSum _ (fun e _ => hint e)
    _ = ∑ e ∈ P.support, P.coeff e * weight e :=
        Finset.sum_congr rfl fun e _ => by rw [integral_const_mul, moment]

end

end OMA.mo_457722_proof

theorem OMA.solution : type_of% @OMA.S_mo_457722.main := by
  intro n₀ n₁ n₂ i₀ j₀ i₁ j₁ i₂ j₂
  exact OMA.mo_457722_proof.main_proof i₀ j₀ i₁ j₁ i₂ j₂
