import OMAStatements.S_mo_298470
import Mathlib

namespace OMA.Mult
open MeasureTheory FourierTransform Set Filter
open scoped SchwartzMap Topology ENNReal Convolution ComplexConjugate

/-! ### Plancherel for functions in `L¹ ∩ L²` -/

theorem flip1 {g φ : ℝ → ℂ} (hg : Integrable g) (hφ : Integrable φ) :
    ∫ ξ, 𝓕 g ξ * φ ξ = ∫ x, g x * 𝓕 φ x := by
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
    (L := innerₗ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner hg hφ
  have e : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    ext
    simp
  rw [e] at h
  exact h

theorem four_cont {φ : ℝ → ℂ} (h : Integrable φ) : Continuous (𝓕 φ) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ) (μ := volume)
    Real.continuous_fourierChar continuous_inner h

theorem ae_four {φ : ℝ → ℂ} (h1 : Integrable φ) (h2 : MemLp φ 2 volume) :
    ∀ᵐ x, 𝓕 φ x = (𝓕 (h2.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) x := by
  refine ae_eq_of_integral_contDiff_smul_eq (four_cont h1).locallyIntegrable
    ((Lp.memLp _).locallyIntegrable one_le_two) ?_
  intro g hg hs
  have hs' : HasCompactSupport (fun x : ℝ => (g x : ℂ)) :=
    hs.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  let G : 𝓢(ℝ, ℂ) := hs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hG : ∀ x, G x = (g x : ℂ) := fun _ => rfl
  have a := congrArg (fun T : 𝓢'(ℝ, ℂ) => T G) (Lp.fourier_toTemperedDistribution_eq (h2.toLp φ))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at a
  have b : ∫ x, (𝓕 G) x • (h2.toLp φ : ℝ → ℂ) x = ∫ x, 𝓕 (G : ℝ → ℂ) x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
    rfl
  have c := flip1 G.integrable h1
  have d1 : ∫ x, g x • 𝓕 φ x = ∫ x, G x * 𝓕 φ x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show g x • 𝓕 φ x = (g x : ℂ) * 𝓕 φ x
    exact Complex.real_smul
  have d2 : ∫ x, g x • (𝓕 (h2.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) x =
      ∫ x, G x • (𝓕 (h2.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show g x • (𝓕 (h2.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) x =
      (g x : ℂ) * (𝓕 (h2.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) x
    exact Complex.real_smul
  rw [d1, d2, ← a, b, c]

theorem four_mem {φ : ℝ → ℂ} (h1 : Integrable φ) (h2 : MemLp φ 2 volume) :
    MemLp (𝓕 φ) 2 volume :=
  (memLp_congr_ae (ae_four h1 h2)).2 (Lp.memLp _)

theorem pl {φ ψ : ℝ → ℂ} (h1 : Integrable φ) (h2 : MemLp φ 2 volume)
    (k1 : Integrable ψ) (k2 : MemLp ψ 2 volume) :
    ∫ x, 𝓕 φ x * conj (𝓕 ψ x) = ∫ x, φ x * conj (ψ x) := by
  have e := Lp.inner_fourier_eq (k2.toLp ψ) (h2.toLp φ)
  rw [L2.inner_def, L2.inner_def] at e
  have e1 : ∫ x, 𝓕 φ x * conj (𝓕 ψ x) = ∫ x, inner ℂ
      ((𝓕 (k2.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) x)
      ((𝓕 (h2.toLp φ) : Lp ℂ 2 (volume : Measure ℝ)) x) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_four h1 h2, ae_four k1 k2] with x a b
    rw [a, b]
    exact (RCLike.inner_apply _ _).symm
  have e2 : ∫ x, φ x * conj (ψ x) = ∫ x, inner ℂ ((k2.toLp ψ : ℝ → ℂ) x) ((h2.toLp φ : ℝ → ℂ) x) := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp, k2.coeFn_toLp] with x a b
    rw [a, b]
    exact (RCLike.inner_apply _ _).symm
  rw [e1, e2, e]

/-- integrable and bounded -/
def Nice (φ : ℝ → ℂ) : Prop := Integrable φ volume ∧ ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C

theorem Nice.mem2 {φ : ℝ → ℂ} (h : Nice φ) : MemLp φ 2 volume := by
  obtain ⟨h1, C, hC⟩ := h
  rw [memLp_two_iff_integrable_sq_norm h1.1]
  refine (h1.norm.const_mul C).mono' (h1.1.norm.pow 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem finv_mem {φ : ℝ → ℂ} (h : Nice φ) : MemLp (𝓕⁻ φ) 2 volume := by
  have h1 := (four_mem h.1 h.mem2).comp_measurePreserving (Measure.measurePreserving_neg volume)
  have h2 : 𝓕⁻ φ = 𝓕 φ ∘ Neg.neg := by
    funext x
    exact Real.fourierInv_eq_fourier_neg φ x
  rw [h2]
  exact h1

theorem finv_cont {φ : ℝ → ℂ} (h : Nice φ) : Continuous (𝓕⁻ φ) := by
  have h2 : 𝓕⁻ φ = 𝓕 φ ∘ Neg.neg := by
    funext x
    exact Real.fourierInv_eq_fourier_neg φ x
  rw [h2]
  exact (four_cont h.1).comp continuous_neg

theorem plinv {φ ψ : ℝ → ℂ} (h : Nice φ) (k : Nice ψ) :
    ∫ x, 𝓕⁻ φ x * conj (𝓕⁻ ψ x) = ∫ x, φ x * conj (ψ x) := by
  rw [← pl h.1 h.mem2 k.1 k.mem2,
    ← integral_neg_eq_self (fun x => 𝓕 φ x * conj (𝓕 ψ x)) volume]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show 𝓕⁻ φ x * conj (𝓕⁻ ψ x) = 𝓕 φ (-x) * conj (𝓕 ψ (-x))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]

theorem finv_int (φ : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ φ x = ∫ v : ℝ, Complex.exp ((2 * Real.pi * v * x : ℝ) * Complex.I) * φ v := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  show Complex.exp ((-2 * Real.pi * v * -x : ℝ) * Complex.I) * φ v = _
  rw [show -2 * Real.pi * v * -x = 2 * Real.pi * v * x by ring]

theorem norm_e (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I r

theorem finv_bdd {φ : ℝ → ℂ} (x : ℝ) : ‖𝓕⁻ φ x‖ ≤ ∫ v, ‖φ v‖ := by
  rw [finv_int]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  show ‖Complex.exp ((2 * Real.pi * v * x : ℝ) * Complex.I) * φ v‖ = ‖φ v‖
  rw [norm_mul, norm_e, one_mul]

/-! ### Algebra of nice functions -/

theorem Nice.mul_bdd {a b : ℝ → ℂ} (ha : Nice a) (hb : AEStronglyMeasurable b volume)
    (hC : ∃ C : ℝ, ∀ x, ‖b x‖ ≤ C) : Nice (fun x => b x * a x) := by
  obtain ⟨h1, A, hA⟩ := ha
  obtain ⟨C, hC⟩ := hC
  refine ⟨h1.bdd_mul hb (ae_of_all _ hC), C * A, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC x) (hA x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem Nice.sum {ι : Type*} {s : Finset ι} {a : ι → ℝ → ℂ} (h : ∀ i ∈ s, Nice (a i)) :
    Nice (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, 0, fun x => ?_⟩
    · simpa using (integrable_zero ℝ ℂ (volume : Measure ℝ))
    · simp
  | insert i s hi ih =>
    obtain ⟨h1, A, hA⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨h2, B, hB⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have e : (fun x => ∑ j ∈ insert i s, a j x) = fun x => a i x + ∑ j ∈ s, a j x := by
      funext x
      rw [Finset.sum_insert hi]
    rw [e]
    exact ⟨h1.add h2, A + B, fun x => (norm_add_le _ _).trans (add_le_add (hA x) (hB x))⟩

theorem Nice.conv {a b : ℝ → ℂ} (ha : Nice a) (hb : Nice b) :
    Nice (a ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] b) := by
  obtain ⟨h1, A, hA⟩ := ha
  obtain ⟨h2, B, hB⟩ := hb
  refine ⟨h1.integrable_convolution _ h2, ∫ t, ‖a t‖ * B, fun x => ?_⟩
  rw [convolution_def]
  refine norm_integral_le_of_norm_le (h1.norm.mul_const B) (ae_of_all _ fun t => ?_)
  show ‖a t * b (x - t)‖ ≤ ‖a t‖ * B
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem finv_conv {a b : ℝ → ℂ} (ha : Integrable a) (hb : Integrable b) (x : ℝ) :
    𝓕⁻ (a ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] b) x = 𝓕⁻ a x * 𝓕⁻ b x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_mul_convolution_eq ha hb _

theorem conv_supp {a b : ℝ → ℂ} {ξ : ℝ}
    (h : (a ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] b) ξ ≠ 0) :
    ∃ t, a t ≠ 0 ∧ b (ξ - t) ≠ 0 := by
  by_contra hc
  refine h ?_
  rw [convolution_def]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  show a t * b (ξ - t) = 0
  by_contra h0
  exact hc ⟨t, left_ne_zero_of_mul h0, right_ne_zero_of_mul h0⟩

/-- Products of inverse transforms are orthogonal if the sums of the frequencies differ. -/
theorem orth {a b c d : ℝ → ℂ} (ha : Nice a) (hb : Nice b) (hc : Nice c) (hd : Nice d)
    (hs : ∀ s t u v, a s ≠ 0 → b t ≠ 0 → c u ≠ 0 → d v ≠ 0 → s + t ≠ u + v) :
    ∫ x, (𝓕⁻ a x * 𝓕⁻ b x) * conj (𝓕⁻ c x * 𝓕⁻ d x) = 0 := by
  have h := plinv (ha.conv hb) (hc.conv hd)
  have h1 : ∫ x, (𝓕⁻ a x * 𝓕⁻ b x) * conj (𝓕⁻ c x * 𝓕⁻ d x) =
      ∫ x, 𝓕⁻ (a ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] b) x *
        conj (𝓕⁻ (c ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] d) x) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (𝓕⁻ a x * 𝓕⁻ b x) * conj (𝓕⁻ c x * 𝓕⁻ d x) = _
    rw [← finv_conv ha.1 hb.1, ← finv_conv hc.1 hd.1]
  rw [h1, h]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ξ => ?_)
  show (a ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] b) ξ *
    conj ((c ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] d) ξ) = 0
  by_contra h0
  obtain ⟨s, hs1, hs2⟩ := conv_supp (left_ne_zero_of_mul h0)
  have h2 : (c ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] d) ξ ≠ 0 := by
    intro h3
    rw [h3, map_zero, mul_zero] at h0
    exact h0 rfl
  obtain ⟨u, hu1, hu2⟩ := conv_supp h2
  exact hs s (ξ - s) u (ξ - u) hs1 hs2 hu1 hu2 (by ring)

/-! ### Space side -/

/-- continuous, bounded, square integrable -/
def Good (f : ℝ → ℂ) : Prop :=
  Continuous f ∧ (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧ Integrable (fun x => ‖f x‖ ^ 2) volume

theorem good_finv {φ : ℝ → ℂ} (h : Nice φ) : Good (𝓕⁻ φ) :=
  ⟨finv_cont h, ⟨_, finv_bdd⟩,
    (memLp_two_iff_integrable_sq_norm (finv_cont h).aestronglyMeasurable).1 (finv_mem h)⟩

theorem good_four {f a b c : ℝ → ℂ} (hf : Good f) (ha : Good a) (hb : Good b) (hc : Good c) :
    Integrable (fun x => (f x * a x) * conj (b x * c x)) volume := by
  obtain ⟨f1, _, f3⟩ := hf
  obtain ⟨a1, _, a3⟩ := ha
  obtain ⟨b1, ⟨B, hB⟩, _⟩ := hb
  obtain ⟨c1, ⟨C, hC⟩, _⟩ := hc
  refine ((f3.add a3).const_mul (B * C)).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((f1.mul a1).mul (Complex.continuous_conj.comp (b1.mul c1))).aestronglyMeasurable
  · show ‖(f x * a x) * conj (b x * c x)‖ ≤ B * C * (‖f x‖ ^ 2 + ‖a x‖ ^ 2)
    rw [norm_mul, RCLike.norm_conj, norm_mul, norm_mul]
    have h1 : ‖f x‖ * ‖a x‖ ≤ ‖f x‖ ^ 2 + ‖a x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f x‖ - ‖a x‖), sq_nonneg (‖f x‖), sq_nonneg (‖a x‖)]
    have h2 : ‖b x‖ * ‖c x‖ ≤ B * C :=
      mul_le_mul (hB x) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))
    have h3 : 0 ≤ B * C := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h2
    calc ‖f x‖ * ‖a x‖ * (‖b x‖ * ‖c x‖)
        ≤ (‖f x‖ ^ 2 + ‖a x‖ ^ 2) * (B * C) :=
          mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = B * C * (‖f x‖ ^ 2 + ‖a x‖ ^ 2) := mul_comm _ _

theorem good_norm4 {f a : ℝ → ℂ} (hf : Good f) (ha : Good a) :
    Integrable (fun x => ‖f x‖ ^ 2 * ‖a x‖ ^ 2) volume := by
  refine (good_four hf ha hf ha).norm.congr (ae_of_all _ fun x => ?_)
  show ‖(f x * a x) * conj (f x * a x)‖ = ‖f x‖ ^ 2 * ‖a x‖ ^ 2
  rw [norm_mul, RCLike.norm_conj, norm_mul]
  ring

theorem Good.add {f a : ℝ → ℂ} (hf : Good f) (ha : Good a) : Good (fun x => f x + a x) := by
  obtain ⟨f1, ⟨F, hF⟩, f3⟩ := hf
  obtain ⟨a1, ⟨A, hA⟩, a3⟩ := ha
  refine ⟨f1.add a1, ⟨F + A, fun x => (norm_add_le _ _).trans (add_le_add (hF x) (hA x))⟩, ?_⟩
  refine ((f3.add a3).const_mul 2).mono' ((f1.add a1).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  show ‖‖f x + a x‖ ^ 2‖ ≤ 2 * (‖f x‖ ^ 2 + ‖a x‖ ^ 2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := norm_add_le (f x) (a x)
  have h0 := norm_nonneg (f x + a x)
  nlinarith [sq_nonneg (‖f x‖ - ‖a x‖)]

theorem ptw (g h : ℂ) :
    ‖g‖ ^ 4 ≤ 8 * ‖g + h‖ ^ 4 + 4 * ((g * g) * conj (h * h)).re := by
  have e : ∀ z : ℂ, ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by
    intro z
    have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← this]; ring
  rw [e, e]
  obtain ⟨a, b⟩ := g
  obtain ⟨c, d⟩ := h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  have hY : 0 ≤ (a + c) ^ 2 + (b + d) ^ 2 := by positivity
  nlinarith [sq_nonneg (a ^ 2 + b ^ 2 - 2 * ((a + c) ^ 2 + (b + d) ^ 2)),
    sq_nonneg (c ^ 2 + d ^ 2 - 2 * ((a + c) ^ 2 + (b + d) ^ 2)),
    mul_nonneg hY hY, sq_nonneg (c ^ 2 + d ^ 2)]

/-- The Cotlar type bound. -/
theorem cotlar {A B : ℝ → ℂ} (hA : Nice A) (hB : Nice B)
    (hs : ∀ s t u v, A s ≠ 0 → A t ≠ 0 → B u ≠ 0 → B v ≠ 0 → s + t ≠ u + v) :
    ∫ x, ‖𝓕⁻ A x‖ ^ 4 ≤ 8 * ∫ x, ‖𝓕⁻ A x + 𝓕⁻ B x‖ ^ 4 := by
  have gA := good_finv hA
  have gB := good_finv hB
  have gS := gA.add gB
  have i4 : ∀ {f : ℝ → ℂ}, Good f → Integrable (fun x => ‖f x‖ ^ 4) volume := by
    intro f hf
    refine (good_norm4 hf hf).congr (ae_of_all _ fun x => ?_)
    show ‖f x‖ ^ 2 * ‖f x‖ ^ 2 = ‖f x‖ ^ 4
    ring
  have hi := good_four gA gA gB gB
  have hre : Integrable (fun x => ((𝓕⁻ A x * 𝓕⁻ A x) * conj (𝓕⁻ B x * 𝓕⁻ B x)).re) volume :=
    hi.re
  have h0 : ∫ x, ((𝓕⁻ A x * 𝓕⁻ A x) * conj (𝓕⁻ B x * 𝓕⁻ B x)).re = 0 := by
    have h1 := orth hA hA hB hB hs
    have h2 := integral_re hi
    rw [h1] at h2
    simpa using h2
  have hle : ∫ x, ‖𝓕⁻ A x‖ ^ 4 ≤ ∫ x, (8 * ‖𝓕⁻ A x + 𝓕⁻ B x‖ ^ 4 +
      4 * ((𝓕⁻ A x * 𝓕⁻ A x) * conj (𝓕⁻ B x * 𝓕⁻ B x)).re) :=
    integral_mono (i4 gA) (((i4 gS).const_mul 8).add (hre.const_mul 4)) fun x => ptw _ _
  rw [integral_add ((i4 gS).const_mul 8) (hre.const_mul 4), integral_const_mul,
    integral_const_mul] at hle
  linarith

/-! ### Convolution formulas -/

theorem flipinv {g φ : ℝ → ℂ} (hg : Integrable g) (hφ : Integrable φ) :
    ∫ ξ, 𝓕⁻ g ξ * φ ξ = ∫ x, g x * 𝓕⁻ φ x := by
  have h := flip1 hg (φ := fun x => φ (-x)) hφ.comp_neg
  rw [← Real.fourierInv_eq_fourier_comp_neg φ] at h
  rw [← h, ← integral_neg_eq_self (fun x => 𝓕 g x * φ (-x)) volume]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show 𝓕⁻ g x * φ x = 𝓕 g (-x) * φ (- -x)
  rw [neg_neg, Real.fourierInv_eq_fourier_neg]

theorem mulfour {b f : ℝ → ℂ} (hb : Integrable b) (hf : Integrable f) (x : ℝ) :
    𝓕⁻ (fun ξ => b ξ * 𝓕 f ξ) x = ∫ y, 𝓕⁻ b y * f (x - y) := by
  have hc : Continuous (fun v : ℝ => Complex.exp ((2 * Real.pi * v * x : ℝ) * Complex.I)) := by
    fun_prop
  have hg : Integrable (fun v : ℝ => Complex.exp ((2 * Real.pi * v * x : ℝ) * Complex.I) * b v) :=
    hb.bdd_mul (c := 1) hc.aestronglyMeasurable (ae_of_all _ fun v => (norm_e _).le)
  have h1 := flip1 hg hf
  have h2 : ∀ y, 𝓕 (fun v : ℝ => Complex.exp ((2 * Real.pi * v * x : ℝ) * Complex.I) * b v) y =
      𝓕⁻ b (x - y) := by
    intro y
    rw [Real.fourier_real_eq_integral_exp_smul, finv_int]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    show Complex.exp ((-2 * Real.pi * v * y : ℝ) * Complex.I) *
      (Complex.exp ((2 * Real.pi * v * x : ℝ) * Complex.I) * b v) =
      Complex.exp ((2 * Real.pi * v * (x - y) : ℝ) * Complex.I) * b v
    rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show -2 * Real.pi * v * y + 2 * Real.pi * v * x = 2 * Real.pi * v * (x - y) by ring]
  rw [finv_int]
  calc ∫ v : ℝ, Complex.exp ((2 * Real.pi * v * x : ℝ) * Complex.I) * (b v * 𝓕 f v)
      = ∫ v : ℝ, (Complex.exp ((2 * Real.pi * v * x : ℝ) * Complex.I) * b v) * 𝓕 f v :=
        integral_congr_ae (ae_of_all _ fun v => (mul_assoc _ _ _).symm)
    _ = ∫ y, 𝓕⁻ b (x - y) * f y := by
        rw [← h1]
        exact integral_congr_ae (ae_of_all _ fun y => congrArg (· * f y) (h2 y))
    _ = ∫ y, 𝓕⁻ b y * f (x - y) := by
        rw [← integral_sub_left_eq_self (fun y => 𝓕⁻ b y * f (x - y)) volume x]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        show 𝓕⁻ b (x - y) * f y = 𝓕⁻ b (x - y) * f (x - (x - y))
        rw [sub_sub_cancel]

theorem norm_pl {φ : ℝ → ℂ} (h : Nice φ) : ∫ x, ‖𝓕⁻ φ x‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 := by
  have e : ∀ g : ℝ → ℂ, ∫ x, g x * conj (g x) = ((∫ x, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    intro g
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show g x * conj (g x) = ((‖g x‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 := plinv h h
  rw [e, e] at h1
  exact_mod_cast h1

/-- Cauchy-Schwarz with a weight -/
theorem cs {X : Type*} [MeasurableSpace X] {μ : Measure X} (w g : X → ℝ) {K : ℝ} (hK : 0 < K)
    (hw : ∫ x, w x ∂μ = K) (h0 : ∀ x, 0 ≤ w x) (i0 : Integrable w μ)
    (i1 : Integrable (fun x => w x * g x) μ) (i2 : Integrable (fun x => w x * g x ^ 2) μ) :
    (∫ x, w x * g x ∂μ) ^ 2 ≤ K * ∫ x, w x * g x ^ 2 ∂μ := by
  set S := ∫ x, w x * g x ∂μ with hS
  have h1 : 0 ≤ ∫ x, w x * (K * g x - S) ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (h0 x) (sq_nonneg _)
  have h2 : ∫ x, w x * (K * g x - S) ^ 2 ∂μ =
      ∫ x, (K ^ 2 * (w x * g x ^ 2) - (2 * K * S) * (w x * g x) + S ^ 2 * w x) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show w x * (K * g x - S) ^ 2 = _
    ring
  have i3 : Integrable (fun x => K ^ 2 * (w x * g x ^ 2) - (2 * K * S) * (w x * g x)) μ :=
    (i2.const_mul _).sub (i1.const_mul _)
  rw [h2, integral_add i3 (i0.const_mul _),
    integral_sub (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hw, ← hS] at h1
  have h3 : 0 ≤ K * (K * ∫ x, w x * g x ^ 2 ∂μ - S ^ 2) := by
    calc (0 : ℝ) ≤ _ := h1
      _ = _ := by ring
  have h4 := nonneg_of_mul_nonneg_right h3 hK
  linarith

/-! ### Cells -/

noncomputable def θ : ℝ → ℂ := indicator (Icc (-1) 1) fun _ => 1
noncomputable def χ (c : ℝ) : ℝ → ℂ := indicator (Ioc c (c + 1)) fun _ => 1

theorem nice_ind {s : Set ℝ} (hs : MeasurableSet s) (hv : volume s < ⊤) :
    Nice (indicator s fun _ => (1 : ℂ)) := by
  refine ⟨(integrable_indicator_iff hs).2 (integrableOn_const hv.ne), 1, fun x => ?_⟩
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, norm_one]
  · rw [indicator_of_notMem hx, norm_zero]
    exact zero_le_one

theorem nice_θ : Nice θ := nice_ind measurableSet_Icc measure_Icc_lt_top
theorem nice_χ (c : ℝ) : Nice (χ c) := nice_ind measurableSet_Ioc measure_Ioc_lt_top

/-- trapezoid equal to `1` on `[c, c+1]`, supported in `[c-1, c+2]` -/
noncomputable def bb (c : ℝ) : ℝ → ℂ := χ c ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] θ

theorem nice_bb (c : ℝ) : Nice (bb c) := (nice_χ c).conv nice_θ

theorem bb_supp {c ξ : ℝ} (h : bb c ξ ≠ 0) : c - 1 ≤ ξ ∧ ξ ≤ c + 2 := by
  obtain ⟨t, h1, h2⟩ := conv_supp h
  have h3 : t ∈ Ioc c (c + 1) := by
    by_contra h
    exact h1 (indicator_of_notMem h _)
  have h4 : ξ - t ∈ Icc (-1 : ℝ) 1 := by
    by_contra h
    exact h2 (indicator_of_notMem h _)
  constructor
  · linarith [h3.1, h4.1]
  · linarith [h3.2, h4.2]

theorem bb_one {c ξ : ℝ} (h1 : c ≤ ξ) (h2 : ξ ≤ c + 1) : bb c ξ = 1 := by
  rw [bb, convolution_def]
  have e : ∫ t, (ContinuousLinearMap.mul ℂ ℂ) (χ c t) (θ (ξ - t)) =
      ∫ t in Ioc c (c + 1), (1 : ℂ) := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show χ c t * θ (ξ - t) = indicator (Ioc c (c + 1)) (fun _ => (1 : ℂ)) t
    by_cases ht : t ∈ Ioc c (c + 1)
    · have h3 : ξ - t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [χ, θ, indicator_of_mem ht, indicator_of_mem h3, one_mul]
    · rw [χ, indicator_of_notMem ht, zero_mul]
  rw [e, setIntegral_const, Real.volume_real_Ioc]
  simp

section
variable {f : ℝ → ℂ}

noncomputable def uu (f : ℝ → ℂ) (x y : ℝ) : ℂ := 𝓕⁻ θ y * f (x - y)

theorem Nice.sub_left (hf : Nice f) (x : ℝ) : Nice (fun y => f (x - y)) :=
  ⟨hf.1.comp_sub_left x, hf.2.imp fun _ h y => h (x - y)⟩

theorem nice_uu (hf : Nice f) (x : ℝ) : Nice (uu f x) :=
  (hf.sub_left x).mul_bdd (finv_cont nice_θ).aestronglyMeasurable ⟨_, finv_bdd⟩

theorem cell_eq (hf : Nice f) (c x : ℝ) :
    𝓕⁻ (fun ξ => bb c ξ * 𝓕 f ξ) x = ∫ t in Ioc c (c + 1), 𝓕⁻ (uu f x) t := by
  rw [mulfour (nice_bb c).1 hf.1 x]
  have h1 := flipinv (nice_χ c).1 (nice_uu hf x).1
  have h2 : ∫ y, 𝓕⁻ (bb c) y * f (x - y) = ∫ y, 𝓕⁻ (χ c) y * uu f x y := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show 𝓕⁻ (bb c) y * f (x - y) = 𝓕⁻ (χ c) y * (𝓕⁻ θ y * f (x - y))
    rw [bb, finv_conv (nice_χ c).1 nice_θ.1, mul_assoc]
  rw [h2, h1, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show χ c t * 𝓕⁻ (uu f x) t = indicator (Ioc c (c + 1)) (𝓕⁻ (uu f x)) t
  by_cases ht : t ∈ Ioc c (c + 1)
  · rw [χ, indicator_of_mem ht, indicator_of_mem ht, one_mul]
  · rw [χ, indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]

theorem cell_sq (hf : Nice f) (c x : ℝ) :
    ‖𝓕⁻ (fun ξ => bb c ξ * 𝓕 f ξ) x‖ ^ 2 ≤ ∫ t in Ioc c (c + 1), ‖𝓕⁻ (uu f x) t‖ ^ 2 := by
  rw [cell_eq hf]
  obtain ⟨g1, ⟨C, hC⟩, g3⟩ := good_finv (nice_uu hf x)
  have hcomp : IsCompact (Icc c (c + 1)) := isCompact_Icc
  have i1 : IntegrableOn (fun t => ‖𝓕⁻ (uu f x) t‖) (Ioc c (c + 1)) volume :=
    (g1.norm.continuousOn.integrableOn_compact hcomp).mono_set Ioc_subset_Icc_self
  have i2 : IntegrableOn (fun t => ‖𝓕⁻ (uu f x) t‖ ^ 2) (Ioc c (c + 1)) volume :=
    g3.integrableOn
  have h1 := norm_integral_le_integral_norm (μ := volume.restrict (Ioc c (c + 1))) (𝓕⁻ (uu f x))
  have h2 := cs (μ := volume.restrict (Ioc c (c + 1))) (fun _ => (1 : ℝ))
    (fun t => ‖𝓕⁻ (uu f x) t‖) (K := 1) one_pos
    (by rw [setIntegral_const, Real.volume_real_Ioc]; simp) (fun _ => zero_le_one)
    (integrableOn_const measure_Ioc_lt_top.ne)
    (by simpa [IntegrableOn] using i1) (by simpa [IntegrableOn] using i2)
  simp only [one_mul] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

theorem cells_sq (hf : Nice f) (c : ℕ → ℝ) (hc : ∀ j k, j < k → c j + 1 ≤ c k) (N : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range N, ‖𝓕⁻ (fun ξ => bb (c k) ξ * 𝓕 f ξ) x‖ ^ 2 ≤
      ∫ y, ‖𝓕⁻ θ y‖ ^ 2 * ‖f (x - y)‖ ^ 2 := by
  have g3 := (good_finv (nice_uu hf x)).2.2
  calc ∑ k ∈ Finset.range N, ‖𝓕⁻ (fun ξ => bb (c k) ξ * 𝓕 f ξ) x‖ ^ 2
      ≤ ∑ k ∈ Finset.range N, ∫ t in Ioc (c k) (c k + 1), ‖𝓕⁻ (uu f x) t‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => cell_sq hf (c k) x
    _ = ∫ t in ⋃ k ∈ Finset.range N, Ioc (c k) (c k + 1), ‖𝓕⁻ (uu f x) t‖ ^ 2 := by
        refine (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) ?_
          (fun _ _ => g3.integrableOn)).symm
        intro j _ k _ hjk
        refine Set.disjoint_left.2 fun t h1 h2 => ?_
        rcases lt_or_gt_of_ne hjk with h | h
        · linarith [hc _ _ h, h1.2, h2.1]
        · linarith [hc _ _ h, h1.1, h2.2]
    _ ≤ ∫ t, ‖𝓕⁻ (uu f x) t‖ ^ 2 :=
        setIntegral_le_integral g3 (ae_of_all _ fun t => sq_nonneg _)
    _ = ∫ y, ‖uu f x y‖ ^ 2 := norm_pl (nice_uu hf x)
    _ = ∫ y, ‖𝓕⁻ θ y‖ ^ 2 * ‖f (x - y)‖ ^ 2 := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        show ‖𝓕⁻ θ y * f (x - y)‖ ^ 2 = _
        rw [norm_mul, mul_pow]

theorem theta_two : ∫ y, ‖𝓕⁻ θ y‖ ^ 2 = 2 := by
  rw [norm_pl nice_θ]
  have e : ∫ x, ‖θ x‖ ^ 2 = ∫ x in Icc (-1 : ℝ) 1, (1 : ℝ) := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show ‖θ t‖ ^ 2 = indicator (Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ)) t
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · rw [θ, indicator_of_mem ht, indicator_of_mem ht, norm_one, one_pow]
    · rw [θ, indicator_of_notMem ht, indicator_of_notMem ht, norm_zero, zero_pow two_ne_zero]
  rw [e, setIntegral_const, Real.volume_real_Icc]
  norm_num

/-- The square function bound. -/
theorem square_fn (hf : Nice f) (c : ℕ → ℝ) (hc : ∀ j k, j < k → c j + 1 ≤ c k) (N : ℕ) :
    ∫ x, (∑ k ∈ Finset.range N, ‖𝓕⁻ (fun ξ => bb (c k) ξ * 𝓕 f ξ) x‖ ^ 2) ^ 2 ≤
      4 * ∫ x, ‖f x‖ ^ 4 := by
  have g3 := (good_finv nice_θ).2.2
  obtain ⟨F, hF⟩ := hf.2
  have hm : AEStronglyMeasurable f volume := hf.1.1
  have i2 : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hm).1 hf.mem2
  have i4 : Integrable (fun x => ‖f x‖ ^ 4) volume := by
    refine (i2.const_mul (F ^ 2)).mono' (hm.norm.pow 4) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖f x‖ ^ 2 ≤ F ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hF x) 2
    calc ‖f x‖ ^ 4 = ‖f x‖ ^ 2 * ‖f x‖ ^ 2 := by ring
      _ ≤ F ^ 2 * ‖f x‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  set κ : ℝ → ℝ := fun y => ‖𝓕⁻ θ y‖ ^ 2 with hκ
  have hconv : Integrable (κ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun x => ‖f x‖ ^ 4) volume :=
    g3.integrable_convolution _ i4
  have hsub : ∀ (x : ℝ) (n : ℕ), 1 ≤ n → Integrable (fun y => κ y * ‖f (x - y)‖ ^ (2 * n)) volume := by
    intro x n hn
    have hm' : AEStronglyMeasurable (fun y => f (x - y)) volume := (hf.sub_left x).1.1
    refine (g3.const_mul (F ^ (2 * n))).mono' (g3.1.mul (hm'.norm.pow _)) (ae_of_all _ fun y => ?_)
    show ‖κ y * ‖f (x - y)‖ ^ (2 * n)‖ ≤ F ^ (2 * n) * κ y
    rw [Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF _) _) (sq_nonneg _)
  have hpt : ∀ x, (∑ k ∈ Finset.range N, ‖𝓕⁻ (fun ξ => bb (c k) ξ * 𝓕 f ξ) x‖ ^ 2) ^ 2 ≤
      2 * (κ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun x => ‖f x‖ ^ 4) x := by
    intro x
    have h1 := cells_sq hf c hc N x
    have h2 := cs (μ := volume) κ (fun y => ‖f (x - y)‖ ^ 2) (K := 2) two_pos theta_two
      (fun y => sq_nonneg _) g3 (hsub x 1 le_rfl) (by
        refine (hsub x 2 one_le_two).congr (ae_of_all _ fun y => ?_)
        show κ y * ‖f (x - y)‖ ^ (2 * 2) = κ y * (‖f (x - y)‖ ^ 2) ^ 2
        ring)
    have h3 : ∫ y, κ y * (‖f (x - y)‖ ^ 2) ^ 2 =
        (κ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun x => ‖f x‖ ^ 4) x := by
      rw [convolution_def]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      show κ y * (‖f (x - y)‖ ^ 2) ^ 2 = κ y * ‖f (x - y)‖ ^ 4
      ring
    rw [h3] at h2
    exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h1 2).trans h2
  have h5 := integral_mono_of_nonneg (μ := volume)
    (ae_of_all _ fun x => sq_nonneg
      (∑ k ∈ Finset.range N, ‖𝓕⁻ (fun ξ => bb (c k) ξ * 𝓕 f ξ) x‖ ^ 2))
    (hconv.const_mul 2) (ae_of_all _ hpt)
  refine h5.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_convolution _ g3 i4]
  show 2 * ((∫ y, κ y) * ∫ x, ‖f x‖ ^ 4) = _
  rw [show ∫ y, κ y = 2 from theta_two]
  ring

end

/-! ### The centres `100 * 4^k` -/

noncomputable def cc (k : ℕ) : ℝ := 100 * 4 ^ k

theorem p4aux {j k l m : ℕ} (hjk : j ≤ k) (hlm : l ≤ m) (h : 4 ^ j + 4 ^ k = 4 ^ l + 4 ^ m) :
    j = l ∧ k = m := by
  have key : ∀ a b c d : ℕ, a ≤ b → b < d → 4 ^ a + 4 ^ b < 4 ^ c + 4 ^ d := by
    intro a b c d hab hbd
    have h1 : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab
    have h2 : 4 ^ (b + 1) ≤ 4 ^ d := Nat.pow_le_pow_right (by norm_num) hbd
    have h3 : 0 < 4 ^ b := Nat.pow_pos (by norm_num)
    have h4 : 0 < 4 ^ c := Nat.pow_pos (by norm_num)
    rw [pow_succ] at h2
    omega
  have hkm : k = m := by
    rcases lt_trichotomy k m with h1 | h1 | h1
    · exact absurd h (key j k l m hjk h1).ne
    · exact h1
    · exact absurd h.symm (key l m j k hlm h1).ne
  subst hkm
  have h5 : 4 ^ j = 4 ^ l := by omega
  exact ⟨Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num)) h5, rfl⟩

theorem p4 {j k l m : ℕ} (h : 4 ^ j + 4 ^ k = 4 ^ l + 4 ^ m) :
    (l = j ∧ m = k) ∨ (l = k ∧ m = j) := by
  rcases le_total j k with h1 | h1 <;> rcases le_total l m with h2 | h2
  · obtain ⟨a, b⟩ := p4aux h1 h2 h
    exact Or.inl ⟨a.symm, b.symm⟩
  · obtain ⟨a, b⟩ := p4aux h1 h2 (by omega)
    exact Or.inr ⟨b.symm, a.symm⟩
  · obtain ⟨a, b⟩ := p4aux h1 h2 (by omega)
    exact Or.inr ⟨a.symm, b.symm⟩
  · obtain ⟨a, b⟩ := p4aux h1 h2 (by omega)
    exact Or.inl ⟨b.symm, a.symm⟩

theorem cell_sum {j k l m : ℕ} {s t u v : ℝ} (hs : cc j - 1 ≤ s ∧ s ≤ cc j + 2)
    (ht : cc k - 1 ≤ t ∧ t ≤ cc k + 2) (hu : cc l - 1 ≤ u ∧ u ≤ cc l + 2)
    (hv : cc m - 1 ≤ v ∧ v ≤ cc m + 2) (h : s + t = u + v) :
    (l = j ∧ m = k) ∨ (l = k ∧ m = j) := by
  refine p4 ?_
  unfold cc at hs ht hu hv
  have h1 : (100 * (4 ^ j + 4 ^ k) : ℝ) - 100 * (4 ^ l + 4 ^ m) ≤ 6 := by
    linarith [hs.1, ht.1, hu.2, hv.2]
  have h2 : (100 * (4 ^ l + 4 ^ m) : ℝ) - 100 * (4 ^ j + 4 ^ k) ≤ 6 := by
    linarith [hs.2, ht.2, hu.1, hv.1]
  rcases lt_trichotomy (4 ^ j + 4 ^ k : ℕ) (4 ^ l + 4 ^ m) with h3 | h3 | h3
  · have h4 : ((4 ^ j + 4 ^ k : ℕ) : ℝ) + 1 ≤ ((4 ^ l + 4 ^ m : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  · exact h3
  · have h4 : ((4 ^ l + 4 ^ m : ℕ) : ℝ) + 1 ≤ ((4 ^ j + 4 ^ k : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith

theorem cc_gap (j k : ℕ) (h : j < k) : cc j + 1 ≤ cc k := by
  unfold cc
  have h2 : (4 : ℝ) ^ (j + 1) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) h
  have h3 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  rw [pow_succ] at h2
  linarith

/-! ### Fourth moments of lacunary sums -/

theorem four_sum (N : ℕ) (a : ℕ → ℝ → ℂ) (ha : ∀ k, Nice (a k))
    (hs : ∀ k ξ, a k ξ ≠ 0 → cc k - 1 ≤ ξ ∧ ξ ≤ cc k + 2) :
    ∫ x, ‖∑ k ∈ Finset.range N, 𝓕⁻ (a k) x‖ ^ 4 ≤
      2 * ∫ x, (∑ k ∈ Finset.range N, ‖𝓕⁻ (a k) x‖ ^ 2) ^ 2 := by
  set G : ℕ → ℝ → ℂ := fun k => 𝓕⁻ (a k) with hG
  have gG : ∀ k, Good (G k) := fun k => good_finv (ha k)
  set P : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N with hP
  have e1 : ∀ x, ‖∑ k ∈ Finset.range N, G k x‖ ^ 4 =
      ∑ p ∈ P, ∑ q ∈ P, ((G p.1 x * G p.2 x) * conj (G q.1 x * G q.2 x)).re := by
    intro x
    have h1 : (∑ k ∈ Finset.range N, G k x) * (∑ k ∈ Finset.range N, G k x) =
        ∑ p ∈ P, G p.1 x * G p.2 x := by
      rw [Finset.sum_mul_sum, hP, Finset.sum_product]
    have h2 : ∀ z : ℂ, ‖z‖ ^ 4 = ((z * z) * conj (z * z)).re := by
      intro z
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul]
      ring
    rw [h2, h1, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ => Complex.re_sum _ _
  have e2 : ∀ x, (∑ k ∈ Finset.range N, ‖G k x‖ ^ 2) ^ 2 =
      ∑ p ∈ P, ‖G p.1 x‖ ^ 2 * ‖G p.2 x‖ ^ 2 := by
    intro x
    rw [sq, Finset.sum_mul_sum, hP, Finset.sum_product]
  have i1 : ∀ p q : ℕ × ℕ, Integrable
      (fun x => ((G p.1 x * G p.2 x) * conj (G q.1 x * G q.2 x)).re) volume := fun p q =>
    (good_four (gG p.1) (gG p.2) (gG q.1) (gG q.2)).re
  have i2 : ∀ p : ℕ × ℕ, Integrable (fun x => ‖G p.1 x‖ ^ 2 * ‖G p.2 x‖ ^ 2) volume := fun p =>
    good_norm4 (gG p.1) (gG p.2)
  set I : ℕ × ℕ → ℝ := fun p => ∫ x, ‖G p.1 x‖ ^ 2 * ‖G p.2 x‖ ^ 2 with hI
  have hI0 : ∀ p, 0 ≤ I p := fun p =>
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have key : ∀ p q : ℕ × ℕ, ∫ x, ((G p.1 x * G p.2 x) * conj (G q.1 x * G q.2 x)).re ≤
      (if q = p then I p else 0) + (if q = p.swap then I p else 0) := by
    intro p q
    have hsame : (∀ x, G q.1 x * G q.2 x = G p.1 x * G p.2 x) →
        ∫ x, ((G p.1 x * G p.2 x) * conj (G q.1 x * G q.2 x)).re = I p := by
      intro h
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show ((G p.1 x * G p.2 x) * conj (G q.1 x * G q.2 x)).re = ‖G p.1 x‖ ^ 2 * ‖G p.2 x‖ ^ 2
      rw [h x, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
    by_cases h1 : q = p
    · rw [hsame fun x => by rw [h1], if_pos h1]
      have : 0 ≤ (if q = p.swap then I p else 0) := by
        split_ifs
        · exact hI0 p
        · exact le_rfl
      linarith
    · by_cases h2 : q = p.swap
      · rw [hsame fun x => by rw [h2]; exact mul_comm _ _, if_neg h1, if_pos h2, zero_add]
      · rw [if_neg h1, if_neg h2, add_zero]
        have h3 := orth (ha p.1) (ha p.2) (ha q.1) (ha q.2) (by
          intro s t u v h4 h5 h6 h7 h8
          rcases cell_sum (hs _ _ h4) (hs _ _ h5) (hs _ _ h6) (hs _ _ h7) h8 with h9 | h9
          · exact h1 (Prod.ext h9.1 h9.2)
          · exact h2 (Prod.ext h9.1 h9.2))
        have h4 := integral_re (good_four (gG p.1) (gG p.2) (gG q.1) (gG q.2))
        rw [h3] at h4
        have h5 : ∫ x, ((G p.1 x * G p.2 x) * conj (G q.1 x * G q.2 x)).re = 0 := by
          simpa using h4
        exact h5.le
  calc ∫ x, ‖∑ k ∈ Finset.range N, G k x‖ ^ 4
      = ∫ x, ∑ p ∈ P, ∑ q ∈ P, ((G p.1 x * G p.2 x) * conj (G q.1 x * G q.2 x)).re :=
        integral_congr_ae (ae_of_all _ e1)
    _ = ∑ p ∈ P, ∑ q ∈ P, ∫ x, ((G p.1 x * G p.2 x) * conj (G q.1 x * G q.2 x)).re := by
        rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => i1 p q]
        exact Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun q _ => i1 p q
    _ ≤ ∑ p ∈ P, 2 * I p := by
        refine Finset.sum_le_sum fun p _ => ?_
        refine (Finset.sum_le_sum fun q _ => key p q).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        have h0 := hI0 p
        split_ifs <;> linarith
    _ = 2 * ∫ x, (∑ k ∈ Finset.range N, ‖G k x‖ ^ 2) ^ 2 := by
        rw [← Finset.mul_sum, integral_congr_ae (ae_of_all _ e2),
          integral_finsetSum _ fun p _ => i2 p]

/-! ### The truncated multiplier -/

theorem finv_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ → ℂ) (h : ∀ i ∈ s, Integrable (a i))
    (x : ℝ) : 𝓕⁻ (fun ξ => ∑ i ∈ s, a i ξ) x = ∑ i ∈ s, 𝓕⁻ (a i) x := by
  have hc : Continuous (fun v : ℝ => Complex.exp ((2 * Real.pi * v * x : ℝ) * Complex.I)) := by
    fun_prop
  rw [finv_int]
  have e : ∀ i ∈ s, 𝓕⁻ (a i) x =
      ∫ v : ℝ, Complex.exp ((2 * Real.pi * v * x : ℝ) * Complex.I) * a i v :=
    fun i _ => finv_int _ _
  rw [Finset.sum_congr rfl e, ← integral_finsetSum s fun i hi =>
    (h i hi).bdd_mul (c := 1) hc.aestronglyMeasurable (ae_of_all _ fun v => (norm_e _).le)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  exact Finset.mul_sum _ _ _

theorem finv_add {a b : ℝ → ℂ} (ha : Integrable a) (hb : Integrable b) (x : ℝ) :
    𝓕⁻ (fun ξ => a ξ + b ξ) x = 𝓕⁻ a x + 𝓕⁻ b x := by
  have h := finv_sum Finset.univ (fun i : Bool => if i then a else b)
    (by intro i _; cases i <;> simpa) x
  simpa using h

theorem finv_sub {a b : ℝ → ℂ} (ha : Integrable a) (hb : Integrable b) (x : ℝ) :
    𝓕⁻ (fun ξ => a ξ - b ξ) x = 𝓕⁻ a x - 𝓕⁻ b x := by
  have h := finv_add (ha.sub hb) hb x
  have e : (fun ξ => (a - b) ξ + b ξ) = a := by
    funext ξ
    show a ξ - b ξ + b ξ = a ξ
    ring
  rw [e] at h
  rw [h]
  show _ = 𝓕⁻ (fun ξ => a ξ - b ξ) x + 𝓕⁻ b x - 𝓕⁻ b x
  ring

theorem Nice.ind {a : ℝ → ℂ} (ha : Nice a) {s : Set ℝ} (hs : MeasurableSet s) :
    Nice (indicator s a) := by
  obtain ⟨h1, A, hA⟩ := ha
  exact ⟨h1.indicator hs, A, fun x => (norm_indicator_le_norm_self a x).trans (hA x)⟩

section
variable {f : ℝ → ℂ}

/-- the cells with everything left of the thresholds `cc k + τ k` cut off -/
noncomputable def cut (f : ℝ → ℂ) (τ : ℕ → ℝ) (N : ℕ) (ξ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, indicator (Ici (cc k + τ k)) (fun ξ => bb (cc k) ξ * 𝓕 f ξ) ξ

theorem nice_cell (hF : Nice (𝓕 f)) (c : ℝ) : Nice (fun ξ => bb c ξ * 𝓕 f ξ) :=
  hF.mul_bdd (nice_bb c).1.1 (nice_bb c).2

theorem nice_cut (hF : Nice (𝓕 f)) (τ : ℕ → ℝ) (N : ℕ) : Nice (cut f τ N) :=
  Nice.sum fun k _ => (nice_cell hF (cc k)).ind measurableSet_Ici

theorem cut_bound (hf : Nice f) (hF : Nice (𝓕 f)) (τ : ℕ → ℝ) (N : ℕ) :
    ∫ x, ‖𝓕⁻ (cut f τ N) x‖ ^ 4 ≤ 64 * ∫ x, ‖f x‖ ^ 4 := by
  set a : ℕ → ℝ → ℂ := fun k ξ => bb (cc k) ξ * 𝓕 f ξ with ha
  have na : ∀ k, Nice (a k) := fun k => nice_cell hF (cc k)
  have sa : ∀ k ξ, a k ξ ≠ 0 → cc k - 1 ≤ ξ ∧ ξ ≤ cc k + 2 := fun k ξ h =>
    bb_supp (left_ne_zero_of_mul h)
  set B : ℝ → ℂ := fun ξ => ∑ k ∈ Finset.range N, indicator (Iio (cc k + τ k)) (a k) ξ with hB
  have nB : Nice B := Nice.sum fun k _ => (na k).ind measurableSet_Iio
  have nA : Nice (cut f τ N) := nice_cut hF τ N
  have hA1 : ∀ s, cut f τ N s ≠ 0 → ∃ k, cc k + τ k ≤ s ∧ (cc k - 1 ≤ s ∧ s ≤ cc k + 2) := by
    intro s hs
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have h1 : s ∈ Ici (cc k + τ k) := by
      by_contra h
      exact hk (indicator_of_notMem h _)
    have h2 : a k s ≠ 0 := by
      rw [indicator_of_mem h1] at hk
      exact hk
    exact ⟨k, h1, sa k s h2⟩
  have hB1 : ∀ s, B s ≠ 0 → ∃ k, s < cc k + τ k ∧ (cc k - 1 ≤ s ∧ s ≤ cc k + 2) := by
    intro s hs
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have h1 : s ∈ Iio (cc k + τ k) := by
      by_contra h
      exact hk (indicator_of_notMem h _)
    have h2 : a k s ≠ 0 := by
      rw [indicator_of_mem h1] at hk
      exact hk
    exact ⟨k, h1, sa k s h2⟩
  have h1 := cotlar nA nB (by
    intro s t u v hs ht hu hv h
    obtain ⟨j, j1, j2⟩ := hA1 s hs
    obtain ⟨k, k1, k2⟩ := hA1 t ht
    obtain ⟨l, l1, l2⟩ := hB1 u hu
    obtain ⟨m, m1, m2⟩ := hB1 v hv
    rcases cell_sum j2 k2 l2 m2 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at l1
      rw [h2] at m1
      linarith
    · rw [h1] at l1
      rw [h2] at m1
      linarith)
  have e : ∀ x, 𝓕⁻ (cut f τ N) x + 𝓕⁻ B x = ∑ k ∈ Finset.range N, 𝓕⁻ (a k) x := by
    intro x
    rw [← finv_add nA.1 nB.1, ← finv_sum _ _ fun k _ => (na k).1]
    refine congrArg (fun F : ℝ → ℂ => (𝓕⁻ F : ℝ → ℂ) x) (funext fun ξ => ?_)
    show (∑ k ∈ Finset.range N, indicator (Ici (cc k + τ k)) (a k) ξ) +
      (∑ k ∈ Finset.range N, indicator (Iio (cc k + τ k)) (a k) ξ) = _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : cc k + τ k ≤ ξ
    · rw [indicator_of_mem (show ξ ∈ Ici (cc k + τ k) from h),
        indicator_of_notMem (show ξ ∉ Iio (cc k + τ k) from not_lt.2 h), add_zero]
    · rw [indicator_of_notMem (show ξ ∉ Ici (cc k + τ k) from h),
        indicator_of_mem (show ξ ∈ Iio (cc k + τ k) from not_le.1 h), zero_add]
  have e' : ∫ x, ‖𝓕⁻ (cut f τ N) x + 𝓕⁻ B x‖ ^ 4 =
      ∫ x, ‖∑ k ∈ Finset.range N, 𝓕⁻ (a k) x‖ ^ 4 :=
    integral_congr_ae (ae_of_all _ fun x => by
      show ‖𝓕⁻ (cut f τ N) x + 𝓕⁻ B x‖ ^ 4 = _
      rw [e x])
  rw [e'] at h1
  have h2 := four_sum N a na sa
  have h3 : ∫ x, (∑ k ∈ Finset.range N, ‖𝓕⁻ (a k) x‖ ^ 2) ^ 2 ≤ 4 * ∫ x, ‖f x‖ ^ 4 :=
    square_fn hf cc cc_gap N
  linarith

/-- the intervals of the set `M` -/
def J (k : ℕ) : Set ℝ := Ico (cc k) (cc k + (1 / 4) ^ k)

noncomputable def trunc (f : ℝ → ℂ) (N : ℕ) (ξ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, indicator (J k) (𝓕 f) ξ

theorem trunc_eq (N : ℕ) (ξ : ℝ) :
    trunc f N ξ = cut f (fun _ => 0) N ξ - cut f (fun k => (1 / 4) ^ k) N ξ := by
  rw [trunc, cut, cut, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : (0 : ℝ) < (1 / 4) ^ k := by positivity
  have h1 : ((1 : ℝ) / 4) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [add_zero]
  by_cases ha : cc k ≤ ξ
  · rw [indicator_of_mem (show ξ ∈ Ici (cc k) from ha)]
    by_cases hb : cc k + (1 / 4) ^ k ≤ ξ
    · rw [indicator_of_mem (show ξ ∈ Ici (cc k + (1 / 4) ^ k) from hb),
        indicator_of_notMem (show ξ ∉ J k from fun h => not_lt.2 hb h.2), sub_self]
    · rw [indicator_of_notMem (show ξ ∉ Ici (cc k + (1 / 4) ^ k) from hb),
        indicator_of_mem (show ξ ∈ J k from ⟨ha, not_le.1 hb⟩),
        bb_one ha (by linarith [not_le.1 hb]), one_mul, sub_zero]
  · have hb : ¬ cc k + (1 / 4) ^ k ≤ ξ := fun h => ha (by linarith)
    rw [indicator_of_notMem (show ξ ∉ Ici (cc k) from ha),
      indicator_of_notMem (show ξ ∉ Ici (cc k + (1 / 4) ^ k) from hb),
      indicator_of_notMem (show ξ ∉ J k from fun h => ha h.1), sub_zero]

theorem trunc_bound (hf : Nice f) (hF : Nice (𝓕 f)) (N : ℕ) :
    ∫ x, ‖𝓕⁻ (trunc f N) x‖ ^ 4 ≤ 1024 * ∫ x, ‖f x‖ ^ 4 := by
  set p := 𝓕⁻ (cut f (fun _ => 0) N) with hp
  set q := 𝓕⁻ (cut f (fun k => (1 / 4) ^ k) N) with hq
  have n1 := nice_cut hF (fun _ => 0) N
  have n2 := nice_cut hF (fun k => (1 / 4) ^ k) N
  have e : ∀ x, 𝓕⁻ (trunc f N) x = p x - q x := by
    intro x
    rw [show trunc f N = fun ξ => cut f (fun _ => 0) N ξ - cut f (fun k => (1 / 4) ^ k) N ξ from
      funext fun ξ => trunc_eq N ξ, finv_sub n1.1 n2.1]
  have i4 : ∀ {g : ℝ → ℂ}, Good g → Integrable (fun x => ‖g x‖ ^ 4) volume := by
    intro g hg
    refine (good_norm4 hg hg).congr (ae_of_all _ fun x => ?_)
    show ‖g x‖ ^ 2 * ‖g x‖ ^ 2 = ‖g x‖ ^ 4
    ring
  have ip := i4 (good_finv n1)
  have iq := i4 (good_finv n2)
  have h1 := cut_bound hf hF (fun _ => 0) N
  have h2 := cut_bound hf hF (fun k => (1 / 4) ^ k) N
  have h3 : ∫ x, ‖𝓕⁻ (trunc f N) x‖ ^ 4 ≤ ∫ x, 8 * (‖p x‖ ^ 4 + ‖q x‖ ^ 4) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
      ((ip.add iq).const_mul 8) (ae_of_all _ fun x => ?_)
    show ‖𝓕⁻ (trunc f N) x‖ ^ 4 ≤ 8 * (‖p x‖ ^ 4 + ‖q x‖ ^ 4)
    rw [e x]
    have h4 := norm_sub_le (p x) (q x)
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 4
    refine h5.trans ?_
    have := sq_nonneg (‖p x‖ - ‖q x‖)
    have h6 : (‖p x‖ + ‖q x‖) ^ 2 ≤ 2 * (‖p x‖ ^ 2 + ‖q x‖ ^ 2) := by nlinarith
    have h7 := pow_le_pow_left₀ (sq_nonneg _) h6 2
    nlinarith [sq_nonneg (‖p x‖ ^ 2 - ‖q x‖ ^ 2)]
  rw [integral_const_mul, integral_add ip iq] at h3
  linarith

end

/-! ### The set `M` -/

def M : Set ℝ := ⋃ k, J k

theorem measurable_J (k : ℕ) : MeasurableSet (J k) := measurableSet_Ico

theorem measurable_M : MeasurableSet M := MeasurableSet.iUnion measurable_J

theorem J_disj {j k : ℕ} {ξ : ℝ} (h1 : ξ ∈ J j) (h2 : ξ ∈ J k) : j = k := by
  have key : ∀ a b : ℕ, a < b → ξ ∈ J a → ξ ∈ J b → False := by
    intro a b hab ha hb
    have h3 := cc_gap a b hab
    have h4 : ((1 : ℝ) / 4) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [ha.2, hb.1]
  rcases lt_trichotomy j k with h | h | h
  · exact (key j k h h1 h2).elim
  · exact h
  · exact (key k j h h2 h1).elim

theorem sum_ind (g : ℝ → ℂ) (N : ℕ) (ξ : ℝ) :
    ∑ k ∈ Finset.range N, indicator (J k) g ξ = 0 ∨
      (ξ ∈ M ∧ ∑ k ∈ Finset.range N, indicator (J k) g ξ = g ξ) := by
  by_cases h : ∃ k ∈ Finset.range N, ξ ∈ J k
  · obtain ⟨k, hk, hkξ⟩ := h
    refine Or.inr ⟨mem_iUnion.2 ⟨k, hkξ⟩, ?_⟩
    rw [Finset.sum_eq_single k, indicator_of_mem hkξ]
    · intro j _ hj
      exact indicator_of_notMem (fun h => hj (J_disj h hkξ)) _
    · intro h
      exact absurd hk h
  · refine Or.inl (Finset.sum_eq_zero fun k hk => ?_)
    exact indicator_of_notMem (fun h' => h ⟨k, hk, h'⟩) _

theorem sum_ind_tendsto (g : ℝ → ℂ) (ξ : ℝ) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, indicator (J k) g ξ) atTop
      (𝓝 (indicator M g ξ)) := by
  by_cases h : ξ ∈ M
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    rw [indicator_of_mem h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with N hN
    rw [Finset.sum_eq_single k, indicator_of_mem hk]
    · intro j _ hj
      exact indicator_of_notMem (fun h => hj (J_disj h hk)) _
    · intro h
      exact absurd (Finset.mem_range.2 hN) h
  · rw [indicator_of_notMem h]
    refine tendsto_const_nhds.congr fun N => ?_
    rcases sum_ind g N ξ with h1 | h1
    · exact h1.symm
    · exact absurd h1.1 h

theorem sum_ind_norm (g : ℝ → ℂ) (N : ℕ) (ξ : ℝ) :
    ‖∑ k ∈ Finset.range N, indicator (J k) g ξ‖ ≤ ‖indicator M g ξ‖ := by
  rcases sum_ind g N ξ with h | ⟨h1, h2⟩
  · rw [h, norm_zero]
    exact norm_nonneg _
  · rw [h2, indicator_of_mem h1]

/-- pointwise convergence of the truncated multipliers -/
theorem finv_tendsto {g : ℝ → ℂ} (hg : Integrable (indicator M g))
    (hm : ∀ k, Integrable (indicator (J k) g)) (x : ℝ) :
    Tendsto (fun N => 𝓕⁻ (fun ξ => ∑ k ∈ Finset.range N, indicator (J k) g ξ) x) atTop
      (𝓝 (𝓕⁻ (indicator M g) x)) := by
  have hc : Continuous (fun v : ℝ => Complex.exp ((2 * Real.pi * v * x : ℝ) * Complex.I)) := by
    fun_prop
  simp only [finv_int]
  refine tendsto_integral_of_dominated_convergence (fun v => ‖indicator M g v‖) ?_ hg.norm ?_ ?_
  · intro N
    exact hc.aestronglyMeasurable.mul (integrable_finsetSum _ fun k _ => hm k).1
  · intro N
    refine ae_of_all _ fun v => ?_
    rw [norm_mul, norm_e, one_mul]
    exact sum_ind_norm g N v
  · exact ae_of_all _ fun v => (sum_ind_tendsto g v).const_mul _

/-! ### Condition 1 and 2 -/

theorem vol_J (k : ℕ) : volume (J k) = ENNReal.ofReal ((1 / 4) ^ k) := by
  rw [J, Real.volume_Ico, add_sub_cancel_left]

theorem vol_J_pos (k : ℕ) : 0 < volume (J k) := by
  rw [vol_J, ENNReal.ofReal_pos]
  positivity

theorem vol_M_lt : volume M < ⊤ := by
  have hs : Summable (fun k : ℕ => ((1 : ℝ) / 4) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc volume M ≤ ∑' k, volume (J k) := measure_iUnion_le _
    _ = ∑' k : ℕ, ENNReal.ofReal ((1 / 4) ^ k) := tsum_congr vol_J
    _ = ENNReal.ofReal (∑' k : ℕ, (1 / 4) ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem vol_M_pos : 0 < volume M := (vol_J_pos 0).trans_le (measure_mono (subset_iUnion J 0))

theorem M_unbdd (r : ℝ) : 0 < volume (M \ Icc (-r) r) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 4)
  refine (vol_J_pos k).trans_le (measure_mono fun ξ hξ => ⟨mem_iUnion.2 ⟨k, hξ⟩, fun h => ?_⟩)
  have h1 : cc k ≤ ξ := hξ.1
  have h2 : (0 : ℝ) < 4 ^ k := by positivity
  unfold cc at h1
  linarith [h.2]

/-! ### Condition 3 -/

theorem eLp4 {g : ℝ → ℂ} (hm : AEStronglyMeasurable g volume)
    (hg : Integrable (fun x => ‖g x‖ ^ 4) volume) :
    eLpNorm g 4 volume = (ENNReal.ofReal (∫ x, ‖g x‖ ^ 4)) ^ (1 / 4 : ℝ) := by
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), h4,
    ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun x => by positivity)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact_mod_cast ENNReal.rpow_natCast ‖g x‖ₑ 4

theorem nice_int4 {g : ℝ → ℂ} (hg : Nice g) : Integrable (fun x => ‖g x‖ ^ 4) volume := by
  obtain ⟨F, hF⟩ := hg.2
  have hm := hg.1.1
  refine (hg.1.norm.const_mul (F ^ 3)).mono' (hm.norm.pow 4) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖g x‖ ^ 4 = ‖g x‖ ^ 3 * ‖g x‖ := by ring
    _ ≤ F ^ 3 * ‖g x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF x) 3) (norm_nonneg _)

theorem good_int4 {g : ℝ → ℂ} (hg : Good g) : Integrable (fun x => ‖g x‖ ^ 4) volume := by
  refine (good_norm4 hg hg).congr (ae_of_all _ fun x => ?_)
  show ‖g x‖ ^ 2 * ‖g x‖ ^ 2 = ‖g x‖ ^ 4
  ring

theorem mult_bound {f : ℝ → ℂ} (hf : Nice f) (hF : Nice (𝓕 f)) :
    eLpNorm (𝓕⁻ (indicator M (𝓕 f))) 4 volume ≤
      (ENNReal.ofReal 1024) ^ (1 / 4 : ℝ) * eLpNorm f 4 volume := by
  have nJ : ∀ k, Nice (indicator (J k) (𝓕 f)) := fun k => hF.ind (measurable_J k)
  have nT : ∀ N, Nice (trunc f N) := fun N => Nice.sum fun k _ => nJ k
  have h1 : ∀ N, eLpNorm (𝓕⁻ (trunc f N)) 4 volume ≤
      (ENNReal.ofReal 1024) ^ (1 / 4 : ℝ) * eLpNorm f 4 volume := by
    intro N
    rw [eLp4 (finv_cont (nT N)).aestronglyMeasurable (good_int4 (good_finv (nT N))),
      eLp4 hf.1.1 (nice_int4 hf), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (trunc_bound hf hF N)) (by norm_num)
  have h2 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 4) (μ := volume)
    (f := fun N => 𝓕⁻ (trunc f N)) (fun N => (finv_cont (nT N)).aestronglyMeasurable)
    (𝓕⁻ (indicator M (𝓕 f)))
    (ae_of_all _ fun x => finv_tendsto (hF.ind measurable_M).1 (fun k => (nJ k).1) x)
  refine h2.trans ((liminf_le_liminf (Eventually.of_forall h1)).trans ?_)
  exact (liminf_const _).le

/-! ### Condition 4 -/

theorem nice_J (k : ℕ) : Nice (indicator (J k) fun _ => (1 : ℂ)) :=
  nice_ind (measurable_J k) (by rw [vol_J]; exact ENNReal.ofReal_lt_top)

theorem nice_M : Nice (indicator M fun _ => (1 : ℂ)) := nice_ind measurable_M vol_M_lt

theorem ker_one (k : ℕ) (x : ℝ) : ‖𝓕⁻ (indicator (J k) fun _ => (1 : ℂ)) x‖ ≤ (1 / 4) ^ k := by
  refine (finv_bdd x).trans (le_of_eq ?_)
  have e : ∫ v, ‖indicator (J k) (fun _ => (1 : ℂ)) v‖ = ∫ v in J k, (1 : ℝ) := by
    rw [← integral_indicator (measurable_J k)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    show ‖indicator (J k) (fun _ => (1 : ℂ)) v‖ = indicator (J k) (fun _ => (1 : ℝ)) v
    by_cases hv : v ∈ J k
    · rw [indicator_of_mem hv, indicator_of_mem hv, norm_one]
    · rw [indicator_of_notMem hv, indicator_of_notMem hv, norm_zero]
  rw [e, setIntegral_const, Measure.real, vol_J, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    mul_one]

theorem ker_two (k : ℕ) (x : ℝ) : ‖𝓕⁻ (indicator (J k) fun _ => (1 : ℂ)) x‖ * |x| ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, abs_zero, mul_zero]
    exact zero_le_one
  have hδ : cc k ≤ cc k + (1 / 4) ^ k := by
    have : (0 : ℝ) < (1 / 4) ^ k := by positivity
    linarith
  set c : ℂ := ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I with hc
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero ?_ Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.2 (mul_ne_zero Real.two_pi_pos.ne' hx)
  have e : 𝓕⁻ (indicator (J k) fun _ => (1 : ℂ)) x =
      ∫ v in (cc k)..(cc k + (1 / 4) ^ k), Complex.exp (c * v) := by
    rw [finv_int, intervalIntegral.integral_of_le hδ, ← integral_Ico_eq_integral_Ioc,
      ← integral_indicator measurableSet_Ico]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    show Complex.exp ((2 * Real.pi * v * x : ℝ) * Complex.I) * indicator (J k) (fun _ => (1 : ℂ)) v
      = indicator (J k) (fun v : ℝ => Complex.exp (c * v)) v
    by_cases hv : v ∈ J k
    · rw [indicator_of_mem hv, indicator_of_mem hv, mul_one, hc]
      congr 1
      push_cast
      ring
    · rw [indicator_of_notMem hv, indicator_of_notMem hv, mul_zero]
  have hn : ∀ v : ℝ, ‖Complex.exp (c * v)‖ = 1 := by
    intro v
    rw [show c * v = ((2 * Real.pi * x * v : ℝ) : ℂ) * Complex.I by rw [hc]; push_cast; ring]
    exact norm_e _
  have hcn : ‖c‖ = 2 * Real.pi * |x| := by
    rw [hc, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos Real.two_pi_pos]
  have h1 : ‖𝓕⁻ (indicator (J k) fun _ => (1 : ℂ)) x‖ * ‖c‖ ≤ 2 := by
    rw [e, integral_exp_mul_complex hc0, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hc0)]
    refine (norm_sub_le _ _).trans ?_
    rw [hn, hn]
    norm_num
  rw [hcn] at h1
  have h2 : 0 ≤ ‖𝓕⁻ (indicator (J k) fun _ => (1 : ℂ)) x‖ * |x| :=
    mul_nonneg (norm_nonneg _) (abs_nonneg _)
  have h3 := Real.pi_gt_three
  nlinarith

/-- interpolated kernel bound -/
theorem ker_three {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) (x : ℝ) :
    ‖𝓕⁻ (indicator (J k) fun _ => (1 : ℂ)) x‖ ≤
      ((1 / 4 : ℝ) ^ s) ^ k * (2 ^ (1 - s) * (1 + ‖x‖) ^ (-(1 - s))) := by
  set A := ‖𝓕⁻ (indicator (J k) fun _ => (1 : ℂ)) x‖ with hA
  have h0 : 0 ≤ A := norm_nonneg _
  have h1 : A ≤ (1 / 4) ^ k := ker_one k x
  have h2 : A * |x| ≤ 1 := ker_two k x
  have h3 : A ≤ 1 := h1.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hx : 0 < 1 + ‖x‖ := by positivity
  have h4 : A ≤ 2 * (1 + ‖x‖)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hx, Real.norm_eq_abs]
    linarith
  rcases h0.eq_or_lt with h5 | h5
  · rw [← h5]
    positivity
  · calc A = A ^ s * A ^ (1 - s) := by
          rw [← Real.rpow_add h5, add_sub_cancel, Real.rpow_one]
      _ ≤ ((1 / 4 : ℝ) ^ k) ^ s * (2 * (1 + ‖x‖)⁻¹) ^ (1 - s) :=
          mul_le_mul (Real.rpow_le_rpow h0 h1 hs0.le)
            (Real.rpow_le_rpow h0 h4 (by linarith)) (by positivity) (by positivity)
      _ = _ := by
          rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hx.le,
            ← Real.rpow_neg hx.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) s]

theorem ker_M {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : ∃ C : ℝ, ∀ x : ℝ,
    ‖𝓕⁻ (indicator M fun _ => (1 : ℂ)) x‖ ≤ C * (1 + ‖x‖) ^ (-(1 - s)) := by
  have hr0 : 0 ≤ (1 / 4 : ℝ) ^ s := by positivity
  have hr1 : (1 / 4 : ℝ) ^ s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs0
  have hS : Summable (fun k : ℕ => ((1 / 4 : ℝ) ^ s) ^ k) := summable_geometric_of_lt_one hr0 hr1
  refine ⟨(∑' k : ℕ, ((1 / 4 : ℝ) ^ s) ^ k) * 2 ^ (1 - s), fun x => ?_⟩
  have ht := (finv_tendsto (g := fun _ => (1 : ℂ)) nice_M.1 (fun k => (nice_J k).1) x).norm
  refine le_of_tendsto ht (Eventually.of_forall fun N => ?_)
  rw [finv_sum _ _ fun k _ => (nice_J k).1]
  have hw : 0 ≤ (2 : ℝ) ^ (1 - s) * (1 + ‖x‖) ^ (-(1 - s)) := by positivity
  calc ‖∑ k ∈ Finset.range N, 𝓕⁻ (indicator (J k) fun _ => (1 : ℂ)) x‖
      ≤ ∑ k ∈ Finset.range N, ‖𝓕⁻ (indicator (J k) fun _ => (1 : ℂ)) x‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ((1 / 4 : ℝ) ^ s) ^ k * (2 ^ (1 - s) * (1 + ‖x‖) ^ (-(1 - s))) :=
        Finset.sum_le_sum fun k _ => ker_three hs0 hs1 k x
    _ = (∑ k ∈ Finset.range N, ((1 / 4 : ℝ) ^ s) ^ k) *
          (2 ^ (1 - s) * (1 + ‖x‖) ^ (-(1 - s))) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' k : ℕ, ((1 / 4 : ℝ) ^ s) ^ k) * (2 ^ (1 - s) * (1 + ‖x‖) ^ (-(1 - s))) :=
        mul_le_mul_of_nonneg_right (hS.sum_le_tsum _ fun k _ => by positivity) hw
    _ = _ := (mul_assoc _ _ _).symm

theorem cond4 (q : ℝ≥0∞) (h1 : 1 < q) (h2 : q < ⊤) :
    MemLp (𝓕⁻ (indicator M fun _ => (1 : ℂ))) q volume := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans h1).ne'
  have hq : 1 < q.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top h2.ne).2 h1
    simpa using this
  set t := q.toReal with ht
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < (1 - 1 / t) / 2 := by
    have : 1 / t < 1 := (div_lt_one ht0).2 hq
    linarith
  have hs1 : (1 - 1 / t) / 2 < 1 := by
    have : 0 < 1 / t := by positivity
    linarith
  obtain ⟨C, hC⟩ := ker_M hs0 hs1
  set s := (1 - 1 / t) / 2 with hs
  have hst : 1 < (1 - s) * t := by
    have : (1 - s) * t = (t + 1) / 2 := by
      rw [hs]
      field_simp
      ring
    rw [this]
    linarith
  have hm : Continuous (fun x : ℝ => (1 + ‖x‖) ^ (-(1 - s))) :=
    (continuous_const.add continuous_norm).rpow_const fun x => Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne'
  have hw : MemLp (fun x : ℝ => (1 + ‖x‖) ^ (-(1 - s))) q volume := by
    rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable hq0 h2.ne]
    have h3 : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-((1 - s) * t))) volume :=
      integrable_one_add_norm (by simpa using hst)
    refine h3.congr (ae_of_all _ fun x => ?_)
    show (1 + ‖x‖) ^ (-((1 - s) * t)) = ‖(1 + ‖x‖) ^ (-(1 - s))‖ ^ q.toReal
    have hx : 0 ≤ 1 + ‖x‖ := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _), ← ht, ← Real.rpow_mul hx, neg_mul]
  exact (hw.const_mul C).mono' (finv_cont nice_M).aestronglyMeasurable (ae_of_all _ hC)

end OMA.Mult

open MeasureTheory FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_298470.main := by
  refine ⟨OMA.Mult.M, OMA.Mult.measurable_M, ⟨OMA.Mult.vol_M_pos, OMA.Mult.vol_M_lt⟩,
    fun r _ => OMA.Mult.M_unbdd r, ⟨4, by norm_num, by norm_num, by norm_num,
      (ENNReal.ofReal 1024) ^ (1 / 4 : ℝ), ?_, fun f => ?_⟩, OMA.Mult.cond4⟩
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  · have nS : ∀ g : SchwartzMap ℝ ℂ, OMA.Mult.Nice (g : ℝ → ℂ) := fun g =>
      ⟨g.integrable, _, fun x => g.norm_le_seminorm ℝ x⟩
    exact OMA.Mult.mult_bound (nS f) (nS (𝓕 f))
