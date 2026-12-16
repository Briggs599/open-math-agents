import OMAStatements.S_mo_115689
import Mathlib

namespace OMA.mo_115689_proof

open OMA.S_mo_115689 Topology

lemma norm_planeChart (h : FiberCoordinate) (q : Tube) :
    ‖planeChart h q‖ = Real.exp (-h.coord q.2) := by
  unfold planeChart
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

lemma mem_range_planeChart (h : FiberCoordinate) (z : ℂ) :
    z ∈ Set.range (planeChart h) ↔ z ≠ 0 ∧ -Real.log ‖z‖ ∈ Set.range h.coord := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨?_, q.2, ?_⟩
    · intro h0
      have h1 := norm_planeChart h q
      rw [h0, norm_zero] at h1
      exact (Real.exp_pos _).ne h1
    · rw [norm_planeChart, Real.log_exp, neg_neg]
  · rintro ⟨hz, p, hp⟩
    refine ⟨(((Complex.arg z : ℝ) : Real.Angle), p), ?_⟩
    show (Real.exp (-h.coord p) : ℂ) *
        ((((Complex.arg z : ℝ) : Real.Angle).toCircle : Circle) : ℂ) = z
    rw [Real.Angle.toCircle_coe, Circle.coe_exp, hp, neg_neg,
      Real.exp_log (norm_pos_iff.mpr hz)]
    exact Complex.norm_mul_exp_arg_mul_I z

lemma isOpen_range_planeChart (h : FiberCoordinate) :
    IsOpen (Set.range (planeChart h)) := by
  have hset : Set.range (planeChart h) =
      {z : ℂ | z ≠ 0} ∩ (fun z : ℂ => -Real.log ‖z‖) ⁻¹' Set.range h.coord := by
    ext z
    exact mem_range_planeChart h z
  rw [hset]
  refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ne h.openRange
  refine (Real.continuousOn_log.comp continuous_norm.continuousOn ?_).neg
  intro z hz
  simpa using hz

lemma injective_planeChart (h : FiberCoordinate) : Function.Injective (planeChart h) := by
  rintro ⟨θ₁, p₁⟩ ⟨θ₂, p₂⟩ heq
  have hn := congrArg norm heq
  rw [norm_planeChart, norm_planeChart] at hn
  have hp : p₁ = p₂ := h.injective (by simpa using hn)
  subst hp
  have heq' : (Real.exp (-h.coord p₁) : ℂ) * ((θ₁.toCircle : Circle) : ℂ) =
      (Real.exp (-h.coord p₁) : ℂ) * ((θ₂.toCircle : Circle) : ℂ) := heq
  have hne : (Real.exp (-h.coord p₁) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  have hc : ((θ₁.toCircle : Circle) : ℂ) = ((θ₂.toCircle : Circle) : ℂ) :=
    mul_left_cancel₀ hne heq'
  have h2 := congrArg (fun w : ℂ => ((Complex.arg w : ℝ) : Real.Angle)) hc
  simp only [Real.Angle.arg_toCircle] at h2
  rw [h2]

lemma kahler (h : FiberCoordinate) (h0 : deriv h.coord 0 = 1) : KahlerCylinder h := by
  refine ⟨injective_planeChart h, isOpen_range_planeChart h, ?_, ?_, ?_, ?_⟩
  · intro p u
    have hd : deriv h.coord p ≠ 0 := (h.deriv_pos p).ne'
    refine Prod.ext ?_ ?_
    · show -(deriv h.coord p * (u.1 / deriv h.coord p)) = -u.1
      field_simp
    · show -(deriv h.coord p * u.2) / deriv h.coord p = -u.2
      field_simp
  · intro p u v
    show u.1 * (v.1 / deriv h.coord p) - u.2 * (-(deriv h.coord p * v.2)) =
      u.1 * v.1 / deriv h.coord p + deriv h.coord p * u.2 * v.2
    ring
  · rintro p ⟨a, b⟩ hu
    have hd := h.deriv_pos p
    show 0 < a * a / deriv h.coord p + deriv h.coord p * b * b
    have h1 : 0 ≤ a * a / deriv h.coord p := div_nonneg (mul_self_nonneg a) hd.le
    have h2 : 0 ≤ deriv h.coord p * b * b := by
      rw [mul_assoc]; exact mul_nonneg hd.le (mul_self_nonneg b)
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        rintro rfl
        exact hu (Prod.ext ha rfl)
      have h3 : 0 < deriv h.coord p * b * b := by
        rw [mul_assoc]; exact mul_pos hd (mul_self_pos.mpr hb)
      linarith
    · have h3 : 0 < a * a / deriv h.coord p := div_pos (mul_self_pos.mpr ha) hd
      linarith
  · intro x y
    refine ⟨?_, ?_⟩
    · show x * 0 - 0 * y = 0
      ring
    · show x * y / deriv h.coord 0 + deriv h.coord 0 * 0 * 0 = x * y
      rw [h0]
      ring

lemma deriv_standard : deriv standard.coord 0 = 1 := by
  show deriv id (0 : ℝ) = 1
  exact deriv_id 0

/-- The fiber coordinate `arctan`, whose cylinder is a bounded annulus. -/
noncomputable def arctanCoord : FiberCoordinate where
  coord := Real.arctan
  smooth := Real.contDiff_arctan
  injective := Real.arctan_injective
  openRange := by rw [Real.range_arctan]; exact isOpen_Ioo
  deriv_pos p := by simp only [Real.deriv_arctan]; positivity

lemma deriv_arctanCoord : deriv arctanCoord.coord 0 = 1 := by
  show deriv Real.arctan 0 = 1
  simp only [Real.deriv_arctan]
  norm_num

lemma adapted_standard : IsAdapted standard := by
  intro c v
  have hfun : (fun z : ℂ => planeChart standard (↑(c + v * z.re), v * z.im)) =
      fun z : ℂ => Complex.exp (↑c * Complex.I) * Complex.exp (↑v * z * Complex.I) := by
    funext z
    show (Real.exp (-(v * z.im)) : ℂ) *
        ((((c + v * z.re : ℝ) : Real.Angle).toCircle : Circle) : ℂ) = _
    rw [Real.Angle.toCircle_coe, Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp <;> ring
  have hd : Differentiable ℂ
      (fun z : ℂ => Complex.exp (↑c * Complex.I) * Complex.exp (↑v * z * Complex.I)) := by
    fun_prop
  convert hd using 1

lemma compact_range_zeroSection : IsCompact (Set.range zeroSection) := by
  have hset : Set.range zeroSection =
      (fun t : ℝ => zeroSection (t : Real.Angle)) '' Set.Icc (-Real.pi) Real.pi := by
    ext q
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨θ.toReal, ⟨(Real.Angle.neg_pi_lt_toReal θ).le, Real.Angle.toReal_le_pi θ⟩,
        congrArg zeroSection (Real.Angle.coe_toReal θ)⟩
    · rintro ⟨t, -, rfl⟩
      exact ⟨_, rfl⟩
  rw [hset]
  exact isCompact_Icc.image
    (Real.Angle.continuous_coe.prodMk continuous_const :
      Continuous fun t : ℝ => ((t : Real.Angle), (0 : ℝ)))

lemma not_biholomorphic :
    ¬ Biholomorphic (Set.range (planeChart standard)) (Set.range (planeChart arctanCoord)) := by
  rintro ⟨f, g, hf, -, hgf, -, hfd, -⟩
  have hS : ∀ z : ℂ, z ≠ 0 → z ∈ Set.range (planeChart standard) := by
    intro z hz
    rw [mem_range_planeChart]
    exact ⟨hz, -Real.log ‖z‖, rfl⟩
  have hB : ∀ z : ℂ, z ≠ 0 → ‖f z‖ ≤ Real.exp (Real.pi / 2) := by
    intro z hz
    obtain ⟨q, hq⟩ := hf (hS z hz)
    rw [← hq, norm_planeChart]
    apply Real.exp_le_exp.mpr
    have h1 := Real.neg_pi_div_two_lt_arctan q.2
    show -Real.arctan q.2 ≤ Real.pi / 2
    linarith
  have hd : DifferentiableOn ℂ f (Set.univ \ {0}) :=
    hfd.mono (fun z hz => hS z hz.2)
  have hbd : BddAbove (norm ∘ f '' (Set.univ \ {0})) := by
    refine ⟨Real.exp (Real.pi / 2), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hB z hz.2
  have hF := Complex.differentiableOn_update_limUnder_of_bddAbove Filter.univ_mem hd hbd
  have hFd : Differentiable ℂ (Function.update f 0 (Filter.limUnder (𝓝[≠] (0 : ℂ)) f)) :=
    differentiableOn_univ.mp hF
  have hbound : Bornology.IsBounded
      (Set.range (Function.update f 0 (Filter.limUnder (𝓝[≠] (0 : ℂ)) f))) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max (Real.exp (Real.pi / 2)) ‖Filter.limUnder (𝓝[≠] (0 : ℂ)) f‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : z = 0
    · subst hz
      rw [Function.update_self]
      exact le_max_right _ _
    · rw [Function.update_of_ne hz]
      exact (hB z hz).trans (le_max_left _ _)
  have h1 := hFd.apply_eq_apply_of_bounded hbound 1 (-1)
  have hm1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h10 : (1 : ℂ) ≠ 0 := one_ne_zero
  rw [Function.update_of_ne h10, Function.update_of_ne hm1] at h1
  have e1 := hgf (hS 1 h10)
  have e2 := hgf (hS (-1) hm1)
  rw [h1] at e1
  rw [e1] at e2
  norm_num at e2

end OMA.mo_115689_proof

theorem OMA.solution : type_of% @OMA.S_mo_115689.main :=
  ⟨(isEmbedding_prodMkLeft (0 : ℝ) : Topology.IsEmbedding fun x : Real.Angle => (x, (0 : ℝ))),
    OMA.mo_115689_proof.compact_range_zeroSection,
    OMA.mo_115689_proof.kahler _ OMA.mo_115689_proof.deriv_standard,
    OMA.mo_115689_proof.adapted_standard, OMA.mo_115689_proof.arctanCoord,
    OMA.mo_115689_proof.kahler _ OMA.mo_115689_proof.deriv_arctanCoord,
    OMA.mo_115689_proof.not_biholomorphic⟩
