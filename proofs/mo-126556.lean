import OMAStatements.S_mo_126556
import Mathlib

namespace OMA.mo_126556_proof

open OMA.S_mo_126556 Filter
open scoped Pointwise

/-- Derivative along the characteristic line `s ↦ (s, a + s)`. -/
lemma hasDerivAt_char {u : ℝ → ℝ → ℝ} (hu : Differentiable ℝ (Function.uncurry u))
    (a s : ℝ) :
    HasDerivAt (fun r => u r (a + r)) (fderiv ℝ (Function.uncurry u) (s, a + s) (1, 1)) s := by
  have hγ : HasDerivAt (fun r : ℝ => (r, a + r)) ((1 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_id' (x := s)).prodMk ((hasDerivAt_id' (x := s)).const_add a)
  exact (hu (s, a + s)).hasFDerivAt.comp_hasDerivAt s hγ

/-- A function equal to its own derivative is an exponential. -/
lemma exp_growth {L : ℝ → ℝ} (hL : ∀ s, HasDerivAt L (L s) s) (t : ℝ) :
    L t = Real.exp t * L 0 := by
  have hM : ∀ s, HasDerivAt (fun r => Real.exp (-r) * L r) 0 s := by
    intro s
    have h1 := ((hasDerivAt_neg' (x := s)).exp).mul (hL s)
    exact h1.congr_deriv (by ring)
  have hdiff : Differentiable ℝ (fun r => Real.exp (-r) * L r) :=
    fun s => (hM s).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff (fun s => (hM s).deriv) t 0
  simp only [neg_zero, Real.exp_zero, one_mul] at hconst
  calc L t = Real.exp t * (Real.exp (-t) * L t) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp t * L 0 := by rw [hconst]

lemma hasDerivAt_reaction : HasDerivAt reaction 1 1 := by
  have h := (hasDerivAt_id' (x := (1 : ℝ))).mul (Real.hasDerivAt_log (one_ne_zero))
  have h2 : HasDerivAt (fun x : ℝ => x * Real.log x) 1 1 :=
    h.congr_deriv (by simp)
  exact h2

lemma deriv_reaction_one : deriv reaction 1 = 1 := hasDerivAt_reaction.deriv

lemma evolution_char (f : ℝ → ℝ) (a s : ℝ) :
    evolution f s (a + s) = Real.exp (Real.exp s * Real.log (f a)) := by
  simp only [evolution, add_sub_cancel_right]

lemma tangent_char (v : ℝ → ℝ) (a s : ℝ) :
    tangentEvolution v s (a + s) = Real.exp s * v a := by
  simp only [tangentEvolution, add_sub_cancel_right]

lemma differentiable_evolution (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hfpos : ∀ x, 0 < f x) :
    Differentiable ℝ (Function.uncurry (evolution f)) := by
  have h : Differentiable ℝ
      (fun p : ℝ × ℝ => Real.exp (Real.exp p.1 * Real.log (f (p.2 - p.1)))) := by
    apply Differentiable.exp
    apply Differentiable.mul (Real.differentiable_exp.comp differentiable_fst)
    exact Differentiable.log (hf.comp (differentiable_snd.sub differentiable_fst))
      (fun p => (hfpos _).ne')
  exact h

lemma differentiable_tangent (v : ℝ → ℝ) (hv : Differentiable ℝ v) :
    Differentiable ℝ (Function.uncurry (tangentEvolution v)) := by
  have h : Differentiable ℝ (fun p : ℝ × ℝ => Real.exp p.1 * v (p.2 - p.1)) := by
    apply Differentiable.mul (Real.differentiable_exp.comp differentiable_fst)
    exact hv.comp (differentiable_snd.sub differentiable_fst)
  exact h

lemma solves_evolution (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hfpos : ∀ x, 0 < f x) :
    SolvesTransport reaction (evolution f) := by
  refine ⟨differentiable_evolution f hf hfpos, fun t x => ?_⟩
  have h1 := hasDerivAt_char (differentiable_evolution f hf hfpos) (x - t) t
  rw [sub_add_cancel] at h1
  have h2 : HasDerivAt (fun r => evolution f r (x - t + r))
      (Real.exp (Real.exp t * Real.log (f (x - t))) * (Real.exp t * Real.log (f (x - t)))) t := by
    have h3 := ((Real.hasDerivAt_exp t).mul_const (Real.log (f (x - t)))).exp
    have hfun : (fun r => evolution f r (x - t + r)) =
        fun r => Real.exp (Real.exp r * Real.log (f (x - t))) := by
      funext r
      exact evolution_char f (x - t) r
    rw [hfun]
    exact h3
  rw [h1.unique h2]
  show _ = evolution f t x * Real.log (evolution f t x)
  simp only [evolution, Real.log_exp]

lemma solves_tangent (v : ℝ → ℝ) (hv : Differentiable ℝ v) :
    SolvesTransport (fun z => deriv reaction 1 * z) (tangentEvolution v) := by
  refine ⟨differentiable_tangent v hv, fun t x => ?_⟩
  have h1 := hasDerivAt_char (differentiable_tangent v hv) (x - t) t
  rw [sub_add_cancel] at h1
  have h2 : HasDerivAt (fun r => tangentEvolution v r (x - t + r))
      (Real.exp t * v (x - t)) t := by
    have h3 := (Real.hasDerivAt_exp t).mul_const (v (x - t))
    have hfun : (fun r => tangentEvolution v r (x - t + r)) =
        fun r => Real.exp r * v (x - t) := by
      funext r
      exact tangent_char v (x - t) r
    rw [hfun]
    exact h3
  show _ = deriv reaction 1 * tangentEvolution v t x
  rw [h1.unique h2, deriv_reaction_one, one_mul]
  rfl

lemma unique_evolution (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (hsol : SolvesTransport reaction u)
    (hpos : ∀ t x, 0 < u t x) (h0 : u 0 = f) : u = evolution f := by
  obtain ⟨hdiff, heq⟩ := hsol
  funext t x
  set a := x - t with ha
  have hL : ∀ s, HasDerivAt (fun r => Real.log (u r (a + r))) (Real.log (u s (a + s))) s := by
    intro s
    have h1 := (hasDerivAt_char hdiff a s).log (hpos s (a + s)).ne'
    refine h1.congr_deriv ?_
    rw [heq s (a + s)]
    show u s (a + s) * Real.log (u s (a + s)) / u s (a + s) = _
    exact mul_div_cancel_left₀ _ (hpos s (a + s)).ne'
  have hg := exp_growth hL t
  simp only [add_zero] at hg
  rw [h0] at hg
  have hx : a + t = x := by rw [ha]; ring
  rw [hx] at hg
  calc u t x = Real.exp (Real.log (u t x)) := (Real.exp_log (hpos t x)).symm
    _ = evolution f t x := by rw [hg]; rfl

lemma unique_tangent (v : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (hsol : SolvesTransport (fun z => deriv reaction 1 * z) w) (h0 : w 0 = v) :
    w = tangentEvolution v := by
  obtain ⟨hdiff, heq⟩ := hsol
  funext t x
  set a := x - t with ha
  have hL : ∀ s, HasDerivAt (fun r => w r (a + r)) (w s (a + s)) s := by
    intro s
    refine (hasDerivAt_char hdiff a s).congr_deriv ?_
    rw [heq s (a + s)]
    simp only [deriv_reaction_one, one_mul]
  have hg := exp_growth hL t
  simp only [add_zero] at hg
  rw [h0] at hg
  have hx : a + t = x := by rw [ha]; ring
  rw [hx] at hg
  rw [hg]
  rfl

lemma variation (v : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (fun ε => evolution (fun y => Real.exp (ε * v y)) t x)
      (tangentEvolution v t x) 0 := by
  have hfun : (fun ε => evolution (fun y => Real.exp (ε * v y)) t x) =
      fun ε => Real.exp (Real.exp t * (ε * v (x - t))) := by
    funext ε
    simp only [evolution, Real.log_exp]
  rw [hfun]
  have h : HasDerivAt (fun ε => Real.exp (Real.exp t * (ε * v (x - t))))
      (Real.exp (Real.exp t * (0 * v (x - t))) * (Real.exp t * v (x - t))) 0 :=
    ((hasDerivAt_mul_const (v (x - t))).const_mul (Real.exp t)).exp
  refine h.congr_deriv ?_
  simp only [zero_mul, mul_zero, Real.exp_zero, one_mul]
  rfl

lemma range_tangent (v : ℝ → ℝ) (t : ℝ) :
    Set.range (fun x => |tangentEvolution v t x|) =
      Real.exp t • Set.range (fun x => |v x|) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine Set.mem_smul_set.mpr ⟨|v (x - t)|, ⟨x - t, rfl⟩, ?_⟩
    show Real.exp t * |v (x - t)| = |Real.exp t * v (x - t)|
    rw [abs_mul, abs_of_pos (Real.exp_pos t)]
  · intro hy
    obtain ⟨z, ⟨x, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hy
    refine ⟨x + t, ?_⟩
    show |Real.exp t * v (x + t - t)| = Real.exp t * |v x|
    rw [add_sub_cancel_right, abs_mul, abs_of_pos (Real.exp_pos t)]

lemma supNorm_tangent (v : ℝ → ℝ) (t : ℝ) :
    supNorm (tangentEvolution v t) = Real.exp t * supNorm v := by
  unfold supNorm
  rw [range_tangent, Real.sSup_smul_of_nonneg (Real.exp_pos t).le, smul_eq_mul]

lemma bounded_tangent (v : ℝ → ℝ) (hb : BoundedProfile v) (t : ℝ) :
    BoundedProfile (tangentEvolution v t) := by
  unfold BoundedProfile at *
  rw [range_tangent]
  obtain ⟨M, hM⟩ := hb
  refine ⟨Real.exp t * M, ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hy
  show Real.exp t * z ≤ Real.exp t * M
  exact mul_le_mul_of_nonneg_left (hM hz) (Real.exp_pos t).le

lemma supNorm_pos (v : ℝ → ℝ) (hb : BoundedProfile v) (hv : v ≠ 0) : 0 < supNorm v := by
  obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  have h1 : |v x| ≤ supNorm v := le_csSup hb ⟨x, rfl⟩
  have h2 : 0 < |v x| := abs_pos.mpr hx
  linarith

end OMA.mo_126556_proof

theorem OMA.solution : type_of% @OMA.S_mo_126556.main := by
  refine ⟨?_, ?_, OMA.mo_126556_proof.hasDerivAt_reaction, ?_, ?_,
    OMA.mo_126556_proof.variation, ?_⟩
  · simp only [OMA.S_mo_126556.reaction, Real.log_one, mul_zero, add_zero]
    exact mul_ne_zero two_ne_zero (Real.log_pos one_lt_two).ne'
  · refine ⟨differentiable_const (1 : ℝ), fun t x => ?_⟩
    show fderiv ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) (t, x) (1, 1) = OMA.S_mo_126556.reaction 1
    rw [fderiv_const_apply]
    simp [OMA.S_mo_126556.reaction]
  · intro f hf hfpos u
    constructor
    · rintro ⟨hsol, hpos, h0⟩
      exact OMA.mo_126556_proof.unique_evolution f u hsol hpos h0
    · rintro rfl
      refine ⟨OMA.mo_126556_proof.solves_evolution f hf hfpos, fun t x => Real.exp_pos _, ?_⟩
      funext x
      simp only [OMA.S_mo_126556.evolution, Real.exp_zero, one_mul, sub_zero,
        Real.exp_log (hfpos x)]
  · intro v hv w
    constructor
    · rintro ⟨hsol, h0⟩
      exact OMA.mo_126556_proof.unique_tangent v w hsol h0
    · rintro rfl
      refine ⟨OMA.mo_126556_proof.solves_tangent v hv, ?_⟩
      funext x
      simp only [OMA.S_mo_126556.tangentEvolution, Real.exp_zero, one_mul, sub_zero]
  · intro v hv hb hv0
    have hS := OMA.mo_126556_proof.supNorm_pos v hb hv0
    refine ⟨OMA.mo_126556_proof.supNorm_tangent v, ?_, ?_⟩
    · intro t
      refine ⟨OMA.mo_126556_proof.bounded_tangent v hb t, ?_⟩
      rw [OMA.mo_126556_proof.supNorm_tangent]
      exact mul_pos (Real.exp_pos t) hS
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      show (1 : ℝ) = Real.log (OMA.S_mo_126556.supNorm (OMA.S_mo_126556.tangentEvolution v t) /
        OMA.S_mo_126556.supNorm (OMA.S_mo_126556.tangentEvolution v 0)) / t
      rw [OMA.mo_126556_proof.supNorm_tangent, OMA.mo_126556_proof.supNorm_tangent,
        Real.exp_zero, one_mul, mul_div_assoc, div_self hS.ne', mul_one, Real.log_exp,
        div_self ht.ne']
