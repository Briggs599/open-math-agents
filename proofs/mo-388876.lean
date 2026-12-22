import OMAStatements.S_mo_388876
import Mathlib

namespace OMA.T1M388876
open OMA.S_mo_388876
open MeasureTheory Filter Set
open scoped ContDiff Topology

/-! ### Partial derivatives -/

theorem inf_add_one : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact_mod_cast (le_refl (⊤ : ℕ∞))

/-- The basis vector. -/
noncomputable def e (i : Fin 3) : E3 := EuclideanSpace.single i 1

theorem pd_def (i : Fin 3) (g : E3 → ℝ) (x : E3) : pd i g x = fderiv ℝ g x (e i) := rfl

theorem sm_pd {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) : ContDiff ℝ ∞ (pd i g) :=
  (hg.fderiv_right inf_add_one).clm_apply contDiff_const

theorem hfd {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (x : E3) : HasFDerivAt g (fderiv ℝ g x) x :=
  (hg.differentiable (by simp) x).hasFDerivAt

/-- `g` is smooth with partial derivatives `G`. -/
structure D3 (g : E3 → ℝ) (G : Fin 3 → E3 → ℝ) : Prop where
  sm : ContDiff ℝ ∞ g
  pd : ∀ i x, pd i g x = G i x

theorem D3.base {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) : D3 g (fun i x => OMA.S_mo_388876.pd i g x) :=
  ⟨hg, fun _ _ => rfl⟩

theorem D3.add {f g : E3 → ℝ} {F G : Fin 3 → E3 → ℝ} (hf : D3 f F) (hg : D3 g G) :
    D3 (fun x => f x + g x) (fun i x => F i x + G i x) := by
  refine ⟨hf.sm.add hg.sm, fun i x => ?_⟩
  have h : HasFDerivAt (fun x => f x + g x) (fderiv ℝ f x + fderiv ℝ g x) x :=
    (hfd hf.sm x).add (hfd hg.sm x)
  rw [pd_def, h.fderiv, ← hf.pd, ← hg.pd]
  rfl

theorem D3.sub {f g : E3 → ℝ} {F G : Fin 3 → E3 → ℝ} (hf : D3 f F) (hg : D3 g G) :
    D3 (fun x => f x - g x) (fun i x => F i x - G i x) := by
  refine ⟨hf.sm.sub hg.sm, fun i x => ?_⟩
  have h : HasFDerivAt (fun x => f x - g x) (fderiv ℝ f x - fderiv ℝ g x) x :=
    (hfd hf.sm x).sub (hfd hg.sm x)
  rw [pd_def, h.fderiv, ← hf.pd, ← hg.pd]
  rfl

theorem D3.mul {f g : E3 → ℝ} {F G : Fin 3 → E3 → ℝ} (hf : D3 f F) (hg : D3 g G) :
    D3 (fun x => f x * g x) (fun i x => F i x * g x + f x * G i x) := by
  refine ⟨hf.sm.mul hg.sm, fun i x => ?_⟩
  have h : HasFDerivAt (fun x => f x * g x) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    (hfd hf.sm x).mul (hfd hg.sm x)
  rw [pd_def, h.fderiv, ← hf.pd, ← hg.pd]
  show f x * fderiv ℝ g x (e i) + g x * fderiv ℝ f x (e i) =
    fderiv ℝ f x (e i) * g x + f x * fderiv ℝ g x (e i)
  ring

theorem D3.const (c : ℝ) : D3 (fun _ => c) (fun _ _ => 0) := by
  refine ⟨contDiff_const, fun i x => ?_⟩
  have h : HasFDerivAt (fun _ : E3 => c) (0 : E3 →L[ℝ] ℝ) x := hasFDerivAt_const c x
  rw [pd_def, h.fderiv]
  rfl

theorem coord_sm (j : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j : E3 →L[ℝ] ℝ).contDiff

theorem D3.coord (j : Fin 3) :
    D3 (fun x : E3 => x j) (fun i _ => if j = i then 1 else 0) := by
  refine ⟨coord_sm j, fun i x => ?_⟩
  have h : HasFDerivAt (fun x : E3 => x j) (EuclideanSpace.proj (𝕜 := ℝ) j : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j : E3 →L[ℝ] ℝ).hasFDerivAt
  rw [pd_def, h.fderiv]
  show (EuclideanSpace.single i (1 : ℝ) : E3) j = _
  rw [EuclideanSpace.single_apply]

theorem D3.comp {g : E3 → ℝ} {G : Fin 3 → E3 → ℝ} (hg : D3 g G) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : D3 (fun x => φ (g x)) (fun i x => deriv φ (g x) * G i x) := by
  refine ⟨hφ.comp hg.sm, fun i x => ?_⟩
  have h1 : HasDerivAt φ (deriv φ (g x)) (g x) :=
    (hφ.differentiable (by simp) (g x)).hasDerivAt
  have h : HasFDerivAt (fun x => φ (g x)) (deriv φ (g x) • fderiv ℝ g x) x :=
    h1.comp_hasFDerivAt x (hfd hg.sm x)
  rw [pd_def, h.fderiv, ← hg.pd]
  rfl

theorem pd_comm {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (i j : Fin 3) :
    pd i (pd j g) = pd j (pd i g) := by
  funext x
  have hG : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right inf_add_one
  have hx : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    (hG.differentiable (by simp) x).hasFDerivAt
  have h : ∀ a b : Fin 3, pd a (pd b g) x = fderiv ℝ (fderiv ℝ g) x (e a) (e b) := by
    intro a b
    have h1 : HasFDerivAt (fun y => fderiv ℝ g y (e b))
        ((ContinuousLinearMap.apply ℝ ℝ (e b)).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (e b)).hasFDerivAt.comp x hx
    show fderiv ℝ (fun y => fderiv ℝ g y (e b)) x (e a) = _
    rw [h1.fderiv]
    rfl
  rw [h, h]
  exact second_derivative_symmetric (fun y => hfd hg y) hx (e i) (e j)

/-- The squared norm as a polynomial. -/
def sq (x : E3) : ℝ := x 0 * x 0 + x 1 * x 1 + x 2 * x 2

theorem sq_eq (x : E3) : ‖x‖ ^ 2 = sq x := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, sq]
  ring

theorem D3.sq : D3 sq (fun i x => 2 * x i) := by
  have h := (((D3.coord 0).mul (D3.coord 0)).add ((D3.coord 1).mul (D3.coord 1))).add
    ((D3.coord 2).mul (D3.coord 2))
  refine ⟨h.sm, fun i x => ?_⟩
  refine (h.pd i x).trans ?_
  fin_cases i
  · simp
    ring
  · simp
    ring
  · simp
    ring

/-- Divergence. -/
noncomputable def dv (V : Fin 3 → E3 → ℝ) (x : E3) : ℝ := ∑ i, pd i (V i) x

/-- The radial component, up to the factor `‖x‖`. -/
def rad (V : Fin 3 → E3 → ℝ) (x : E3) : ℝ := ∑ i, x i * V i x

theorem dv_cont {V : Fin 3 → E3 → ℝ} (hV : ∀ i, ContDiff ℝ ∞ (V i)) : Continuous (dv V) :=
  continuous_finset_sum _ fun i _ => (sm_pd (hV i) i).continuous

theorem rad_cont {V : Fin 3 → E3 → ℝ} (hV : ∀ i, ContDiff ℝ ∞ (V i)) : Continuous (rad V) :=
  continuous_finset_sum _ fun i _ => (coord_sm i).continuous.mul (hV i).continuous

/-- Integration by parts against a compactly supported function. -/
theorem ibp {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {V : Fin 3 → E3 → ℝ} (hV : ∀ i, ContDiff ℝ ∞ (V i)) :
    ∫ x, χ x * dv V x = -∫ x, ∑ i, pd i χ x * V i x := by
  have hc' : ∀ i, HasCompactSupport (pd i χ) := fun i =>
    HasCompactSupport.fderiv_apply (𝕜 := ℝ) hc (e i)
  have h1 : ∀ i, Integrable (fun x => χ x * pd i (V i) x) := fun i =>
    (hχ.continuous.mul (sm_pd (hV i) i).continuous).integrable_of_hasCompactSupport hc.mul_right
  have h2 : ∀ i, Integrable (fun x => pd i χ x * V i x) := fun i =>
    ((sm_pd hχ i).continuous.mul (hV i).continuous).integrable_of_hasCompactSupport
      (hc' i).mul_right
  have h3 : ∀ i, Integrable (fun x => χ x * V i x) := fun i =>
    (hχ.continuous.mul (hV i).continuous).integrable_of_hasCompactSupport hc.mul_right
  have h4 : ∀ i, ∫ x, χ x * pd i (V i) x = -∫ x, pd i χ x * V i x := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e i) (h2 i) (h1 i) (h3 i)
      (fun x _ => hχ.differentiable (by simp) x) (fun x _ => (hV i).differentiable (by simp) x)
  simp only [dv, Finset.mul_sum]
  rw [integral_finset_sum _ fun i _ => h1 i, integral_finset_sum _ fun i _ => h2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => h4 i

/-! ### Cutoff functions -/

/-- The smooth step. -/
noncomputable def ψ : ℝ → ℝ := Real.smoothTransition

theorem ψ_sm : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff

theorem ψ_deriv_nonneg (t : ℝ) : 0 ≤ deriv ψ t := Real.smoothTransition.monotone.deriv_nonneg

theorem ψ_deriv_low {t : ℝ} (h : t ≤ 0) : deriv ψ t = 0 := by
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
  show Real.smoothTransition t ≤ Real.smoothTransition s
  rw [Real.smoothTransition.zero_of_nonpos h]
  exact Real.smoothTransition.nonneg s

theorem ψ_deriv_high {t : ℝ} (h : 1 ≤ t) : deriv ψ t = 0 := by
  refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
  show Real.smoothTransition s ≤ Real.smoothTransition t
  rw [Real.smoothTransition.one_of_one_le h]
  exact Real.smoothTransition.le_one s

theorem ψ_low {t : ℝ} (h : t ≤ 0) : ψ t = 0 := Real.smoothTransition.zero_of_nonpos h
theorem ψ_high {t : ℝ} (h : 1 ≤ t) : ψ t = 1 := Real.smoothTransition.one_of_one_le h
theorem ψ_nonneg (t : ℝ) : 0 ≤ ψ t := Real.smoothTransition.nonneg t
theorem ψ_le (t : ℝ) : ψ t ≤ 1 := Real.smoothTransition.le_one t

/-- Cutoffs increasing to the indicator of the open annulus. -/
noncomputable def cut (a b : ℝ) (n : ℕ) (x : E3) : ℝ :=
  ψ ((n : ℝ) * (sq x - a)) * ψ ((n : ℝ) * (b - sq x))

theorem cut_D (a b : ℝ) (n : ℕ) : D3 (cut a b n) (fun i x =>
    ((n : ℝ) * deriv ψ ((n : ℝ) * (sq x - a)) * ψ ((n : ℝ) * (b - sq x)) -
      (n : ℝ) * deriv ψ ((n : ℝ) * (b - sq x)) * ψ ((n : ℝ) * (sq x - a))) * (2 * x i)) := by
  have h := (((D3.const (n : ℝ)).mul (D3.sq.sub (D3.const a))).comp ψ_sm).mul
    (((D3.const (n : ℝ)).mul ((D3.const b).sub D3.sq)).comp ψ_sm)
  refine ⟨h.sm, fun i x => (h.pd i x).trans ?_⟩
  ring

theorem cut_nonneg (a b : ℝ) (n : ℕ) (x : E3) : 0 ≤ cut a b n x :=
  mul_nonneg (ψ_nonneg _) (ψ_nonneg _)

theorem cut_le (a b : ℝ) (n : ℕ) (x : E3) : cut a b n x ≤ 1 :=
  mul_le_one₀ (ψ_le _) (ψ_nonneg _) (ψ_le _)

theorem cut_out {a b : ℝ} (n : ℕ) {x : E3} (h : sq x ≤ a ∨ b ≤ sq x) : cut a b n x = 0 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases h with h | h
  · rw [cut, ψ_low (mul_nonpos_of_nonneg_of_nonpos hn (by linarith)), zero_mul]
  · rw [cut, ψ_low (t := (n : ℝ) * (b - sq x))
      (mul_nonpos_of_nonneg_of_nonpos hn (by linarith)), mul_zero]

theorem cut_compact (a b : ℝ) (n : ℕ) : HasCompactSupport (cut a b n) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (|b| + 1)) fun x hx => ?_
  refine cut_out n (Or.inr ?_)
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [← sq_eq]
  have h1 := abs_nonneg b
  have h2 := le_abs_self b
  nlinarith [norm_nonneg x]

theorem cut_lim {a b : ℝ} {x : E3} (h1 : a < sq x) (h2 : sq x < b) :
    ∀ᶠ n : ℕ in atTop, cut a b n x = 1 := by
  obtain ⟨N1, hN1⟩ := exists_nat_ge (1 / (sq x - a))
  obtain ⟨N2, hN2⟩ := exists_nat_ge (1 / (b - sq x))
  filter_upwards [eventually_ge_atTop (max N1 N2)] with n hn
  have h3 : (N1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have h4 : (N2 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have h5 : 1 ≤ (n : ℝ) * (sq x - a) := (div_le_iff₀ (by linarith)).1 (hN1.trans h3)
  have h6 : 1 ≤ (n : ℝ) * (b - sq x) := (div_le_iff₀ (by linarith)).1 (hN2.trans h4)
  rw [cut, ψ_high h5, ψ_high h6, one_mul]

/-! ### The sign lemma -/

/-- The annulus in terms of `sq`. -/
def Ann (a b : ℝ) : Set E3 := {x | a ≤ sq x ∧ sq x ≤ b}

theorem Ann_compact (a b : ℝ) : IsCompact (Ann a b) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const D3.sq.sm.continuous).inter
      (isClosed_le D3.sq.sm.continuous continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := |b| + 1)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    rw [not_le] at h
    have h0 : ‖x‖ ^ 2 ≤ b := by
      rw [sq_eq]
      exact hx.2
    have h1 := abs_nonneg b
    have h2 := le_abs_self b
    nlinarith [norm_nonneg x]

theorem near {K : Set E3} (hK : IsCompact K) {q h : E3 → ℝ} (hq : Continuous q)
    (hh : Continuous h) (h0 : ∀ x ∈ K, 0 ≤ q x) (hs : ∀ x ∈ K, q x = 0 → h x < 0) :
    ∃ ε > 0, ∀ x ∈ K, q x < ε → h x < 0 := by
  have hC : IsCompact (K ∩ {x | 0 ≤ h x}) := hK.inter_right (isClosed_le continuous_const hh)
  rcases (K ∩ {x | 0 ≤ h x}).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    by_contra h1
    have h2 : x ∈ K ∩ {x | 0 ≤ h x} := ⟨hx, not_lt.1 h1⟩
    rw [he] at h2
    exact h2
  · obtain ⟨x0, hx0, hm⟩ := hC.exists_isMinOn hne hq.continuousOn
    have h1 : 0 < q x0 := by
      refine lt_of_le_of_ne (h0 x0 hx0.1) fun h2 => ?_
      exact absurd (hs x0 hx0.1 h2.symm) (not_lt.2 hx0.2)
    refine ⟨q x0, h1, fun x hx hlt => ?_⟩
    by_contra h2
    exact absurd hlt (not_lt.2 (hm ⟨hx, not_lt.1 h2⟩))

theorem strict_step {a b : ℝ} {V : Fin 3 → E3 → ℝ}
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hin : ∀ x, x ∈ Ann a b → sq x = a → rad V x < 0)
    (hout : ∀ x, x ∈ Ann a b → sq x = b → 0 < rad V x) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ ∫ x, cut a b n x * dv V x := by
  have hsc : Continuous sq := D3.sq.sm.continuous
  obtain ⟨ε1, h1, h1'⟩ := near (Ann_compact a b) (hsc.sub continuous_const) (rad_cont hV)
    (q := fun x => sq x - a) (fun x hx => sub_nonneg.2 hx.1)
    (fun x hx h => hin x hx (sub_eq_zero.1 h))
  obtain ⟨ε2, h2, h2'⟩ := near (Ann_compact a b) (continuous_const.sub hsc) (rad_cont hV).neg
    (q := fun x => b - sq x) (h := fun x => -rad V x) (fun x hx => sub_nonneg.2 hx.2)
    (fun x hx h => neg_lt_zero.2 (hout x hx (sub_eq_zero.1 h).symm))
  obtain ⟨N1, hN1⟩ := exists_nat_ge (1 / ε1)
  obtain ⟨N2, hN2⟩ := exists_nat_ge (1 / ε2)
  filter_upwards [eventually_ge_atTop (max 1 (max N1 N2))] with n hn
  have hn0 : (0 : ℝ) < n := by
    have h : 1 ≤ n := (le_max_left _ _).trans hn
    exact_mod_cast h
  have h3 : (N1 : ℝ) ≤ n := by
    exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have h4 : (N2 : ℝ) ≤ n := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have h5 : 1 ≤ (n : ℝ) * ε1 := (div_le_iff₀ h1).1 (hN1.trans h3)
  have h6 : 1 ≤ (n : ℝ) * ε2 := (div_le_iff₀ h2).1 (hN2.trans h4)
  rw [ibp (cut_D a b n).sm (cut_compact a b n) hV, ← integral_neg]
  refine integral_nonneg fun x => ?_
  show 0 ≤ -∑ i, pd i (cut a b n) x * V i x
  let α : ℝ := (n : ℝ) * deriv ψ ((n : ℝ) * (sq x - a)) * ψ ((n : ℝ) * (b - sq x))
  let β : ℝ := (n : ℝ) * deriv ψ ((n : ℝ) * (b - sq x)) * ψ ((n : ℝ) * (sq x - a))
  have e1 : ∑ i, pd i (cut a b n) x * V i x = (α - β) * 2 * rad V x := by
    rw [rad, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(cut_D a b n).pd i x]
    show (α - β) * (2 * x i) * V i x = (α - β) * 2 * (x i * V i x)
    ring
  have hα : α * rad V x ≤ 0 := by
    by_cases g1 : (n : ℝ) * (sq x - a) ≤ 0
    · have : α = 0 := by
        show (n : ℝ) * deriv ψ ((n : ℝ) * (sq x - a)) * ψ ((n : ℝ) * (b - sq x)) = 0
        rw [ψ_deriv_low g1, mul_zero, zero_mul]
      rw [this, zero_mul]
    by_cases g2 : 1 ≤ (n : ℝ) * (sq x - a)
    · have : α = 0 := by
        show (n : ℝ) * deriv ψ ((n : ℝ) * (sq x - a)) * ψ ((n : ℝ) * (b - sq x)) = 0
        rw [ψ_deriv_high g2, mul_zero, zero_mul]
      rw [this, zero_mul]
    by_cases g3 : b ≤ sq x
    · have : α = 0 := by
        show (n : ℝ) * deriv ψ ((n : ℝ) * (sq x - a)) * ψ ((n : ℝ) * (b - sq x)) = 0
        rw [ψ_low (mul_nonpos_of_nonneg_of_nonpos hn0.le (by linarith)), mul_zero]
      rw [this, zero_mul]
    rw [not_le] at g1 g2 g3
    have g4 : 0 < sq x - a := (mul_pos_iff_of_pos_left hn0).1 g1
    have g5 : sq x - a < ε1 := lt_of_mul_lt_mul_left (g2.trans_le h5) hn0.le
    have g6 := h1' x ⟨by linarith, g3.le⟩ g5
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hn0.le (ψ_deriv_nonneg _)) (ψ_nonneg _)) g6.le
  have hβ : 0 ≤ β * rad V x := by
    by_cases g1 : (n : ℝ) * (b - sq x) ≤ 0
    · have : β = 0 := by
        show (n : ℝ) * deriv ψ ((n : ℝ) * (b - sq x)) * ψ ((n : ℝ) * (sq x - a)) = 0
        rw [ψ_deriv_low g1, mul_zero, zero_mul]
      rw [this, zero_mul]
    by_cases g2 : 1 ≤ (n : ℝ) * (b - sq x)
    · have : β = 0 := by
        show (n : ℝ) * deriv ψ ((n : ℝ) * (b - sq x)) * ψ ((n : ℝ) * (sq x - a)) = 0
        rw [ψ_deriv_high g2, mul_zero, zero_mul]
      rw [this, zero_mul]
    by_cases g3 : sq x ≤ a
    · have : β = 0 := by
        show (n : ℝ) * deriv ψ ((n : ℝ) * (b - sq x)) * ψ ((n : ℝ) * (sq x - a)) = 0
        rw [ψ_low (mul_nonpos_of_nonneg_of_nonpos hn0.le (by linarith)), mul_zero]
      rw [this, zero_mul]
    rw [not_le] at g1 g2 g3
    have g4 : 0 < b - sq x := (mul_pos_iff_of_pos_left hn0).1 g1
    have g5 : b - sq x < ε2 := lt_of_mul_lt_mul_left (g2.trans_le h6) hn0.le
    have g6 := h2' x ⟨g3.le, by linarith⟩ g5
    have g7 : 0 < rad V x := by
      have g8 : -rad V x < 0 := g6
      linarith
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hn0.le (ψ_deriv_nonneg _)) (ψ_nonneg _)) g7.le
  rw [e1]
  nlinarith [hα, hβ]

theorem sphere_ae {c : ℝ} (hc : 0 < c) : ∀ᵐ x : E3, sq x ≠ c := by
  have h : (volume : Measure E3) (Metric.sphere (0 : E3) (Real.sqrt c)) = 0 :=
    Measure.addHaar_sphere volume 0 _
  have h2 : ∀ᵐ x : E3, x ∉ Metric.sphere (0 : E3) (Real.sqrt c) := measure_eq_zero_iff_ae_notMem.1 h
  filter_upwards [h2] with x hx hs
  refine hx ?_
  rw [mem_sphere_zero_iff_norm, ← hs, ← sq_eq, Real.sqrt_sq (norm_nonneg x)]

theorem cut_tendsto {a b : ℝ} (ha : 0 < a) (hab : a < b) {g : E3 → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ => ∫ x, cut a b n x * g x) atTop (𝓝 (∫ x in Ann a b, g x)) := by
  have hm : MeasurableSet (Ann a b) := (Ann_compact a b).measurableSet
  rw [← integral_indicator hm]
  refine tendsto_integral_of_dominated_convergence ((Ann a b).indicator fun x => ‖g x‖)
    (fun n => ((cut_D a b n).sm.continuous.mul hg).aestronglyMeasurable) ?_ ?_ ?_
  · rw [integrable_indicator_iff hm]
    exact hg.norm.continuousOn.integrableOn_compact (Ann_compact a b)
  · refine fun n => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Ann a b
    · rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (cut_nonneg a b n x)]
      calc cut a b n x * ‖g x‖ ≤ 1 * ‖g x‖ :=
            mul_le_mul_of_nonneg_right (cut_le a b n x) (norm_nonneg _)
        _ = ‖g x‖ := one_mul _
    · rw [indicator_of_notMem hx]
      have h : sq x ≤ a ∨ b ≤ sq x := by
        by_contra h
        rw [not_or, not_le, not_le] at h
        exact hx ⟨h.1.le, h.2.le⟩
      rw [cut_out n h, zero_mul, norm_zero]
  · filter_upwards [sphere_ae ha, sphere_ae (ha.trans hab)] with x h1 h2
    by_cases hx : x ∈ Ann a b
    · rw [indicator_of_mem hx]
      have h3 := cut_lim (lt_of_le_of_ne hx.1 (Ne.symm h1)) (lt_of_le_of_ne hx.2 h2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h3] with n hn
      rw [hn, one_mul]
    · rw [indicator_of_notMem hx]
      have h : sq x ≤ a ∨ b ≤ sq x := by
        by_contra h
        rw [not_or, not_le, not_le] at h
        exact hx ⟨h.1.le, h.2.le⟩
      have h3 : (fun n : ℕ => cut a b n x * g x) = fun _ => 0 := by
        funext n
        rw [cut_out n h, zero_mul]
      rw [h3]
      exact tendsto_const_nhds

theorem on_ann {a b : ℝ} {g : E3 → ℝ} (hg : Continuous g) :
    IntegrableOn g (Ann a b) := hg.continuousOn.integrableOn_compact (Ann_compact a b)

/-- If the radial component is nonnegative on the outer sphere and nonpositive on the inner
sphere, then the integral of the divergence is nonnegative. -/
theorem sign {a b : ℝ} (ha : 0 < a) (hab : a < b) {V : Fin 3 → E3 → ℝ}
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hin : ∀ x, sq x = a → rad V x ≤ 0)
    (hout : ∀ x, sq x = b → 0 ≤ rad V x) : 0 ≤ ∫ x in Ann a b, dv V x := by
  let Z : Fin 3 → E3 → ℝ := fun i x => (sq x - (a + b) / 2) * x i
  have hZ : ∀ i, D3 (Z i) _ := fun i => (D3.sq.sub (D3.const ((a + b) / 2))).mul (D3.coord i)
  have hZr : ∀ x, rad Z x = (sq x - (a + b) / 2) * sq x := by
    intro x
    rw [rad, Fin.sum_univ_three]
    show x 0 * ((sq x - (a + b) / 2) * x 0) + x 1 * ((sq x - (a + b) / 2) * x 1) +
      x 2 * ((sq x - (a + b) / 2) * x 2) = _
    have h : sq x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := rfl
    linear_combination -(sq x - (a + b) / 2) * h
  have key : ∀ δ : ℝ, 0 < δ →
      0 ≤ (∫ x in Ann a b, dv V x) + δ * ∫ x in Ann a b, dv Z x := by
    intro δ hδ
    let W : Fin 3 → E3 → ℝ := fun i x => V i x + δ * Z i x
    have hW : ∀ i, D3 (W i) _ := fun i =>
      (D3.base (hV i)).add ((D3.const δ).mul (D3.base (hZ i).sm))
    have hr : ∀ x, rad W x = rad V x + δ * rad Z x := by
      intro x
      simp only [rad, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      show x i * (V i x + δ * Z i x) = _
      ring
    have hd : ∀ x, dv W x = dv V x + δ * dv Z x := by
      intro x
      simp only [dv, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine ((hW i).pd i x).trans ?_
      ring
    have h1 := strict_step (a := a) (b := b) (fun i => (hW i).sm)
      (fun x _ hx => by
        have h := hin x hx
        rw [hr, hZr, hx]
        have h2 : (a - (a + b) / 2) * a < 0 := mul_neg_of_neg_of_pos (by linarith) ha
        nlinarith [mul_neg_of_pos_of_neg hδ h2])
      (fun x _ hx => by
        have h := hout x hx
        rw [hr, hZr, hx]
        have h2 : 0 < (b - (a + b) / 2) * b := mul_pos (by linarith) (ha.trans hab)
        nlinarith [mul_pos hδ h2])
    have h2 := ge_of_tendsto (cut_tendsto ha hab (dv_cont fun i => (hW i).sm)) h1
    simp only [hd] at h2
    rw [integral_add (on_ann (dv_cont hV)) ((on_ann (dv_cont fun i => (hZ i).sm)).const_mul δ),
      integral_const_mul] at h2
    exact h2
  by_contra hneg
  rw [not_le] at hneg
  have hB := abs_nonneg (∫ x in Ann a b, dv Z x)
  have hB' := le_abs_self (∫ x in Ann a b, dv Z x)
  have hδ : 0 < -(∫ x in Ann a b, dv V x) / (2 * (|∫ x in Ann a b, dv Z x| + 1)) := by
    refine div_pos (by linarith) (by linarith)
  have h := key _ hδ
  have h3 : -(∫ x in Ann a b, dv V x) / (2 * (|∫ x in Ann a b, dv Z x| + 1)) *
      (∫ x in Ann a b, dv Z x) ≤
      -(∫ x in Ann a b, dv V x) / (2 * (|∫ x in Ann a b, dv Z x| + 1)) *
      (|∫ x in Ann a b, dv Z x| + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have h4 : -(∫ x in Ann a b, dv V x) / (2 * (|∫ x in Ann a b, dv Z x| + 1)) *
      (|∫ x in Ann a b, dv Z x| + 1) = -(∫ x in Ann a b, dv V x) / 2 := by
    have h5 : |∫ x in Ann a b, dv Z x| + 1 ≠ 0 := by linarith
    field_simp
  linarith

theorem flux_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) {V : Fin 3 → E3 → ℝ}
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hin : ∀ x, sq x = a ∨ sq x = b → rad V x = 0) :
    ∫ x in Ann a b, dv V x = 0 := by
  have h1 := sign ha hab hV (fun x hx => (hin x (Or.inl hx)).le)
    (fun x hx => (hin x (Or.inr hx)).ge)
  let W : Fin 3 → E3 → ℝ := fun i x => 0 - V i x
  have hW : ∀ i, D3 (W i) _ := fun i => (D3.const 0).sub (D3.base (hV i))
  have hr : ∀ x, rad W x = -rad V x := by
    intro x
    rw [rad, rad, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show x i * (0 - V i x) = _
    ring
  have hd : ∀ x, dv W x = -dv V x := by
    intro x
    rw [dv, dv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine ((hW i).pd i x).trans ?_
    ring
  have h2 := sign ha hab (fun i => (hW i).sm)
    (fun x hx => by rw [hr, hin x (Or.inl hx), neg_zero])
    (fun x hx => by rw [hr, hin x (Or.inr hx), neg_zero])
  simp only [hd] at h2
  rw [integral_neg] at h2
  linarith

/-! ### Boundary identities -/

/-- A function vanishing on a sphere has vanishing tangential derivatives there. -/
theorem tang {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ y : E3, ‖y‖ = r → g y = 0) {x v : E3} (hx : ‖x‖ = r) (hv : inner ℝ x v = 0) :
    fderiv ℝ g x v = 0 := by
  let κ : ℝ := ‖v‖ ^ 2 / r ^ 2
  have hκ : 0 ≤ κ := by positivity
  let φ : ℝ → ℝ := fun t => (Real.sqrt (1 + t ^ 2 * κ))⁻¹
  have hpos : ∀ t : ℝ, 0 < 1 + t ^ 2 * κ := fun t => by positivity
  have hφ0 : φ 0 = 1 := by
    simp [φ]
  have hφ : HasDerivAt φ 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * κ) 0 0 := by
      have h2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const κ).const_add 1
      exact h2.congr_deriv (by simp)
    have h3 := (h1.sqrt (hpos 0).ne').inv (Real.sqrt_pos.2 (hpos 0)).ne'
    exact h3.congr_deriv (by simp)
  let c : ℝ → E3 := fun t => φ t • (x + t • v)
  have hc0 : c 0 = x := by
    show φ 0 • (x + (0 : ℝ) • v) = x
    rw [hφ0, one_smul, zero_smul, add_zero]
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    rwa [one_smul] at h
  have hc : HasDerivAt c v 0 := by
    have h := hφ.smul hl
    exact h.congr_deriv (by rw [hφ0, one_smul, zero_smul, add_zero])
  have hn : ∀ t, ‖c t‖ = r := by
    intro t
    have h1 : ‖x + t • v‖ ^ 2 = r ^ 2 * (1 + t ^ 2 * κ) := by
      rw [norm_add_sq_real, inner_smul_right, hv, norm_smul, hx, Real.norm_eq_abs, mul_pow,
        sq_abs]
      show r ^ 2 + 2 * (t * 0) + t ^ 2 * ‖v‖ ^ 2 = r ^ 2 * (1 + t ^ 2 * (‖v‖ ^ 2 / r ^ 2))
      field_simp
      ring
    have h2 : ‖c t‖ ^ 2 = r ^ 2 := by
      show ‖φ t • (x + t • v)‖ ^ 2 = r ^ 2
      rw [norm_smul, mul_pow, h1, Real.norm_eq_abs, sq_abs]
      show ((Real.sqrt (1 + t ^ 2 * κ))⁻¹) ^ 2 * (r ^ 2 * (1 + t ^ 2 * κ)) = r ^ 2
      rw [inv_pow, Real.sq_sqrt (hpos t).le]
      have h3 := (hpos t).ne'
      field_simp
    exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 h2
  have h1 : HasFDerivAt g (fderiv ℝ g x) (c 0) := by
    rw [hc0]
    exact hfd hg x
  have h2 : HasDerivAt (fun t => g (c t)) (fderiv ℝ g x v) 0 := h1.comp_hasDerivAt 0 hc
  have h3 : (fun t => g (c t)) = fun _ => 0 := funext fun t => h0 _ (hn t)
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const 0 0)

theorem rot {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ y : E3, ‖y‖ = r → g y = 0) {x : E3} (hx : ‖x‖ = r) (i j : Fin 3) :
    x i * pd j g x - x j * pd i g x = 0 := by
  have hv : inner ℝ x (x i • e j - x j • e i) = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, e, e,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
    simp
    ring
  have h := tang hg hr h0 hx hv
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact h

/-- The second order information on the sphere, for one pair of coordinates. -/
theorem rot2 {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ y : E3, ‖y‖ = r → u y = 0) {x : E3} (hx : ‖x‖ = r) {i j : Fin 3} (hij : i ≠ j) :
    x i * (x i * pd j (pd j u) x - pd i u x - x j * pd j (pd i u) x) -
      x j * (pd j u x + x i * pd i (pd j u) x - x j * pd i (pd i u) x) = 0 := by
  have hL := ((D3.coord i).mul (D3.base (sm_pd hu j))).sub
    ((D3.coord j).mul (D3.base (sm_pd hu i)))
  have h := rot hL.sm hr (fun y hy => rot hu hr h0 hy i j) hx i j
  rw [hL.pd, hL.pd] at h
  simp only [if_true, if_neg hij, if_neg hij.symm] at h
  linear_combination h

/-! ### The vector fields -/

section Fields

variable (u : E3 → ℝ)

/-- The Laplacian written out. -/
noncomputable def ff (x : E3) : ℝ := pd 0 (pd 0 u) x + pd 1 (pd 1 u) x + pd 2 (pd 2 u) x

/-- The squared gradient. -/
noncomputable def gg (x : E3) : ℝ :=
  pd 0 u x * pd 0 u x + pd 1 u x * pd 1 u x + pd 2 u x * pd 2 u x

/-- The squared second derivatives. -/
noncomputable def hh (x : E3) : ℝ :=
  (pd 0 (pd 0 u) x ^ 2 + pd 0 (pd 1 u) x ^ 2 + pd 0 (pd 2 u) x ^ 2) +
  (pd 1 (pd 0 u) x ^ 2 + pd 1 (pd 1 u) x ^ 2 + pd 1 (pd 2 u) x ^ 2) +
  (pd 2 (pd 0 u) x ^ 2 + pd 2 (pd 1 u) x ^ 2 + pd 2 (pd 2 u) x ^ 2)

/-- `x · ∇u`. -/
noncomputable def pp (x : E3) : ℝ := x 0 * pd 0 u x + x 1 * pd 1 u x + x 2 * pd 2 u x

/-- Row `i` of `D²u ∇u`. -/
noncomputable def rr (i : Fin 3) (x : E3) : ℝ :=
  pd i (pd 0 u) x * pd 0 u x + pd i (pd 1 u) x * pd 1 u x + pd i (pd 2 u) x * pd 2 u x

/-- `x · D²u ∇u`. -/
noncomputable def mm (x : E3) : ℝ := x 0 * rr u 0 x + x 1 * rr u 1 x + x 2 * rr u 2 x

noncomputable def V1 (i : Fin 3) (x : E3) : ℝ := u x * pd i u x
noncomputable def V2 (i : Fin 3) (x : E3) : ℝ := u x * u x * x i
noncomputable def V3 (c b : ℝ) (i : Fin 3) (x : E3) : ℝ :=
  (ff u x * pd i u x - rr u i x) - c * ((b - sq x) * gg u x * x i)

end Fields

section Div

variable {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u)
include hu

theorem gg_eq : D3 (gg u) (fun i x => 2 * rr u i x) := by
  have h := (((D3.base (sm_pd hu 0)).mul (D3.base (sm_pd hu 0))).add
    ((D3.base (sm_pd hu 1)).mul (D3.base (sm_pd hu 1)))).add
    ((D3.base (sm_pd hu 2)).mul (D3.base (sm_pd hu 2)))
  refine ⟨h.sm, fun i x => (h.pd i x).trans ?_⟩
  simp only [rr]
  ring

theorem ff_D : D3 (ff u) (fun i x => pd i (pd 0 (pd 0 u)) x + pd i (pd 1 (pd 1 u)) x +
    pd i (pd 2 (pd 2 u)) x) :=
  ((D3.base (sm_pd (sm_pd hu 0) 0)).add (D3.base (sm_pd (sm_pd hu 1) 1))).add
    (D3.base (sm_pd (sm_pd hu 2) 2))

theorem rr_D (i : Fin 3) : D3 (rr u i) (fun k x =>
    (pd k (pd i (pd 0 u)) x * pd 0 u x + pd i (pd 0 u) x * pd k (pd 0 u) x) +
    (pd k (pd i (pd 1 u)) x * pd 1 u x + pd i (pd 1 u) x * pd k (pd 1 u) x) +
    (pd k (pd i (pd 2 u)) x * pd 2 u x + pd i (pd 2 u) x * pd k (pd 2 u) x)) :=
  (((D3.base (sm_pd (sm_pd hu 0) i)).mul (D3.base (sm_pd hu 0))).add
    ((D3.base (sm_pd (sm_pd hu 1) i)).mul (D3.base (sm_pd hu 1)))).add
    ((D3.base (sm_pd (sm_pd hu 2) i)).mul (D3.base (sm_pd hu 2)))

theorem third (i j : Fin 3) (x : E3) :
    pd i (pd i (pd j u)) x = pd j (pd i (pd i u)) x := by
  rw [pd_comm hu i j, pd_comm (sm_pd hu i) i j]

theorem V1_sm (i : Fin 3) : ContDiff ℝ ∞ (V1 u i) := hu.mul (sm_pd hu i)

theorem V1_dv (x : E3) : dv (V1 u) x = gg u x + u x * ff u x := by
  have h : ∀ i, pd i (V1 u i) x = pd i u x * pd i u x + u x * pd i (pd i u) x := fun i =>
    ((D3.base hu).mul (D3.base (sm_pd hu i))).pd i x
  rw [dv, Fin.sum_univ_three, h, h, h]
  simp only [gg, ff]
  ring

theorem V2_D (i : Fin 3) : D3 (V2 u i) (fun k x =>
    (pd k u x * u x + u x * pd k u x) * x i + u x * u x * (if i = k then 1 else 0)) :=
  ((D3.base hu).mul (D3.base hu)).mul (D3.coord i)

theorem V2_dv (x : E3) : dv (V2 u) x = 3 * (u x * u x) + 2 * (u x * pp u x) := by
  rw [dv, Fin.sum_univ_three, (V2_D hu 0).pd, (V2_D hu 1).pd, (V2_D hu 2).pd]
  simp only [if_true, pp]
  ring

theorem V3_D (c b : ℝ) (i : Fin 3) : D3 (V3 u c b i) (fun k x =>
    (((pd k (pd 0 (pd 0 u)) x + pd k (pd 1 (pd 1 u)) x + pd k (pd 2 (pd 2 u)) x) * pd i u x +
      ff u x * pd k (pd i u) x) -
      ((pd k (pd i (pd 0 u)) x * pd 0 u x + pd i (pd 0 u) x * pd k (pd 0 u) x) +
      (pd k (pd i (pd 1 u)) x * pd 1 u x + pd i (pd 1 u) x * pd k (pd 1 u) x) +
      (pd k (pd i (pd 2 u)) x * pd 2 u x + pd i (pd 2 u) x * pd k (pd 2 u) x))) -
    (0 * ((b - sq x) * gg u x * x i) +
      c * (((0 - 2 * x k) * gg u x + (b - sq x) * (2 * rr u k x)) * x i +
        (b - sq x) * gg u x * (if i = k then 1 else 0)))) :=
  (((ff_D hu).mul (D3.base (sm_pd hu i))).sub (rr_D hu i)).sub
    ((D3.const c).mul ((((D3.const b).sub D3.sq).mul (gg_eq hu)).mul (D3.coord i)))

theorem V3_dv (c b : ℝ) (x : E3) : dv (V3 u c b) x = ff u x ^ 2 - hh u x -
    c * (-2 * sq x * gg u x + 2 * (b - sq x) * mm u x + 3 * (b - sq x) * gg u x) := by
  rw [dv, Fin.sum_univ_three, (V3_D hu c b 0).pd, (V3_D hu c b 1).pd, (V3_D hu c b 2).pd]
  simp only [if_true]
  rw [third hu 0 1, third hu 0 2, third hu 1 0, third hu 1 2, third hu 2 0, third hu 2 1]
  have hs : sq x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := rfl
  have hf : ff u x = pd 0 (pd 0 u) x + pd 1 (pd 1 u) x + pd 2 (pd 2 u) x := rfl
  have hh' : hh u x = (pd 0 (pd 0 u) x ^ 2 + pd 0 (pd 1 u) x ^ 2 + pd 0 (pd 2 u) x ^ 2) +
    (pd 1 (pd 0 u) x ^ 2 + pd 1 (pd 1 u) x ^ 2 + pd 1 (pd 2 u) x ^ 2) +
    (pd 2 (pd 0 u) x ^ 2 + pd 2 (pd 1 u) x ^ 2 + pd 2 (pd 2 u) x ^ 2) := rfl
  have hm : mm u x = x 0 * rr u 0 x + x 1 * rr u 1 x + x 2 * rr u 2 x := rfl
  rw [hm, hh']
  linear_combination (-(ff u x)) * hf + (-2 * c * gg u x) * hs

end Div

/-- The radial component of `V3` on a sphere where `u` vanishes. -/
theorem V3_rad {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ y : E3, ‖y‖ = r → u y = 0) {x : E3} (hx : ‖x‖ = r) (c b : ℝ) :
    rad (V3 u c b) x = 2 * gg u x - c * ((b - sq x) * gg u x * sq x) := by
  have hs0 : 0 < sq x := by
    rw [← sq_eq, hx]
    positivity
  have hs : sq x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := rfl
  have a01 := rot hu hr h0 hx 0 1
  have a02 := rot hu hr h0 hx 0 2
  have a12 := rot hu hr h0 hx 1 2
  have b01 := rot2 hu hr h0 hx (i := 0) (j := 1) (by decide)
  have b02 := rot2 hu hr h0 hx (i := 0) (j := 2) (by decide)
  have b12 := rot2 hu hr h0 hx (i := 1) (j := 2) (by decide)
  have c0 : sq x * pd 0 u x = x 0 * pp u x := by
    simp only [pp]
    linear_combination (pd 0 u x) * hs - x 1 * a01 - x 2 * a02
  have c1 : sq x * pd 1 u x = x 1 * pp u x := by
    simp only [pp]
    linear_combination (pd 1 u x) * hs + x 0 * a01 - x 2 * a12
  have c2 : sq x * pd 2 u x = x 2 * pp u x := by
    simp only [pp]
    linear_combination (pd 2 u x) * hs + x 0 * a02 + x 1 * a12
  have d1 : sq x * gg u x = pp u x * pp u x := by
    have hp : pp u x = x 0 * pd 0 u x + x 1 * pd 1 u x + x 2 * pd 2 u x := rfl
    simp only [gg]
    linear_combination (pd 0 u x) * c0 + (pd 1 u x) * c1 + (pd 2 u x) * c2 - pp u x * hp
  have d2 : sq x * ff u x -
      (x 0 * (pd 0 (pd 0 u) x * x 0 + pd 0 (pd 1 u) x * x 1 + pd 0 (pd 2 u) x * x 2) +
      x 1 * (pd 1 (pd 0 u) x * x 0 + pd 1 (pd 1 u) x * x 1 + pd 1 (pd 2 u) x * x 2) +
      x 2 * (pd 2 (pd 0 u) x * x 0 + pd 2 (pd 1 u) x * x 1 + pd 2 (pd 2 u) x * x 2)) =
      2 * pp u x := by
    simp only [pp, ff]
    linear_combination (pd 0 (pd 0 u) x + pd 1 (pd 1 u) x + pd 2 (pd 2 u) x) * hs +
      b01 + b02 + b12
  have hrad : rad (V3 u c b) x = (pp u x * ff u x - mm u x) -
      c * ((b - sq x) * gg u x * sq x) := by
    rw [rad, Fin.sum_univ_three]
    simp only [V3, pp, mm]
    linear_combination (-c * (b - sq x) * gg u x) * (-hs)
  have hfin : sq x * (pp u x * ff u x - mm u x - 2 * gg u x) = 0 := by
    simp only [mm, rr]
    linear_combination (pp u x) * d2 - 2 * d1 -
      (x 0 * pd 0 (pd 0 u) x + x 1 * pd 1 (pd 0 u) x + x 2 * pd 2 (pd 0 u) x) * c0 -
      (x 0 * pd 0 (pd 1 u) x + x 1 * pd 1 (pd 1 u) x + x 2 * pd 2 (pd 1 u) x) * c1 -
      (x 0 * pd 0 (pd 2 u) x + x 1 * pd 1 (pd 2 u) x + x 2 * pd 2 (pd 2 u) x) * c2
  have h3 := (mul_eq_zero.1 hfin).resolve_left hs0.ne'
  rw [hrad]
  linarith

/-! ### Pointwise inequalities -/

theorem pp_le (u : E3 → ℝ) (x : E3) : pp u x ^ 2 ≤ sq x * gg u x := by
  simp only [pp, sq, gg]
  nlinarith [sq_nonneg (x 0 * pd 1 u x - x 1 * pd 0 u x),
    sq_nonneg (x 0 * pd 2 u x - x 2 * pd 0 u x), sq_nonneg (x 1 * pd 2 u x - x 2 * pd 1 u x)]

theorem mm_le (u : E3 → ℝ) (x : E3) (t : ℝ) :
    -(2 * t * mm u x) ≤ hh u x / 2 + 2 * t ^ 2 * (sq x * gg u x) := by
  have key : hh u x / 2 + 2 * t ^ 2 * (sq x * gg u x) + 2 * t * mm u x =
      (((pd 0 (pd 0 u) x + 2 * t * (x 0 * pd 0 u x)) ^ 2 +
        (pd 0 (pd 1 u) x + 2 * t * (x 0 * pd 1 u x)) ^ 2 +
        (pd 0 (pd 2 u) x + 2 * t * (x 0 * pd 2 u x)) ^ 2) +
      ((pd 1 (pd 0 u) x + 2 * t * (x 1 * pd 0 u x)) ^ 2 +
        (pd 1 (pd 1 u) x + 2 * t * (x 1 * pd 1 u x)) ^ 2 +
        (pd 1 (pd 2 u) x + 2 * t * (x 1 * pd 2 u x)) ^ 2) +
      ((pd 2 (pd 0 u) x + 2 * t * (x 2 * pd 0 u x)) ^ 2 +
        (pd 2 (pd 1 u) x + 2 * t * (x 2 * pd 1 u x)) ^ 2 +
        (pd 2 (pd 2 u) x + 2 * t * (x 2 * pd 2 u x)) ^ 2)) / 2 := by
    simp only [hh, mm, rr, sq, gg]
    ring
  have h : 0 ≤ hh u x / 2 + 2 * t ^ 2 * (sq x * gg u x) + 2 * t * mm u x := by
    rw [key]
    positivity
  linarith

theorem gg_nonneg (u : E3 → ℝ) (x : E3) : 0 ≤ gg u x := by
  simp only [gg]
  nlinarith [mul_self_nonneg (pd 0 u x), mul_self_nonneg (pd 1 u x), mul_self_nonneg (pd 2 u x)]

/-- The constant in front of the gradient. -/
noncomputable def KK (c b : ℝ) : ℝ := 2 * c * b + 2 * c ^ 2 * b ^ 3

noncomputable def MM (c b : ℝ) : ℝ := b / 2 + 1 + 2 * KK c b

theorem point {u : E3 → ℝ} {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {x : E3} (hs0 : 0 ≤ sq x)
    (hs : sq x ≤ b) :
    u x * u x + gg u x + hh u x ≤
      ((2 * b * MM c b / 3 + 2) * ff u x ^ 2 + 4 * MM c b / 3 * (gg u x + u x * ff u x)) +
      ((1 / 2 + MM c b / (3 * b)) * (3 * (u x * u x) + 2 * (u x * pp u x)) -
      2 * (ff u x ^ 2 - hh u x -
        c * (-2 * sq x * gg u x + 2 * (b - sq x) * mm u x + 3 * (b - sq x) * gg u x))) := by
  have hg := gg_nonneg u x
  have hK : 0 ≤ KK c b := by
    rw [KK]
    positivity
  have hM : 0 < MM c b := by
    rw [MM]
    positivity
  have h1 : u x * u x ≤ (3 * (u x * u x) + 2 * (u x * pp u x)) / 2 + b / 2 * gg u x := by
    have h2 := pp_le u x
    have h3 : sq x * gg u x ≤ b * gg u x := mul_le_mul_of_nonneg_right hs hg
    nlinarith [sq_nonneg (u x + pp u x)]
  have h4 : gg u x ≤ 4 / 3 * (gg u x + u x * ff u x) +
      1 / (3 * b) * (3 * (u x * u x) + 2 * (u x * pp u x)) + 2 * b / 3 * ff u x ^ 2 := by
    have h5 : -(u x * ff u x) ≤ 1 / (2 * b) * (u x * u x) + b / 2 * ff u x ^ 2 := by
      have h6 : 1 / (2 * b) * (u x * u x) + b / 2 * ff u x ^ 2 + u x * ff u x =
          1 / (2 * b) * (u x + b * ff u x) ^ 2 := by
        field_simp
        ring
      have h7 : 0 ≤ 1 / (2 * b) * (u x + b * ff u x) ^ 2 := by positivity
      linarith
    have h8 : 1 / (2 * b) * (u x * u x) ≤
        1 / (2 * b) * ((3 * (u x * u x) + 2 * (u x * pp u x)) / 2 + b / 2 * gg u x) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h9 : 1 / (2 * b) * ((3 * (u x * u x) + 2 * (u x * pp u x)) / 2 + b / 2 * gg u x) =
        3 / 4 * (1 / (3 * b) * (3 * (u x * u x) + 2 * (u x * pp u x))) + gg u x / 4 := by
      field_simp
      ring
    linarith
  have h10 : hh u x ≤ 2 * ff u x ^ 2 + 2 * KK c b * gg u x -
      2 * (ff u x ^ 2 - hh u x -
        c * (-2 * sq x * gg u x + 2 * (b - sq x) * mm u x + 3 * (b - sq x) * gg u x)) := by
    have h11 := mm_le u x (c * (b - sq x))
    have h12 : sq x * gg u x ≤ b * gg u x := mul_le_mul_of_nonneg_right hs hg
    have h13 : 0 ≤ (b - sq x) * gg u x := mul_nonneg (by linarith) hg
    have h14 : (b - sq x) ^ 2 ≤ b ^ 2 := by nlinarith
    have h15 : (b - sq x) ^ 2 * (sq x * gg u x) ≤ b ^ 2 * (b * gg u x) :=
      mul_le_mul h14 h12 (mul_nonneg hs0 hg) (by positivity)
    have h16 : 2 * (c * (b - sq x)) ^ 2 * (sq x * gg u x) ≤ 2 * c ^ 2 * b ^ 3 * gg u x := by
      have h17 := mul_le_mul_of_nonneg_left h15 (by positivity : 0 ≤ 2 * c ^ 2)
      calc 2 * (c * (b - sq x)) ^ 2 * (sq x * gg u x) =
            2 * c ^ 2 * ((b - sq x) ^ 2 * (sq x * gg u x)) := by ring
        _ ≤ 2 * c ^ 2 * (b ^ 2 * (b * gg u x)) := h17
        _ = 2 * c ^ 2 * b ^ 3 * gg u x := by ring
    have h18 : c * (sq x * gg u x) ≤ c * (b * gg u x) := mul_le_mul_of_nonneg_left h12 hc.le
    have h19 : 0 ≤ c * ((b - sq x) * gg u x) := mul_nonneg hc.le h13
    rw [KK]
    linarith
  have h20 := mul_le_mul_of_nonneg_left h4 hM.le
  have h21 : MM c b * gg u x = b / 2 * gg u x + gg u x + 2 * KK c b * gg u x := by
    rw [MM]
    ring
  have h22 : MM c b * (4 / 3 * (gg u x + u x * ff u x) +
      1 / (3 * b) * (3 * (u x * u x) + 2 * (u x * pp u x)) + 2 * b / 3 * ff u x ^ 2) =
      4 * MM c b / 3 * (gg u x + u x * ff u x) +
      MM c b / (3 * b) * (3 * (u x * u x) + 2 * (u x * pp u x)) +
      2 * b * MM c b / 3 * ff u x ^ 2 := by
    ring
  rw [h22, h21] at h20
  linarith

/-! ### Conclusion -/

theorem ann_eq {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₁ < r₂) :
    annulus r₁ r₂ = Ann (r₁ ^ 2) (r₂ ^ 2) := by
  ext x
  show r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂ ↔ r₁ ^ 2 ≤ sq x ∧ sq x ≤ r₂ ^ 2
  rw [← sq_eq, sq_le_sq₀ h1.le (norm_nonneg x), sq_le_sq₀ (norm_nonneg x) (h1.trans h2).le]

theorem norm_of_sq {r : ℝ} (hr : 0 < r) {x : E3} (h : sq x = r ^ 2) : ‖x‖ = r := by
  rw [← sq_eq] at h
  exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 h

theorem bound {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₁ < r₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E3 → ℝ, ContDiff ℝ ∞ u →
      (∀ x : E3, ‖x‖ = r₁ ∨ ‖x‖ = r₂ → u x = 0) →
      ∫ x in Ann (r₁ ^ 2) (r₂ ^ 2), (u x * u x + gg u x + hh u x) ≤
        C * ∫ x in Ann (r₁ ^ 2) (r₂ ^ 2), ff u x ^ 2 := by
  have hr2 : 0 < r₂ := h1.trans h2
  obtain ⟨a, ha'⟩ : ∃ a, a = r₁ ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = r₂ ^ 2 := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [ha']
    positivity
  have hb : 0 < b := by
    rw [hb']
    positivity
  have hab : a < b := by
    rw [ha', hb']
    nlinarith
  rw [← ha', ← hb']
  let c : ℝ := 2 / ((b - a) * a)
  have hc : 0 < c := div_pos two_pos (mul_pos (by linarith) ha)
  have hM : 0 < MM c b := by
    rw [MM, KK]
    positivity
  refine ⟨2 * b * MM c b / 3 + 2, by positivity, fun u hu h0 => ?_⟩
  have h01 : ∀ y : E3, ‖y‖ = r₁ → u y = 0 := fun y hy => h0 y (Or.inl hy)
  have h02 : ∀ y : E3, ‖y‖ = r₂ → u y = 0 := fun y hy => h0 y (Or.inr hy)
  have hn1 : ∀ x : E3, sq x = a → ‖x‖ = r₁ := fun x hx => norm_of_sq h1 (hx.trans ha')
  have hn2 : ∀ x : E3, sq x = b → ‖x‖ = r₂ := fun x hx => norm_of_sq hr2 (hx.trans hb')
  have hz : ∀ x : E3, sq x = a ∨ sq x = b → u x = 0 := by
    rintro x (hx | hx)
    · exact h01 x (hn1 x hx)
    · exact h02 x (hn2 x hx)
  have I1 : ∫ x in Ann a b, dv (V1 u) x = 0 := by
    refine flux_zero ha hab (V1_sm hu) fun x hx => ?_
    simp only [rad, V1, hz x hx, zero_mul, mul_zero, Finset.sum_const_zero]
  have I2 : ∫ x in Ann a b, dv (V2 u) x = 0 := by
    refine flux_zero ha hab (fun i => (V2_D hu i).sm) fun x hx => ?_
    simp only [rad, V2, hz x hx, zero_mul, mul_zero, Finset.sum_const_zero]
  have I3 : 0 ≤ ∫ x in Ann a b, dv (V3 u c b) x := by
    refine sign ha hab (fun i => (V3_D hu c b i).sm) (fun x hx => ?_) (fun x hx => ?_)
    · rw [V3_rad hu h1 h01 (hn1 x hx), hx]
      have h3 : c * ((b - a) * gg u x * a) = 2 * gg u x := by
        have h4 : (b - a) * a ≠ 0 := (mul_pos (by linarith) ha).ne'
        calc c * ((b - a) * gg u x * a) = 2 / ((b - a) * a) * ((b - a) * a) * gg u x := by ring
          _ = 2 * gg u x := by rw [div_mul_cancel₀ _ h4]
      rw [h3, sub_self]
    · rw [V3_rad hu hr2 h02 (hn2 x hx), hx, sub_self, zero_mul, zero_mul, mul_zero, sub_zero]
      exact mul_nonneg zero_le_two (gg_nonneg u x)
  have cu := hu.continuous
  have cd : ∀ i, Continuous (pd i u) := fun i => (sm_pd hu i).continuous
  have cdd : ∀ i j, Continuous (pd i (pd j u)) := fun i j => (sm_pd (sm_pd hu j) i).continuous
  have cf : Continuous (ff u) := (ff_D hu).sm.continuous
  have cg : Continuous (gg u) := (gg_eq hu).sm.continuous
  have ch : Continuous (hh u) := by
    have h3 : ∀ i j, Continuous (fun x => pd i (pd j u) x ^ 2) := fun i j => (cdd i j).pow 2
    exact ((((h3 0 0).add (h3 0 1)).add (h3 0 2)).add
      (((h3 1 0).add (h3 1 1)).add (h3 1 2))).add (((h3 2 0).add (h3 2 1)).add (h3 2 2))
  have c1 : Continuous (dv (V1 u)) := dv_cont (V1_sm hu)
  have c2 : Continuous (dv (V2 u)) := dv_cont fun i => (V2_D hu i).sm
  have c3 : Continuous (dv (V3 u c b)) := dv_cont fun i => (V3_D hu c b i).sm
  have i0 : IntegrableOn (fun x => (2 * b * MM c b / 3 + 2) * ff u x ^ 2) (Ann a b) :=
    on_ann (continuous_const.mul (cf.pow 2))
  have i1 : IntegrableOn (fun x => 4 * MM c b / 3 * dv (V1 u) x) (Ann a b) :=
    on_ann (continuous_const.mul c1)
  have i2 : IntegrableOn (fun x => (1 / 2 + MM c b / (3 * b)) * dv (V2 u) x) (Ann a b) :=
    on_ann (continuous_const.mul c2)
  have i3 : IntegrableOn (fun x => 2 * dv (V3 u c b) x) (Ann a b) :=
    on_ann (continuous_const.mul c3)
  have hle : ∫ x in Ann a b, (u x * u x + gg u x + hh u x) ≤
      ∫ x in Ann a b, (((2 * b * MM c b / 3 + 2) * ff u x ^ 2 +
        4 * MM c b / 3 * dv (V1 u) x) +
        ((1 / 2 + MM c b / (3 * b)) * dv (V2 u) x - 2 * dv (V3 u c b) x)) := by
    refine setIntegral_mono_on (on_ann (((cu.mul cu).add cg).add ch))
      ((i0.add i1).add (i2.sub i3)) (Ann_compact a b).measurableSet fun x hx => ?_
    rw [V1_dv hu, V2_dv hu, V3_dv hu]
    exact point hb hc (ha.le.trans hx.1) hx.2
  refine hle.trans ?_
  have i01 : IntegrableOn (fun x => (2 * b * MM c b / 3 + 2) * ff u x ^ 2 +
      4 * MM c b / 3 * dv (V1 u) x) (Ann a b) := i0.add i1
  have i23 : IntegrableOn (fun x => (1 / 2 + MM c b / (3 * b)) * dv (V2 u) x -
      2 * dv (V3 u c b) x) (Ann a b) := i2.sub i3
  have e1 : ∫ x in Ann a b, ((2 * b * MM c b / 3 + 2) * ff u x ^ 2 +
      4 * MM c b / 3 * dv (V1 u) x) =
      (2 * b * MM c b / 3 + 2) * (∫ x in Ann a b, ff u x ^ 2) := by
    refine (integral_add i0 i1).trans ?_
    rw [integral_const_mul, integral_const_mul, I1, mul_zero, add_zero]
  have e2 : ∫ x in Ann a b, ((1 / 2 + MM c b / (3 * b)) * dv (V2 u) x -
      2 * dv (V3 u c b) x) = -(2 * ∫ x in Ann a b, dv (V3 u c b) x) := by
    refine (integral_sub i2 i3).trans ?_
    rw [integral_const_mul, integral_const_mul, I2, mul_zero, zero_sub]
  refine (integral_add i01 i23).le.trans ?_
  rw [e1, e2]
  linarith

end OMA.T1M388876

theorem OMA.solution : type_of% @OMA.S_mo_388876.main := by
  intro r₁ r₂ h1 h2
  obtain ⟨C, hC, h⟩ := OMA.T1M388876.bound h1 h2
  refine ⟨Real.sqrt C, fun u hu h0 => ?_⟩
  rw [← Real.sqrt_mul hC]
  refine Real.sqrt_le_sqrt ?_
  have h3 := h u hu h0
  have e1 : OMA.S_mo_388876.H2NormSq (OMA.S_mo_388876.annulus r₁ r₂) u =
      ∫ x in OMA.T1M388876.Ann (r₁ ^ 2) (r₂ ^ 2),
        (u x * u x + OMA.T1M388876.gg u x + OMA.T1M388876.hh u x) := by
    rw [OMA.S_mo_388876.H2NormSq, OMA.T1M388876.ann_eq h1 h2]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Fin.sum_univ_three, OMA.T1M388876.gg, OMA.T1M388876.hh]
    ring
  have e2 : OMA.S_mo_388876.L2NormSq (OMA.S_mo_388876.annulus r₁ r₂)
      (OMA.S_mo_388876.lap u) =
      ∫ x in OMA.T1M388876.Ann (r₁ ^ 2) (r₂ ^ 2), OMA.T1M388876.ff u x ^ 2 := by
    rw [OMA.S_mo_388876.L2NormSq, OMA.T1M388876.ann_eq h1 h2]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [OMA.S_mo_388876.lap, Fin.sum_univ_three, OMA.T1M388876.ff]
  rw [e1, e2]
  exact h3
