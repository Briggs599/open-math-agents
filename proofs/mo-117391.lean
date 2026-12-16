import OMAStatements.S_mo_117391
import Mathlib

/-! Own disproof (D22 draft, completed by D72). Comparison maps of a smooth limit are only determined up to diffeomorphism, and
a rescaling is not a rotation. Take `n = 1`, every `g k` the Euclidean metric and the limit `h` four
times the Euclidean metric. All are flat (zero Christoffel map), complete, rotationally invariant,
have injectivity radius `≥ 1` at the origin, and `g k` converges to `h` via the maps `x ↦ 2 • x`.
But any linear isometry `A` pulls `g k` back to the Euclidean metric, which never converges to
`h`. -/

namespace OMA.P_mo_117391
open OMA.S_mo_117391 Filter Set
open scoped Topology

noncomputable def ip (n : ℕ) : E n →L[ℝ] E n →L[ℝ] ℝ := innerSL ℝ

lemma ip_apply (n : ℕ) (u v : E n) : ip n u v = inner ℝ u v := by
  first
    | rfl
    | simp [ip]

noncomputable def M (n : ℕ) (c : ℝ) (hc : 0 < c) : Metric n where
  form := fun _ => c • ip n
  smooth := contDiff_const
  symmetric := by
    intro x u v
    simp only [ContinuousLinearMap.smul_apply, ip_apply, smul_eq_mul, real_inner_comm]
  positive := by
    intro x u hu
    simp only [ContinuousLinearMap.smul_apply, ip_apply, smul_eq_mul]
    exact mul_pos hc (real_inner_self_pos.mpr hu)

lemma M_form (n : ℕ) (c : ℝ) (hc : 0 < c) (x u v : E n) :
    (M n c hc).form x u v = c * inner ℝ u v := by
  simp only [M, ContinuousLinearMap.smul_apply, ip_apply, smul_eq_mul]

noncomputable def flat (n : ℕ) (c : ℝ) (hc : 0 < c) : Connection (M n c hc) where
  gamma := fun _ => 0
  smooth := contDiff_const
  torsionFree := by intro x u v; simp
  compatible := by
    intro x u v w
    have : (fun y => (M n c hc).form y v w) = fun _ => c * inner ℝ v w := by
      funext y; exact M_form n c hc y v w
    rw [this, fderiv_const_apply]
    simp

lemma curv_zero (n : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ (j : ℕ) (x : E n) (v : Fin (j + 3) → E n), curvatureDeriv (flat n c hc) j x v = 0 := by
  intro j
  induction j with
  | zero =>
    intro x v
    simp [curvatureDeriv, curvature, flat]
  | succ j ih =>
    intro x v
    have h0 : (fun y => curvatureDeriv (flat n c hc) j y (fun i : Fin (j + 3) => v i.succ))
        = fun _ => 0 := funext fun y => ih y _
    have hg : (flat n c hc).gamma = fun _ => 0 := rfl
    first
      | (simp only [curvatureDeriv, covDeriv, ih]
         simp [flat]
         done)
      | (show fderiv ℝ (fun y => curvatureDeriv (flat n c hc) j y (fun i : Fin (j + 3) => v i.succ)) x (v 0)
            + (flat n c hc).gamma x (v 0) (curvatureDeriv (flat n c hc) j x (fun i : Fin (j + 3) => v i.succ))
            - ∑ i : Fin (j + 3), curvatureDeriv (flat n c hc) j x
                (Function.update (fun i : Fin (j + 3) => v i.succ) i
                  ((flat n c hc).gamma x (v 0) ((fun i : Fin (j + 3) => v i.succ) i))) = 0
         rw [h0, hg]
         simp [ih]
         done)
      | (simp only [curvatureDeriv, covDeriv]
         rw [h0]
         simp [ih, hg])

lemma hasDerivAt_line (n : ℕ) (x v : E n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => x + t • v) v t := by
  have h := (hasDerivAt_id t).smul_const v
  simp only [id, one_smul] at h
  exact h.const_add x

lemma deriv_line (n : ℕ) (x v : E n) : deriv (fun t : ℝ => x + t • v) = fun _ => v := by
  funext t; exact (hasDerivAt_line n x v t).deriv

lemma geodesic_line (n : ℕ) (c : ℝ) (hc : 0 < c) (x v : E n) :
    Geodesic (flat n c hc) (fun t : ℝ => x + t • v) := by
  unfold Geodesic
  refine ⟨contDiff_const.add (contDiff_id.smul contDiff_const), ?_⟩
  intro t
  rw [deriv_line n x v, deriv_const]
  simp [flat]

lemma complete_flat (n : ℕ) (c : ℝ) (hc : 0 < c) : Complete (flat n c hc) := by
  intro x v
  refine ⟨fun t : ℝ => x + t • v, geodesic_line n c hc x v, by simp, ?_⟩
  rw [deriv_line n x v]

lemma rotational_M (n : ℕ) (c : ℝ) (hc : 0 < c) : Rotational (M n c hc) := by
  intro A _ x u v
  rw [M_form, M_form, A.inner_map_map]

lemma inj_flat (n : ℕ) (c : ℝ) (hc : 0 < c) : InjectivityAtLeast (flat n c hc) 1 := by
  have hB : IsOpen {v : E n | (M n c hc).form 0 v v < (1 : ℝ) ^ 2} := by
    have hcont : Continuous fun v : E n => (M n c hc).form 0 v v := by
      have : (fun v : E n => (M n c hc).form 0 v v) = fun v => c * inner ℝ v v := by
        funext v; exact M_form n c hc 0 v v
      rw [this]
      exact continuous_const.mul (continuous_id.inner continuous_id)
    exact isOpen_lt hcont continuous_const
  unfold InjectivityAtLeast
  intro B
  refine ⟨id, ?_, ?_⟩
  · unfold DiffeoOn
    refine ⟨hB, ?_, contDiffOn_id, id, contDiffOn_id, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [Set.image_id]
    exact hB
  intro v _
  refine ⟨fun t : ℝ => 0 + t • v, geodesic_line n c hc 0 v, by simp, ?_, by simp⟩
  rw [deriv_line n 0 v]

lemma curvBounds (n : ℕ) (c : ℝ) (hc : 0 < c) :
    UniformCurvatureBounds (g := fun _ : ℕ => M n c hc) (fun _ => flat n c hc) := by
  intro j
  refine ⟨0, le_rfl, ?_⟩
  intro k x v _
  simp [curv_zero, M_form]

noncomputable def T (n : ℕ) : E n →L[ℝ] E n := (2 : ℝ) • ContinuousLinearMap.id ℝ (E n)

lemma T_apply (n : ℕ) (x : E n) : T n x = (2 : ℝ) • x := by
  simp [T]

lemma T_image (n : ℕ) : (T n : E n → E n) '' univ = univ := by
  refine Set.eq_univ_of_forall fun y => ⟨(1 / 2 : ℝ) • y, trivial, ?_⟩
  rw [T_apply, smul_smul]
  norm_num

lemma pull_T (n : ℕ) (u v : E n) :
    pullback (M n 1 one_pos) (T n) u v = fun x => (M n 4 (by norm_num)).form x u v := by
  funext x
  simp only [pullback, ContinuousLinearMap.fderiv, M_form, T_apply, real_inner_smul_left,
    real_inner_smul_right]
  ring

lemma tuo_of_eq {α β : Type} [UniformSpace β] {F : ℕ → α → β} {G : α → β} {s : Set α}
    (h : ∀ k, F k = G) : TendstoUniformlyOn F G atTop s := by
  intro U hU
  exact Filter.Eventually.of_forall fun k x _ => by rw [h k]; exact refl_mem_uniformity hU

lemma limit_T (n : ℕ) :
    SmoothLimit (fun _ : ℕ => M n 1 one_pos) (M n 4 (by norm_num)) := by
  unfold SmoothLimit SmoothPullbacks
  refine ⟨fun _ => univ, fun _ => (T n : E n → E n), monotone_const, Set.iUnion_const _, ?_, ?_⟩
  · intro k
    unfold DiffeoOn
    refine ⟨trivial, map_zero (T n), isOpen_univ, ?_,
      (T n).contDiff.contDiffOn, fun y => (1 / 2 : ℝ) • y,
      (contDiff_id.const_smul (1 / 2 : ℝ)).contDiffOn, ?_, ?_⟩
    · show IsOpen ((T n : E n → E n) '' univ)
      rw [T_image]
      exact isOpen_univ
    · intro x _
      show (1 / 2 : ℝ) • (T n x) = x
      rw [T_apply, smul_smul]
      norm_num
    · intro y _
      show T n ((1 / 2 : ℝ) • y) = y
      rw [T_apply, smul_smul]
      norm_num
  · intro m u v K _
    exact tuo_of_eq fun k => congrArg (iteratedFDeriv ℝ m) (pull_T n u v)

lemma pull_iso (n : ℕ) (A : E n ≃ₗᵢ[ℝ] E n) (u v : E n) :
    pullback (M n 1 one_pos) (⇑A) u v = fun _ => inner ℝ u v := by
  funext x
  first
    | simp [pullback, LinearIsometryEquiv.fderiv, M_form, LinearIsometryEquiv.inner_map_map]
    | (have hd : fderiv ℝ (⇑A) x = (A.toContinuousLinearEquiv : E n →L[ℝ] E n) := by
         first
           | exact A.fderiv
           | exact A.toContinuousLinearEquiv.fderiv
       show (M n 1 one_pos).form (A x) (fderiv ℝ (⇑A) x u) (fderiv ℝ (⇑A) x v) = inner ℝ u v
       rw [hd]
       show (M n 1 one_pos).form (A x) (A u) (A v) = inner ℝ u v
       rw [M_form, A.inner_map_map, one_mul])

end OMA.P_mo_117391

open OMA.P_mo_117391 OMA.S_mo_117391 Filter Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117391.main) := by
  intro H
  obtain ⟨σ, A, -, -, hconv⟩ := H 1 (fun _ => M 1 1 one_pos) (M 1 4 (by norm_num))
    (fun _ => flat 1 1 one_pos) (flat 1 4 (by norm_num))
    (fun _ => complete_flat 1 1 one_pos) (complete_flat 1 4 (by norm_num))
    (fun _ => rotational_M 1 1 one_pos) (rotational_M 1 4 (by norm_num))
    (curvBounds 1 1 one_pos) ⟨1, one_pos, fun _ => inj_flat 1 1 one_pos⟩ (limit_T 1)
  obtain ⟨e, hne⟩ : ∃ e : E 1, e ≠ 0 := by
    refine ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ), fun h => ?_⟩
    have h1 := EuclideanSpace.norm_single (0 : Fin 1) (1 : ℝ)
    rw [h, norm_zero, norm_one] at h1
    exact zero_ne_one h1
  have hpos : 0 < inner ℝ e e := real_inner_self_pos.mpr hne
  have h1 := (hconv 0 e e {0} isCompact_singleton).tendsto_at (mem_singleton 0)
  have h2 := h1.norm
  simp only [norm_iteratedFDeriv_zero, Function.comp_apply, pull_iso, M_form] at h2
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos,
    abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hpos)] at h3
  linarith
