import OMAStatements.S_mo_146752
import Mathlib

namespace OMA.mo_146752_proof

open OMA.S_mo_146752 Filter Topology
open scoped ContDiff

section Borel

/-- A smooth bump on the line, equal to one on `[-1, 1]`. -/
noncomputable def chi : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def pj (j : ℕ) : ℝ → ℝ := fun y => y ^ j * chi y

lemma pj_contDiff (j : ℕ) : ContDiff ℝ ∞ (pj j) := by
  unfold pj
  exact (contDiff_id.pow j).mul chi.contDiff

lemma pj_hcs (j : ℕ) : HasCompactSupport (pj j) := by
  have h : HasCompactSupport ((fun y : ℝ => y ^ j) * ⇑chi) := chi.hasCompactSupport.mul_left
  exact h

lemma exists_M (i j : ℕ) : ∃ C, ∀ y, ‖iteratedFDeriv ℝ i (pj j) y‖ ≤ C :=
  ((pj_contDiff j).continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
    ((pj_hcs j).iteratedFDeriv i)

noncomputable def M (i j : ℕ) : ℝ := (exists_M i j).choose

lemma M_spec (i j : ℕ) (y : ℝ) : |iteratedDeriv i (pj j) y| ≤ M i j := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (exists_M i j).choose_spec y

lemma M_nonneg (i j : ℕ) : 0 ≤ M i j := (abs_nonneg _).trans (M_spec i j 0)

variable (a : ℕ → ℝ)

noncomputable def cc (j : ℕ) : ℝ := a j / (j.factorial : ℝ)

noncomputable def Mx (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, M i j

lemma Mx_nonneg (j : ℕ) : 0 ≤ Mx j := Finset.sum_nonneg (fun i _ => M_nonneg i j)

noncomputable def eps (j : ℕ) : ℝ := 1 / (1 + |cc a j| * Mx j * 2 ^ j)

lemma X_nonneg (j : ℕ) : 0 ≤ |cc a j| * Mx j * 2 ^ j :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (Mx_nonneg j)) (by positivity)

lemma eps_pos (j : ℕ) : 0 < eps a j := by
  unfold eps
  have := X_nonneg a j
  exact one_div_pos.mpr (by linarith)

lemma eps_le_one (j : ℕ) : eps a j ≤ 1 := by
  unfold eps
  have := X_nonneg a j
  rw [div_le_one (by linarith)]
  linarith

noncomputable def hh (j : ℕ) : ℝ → ℝ :=
  fun x => cc a j * eps a j ^ j * pj j ((eps a j)⁻¹ * x)

lemma hh_contDiff (j : ℕ) : ContDiff ℝ ∞ (hh a j) := by
  unfold hh
  exact contDiff_const.mul ((pj_contDiff j).comp (contDiff_const.mul contDiff_id))

lemma hh_iteratedDeriv (i j : ℕ) (x : ℝ) :
    iteratedDeriv i (hh a j) x =
      cc a j * eps a j ^ j * ((eps a j)⁻¹ ^ i * iteratedDeriv i (pj j) ((eps a j)⁻¹ * x)) := by
  have h1 := iteratedDeriv_const_mul_field (n := i) (x := x) (cc a j * eps a j ^ j)
    (fun y => pj j ((eps a j)⁻¹ * y))
  have h2 := iteratedDeriv_comp_const_mul (n := i)
    ((pj_contDiff j).of_le (by exact_mod_cast le_top)) ((eps a j)⁻¹)
  beta_reduce at h1
  unfold hh
  rw [h1, h2]

noncomputable def vv (i j : ℕ) : ℝ := |cc a j| * eps a j ^ j * ((eps a j)⁻¹ ^ i * M i j)

lemma vv_nonneg (i j : ℕ) : 0 ≤ vv a i j := by
  have he := eps_pos a j
  unfold vv
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg he.le _))
    (mul_nonneg (pow_nonneg (inv_nonneg.mpr he.le) _) (M_nonneg i j))

lemma hh_bound (i j : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ i (hh a j) x‖ ≤ vv a i j := by
  have he := eps_pos a j
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hh_iteratedDeriv, Real.norm_eq_abs]
  have hD := M_spec i j ((eps a j)⁻¹ * x)
  calc |cc a j * eps a j ^ j * ((eps a j)⁻¹ ^ i * iteratedDeriv i (pj j) ((eps a j)⁻¹ * x))|
      = |cc a j| * eps a j ^ j * ((eps a j)⁻¹ ^ i * |iteratedDeriv i (pj j) ((eps a j)⁻¹ * x)|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_inv, abs_of_pos he]
    _ ≤ vv a i j := by
        unfold vv
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hD (pow_nonneg (inv_nonneg.mpr he.le) _))
          (mul_nonneg (abs_nonneg _) (pow_nonneg he.le _))

lemma vv_le (i j : ℕ) (hij : i < j) : vv a i j ≤ (1 / 2) ^ j := by
  have he := eps_pos a j
  have he1 := eps_le_one a j
  have hM : M i j ≤ Mx j :=
    Finset.single_le_sum (fun k _ => M_nonneg k j) (Finset.mem_range.mpr hij)
  have hpow : eps a j ^ j * (eps a j)⁻¹ ^ i ≤ eps a j := by
    obtain ⟨m, hm⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
    have hs : eps a j ^ j = eps a j ^ i * eps a j ^ (m + 1) := by
      rw [← pow_add, ← hm]
    have hq : eps a j ^ j * (eps a j)⁻¹ ^ i = eps a j ^ (m + 1) := by
      rw [hs, mul_comm (eps a j ^ i), mul_assoc, ← mul_pow, mul_inv_cancel₀ he.ne', one_pow,
        mul_one]
    rw [hq]
    exact pow_le_of_le_one he.le he1 (by omega)
  have hP : 0 ≤ eps a j ^ j * (eps a j)⁻¹ ^ i :=
    mul_nonneg (pow_nonneg he.le _) (pow_nonneg (inv_nonneg.mpr he.le) _)
  have hX : 0 ≤ |cc a j| * Mx j := mul_nonneg (abs_nonneg _) (Mx_nonneg j)
  have hX2 := X_nonneg a j
  calc vv a i j = |cc a j| * M i j * (eps a j ^ j * (eps a j)⁻¹ ^ i) := by unfold vv; ring
    _ ≤ |cc a j| * Mx j * eps a j :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM (abs_nonneg _)) hpow hP hX
    _ ≤ (1 / 2) ^ j := by
        unfold eps
        rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
        linarith

lemma vv_summable (i : ℕ) : Summable (vv a i) := by
  refine Summable.of_norm_bounded_eventually (g := fun j : ℕ => (1 / 2 : ℝ) ^ j)
    summable_geometric_two ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_gt_atTop i] with j hj
  rw [Real.norm_eq_abs, abs_of_nonneg (vv_nonneg a i j)]
  exact vv_le a i j hj

noncomputable def gg : ℝ → ℝ := fun x => ∑' j, hh a j x

lemma gg_contDiff : ContDiff ℝ ∞ (gg a) :=
  contDiff_tsum (fun j => hh_contDiff a j) (fun i _ => vv_summable a i)
    (fun i j x _ => hh_bound a i j x)

lemma hh_eventually (j : ℕ) : hh a j =ᶠ[𝓝 0] fun x => cc a j * x ^ j := by
  have he := eps_pos a j
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) he] with x hx
  have hx' : (eps a j)⁻¹ * x ∈ Metric.closedBall (0 : ℝ) chi.rIn := by
    show (eps a j)⁻¹ * x ∈ Metric.closedBall (0 : ℝ) 1
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos he, inv_mul_le_iff₀ he]
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    linarith
  show cc a j * eps a j ^ j * (((eps a j)⁻¹ * x) ^ j * chi ((eps a j)⁻¹ * x)) = cc a j * x ^ j
  rw [chi.one_of_mem_closedBall hx', mul_one, mul_pow]
  have h1 : eps a j ^ j * (eps a j)⁻¹ ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ he.ne', one_pow]
  calc cc a j * eps a j ^ j * ((eps a j)⁻¹ ^ j * x ^ j)
      = cc a j * (eps a j ^ j * (eps a j)⁻¹ ^ j) * x ^ j := by ring
    _ = cc a j * x ^ j := by rw [h1, mul_one]

lemma hh_iteratedDeriv_zero (k j : ℕ) :
    iteratedDeriv k (hh a j) 0 = if k = j then a j else 0 := by
  rw [(hh_eventually a j).iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · unfold cc
    exact div_mul_cancel₀ _ (by positivity)
  · simp

lemma hh_iteratedFDeriv_zero_ne (k j : ℕ) (h : j ≠ k) : iteratedFDeriv ℝ k (hh a j) 0 = 0 := by
  rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hh_iteratedDeriv_zero,
    if_neg (Ne.symm h), norm_zero]

lemma gg_iteratedDeriv (k : ℕ) : iteratedDeriv k (gg a) 0 = a k := by
  have h1 : iteratedFDeriv ℝ k (gg a) 0 = iteratedFDeriv ℝ k (hh a k) 0 := by
    unfold gg
    rw [iteratedFDeriv_tsum_apply (fun j => hh_contDiff a j) (fun i _ => vv_summable a i)
      (fun i j x _ => hh_bound a i j x) le_top 0]
    exact tsum_eq_single k (fun j hj => hh_iteratedFDeriv_zero_ne a k j hj)
  calc iteratedDeriv k (gg a) 0 = iteratedFDeriv ℝ k (gg a) 0 (fun _ => 1) := rfl
    _ = iteratedFDeriv ℝ k (hh a k) 0 (fun _ => 1) := by rw [h1]
    _ = iteratedDeriv k (hh a k) 0 := rfl
    _ = a k := by rw [hh_iteratedDeriv_zero, if_pos rfl]

end Borel

section Lift

variable {d : ℕ} (hd : 0 < d)

def i0 : Fin d := ⟨0, hd⟩

noncomputable def e0 : Ambient d := fun j => if j = i0 hd then 1 else 0

noncomputable def Lin : ℝ →L[ℝ] Ambient d := (ContinuousLinearMap.id ℝ ℝ).smulRight (e0 hd)

noncomputable def beta (d : ℕ) : ContDiffBump (0 : Ambient d) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def Ffun (a : ℕ → ℝ) : Ambient d → ℝ := fun x => gg a (x (i0 hd)) * beta d x

lemma Ffun_contDiff (a : ℕ → ℝ) : ContDiff ℝ ∞ (Ffun hd a) := by
  unfold Ffun
  exact ((gg_contDiff a).comp (contDiff_apply ℝ ℝ (i0 hd))).mul (beta d).contDiff

lemma Ffun_hcs (a : ℕ → ℝ) : HasCompactSupport (Ffun hd a) := by
  have h : HasCompactSupport ((fun x : Ambient d => gg a (x (i0 hd))) * ⇑(beta d)) :=
    (beta d).hasCompactSupport.mul_left
  exact h

noncomputable def Ftest (a : ℕ → ℝ) : Test d where
  toFun := Ffun hd a
  contDiff' := Ffun_contDiff hd a
  hasCompactSupport' := Ffun_hcs hd a
  tsupport_subset' := by simp

lemma Lin_apply (t : ℝ) : Lin hd t = t • e0 hd := by
  simp [Lin]

lemma Ffun_line (a : ℕ → ℝ) : (Ffun hd a ∘ Lin hd) =ᶠ[𝓝 0] gg a := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have hmem : Lin hd t ∈ Metric.closedBall (0 : Ambient d) (beta d).rIn := by
    show Lin hd t ∈ Metric.closedBall (0 : Ambient d) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)
    rw [Lin_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    by_cases hj : j = i0 hd
    · simpa [e0, hj] using ht.le
    · simp [e0, hj]
  show gg a ((Lin hd t) (i0 hd)) * beta d (Lin hd t) = gg a t
  rw [(beta d).one_of_mem_closedBall hmem, mul_one, Lin_apply, Pi.smul_apply, smul_eq_mul]
  simp [e0]

lemma Ffun_deriv (a : ℕ → ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (Ffun hd a) 0 (fun _ => e0 hd) = a k := by
  have h1 : iteratedDeriv k (Ffun hd a ∘ Lin hd) 0 = a k := by
    rw [(Ffun_line hd a).iteratedDeriv_eq k, gg_iteratedDeriv]
  have h2 := (Lin hd).iteratedFDeriv_comp_right (Ffun_contDiff hd a) 0 (i := k)
    (by exact_mod_cast le_top)
  rw [← h1, iteratedDeriv_eq_iteratedFDeriv, h2,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  congr 1
  funext _
  rw [Lin_apply, one_smul]

noncomputable def Sk (k : ℕ) : Schwartz d →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ (0 : Ambient d)).comp
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Ambient d) ℝ).comp
      (LineDeriv.iteratedLineDerivOpCLM ℝ (Schwartz d) (fun _ : Fin k => e0 hd)))

lemma Sk_apply (k : ℕ) (φ : Schwartz d) :
    Sk hd k φ = iteratedFDeriv ℝ k (⇑φ) 0 (fun _ => e0 hd) := by
  simp only [Sk, ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
    SchwartzMap.toBoundedContinuousFunctionCLM_apply, LineDeriv.iteratedLineDerivOpCLM_apply]
  exact SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv

end Lift

theorem not_main : ¬ ∃ d : ℕ, 0 < d ∧ ∃ B : BanachTests d, StrictlyContainsTempered B := by
  rintro ⟨d, hd, B, hB⟩
  letI := B.normed
  letI := B.scalars
  have h2 : ∀ S : Schwartz d →L[ℝ] ℝ, ∃ T : B.space →L[ℝ] ℝ,
      ∀ f : Test d, T (B.includeTest f) = S (asSchwartz f) := hB.2.1
  choose T hT using fun k : ℕ => h2 (Sk hd k)
  obtain ⟨k, hk⟩ :=
    exists_nat_gt ‖B.includeTest (Ftest hd (fun k => (k : ℝ) * (‖T k‖ + 1)))‖
  have hval : T k (B.includeTest (Ftest hd (fun k => (k : ℝ) * (‖T k‖ + 1)))) =
      (k : ℝ) * (‖T k‖ + 1) := by
    rw [hT k, Sk_apply]
    exact Ffun_deriv hd (fun k => (k : ℝ) * (‖T k‖ + 1)) k
  have hle : T k (B.includeTest (Ftest hd (fun k => (k : ℝ) * (‖T k‖ + 1)))) ≤
      ‖T k‖ * ‖B.includeTest (Ftest hd (fun k => (k : ℝ) * (‖T k‖ + 1)))‖ := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    exact (T k).le_opNorm _
  have hT0 : 0 ≤ ‖T k‖ := norm_nonneg _
  have hN0 : 0 ≤ ‖B.includeTest (Ftest hd (fun k => (k : ℝ) * (‖T k‖ + 1)))‖ := norm_nonneg _
  rw [hval] at hle
  nlinarith [mul_le_mul_of_nonneg_left hk.le hT0]

end OMA.mo_146752_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146752.main) := OMA.mo_146752_proof.not_main
