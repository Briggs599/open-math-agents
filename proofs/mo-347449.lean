import OMAStatements.S_mo_347449
import Mathlib

namespace OMA.D264_347449

open Set Filter Topology Metric

theorem apriori {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (p : E) (hp : v p = 0) (L : NNReal) (δ : ℝ)
    (hL : LipschitzOnWith L v (closedBall p δ))
    (φ : ℝ → E → E) (h0 : ∀ x, φ 0 x = x)
    (hφ : ∀ x t, HasDerivAt (fun s => φ s x) (v (φ t x)) t)
    (x : E) (t : ℝ) (ht : 0 ≤ t) (hx : ‖x - p‖ * Real.exp (L * t) < δ) :
    ∀ s ∈ Icc (0 : ℝ) t, ‖φ s x - p‖ ≤ ‖x - p‖ * Real.exp (L * s) := by
  have hcont : Continuous (fun s => φ s x) :=
    continuous_iff_continuousAt.2 fun s => (hφ x s).continuousAt
  have hδ0 : 0 ≤ δ := le_trans (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hx.le
  have gron : ∀ T ∈ Icc (0 : ℝ) t, (∀ u ∈ Ico (0 : ℝ) T, φ u x ∈ closedBall p δ) →
      ∀ s ∈ Icc (0 : ℝ) T, ‖φ s x - p‖ ≤ ‖x - p‖ * Real.exp (L * s) := by
    intro T _ hin s hs
    have key := dist_le_of_trajectories_ODE_of_mem (v := fun _ => v)
      (s := fun _ => closedBall p δ) (K := L) (f := fun s => φ s x) (g := fun _ => p)
      (a := 0) (b := T) (δ := ‖x - p‖)
      (fun _ _ => hL) hcont.continuousOn (fun u _ => (hφ x u).hasDerivWithinAt) hin
      continuousOn_const
      (fun u _ => by
        show HasDerivWithinAt (fun _ => p) (v p) (Ici u) u
        rw [hp]
        exact hasDerivWithinAt_const _ _ _)
      (fun _ _ => mem_closedBall_self hδ0)
      (by
        show dist (φ 0 x) p ≤ ‖x - p‖
        rw [h0, dist_eq_norm]) s hs
    rw [dist_eq_norm, sub_zero] at key
    exact key
  have hin : ∀ u ∈ Icc (0 : ℝ) t, φ u x ∈ ball p δ := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨u0, hu0, hu0b⟩ := hcon
    set S : Set ℝ := Icc (0 : ℝ) t ∩ {u | δ ≤ ‖φ u x - p‖} with hS
    have hSc : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const ((hcont.sub continuous_const).norm))
    have hu0S : u0 ∈ S := by
      refine ⟨hu0, ?_⟩
      show δ ≤ ‖φ u0 x - p‖
      rw [mem_ball, dist_eq_norm, not_lt] at hu0b
      exact hu0b
    have hB : BddBelow S := ⟨0, fun u hu => hu.1.1⟩
    have hTS : sInf S ∈ S := hSc.csInf_mem ⟨u0, hu0S⟩ hB
    have hT : sInf S ∈ Icc (0 : ℝ) t := hTS.1
    have hbefore : ∀ u ∈ Ico (0 : ℝ) (sInf S), φ u x ∈ closedBall p δ := by
      intro u hu
      have hut : u ∈ Icc (0 : ℝ) t := ⟨hu.1, le_trans hu.2.le hT.2⟩
      have hnot : u ∉ S := fun huS => absurd (csInf_le hB huS) (not_le.2 hu.2)
      have hlt : ‖φ u x - p‖ < δ := by
        by_contra h
        exact hnot ⟨hut, not_lt.1 h⟩
      rw [mem_closedBall, dist_eq_norm]
      exact hlt.le
    have hbd := gron (sInf S) hT hbefore (sInf S) ⟨hT.1, le_rfl⟩
    have hmono : ‖x - p‖ * Real.exp (L * sInf S) ≤ ‖x - p‖ * Real.exp (L * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left hT.2 (NNReal.coe_nonneg L))) (norm_nonneg _)
    have h2 : δ ≤ ‖φ (sInf S) x - p‖ := hTS.2
    linarith
  exact gron t ⟨ht, le_rfl⟩ (fun u hu => ball_subset_closedBall (hin u ⟨hu.1, hu.2.le⟩))

theorem gb_lin (K ε x : ℝ) : gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs
  · ring
  · ring

theorem gb_nonneg (K : NNReal) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs with hK
  · rw [zero_add, one_mul]
    exact hx
  · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg K) (Ne.symm hK)
    have h1 : 1 ≤ Real.exp (K * x) := Real.one_le_exp (mul_nonneg hKpos.le hx)
    rw [zero_mul, zero_add]
    exact mul_nonneg (div_nonneg zero_le_one hKpos.le) (by linarith)

theorem pos_case {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E → E) (hv : ContDiff ℝ 1 v) (p : E) (hp : v p = 0)
    (φ : ℝ → E → E) (h0 : ∀ x, φ 0 x = x)
    (hφ : ∀ x t, HasDerivAt (fun s => φ s x) (v (φ t x)) t) (t : ℝ) (ht : 0 ≤ t) :
    HasFDerivAt (φ t) (NormedSpace.exp (t • fderiv ℝ v p)) p := by
  set A := fderiv ℝ v p with hA
  obtain ⟨L, U, hU, hL⟩ := (hv.contDiffAt (x := p)).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hL' : LipschitzOnWith L v (closedBall p (δ / 2)) :=
    hL.mono ((closedBall_subset_ball (by linarith)).trans hball)
  have hφp : φ t p = p := by
    have := apriori v p hp L (δ / 2) hL' φ h0 hφ p t ht
      (by rw [sub_self, norm_zero, zero_mul]; linarith) t ⟨ht, le_rfl⟩
    rw [sub_self, norm_zero, zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hdv : HasFDerivAt v A p := (hv.differentiable one_ne_zero p).hasFDerivAt
  have hW : ∀ _s : ℝ, LipschitzWith ‖A‖₊ (fun u : E => A (u - p)) := fun _ =>
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right, coe_nnnorm]
      exact A.le_opNorm (a - b)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hΓ := gb_nonneg ‖A‖₊ t ht
  set Γ := gronwallBound 0 ‖A‖₊ 1 t with hΓdef
  have hexp : 0 < Real.exp (L * t) := Real.exp_pos _
  set ε' := c / ((Γ + 1) * Real.exp (L * t)) with hε'
  have hε'pos : 0 < ε' := div_pos hc (mul_pos (by linarith) hexp)
  obtain ⟨ρ, hρ, hr⟩ : ∃ ρ > 0, ∀ y : E, dist y 0 < ρ →
      ‖v (p + y) - v p - A y‖ ≤ ε' * ‖y‖ :=
    Metric.eventually_nhds_iff.1 ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hdv).def hε'pos)
  have hη : 0 < min (δ / 2) ρ / Real.exp (L * t) := div_pos (lt_min (by linarith) hρ) hexp
  filter_upwards [ball_mem_nhds (0 : E) hη] with h hh
  rw [mem_ball, dist_zero_right] at hh
  have hsmall : ‖h‖ * Real.exp (L * t) < min (δ / 2) ρ := (lt_div_iff₀ hexp).1 hh
  have hsm1 : ‖h‖ * Real.exp (L * t) < δ / 2 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hsm2 : ‖h‖ * Real.exp (L * t) < ρ := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hxp : p + h - p = h := add_sub_cancel_left p h
  have hap := apriori v p hp L (δ / 2) hL' φ h0 hφ (p + h) t ht (by rw [hxp]; exact hsm1)
  rw [hxp] at hap
  -- the linear comparison flow
  have hg' : ∀ s : ℝ, HasDerivAt (fun r : ℝ => p + NormedSpace.exp (r • A) h)
      (A (NormedSpace.exp (s • A) h)) s := by
    intro s
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s).clm_apply (hasDerivAt_const s h)
    rw [map_zero, add_zero, ContinuousLinearMap.mul_apply] at h1
    exact h1.const_add p
  have hcf : Continuous (fun s => φ s (p + h)) :=
    continuous_iff_continuousAt.2 fun s => (hφ (p + h) s).continuousAt
  have hcg : Continuous (fun r : ℝ => p + NormedSpace.exp (r • A) h) :=
    continuous_iff_continuousAt.2 fun s => (hg' s).continuousAt
  have key := dist_le_of_approx_trajectories_ODE (v := fun _ u => A (u - p)) (K := ‖A‖₊)
    (f := fun s => φ s (p + h)) (g := fun r : ℝ => p + NormedSpace.exp (r • A) h)
    (f' := fun s => v (φ s (p + h))) (g' := fun s => A (NormedSpace.exp (s • A) h))
    (a := 0) (b := t) (εf := ε' * (‖h‖ * Real.exp (L * t))) (εg := 0) (δ := 0)
    hW hcf.continuousOn (fun s _ => (hφ (p + h) s).hasDerivWithinAt)
    (fun s hs => by
      show dist (v (φ s (p + h))) (A (φ s (p + h) - p)) ≤ ε' * (‖h‖ * Real.exp (L * t))
      have hb := hap s ⟨hs.1, hs.2.le⟩
      have hb2 : ‖h‖ * Real.exp (L * s) ≤ ‖h‖ * Real.exp (L * t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2.le (NNReal.coe_nonneg L)))
          (norm_nonneg _)
      have hy : dist (φ s (p + h) - p) 0 < ρ := by
        rw [dist_zero_right]
        linarith
      have hr1 := hr _ hy
      rw [add_sub_cancel, hp, sub_zero] at hr1
      rw [dist_eq_norm]
      calc ‖v (φ s (p + h)) - A (φ s (p + h) - p)‖ ≤ ε' * ‖φ s (p + h) - p‖ := hr1
        _ ≤ ε' * (‖h‖ * Real.exp (L * t)) :=
            mul_le_mul_of_nonneg_left (hb.trans hb2) hε'pos.le)
    hcg.continuousOn (fun s _ => (hg' s).hasDerivWithinAt)
    (fun s _ => by
      show dist (A (NormedSpace.exp (s • A) h)) (A (p + NormedSpace.exp (s • A) h - p)) ≤ 0
      simp only [add_sub_cancel_left, dist_self, le_refl])
    (by
      show dist (φ 0 (p + h)) (p + NormedSpace.exp ((0 : ℝ) • A) h) ≤ 0
      simp only [h0, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply, dist_self,
        le_refl])
    t ⟨ht, le_rfl⟩
  rw [add_zero, sub_zero, gb_lin, ← hΓdef] at key
  rw [hφp, sub_sub, ← dist_eq_norm]
  calc dist (φ t (p + h)) (p + NormedSpace.exp (t • A) h)
      ≤ ε' * (‖h‖ * Real.exp (L * t)) * Γ := key
    _ = c * ‖h‖ * (Γ / (Γ + 1)) := by
        have hΓ1 : Γ + 1 ≠ 0 := (by linarith : (0 : ℝ) < Γ + 1).ne'
        have hex : Real.exp (L * t) ≠ 0 := hexp.ne'
        rw [hε']
        field_simp
        try ring
    _ ≤ c * ‖h‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc.le (norm_nonneg _))
        rw [div_le_one (by linarith)]
        linarith
    _ = c * ‖h‖ := mul_one _

theorem solution_main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (v : E → E), ContDiff ℝ 1 v → ∀ p : E, v p = 0 →
    ∀ φ : ℝ → E → E, (∀ x, φ 0 x = x) →
    (∀ x t, HasDerivAt (fun s => φ s x) (v (φ t x)) t) →
    ∀ t : ℝ, HasFDerivAt (φ t) (NormedSpace.exp (t • fderiv ℝ v p)) p := by
  intro E _ _ _ v hv p hp φ h0 hφ t
  rcases le_or_gt 0 t with ht | ht
  · exact pos_case v hv p hp φ h0 hφ t ht
  · have hφ' : ∀ x s, HasDerivAt (fun r => φ (-r) x) (-v (φ (-s) x)) s := by
      intro x s
      have h2 := (hφ x (-s)).scomp s (hasDerivAt_neg s)
      rw [neg_one_smul] at h2
      exact h2
    have key := pos_case (fun x => -v x) hv.neg p (by show -v p = 0; rw [hp, neg_zero])
      (fun s x => φ (-s) x) (fun x => by show φ (-0) x = x; rw [neg_zero, h0]) hφ' (-t)
      (by linarith)
    have e1 : (-t) • fderiv ℝ (fun x => -v x) p = t • fderiv ℝ v p := by
      have hneg : (fun x => -v x) = -v := rfl
      rw [hneg, fderiv_neg, smul_neg, neg_smul, neg_neg]
    rw [e1] at key
    simp only [neg_neg] at key
    exact key

end OMA.D264_347449

theorem OMA.solution : type_of% @OMA.S_mo_347449.main := OMA.D264_347449.solution_main
