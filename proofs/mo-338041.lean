import OMAStatements.S_mo_338041

/-! Own proof of mo-338041 (lane D228). -/
namespace OMA.S_mo_338041
namespace P228

open Set Filter Topology
open scoped RealInnerProductSpace

theorem key_curve (c : ℝ → Space) (S : Set ℝ) (hS : IsOpen S) (h0 : (0:ℝ) ∈ S)
    (hc : ContDiffOn ℝ 2 c S) (hmax : IsLocalMax (fun t => ⟪c t, c t⟫) 0) :
    ⟪c 0, deriv c 0⟫ = 0 ∧
      ⟪deriv c 0, deriv c 0⟫ + ⟪c 0, deriv (deriv c) 0⟫ ≤ 0 := by
  have hdiff : ∀ t ∈ S, HasDerivAt c (deriv c t) t := fun t ht =>
    ((hc.differentiableOn (by norm_num)).differentiableAt (hS.mem_nhds ht)).hasDerivAt
  have hc' : ContDiffOn ℝ 1 (deriv c) S := hc.deriv_of_isOpen hS (le_of_eq one_add_one_eq_two)
  have hdd : HasDerivAt (deriv c) (deriv (deriv c) 0) 0 :=
    ((hc'.differentiableOn (by norm_num)).differentiableAt (hS.mem_nhds h0)).hasDerivAt
  set G : ℝ → ℝ := fun t => ⟪c t, c t⟫ with hG
  have hGd : ∀ t ∈ S, deriv G t = ⟪c t, deriv c t⟫ + ⟪deriv c t, c t⟫ := fun t ht =>
    ((hdiff t ht).inner ℝ (hdiff t ht)).deriv
  have hd0 : deriv G 0 = 0 := hmax.deriv_eq_zero
  have hfirst : ⟪c 0, deriv c 0⟫ = 0 := by
    have h := hGd 0 h0
    rw [hd0, real_inner_comm (c 0) (deriv c 0)] at h
    linarith
  refine ⟨hfirst, ?_⟩
  have hev : deriv G =ᶠ[𝓝 0] fun t => ⟪c t, deriv c t⟫ + ⟪deriv c t, c t⟫ :=
    Filter.eventually_of_mem (hS.mem_nhds h0) (fun t ht => hGd t ht)
  have hD2 : HasDerivAt (fun t => ⟪c t, deriv c t⟫ + ⟪deriv c t, c t⟫)
      ((⟪c 0, deriv (deriv c) 0⟫ + ⟪deriv c 0, deriv c 0⟫) +
        (⟪deriv c 0, deriv c 0⟫ + ⟪deriv (deriv c) 0, c 0⟫)) 0 :=
    ((hdiff 0 h0).inner ℝ hdd).add (hdd.inner ℝ (hdiff 0 h0))
  have h2 : deriv (deriv G) 0 =
      (⟪c 0, deriv (deriv c) 0⟫ + ⟪deriv c 0, deriv c 0⟫) +
        (⟪deriv c 0, deriv c 0⟫ + ⟪deriv (deriv c) 0, c 0⟫) :=
    hev.deriv_eq.trans hD2.deriv
  rw [real_inner_comm (c 0) (deriv (deriv c) 0)] at h2
  by_contra hneg
  have hpos : deriv (deriv G) 0 > 0 := by rw [h2]; linarith
  have hcontG : ContinuousAt G 0 := ((hdiff 0 h0).inner ℝ (hdiff 0 h0)).continuousAt
  have hmin : IsLocalMin G 0 := isLocalMin_of_deriv_deriv_pos hpos hd0 hcontG
  have hmin' : ∀ᶠ t in 𝓝 (0:ℝ), G 0 ≤ G t := hmin
  have hmax' : ∀ᶠ t in 𝓝 (0:ℝ), G t ≤ G 0 := hmax
  have hconst : ∀ᶠ t in 𝓝 (0:ℝ), G t = G 0 :=
    (hmin'.and hmax').mono fun t ht => le_antisymm ht.2 ht.1
  have hd' : deriv G =ᶠ[𝓝 0] fun _ => (0:ℝ) :=
    hconst.eventually_nhds.mono fun t ht => by
      have e : deriv G t = deriv (fun _ => G 0) t := Filter.EventuallyEq.deriv_eq ht
      rw [e]
      simp
  have hz : deriv (deriv G) 0 = 0 := by
    rw [hd'.deriv_eq]
    simp
  linarith

theorem mainP : ¬ ∃ s : Set Space, s.Nonempty ∧ IsCompact s ∧ HasVanishingNullExpansion s := by
  rintro ⟨s, hne, hcpt, hv⟩
  obtain ⟨p, hp, hpmax⟩ :=
    hcpt.exists_isMaxOn hne (continuous_norm : Continuous fun a : Space => ‖a‖).continuousOn
  obtain ⟨U, V, X, hU, h0U, hV, hpV, hX0, hemb, himg, hcd, hinj, hrest⟩ := hv p hp
  obtain ⟨hu, hv1, huv, a, b, hab⟩ := hrest
  have bound : ∀ z ∈ U, ⟪X z, X z⟫ ≤ ⟪X (0, 0), X (0, 0)⟫ := by
    intro z hz
    have hm : X z ∈ X '' U := ⟨z, hz, rfl⟩
    rw [himg] at hm
    have hle : ‖X z‖ ≤ ‖p‖ := isMaxOn_iff.mp hpmax _ hm.1
    rw [hX0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  -- first curve
  have hS1 : IsOpen {t : ℝ | (t, (0:ℝ)) ∈ U} := hU.preimage (Continuous.prodMk_left (0:ℝ))
  have h01 : (0:ℝ) ∈ {t : ℝ | (t, (0:ℝ)) ∈ U} := h0U
  have hc1' : ContDiffOn ℝ 2 (X ∘ fun t : ℝ => (t, (0:ℝ))) {t : ℝ | (t, (0:ℝ)) ∈ U} :=
    hcd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun t ht => ht)
  have hc1 : ContDiffOn ℝ 2 (firstCurve X) {t : ℝ | (t, (0:ℝ)) ∈ U} := hc1'
  have hm1 : IsLocalMax (fun t => ⟪firstCurve X t, firstCurve X t⟫) 0 :=
    Filter.eventually_of_mem (hS1.mem_nhds h01) (fun t ht => bound (t, 0) ht)
  -- second curve
  have hS2 : IsOpen {t : ℝ | ((0:ℝ), t) ∈ U} := hU.preimage (Continuous.prodMk_right (0:ℝ))
  have h02 : (0:ℝ) ∈ {t : ℝ | ((0:ℝ), t) ∈ U} := h0U
  have hc2' : ContDiffOn ℝ 2 (X ∘ fun t : ℝ => ((0:ℝ), t)) {t : ℝ | ((0:ℝ), t) ∈ U} :=
    hcd.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun t ht => ht)
  have hc2 : ContDiffOn ℝ 2 (secondCurve X) {t : ℝ | ((0:ℝ), t) ∈ U} := hc2'
  have hm2 : IsLocalMax (fun t => ⟪secondCurve X t, secondCurve X t⟫) 0 :=
    Filter.eventually_of_mem (hS2.mem_nhds h02) (fun t ht => bound (0, t) ht)
  obtain ⟨f1, k1⟩ := key_curve (firstCurve X) _ hS1 h01 hc1 hm1
  obtain ⟨f2, k2⟩ := key_curve (secondCurve X) _ hS2 h02 hc2 hm2
  have e1 : firstCurve X 0 = p := hX0
  have e2 : secondCurve X 0 = p := hX0
  rw [e1] at f1 k1
  rw [e2] at f2 k2
  rw [real_inner_self_eq_norm_sq, hu] at k1
  rw [real_inner_self_eq_norm_sq, hv1] at k2
  have hsum : ⟪p, deriv (deriv (firstCurve X)) 0⟫ + ⟪p, deriv (deriv (secondCurve X)) 0⟫ = 0 := by
    rw [← inner_add_right, hab, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      f1, f2]
    ring
  linarith

end P228
end OMA.S_mo_338041

theorem OMA.solution : type_of% @OMA.S_mo_338041.main := OMA.S_mo_338041.P228.mainP
