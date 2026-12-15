import OMAStatements.S_mo_352243
import Mathlib

namespace OMA.mo_352243_proof

open OMA.S_mo_352243 Set Filter Topology

/-! ### Generalities on connected components -/

theorem finite_cc_of_surj {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (f : A → B)
    (hf : Continuous f) (hs : Function.Surjective f) [Finite (ConnectedComponents A)] :
    Finite (ConnectedComponents B) := by
  refine Finite.of_surjective hf.connectedComponentsMap ?_
  intro c
  obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨a, rfl⟩ := hs b
  exact ⟨_, hf.connectedComponentsMap_mk a⟩

theorem finite_cc_cover {Z : Type*} [TopologicalSpace Z] {ι : Type*} [Finite ι] (A : ι → Set Z)
    (hcov : ∀ z, ∃ i, z ∈ A i) (hA : ∀ i, Finite (ConnectedComponents (A i))) :
    Finite (ConnectedComponents Z) := by
  haveI := hA
  refine Finite.of_surjective (fun x : (Σ i, ConnectedComponents (A i)) =>
    (continuous_subtype_val (p := (· ∈ A x.1))).connectedComponentsMap x.2) ?_
  intro c
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨i, hi⟩ := hcov z
  exact ⟨⟨i, ConnectedComponents.mk ⟨z, hi⟩⟩, continuous_subtype_val.connectedComponentsMap_mk _⟩

theorem cc_finite_of_three {X : Type*} [TopologicalSpace X]
    (h : ∀ a b c : X, a ∈ connectedComponent b ∨ a ∈ connectedComponent c ∨
      b ∈ connectedComponent c) :
    Finite (ConnectedComponents X) := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let e := Infinite.natEmbedding (ConnectedComponents X)
  obtain ⟨a, ha⟩ := ConnectedComponents.surjective_coe (e 0)
  obtain ⟨b, hb⟩ := ConnectedComponents.surjective_coe (e 1)
  obtain ⟨c, hc⟩ := ConnectedComponents.surjective_coe (e 2)
  rcases h a b c with h1 | h1 | h1
  · have h2 : (ConnectedComponents.mk a) = ConnectedComponents.mk b :=
      ConnectedComponents.coe_eq_coe'.mpr h1
    rw [ha, hb] at h2
    exact absurd (e.injective h2) (by decide)
  · have h2 : (ConnectedComponents.mk a) = ConnectedComponents.mk c :=
      ConnectedComponents.coe_eq_coe'.mpr h1
    rw [ha, hc] at h2
    exact absurd (e.injective h2) (by decide)
  · have h2 : (ConnectedComponents.mk b) = ConnectedComponents.mk c :=
      ConnectedComponents.coe_eq_coe'.mpr h1
    rw [hb, hc] at h2
    exact absurd (e.injective h2) (by decide)

/-! ### A convex set minus a point has at most two components -/

section Convex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem seg_param {a b p : V} (h : p ∈ segment ℝ a b) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ p = a + s • (b - a) := by
  rw [segment_eq_image'] at h
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := h
  exact ⟨s, hs0, hs1, rfl⟩

theorem core {a b c : V} {s t u : ℝ} (hs1 : s < 1) (ht0 : 0 < t) (hu0 : 0 < u)
    (hca : c - a ≠ 0) (e2 : a + s • (b - a) = a + t • (c - a))
    (e3 : a + s • (b - a) = b + u • (c - b)) : s < t := by
  have h : (t * (s - 1) - u * (s - t)) • (c - a) = 0 := by
    linear_combination (norm := module) (-(s - 1 + u)) • e2 + s • e3
  have h' := (smul_eq_zero.mp h).resolve_right hca
  nlinarith [mul_pos ht0 (sub_pos.mpr hs1)]

theorem not_three {a b c p : V} (ha : p ≠ a) (hb : p ≠ b) (hc : p ≠ c)
    (h1 : p ∈ segment ℝ a b) (h2 : p ∈ segment ℝ a c) (h3 : p ∈ segment ℝ b c) : False := by
  obtain ⟨s, hs0, hs1, rfl⟩ := seg_param h1
  obtain ⟨t, ht0, ht1, e2⟩ := seg_param h2
  obtain ⟨u, hu0, hu1, e3⟩ := seg_param h3
  have hs0' : s ≠ 0 := by rintro rfl; apply ha; simp
  have hs1' : s ≠ 1 := by rintro rfl; apply hb; simp
  have ht0' : t ≠ 0 := by rintro rfl; apply ha; rw [e2]; simp
  have ht1' : t ≠ 1 := by rintro rfl; apply hc; rw [e2]; simp
  have hu0' : u ≠ 0 := by rintro rfl; apply hb; rw [e3]; simp
  have hu1' : u ≠ 1 := by rintro rfl; apply hc; rw [e3]; simp
  have hca : c - a ≠ 0 := by
    intro h0
    apply ha
    rw [e2, h0, smul_zero, add_zero]
  have hba : b - a ≠ 0 := by
    intro h0
    apply ha
    rw [h0, smul_zero, add_zero]
  have hst : s < t := core (lt_of_le_of_ne hs1 hs1') (lt_of_le_of_ne ht0 (Ne.symm ht0'))
    (lt_of_le_of_ne hu0 (Ne.symm hu0')) hca e2 e3
  have e3' : a + t • (c - a) = c + (1 - u) • (b - c) := by
    linear_combination (norm := module) e3 - e2
  have hts : t < s := core (lt_of_le_of_ne ht1 ht1') (lt_of_le_of_ne hs0 (Ne.symm hs0'))
    (by have := lt_of_le_of_ne hu1 hu1'; linarith) hba e2.symm e3'
  linarith

theorem convex_diff_point_cc {C : Set V} (hC : Convex ℝ C) (p : V) :
    Finite (ConnectedComponents ↥(C \ {p})) := by
  have seg : ∀ u w : ↥(C \ {p}), p ∉ segment ℝ (u : V) w → u ∈ connectedComponent w := by
    intro u w hp
    have hsub : segment ℝ (u : V) w ⊆ C \ {p} := by
      intro z hz
      refine ⟨hC.segment_subset u.2.1 w.2.1 hz, ?_⟩
      intro h
      rw [mem_singleton_iff] at h
      subst h
      exact hp hz
    have hpre : IsPreconnected ((Subtype.val : ↥(C \ {p}) → V) ⁻¹' segment ℝ (u : V) w) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.mpr hsub]
      exact (convex_segment _ _).isPreconnected
    exact hpre.subset_connectedComponent (show (w : V) ∈ segment ℝ (u : V) w from
      right_mem_segment ℝ _ _) (show (u : V) ∈ segment ℝ (u : V) w from left_mem_segment ℝ _ _)
  apply cc_finite_of_three
  intro a b c
  by_cases h1 : p ∈ segment ℝ (a : V) b
  · by_cases h2 : p ∈ segment ℝ (a : V) c
    · by_cases h3 : p ∈ segment ℝ (b : V) c
      · exact (not_three (fun h => a.2.2 h.symm) (fun h => b.2.2 h.symm)
          (fun h => c.2.2 h.symm) h1 h2 h3).elim
      · exact Or.inr (Or.inr (seg b c h3))
    · exact Or.inr (Or.inl (seg a c h2))
  · exact Or.inl (seg a b h1)

end Convex

/-! ### Finite simplicial complexes have finitely many components after removing a point -/

theorem finite_cc_space {m : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ))
    (hK : K.faces.Finite) (p : ↥K.space) :
    Finite (ConnectedComponents {w : ↥K.space // w ≠ p}) := by
  haveI : Finite ↥K.faces := hK.to_subtype
  refine finite_cc_cover (ι := ↥K.faces)
    (fun s => {z : {w : ↥K.space // w ≠ p} | ((z : ↥K.space) : Fin m → ℝ) ∈
      convexHull ℝ (s.1 : Set (Fin m → ℝ))}) ?_ ?_
  · intro z
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp z.1.2
    exact ⟨⟨s, hs⟩, hx⟩
  · intro s
    haveI := convex_diff_point_cc (convex_convexHull ℝ (s.1 : Set (Fin m → ℝ)))
      ((p : Fin m → ℝ))
    refine finite_cc_of_surj (fun w : ↥(convexHull ℝ (s.1 : Set (Fin m → ℝ)) \
        {(p : Fin m → ℝ)}) => (⟨⟨⟨w.1, Geometry.SimplicialComplex.mem_space_iff.mpr
          ⟨s.1, s.2, w.2.1⟩⟩, fun h => w.2.2 (congrArg Subtype.val h)⟩, w.2.1⟩ :
          {z : {w : ↥K.space // w ≠ p} | ((z : ↥K.space) : Fin m → ℝ) ∈
            convexHull ℝ (s.1 : Set (Fin m → ℝ))})) ?_ ?_
    · exact ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _
    · intro z
      refine ⟨⟨z.1.1.1, z.2, fun h => z.1.2 (Subtype.ext h)⟩, ?_⟩
      rfl

/-! ### The rose curve -/

noncomputable def rho (t : ℝ) : ℝ := t * Real.sin (Real.pi / (2 * t)) ^ 2

theorem rho_continuous : Continuous rho := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have h0 : rho 0 = 0 := by simp [rho]
    rw [ContinuousAt, h0]
    apply squeeze_zero_norm (a := fun s : ℝ => ‖s‖)
    · intro s
      show ‖s * Real.sin (Real.pi / (2 * s)) ^ 2‖ ≤ ‖s‖
      rw [norm_mul]
      have h1 : ‖Real.sin (Real.pi / (2 * s)) ^ 2‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Real.sin_sq_le_one _
      calc ‖s‖ * ‖Real.sin (Real.pi / (2 * s)) ^ 2‖ ≤ ‖s‖ * 1 :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖s‖ := mul_one _
    · have := (continuous_norm (E := ℝ)).tendsto 0
      simpa using this
  · have h2 : (2 * t) ≠ 0 := mul_ne_zero two_ne_zero ht
    exact continuousAt_id.mul ((Real.continuous_sin.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id) h2)).pow 2)

theorem rho_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rho t := mul_nonneg ht (sq_nonneg _)

theorem rho_le {t : ℝ} (ht : 0 ≤ t) : rho t ≤ t := by
  have := Real.sin_sq_le_one (Real.pi / (2 * t))
  calc rho t = t * Real.sin (Real.pi / (2 * t)) ^ 2 := rfl
    _ ≤ t * 1 := mul_le_mul_of_nonneg_left this ht
    _ = t := mul_one t

theorem rho_zero_at (n : ℕ) (hn : 0 < n) : rho (1 / (2 * n)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : Real.pi / (2 * (1 / (2 * (n : ℝ)))) = n * Real.pi := by
    field_simp
    try ring
  simp only [rho, this, Real.sin_nat_mul_pi]
  ring

noncomputable def tau (k : ℕ) : ℝ := 1 / (2 * k + 3)

theorem rho_pos_at (k : ℕ) : 0 < rho (tau k) := by
  unfold tau
  have hk : (0 : ℝ) < 2 * k + 3 := by positivity
  have hs : Real.sin (Real.pi / (2 * (1 / (2 * k + 3)))) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
    have h2 : Real.pi / (2 * (1 / (2 * (k : ℝ) + 3))) = ((2 * k + 3 : ℝ) / 2) * Real.pi := by
      field_simp
      try ring
    rw [h2] at hn
    have h3 : (2 * n : ℝ) = 2 * k + 3 := by
      have := Real.pi_pos
      have h4 : ((n : ℝ) - (2 * k + 3) / 2) * Real.pi = 0 := by rw [sub_mul]; linarith
      rcases mul_eq_zero.mp h4 with h5 | h5
      · linarith
      · linarith
    have h6 : (2 * n : ℤ) = 2 * k + 3 := by exact_mod_cast h3
    omega
  show 0 < (1 / (2 * (k : ℝ) + 3)) * Real.sin (Real.pi / (2 * (1 / (2 * (k : ℝ) + 3)))) ^ 2
  exact mul_pos (by positivity) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs)))

noncomputable def gam (t : ℝ) : ℝ × ℝ := (rho t * Real.cos t, rho t * Real.sin t)

theorem gam_continuous : Continuous gam :=
  (rho_continuous.mul Real.continuous_cos).prodMk (rho_continuous.mul Real.continuous_sin)

noncomputable def sig : C(unitInterval, ℝ × ℝ) :=
  ⟨fun t => gam t, gam_continuous.comp continuous_subtype_val⟩

theorem gam_zero : gam 0 = (0, 0) := by simp [gam, rho]

theorem rho_one : rho 1 = 1 := by
  simp [rho, Real.sin_pi_div_two]

/-- The complex number with the given coordinates. -/
def toC (q : ℝ × ℝ) : ℂ := ⟨q.1, q.2⟩

theorem toC_continuous : Continuous toC :=
  Complex.equivRealProdCLM.symm.continuous

theorem arg_gam {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hr : 0 < rho t) :
    Complex.arg (toC (gam t)) = t := by
  have hpi := Real.pi_gt_three
  have h1 : toC (gam t) = (rho t : ℂ) * (Complex.cos t + Complex.sin t * Complex.I) := by
    apply Complex.ext <;> simp [toC, gam, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h1, Complex.arg_real_mul _ hr, Complex.arg_cos_add_sin_mul_I]
  constructor <;> linarith

theorem gam_slit {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hr : 0 < rho t) :
    toC (gam t) ∈ Complex.slitPlane := by
  have hpi := Real.pi_gt_three
  rw [Complex.mem_slitPlane_iff]
  right
  show rho t * Real.sin t ≠ 0
  exact (mul_pos hr (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith))).ne'

abbrev Rose := ↥(range sig)

noncomputable def o0 : Rose := ⟨sig 0, mem_range_self 0⟩

abbrev Punct := {y : Rose // y ≠ o0}

theorem punct_data (z : Punct) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < rho t ∧ (z.1 : ℝ × ℝ) = gam t := by
  obtain ⟨u, hu⟩ := z.1.2
  refine ⟨u.1, ?_, u.2.2, ?_, hu.symm⟩
  · rcases (u.2.1).lt_or_eq with h | h
    · exact h
    · exfalso
      apply z.2
      apply Subtype.ext
      show (z.1 : ℝ × ℝ) = sig 0
      rw [← hu]
      show gam u.1 = gam (0 : unitInterval).1
      rw [← h]
      rfl
  · rcases (rho_nonneg u.2.1).lt_or_eq with h | h
    · exact h
    · exfalso
      apply z.2
      apply Subtype.ext
      show (z.1 : ℝ × ℝ) = sig 0
      rw [← hu]
      show gam u.1 = gam 0
      rw [gam_zero]
      simp [gam, ← h]

/-- The angle of a point of the punctured rose. -/
noncomputable def ang (z : Punct) : ℝ := Complex.arg (toC (z.1 : ℝ × ℝ))

theorem ang_eq (z : Punct) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < rho t ∧ ang z = t := by
  obtain ⟨t, ht0, ht1, hr, hz⟩ := punct_data z
  exact ⟨t, ht0, ht1, hr, by rw [ang, hz, arg_gam ht0 ht1 hr]⟩

theorem ang_continuousAt (z : Punct) : ContinuousAt ang z := by
  obtain ⟨t, ht0, ht1, hr, hz⟩ := punct_data z
  have h1 : ContinuousAt Complex.arg (toC (z.1 : ℝ × ℝ)) := by
    rw [hz]
    exact Complex.continuousAt_arg (gam_slit ht0 ht1 hr)
  exact ContinuousAt.comp (f := fun w : Punct => toC (w.1 : ℝ × ℝ)) h1
    ((toC_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousAt)

theorem ang_ne (z : Punct) (n : ℕ) (hn : 0 < n) : ang z ≠ 1 / (2 * n) := by
  obtain ⟨t, ht0, ht1, hr, hz⟩ := ang_eq z
  rw [hz]
  intro h
  rw [h, rho_zero_at n hn] at hr
  exact lt_irrefl 0 hr

theorem isOpen_ang_lt (c : ℝ) : IsOpen {z : Punct | ang z < c} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact (ang_continuousAt z).preimage_mem_nhds (isOpen_Iio.mem_nhds hz)

theorem isOpen_ang_gt (c : ℝ) : IsOpen {z : Punct | c < ang z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact (ang_continuousAt z).preimage_mem_nhds (isOpen_Ioi.mem_nhds hz)

/-- The petal sectors. -/
def petal (k : ℕ) : Set Punct :=
  {z | 1 / (2 * ((k : ℝ) + 2)) < ang z ∧ ang z < 1 / (2 * ((k : ℝ) + 1))}

theorem petal_clopen (k : ℕ) : IsClopen (petal k) := by
  refine ⟨?_, ?_⟩
  · have h : (petal k)ᶜ = {z : Punct | ang z < 1 / (2 * ((k : ℝ) + 2))} ∪
        {z : Punct | 1 / (2 * ((k : ℝ) + 1)) < ang z} := by
      ext z
      simp only [petal, mem_compl_iff, mem_setOf_eq, mem_union, not_and_or, not_lt]
      have h1 := ang_ne z (k + 2) (by omega)
      have h2 := ang_ne z (k + 1) (by omega)
      push_cast at h1 h2
      constructor
      · rintro (h | h)
        · left; exact lt_of_le_of_ne h h1
        · right; exact lt_of_le_of_ne h (Ne.symm h2)
      · rintro (h | h)
        · left; exact h.le
        · right; exact h.le
    rw [← isOpen_compl_iff, h]
    exact (isOpen_ang_lt _).union (isOpen_ang_gt _)
  · exact (isOpen_ang_gt _).inter (isOpen_ang_lt _)

theorem tau_mem (k : ℕ) : tau k ∈ unitInterval := by
  constructor
  · unfold tau; positivity
  · unfold tau
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

noncomputable def qpt (k : ℕ) : Punct :=
  ⟨⟨sig ⟨tau k, tau_mem k⟩, mem_range_self _⟩, by
    intro h
    have h1 : gam (tau k) = gam 0 := congrArg Subtype.val h
    have h2 := congrArg Prod.snd h1
    rw [gam_zero] at h2
    simp only [gam] at h2
    have hr := rho_pos_at k
    have ht0 : 0 < tau k := by unfold tau; positivity
    have ht1 : tau k ≤ 1 := (tau_mem k).2
    have hs : 0 < Real.sin (tau k) :=
      Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_gt_three])
    have : 0 < rho (tau k) * Real.sin (tau k) := mul_pos hr hs
    linarith⟩

theorem ang_qpt (k : ℕ) : ang (qpt k) = tau k := by
  have ht0 : 0 < tau k := by unfold tau; positivity
  exact arg_gam ht0 (tau_mem k).2 (rho_pos_at k)

theorem tau_in_petal_iff (j k : ℕ) : tau j ∈ Ioo (1 / (2 * ((k : ℝ) + 2))) (1 / (2 * ((k : ℝ) + 1)))
    ↔ j = k := by
  unfold tau
  have hj : (0 : ℝ) < 2 * j + 3 := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    rw [one_div_lt_one_div (by positivity) hj] at h1
    rw [one_div_lt_one_div hj (by positivity)] at h2
    have h1' : (2 * j + 3 : ℝ) < 2 * k + 4 := by linarith
    have h2' : (2 * k + 2 : ℝ) < 2 * j + 3 := by linarith
    have h3 : 2 * j + 3 < 2 * k + 4 := by exact_mod_cast h1'
    have h4 : 2 * k + 2 < 2 * j + 3 := by exact_mod_cast h2'
    omega
  · rintro rfl
    constructor
    · rw [one_div_lt_one_div (by positivity) hj]; linarith
    · rw [one_div_lt_one_div hj (by positivity)]; linarith

theorem punct_infinite : Infinite (ConnectedComponents Punct) := by
  refine Infinite.of_injective (fun k => ConnectedComponents.mk (qpt k)) ?_
  intro j k hjk
  have h1 : qpt j ∈ connectedComponent (qpt k) := ConnectedComponents.coe_eq_coe'.mp hjk
  have h2 : qpt k ∈ petal k := by
    show _ ∧ _
    rw [ang_qpt]
    exact (tau_in_petal_iff k k).mpr rfl
  have h3 := (petal_clopen k).connectedComponent_subset h2 h1
  have h4 : tau j ∈ Ioo (1 / (2 * ((k : ℝ) + 2))) (1 / (2 * ((k : ℝ) + 1))) := by
    have := h3
    simp only [petal, mem_setOf_eq, ang_qpt] at this
    exact this
  exact (tau_in_petal_iff j k).mp h4

theorem not_polyhedron : ¬ IsFinitePolyhedron (range sig) := by
  rintro ⟨m, K, hK, ⟨e⟩⟩
  have hfin := finite_cc_space K hK (e o0)
  let e' := e.subtype (p := fun y : Rose => y ≠ o0) (q := fun w => w ≠ e o0)
    (fun y => e.injective.ne_iff.symm)
  haveI := hfin
  haveI : Finite (ConnectedComponents Punct) :=
    finite_cc_of_surj e'.symm e'.symm.continuous e'.symm.surjective
  haveI := punct_infinite
  exact not_finite (ConnectedComponents Punct)

end OMA.mo_352243_proof

open OMA.S_mo_352243 OMA.mo_352243_proof Set


theorem OMA.solution : type_of% @OMA.S_mo_352243.main := by
  refine ⟨?_, sig, ?_, ?_, not_polyhedron⟩
  · intro E _ _ d D f U ε hD hU hε hf hfU
    obtain ⟨r, hr, hthick⟩ := (hD.image_of_continuousOn hf).exists_thickening_subset_open hU
      (image_subset_iff.mpr hfU)
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      (hD.uniformContinuousOn_of_continuous hf) (min ε r) (lt_min hε hr)
    refine ⟨δ, hδ, fun {m} v F => ?_⟩
    intro S hS hclose
    have hcI : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (w : Fin m → G),
        Continuous (interpolate w) := by
      intro G _ _ w
      show Continuous (fun x : Fin m → ℝ => ∑ i : Fin m, x i • w i)
      exact continuous_finset_sum _ (fun i _ => (continuous_apply i).smul continuous_const)
    have hsingle : ∀ s ∈ F, ∀ i ∈ s, (Pi.single i (1 : ℝ) : Fin m → ℝ) ∈ simplexOn s := by
      intro s hs i hi
      refine ⟨single_mem_stdSimplex ℝ i, fun j hj => ?_⟩
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      simp [Pi.single_apply, hji]
    have hinterp_single : ∀ {G : Type} [AddCommGroup G] [Module ℝ G] (w : Fin m → G)
        (i : Fin m), interpolate w (Pi.single i 1) = w i := by
      intro G _ _ w i
      simp [interpolate, Pi.single_apply]
    have hvD : ∀ s ∈ F, ∀ i ∈ s, v i ∈ D := by
      intro s hs i hi
      have := hS (mem_iUnion₂.mpr ⟨s, hs, hsingle s hs i hi⟩)
      rwa [hinterp_single] at this
    have hconv : ∀ s : Finset (Fin m), Convex ℝ (simplexOn s) := by
      intro s x hx y hy a b ha hb hab
      refine ⟨(convex_stdSimplex ℝ (Fin m)) hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
      simp [hx.2 i hi, hy.2 i hi]
    have hlin : ∀ {G : Type} [AddCommGroup G] [Module ℝ G] (w : Fin m → G),
        IsLinearMap ℝ (interpolate w) := by
      intro G _ _ w
      refine ⟨fun x y => ?_, fun c x => ?_⟩
      · simp [interpolate, add_smul, Finset.sum_add_distrib]
      · simp [interpolate, Finset.smul_sum, mul_smul]
    refine ⟨hcI _, ?_, ?_, ?_, ?_⟩
    · show interpolate (f ∘ v) '' (⋃ s ∈ F, simplexOn s) = _
      ext z
      simp only [mem_image, mem_iUnion]
      constructor
      · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
        refine ⟨s, hs, ?_⟩
        have hsum : interpolate (f ∘ v) x = ∑ i ∈ s, x i • (f ∘ v) i :=
          (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by
            rw [hx.2 i hi, zero_smul])).symm
        have hs1 : ∑ i ∈ s, x i = 1 :=
          (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hx.2 i hi)).trans hx.1.2
        rw [hsum]
        exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1.1 i) hs1
          (fun i hi => subset_convexHull ℝ _ (mem_image_of_mem _ (Finset.mem_coe.mpr hi)))
      · rintro ⟨s, hs, hz⟩
        have hsub : convexHull ℝ ((f ∘ v) '' (s : Set (Fin m))) ⊆
            interpolate (f ∘ v) '' simplexOn s := by
          apply convexHull_min
          · rintro _ ⟨i, hi, rfl⟩
            exact ⟨Pi.single i 1, hsingle s hs i (Finset.mem_coe.mp hi), hinterp_single _ i⟩
          · exact (hconv s).is_linear_image (hlin _)
        obtain ⟨x, hx, hxz⟩ := hsub hz
        exact ⟨x, ⟨s, hs, hx⟩, hxz⟩
    · show ContinuousOn (fun p : ℝ × (Fin m → ℝ) =>
        (1 - p.1) • f (interpolate v p.2) + p.1 • interpolate (f ∘ v) p.2) (Icc 0 1 ×ˢ S)
      have hfi : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => f (interpolate v p.2))
          (Icc (0 : ℝ) 1 ×ˢ S) :=
        hf.comp ((hcI v).comp continuous_snd).continuousOn (fun p hp => hS hp.2)
      exact ((continuous_const.sub continuous_fst).continuousOn.smul hfi).add
        (continuous_fst.continuousOn.smul ((hcI _).comp continuous_snd).continuousOn)
    · rintro ⟨t, x⟩ ⟨⟨ht0, ht1⟩, hx⟩
      show dist (deform f v (t, x)) (f (interpolate v x)) < ε ∧ deform f v (t, x) ∈ U
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (show x ∈ ⋃ s ∈ F, simplexOn s from hx)
      have hyD : interpolate v x ∈ D := hS hx
      have hlt : ∀ i ∈ s, ‖f (v i) - f (interpolate v x)‖ < min ε r := by
        intro i hi
        have := hunif (v i) (hvD s hs i hi) (interpolate v x) hyD (hclose s hs x hxs i hi)
        rwa [dist_eq_norm] at this
      have hdiff : interpolate (f ∘ v) x - f (interpolate v x) =
          ∑ i, x i • (f (v i) - f (interpolate v x)) := by
        rw [Finset.sum_congr rfl (fun i _ => smul_sub (x i) (f (v i)) (f (interpolate v x))),
          Finset.sum_sub_distrib, ← Finset.sum_smul, hxs.1.2, one_smul]
        rfl
      have hterm : ∀ i ∈ Finset.univ, x i * ‖f (v i) - f (interpolate v x)‖ ≤ x i * min ε r := by
        intro i _
        by_cases hi : i ∈ s
        · exact mul_le_mul_of_nonneg_left (hlt i hi).le (hxs.1.1 i)
        · rw [hxs.2 i hi]
          simp
      have hstrict : ∃ i ∈ Finset.univ,
          x i * ‖f (v i) - f (interpolate v x)‖ < x i * min ε r := by
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (show ∑ i, x i ≠ 0 by rw [hxs.1.2]; exact one_ne_zero)
        have his : i ∈ s := by
          by_contra h
          exact hi (hxs.2 i h)
        exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt i his)
          (lt_of_le_of_ne (hxs.1.1 i) (Ne.symm hi))⟩
      have hsumlt := Finset.sum_lt_sum hterm hstrict
      rw [← Finset.sum_mul, hxs.1.2, one_mul] at hsumlt
      have hkey : ‖interpolate (f ∘ v) x - f (interpolate v x)‖ < min ε r := by
        rw [hdiff]
        calc ‖∑ i, x i • (f (v i) - f (interpolate v x))‖
            ≤ ∑ i, ‖x i • (f (v i) - f (interpolate v x))‖ := norm_sum_le _ _
          _ = ∑ i, x i * ‖f (v i) - f (interpolate v x)‖ := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hxs.1.1 i)]
          _ < min ε r := hsumlt
      have hdef : deform f v (t, x) - f (interpolate v x) =
          t • (interpolate (f ∘ v) x - f (interpolate v x)) := by
        show (1 - t) • f (interpolate v x) + t • interpolate (f ∘ v) x - f (interpolate v x) = _
        module
      have hdist : dist (deform f v (t, x)) (f (interpolate v x)) < min ε r := by
        rw [dist_eq_norm, hdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        calc t * ‖interpolate (f ∘ v) x - f (interpolate v x)‖
            ≤ 1 * ‖interpolate (f ∘ v) x - f (interpolate v x)‖ :=
              mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
          _ = ‖interpolate (f ∘ v) x - f (interpolate v x)‖ := one_mul _
          _ < min ε r := hkey
      refine ⟨lt_of_lt_of_le hdist (min_le_left _ _), hthick ?_⟩
      exact Metric.mem_thickening_iff.mpr ⟨f (interpolate v x), mem_image_of_mem f hyD,
        lt_of_lt_of_le hdist (min_le_right _ _)⟩
    · intro x hx t
      show (1 - t) • f (interpolate v x) + t • interpolate (f ∘ v) x = f (interpolate v x)
      rw [← hx, ← add_smul, sub_add_cancel, one_smul]
  · intro h
    have h' : gam 0 = gam 1 := h
    rw [gam_zero] at h'
    have h2 := congrArg Prod.snd h'
    simp only [gam, rho_one, one_mul] at h2
    have := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
    linarith
  · rintro y ⟨u, rfl⟩
    left
    rw [Metric.mem_ball]
    show dist (gam u.1) (gam 0) < 2
    rw [gam_zero, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    show max |rho u.1 * Real.cos u.1| |rho u.1 * Real.sin u.1| < 2
    rw [abs_mul, abs_mul, abs_of_nonneg (rho_nonneg u.2.1)]
    have hr1 := rho_le u.2.1
    have ht1 := u.2.2
    have hr0 := rho_nonneg u.2.1
    have hc := Real.abs_cos_le_one u.1
    have hs := Real.abs_sin_le_one u.1
    exact max_lt (by nlinarith [abs_nonneg (Real.cos u.1)]) (by nlinarith [abs_nonneg (Real.sin u.1)])
