import OMAStatements.S_mo_295013
import Mathlib

/-!
# Union of two faces of a theta curve

Plan. For a compact plane set `K` and a point `a` off `K`, the function `z ↦ z - a` has a
continuous logarithm on `K` exactly when `a` lies in an unbounded component of the complement
(Eilenberg's criterion; `not_logOn_of_bounded` and `logOn_of_unbounded`). Logarithms exist on
arcs and can be glued over a connected intersection. This gives everything that is needed about
the two cycles and the chord; the Jordan curve theorem itself is not used.
-/

namespace OMA.mo_295013_proof

open Set Metric
open OMA.S_mo_295013

/-- The plane as the complex numbers. -/
noncomputable def φ : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem φ_cont : Continuous φ := φ.continuous

theorem φ_sub_ne {z a : Plane} (h : z ≠ a) : φ z - φ a ≠ 0 :=
  fun h0 => h (φ.injective (sub_eq_zero.mp h0))

theorem φ_dist (z a : Plane) : ‖φ z - φ a‖ = dist z a := by
  rw [← dist_eq_norm, φ.dist_map]

/-- Continuous nonvanishing complex functions on simply connected spaces have logarithms. -/
theorem lift_exp {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (x₀ : A) (f : A → ℂ) (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) :
    ∃ F : A → ℂ, Continuous F ∧ ∀ a, Complex.exp (F a) = f a := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨f, hf⟩ : C(A, ℂ)) (a₀ := x₀) (e₀ := Complex.log (f x₀)) (Complex.exp_log (h0 x₀))
    (fun a => h0 a)
  exact ⟨F, F.continuous, fun a => congrFun hF a⟩

theorem im_le_of_exp {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {d : X → ℂ} (hd : ContinuousOn d S) (h1 : ∀ x ∈ S, Complex.exp (d x) = 1) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : (d y).im ≤ (d x).im := by
  by_contra hlt
  push Not at hlt
  have key : ∀ w ∈ S, ∃ n : ℤ, (d w).im = 2 * Real.pi * n := by
    intro w hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (h1 w hw)
    refine ⟨n, ?_⟩
    rw [hn]
    simp
    ring
  obtain ⟨n, hn⟩ := key x hx
  obtain ⟨m, hm⟩ := key y hy
  have hpi := Real.pi_pos
  have hnm : n < m := by
    rw [hn, hm] at hlt
    have h2 : (n : ℝ) < m := lt_of_mul_lt_mul_left hlt (by positivity)
    exact_mod_cast h2
  have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
  have him : ContinuousOn (fun w => (d w).im) S := Complex.continuous_im.comp_continuousOn hd
  have hv : 2 * Real.pi * n + Real.pi ∈ Icc ((d x).im) ((d y).im) := by
    rw [hn, hm]
    constructor
    · linarith
    · nlinarith
  obtain ⟨z, hz, hzv⟩ := hS.intermediate_value hx hy him hv
  obtain ⟨k, hk⟩ := key z hz
  have hzv' : (d z).im = 2 * Real.pi * n + Real.pi := hzv
  rw [hk] at hzv'
  have h3 : Real.pi * (2 * (k : ℝ) - 2 * n - 1) = 0 := by linarith
  have h4 : 2 * (k : ℝ) - 2 * n - 1 = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hpi.ne'
    · exact h
  have h5 : 2 * k - 2 * n - 1 = 0 := by exact_mod_cast h4
  omega

/-- A continuous function with `exp = 1` on a connected set is constant there. -/
theorem const_of_exp {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {d : X → ℂ} (hd : ContinuousOn d S) (h1 : ∀ x ∈ S, Complex.exp (d x) = 1) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : d x = d y := by
  have hre : ∀ w ∈ S, (d w).re = 0 := by
    intro w hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (h1 w hw)
    rw [hn]
    simp
  apply Complex.ext
  · rw [hre x hx, hre y hy]
  · exact le_antisymm (im_le_of_exp hS hd h1 hy hx) (im_le_of_exp hS hd h1 hx hy)

/-- `z ↦ z - a` has a continuous logarithm on `K`. -/
def LogOn (K : Set Plane) (a : Plane) : Prop :=
  ∃ g : Plane → ℂ, ContinuousOn g K ∧ ∀ z ∈ K, Complex.exp (g z) = φ z - φ a

theorem LogOn.mono {K L : Set Plane} {a : Plane} (h : LogOn K a) (hL : L ⊆ K) : LogOn L a := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg.mono hL, fun z hz => he z (hL hz)⟩

theorem LogOn.notMem {K : Set Plane} {a : Plane} (h : LogOn K a) : a ∉ K := by
  obtain ⟨g, -, he⟩ := h
  intro ha
  have h1 := he a ha
  rw [sub_self] at h1
  exact Complex.exp_ne_zero _ h1

theorem LogOn.near {K : Set Plane} {a b : Plane} (h : LogOn K a)
    (hr : ∀ z ∈ K, dist a b < dist z a) : LogOn K b := by
  have haK := h.notMem
  obtain ⟨g, hg, he⟩ := h
  have hne : ∀ z ∈ K, φ z - φ a ≠ 0 := fun z hz => φ_sub_ne (fun h0 => haK (h0 ▸ hz))
  have hw : ∀ z ∈ K, ‖(φ a - φ b) / (φ z - φ a)‖ < 1 := by
    intro z hz
    rw [norm_div, φ_dist, φ_dist]
    have h1 := hr z hz
    have h2 : 0 < dist z a := lt_of_le_of_lt dist_nonneg h1
    rw [div_lt_one h2]
    exact h1
  have hs : ∀ z ∈ K, 1 + (φ a - φ b) / (φ z - φ a) ∈ Complex.slitPlane :=
    fun z hz => Complex.mem_slitPlane_of_norm_lt_one (hw z hz)
  refine ⟨fun z => g z + Complex.log (1 + (φ a - φ b) / (φ z - φ a)), ?_, ?_⟩
  · refine hg.add (ContinuousOn.clog ?_ hs)
    refine continuousOn_const.add (ContinuousOn.div continuousOn_const ?_ hne)
    exact (φ_cont.sub continuous_const).continuousOn
  · intro z hz
    rw [Complex.exp_add, he z hz, Complex.exp_log (Complex.slitPlane_ne_zero (hs z hz))]
    have := hne z hz
    field_simp
    ring

theorem LogOn.of_large {K : Set Plane} {a : Plane} (h : ∀ z ∈ K, ‖z‖ < ‖a‖) : LogOn K a := by
  rcases K.eq_empty_or_nonempty with hK | ⟨p, hp⟩
  · subst hK
    exact ⟨fun _ => 0, continuousOn_empty _, fun z hz => absurd hz (notMem_empty z)⟩
  have hna : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg p) (h p hp)
  have hφa : φ a ≠ 0 := by
    rw [← norm_pos_iff, φ.norm_map]
    exact hna
  have hw : ∀ z ∈ K, ‖-(φ z / φ a)‖ < 1 := by
    intro z hz
    rw [norm_neg, norm_div, φ.norm_map, φ.norm_map, div_lt_one hna]
    exact h z hz
  have hs : ∀ z ∈ K, 1 + -(φ z / φ a) ∈ Complex.slitPlane :=
    fun z hz => Complex.mem_slitPlane_of_norm_lt_one (hw z hz)
  refine ⟨fun z => Complex.log (-φ a) + Complex.log (1 + -(φ z / φ a)), ?_, ?_⟩
  · refine continuousOn_const.add (ContinuousOn.clog ?_ hs)
    exact (continuous_const.add ((φ_cont.div_const _).neg)).continuousOn
  · intro z hz
    rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr hφa),
      Complex.exp_log (Complex.slitPlane_ne_zero (hs z hz))]
    field_simp
    ring

theorem exists_radius {K : Set Plane} (hK : IsClosed K) {a : Plane} (ha : a ∉ K) :
    ∃ r > 0, ∀ z ∈ K, r ≤ dist z a := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hK.isOpen_compl a ha
  refine ⟨r, hr, fun z hz => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hb (Metric.mem_ball.mpr hlt) hz

/-- The set of points with a logarithm is open and closed in the complement. -/
theorem LogOn.spread {K V : Set Plane} (hK : IsClosed K) (hV : IsPreconnected V)
    (hVK : V ⊆ Kᶜ) {a b : Plane} (ha : a ∈ V) (hb : b ∈ V) (h : LogOn K a) : LogOn K b := by
  have hopen : IsOpen {x : Plane | LogOn K x} := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨r, hr, hrz⟩ := exists_radius hK (LogOn.notMem hx)
    refine ⟨r, hr, fun y hy => LogOn.near hx fun z hz => ?_⟩
    have h1 : dist y x < r := Metric.mem_ball.mp hy
    rw [dist_comm] at h1
    exact lt_of_lt_of_le h1 (hrz z hz)
  have hsub : V ⊆ {x : Plane | LogOn K x} := by
    refine hV.subset_of_closure_inter_subset hopen ⟨a, ha, h⟩ ?_
    rintro x ⟨hx, hxV⟩
    obtain ⟨r, hr, hrz⟩ := exists_radius hK (hVK hxV)
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (r / 2) (by positivity)
    have hy' : LogOn K y := hy
    refine LogOn.near hy' fun z hz => ?_
    have h1 := hrz z hz
    have h2 := dist_triangle z y x
    rw [dist_comm y x] at h2 ⊢
    linarith
  exact hsub hb

theorem logOn_of_unbounded {K : Set Plane} (hK : IsCompact K) {a : Plane} (ha : a ∉ K)
    (hu : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a)) : LogOn K a := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have : ∃ b ∈ connectedComponentIn Kᶜ a, R < ‖b‖ := by
    by_contra hcon
    push Not at hcon
    exact hu (isBounded_iff_forall_norm_le.mpr ⟨R, hcon⟩)
  obtain ⟨b, hb, hbR⟩ := this
  have hlog : LogOn K b := LogOn.of_large fun z hz => lt_of_le_of_lt (hR z hz) hbR
  exact hlog.spread hK.isClosed isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hb (mem_connectedComponentIn (mem_compl ha))

theorem closure_component {K : Set Plane} (hK : IsClosed K) {a x : Plane}
    (hx : x ∈ closure (connectedComponentIn Kᶜ a)) (hxK : x ∉ K) :
    x ∈ connectedComponentIn Kᶜ a := by
  have ho : IsOpen (connectedComponentIn Kᶜ x) := hK.isOpen_compl.connectedComponentIn
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hx _ ho (mem_connectedComponentIn (mem_compl hxK))
  rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
  exact mem_connectedComponentIn (mem_compl hxK)

/-- There is no logarithm around a circle. -/
theorem no_circle_log (a : Plane) {R : ℝ} (hR : 0 < R) (H : Plane → ℂ) (hH : Continuous H)
    (he : ∀ z, dist z a = R → Complex.exp (H z) = φ z - φ a) : False := by
  let c : ℝ → Plane := fun t => φ.symm (φ a + R * Complex.exp (t * Complex.I))
  have hc : Continuous c := by
    refine φ.symm.continuous.comp ?_
    fun_prop
  have hφc : ∀ t, φ (c t) = φ a + R * Complex.exp (t * Complex.I) :=
    fun t => φ.apply_symm_apply _
  have hdc : ∀ t, dist (c t) a = R := by
    intro t
    rw [← φ_dist, hφc, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hR.le]
  let d : ℝ → ℂ := fun t => H (c t) - ((Real.log R : ℝ) + t * Complex.I)
  have hd : Continuous d := by
    refine (hH.comp hc).sub ?_
    fun_prop
  have h1 : ∀ t ∈ (univ : Set ℝ), Complex.exp (d t) = 1 := by
    intro t _
    have h2 : Complex.exp (H (c t)) = R * Complex.exp (t * Complex.I) := by
      rw [he _ (hdc t), hφc, add_sub_cancel_left]
    have h3 : Complex.exp (((Real.log R : ℝ) : ℂ) + t * Complex.I)
        = R * Complex.exp (t * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR]
    show Complex.exp (H (c t) - (((Real.log R : ℝ) : ℂ) + t * Complex.I)) = 1
    rw [Complex.exp_sub, h2, h3, div_self]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
  have h4 : d 0 = d (2 * Real.pi) :=
    const_of_exp isPreconnected_univ hd.continuousOn h1 (mem_univ _) (mem_univ _)
  have hcc : c 0 = c (2 * Real.pi) := by
    show φ.symm (φ a + R * Complex.exp (((0 : ℝ) : ℂ) * Complex.I))
      = φ.symm (φ a + R * Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I))
    have h5 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [h5]
    simp
  have h6 : H (c 0) - (((Real.log R : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)
      = H (c (2 * Real.pi)) - (((Real.log R : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) := h4
  rw [← hcc] at h6
  have h7 := congrArg Complex.im h6
  simp at h7
  linarith [Real.pi_pos]

/-- Eilenberg's criterion, hard direction. -/
theorem not_logOn_of_bounded {K : Set Plane} (hK : IsClosed K) {a : Plane} (ha : a ∉ K)
    (hb : Bornology.IsBounded (connectedComponentIn Kᶜ a)) : ¬ LogOn K a := by
  classical
  rintro ⟨g, hg, he⟩
  set V := connectedComponentIn Kᶜ a with hV
  have haV : a ∈ V := mem_connectedComponentIn (mem_compl ha)
  have hVo : IsOpen V := hK.isOpen_compl.connectedComponentIn
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hK
    (⟨fun x : K => g x, continuousOn_iff_continuous_domRestrict.mp hg⟩ : C(K, ℂ))
  have hGK : ∀ z ∈ K, G z = g z := by
    intro z hz
    have := congrArg (fun f : C(K, ℂ) => f ⟨z, hz⟩) hG
    exact this
  let h : Plane → ℂ := fun z => if z ∈ V then Complex.exp (G z) else φ z - φ a
  have h1 : ContinuousOn h (closure V) := by
    refine ContinuousOn.congr (f := fun z => Complex.exp (G z))
      (Complex.continuous_exp.comp G.continuous).continuousOn ?_
    intro z hz
    by_cases hzV : z ∈ V
    · simp only [h, if_pos hzV]
    · have hzK : z ∈ K := by
        by_contra hzK
        exact hzV (closure_component hK hz hzK)
      simp only [h, if_neg hzV]
      rw [hGK z hzK, he z hzK]
  have h2 : ContinuousOn h Vᶜ := by
    refine ContinuousOn.congr (f := fun z => φ z - φ a)
      (φ_cont.sub continuous_const).continuousOn ?_
    intro z hz
    have hzV : z ∉ V := hz
    simp only [h, if_neg hzV]
  have hcont : Continuous h := by
    have h3 := h1.union_of_isClosed h2 isClosed_closure hVo.isClosed_compl
    have h4 : closure V ∪ Vᶜ = univ := by
      refine eq_univ_of_forall fun z => ?_
      by_cases hz : z ∈ V
      · exact Or.inl (subset_closure hz)
      · exact Or.inr hz
    rw [h4] at h3
    exact continuousOn_univ.mp h3
  have hne : ∀ z, h z ≠ 0 := by
    intro z
    by_cases hzV : z ∈ V
    · simp only [h, if_pos hzV]
      exact Complex.exp_ne_zero _
    · simp only [h, if_neg hzV]
      exact φ_sub_ne fun h0 => hzV (h0 ▸ haV)
  obtain ⟨H, hH, hHe⟩ := lift_exp a h hcont hne
  obtain ⟨R, hR, hVR⟩ := hb.subset_ball_lt 0 a
  refine no_circle_log a hR H hH fun z hz => ?_
  have hzV : z ∉ V := by
    intro hzV
    have := Metric.mem_ball.mp (hVR hzV)
    linarith
  rw [hHe z]
  simp only [h, if_neg hzV]

/-- Gluing logarithms over a connected intersection. -/
theorem LogOn.union {K L : Set Plane} (hK : IsClosed K) (hL : IsClosed L)
    (hKL : IsPreconnected (K ∩ L)) {a : Plane} (h1 : LogOn K a) (h2 : LogOn L a) :
    LogOn (K ∪ L) a := by
  classical
  obtain ⟨g, hg, hge⟩ := h1
  obtain ⟨f, hf, hfe⟩ := h2
  have hc : ∃ c : ℂ, Complex.exp c = 1 ∧ ∀ z ∈ K ∩ L, g z = f z + c := by
    rcases (K ∩ L).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · refine ⟨0, Complex.exp_zero, fun z hz => ?_⟩
      rw [h0] at hz
      exact absurd hz (notMem_empty z)
    · have hexp : ∀ z ∈ K ∩ L, Complex.exp (g z - f z) = 1 := by
        intro z hz
        rw [Complex.exp_sub, hge z hz.1, hfe z hz.2, div_self]
        rw [← hge z hz.1]
        exact Complex.exp_ne_zero _
      refine ⟨g p - f p, hexp p hp, fun z hz => ?_⟩
      have h3 : g z - f z = g p - f p :=
        const_of_exp (d := fun w => g w - f w) hKL
          ((hg.mono inter_subset_left).sub (hf.mono inter_subset_right)) hexp hz hp
      rw [← h3]
      ring
  obtain ⟨c, hc1, hc2⟩ := hc
  refine ⟨fun z => if z ∈ K then g z else f z + c, ?_, ?_⟩
  · refine ContinuousOn.union_of_isClosed ?_ ?_ hK hL
    · refine hg.congr fun z hz => ?_
      simp only [if_pos hz]
    · refine (hf.add continuousOn_const : ContinuousOn (fun z => f z + c) L).congr fun z hz => ?_
      by_cases hzK : z ∈ K
      · simp only [if_pos hzK]
        exact hc2 z ⟨hzK, hz⟩
      · simp only [if_neg hzK]
        rfl
  · intro z hz
    by_cases hzK : z ∈ K
    · simp only [if_pos hzK]
      exact hge z hzK
    · simp only [if_neg hzK]
      rw [Complex.exp_add, hc1, mul_one]
      exact hfe z (hz.resolve_left hzK)

section arcs

variable {A : Set Plane} {u v : Plane}

theorem arc_compact (h : IsArc A u v) : IsCompact A := by
  obtain ⟨γ, hγ, -, -, -, rfl⟩ := h
  exact isCompact_Icc.image_of_continuousOn hγ

theorem arc_left (h : IsArc A u v) : u ∈ A := by
  obtain ⟨γ, -, -, h0, -, rfl⟩ := h
  exact ⟨0, ⟨le_refl _, zero_le_one⟩, h0⟩

theorem arc_right (h : IsArc A u v) : v ∈ A := by
  obtain ⟨γ, -, -, -, h1, rfl⟩ := h
  exact ⟨1, ⟨zero_le_one, le_refl _⟩, h1⟩

theorem arc_preconnected (h : IsArc A u v) : IsPreconnected A := by
  obtain ⟨γ, hγ, -, -, -, rfl⟩ := h
  exact isPreconnected_Icc.image γ hγ

/-- An arc without its first endpoint is connected. -/
theorem arc_preconnected_left (h : IsArc A u v) : IsPreconnected (A \ {u}) := by
  obtain ⟨γ, hγ, hi, h0, -, rfl⟩ := h
  have : γ '' Icc 0 1 \ {u} = γ '' Ioc 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hx⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h2 => hx ?_, ht.2⟩, rfl⟩
      rw [mem_singleton_iff, ← h2, h0]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩, fun h2 => ?_⟩
      rw [mem_singleton_iff, ← h0] at h2
      exact ht.1.ne' (hi ⟨ht.1.le, ht.2⟩ ⟨le_refl _, zero_le_one⟩ h2)
  rw [this]
  exact isPreconnected_Ioc.image γ (hγ.mono Ioc_subset_Icc_self)

theorem arc_symm (h : IsArc A u v) : IsArc A v u := by
  obtain ⟨γ, hγ, hi, h0, h1, rfl⟩ := h
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := by
    rintro t ⟨ht0, ht1⟩
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun t => γ (1 - t), hγ.comp (by fun_prop) hm, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    have := hi (hm hs) (hm ht) hst
    simp only at this
    linarith
  · simpa using h1
  · simpa using h0
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, hm ht, by simp⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, hm ht, rfl⟩

/-- An arc has a point besides its endpoints. -/
theorem arc_exists_mid (h : IsArc A u v) : ∃ x ∈ A, x ≠ u ∧ x ≠ v := by
  obtain ⟨γ, -, hi, h0, h1, rfl⟩ := h
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨γ (1 / 2), ⟨_, hm, rfl⟩, fun h2 => ?_, fun h2 => ?_⟩
  · rw [← h0] at h2
    have := hi hm ⟨le_refl _, zero_le_one⟩ h2
    norm_num at this
  · rw [← h1] at h2
    have := hi hm ⟨zero_le_one, le_refl _⟩ h2
    norm_num at this

/-- Logarithms exist on arcs. -/
theorem arc_logOn (h : IsArc A u v) {a : Plane} (ha : a ∉ A) : LogOn A a := by
  obtain ⟨γ, hγ, hi, -, -, rfl⟩ := h
  have hm : ∀ t : ℝ, max 0 (min t 1) ∈ Icc (0 : ℝ) 1 :=
    fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hid : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min t 1) = t := by
    rintro t ⟨h0, h1⟩
    rw [min_eq_left h1, max_eq_right h0]
  have hγ' : Continuous fun t : ℝ => γ (max 0 (min t 1)) :=
    hγ.comp_continuous (by fun_prop) hm
  obtain ⟨L, hL, hLe⟩ := lift_exp (0 : ℝ) (fun t : ℝ => φ (γ (max 0 (min t 1))) - φ a)
    ((φ_cont.comp hγ').sub continuous_const)
    (fun t => φ_sub_ne fun h0 => ha (h0 ▸ mem_image_of_mem γ (hm t)))
  have hinv : ∀ t ∈ Icc (0 : ℝ) 1, Function.invFunOn γ (Icc 0 1) (γ t) = t := by
    intro t ht
    have hex : ∃ s ∈ Icc (0 : ℝ) 1, γ s = γ t := ⟨t, ht, rfl⟩
    exact hi (Function.invFunOn_mem hex) ht (Function.invFunOn_eq hex)
  refine ⟨fun z => L (Function.invFunOn γ (Icc 0 1) z), ?_, ?_⟩
  · rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨γ '' (Icc 0 1 ∩ L ⁻¹' t), ?_, ?_⟩
    · exact ((isCompact_Icc.inter_right (ht.preimage hL)).image_of_continuousOn
        (hγ.mono inter_subset_left)).isClosed
    · ext z
      constructor
      · rintro ⟨hz, s, hs, rfl⟩
        have hz' : L (Function.invFunOn γ (Icc 0 1) (γ s)) ∈ t := hz
        rw [hinv s hs] at hz'
        exact ⟨⟨s, ⟨hs, hz'⟩, rfl⟩, ⟨s, hs, rfl⟩⟩
      · rintro ⟨⟨s, ⟨hs, hst⟩, rfl⟩, hz⟩
        refine ⟨?_, hz⟩
        show L (Function.invFunOn γ (Icc 0 1) (γ s)) ∈ t
        rw [hinv s hs]
        exact hst
  · rintro z ⟨s, hs, rfl⟩
    show Complex.exp (L (Function.invFunOn γ (Icc 0 1) (γ s))) = φ (γ s) - φ a
    rw [hinv s hs, hLe s, hid s hs]

end arcs

/-- Points off `K` outside the interior region have a logarithm on `K`. -/
theorem logOn_of_notMem {K : Set Plane} (hK : IsCompact K) {a : Plane} (ha : a ∉ K)
    (h : a ∉ interiorRegion K) : LogOn K a :=
  logOn_of_unbounded hK ha fun hb => h ⟨ha, hb⟩

theorem not_logOn_of_mem {K : Set Plane} (hK : IsCompact K) {a : Plane}
    (h : a ∈ interiorRegion K) : ¬ LogOn K a :=
  not_logOn_of_bounded hK.isClosed h.1 h.2

theorem mem_of_component {K : Set Plane} {a b : Plane} (h : a ∈ interiorRegion K)
    (hb : b ∈ connectedComponentIn Kᶜ a) : b ∈ interiorRegion K := by
  refine ⟨connectedComponentIn_subset _ _ hb, ?_⟩
  rw [← connectedComponentIn_eq hb]
  exact h.2

theorem notMem_of_component {K : Set Plane} {a b : Plane} (haK : a ∉ K) (h : a ∉ interiorRegion K)
    (hb : b ∈ connectedComponentIn Kᶜ a) : b ∉ interiorRegion K := by
  intro hbi
  refine h ⟨haK, ?_⟩
  rw [connectedComponentIn_eq hb]
  exact hbi.2

/-- The part `B` of the cycle `D ∪ B` off `D` is outside the region bounded by `D ∪ X`, where `X`
is a chord inside the cycle. -/
theorem side_outside {D B X L : Set Plane} (hD : IsCompact D) (hB : IsCompact B)
    (hX : IsCompact X) (hXC : ∀ x ∈ X, x ∉ D ∪ B → x ∈ interiorRegion (D ∪ B))
    (hXD : ∀ x ∈ X, x ∈ B → x ∈ D) (hBc : IsPreconnected (B \ D))
    (hL : IsCompact L) (hDL : D ⊆ L) (hLC : L ⊆ D ∪ B) {a : Plane}
    (ha : a ∈ interiorRegion (D ∪ B)) (haL : LogOn L a) {b : Plane} (hb : b ∈ B \ D) :
    b ∉ interiorRegion (D ∪ X) := by
  have hC : IsCompact (D ∪ B) := hD.union hB
  have hDX : IsCompact (D ∪ X) := hD.union hX
  -- the outer region of the cycle
  let O : Set Plane := {z | z ∉ D ∪ B ∧ z ∉ interiorRegion (D ∪ B)}
  have hOo : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx1, hx2⟩
    have ho : IsOpen (connectedComponentIn (D ∪ B)ᶜ x) :=
      hC.isClosed.isOpen_compl.connectedComponentIn
    refine Filter.mem_of_superset (ho.mem_nhds (mem_connectedComponentIn (mem_compl hx1))) ?_
    intro y hy
    exact ⟨connectedComponentIn_subset _ _ hy, notMem_of_component hx1 hx2 hy⟩
  have haLK : a ∉ L := haL.notMem
  have hWu : ¬ Bornology.IsBounded (connectedComponentIn Lᶜ a) :=
    fun hbd => not_logOn_of_bounded hL.isClosed haLK hbd haL
  -- the unbounded component of `a` off `L` meets the outer region
  have hmeet : (connectedComponentIn Lᶜ a ∩ O).Nonempty := by
    obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    have : ∃ y ∈ connectedComponentIn Lᶜ a, R < ‖y‖ := by
      by_contra hcon
      push Not at hcon
      exact hWu (isBounded_iff_forall_norm_le.mpr ⟨R, hcon⟩)
    obtain ⟨y, hy, hyR⟩ := this
    have hylog : LogOn (D ∪ B) y := LogOn.of_large fun z hz => lt_of_le_of_lt (hR z hz) hyR
    exact ⟨y, hy, hylog.notMem, fun hyi => not_logOn_of_mem hC hyi hylog⟩
  -- hence it contains a boundary point `q` of the outer region
  have hq : ∃ q ∈ connectedComponentIn Lᶜ a, q ∈ closure O ∧ q ∉ O := by
    by_contra hcon
    push Not at hcon
    have hsub : connectedComponentIn Lᶜ a ⊆ O :=
      isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hOo hmeet
        (fun x hx => hcon x hx.2 hx.1)
    exact (hsub (mem_connectedComponentIn (mem_compl haLK))).2 ha
  obtain ⟨q, hqW, hqO, hqn⟩ := hq
  have hqL : q ∉ L := connectedComponentIn_subset _ _ hqW
  have hqC : q ∈ D ∪ B := by
    by_contra hqC
    have ho : IsOpen (connectedComponentIn (D ∪ B)ᶜ q) :=
      hC.isClosed.isOpen_compl.connectedComponentIn
    obtain ⟨y, hy1, hy2⟩ :=
      mem_closure_iff.mp hqO _ ho (mem_connectedComponentIn (mem_compl hqC))
    exact hqn ⟨hqC, fun hqi => hy2.2 (mem_of_component hqi hy1)⟩
  have hqD : q ∉ D := fun h => hqL (hDL h)
  have hqB : q ∈ B := hqC.resolve_left hqD
  have hqX : q ∉ X := fun h => hqD (hXD q h hqB)
  have hqDX : q ∉ D ∪ X := fun h => h.elim hqD hqX
  -- the component of `q` off `D ∪ X` contains an unbounded component off the cycle
  have hqi : q ∉ interiorRegion (D ∪ X) := by
    intro hqi
    have ho : IsOpen (connectedComponentIn (D ∪ X)ᶜ q) :=
      hDX.isClosed.isOpen_compl.connectedComponentIn
    obtain ⟨o, ho1, ho2⟩ :=
      mem_closure_iff.mp hqO _ ho (mem_connectedComponentIn (mem_compl hqDX))
    have hsub : connectedComponentIn (D ∪ B)ᶜ o ⊆ (D ∪ X)ᶜ := by
      intro x hx hxDX
      have hxC : x ∉ D ∪ B := connectedComponentIn_subset _ _ hx
      rcases hxDX with h | h
      · exact hxC (Or.inl h)
      · exact notMem_of_component ho2.1 ho2.2 hx (hXC x h hxC)
    have hsub2 : connectedComponentIn (D ∪ B)ᶜ o ⊆ connectedComponentIn (D ∪ X)ᶜ q := by
      rw [connectedComponentIn_eq ho1]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (mem_compl ho2.1)) hsub
    exact ho2.2 ⟨ho2.1, hqi.2.subset hsub2⟩
  have hBsub : B \ D ⊆ (D ∪ X)ᶜ := by
    rintro x ⟨hxB, hxD⟩ hx
    exact hx.elim hxD fun h => hxD (hXD x h hxB)
  exact notMem_of_component hqDX hqi
    (hBc.subset_connectedComponentIn ⟨hqB, hqD⟩ hBsub hb)

/-- The region bounded by one side and the chord lies in the region of the cycle. -/
theorem region_sub {D B X : Set Plane}
    (hXC : ∀ x ∈ X, x ∉ D ∪ B → x ∈ interiorRegion (D ∪ B))
    (hout : ∀ b ∈ B \ D, b ∉ interiorRegion (D ∪ X)) :
    interiorRegion (D ∪ X) ⊆ interiorRegion (D ∪ B) := by
  intro a ha
  have haC : a ∉ D ∪ B := by
    intro h
    by_cases haD : a ∈ D
    · exact ha.1 (Or.inl haD)
    · exact hout a ⟨h.resolve_left haD, haD⟩ ha
  by_contra hcon
  have hsub : connectedComponentIn (D ∪ B)ᶜ a ⊆ (D ∪ X)ᶜ := by
    intro x hx hxDX
    have hxC : x ∉ D ∪ B := connectedComponentIn_subset _ _ hx
    rcases hxDX with h | h
    · exact hxC (Or.inl h)
    · exact notMem_of_component haC hcon hx (hXC x h hxC)
  exact hcon ⟨haC, ha.2.subset (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (mem_compl haC)) hsub)⟩

/-- A point of the region of the cycle off the chord is in one of the two smaller regions. -/
theorem region_cover {D B X : Set Plane} (hD : IsCompact D) (hB : IsCompact B)
    (hX : IsCompact X) (hXc : IsPreconnected X) (hDB : D ∩ B ⊆ X) {a : Plane}
    (ha : a ∈ interiorRegion (D ∪ B)) (haX : a ∉ X) :
    a ∈ interiorRegion (D ∪ X) ∨ a ∈ interiorRegion (B ∪ X) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hDX : IsCompact (D ∪ X) := hD.union hX
  have hBX : IsCompact (B ∪ X) := hB.union hX
  have l1 : LogOn (D ∪ X) a :=
    logOn_of_notMem hDX (fun h => h.elim (fun h => ha.1 (Or.inl h)) haX) h1
  have l2 : LogOn (B ∪ X) a :=
    logOn_of_notMem hBX (fun h => h.elim (fun h => ha.1 (Or.inr h)) haX) h2
  have hint : (D ∪ X) ∩ (B ∪ X) = X := by
    ext x
    constructor
    · rintro ⟨hx1 | hx1, hx2 | hx2⟩
      · exact hDB ⟨hx1, hx2⟩
      · exact hx2
      · exact hx1
      · exact hx1
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  have l3 : LogOn ((D ∪ X) ∪ (B ∪ X)) a :=
    LogOn.union hDX.isClosed hBX.isClosed (by rw [hint]; exact hXc) l1 l2
  exact not_logOn_of_mem (hD.union hB) ha
    (l3.mono (union_subset_union subset_union_left subset_union_left))

theorem main_proof :
    ∀ (v₁ v₂ v₃ v₄ : Plane), v₁ ≠ v₂ → v₁ ≠ v₃ → v₁ ≠ v₄ → v₂ ≠ v₃ → v₂ ≠ v₄ → v₃ ≠ v₄ →
    ∀ (A₁₂ A₂₃ A₃₄ A₄₁ A₁₃ : Set Plane),
      IsArc A₁₂ v₁ v₂ → IsArc A₂₃ v₂ v₃ → IsArc A₃₄ v₃ v₄ → IsArc A₄₁ v₄ v₁ →
      IsArc A₁₃ v₁ v₃ →
      A₁₂ ∩ A₂₃ = {v₂} → A₂₃ ∩ A₃₄ = {v₃} → A₃₄ ∩ A₄₁ = {v₄} → A₄₁ ∩ A₁₂ = {v₁} →
      A₁₂ ∩ A₃₄ = ∅ → A₂₃ ∩ A₄₁ = ∅ →
      A₁₃ \ {v₁, v₃} ⊆ interiorRegion (A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁) →
      interiorRegion (A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁) =
        interiorRegion (A₁₂ ∪ A₂₃ ∪ A₁₃) ∪ (A₁₃ \ {v₁, v₃}) ∪
          interiorRegion (A₁₃ ∪ A₃₄ ∪ A₄₁) := by
  intro v₁ v₂ v₃ v₄ _ _ _ _ _ _ A₁₂ A₂₃ A₃₄ A₄₁ A₁₃ h12 h23 h34 h41 h13
    i1 i2 i3 i4 i5 i6 hchord
  have eC : A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁ = (A₁₂ ∪ A₂₃) ∪ (A₃₄ ∪ A₄₁) := by
    rw [union_assoc (A₁₂ ∪ A₂₃)]
  have eC' : (A₃₄ ∪ A₄₁) ∪ (A₁₂ ∪ A₂₃) = (A₁₂ ∪ A₂₃) ∪ (A₃₄ ∪ A₄₁) := union_comm _ _
  have e2 : A₁₃ ∪ A₃₄ ∪ A₄₁ = (A₃₄ ∪ A₄₁) ∪ A₁₃ := by
    rw [union_assoc, union_comm]
  rw [eC] at hchord
  rw [eC, e2]
  -- the two sides meet in the endpoints of the chord
  have m1 : ∀ x, x ∈ A₁₂ → x ∈ A₂₃ → x = v₂ := fun x a b => by
    have : x ∈ A₁₂ ∩ A₂₃ := ⟨a, b⟩
    rwa [i1] at this
  have m2 : ∀ x, x ∈ A₂₃ → x ∈ A₃₄ → x = v₃ := fun x a b => by
    have : x ∈ A₂₃ ∩ A₃₄ := ⟨a, b⟩
    rwa [i2] at this
  have m3 : ∀ x, x ∈ A₃₄ → x ∈ A₄₁ → x = v₄ := fun x a b => by
    have : x ∈ A₃₄ ∩ A₄₁ := ⟨a, b⟩
    rwa [i3] at this
  have m4 : ∀ x, x ∈ A₄₁ → x ∈ A₁₂ → x = v₁ := fun x a b => by
    have : x ∈ A₄₁ ∩ A₁₂ := ⟨a, b⟩
    rwa [i4] at this
  have m5 : ∀ x, x ∈ A₁₂ → x ∈ A₃₄ → False := fun x a b => by
    have : x ∈ A₁₂ ∩ A₃₄ := ⟨a, b⟩
    rw [i5] at this
    exact this
  have m6 : ∀ x, x ∈ A₂₃ → x ∈ A₄₁ → False := fun x a b => by
    have : x ∈ A₂₃ ∩ A₄₁ := ⟨a, b⟩
    rw [i6] at this
    exact this
  have hDc : IsCompact (A₁₂ ∪ A₂₃) := (arc_compact h12).union (arc_compact h23)
  have hBc : IsCompact (A₃₄ ∪ A₄₁) := (arc_compact h34).union (arc_compact h41)
  have hDB : (A₁₂ ∪ A₂₃) ∩ (A₃₄ ∪ A₄₁) ⊆ A₁₃ := by
    rintro x ⟨hx1 | hx1, hx2 | hx2⟩
    · exact (m5 x hx1 hx2).elim
    · rw [m4 x hx2 hx1]; exact (arc_left h13)
    · rw [m2 x hx1 hx2]; exact (arc_right h13)
    · exact (m6 x hx1 hx2).elim
  -- points of the chord on the cycle are its endpoints
  have hend : ∀ x ∈ A₁₃, x ∈ (A₁₂ ∪ A₂₃) ∪ (A₃₄ ∪ A₄₁) → x = v₁ ∨ x = v₃ := by
    intro x hx hxC
    by_contra hcon
    exact (hchord ⟨hx, fun h => hcon h⟩).1 hxC
  have hXC : ∀ x ∈ A₁₃, x ∉ (A₁₂ ∪ A₂₃) ∪ (A₃₄ ∪ A₄₁) →
      x ∈ interiorRegion ((A₁₂ ∪ A₂₃) ∪ (A₃₄ ∪ A₄₁)) := by
    intro x hx hxC
    refine hchord ⟨hx, ?_⟩
    rintro (rfl | hx3)
    · exact hxC (Or.inl (Or.inl (arc_left h12)))
    · rw [mem_singleton_iff] at hx3
      subst hx3
      exact hxC (Or.inl (Or.inr (arc_right h23)))
  have hXD : ∀ x ∈ A₁₃, x ∈ A₃₄ ∪ A₄₁ → x ∈ A₁₂ ∪ A₂₃ := by
    intro x hx hxB
    rcases hend x hx (Or.inr hxB) with rfl | rfl
    · exact Or.inl (arc_left h12)
    · exact Or.inr (arc_right h23)
  have hXB : ∀ x ∈ A₁₃, x ∈ A₁₂ ∪ A₂₃ → x ∈ A₃₄ ∪ A₄₁ := by
    intro x hx hxD
    rcases hend x hx (Or.inl hxD) with rfl | rfl
    · exact Or.inr (arc_right h41)
    · exact Or.inl (arc_left h34)
  -- the open sides are connected
  have hBD : IsPreconnected ((A₃₄ ∪ A₄₁) \ (A₁₂ ∪ A₂₃)) := by
    have e : (A₃₄ ∪ A₄₁) \ (A₁₂ ∪ A₂₃) = (A₃₄ \ {v₃}) ∪ (A₄₁ \ {v₁}) := by
      ext x
      constructor
      · rintro ⟨hx | hx, hn⟩
        · exact Or.inl ⟨hx, fun h => hn (Or.inr (h ▸ (arc_right h23)))⟩
        · exact Or.inr ⟨hx, fun h => hn (Or.inl (h ▸ (arc_left h12)))⟩
      · rintro (⟨hx, hn⟩ | ⟨hx, hn⟩)
        · exact ⟨Or.inl hx, fun h => h.elim (fun h => m5 x h hx) fun h => hn (m2 x h hx)⟩
        · exact ⟨Or.inr hx, fun h => h.elim (fun h => hn (m4 x hx h)) fun h => m6 x h hx⟩
    rw [e]
    refine IsPreconnected.union v₄ ⟨(arc_right h34), fun h => ?_⟩ ⟨(arc_left h41), fun h => ?_⟩
      (arc_preconnected_left h34) (arc_preconnected_left (arc_symm h41))
    · exact m6 v₄ (by rw [mem_singleton_iff.mp h]; exact (arc_right h23)) (arc_left h41)
    · exact m5 v₄ (by rw [mem_singleton_iff.mp h]; exact (arc_left h12)) (arc_right h34)
  have hDBc : IsPreconnected ((A₁₂ ∪ A₂₃) \ (A₃₄ ∪ A₄₁)) := by
    have e : (A₁₂ ∪ A₂₃) \ (A₃₄ ∪ A₄₁) = (A₁₂ \ {v₁}) ∪ (A₂₃ \ {v₃}) := by
      ext x
      constructor
      · rintro ⟨hx | hx, hn⟩
        · exact Or.inl ⟨hx, fun h => hn (Or.inr (h ▸ (arc_right h41)))⟩
        · exact Or.inr ⟨hx, fun h => hn (Or.inl (h ▸ (arc_left h34)))⟩
      · rintro (⟨hx, hn⟩ | ⟨hx, hn⟩)
        · exact ⟨Or.inl hx, fun h => h.elim (fun h => m5 x hx h) fun h => hn (m4 x h hx)⟩
        · exact ⟨Or.inr hx, fun h => h.elim (fun h => hn (m2 x hx h)) fun h => m6 x hx h⟩
    rw [e]
    refine IsPreconnected.union v₂ ⟨(arc_right h12), fun h => ?_⟩ ⟨(arc_left h23), fun h => ?_⟩
      (arc_preconnected_left h12) (arc_preconnected_left (arc_symm h23))
    · exact m6 v₂ (arc_left h23) (by rw [mem_singleton_iff.mp h]; exact (arc_right h41))
    · exact m5 v₂ (arc_right h12) (by rw [mem_singleton_iff.mp h]; exact (arc_left h34))
  -- a point of the open chord, and logarithms for it on three of the four arcs
  obtain ⟨a, haX, ha1, ha3⟩ := (arc_exists_mid h13)
  have hai : a ∈ interiorRegion ((A₁₂ ∪ A₂₃) ∪ (A₃₄ ∪ A₄₁)) :=
    hchord ⟨haX, fun h => h.elim ha1 ha3⟩
  have haC := hai.1
  have hsing : ∀ {S : Set Plane} {p : Plane}, S = {p} → IsPreconnected S := by
    intro S p h
    rw [h]
    exact isPreconnected_singleton
  have l12 : LogOn A₁₂ a := (arc_logOn h12) fun h => haC (Or.inl (Or.inl h))
  have l23 : LogOn A₂₃ a := (arc_logOn h23) fun h => haC (Or.inl (Or.inr h))
  have l34 : LogOn A₃₄ a := (arc_logOn h34) fun h => haC (Or.inr (Or.inl h))
  have l41 : LogOn A₄₁ a := (arc_logOn h41) fun h => haC (Or.inr (Or.inr h))
  have lD : LogOn (A₁₂ ∪ A₂₃) a :=
    LogOn.union (arc_compact h12).isClosed (arc_compact h23).isClosed (hsing i1) l12 l23
  have lB : LogOn (A₃₄ ∪ A₄₁) a :=
    LogOn.union (arc_compact h34).isClosed (arc_compact h41).isClosed (hsing i3) l34 l41
  have lL : LogOn ((A₁₂ ∪ A₂₃) ∪ A₄₁) a := by
    refine LogOn.union hDc.isClosed (arc_compact h41).isClosed (hsing (p := v₁) ?_) lD l41
    ext x
    constructor
    · rintro ⟨hx | hx, hx4⟩
      · exact m4 x hx4 hx
      · exact (m6 x hx hx4).elim
    · intro hx
      rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨Or.inl (arc_left h12), (arc_right h41)⟩
  have lL' : LogOn ((A₃₄ ∪ A₄₁) ∪ A₁₂) a := by
    refine LogOn.union hBc.isClosed (arc_compact h12).isClosed (hsing (p := v₁) ?_) lB l12
    ext x
    constructor
    · rintro ⟨hx | hx, hx1⟩
      · exact (m5 x hx1 hx).elim
      · exact m4 x hx hx1
    · intro hx
      rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨Or.inr (arc_right h41), (arc_left h12)⟩
  have out1 : ∀ b ∈ (A₃₄ ∪ A₄₁) \ (A₁₂ ∪ A₂₃), b ∉ interiorRegion ((A₁₂ ∪ A₂₃) ∪ A₁₃) :=
    fun b hb => side_outside hDc hBc (arc_compact h13) hXC hXD hBD (hDc.union (arc_compact h41))
      subset_union_left (union_subset_union_right _ subset_union_right) hai lL hb
  have hXC' : ∀ x ∈ A₁₃, x ∉ (A₃₄ ∪ A₄₁) ∪ (A₁₂ ∪ A₂₃) →
      x ∈ interiorRegion ((A₃₄ ∪ A₄₁) ∪ (A₁₂ ∪ A₂₃)) := by
    rw [eC']
    exact hXC
  have hai' : a ∈ interiorRegion ((A₃₄ ∪ A₄₁) ∪ (A₁₂ ∪ A₂₃)) := by
    rw [eC']
    exact hai
  have out2 : ∀ b ∈ (A₁₂ ∪ A₂₃) \ (A₃₄ ∪ A₄₁), b ∉ interiorRegion ((A₃₄ ∪ A₄₁) ∪ A₁₃) :=
    fun b hb => side_outside hBc hDc (arc_compact h13) hXC' hXB hDBc (hBc.union (arc_compact h12))
      subset_union_left (union_subset_union_right _ subset_union_left) hai' lL' hb
  apply Subset.antisymm
  · intro x hx
    by_cases hxX : x ∈ A₁₃
    · refine Or.inl (Or.inr ⟨hxX, ?_⟩)
      rintro (rfl | hx3)
      · exact hx.1 (Or.inl (Or.inl (arc_left h12)))
      · rw [mem_singleton_iff] at hx3
        subst hx3
        exact hx.1 (Or.inl (Or.inr (arc_right h23)))
    · rcases region_cover hDc hBc (arc_compact h13) (arc_preconnected h13) hDB hx hxX with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  · rintro x ((hx | hx) | hx)
    · exact region_sub hXC out1 hx
    · exact hchord hx
    · have := region_sub hXC' out2 hx
      rwa [eC'] at this

end OMA.mo_295013_proof

theorem OMA.solution : type_of% @OMA.S_mo_295013.main := @OMA.mo_295013_proof.main_proof
