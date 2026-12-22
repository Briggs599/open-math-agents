import OMAStatements.S_mse_380216

/-! Own proof of mse-380216 (lane D134). Shrinking argument over a finite chart cover.
Choose a contraction `h` of `E` (from `id` to the constant `y`). Over a chart `e` with
`G`-coordinate `γ p = (e p).2`, the map `(p, x) ↦ γ p • h (t, (γ p)⁻¹ • x)` is a
`G`-equivariant fibrewise homotopy from the identity to a map that forgets `x`. Damping the
time by a bump function `φ` with `tsupport φ ⊆ e.baseSet` extends it by the identity to all of
`P × E`. Compactness of `B` gives a finite chart cover and a subordinate bump covering in which
every point has a bump function equal to `1`; the composite of the finitely many damped
homotopies is an equivariant fibrewise homotopy `Φ` from the identity to a map independent
of the `E`-coordinate. Postcomposition with `Φ` contracts the space of equivariant maps onto
the equivariant map `p ↦ Φ 1 p y`; continuity in the compact-open topology uses the
continuity of evaluation for the locally compact space `P`. -/

namespace OMA.D134_380216

open OMA.S_mse_380216 unitInterval Filter Topology

/-- Clamp a real number into the unit interval. -/
noncomputable def clamp (s : ℝ) : I := Set.projIcc (0 : ℝ) 1 zero_le_one s

theorem continuous_clamp : Continuous clamp := by
  show Continuous fun s : ℝ => Set.projIcc (0 : ℝ) 1 zero_le_one s
  exact continuous_projIcc

theorem clamp_zero : clamp 0 = 0 :=
  (Set.projIcc_left (zero_le_one : (0 : ℝ) ≤ 1)).trans rfl

theorem clamp_one : clamp 1 = 1 :=
  (Set.projIcc_right (zero_le_one : (0 : ℝ) ≤ 1)).trans rfl

theorem coe0 : ((0 : I) : ℝ) = 0 := rfl

theorem coe1 : ((1 : I) : ℝ) = 1 := rfl

/-- Continuous `G`-equivariant fibrewise homotopies on `P × E` starting at the identity. -/
def Good (G : Type) {P E : Type} [Group G] [MulAction G P] [MulAction G E]
    [TopologicalSpace P] [TopologicalSpace E] (Φ : I → P → E → E) : Prop :=
  Continuous (fun x : I × P × E => Φ x.1 x.2.1 x.2.2) ∧ (∀ (p : P) (e : E), Φ 0 p e = e) ∧
    ∀ (t : I) (g : G) (p : P) (e : E), Φ t (g • p) (g • e) = g • Φ t p e

theorem good_comp {G P E : Type} [Group G] [MulAction G P] [MulAction G E]
    [TopologicalSpace P] [TopologicalSpace E] {Φ Ψ : I → P → E → E}
    (hΦ : Good G Φ) (hΨ : Good G Ψ) : Good G (fun t p e => Ψ t p (Φ t p e)) := by
  obtain ⟨c1, z1, e1⟩ := hΦ
  obtain ⟨c2, z2, e2⟩ := hΨ
  refine ⟨?_, fun p e => by simp only [z1, z2], fun t g p e => by simp only [e1, e2]⟩
  have hk : Continuous fun x : I × P × E => (x.1, x.2.1, Φ x.1 x.2.1 x.2.2) :=
    Continuous.prodMk continuous_fst (Continuous.prodMk continuous_snd.fst c1)
  exact c2.comp hk

theorem exists_good_list {G P E ι : Type} [Group G] [MulAction G P] [MulAction G E]
    [TopologicalSpace P] [TopologicalSpace E] (loc : ι → I → P → E → E)
    (hloc : ∀ i, Good G (loc i)) (S : ι → Set P)
    (hS : ∀ i, ∀ p ∈ S i, ∀ e e' : E, loc i 1 p e = loc i 1 p e') (l : List ι) :
    ∃ Φ : I → P → E → E, Good G Φ ∧
      ∀ i ∈ l, ∀ p ∈ S i, ∀ e e' : E, Φ 1 p e = Φ 1 p e' := by
  induction l with
  | nil =>
    refine ⟨fun _ _ e => e, ⟨continuous_snd.snd, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_⟩
    intro i hi
    simp at hi
  | cons a l ih =>
    obtain ⟨Φ, hΦ, hc⟩ := ih
    refine ⟨fun t p e => loc a t p (Φ t p e), good_comp hΦ (hloc a), ?_⟩
    intro i hi p hp e e'
    rcases List.mem_cons.1 hi with hia | hi'
    · rw [hia] at hp
      exact hS a p hp _ _
    · show loc a 1 p (Φ 1 p e) = loc a 1 p (Φ 1 p e')
      rw [hc i hi' p hp e e']

open Classical in
/-- The damped local contraction over the chart domain `U`, extended by the identity. -/
noncomputable def locMap {G B P E : Type} [Group G] [MulAction G E]
    (π : P → B) (U : Set B) (γ : P → G) (φ : B → ℝ) (h : I × E → E)
    (t : I) (p : P) (e : E) : E :=
  if π p ∈ U then γ p • h (clamp ((t : ℝ) * φ (π p)), (γ p)⁻¹ • e) else e

theorem locMap_good {G B P E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [TopologicalSpace P] [MulAction G P]
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    (π : P → B) (hπ : Continuous π) (hinv : ∀ (g : G) (p : P), π (g • p) = π p)
    (U : Set B) (hU : IsOpen U) (γ : P → G) (hγc : ∀ p, π p ∈ U → ContinuousAt γ p)
    (hγe : ∀ (g : G) (p : P), π p ∈ U → γ (g • p) = g * γ p)
    (φ : B → ℝ) (hφ : Continuous φ) (hφU : tsupport φ ⊆ U)
    (h : I × E → E) (hh : Continuous h) (h0 : ∀ e, h (0, e) = e) :
    Good G (locMap π U γ φ h) := by
  refine ⟨?_, ?_, ?_⟩
  · have hc := continuous_clamp
    have hΨ : Continuous (fun z : G × (I × P × E) =>
        z.1 • h (clamp ((z.2.1 : ℝ) * φ (π z.2.2.1)), z.1⁻¹ • z.2.2.2)) := by
      fun_prop
    have hpr : Continuous fun z : I × P × E => z.2.1 := continuous_snd.fst
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : π x.2.1 ∈ U
    · have hγx : ContinuousAt γ x.2.1 := hγc x.2.1 hx
      have hγz : ContinuousAt (fun z : I × P × E => γ z.2.1) x :=
        ContinuousAt.comp (g := γ) (f := fun z : I × P × E => z.2.1) hγx hpr.continuousAt
      have hk : ContinuousAt (fun z : I × P × E => (γ z.2.1, z)) x :=
        ContinuousAt.prodMk hγz continuousAt_id
      have hmem : {z : I × P × E | π z.2.1 ∈ U} ∈ 𝓝 x :=
        (hU.preimage (hπ.comp hpr)).mem_nhds hx
      refine (hΨ.continuousAt.comp hk).congr ?_
      filter_upwards [hmem] with z hz
      have hz' : π z.2.1 ∈ U := hz
      simp only [Function.comp_apply, locMap, if_pos hz']
    · have hx' : π x.2.1 ∉ tsupport φ := fun hh' => hx (hφU hh')
      have hmem : {z : I × P × E | π z.2.1 ∉ tsupport φ} ∈ 𝓝 x :=
        ((isClosed_tsupport φ).isOpen_compl.preimage (hπ.comp hpr)).mem_nhds hx'
      have hid : ContinuousAt (fun z : I × P × E => z.2.2) x :=
        (continuous_snd.snd : Continuous fun z : I × P × E => z.2.2).continuousAt
      refine hid.congr ?_
      filter_upwards [hmem] with z hz
      have hz' : π z.2.1 ∉ tsupport φ := hz
      have hz0 : φ (π z.2.1) = 0 := image_eq_zero_of_notMem_tsupport hz'
      by_cases hzU : π z.2.1 ∈ U
      · simp only [locMap, if_pos hzU, hz0, mul_zero, clamp_zero, h0, smul_inv_smul]
      · simp only [locMap, if_neg hzU]
  · intro p e
    by_cases hp : π p ∈ U
    · simp only [locMap, if_pos hp, coe0, zero_mul, clamp_zero, h0, smul_inv_smul]
    · simp only [locMap, if_neg hp]
  · intro t g p e
    by_cases hp : π p ∈ U
    · have hgp : π (g • p) ∈ U := by rw [hinv]; exact hp
      have hγ : γ (g • p) = g * γ p := hγe g p hp
      simp only [locMap, if_pos hp, if_pos hgp, hγ, hinv, mul_inv_rev, mul_smul, inv_smul_smul]
    · have hgp : π (g • p) ∉ U := by rw [hinv]; exact hp
      simp only [locMap, if_neg hp, if_neg hgp]

theorem locMap_const {G B P E : Type} [Group G] [MulAction G E] [TopologicalSpace B]
    (π : P → B) (U : Set B) (γ : P → G) (φ : B → ℝ) (hφU : tsupport φ ⊆ U)
    (h : I × E → E) (y : E) (h1 : ∀ e, h (1, e) = y)
    (p : P) (hp1 : φ (π p) = 1) (e e' : E) :
    locMap π U γ φ h 1 p e = locMap π U γ φ h 1 p e' := by
  have hne : π p ∈ Function.support φ := by
    rw [Function.mem_support, hp1]
    exact one_ne_zero
  have hp : π p ∈ U := hφU (subset_tsupport φ hne)
  simp only [locMap, if_pos hp, coe1, hp1, one_mul, clamp_one, h1]

theorem contractible : ∀ {G B P E : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [TopologicalSpace P] [LocallyCompactSpace P] [MulAction G P]
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] [ContractibleSpace E]
    (π : P → B), IsPrincipal (G := G) π →
    ContractibleSpace (EquivariantMaps G P E) := by
  intro G B P E _ _ _ _ _ _ _ _ _ _ _ _ _ π hP
  -- a contraction of `E`
  obtain ⟨y, hy⟩ := id_nullhomotopic E
  obtain ⟨H⟩ := hy
  have hh : Continuous (⇑H) := H.continuous
  have h0 : ∀ e : E, H (0, e) = e := fun e => H.apply_zero e
  have h1 : ∀ e : E, H (1, e) = y := fun e => H.apply_one e
  -- a finite chart cover and a subordinate bump covering
  choose ch hch hequiv using hP.charts
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b => (ch b).baseSet)
    (fun b => (ch b).open_baseSet) (fun b _ => Set.mem_iUnion.2 ⟨b, hch b⟩)
  have hcov : (Set.univ : Set B) ⊆ ⋃ i : t, (ch i.1).baseSet := by
    intro b _
    obtain ⟨i, hi, hbi⟩ : ∃ i ∈ t, b ∈ (ch i).baseSet := by simpa using ht (Set.mem_univ b)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hbi⟩
  obtain ⟨f, hf⟩ := BumpCovering.exists_isSubordinate isClosed_univ
    (fun i : t => (ch i.1).baseSet) (fun i => (ch i.1).open_baseSet) hcov
  -- the local damped contractions
  have hγc : ∀ (i : t) (p : P), π p ∈ (ch i.1).baseSet →
      ContinuousAt (fun p => ((ch i.1) p).2) p := by
    intro i p hp
    have hs : p ∈ (ch i.1).source := (ch i.1).mem_source.2 hp
    exact ((ch i.1).toOpenPartialHomeomorph.continuousAt hs).snd
  have hloc : ∀ i : t, Good G
      (locMap π (ch i.1).baseSet (fun p => ((ch i.1) p).2) (f i) ⇑H) := fun i =>
    locMap_good π hP.continuous_proj hP.invariant _ (ch i.1).open_baseSet _ (hγc i)
      (fun g p hp => hequiv i.1 g p ((ch i.1).mem_source.2 hp)) (f i) (f i).continuous (hf i)
      _ hh h0
  have hS : ∀ i : t, ∀ p ∈ {p : P | f i (π p) = 1}, ∀ e e' : E,
      locMap π (ch i.1).baseSet (fun p => ((ch i.1) p).2) (f i) ⇑H 1 p e =
      locMap π (ch i.1).baseSet (fun p => ((ch i.1) p).2) (f i) ⇑H 1 p e' :=
    fun i p hp e e' => locMap_const π _ _ (f i) (hf i) ⇑H y h1 p hp e e'
  obtain ⟨Φ, ⟨hΦc, hΦ0, hΦe⟩, hΦk⟩ := exists_good_list
    (fun i : t => locMap π (ch i.1).baseSet (fun p => ((ch i.1) p).2) (f i) ⇑H) hloc
    (fun i : t => {p : P | f i (π p) = 1}) hS (Finset.univ : Finset t).toList
  have hconst : ∀ (p : P) (e e' : E), Φ 1 p e = Φ 1 p e' := by
    intro p e e'
    exact hΦk (f.ind (π p) (Set.mem_univ _)) (Finset.mem_toList.2 (Finset.mem_univ _)) p
      (f.ind_apply (π p) (Set.mem_univ _)) e e'
  -- the centre of the contraction
  have hk1 : Continuous fun p : P => ((1 : I), p, y) :=
    Continuous.prodMk continuous_const (Continuous.prodMk continuous_id continuous_const)
  have hΦ1 : Continuous fun p : P => Φ 1 p y := hΦc.comp hk1
  have hs0 : ∀ (g : G) (p : P), Φ 1 (g • p) y = g • Φ 1 p y := by
    intro g p
    calc Φ 1 (g • p) y = Φ 1 (g • p) (g • (g⁻¹ • y)) := by rw [smul_inv_smul]
      _ = g • Φ 1 p (g⁻¹ • y) := hΦe 1 g p _
      _ = g • Φ 1 p y := by rw [hconst p (g⁻¹ • y) y]
  let s0 : EquivariantMaps G P E := ⟨⟨fun p => Φ 1 p y, hΦ1⟩, hs0⟩
  -- the contracting homotopy
  have hKc : ∀ x : I × EquivariantMaps G P E, Continuous fun p : P => Φ x.1 p (x.2.1 p) := by
    intro x
    have hk : Continuous fun p : P => (x.1, p, x.2.1 p) :=
      Continuous.prodMk continuous_const (Continuous.prodMk continuous_id x.2.1.continuous)
    exact hΦc.comp hk
  have hKe : ∀ (x : I × EquivariantMaps G P E) (g : G) (p : P),
      Φ x.1 (g • p) (x.2.1 (g • p)) = g • Φ x.1 p (x.2.1 p) := by
    intro x g p
    rw [x.2.2 g p]
    exact hΦe x.1 g p _
  let K : I × EquivariantMaps G P E → EquivariantMaps G P E := fun x =>
    ⟨⟨fun p => Φ x.1 p (x.2.1 p), hKc x⟩, hKe x⟩
  have hK : Continuous K := by
    show Continuous fun x : I × EquivariantMaps G P E =>
      (⟨⟨fun p => Φ x.1 p (x.2.1 p), hKc x⟩, hKe x⟩ : EquivariantMaps G P E)
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hv : Continuous fun z : (I × EquivariantMaps G P E) × P => (z.1.2.1 : C(P, E)) :=
      continuous_subtype_val.comp continuous_fst.snd
    have hev : Continuous fun z : (I × EquivariantMaps G P E) × P => z.1.2.1 z.2 :=
      hv.eval continuous_snd
    have hk : Continuous fun z : (I × EquivariantMaps G P E) × P => (z.1.1, z.2, z.1.2.1 z.2) :=
      Continuous.prodMk continuous_fst.fst (Continuous.prodMk continuous_snd hev)
    exact hΦc.comp hk
  have hK0 : ∀ x : EquivariantMaps G P E, K (0, x) = x := fun x =>
    Subtype.ext (ContinuousMap.ext fun p => hΦ0 p (x.1 p))
  have hK1 : ∀ x : EquivariantMaps G P E, K (1, x) = s0 := fun x =>
    Subtype.ext (ContinuousMap.ext fun p => hconst p (x.1 p) y)
  refine (contractible_iff_id_nullhomotopic _).2 ⟨s0, ?_⟩
  exact ⟨{ toFun := K, continuous_toFun := hK, map_zero_left := hK0, map_one_left := hK1 }⟩

end OMA.D134_380216

theorem OMA.solution : type_of% @OMA.S_mse_380216.main := @OMA.D134_380216.contractible
