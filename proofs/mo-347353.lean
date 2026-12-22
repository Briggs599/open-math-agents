import OMAStatements.S_mo_347353

theorem OMA.solution : type_of% @OMA.S_mo_347353.main := by
  intro X I _ A g jets hcont hanal hW
  classical
  set N : ℕ := g * (g + 1) / 2 with hN
  let L : VectorBundleCore ℂ X ℂ I :=
    { baseSet := A.domain
      isOpen_baseSet := fun i => (A.chart i).open_source
      indexAt := A.chartAt
      mem_baseSet_at := A.mem_chartAt
      coordChange := fun i j x => (A.jacobian i j x ^ N) • ContinuousLinearMap.id ℂ ℂ
      coordChange_self := by
        intro i x hx v
        have h1 := A.jacobian_self i x hx
        simp [h1]
      continuousOn_coordChange := by
        intro i j
        exact ((A.continuousOn_jacobian i j).pow N).smul continuousOn_const
      coordChange_comp := by
        intro i j k x hx v
        have h1 := A.jacobian_comp i j k x hx
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [← h1, mul_pow]
        ring }
  have hL : ∀ i j x v, L.coordChange i j x v = A.jacobian i j x ^ N * v := by
    intro i j x v
    show ((A.jacobian i j x ^ N) • ContinuousLinearMap.id ℂ ℂ) v = _
    simp
  let s : ∀ x, L.Fiber x := fun x => (OMA.S_mo_347353.wronskian jets (A.chartAt x) x : ℂ)
  have hs : ∀ i x, x ∈ A.domain i →
      L.coordChange (A.chartAt x) i x (s x) = OMA.S_mo_347353.wronskian jets i x := by
    intro i x hx
    rw [hL]
    exact (hW (A.chartAt x) i x ⟨A.mem_chartAt x, hx⟩).symm
  have hloc : ∀ i x, x ∈ A.domain i → (L.localTriv i ⟨x, s x⟩).2 =
      OMA.S_mo_347353.wronskian jets i x := by
    intro i x hx
    exact hs i x hx
  refine ⟨L, s, rfl, hL, ?_, hloc, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun x₀ => ?_
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    have hopen : IsOpen (A.domain (A.chartAt x₀)) := (A.chart (A.chartAt x₀)).open_source
    have hx₀ : x₀ ∈ A.domain (A.chartAt x₀) := A.mem_chartAt x₀
    have hc : ContinuousAt (OMA.S_mo_347353.wronskian jets (A.chartAt x₀)) x₀ :=
      (hcont (A.chartAt x₀)).continuousAt (hopen.mem_nhds hx₀)
    refine hc.congr ?_
    filter_upwards [hopen.mem_nhds hx₀] with x hx
    exact (hloc (A.chartAt x₀) x hx).symm
  · intro i
    refine (hanal i).congr (A.chart i).open_target ?_
    intro z hz
    have hmem : (A.chart i).symm z ∈ A.domain i := (A.chart i).map_target hz
    exact (hloc i _ hmem).symm
  · intro i j
    have h1 := ((A.analytic_jacobian i j).pow N).mul (analyticOnNhd_const (v := (1 : ℂ)))
    refine h1.congr ((A.chart i).isOpen_inter_preimage_symm (A.chart j).open_source) ?_
    intro z _
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [hL]
  · intro C i x hC
    have hdet : OMA.S_mo_347353.wronskian (fun j y => C * jets j y) i x =
        C.det * OMA.S_mo_347353.wronskian jets i x := by
      simp only [OMA.S_mo_347353.wronskian, Matrix.det_mul]
    refine ⟨hdet, ?_⟩
    rw [hdet, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h hC
      · exact h
    · intro h
      exact Or.inr h
