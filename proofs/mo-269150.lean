import OMAStatements.S_mo_269150

open OMA.S_mo_269150 in
theorem OMA.solution : type_of% @OMA.S_mo_269150.main := by
  intro C f hf hC hMM
  obtain ⟨M, hM⟩ := hMM
  have hc : ContDiff ℂ (⊤ : ℕ∞) f := hf.contDiff
  have h1 : ContDiff ℂ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hc).2
  have hd1 : Differentiable ℂ (deriv f) := (contDiff_infty_iff_deriv.mp h1).1
  have h2 : ContDiff ℂ (⊤ : ℕ∞) (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp h1).2
  have hd2 : Differentiable ℂ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp h2).1
  have hb : Bornology.IsBounded (Set.range (deriv (deriv f))) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨M, by rintro _ ⟨z, rfl⟩; exact hM z⟩
  obtain ⟨k, hk⟩ : ∃ k, ∀ z, deriv (deriv f) z = k :=
    ⟨_, fun z => hd2.apply_eq_apply_of_bounded hb z 0⟩
  -- first integration
  have hgD : ∀ z, HasDerivAt (fun z => deriv f z - k * z) (deriv (deriv f) z - k * 1) z :=
    fun z => (hd1 z).hasDerivAt.sub ((hasDerivAt_id z).const_mul k)
  have hg : Differentiable ℂ (fun z => deriv f z - k * z) :=
    fun z => (hgD z).differentiableAt
  have hg' : ∀ z, deriv (fun z => deriv f z - k * z) z = 0 := by
    intro z; rw [(hgD z).deriv, hk z]; ring
  have hb' : ∀ z, deriv f z = k * z + deriv f 0 := by
    intro z
    have := is_const_of_deriv_eq_zero hg hg' z 0
    linear_combination this
  -- second integration
  have hhD : ∀ z, HasDerivAt (fun z => f z - (k / 2 * (z * z) + deriv f 0 * z))
      (deriv f z - (k / 2 * (1 * z + z * 1) + deriv f 0 * 1)) z :=
    fun z => (hf z).hasDerivAt.sub
      ((((hasDerivAt_id z).mul (hasDerivAt_id z)).const_mul (k / 2)).add
        ((hasDerivAt_id z).const_mul (deriv f 0)))
  have hh : Differentiable ℂ (fun z => f z - (k / 2 * (z * z) + deriv f 0 * z)) :=
    fun z => (hhD z).differentiableAt
  have hh' : ∀ z, deriv (fun z => f z - (k / 2 * (z * z) + deriv f 0 * z)) z = 0 := by
    intro z; rw [(hhD z).deriv, hb' z]; ring
  have hf' : ∀ z, f z = k / 2 * z ^ 2 + deriv f 0 * z + f 0 := by
    intro z
    have := is_const_of_deriv_eq_zero hh hh' z 0
    linear_combination this
  refine ⟨k / 2, deriv f 0, f 0, ?_⟩
  rw [hC]
  ext p
  simp only [Set.mem_setOf_eq, hf' p.1]
