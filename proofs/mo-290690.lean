import OMAStatements.S_mo_290690

namespace OMA.S_mo_290690.D233M

open OMA.S_mo_290690

theorem good_mem : ¬ (![0, 0, 1] : Coordinates) ∈ goodCyclesᶜ := by
  intro h
  apply h
  rintro ⟨p, -, hp⟩
  have hx := hp ⟨0, rfl⟩
  rcases hx with ⟨h1, h2⟩
  simp only [support, divisor, Set.mem_setOf_eq] at h1 h2
  simp [h2] at h1

theorem bad_mem (t : ℂ) (ht : t ≠ 0) : (![t, 0, 1] : Coordinates) ∈ goodCyclesᶜ := by
  intro hg
  apply hg
  have hne : (![0, t⁻¹, 0] : Coordinates) ≠ ![0, t⁻¹, 1] := by
    intro h
    have := congrFun h 2
    simp at this
  refine ⟨![![0, t⁻¹, 0], ![0, t⁻¹, 1]], ?_, ?_⟩
  · first
    | exact affineIndependent_of_ne ℂ hne
    | exact affineIndependent_of_ne hne
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [support, divisor, ht]

theorem not_open : ¬ IsZariskiOpen goodCycles := by
  rintro ⟨E, hE⟩
  have hgood := good_mem
  rw [hE] at hgood
  simp only [Set.mem_setOf_eq] at hgood
  push_neg at hgood
  obtain ⟨f, hf, hf0⟩ := hgood
  have hbad : ∀ t : ℂ, t ≠ 0 → MvPolynomial.eval (![t, 0, 1] : Coordinates) f = 0 := by
    intro t ht
    have h := bad_mem t ht
    rw [hE] at h
    exact h f hf
  have hv : Continuous (fun t : ℂ => (![t, 0, 1] : Coordinates)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · first
      | exact continuous_id
      | (simp; fun_prop)
    · first
      | exact continuous_const
      | (simp; fun_prop)
    · first
      | exact continuous_const
      | (simp; fun_prop)
  have hg : Continuous (fun t : ℂ => MvPolynomial.eval (![t, 0, 1] : Coordinates) f) :=
    (MvPolynomial.continuous_eval f).comp hv
  have hclosed : IsClosed {t : ℂ | MvPolynomial.eval (![t, 0, 1] : Coordinates) f = 0} :=
    isClosed_eq hg continuous_const
  have hsub : ({0}ᶜ : Set ℂ) ⊆ {t : ℂ | MvPolynomial.eval (![t, 0, 1] : Coordinates) f = 0} :=
    fun t ht => hbad t ht
  have hcl := hclosed.closure_subset_iff.mpr hsub
  rw [closure_compl_singleton] at hcl
  exact hf0 (hcl (Set.mem_univ 0))

end OMA.S_mo_290690.D233M

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290690.main) := by
  intro h
  exact OMA.S_mo_290690.D233M.not_open h
