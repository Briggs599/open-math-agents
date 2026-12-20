import OMAStatements.S_mo_290682

namespace OMA.S_mo_290682.D233M

open OMA.S_mo_290682

theorem key (S : Set ChowLine) (U V : ℂ → Vector) (hU : Continuous U) (hV : Continuous V)
    (h : ∀ t, ∃ j, minors (U t) (V t) j ≠ 0)
    (h0 : lineOf (U 0) (V 0) (h 0) ∉ S)
    (ht : ∀ t : ℂ, t ≠ 0 → lineOf (U t) (V t) (h t) ∈ S) : ¬ ChowClosed S := by
  rintro ⟨F, -, hF⟩
  have h0' := h0
  rw [hF] at h0'
  push_neg at h0'
  obtain ⟨f, hf, hf0⟩ := h0'
  have hm : Continuous fun t => minors (U t) (V t) := by
    refine continuous_pi fun j => ?_
    unfold minors
    exact (((continuous_apply j.1).comp hU).mul ((continuous_apply j.2).comp hV)).sub
      (((continuous_apply j.2).comp hU).mul ((continuous_apply j.1).comp hV))
  have hg : Continuous fun t => MvPolynomial.eval (minors (U t) (V t)) f :=
    (MvPolynomial.continuous_eval f).comp hm
  have hclosed : IsClosed {t : ℂ | MvPolynomial.eval (minors (U t) (V t)) f = 0} :=
    isClosed_eq hg continuous_const
  have hsub : ({0}ᶜ : Set ℂ) ⊆ {t : ℂ | MvPolynomial.eval (minors (U t) (V t)) f = 0} :=
    fun t ht' => (hF _ _ _).mp (ht t ht') f hf
  have hcl := hclosed.closure_subset_iff.mpr hsub
  rw [closure_compl_singleton] at hcl
  exact hf0 (hcl (Set.mem_univ 0))

theorem contU (g : ℂ → Vector) (hg : ∀ j, Continuous fun t => g t j) : Continuous g :=
  continuous_pi hg

instance instInfC : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective

/-- First family: lines `span(e₂ + t e₁, e₃)`. -/
def U1 (t : ℂ) : Vector := ![0, t, 1, 0]
def V1 (_ : ℂ) : Vector := ![0, 0, 0, 1]

theorem h1 (t : ℂ) : ∃ j, minors (U1 t) (V1 t) j ≠ 0 := ⟨(2, 3), by simp [minors, U1, V1]⟩

theorem part1 : ¬ ChowClosed intersectionLocusᶜ := by
  refine key _ U1 V1 ?_ ?_ h1 ?_ ?_
  · refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  · exact continuous_const
  · intro hmem
    apply hmem
    show Set.Finite {x : Vector | x ∈ spanPair (U1 0) (V1 0) ∧ x 0 = 0 ∧ x 1 = 1}
    simp only [spanPair, Set.mem_setOf_eq]
    refine Set.Finite.subset Set.finite_empty ?_
    rintro x ⟨⟨a, b, rfl⟩, hx0, hx1⟩
    simp [U1, V1] at hx1
  · intro t ht
    simp only [Set.mem_compl_iff, intersectionLocus, lineOf, spanPair, Set.mem_setOf_eq]
    refine Set.infinite_of_injective_forall_mem (f := fun b : ℂ => (![0, 1, t⁻¹, b] : Vector)) ?_ ?_
    · intro b c hbc
      have := congrFun hbc 3
      simpa using this
    · intro b
      refine ⟨⟨t⁻¹, b, ?_⟩, by simp, by simp⟩
      funext j
      fin_cases j <;> simp [U1, V1, ht]

/-- Second family: lines `span(e₁ + t e₀, e₂)`. -/
def U2 (t : ℂ) : Vector := ![t, 1, 0, 0]
def V2 (_ : ℂ) : Vector := ![0, 0, 1, 0]

theorem h2 (t : ℂ) : ∃ j, minors (U2 t) (V2 t) j ≠ 0 := ⟨(1, 2), by simp [minors, U2, V2]⟩

theorem part2 : ¬ ChowClosed intersectionLocus := by
  refine key _ U2 V2 ?_ ?_ h2 ?_ ?_
  · refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  · exact continuous_const
  · simp only [intersectionLocus, lineOf, spanPair, Set.mem_setOf_eq]
    refine Set.infinite_of_injective_forall_mem (f := fun b : ℂ => (![0, 1, b, 0] : Vector)) ?_ ?_
    · intro b c hbc
      have := congrFun hbc 2
      simpa using this
    · intro b
      refine ⟨⟨1, b, ?_⟩, by simp, by simp⟩
      funext j
      fin_cases j <;> simp [U2, V2]
  · intro t ht
    simp only [intersectionLocus, lineOf, spanPair, Set.mem_setOf_eq]
    refine Set.Finite.subset Set.finite_empty ?_
    rintro x ⟨⟨a, b, rfl⟩, hx0, hx1⟩
    simp [U2, V2] at hx0 hx1 <;> simp_all

end OMA.S_mo_290682.D233M

theorem OMA.solution : type_of% @OMA.S_mo_290682.main :=
  ⟨OMA.S_mo_290682.D233M.part1, OMA.S_mo_290682.D233M.part2⟩
