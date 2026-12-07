import OMAStatements.S_mo_352829

namespace OMA.S_mo_352829

theorem main' :
    (∀ g h x, act (xor g h) x = act g (act h x)) ∧
    (∀ g z, diag g z = z → g = false) ∧
    Topology.IsQuotientMap q ∧ Topology.IsQuotientMap b ∧
    (∀ z w, q z = q w ↔ ∃ g, diag g z = w) ∧
    (∀ x y, b x = b y ↔ ∃ g, act g x = y) ∧
    (∀ z, b (q z) = b z.1) ∧
    (∀ i : G, ContDiff ℝ ⊤ (fun x : ℝ => q (x,i))) ∧
    CompactSpace G ∧ Nontrivial G := by
  have hqc : Continuous q := by
    refine continuous_iff_continuousAt.2 ?_
    rintro ⟨x, g⟩
    have : (fun z : ℝ × G => q z) =ᶠ[nhds (x, g)] fun z => act g z.1 := by
      have hopen : IsOpen {z : ℝ × G | z.2 = g} :=
        (isOpen_discrete {g}).preimage continuous_snd
      filter_upwards [hopen.mem_nhds (by simp)] with z hz
      have hz' : z.2 = g := hz
      simp [q, hz']
    refine ContinuousAt.congr ?_ this.symm
    cases g
    · exact continuous_fst.continuousAt
    · exact (continuous_neg.comp continuous_fst).continuousAt
  have hbc : Continuous b := by
    unfold b; exact (continuous_abs).subtype_mk _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inferInstance, inferInstance⟩
  · intro g h x; cases g <;> cases h <;> simp [act]
  · intro g z hz
    cases g
    · rfl
    · exfalso
      rcases z with ⟨x, g'⟩
      cases g' <;> simp [diag] at hz
  · refine Topology.IsQuotientMap.of_comp (f := fun x : ℝ => (x, false))
      (by fun_prop) hqc ?_
    have : (q ∘ fun x : ℝ => (x, false)) = id := by funext x; simp [q, act]
    rw [this]; exact Topology.IsQuotientMap.id
  · refine Topology.IsQuotientMap.of_comp (f := fun y : Set.Ici (0:ℝ) => (y : ℝ))
      continuous_subtype_val hbc ?_
    have : (b ∘ fun y : Set.Ici (0:ℝ) => (y : ℝ)) = id := by
      funext y; apply Subtype.ext; simp [b, abs_of_nonneg (Set.mem_Ici.mp y.2)]
    rw [this]; exact Topology.IsQuotientMap.id
  · rintro ⟨x, g⟩ ⟨y, h⟩
    constructor
    · intro hq
      refine ⟨xor g h, ?_⟩
      simp only [q] at hq
      simp only [diag, Prod.mk.injEq]
      constructor
      · cases g <;> cases h <;> simp_all [act]
      · cases g <;> cases h <;> simp
    · rintro ⟨k, hk⟩
      simp only [diag, Prod.mk.injEq] at hk
      obtain ⟨h1, h2⟩ := hk
      subst h1 h2
      simp only [q]
      cases g <;> cases k <;> simp [act]
  · intro x y
    constructor
    · intro hb
      have : |x| = |y| := congrArg Subtype.val hb
      rcases abs_eq_abs.1 this with h | h
      · exact ⟨false, by simp [act, h]⟩
      · exact ⟨true, by simp [act, h]⟩
    · rintro ⟨g, rfl⟩
      apply Subtype.ext
      cases g <;> simp [b, act]
  · rintro ⟨x, g⟩
    apply Subtype.ext
    cases g <;> simp [b, q, act]
  · intro i
    cases i
    · show ContDiff ℝ ⊤ (fun x : ℝ => if false = true then -x else x)
      simp only [Bool.false_eq_true, if_false]
      exact contDiff_id
    · show ContDiff ℝ ⊤ (fun x : ℝ => if true = true then -x else x)
      simp only [if_true]
      exact contDiff_neg
end OMA.S_mo_352829

theorem OMA.solution : type_of% @OMA.S_mo_352829.main := OMA.S_mo_352829.main'
