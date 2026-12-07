import OMAStatements.S_mo_345511

namespace OMA.S_mo_345511

theorem main' : ∀ (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Finite X] [MulAction G X] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] [MulAction.IsPretransitive G X] (x : X),
    (∃ S : Stage G, Nonempty (StageMap S x)) ∧
    ∀ (S T : Stage G) (f : StageMap S x) (h : StageMap T x),
      ∃ R : Stage G, R.N ≤ S.N ∧ R.N ≤ T.N ∧ ∀ a : G,
        f.val (QuotientGroup.mk a) = h.val (QuotientGroup.mk a) := by
  intro G X _ _ _ _ _ _ _ _ _ x
  have key : ∀ (S : Stage G) (f : StageMap S x) (a : G),
      f.val (QuotientGroup.mk a) = a • x := by
    intro S f a
    have := f.2.2 a 1
    rw [mul_one, f.2.1] at this
    exact this
  refine ⟨?_, ?_⟩
  · let φ := MulAction.toPermHom G X
    have hmem : ∀ g : G, g ∈ φ.ker ↔ ∀ y : X, g • y = y := by
      intro g
      rw [MonoidHom.mem_ker]
      constructor
      · intro h y
        have := congrArg (fun σ : Equiv.Perm X => σ y) h
        simpa [φ] using this
      · intro h; ext y; simpa [φ] using h y
    have hset : (φ.ker : Set G) = ⋂ y : X, (fun g : G => g • y) ⁻¹' {y} := by
      ext g; simp only [SetLike.mem_coe, hmem, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
    have hopen : IsOpen (φ.ker : Set G) := by
      rw [hset]
      exact isOpen_iInter_of_finite fun y =>
        (isOpen_discrete {y}).preimage (continuous_id.smul continuous_const)
    have hfin : Finite (G ⧸ φ.ker) :=
      Finite.of_injective (QuotientGroup.kerLift φ) (QuotientGroup.kerLift_injective φ)
    refine ⟨⟨φ.ker, inferInstance, hopen, hfin⟩, ⟨⟨fun q => Quotient.liftOn' q (fun g => g • x)
      (fun a b hab => ?_), ?_, ?_⟩⟩⟩
    · have hab' : a⁻¹ * b ∈ φ.ker := QuotientGroup.leftRel_apply.mp hab
      have h2 : (a⁻¹ * b) • x = x := (hmem _).mp hab' x
      calc a • x = a • ((a⁻¹ * b) • x) := by rw [h2]
        _ = b • x := by rw [smul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
    · show (1 : G) • x = x
      exact one_smul G x
    · intro g a
      show (g * a) • x = g • (a • x)
      exact mul_smul g a x
  · intro S T f h
    haveI := S.normal; haveI := T.normal
    haveI := S.finite; haveI := T.finite
    haveI : S.N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    haveI : T.N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hfin : Finite (G ⧸ (S.N ⊓ T.N)) := Subgroup.finite_quotient_of_finiteIndex
    refine ⟨⟨S.N ⊓ T.N, inferInstance, ?_, hfin⟩, inf_le_left, inf_le_right, fun a => ?_⟩
    · rw [Subgroup.coe_inf]; exact S.opened.inter T.opened
    · rw [key S f a, key T h a]
end OMA.S_mo_345511

theorem OMA.solution : type_of% @OMA.S_mo_345511.main := OMA.S_mo_345511.main'
