import OMAStatements.S_arxiv_1805_08745

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_08745.main := by
  intro H G O _ _ _ _ _ _ f _ hmul
  have hf1 : ∀ x, f x = MulOpposite.op x • f 1 := by
    intro x
    have := hmul 1 x
    rwa [one_mul] at this
  have hfix : ∀ a, f a = f 1 → ∀ z, f z = f 1 → f (a * z) = f 1 := by
    intro a ha z hz
    rw [hmul, ha, ← hf1, hz]
  let K : Subgroup (Hᵐᵒᵖ × G) :=
    { carrier := {k | f k = f 1}
      mul_mem' := fun {a b} ha hb => hfix a ha b hb
      one_mem' := rfl
      inv_mem' := fun {a} ha => by
        show f a⁻¹ = f 1
        have h1 : MulOpposite.op a • f 1 = f 1 := by rw [← hf1]; exact ha
        rw [hf1 a⁻¹, ← h1, smul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one,
          one_smul, h1] }
  refine ⟨K, fun k x => ?_, fun x y hxy => ?_⟩
  · rw [hmul, k.2, ← hf1]
  · have hmem : y * x⁻¹ ∈ K := by
      show f (y * x⁻¹) = f 1
      rw [hmul, ← hxy, hf1 x, smul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one,
        one_smul]
    refine ⟨⟨y * x⁻¹, hmem⟩, by simp, fun k hk => ?_⟩
    apply Subtype.ext
    show k.val = y * x⁻¹
    rw [← hk, mul_inv_cancel_right]
