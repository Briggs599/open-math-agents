import OMAStatements.S_mo_506607

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
open OMA.S_mo_506607 in
theorem OMA.solution : type_of% @OMA.S_mo_506607.main := by
  intro k _
  refine ⟨?_, ?_⟩
  · intro R _ _ _ f
    apply TrivSqZeroExt.algHom_ext
    intro m
    have h : (f (TrivSqZeroExt.inr m)) ^ 2 = 0 := by
      rw [← map_pow, sq, TrivSqZeroExt.inr_mul_inr, map_zero]
    have h0 : f (TrivSqZeroExt.inr m) = 0 := IsReduced.eq_zero _ ⟨2, h⟩
    rw [h0]
    simp
  · refine ⟨AlgHom.id k (TrivSqZeroExt k k),
      (TrivSqZeroExt.inlAlgHom k k k).comp (TrivSqZeroExt.fstHom k k k), ?_, ?_⟩
    · intro h
      have := congrArg (fun φ : TrivSqZeroExt k k →ₐ[k] TrivSqZeroExt k k =>
        (φ (TrivSqZeroExt.inr (1 : k))).snd) h
      simp at this
    · exact AlgHom.ext fun x => by simp
