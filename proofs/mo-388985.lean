import OMAStatements.S_mo_388985

theorem OMA.solution : type_of% @OMA.S_mo_388985.main := by
  intro U hU star hstar A V hA hV F Ke Km hFA hFV hdF hdsF
  have hUD : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have hcl : ∀ x ∈ U, x ∈ closure (interior U) := fun x hx =>
    subset_closure (by rwa [hU.interior_eq])
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : Set.EqOn (fun y => star y (F y)) (fun y => (-1 : ℝ) • extDerivWithin V U y) U := by
      intro y hy
      have e := hFV hy
      simp only at e
      simp only
      rw [e, hstar y hy, neg_one_smul]
    rw [← hdsF hx, extDerivWithin_congr' h1 hx, extDerivWithin_fun_smul _ _ (hUD x hx),
      extDerivWithin_extDerivWithin_apply (hV.contDiffWithinAt hx) (by simp) hUD (hcl x hx) hx]
    all_goals simp
  · rw [← hdF hx, extDerivWithin_congr' hFA hx,
      extDerivWithin_extDerivWithin_apply (hA.contDiffWithinAt hx) (by simp) hUD (hcl x hx) hx]
    all_goals simp
