import OMAStatements.S_arxiv_2106_00383

open MeasureTheory OMA.S_arxiv_2106_00383 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00383.main := by
  intro i f hf _hint
  set g : (Fin 3 → ℝ) → ℝ := fun v => f v * (v i * Real.sqrt (maxwell v)) with hg
  have hrefl_i : ∀ v, reflect i v i = -v i := by
    intro v
    simp [reflect]
  have hrefl_j : ∀ v j, (reflect i v j) ^ 2 = (v j) ^ 2 := by
    intro v j
    unfold reflect
    split_ifs <;> ring
  have hmax : ∀ v, maxwell (reflect i v) = maxwell v := by
    intro v
    simp only [maxwell, speedSq, hrefl_j]
  have hodd : ∀ v, g (reflect i v) = -g v := by
    intro v
    by_cases hv : v i = 0
    · simp only [hg, hrefl_i, hv, neg_zero, zero_mul, mul_zero]
    · simp only [hg, hf v hv, hrefl_i, hmax]
      ring
  have hmeas : Measurable (reflect i) := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j = i
    · subst h
      simp only [reflect, if_true]
      exact (measurable_pi_apply j).neg
    · simp only [reflect, h, if_false]
      exact measurable_pi_apply j
  have hinvol : Function.Involutive (reflect i) := by
    intro v
    funext j
    unfold reflect
    split_ifs <;> simp
  let e : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    { toEquiv := Function.Involutive.toPerm (reflect i) hinvol
      measurable_toFun := hmeas
      measurable_invFun := hmeas }
  have hmp : MeasurePreserving (reflect i) := by
    have := volume_preserving_pi (f := fun (j : Fin 3) (x : ℝ) => if j = i then -x else x)
      (fun j => by
        by_cases h : j = i
        · have e1 : (fun x : ℝ => if j = i then -x else x) = Neg.neg := by
            funext x
            simp [h]
          show MeasurePreserving (fun x : ℝ => if j = i then -x else x) volume volume
          rw [e1]
          exact Measure.measurePreserving_neg volume
        · have e1 : (fun x : ℝ => if j = i then -x else x) = id := by
            funext x
            simp [h]
          show MeasurePreserving (fun x : ℝ => if j = i then -x else x) volume volume
          rw [e1]
          exact MeasurePreserving.id volume)
    exact this
  have hmp' : MeasurePreserving e := hmp
  have h1 : ∫ v, g (e v) = ∫ v, g v := hmp'.integral_comp' g
  have h2 : ∫ v, g (e v) = -∫ v, g v := by
    rw [← integral_neg]
    congr 1
    funext v
    exact hodd v
  show ∫ v, g v = 0
  linarith
