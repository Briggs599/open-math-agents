import OMAStatements.S_mo_450746

open FirstOrder FirstOrder.Language OMA.S_mo_450746 in
theorem OMA.solution : type_of% @OMA.S_mo_450746.main := by
  intro ι ops
  letI := graphStructure ops
  have hR : ∀ n (r : ι n) (xs : Fin (n + 1) → Ordinal) (y : Ordinal),
      (graphFormula n r).Realize xs (fun _ => y) ↔ ops n r xs = some y := by
    intro n r xs y
    simp only [graphFormula, BoundedFormula.Realize]
    show ops n r _ = some _ ↔ _
    constructor
    · intro h
      convert h using 2
      · funext i
        simp [Fin.init]
      · simp
    · intro h
      convert h using 2
      · funext i
        simp [Fin.init]
      · simp
  have h3 : ∀ S : Set Ordinal, OpClosed ops S ↔
      ∀ n (r : ι n) (xs : Fin (n + 1) → Ordinal), (∀ i, xs i ∈ S) → (ops n r xs).getD (xs 0) ∈ S := by
    intro S
    constructor
    · intro hS n r xs hxs
      cases h : ops n r xs with
      | none => simpa using hxs 0
      | some y => simpa using hS n r xs y hxs h
    · intro hS n r xs y hxs hy
      have h1 := hS n r xs hxs
      simpa [hy] using h1
  refine ⟨fun n r xs => (ops n r xs).getD (xs 0), hR, ?_, h3, ?_⟩
  · intro n r xs h
    rw [BoundedFormula.realize_ex] at h
    obtain ⟨y, hy⟩ := h
    have e : (Fin.snoc (Fin.elim0 : Fin 0 → Ordinal) y : Fin 1 → Ordinal) = fun _ => y := by
      funext i
      fin_cases i
      rfl
    rw [e, hR] at hy
    rw [hR]
    show ops n r xs = some ((ops n r xs).getD (xs 0))
    rw [hy]
    rfl
  · intro A
    have e : OpClosed ops = fun S : Set Ordinal =>
        ∀ n (r : ι n) (xs : Fin (n + 1) → Ordinal), (∀ i, xs i ∈ S) → (ops n r xs).getD (xs 0) ∈ S :=
      funext fun S => propext (h3 S)
    rw [e]
