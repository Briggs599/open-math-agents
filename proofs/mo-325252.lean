import OMAStatements.S_mo_325252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325252.main) := by
  intro h
  let sw : (ℤ × ℤ) →+ (ℤ × ℤ) := AddMonoidHom.mk' (fun p => (p.2, p.1)) (fun _ _ => rfl)
  let α : ℤˣ → (ℤ × ℤ) →+ (ℤ × ℤ) := fun u => if u = 1 then AddMonoidHom.id _ else sw
  have hneg : (-1 : ℤˣ) ≠ 1 := by decide
  have hα : ∀ u a, α u a = if u = 1 then a else (a.2, a.1) := by
    intro u a
    by_cases hu : u = 1
    · simp only [α, hu, if_true, AddMonoidHom.id_apply]
    · simp only [α, hu, if_false]
      rfl
  have hα1 : ∀ a, α 1 a = a := fun a => by rw [hα]; simp
  have hαmul : ∀ g h a, α (g * h) a = α g (α h a) := by
    intro g h a
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
      simp [hα, hneg]
  obtain ⟨P, hP1, hP2⟩ := h ℤˣ (ℤ × ℤ) α hα1 hαmul
  have e1 : P (0, 1) = P (1, 0) := by
    have := hP1 (-1) (1, 0)
    rw [hα, if_neg hneg] at this
    exact this
  have e2 : P (1, 1) = (1, 1) := by
    apply hP2
    intro g
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact hα1 _
    · rw [hα, if_neg hneg]
  have e3 : P (1, 1) = P (1, 0) + P (0, 1) := by
    rw [← map_add]
    rfl
  rw [e1, e2] at e3
  have e4 := congrArg Prod.fst e3
  simp only [Prod.fst_add] at e4
  omega
