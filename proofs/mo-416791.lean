import OMAStatements.S_mo_416791

open OMA.S_mo_416791

theorem OMA.solution : type_of% @OMA.S_mo_416791.main := by
  intro R A B Q C D _ _ _ _ _ _ _ _ _ _ _ _ _ i p δ j hi hip hpδ hδj hj he
  obtain ⟨e, he⟩ := he
  by_cases hp : p = 0
  · left
    refine ⟨hi, fun b => ?_⟩
    exact (hip b).mp (by rw [hp]; rfl)
  · right
    have hδ : δ = 0 := by
      obtain ⟨b, hb⟩ : ∃ b, p b ≠ 0 := by
        by_contra h
        push_neg at h
        exact hp (LinearMap.ext h)
      have hq0 : δ (p b) = 0 := (hpδ (p b)).mpr ⟨b, rfl⟩
      have ha : e (p b) ≠ 0 := fun h => hb (he (by rw [h, map_zero]))
      ext q
      have h1 : (e (p b)) • q = (e q) • (p b) := he (by
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm])
      have h2 : (e (p b)) • δ q = 0 := by
        rw [← map_smul, h1, map_smul, hq0, smul_zero]
      show δ q = 0
      exact (smul_eq_zero_iff_right ha).mp h2
    refine ⟨fun c c' h => ?_, hj⟩
    have hm : c - c' ∈ Set.range δ := (hδj _).mp (by rw [map_sub, h, sub_self])
    obtain ⟨q, hq⟩ := hm
    rw [hδ] at hq
    exact sub_eq_zero.mp hq.symm
