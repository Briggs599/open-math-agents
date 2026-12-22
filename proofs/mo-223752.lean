import OMAStatements.S_mo_223752
namespace OMA.S_mo_223752
namespace D234

theorem te_id (a b c d p q r s : Int) :
    tameExp a b c d p q r s = (b * c - a * d) * (p * s - q * r) := by
  unfold tameExp
  grind

theorem nd_one (m : Nat) (hm : 2 ≤ m) : ¬ (Int.ofNat m ∣ -1) := by
  intro h
  have h1 : Int.ofNat m ∣ 1 := (Int.dvd_neg).mp h
  have := Int.le_of_dvd (by decide) h1
  have : (m : Int) ≤ 1 := this
  omega

theorem part1 : Part1TameSymbolAndBlowup := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d p q r s h
    rw [te_id, h, Int.mul_one]
  · intro m c d h
    apply h
    rw [te_id]
    exact ⟨0, by grind⟩
  · intro m a b h
    apply h
    rw [te_id]
    exact ⟨0, by grind⟩
  · intro m p q r s hm h hd
    rw [te_id, h] at hd
    exact nd_one m hm (by simpa using hd)
  · intro m a b c d p q r s h hd h2
    apply h2
    rw [te_id, h, Int.mul_one]
    have : b * c - a * d = -(a * d - b * c) := by omega
    rw [this]
    exact (Int.dvd_neg).mpr hd

theorem part2 : Part2CremonaRamificationChange := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hd
    obtain ⟨x, y, z, l, c⟩ := h
    simp only [RatFun5.deg] at hd
    refine ⟨?_, ?_⟩
    · simp only [RatFun5.deg, cremonaPullbackFun]
      omega
    · simp only [cremonaPullbackFun, RatFun5.mk.injEq]
      exact ⟨by omega, by omega, by omega, trivial, trivial⟩
  · decide
  · intro D
    cases D <;> rfl
  · decide
  · decide
  · intro D
    cases D <;> decide
  · intro D
    cases D <;> decide
  · exact ⟨rfl, by decide⟩

end D234
end OMA.S_mo_223752

theorem OMA.solution : type_of% @OMA.S_mo_223752.main :=
  ⟨OMA.S_mo_223752.D234.part1, OMA.S_mo_223752.D234.part2⟩
