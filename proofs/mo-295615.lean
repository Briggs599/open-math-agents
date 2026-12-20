import OMAStatements.S_mo_295615
/-! Own proof of mo-295615 (lane D228). -/
namespace OMA.S_mo_295615
namespace P228

theorem cube_root (k : Type) [Field k] [CharP k 3] (x : k) : x ^ 3 = 1 ↔ x = 1 := by
  constructor
  · intro h
    have h3 : (3 : k) = 0 := by
      have := (CharP.cast_eq_zero_iff k 3 3).2 (dvd_refl 3)
      simpa using this
    have key : (x - 1) ^ 3 = 0 := by
      have e : (x - 1) ^ 3 = x ^ 3 - 1 - 3 * (x ^ 2 - x) := by grind
      rw [e, h, h3]
      simp
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp key)
  · rintro rfl
    exact one_pow 3

theorem mainP :
    discriminant % 9 = 3 ∧ c4 % 3 ≠ 0 ∧
    psiScaled (-1) = 0 ∧ 3 * discYScaled (-1) = -3 * 80^2 ∧
    (∀ (k : Type) [Field k] [CharP k 3] (x : k), x^3 = 1 ↔ x = 1) ∧
    (∀ a b generic special : Nat, a+1=2 → b=1 →
      generic=3^2 → special=3 → generic ≠ special ∧ b ≠ 3^a) := by
  refine ⟨?_, ?_, ?_, ?_, fun k _ _ x => cube_root k x, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · intro a b generic special ha hb hg hs
    obtain rfl : a = 1 := by omega
    subst hb hg hs
    decide

end P228
end OMA.S_mo_295615

theorem OMA.solution : type_of% @OMA.S_mo_295615.main := OMA.S_mo_295615.P228.mainP
