import OMAStatements.S_mo_82224

open OMA.S_mo_82224

namespace OMA.D259M82224

variable {K : Type} [Field K]

def e1 (a : K) : {q : K × K // q.1 = a * q.2 ^ 2} ≃ K where
  toFun q := q.val.2
  invFun t := ⟨(a * t ^ 2, t), rfl⟩
  left_inv q := Subtype.ext (Prod.ext q.property.symm rfl)
  right_inv t := rfl

def e2 : {z : K // (1 : K) * z ^ 2 = 0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0, by simp⟩
  left_inv z := Subtype.ext (by
    have h := z.property
    simp at h
    exact h.symm)
  right_inv _ := rfl

def e3 (a : K) (ha : a = 0) : {z : K // a * z ^ 2 = 0} ≃ K where
  toFun z := z.val
  invFun t := ⟨t, by rw [ha, zero_mul]⟩
  left_inv z := rfl
  right_inv t := rfl

def e4 (a : K) (ha : a = 0) : {_pt : Unit // a = 0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨(), ha⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance empty1 : IsEmpty {_pt : Unit // (1 : K) = 0} :=
  ⟨fun x => one_ne_zero x.property⟩

end OMA.D259M82224

open OMA.D259M82224 in
theorem OMA.solution : type_of% @OMA.S_mo_82224.main := by
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine ⟨⟨hp0, fun x y z => ?_⟩, ?_, ?_, ?_⟩
  · constructor
    · intro h
      rw [← h, mul_left_comm]
    · intro h
      apply mul_left_cancel₀ hp0
      rw [mul_left_comm]
      exact h
  · rintro ⟨x, y, z, hne, _, hy, hx, hz⟩
    have hz0 : z = 0 := by
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd h (mul_ne_zero two_ne_zero hp0)
      · exact h
    rcases hne with h | h | h
    · exact h hx
    · exact h hy
    · exact h hz0
  · exact ⟨0, 0, 1, Or.inr (Or.inr one_ne_zero), by simp, rfl, rfl, by simp⟩
  · intro r hr K _ _ _ hK
    have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
    have hpos : 0 < p ^ r := pow_pos hp.pos r
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold points
      rw [Nat.card_sum, Nat.card_sum, Nat.card_congr (e1 (1 : K)), Nat.card_congr e2,
        Nat.card_of_isEmpty (α := {_pt : Unit // (1 : K) = 0}), Nat.card_unique (α := Unit), hK]
      simp only [poleSum, one_pow, one_mul]
      omega
    · unfold points
      rw [Nat.card_sum, Nat.card_sum, Nat.card_congr (e1 (p : K)),
        Nat.card_congr (e3 (p : K) hpK), Nat.card_congr (e4 (p : K) hpK), Nat.card_unique (α := Unit), hK]
      simp only [poleSum, one_pow]
      omega
    · simp only [poleSum, one_pow]
      omega
    · rw [hpK]
