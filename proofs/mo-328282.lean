import OMAStatements.S_mo_328282

namespace P328282

open OMA.S_mo_328282

theorem main' : type_of% @OMA.S_mo_328282.main := by
  intro E _ _ _ _ _ K hK m X hX δ C hδ hC h p
  induction p with
  | zero =>
    intro s u
    simp
  | succ p ih =>
    intro s u
    rw [Function.iterate_succ_apply]
    have e : s + ((p + 1 : ℕ) : ℝ) * δ = (s + (p : ℝ) * δ) + δ := by push_cast; ring
    calc C ^ (p + 1) * sobolevNorm (s + ((p + 1 : ℕ) : ℝ) * δ) u.1
        = C ^ p * (C * sobolevNorm ((s + (p : ℝ) * δ) + δ) u.1) := by rw [e, pow_succ]; ring
      _ ≤ C ^ p * sobolevNorm (s + (p : ℝ) * δ) (sumSquares hK X hX u).1 :=
          mul_le_mul_of_nonneg_left (h _ _) (pow_nonneg hC.le p)
      _ ≤ _ := ih (s) (sumSquares hK X hX u)

end P328282

theorem OMA.solution : type_of% @OMA.S_mo_328282.main := P328282.main'
