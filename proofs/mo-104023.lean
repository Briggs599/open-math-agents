import OMAStatements.S_mo_104023

namespace OMA.S_mo_104023.P
open OMA.S_mo_104023

theorem fixd : inertiaDiff testPoint = testPoint := by
  funext i; cases i <;> rfl

theorem iter : ∀ m : Nat, iterateDiff m = testPoint
  | 0 => rfl
  | m + 1 => by show inertiaDiff (iterateDiff m) = testPoint; rw [iter m, fixd]

end OMA.S_mo_104023.P

open OMA.S_mo_104023 OMA.S_mo_104023.P in
theorem OMA.solution : type_of% @OMA.S_mo_104023.main := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, ?_, iter, ?_⟩
  · intro d h1 h2
    have e1 : c4 1 1 = -23 := by decide
    have e2 : discr 1 1 1 0 = -26 := by decide
    rw [e1] at h1; rw [e2] at h2
    have h3 : d ∣ (-23) * 9 - (-26) * 8 :=
      Int.dvd_sub (Int.dvd_trans h1 (Int.dvd_mul_right _ 9)) (Int.dvd_trans h2 (Int.dvd_mul_right _ 8))
    have e3 : (-23 : Int) * 9 - (-26) * 8 = 1 := by decide
    rw [e3] at h3
    exact h3
  · intro x; simp only [equation]; omega
  · intro i; cases i <;> rfl
  · rw [fixd, fixd]; decide
