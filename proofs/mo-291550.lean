import OMAStatements.S_mo_291550
import Mathlib

open OMA.S_mo_291550

theorem OMA.solution : type_of% @OMA.S_mo_291550.main := by
  intro n
  have h10 : (1 : Fin (n+2)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  let mm : V n → V n → V n := fun x y => fun i => if i = 0 then x 0 * y 1 else 0
  have hmm : ∀ x y i, mm x y i = if i = 0 then x 0 * y 1 else 0 := fun _ _ _ => rfl
  refine ⟨mm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; funext i; by_cases h : i = 0 <;> simp [hmm, h, add_mul]
  · intro a x y; funext i; by_cases h : i = 0 <;> simp [hmm, h, mul_assoc]
  · intro x y z; funext i; by_cases h : i = 0 <;> simp [hmm, h, mul_add]
  · intro a x y; funext i; by_cases h : i = 0 <;> simp [hmm, h] <;> ring
  · refine ⟨mm (fun _ => 1) (fun _ => 1), fun _ => 1, ?_⟩
    apply dist_pos.mpr
    intro h
    have := congrFun h 0
    simp [hmm, h10] at this
  · refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, ?_⟩
    apply dist_pos.mpr
    intro h
    have := congrFun h 0
    simp [hmm, h10] at this
  · intro W lex
    refine ⟨fun p => Parse.rec (motive := fun _ => V n) lex (fun _ _ a b => mm a b) p,
      ⟨fun w => rfl, fun l r => rfl⟩, ?_⟩
    rintro g ⟨hw, hj⟩
    funext p
    induction p with
    | word w => exact hw w
    | join l r ihl ihr => rw [hj, ihl, ihr]
