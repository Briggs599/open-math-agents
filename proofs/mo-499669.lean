import OMAStatements.S_mo_499669
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace D266M499669
open CategoryTheory Abelian OMA.S_mo_499669

theorem pic (s : Set (Option ℂ)) (r : ℕ) (hr : coverEuler s = (r : ℤ) + 2) : PicardRank s r := by
  intro C _ J _ _ O units i exp z hS hsurj h1 h2 b hb0 hb4 hb3 heul
  -- connecting map H¹(units) → H²(ℤ)
  let δ := hS.extClass.postcomp (Zsheaf J) (show 1 + 1 = 2 from rfl)
  have δinj : Function.Injective δ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change x.comp hS.extClass (show 1 + 1 = 2 from rfl) = 0 at hx
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (Zsheaf J) hS x (show 1 + 1 = 2 from rfl) hx
    have h0 : x₂ = 0 := Subsingleton.elim _ _
    rw [← hx₂, h0, Ext.zero_comp]
  have δsurj : Function.Surjective δ := by
    intro y
    have hy : y.comp (Ext.mk₀ i) (add_zero 2) = 0 := Subsingleton.elim _ _
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (Zsheaf J) hS y hy (show 1 + 1 = 2 from rfl)
    exact ⟨x₃, hx₃⟩
  have hsub1 : Subsingleton (Sheaf.H (Zsheaf J) 1) := by
    constructor
    have hz : ∀ y : Sheaf.H (Zsheaf J) 1, y = 0 := by
      intro y
      have hy : y.comp (Ext.mk₀ i) (add_zero 1) = 0 := Subsingleton.elim _ _
      obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (Zsheaf J) hS y hy (show 0 + 1 = 1 from rfl)
      obtain ⟨x₂, hx₂⟩ := hsurj x₃
      rw [← hx₃, ← hx₂, Sheaf.H.map_apply]
      rw [Ext.comp_assoc_of_second_deg_zero]
      have hc := hS.comp_extClass
      simp only at hc
      rw [hc, Ext.comp_zero]
    intro a c
    rw [hz a, hz c]
  have hb1 : b 1 = 0 := by
    show ((Module.finrank ℤ (Sheaf.H (Zsheaf J) 1) : ℕ) : ℤ) = 0
    rw [Module.finrank_zero_of_subsingleton]
    rfl
  have hfr : Module.finrank ℤ (Sheaf.H units 1) = Module.finrank ℤ (Sheaf.H (Zsheaf J) 2) :=
    LinearEquiv.finrank_eq (AddEquiv.ofBijective δ ⟨δinj, δsurj⟩).toIntLinearEquiv
  have key : b 2 = (r : ℤ) := by
    rw [hb3, hb1, hb0, hb4, hr] at heul
    omega
  have key' : ((Module.finrank ℤ (Sheaf.H (Zsheaf J) 2) : ℕ) : ℤ) = (r : ℤ) := key
  rw [hfr]
  exact_mod_cast key'

end D266M499669

open OMA.S_mo_499669 in
theorem OMA.solution : type_of% @OMA.S_mo_499669.main := by
  have hsec : intersections secant = {some (0 : ℂ), some 1, some (-1)} := by
    ext p
    cases p with
    | none =>
      simp only [intersections, linePoint, secant, cubic, Set.mem_setOf_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false]
      norm_num
    | some t =>
      simp only [intersections, linePoint, secant, cubic, Set.mem_setOf_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Option.some.injEq]
      constructor
      · intro h
        have h' : t * ((t - 1) * (t + 1)) = 0 := by linear_combination -h
        rcases mul_eq_zero.1 h' with h0 | h0
        · left; exact h0
        · rcases mul_eq_zero.1 h0 with h1 | h1
          · right; left; linear_combination h1
          · right; right; linear_combination h1
      · rintro (rfl | rfl | rfl) <;> norm_num
  have hflex : intersections flex = {some (0 : ℂ)} := by
    ext p
    cases p with
    | none =>
      simp only [intersections, linePoint, flex, cubic, Set.mem_setOf_eq, Set.mem_singleton_iff,
        reduceCtorEq, iff_false]
      norm_num
    | some t =>
      simp only [intersections, linePoint, flex, cubic, Set.mem_setOf_eq, Set.mem_singleton_iff,
        Option.some.injEq]
      constructor
      · intro h
        have h' : t ^ 3 = 0 := by linear_combination -h
        exact pow_eq_zero_iff (by norm_num) |>.1 h'
      · rintro rfl; norm_num
  have hn3 : ({some (0 : ℂ), some 1, some (-1)} : Set (Option ℂ)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
    all_goals
      intro h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq] at h
      norm_num at h
  refine ⟨?_, hsec, hflex, ?_, ?_⟩
  · intro x y z h1 h2 h3 h4
    have h3' : y = 0 ∨ z = 0 := by
      have : (2 * y) * z = 0 := by linear_combination h3
      rcases mul_eq_zero.1 this with h | h
      · left; rcases mul_eq_zero.1 h with h' | h'
        · norm_num at h'
        · exact h'
      · right; exact h
    rcases h3' with hy | hz
    · subst hy
      have : x * z = 0 := by linear_combination h4 / 2
      rcases mul_eq_zero.1 this with hx | hz
      · subst hx
        have : z ^ 2 = 0 := by linear_combination h2
        exact ⟨rfl, rfl, pow_eq_zero_iff (by norm_num) |>.1 this⟩
      · subst hz
        have : x ^ 2 = 0 := by linear_combination -h2 / 3
        exact ⟨pow_eq_zero_iff (by norm_num) |>.1 this, rfl, rfl⟩
    · subst hz
      have hx2 : x ^ 2 = 0 := by linear_combination -h2 / 3
      have hx : x = 0 := pow_eq_zero_iff (by norm_num) |>.1 hx2
      subst hx
      have : y ^ 2 = 0 := by linear_combination h4
      exact ⟨rfl, pow_eq_zero_iff (by norm_num) |>.1 this, rfl⟩
  · apply D266M499669.pic
    rw [hsec]
    unfold coverEuler
    rw [hn3]
    norm_num
  · apply D266M499669.pic
    rw [hflex]
    unfold coverEuler
    rw [Set.ncard_singleton]
    norm_num
