import OMAStatements.S_mo_89101_c2
import Mathlib

/-!
Write `d_T = barMap T`, so `d_T (r ⊗ v) = r • T.p v`, and `(step T).p x = x - 1 ⊗ d_T x`.
If `T.p ∘ d_T = d_T`, then `d_T ∘ d_{step T} = 0` (check on `r ⊗ x`:
`d_T (r • (x - 1 ⊗ d_T x)) = r • (d_T x - T.p (d_T x)) = 0`), and then
`(step T).p ∘ d_{step T} = d_{step T}`. Stage `0` has `p = id`, so this holds at every stage,
giving `range ≤ ker`. Conversely, if `d_T z = 0` then `d_{step T} (1 ⊗ z) = z - 1 ⊗ 0 = z`
(the contracting homotopy `s = 1 ⊗ -`). Surjectivity at stage `0` is `1 ⊗ y ↦ y`, and
`A ⊗[K] V` is free over `A` because `V` is free over the field `K`.
-/

namespace MH5B

open scoped TensorProduct
open OMA.S_mo_89101_c2

variable {k R : Type} [Field k] [Ring R] [Algebra k R]

theorem d_tmul (T : Stage k R) (r : R) (v : T.V) :
    barMap T (r ⊗ₜ[k] v) = r • T.p v := by
  first
  | (simp only [barMap, TensorProduct.AlgebraTensorModule.lift_tmul,
      LinearMap.toSpanSingleton_apply, LinearMap.smul_apply])
  | rfl
  | (simp [barMap])

theorem step_p (T : Stage k R) (x : R ⊗[k] T.V) :
    ((step T).p x : R ⊗[k] T.V) = x - (1 : R) ⊗ₜ[k] barMap T x := by
  first
  | rfl
  | (simp [step, insertOne])

theorem comp_zero (T : Stage k R) (hT : ∀ z : R ⊗[k] T.V, T.p (barMap T z) = barMap T z)
    (z : R ⊗[k] (step T).V) : barMap T (barMap (step T) z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero =>
    first
    | (rw [map_zero, map_zero])
    | simp
  | tmul r x =>
    have h1 := d_tmul (step T) r x
    rw [step_p] at h1
    rw [h1]
    have h2 : barMap T (x - (1 : R) ⊗ₜ[k] barMap T x) = 0 := by
      first
      | (rw [map_sub, d_tmul, one_smul, hT, sub_self])
      | (erw [map_sub, d_tmul, one_smul, hT, sub_self])
      | (simp [map_sub, d_tmul, hT])
    have h3 : barMap T (r • (x - (1 : R) ⊗ₜ[k] barMap T x)) =
        r • barMap T (x - (1 : R) ⊗ₜ[k] barMap T x) :=
      map_smul (barMap T) r _
    rw [h2, smul_zero] at h3
    exact h3
  | add x y hx hy =>
    first
    | (rw [map_add, map_add, hx, hy, add_zero])
    | (erw [map_add, map_add, hx, hy, add_zero])
    | (simp [hx, hy])

theorem P_step (T : Stage k R) (hT : ∀ z : R ⊗[k] T.V, T.p (barMap T z) = barMap T z)
    (z : R ⊗[k] (step T).V) : (step T).p (barMap (step T) z) = barMap (step T) z := by
  have h := step_p T (barMap (step T) z)
  rw [comp_zero T hT z, TensorProduct.tmul_zero, sub_zero] at h
  exact h

theorem exact_step (T : Stage k R) (z : R ⊗[k] T.V) (hz : barMap T z = 0) :
    barMap (step T) ((1 : R) ⊗ₜ[k] z) = z := by
  have h := d_tmul (step T) 1 z
  rw [one_smul] at h
  have h2 := step_p T z
  rw [hz, TensorProduct.tmul_zero, sub_zero] at h2
  exact h.trans h2

theorem P_stage (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A] (J : Submodule A A) :
    ∀ n : ℕ, ∀ z : A ⊗[K] (stage K J n).V,
      (stage K J n).p (barMap (stage K J n) z) = barMap (stage K J n) z
  | 0 => fun _ => by
    first
    | rfl
    | (simp [stage])
  | n + 1 => fun z => P_step (stage K J n) (P_stage K J n) z

end MH5B

open scoped TensorProduct
open OMA.S_mo_89101_c2

theorem OMA.solution : type_of% @OMA.S_mo_89101_c2.main := by
  intro K A _ _ _ _ G _ _ _ J
  refine ⟨fun n => ?_, ?_, fun n => ?_⟩
  · first
    | infer_instance
    | exact Module.Free.of_basis
        (Algebra.TensorProduct.basis A (Module.Free.chooseBasis K (stage K J n).V))
  · intro y
    refine ⟨(1 : A) ⊗ₜ[K] y, ?_⟩
    have h := MH5B.d_tmul (stage K J 0) 1 y
    rw [one_smul] at h
    first
    | exact h.trans rfl
    | (rw [h]; rfl)
  · have hP := MH5B.P_stage K J n
    apply le_antisymm
    · intro x hx
      obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hx
      exact LinearMap.mem_ker.mpr (MH5B.comp_zero (stage K J n) hP z)
    · intro z hz
      exact LinearMap.mem_range.mpr ⟨(1 : A) ⊗ₜ[K] z,
        MH5B.exact_step (stage K J n) z (LinearMap.mem_ker.mp hz)⟩
