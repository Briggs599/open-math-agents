import OMAStatements.S_mo_323327
import Mathlib

/-! Own proof of mo-323327 (lane D201). The commutant of the diagonal action is the diagonal
algebra; both gradings are superfactors; and if `P` implemented the transposition inside any
ambient algebra whose `R`-commutant is `L(ℂ × ℂ)`, then `P = L b` with `b * (1, 0) = (0, 1) * b`,
forcing `b = 0` and `P * P = 0 ≠ 1`. -/

namespace OMA.S_mo_323327.Proof

open OMA.S_mo_323327

theorem part1 (T : Diag →ₗ[ℂ] Diag) :
    (∀ a v, T (act a v) = act a (T v)) ↔ ∃ b, ∀ v, T v = act b v := by
  constructor
  · intro h
    refine ⟨T 1, fun v => ?_⟩
    have e := h v 1
    simp only [act, mul_one] at e
    rw [e, mul_comm]
    rfl
  · rintro ⟨b, hb⟩ a v
    simp only [hb, act]
    ring

theorem part2 : Superfactor (id : ℂ → ℂ) := by
  intro z
  constructor
  · intro _
    exact ⟨z, by simp⟩
  · intro _ a
    simp only [id]
    constructor <;> ring

theorem part3 : Superfactor (Prod.swap : Diag → Diag) := by
  intro z
  obtain ⟨z1, z2⟩ := z
  constructor
  · intro h
    have h1 := (h (1, 0)).2
    simp only [Prod.swap_prod_mk, Prod.mk_sub_mk, Prod.mk_mul_mk, mul_one, mul_zero, zero_mul,
      one_mul, Prod.mk.injEq] at h1
    refine ⟨z1, ?_⟩
    rw [Prod.algebraMap_apply]
    refine Prod.ext rfl ?_
    show z2 = z1
    linear_combination -h1.1
  · rintro ⟨c, hc⟩ a
    rw [Prod.algebraMap_apply] at hc
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨a1, a2⟩ := a
    constructor
    · ext <;> simp <;> ring
    · ext <;> simp

theorem part4 (D : Type) [Ring D] [Algebra ℂ D] (L : Diag →ₐ[ℂ] D) (R : ℂ →ₐ[ℂ] D)
    (hL : Function.Injective L) (hcomm : ∀ t : D, (∀ c, t * R c = R c * t) → ∃ b, L b = t) :
    ¬ ∃ P : D, P * P = 1 ∧ ∀ a, P * L a = L a.swap * P := by
  rintro ⟨P, hP1, hP2⟩
  obtain ⟨b, hb⟩ := hcomm P (fun c => by
    have e : R c = algebraMap ℂ D c := by simpa using R.commutes c
    rw [e]
    exact (Algebra.commutes c P).symm)
  have hb0 : b = 0 := by
    have h := hP2 (1, 0)
    rw [← hb, ← map_mul, ← map_mul] at h
    have h' := hL h
    obtain ⟨b1, b2⟩ := b
    simp only [Prod.swap_prod_mk, Prod.mk_mul_mk, mul_one, mul_zero, zero_mul, one_mul,
      Prod.mk.injEq] at h'
    rw [h'.1, ← h'.2]
    rfl
  have h10 : (1 : D) = 0 := by
    rw [← hP1, ← hb, hb0, map_zero, mul_zero]
  have hLL : L 1 = L 0 := by
    rw [map_one, map_zero, h10]
  exact one_ne_zero (hL hLL)

end OMA.S_mo_323327.Proof

open OMA.S_mo_323327.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_323327.main := by
  refine ⟨fun T => part1 T, part2, part3, ?_⟩
  intro D _ _ L R hL hcomm
  exact part4 D L R hL hcomm
