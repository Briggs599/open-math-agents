import OMAStatements.S_mo_425858
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_425858.main := by
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (fun m : ℕ =>
        ((2 * (m : ℤ) ^ 2 + 2 * m + 1, 2 * (m : ℤ) + 1, 2 * (m : ℤ) ^ 2 + 2 * m + 2) :
          ℤ × ℤ × ℤ)) := by
      intro a b h
      simp only [Prod.mk.injEq] at h
      have h2 := h.2.1
      omega
    refine Set.infinite_of_injective_forall_mem hinj ?_
    intro m
    simp only [Set.mem_setOf_eq]
    ring
  · rintro ⟨x, y, z, hx, hy, hxyz, h⟩
    have hz : x + y + 1 ≤ z := by omega
    have h0 : (0 : ℤ) ≤ x + y + 1 := by omega
    nlinarith [mul_le_mul hz hz h0 (le_trans h0 hz), mul_pos hx hy]
