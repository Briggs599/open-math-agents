import OMAStatements.S_mo_290561
import Mathlib

/-!
# Proof of mo-290561

All statements are polynomial identities in the components, using `2 * inv2 = 1` and
`3 * inv3 = 1`; each component is closed by `ring` or `linear_combination` with an explicit
certificate (checked symbolically).
-/

namespace OMA.mo_290561_proof

open OMA.S_mo_290561

theorem cc_ext {R : Type} {a b : ChowClass R} (h0 : a.d0 = b.d0) (h1 : a.d1 = b.d1)
    (h2 : a.d2 = b.d2) (h3 : a.d3 = b.d3) : a = b := by
  cases a
  cases b
  simp only at h0 h1 h2 h3
  subst h0 h1 h2 h3
  rfl

theorem bc_ext {R : Type} {a b : BundleChern R} (h0 : a.rk = b.rk) (h1 : a.c1 = b.c1)
    (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a
  cases b
  simp only at h0 h1 h2 h3
  subst h0 h1 h2 h3
  rfl

end OMA.mo_290561_proof

open OMA.S_mo_290561 OMA.mo_290561_proof in
theorem OMA.solution : type_of% @OMA.S_mo_290561.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ C E F
    apply cc_ext
    · simp only [chernChar, whitneySum, chowAdd]
    · simp only [chernChar, whitneySum, chowAdd]
    · simp only [chernChar, whitneySum, chowAdd]
      all_goals ring
    · simp only [chernChar, whitneySum, chowAdd]
      all_goals ring
  · intro R _ C E
    have h2 := C.two_mul_inv2
    have h3 := C.three_mul_inv3
    apply bc_ext
    · rfl
    · rfl
    · simp only [chernFromChar, chernChar]
      linear_combination E.c2 * h2
    · simp only [chernFromChar, chernChar]
      linear_combination (C.inv2 * E.c1 ^ 3 - 2 * C.inv2 * E.c1 * E.c2 + 2 * C.inv2 * E.c3) * h3
        + E.c3 * h2
  · intro R _ C a
    have h2 := C.two_mul_inv2
    have h3 := C.three_mul_inv3
    apply cc_ext
    · rfl
    · rfl
    · simp only [chernFromChar, chernChar]
      linear_combination (a.d2 - C.inv2 * a.d1 ^ 2) * h2
    · simp only [chernFromChar, chernChar]
      linear_combination (C.inv2 ^ 2 * C.inv3 * a.d1 ^ 3 + 2 * C.inv2 * a.d3) * h3
        + (a.d3 - C.inv2 * C.inv3 * a.d1 ^ 3) * h2
  · intro R _ C d₁ d₂
    have h2 := C.two_mul_inv2
    have h3 := C.three_mul_inv3
    apply cc_ext
    · simp only [chernChar, lineBundle, chowMul]
      all_goals ring
    · simp only [chernChar, lineBundle, chowMul]
      all_goals ring
    · simp only [chernChar, lineBundle, chowMul]
      linear_combination (d₁ * d₂) * h2
    · simp only [chernChar, lineBundle, chowMul]
      linear_combination (C.inv2 * d₁ * d₂ * (d₁ + d₂)) * h3
  · intro R _ C E
    have h2 := C.two_mul_inv2
    have h3 := C.three_mul_inv3
    refine ⟨fun h0 => ⟨h0, rfl⟩, fun h0 hc1 => ⟨h0, hc1, ?_⟩, fun h0 hc1 hc2 => ⟨h0, hc1, ?_, ?_⟩⟩
    · show C.inv2 * (E.c1 * E.c1 - 2 * E.c2) = -E.c2
      linear_combination (C.inv2 * E.c1) * hc1 - E.c2 * h2
    · show C.inv2 * (E.c1 * E.c1 - 2 * E.c2) = 0
      linear_combination (C.inv2 * E.c1) * hc1 - (2 * C.inv2) * hc2
    · show 2 * (C.inv2 * C.inv3 * (E.c1 * E.c1 * E.c1 - 3 * E.c1 * E.c2 + 3 * E.c3)) = E.c3
      linear_combination (2 * C.inv2 * C.inv3 * E.c1 ^ 2 - 6 * C.inv2 * C.inv3 * E.c2) * hc1
        + (2 * C.inv2 * E.c3) * h3 + E.c3 * h2
