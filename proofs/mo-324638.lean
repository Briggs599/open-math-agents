import OMAStatements.S_mo_324638
import Mathlib

/-! Own proof (D86). With `a* = -a`, `g(0) = 1`, `g'(0) = a`, the product rule gives
`(g s g*)'(0) = a s + s a* = a s - s a`, and `g* (g s g*) g = s` is constant by unitarity.
The curve `t ↦ exp (t a)` is a gauge curve for every `a`. For the factorization, `Φ := B ∘ fundamental`
works: `θ (v - fundamental (θ v)) = 0` kills `B` on the difference, and any `Φ'` with
`B = Φ' ∘ θ` satisfies `Φ' = Φ' ∘ θ ∘ fundamental = B ∘ fundamental`. -/

namespace OMA.D86_324638

open scoped Matrix.Norms.L2Operator
open NormedSpace OMA.S_mo_324638

lemma skew_star {n : ℕ} (a : FiberLie n) : star (a : FiberMatrix n) = -(a : FiberMatrix n) :=
  skewAdjoint.mem_iff.mp a.2

lemma orbit_deriv {n : ℕ} (a s : FiberLie n) (g : GaugeCurve a) :
    HasDerivAt (orbitValue g s) (fiberBracket a s) 0 := by
  have hg := g.velocity
  have hstar : HasDerivAt (fun t => star (g.matrix t)) (star (a : FiberMatrix n)) 0 :=
    hg.star
  have h := (hg.mul_const (s : FiberMatrix n)).mul hstar
  have e : (a : FiberMatrix n) * (s : FiberMatrix n) * star (g.matrix 0) +
      g.matrix 0 * (s : FiberMatrix n) * star (a : FiberMatrix n) = fiberBracket a s := by
    rw [g.atZero, star_one, mul_one, one_mul, skew_star, mul_neg, ← sub_eq_add_neg]
    rfl
  exact h.congr_deriv e

lemma quot_eq {n : ℕ} {a : FiberLie n} (g : GaugeCurve a) (s : FiberLie n) :
    quotientValue g s = fun _ => (s : FiberMatrix n) := by
  funext t
  have h1 : star (g.matrix t) * g.matrix t = 1 := Unitary.star_mul_self_of_mem (g.isUnitary t)
  have e : quotientValue g s t =
      (star (g.matrix t) * g.matrix t) * (s : FiberMatrix n) * (star (g.matrix t) * g.matrix t) := by
    unfold quotientValue orbitValue
    simp only [mul_assoc]
  rw [e, h1, one_mul, mul_one]

lemma quot_deriv {n : ℕ} (a s : FiberLie n) (g : GaugeCurve a) :
    HasDerivAt (quotientValue g s) 0 0 := by
  rw [quot_eq g s]
  exact hasDerivAt_const _ _

noncomputable def expCurve {n : ℕ} (a : FiberLie n) : GaugeCurve a where
  matrix t := exp (t • (a : FiberMatrix n))
  isUnitary t := by
    letI : NormedAlgebra ℚ (FiberMatrix n) := .restrictScalars ℚ ℂ (FiberMatrix n)
    exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t a.2)
  atZero := by
    show exp ((0 : ℝ) • (a : FiberMatrix n)) = 1
    rw [zero_smul, exp_zero]
  velocity := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (a : FiberMatrix n) 0
    refine h.congr_deriv ?_
    rw [zero_smul, exp_zero, one_mul]

end OMA.D86_324638

open scoped Matrix.Norms.L2Operator in
open OMA.S_mo_324638 OMA.D86_324638 in
theorem OMA.solution : type_of% @OMA.S_mo_324638.main := by
  intro n _
  refine ⟨fun a s g => ⟨orbit_deriv a s g, quot_deriv a s g⟩, ?_⟩
  intro T L _ _ _ _ C evaluate _ θ fundamental hθf B hB0 hBder
  refine ⟨B.comp fundamental, ⟨?_, ?_⟩, ?_⟩
  · refine LinearMap.ext fun v => ?_
    have h : θ (v - fundamental (θ v)) = 0 := by
      rw [map_sub, hθf, sub_self]
    have h2 := hB0 _ h
    rw [map_sub, sub_eq_zero] at h2
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    exact h2
  · intro ξ s
    rw [LinearMap.comp_apply, hBder ξ s (expCurve (evaluate ξ)),
      (orbit_deriv _ s (expCurve (evaluate ξ))).deriv,
      (quot_deriv _ s (expCurve (evaluate ξ))).deriv, sub_zero]
  · rintro Φ' ⟨hΦ', -⟩
    refine LinearMap.ext fun η => ?_
    rw [hΦ', LinearMap.comp_apply, LinearMap.comp_apply, hθf]
