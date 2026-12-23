import Mathlib

/-!
# A bound for the logarithmic derivative of `L(s, λ^m)` on the line `Re s = 1`

MathOverflow 461719, The logarithmic derivative of a twisted L-function?
https://mathoverflow.net/q/461719

Question. Let `F` be a quadratic number field with class number `1`, and for an integer `m` let
`λ^m(n) = (n / |n|)^m` and `L(s, λ^m) = ∑_{(n) ≠ 0} λ^m(n) |n|^(-2s)`, the sum over the nonzero
principal ideals. Is there a bound such as `L'/L(1 + it, λ^m) ≪ log(t^2 + m^2)`?

Answer: yes. `main` proves it for every such field, with a constant `C` that depends only on `F`
and the embedding, uniformly in `m` and in all real `t`.

Why the field is imaginary quadratic.
* The post's own formula forces it. `|n|^(-2s)` is `N(n)^(-s)` and `λ^m(n)` must depend only on
  the ideal `(n)`, so `|n|` must not change when `n` is multiplied by a unit. For a real quadratic
  field there are units of infinite order and neither expression is defined. So `F` is a totally
  complex field of degree `2`, embedded in `ℂ` by `φ`.
* `λ^m` is a function on ideals exactly when `φ(u)^m = 1` for every unit `u`; this is the hypothesis
  `hm`. Then the value at an ideal `I` is computed from any generator of `I`; we use
  `Submodule.IsPrincipal.generator`.
* Class number `1` is the hypothesis `IsPrincipalIdealRing (𝓞 F)`; Mathlib's
  `NumberField.classNumber_eq_one_iff` shows the two are the same.

What `L(1 + it)` means. The series converges only for `Re s > 1`. `main` gives a function `L`,
holomorphic on `Re s > 1/2`, equal to the series for `Re s > 1`; such an `L` is unique. It also says
`L(1 + it) ≠ 0`, so the quotient is the logarithmic derivative.

Not treated: the case `m = 0` (the Dedekind zeta function, where the bound in this form fails near
`t = 0`), the remark about `ζ_F'/ζ_F ≪ log t / log log t`, which the post states as known, and
the request for a reference.

Known result: the standard zero-free-region argument for Hecke L-functions. No novelty is claimed.
-/

namespace OMA.S_mo_461719

open NumberField

/-- For every imaginary quadratic field `F` of class number `1` and every embedding `φ` into `ℂ`
there is `C` such that for every `m ≠ 0` for which `λ^m` is defined on ideals, `L(s, λ^m)` extends
holomorphically to `Re s > 1/2`, does not vanish at `1 + it`, and
`|L'(1 + it)/L(1 + it)| ≤ C log(t^2 + m^2)` for all real `t`. -/
theorem main : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    [IsPrincipalIdealRing (𝓞 F)], Module.finrank ℚ F = 2 → ∀ φ : F →+* ℂ, ∃ C : ℝ,
    ∀ m : ℤ, m ≠ 0 → (∀ u : (𝓞 F)ˣ, φ (algebraMap (𝓞 F) F u) ^ m = 1) →
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L {s | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
        (φ (algebraMap (𝓞 F) F (Submodule.IsPrincipal.generator (I : Ideal (𝓞 F)))) /
            (‖φ (algebraMap (𝓞 F) F (Submodule.IsPrincipal.generator (I : Ideal (𝓞 F))))‖ : ℂ)) ^ m *
          (‖φ (algebraMap (𝓞 F) F (Submodule.IsPrincipal.generator (I : Ideal (𝓞 F))))‖ : ℂ) ^
            (-2 * s)) (L s)) ∧
      ∀ t : ℝ, L (1 + t * Complex.I) ≠ 0 ∧
        ‖deriv L (1 + t * Complex.I) / L (1 + t * Complex.I)‖ ≤
          C * Real.log (t ^ 2 + (m : ℝ) ^ 2) := by
  sorry

end OMA.S_mo_461719
