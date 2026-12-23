import Mathlib

/-!
# Divergence-free vector fields that are not smooth: are they curls?

Source: https://mathoverflow.net/q/245089

Labels: KNOWN, READING. Q2 (soft) NOT TREATED: the second question of the source, which asks for a
cohomology theory of non-smooth fields, is not answered here.

On a contractible region of `ℝ³` a smooth field `f` with `∇ · f = 0` is a curl. The source recalls
that for fields `f` in `L¹` there is still a solution `g` of `f = ∇ × g`, and asks: is there any
non-smooth vector field on a simply connected domain such that `∇ · f = 0` but `f = ∇ × g` does not
have a solution?

Two facts are proved. They answer the question in the two usual senses of the equations, on domains
where topology is not an obstruction.

* **Classical sense: yes, already on all of `ℝ³`.** There is a continuous `f` such that the partial
  derivatives in `∇ · f` exist and add up to zero at every point, but no continuously differentiable
  `g` satisfies `∇ × g = f`. So for fields that are only continuous the statement for smooth fields
  fails, and it is the lack of smoothness that makes it fail.
* **Weak sense: no.** If `Ω` is open and convex (for example a ball or all of `ℝ³`) and `f` is
  locally integrable on `Ω` with weak divergence zero, then there is a `g`, locally integrable on
  `Ω`, whose weak curl is `f`. In particular the field of the first part is the weak curl of a
  locally integrable field.

## Conventions

* Vector fields are functions `(Fin 3 → ℝ) → (Fin 3 → ℝ)`. The values of a field outside `Ω` play
  no role in the weak statements.
* Test functions on `Ω` are smooth and have compact support contained in `Ω`.
* `f` has weak divergence zero on `Ω` if `f` is locally integrable on `Ω` and `∫ f · ∇φ = 0` for all
  scalar test functions `φ`. The weak curl of `g` is `f` if `∫ g · (∇ × φ) = ∫ f · φ` for all vector
  valued test functions `φ`.

Not treated here: weak solutions on contractible domains that are not convex; the exponent `3 / 2`
and the uniqueness in the result quoted in the source; and the second question of the source, which
asks for a cohomology theory of non-smooth fields. The source says both contractible and simply
connected. On a simply connected domain that is not contractible, such as `ℝ³` without the origin,
even the smooth field `x / |x| ^ 3` has divergence zero and is not a curl. That is an effect of
topology and is not part of the theorem.

## References

The first fact is known: D. Preiss (1997) and C. T. McMullen (1998) showed that a continuous
function on the plane need not be the divergence of a Lipschitz vector field. Behind it lies the
failure of an `L¹` estimate for second derivatives, due to D. Ornstein (1962). The proof here also
excludes locally Lipschitz `g`, but that is not part of the theorem; nor does it exclude a `g` that
is differentiable everywhere with unbounded derivatives. The second fact is the Poincaré lemma for
currents in degree two, for locally integrable coefficients. No novelty is claimed.
-/

namespace OMA.S_mo_245089

open MeasureTheory

/-- The partial derivative of `u` in the direction of the coordinate `i`. -/
noncomputable def pd (i : Fin 3) (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  lineDeriv ℝ u x (Pi.single i 1)

/-- The curl of a vector field, computed pointwise. -/
noncomputable def curl (g : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![pd 1 (fun y => g y 2) x - pd 2 (fun y => g y 1) x,
    pd 2 (fun y => g y 0) x - pd 0 (fun y => g y 2) x,
    pd 0 (fun y => g y 1) x - pd 1 (fun y => g y 0) x]

/-- The partial derivatives in the divergence of `f` exist and add up to zero at every point. -/
def DivZero (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∀ x, (∀ i, LineDifferentiableAt ℝ (fun y => f y i) x (Pi.single i 1)) ∧
    ∑ i, pd i (fun y => f y i) x = 0

/-- `φ` is a test function on `Ω`: smooth, with compact support contained in `Ω`. -/
def IsTest {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set (Fin 3 → ℝ))
    (φ : (Fin 3 → ℝ) → F) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n φ) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `f` is locally integrable on `Ω` and its weak divergence is zero there. -/
def WeakDivZero (Ω : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  LocallyIntegrableOn f Ω ∧
    ∀ φ : (Fin 3 → ℝ) → ℝ, IsTest Ω φ → ∫ x, ∑ i, f x i * pd i φ x = 0

/-- `g` is locally integrable on `Ω` and its weak curl there is `f`. -/
def WeakCurl (Ω : Set (Fin 3 → ℝ)) (g f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  LocallyIntegrableOn g Ω ∧
    ∀ φ : (Fin 3 → ℝ) → (Fin 3 → ℝ), IsTest Ω φ →
      ∫ x, ∑ i, g x i * curl φ x i = ∫ x, ∑ i, f x i * φ x i

/-- A continuous field with divergence zero on `ℝ³` need not be the curl of a continuously
differentiable field, but in the weak sense every locally integrable field with divergence zero on
an open convex set is a curl. -/
theorem main :
    (∃ f : (Fin 3 → ℝ) → (Fin 3 → ℝ), Continuous f ∧ DivZero f ∧ WeakDivZero Set.univ f ∧
      ¬ ∃ g : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ 1 g ∧ ∀ x, curl g x = f x) ∧
    (∀ Ω : Set (Fin 3 → ℝ), IsOpen Ω → Convex ℝ Ω →
      ∀ f, WeakDivZero Ω f → ∃ g, WeakCurl Ω g f) := by
  sorry

end OMA.S_mo_245089
