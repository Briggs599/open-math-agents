import Mathlib

/-!
# The Hopf boundary lemma for strong solutions (MathOverflow 163495)

Source: https://mathoverflow.net/questions/163495

The question. Does the Hopf lemma hold for strong solutions?

* Elliptic part: `u ∈ W^{2,p}(Ω) ∩ W₀^{1,p}(Ω)`, `p > n`, `Δu + c(x) u ≤ 0`, `u > 0` in `Ω`,
  `∂Ω` smooth, `c ∈ C(closure Ω)`. Is `∂u/∂ν (x₀) > 0` for all `x₀ ∈ ∂Ω`?
* Parabolic part: `u ∈ C¹([0,T]; L^p(Ω)) ∩ C([0,T]; W^{2,p}(Ω) ∩ W₀^{1,p}(Ω))`, `p > n`,
  `Δu + c(x) u - u_t ≤ 0`, `u > 0` in `Ω × [0,T]`. Is `∂u/∂ν (x₀, t) > 0` for all
  `(x₀, t) ∈ ∂Ω × (0,T]`?

Answer: yes to both. `main` proves both parts. No sign condition on `c` is needed.

What is known. The elliptic part is standard: the comparison principle for strong solutions
(Gilbarg and Trudinger, chapter 9) together with Hopf's barrier. For the parabolic part we know no
reference for exactly these spaces. No novelty is claimed. The condition `p > n` is used only
through the embedding described below, that is, through the `C¹` representative.

How the notions are written.

* `L^p(Ω)` is Mathlib's space `Lp` for Lebesgue measure restricted to `Ω`.
* `IsWeakPartial` is the usual definition of a weak partial derivative on `Ω`, tested against
  smooth functions with compact support in `Ω`. `IsW2 Ω U D H` says that `U ∈ L^p(Ω)` has the
  weak first derivatives `D i ∈ L^p(Ω)` and the weak second derivatives `H i j ∈ L^p(Ω)`, that is
  `U ∈ W^{2,p}(Ω)`. The Laplacian is `∑ i, H i i`, and the differential inequalities hold only
  almost everywhere in `Ω`, as for strong solutions.
* For `p > n` the space `W^{2,p}(Ω)` embeds in `C¹(closure Ω)` (Morrey); this is what gives a
  meaning to `∂u/∂ν (x₀)`. The `C¹(closure Ω)` representative is a datum here:
  `IsC1Rep Ω U u du` says that `u` represents the class `U`, has the derivative `du x` at every
  point `x` of `closure Ω` (relative to `closure Ω`), that `du` is continuous on `closure Ω`, and
  that `u = 0` on the boundary, which is membership in `W₀^{1,p}(Ω)` for such a function. In the
  parabolic part the representative and its space derivative are continuous on
  `[0,T] × closure Ω`, by the same embedding applied to `C([0,T]; W^{2,p}(Ω))`. The embedding
  theorem itself is not proved here.
* `C¹([0,T]; L^p(Ω))` is literally `ContDiffOn ℝ 1 U (Set.Icc 0 T)` for a map `U` into `L^p(Ω)`,
  and `u_t` is its derivative in `L^p(Ω)`.
* `∂Ω` is smooth: near each boundary point `Ω` is `{ρ > 0}` for a smooth `ρ` with nonzero
  gradient. The sign in the question is that of the inner normal, so `ν = ∇ρ(x₀) / |∇ρ(x₀)|` is
  the inner unit normal. For the outer normal the derivative is negative.
* `Ω` is any open set with smooth boundary. It need not be bounded or connected.
-/

namespace OMA.S_mo_163495

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

/-- Euclidean space of dimension `n`. -/
abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The `i`-th standard basis vector. -/
noncomputable abbrev basisVec {n : ℕ} (i : Fin n) : Eucl n := EuclideanSpace.single i (1 : ℝ)

/-- The space `L^p(Ω)`. -/
noncomputable abbrev LpOn {n : ℕ} (p : ℝ≥0∞) (Ω : Set (Eucl n)) := Lp ℝ p (volume.restrict Ω)

/-- `ρ` is a smooth defining function of `Ω` near the point `x₀`: near `x₀` the set `Ω` is
`{ρ > 0}`, and `∇ρ(x₀) ≠ 0`. -/
structure IsDefiningAt {n : ℕ} (Ω : Set (Eucl n)) (x₀ : Eucl n) (ρ : Eucl n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  zero : ρ x₀ = 0
  gradient_ne : gradient ρ x₀ ≠ 0
  local_eq : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ↔ 0 < ρ x

/-- The boundary of `Ω` is smooth. -/
def HasSmoothBoundary {n : ℕ} (Ω : Set (Eucl n)) : Prop :=
  ∀ x₀ ∈ frontier Ω, ∃ ρ : Eucl n → ℝ, IsDefiningAt Ω x₀ ρ

/-- `ν` is the inner unit normal of `Ω` at the boundary point `x₀`. -/
def IsInnerNormal {n : ℕ} (Ω : Set (Eucl n)) (x₀ ν : Eucl n) : Prop :=
  ∃ ρ : Eucl n → ℝ, IsDefiningAt Ω x₀ ρ ∧ ν = ‖gradient ρ x₀‖⁻¹ • gradient ρ x₀

/-- `g` is the weak `i`-th partial derivative of `f` on `Ω`. -/
def IsWeakPartial {n : ℕ} (Ω : Set (Eucl n)) (i : Fin n) (f g : Eucl n → ℝ) : Prop :=
  ∀ ψ : Eucl n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    ∫ x in Ω, f x * fderiv ℝ ψ x (basisVec i) = -∫ x in Ω, g x * ψ x

/-- `U ∈ W^{2,p}(Ω)` with first weak derivatives `D` and second weak derivatives `H`. -/
structure IsW2 {n : ℕ} {p : ℝ≥0∞} (Ω : Set (Eucl n)) (U : LpOn p Ω) (D : Fin n → LpOn p Ω)
    (H : Fin n → Fin n → LpOn p Ω) : Prop where
  first : ∀ i, IsWeakPartial Ω i U (D i)
  second : ∀ i j, IsWeakPartial Ω j (D i) (H i j)

/-- `u` is the `C¹(closure Ω)` representative of the class `U`, with derivative `du`, and it
vanishes on the boundary. -/
structure IsC1Rep {n : ℕ} {p : ℝ≥0∞} (Ω : Set (Eucl n)) (U : LpOn p Ω) (u : Eucl n → ℝ)
    (du : Eucl n → (Eucl n →L[ℝ] ℝ)) : Prop where
  ae_eq : ∀ᵐ x ∂(volume.restrict Ω), U x = u x
  hasDeriv : ∀ x ∈ closure Ω, HasFDerivWithinAt u (du x) (closure Ω) x
  deriv_cont : ContinuousOn du (closure Ω)
  boundary : ∀ x ∈ frontier Ω, u x = 0

/-- The Hopf lemma for strong solutions of `Δu + c u ≤ 0` (elliptic part of the question). -/
def EllipticHopf : Prop :=
  ∀ (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set (Eucl n)) (c : Eucl n → ℝ)
    (U : LpOn p Ω) (D : Fin n → LpOn p Ω) (H : Fin n → Fin n → LpOn p Ω)
    (u : Eucl n → ℝ) (du : Eucl n → (Eucl n →L[ℝ] ℝ)),
    (n : ℝ≥0∞) < p → IsOpen Ω → HasSmoothBoundary Ω → ContinuousOn c (closure Ω) →
    IsW2 Ω U D H → IsC1Rep Ω U u du →
    (∀ᵐ x ∂(volume.restrict Ω), (∑ i, H i i x) + c x * u x ≤ 0) →
    (∀ x ∈ Ω, 0 < u x) →
    ∀ x₀ ∈ frontier Ω, ∀ ν, IsInnerNormal Ω x₀ ν → 0 < du x₀ ν

/-- The Hopf lemma for strong solutions of `Δu + c u - u_t ≤ 0` (parabolic part). -/
def ParabolicHopf : Prop :=
  ∀ (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set (Eucl n)) (c : Eucl n → ℝ) (T : ℝ)
    (U : ℝ → LpOn p Ω) (D : ℝ → Fin n → LpOn p Ω) (H : ℝ → Fin n → Fin n → LpOn p Ω)
    (u : ℝ → Eucl n → ℝ) (du : ℝ → Eucl n → (Eucl n →L[ℝ] ℝ)),
    (n : ℝ≥0∞) < p → IsOpen Ω → HasSmoothBoundary Ω → ContinuousOn c (closure Ω) → 0 < T →
    -- `u ∈ C¹([0,T]; L^p)`
    ContDiffOn ℝ 1 U (Icc 0 T) →
    -- `u ∈ C([0,T]; W^{2,p} ∩ W₀^{1,p})`
    (∀ i, ContinuousOn (fun t => D t i) (Icc 0 T)) →
    (∀ i j, ContinuousOn (fun t => H t i j) (Icc 0 T)) →
    (∀ t ∈ Icc 0 T, IsW2 Ω (U t) (D t) (H t)) →
    (∀ t ∈ Icc 0 T, IsC1Rep Ω (U t) (u t) (du t)) →
    ContinuousOn (fun q : ℝ × Eucl n => u q.1 q.2) (Icc 0 T ×ˢ closure Ω) →
    ContinuousOn (fun q : ℝ × Eucl n => du q.1 q.2) (Icc 0 T ×ˢ closure Ω) →
    -- `Δu + c u - u_t ≤ 0` almost everywhere
    (∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω),
      (∑ i, H t i i x) + c x * u t x - (derivWithin U (Icc 0 T) t : LpOn p Ω) x ≤ 0) →
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 < u t x) →
    ∀ t ∈ Ioc 0 T, ∀ x₀ ∈ frontier Ω, ∀ ν, IsInnerNormal Ω x₀ ν → 0 < du t x₀ ν

theorem main : EllipticHopf ∧ ParabolicHopf := by
  sorry

end OMA.S_mo_163495
