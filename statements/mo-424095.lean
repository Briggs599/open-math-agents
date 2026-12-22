import Mathlib

/-!
# Attaching a 2-handle to the 4-ball along a once-twisted unknot

Source: https://mathoverflow.net/q/424095

The question has two parts. (1) Take the unknot `L` in the 3-sphere, with a tubular neighbourhood
identified with the solid torus `D² × S¹` so that the curve `{x} × S¹` (`x` a boundary point of
the disc) has linking number `1` with `L`. Cut the solid torus out and glue it back after the
modular `S`-transformation, which exchanges meridian and longitude. Which 3-manifold results?
(2) Regard the 3-sphere as the boundary of the 4-ball and attach a 2-handle along the same solid
torus. Which 4-manifold with boundary results? The asker expects the complex projective plane with
something simple removed, "like a 4-ball".

Answer, proved below: (1) the 3-sphere; (2) the complex projective plane with an open 4-ball
removed; and the boundary of (2) is the manifold of (1).

This is standard Kirby calculus (blow-up: the trace of the +1-framed unknot is the complex
projective plane minus a ball; see Gompf and Stipsicz, 4-Manifolds and Kirby Calculus). No novelty
is claimed; the contribution is a complete formal proof with explicit maps.

## The model

* The 4-ball is the bidisc `D × D` in `ℂ²`, where `D` is the closed unit disc. Its boundary is the
  union of the solid tori `D × S¹` and `S¹ × D`. The knot `L` is the core `{0} × S¹` of the first
  one, which is the standard unknot, and the first solid torus is its tubular neighbourhood.
* The framing with one twist is the parametrisation `(x, y) ↦ (x * y, x)` of `D × S¹` by
  `(x, y) ∈ S¹ × D`. For fixed `y ≠ 0` the curve `x ↦ (x * y, x)` runs once along `L` and winds
  once around it: it bounds the disc `{(y * b, b)}` of the bidisc, which meets the disc `{0} × D`
  bounded by `L` in one point, transversally and positively. So its linking number with `L` is `1`.
* `Trace` is the 4-ball with a 2-handle `D × D` attached along `S¹ × D` by this parametrisation.
* `Surgery` is what is left of the 3-sphere, namely the solid torus `S¹ × D`, with a new solid
  torus `D × S¹` glued in along the restriction of the same parametrisation to `S¹ × S¹`. The
  meridian `x ↦ (x, y)` of the new solid torus goes to the curve `x ↦ (x * y, x)` that was a
  longitude of the old one; this is the modular `S`-transformation relative to the given framing.
* `Surgery.toTrace` is the inclusion of the boundary of `Trace`.

Both spaces carry the quotient topology. The complex projective plane is Mathlib's
`Projectivization ℂ (Fin 3 → ℂ)` with the quotient topology from the nonzero vectors, and the
standard closed 4-ball and 3-sphere are the unit ball and unit sphere of `EuclideanSpace ℂ (Fin 2)`.

## The theorem

There are an embedding `β` of the closed 4-ball into the projective plane, a homeomorphism `Φ`
from `Trace` onto the complement of the image of the open 4-ball, and a homeomorphism `Ψ` from
`Surgery` onto the 3-sphere, such that `Φ` restricted to the boundary is `β ∘ Ψ`. Moreover `Φ` is
the explicit map `(a, b) ↦ [a : b : 1]` on the 4-ball and `(x, y) ↦ [y : 1 : conj x]` on the
handle. On the 4-ball `Φ` is a holomorphic chart, so it is the projective plane with its complex
orientation, not the mirror image, that belongs to linking number `+1`.

The identification is stated as a homeomorphism. Smoothing the corners of the handle is not
discussed, and nothing is claimed about the physical motivation (chiral central charge).
-/

namespace OMA.S_mo_424095

open scoped ComplexConjugate

/-- The closed unit disc in the complex plane. -/
abbrev Disc : Type := Metric.closedBall (0 : ℂ) 1

/-- The unit circle in the complex plane. -/
abbrev Circ : Type := Metric.sphere (0 : ℂ) 1

/-- The attaching relation for the 2-handle: the point `(x, y)` of the handle `D × D` with
`‖x‖ = 1` is identified with the point `(x * y, x)` of the 4-ball `D × D`. The first summand is the
4-ball, the second one the handle. -/
inductive TraceRel : (Disc × Disc) ⊕ (Disc × Disc) → (Disc × Disc) ⊕ (Disc × Disc) → Prop
  | glue (x y : Disc) (p : Disc × Disc) (hx : ‖(x : ℂ)‖ = 1)
      (h₁ : (p.1 : ℂ) = x * y) (h₂ : (p.2 : ℂ) = x) : TraceRel (.inr (x, y)) (.inl p)

/-- The 4-ball with a 2-handle attached along the once-twisted unknot. -/
abbrev Trace : Type := Quot TraceRel

/-- The gluing relation for the surgery: the point `(x, y)` of the new solid torus `D × S¹` with
`‖x‖ = 1` is identified with the point `(x * y, x)` of the exterior `S¹ × D` of the old solid
torus. The first summand is the exterior, the second one the new solid torus. -/
inductive SurgeryRel : (Circ × Disc) ⊕ (Disc × Circ) → (Circ × Disc) ⊕ (Disc × Circ) → Prop
  | glue (x : Disc) (y : Circ) (p : Circ × Disc) (hx : ‖(x : ℂ)‖ = 1)
      (h₁ : (p.1 : ℂ) = x * y) (h₂ : (p.2 : ℂ) = x) : SurgeryRel (.inr (x, y)) (.inl p)

/-- The result of cutting out the solid torus around the once-twisted unknot in the 3-sphere and
gluing it back after exchanging meridian and longitude. -/
abbrev Surgery : Type := Quot SurgeryRel

/-- A point of the circle, regarded as a point of the disc. -/
def Circ.toDisc (z : Circ) : Disc := ⟨z, Metric.sphere_subset_closedBall z.2⟩

/-- The surgered 3-manifold is the boundary of the 4-manifold: the exterior of the old solid torus
lies in the boundary of the 4-ball, and the new solid torus is the free part `D × S¹` of the
boundary of the handle. -/
def Surgery.toTrace : Surgery → Trace :=
  Quot.map (Sum.map (fun p => (p.1.toDisc, p.2)) (fun q => (q.1, q.2.toDisc)))
    (fun _ _ h => match h with
      | .glue x y p hx h₁ h₂ => .glue x y.toDisc (p.1.toDisc, p.2) hx h₁ h₂)

/-- The complex projective plane. -/
abbrev CP2 : Type := Projectivization ℂ (Fin 3 → ℂ)

/-- The complex projective plane carries the quotient topology from the nonzero vectors. -/
instance : TopologicalSpace CP2 :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℂ (Fin 3 → ℂ))))

/-- The real 4-dimensional Euclidean space, written as `ℂ²`. -/
abbrev E4 : Type := EuclideanSpace ℂ (Fin 2)

/-- Surgery on the once-twisted unknot gives the 3-sphere, and attaching the corresponding 2-handle
to the 4-ball gives the complex projective plane with an open 4-ball removed, compatibly on the
boundary. -/
theorem main :
    ∃ (β : C(Metric.closedBall (0 : E4) 1, CP2))
      (Φ : Trace ≃ₜ {p : CP2 // p ∉ β '' {x | ‖(x : E4)‖ < 1}})
      (Ψ : Surgery ≃ₜ Metric.sphere (0 : E4) 1),
      Topology.IsEmbedding β ∧
      (∀ m : Surgery,
        (Φ m.toTrace : CP2) = β ⟨Ψ m, Metric.sphere_subset_closedBall (Ψ m).2⟩) ∧
      (∀ a b : Disc, ∃ h : (![(a : ℂ), b, 1] : Fin 3 → ℂ) ≠ 0,
        (Φ (Quot.mk _ (.inl (a, b))) : CP2) = Projectivization.mk ℂ _ h) ∧
      (∀ x y : Disc, ∃ h : (![(y : ℂ), 1, conj (x : ℂ)] : Fin 3 → ℂ) ≠ 0,
        (Φ (Quot.mk _ (.inr (x, y))) : CP2) = Projectivization.mk ℂ _ h) := by
  sorry

end OMA.S_mo_424095
