import OMAStatements.S_mo_422310
import Mathlib

/-!
In `ℝⁿ` the geodesic between two points is the segment, so `GeodesicallyConvex` unfolds to the segment form of
`Convex ℝ`. Every other clause then reduces to a fact about convex sets and `convexHull ℝ`.
-/

namespace DEEP422310

open OMA.S_mo_422310

theorem gc_iff {n : ℕ} (S : Set (E n)) : GeodesicallyConvex S ↔ Convex ℝ S := by
  constructor
  · intro h
    exact convex_iff_segment_subset.2 (fun x hx y hy => h x hx y hy)
  · intro h x hx y hy
    exact h.segment_subset hx hy

theorem gc_hull {n : ℕ} (S : Set (E n)) : GeodesicallyConvex (geodesicHull S) := by
  intro x hx y hy z hz
  refine Set.mem_sInter.2 fun T hT => ?_
  exact hT.1 x (Set.mem_sInter.1 hx T hT) y (Set.mem_sInter.1 hy T hT) hz

theorem sub_hull {n : ℕ} (S : Set (E n)) : S ⊆ geodesicHull S :=
  fun _ hx => Set.mem_sInter.2 fun _ hT => hT.2 hx

theorem hull_min {n : ℕ} (S T : Set (E n)) (hT : GeodesicallyConvex T) (h : S ⊆ T) :
    geodesicHull S ⊆ T :=
  fun _ hx => Set.mem_sInter.1 hx T ⟨hT, h⟩

theorem hull_eq {n : ℕ} (S : Set (E n)) : geodesicHull S = convexHull ℝ S := by
  apply Set.Subset.antisymm
  · exact hull_min S _ ((gc_iff _).2 (convex_convexHull ℝ S)) (subset_convexHull ℝ S)
  · exact convexHull_min (sub_hull S) ((gc_iff _).1 (gc_hull S))

theorem hull_compact {n : ℕ} (S : Set (E n)) (hS : S.Finite) : IsCompact (convexHull ℝ S) := by
  first
    | exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) hS
    | exact Set.Finite.isCompact_convexHull (R := ℝ) hS
    | exact Set.Finite.isCompact_convexHull ℝ hS
    | exact Set.Finite.isCompact_convexHull hS ℝ
    | exact hS.isCompact.convexHull
    | exact hS.isCompact.convexHull ℝ
    | exact Metric.isCompact_of_isClosed_isBounded (Set.Finite.isClosed_convexHull ℝ hS)
        (isBounded_convexHull.2 hS.isBounded)
    | exact Metric.isCompact_of_isClosed_isBounded (Set.Finite.isClosed_convexHull (𝕜 := ℝ) hS)
        (isBounded_convexHull.2 hS.isBounded)
    | (refine Set.Finite.induction_on S hS ?_ ?_
       · rw [convexHull_empty]
         exact isCompact_empty
       · intro a s _ _ ih
         rcases s.eq_empty_or_nonempty with rfl | hs
         · rw [insert_empty_eq, convexHull_singleton]
           exact isCompact_singleton
         · have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ih
           have hc : Continuous fun q : ℝ × E n => (1 - q.1) • a + q.1 • q.2 := by fun_prop
           have h := hK.image hc
           have e : convexHull ℝ (insert a s) =
               (fun q : ℝ × E n => (1 - q.1) • a + q.1 • q.2) ''
                 (Set.Icc (0 : ℝ) 1 ×ˢ convexHull ℝ s) := by
             rw [convexHull_insert hs]
             ext z
             simp only [mem_convexJoin, Set.mem_singleton_iff, exists_eq_left, Set.mem_image,
               Set.mem_prod, Prod.exists]
             constructor
             · rintro ⟨y, hy, u, v, hu, hv, huv, rfl⟩
               exact ⟨v, y, ⟨⟨hv, by linarith⟩, hy⟩, by rw [show 1 - v = u by linarith]⟩
             · rintro ⟨t, y, ⟨⟨h0, h1⟩, hy⟩, rfl⟩
               exact ⟨y, hy, 1 - t, t, by linarith, h0, by ring, rfl⟩
           rw [e]
           exact h)

end DEEP422310

theorem OMA.solution : type_of% @OMA.S_mo_422310.main := by
  intro n
  refine ⟨DEEP422310.gc_iff, ?_, ?_, DEEP422310.hull_eq, ?_, ?_⟩
  · intro ι F hF x hx y hy z hz
    rw [Set.mem_iInter] at hx hy ⊢
    intro i
    exact hF i x (hx i) y (hy i) hz
  · intro S
    exact ⟨DEEP422310.gc_hull S, DEEP422310.sub_hull S, fun T hT h => DEEP422310.hull_min S T hT h⟩
  · intro x r
    exact (DEEP422310.gc_iff _).2 (convex_ball x r)
  · intro S hS
    rw [DEEP422310.hull_eq S]
    exact DEEP422310.hull_compact S hS
