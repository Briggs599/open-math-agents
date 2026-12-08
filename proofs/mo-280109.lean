import OMAStatements.S_mo_280109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280109.main := by
  intro R _ _ _ t ht
  have h1 : ∀ a b : R, a * b = t → (IsUnit a ↔ ¬ IsUnit b) := by
    intro a b hab
    constructor
    · intro ha hb
      exact ht.not_isUnit (hab ▸ ha.mul hb)
    · intro hb
      rcases ht.isUnit_or_isUnit hab.symm with h | h
      · exact h
      · exact absurd h hb
  refine ⟨h1, ?_, ?_⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha hb
    exact ha ((h1 a b hab).2 hb)
  · intro S _ _ _ _ s hs
    refine ⟨by rw [← hs, pow_two], ?_⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hu2 : IsUnit (algebraMap R S t) := hs ▸ hu.pow 2
    exact ht.not_isUnit (isUnit_of_map_unit (algebraMap R S) t hu2)
