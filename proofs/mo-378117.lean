import OMAStatements.S_mo_378117
import Mathlib

namespace OMA.mo_378117_proof

open LinearMap.BilinForm

theorem main_proof {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (hω : ∀ x, ω x x = 0) (hnd : ω.Nondegenerate)
    (n : ℕ) (hV : Module.finrank ℝ V = 2 * n) (L : Submodule ℝ V) :
    (ω.orthogonal L = L ↔
        (∀ x ∈ L, ∀ y ∈ L, ω x y = 0) ∧ Module.finrank ℝ L = n) ∧
      (∀ (dH : V →ₗ[ℝ] ℝ) (X : V), (∀ v, ω X v = dH v) →
        (X ∈ L ↔ ∀ v ∈ ω.orthogonal L, dH v = 0) ∧
        (ω.orthogonal L = L → (X ∈ L ↔ ∀ v ∈ L, dH v = 0))) ∧
      (∀ e : V ≃ₗ[ℝ] V, (∀ x y, ω (e x) (e y) = ω x y) →
        ω.orthogonal (L.map e.toLinearMap) = (ω.orthogonal L).map e.toLinearMap) := by
  have hAlt : ω.IsAlt := hω
  have hR : ω.IsRefl := hAlt.isRefl
  have hfo : ∀ W : Submodule ℝ V, Module.finrank ℝ (ω.orthogonal W) =
      Module.finrank ℝ V - Module.finrank ℝ W := fun W => finrank_orthogonal hnd W
  have hle : Module.finrank ℝ L ≤ Module.finrank ℝ V := Submodule.finrank_le L
  have part2 : ∀ (dH : V →ₗ[ℝ] ℝ) (X : V), (∀ v, ω X v = dH v) →
      (X ∈ L ↔ ∀ v ∈ ω.orthogonal L, dH v = 0) := by
    intro dH X hX
    conv_lhs => rw [← orthogonal_orthogonal hnd hR L]
    rw [mem_orthogonal_iff]
    constructor
    · intro h v hv
      rw [← hX]
      exact (hR.eq_iff).1 (h v hv)
    · intro h v hv
      have := h v hv
      rw [← hX] at this
      exact (hR.eq_iff).1 this
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro x hx y hy
        have hy' : y ∈ ω.orthogonal L := by rw [h]; exact hy
        exact (mem_orthogonal_iff.1 hy') x hx
      · have := hfo L
        rw [h, hV] at this
        rw [hV] at hle
        omega
    · rintro ⟨hiso, hdim⟩
      have hsub : L ≤ ω.orthogonal L := fun y hy x hx => hiso x hx y hy
      have hd : Module.finrank ℝ (ω.orthogonal L) ≤ Module.finrank ℝ L := by
        rw [hfo L, hV, hdim]; omega
      exact (Submodule.eq_of_le_of_finrank_le hsub hd).symm
  · intro dH X hX
    refine ⟨part2 dH X hX, ?_⟩
    intro hL
    have := part2 dH X hX
    rw [hL] at this
    exact this
  · intro e he
    ext y
    rw [mem_orthogonal_iff]
    constructor
    · intro h
      refine ⟨e.symm y, ?_, by simp⟩
      show e.symm y ∈ ω.orthogonal L
      rw [mem_orthogonal_iff]
      intro l hl
      have := h (e l) ⟨l, hl, rfl⟩
      rw [← he l (e.symm y)]
      simpa using this
    · rintro ⟨z, hz, rfl⟩ m ⟨l, hl, rfl⟩
      have hz' : z ∈ ω.orthogonal L := hz
      rw [mem_orthogonal_iff] at hz'
      exact (he l z).trans (hz' l hl)

end OMA.mo_378117_proof

theorem OMA.solution : type_of% @OMA.S_mo_378117.main :=
  fun ω hω hnd n hV L => OMA.mo_378117_proof.main_proof ω hω hnd n hV L
