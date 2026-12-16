import OMAStatements.S_mo_48572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_48572.main := by
  intro H _ _ _ M τ hM hG
  exfalso
  obtain ⟨hfac, hdiff, hτ⟩ := hM
  obtain ⟨u, hu, hu1, -, hτu, -⟩ := hG M le_rfl hdiff ∅ 1 one_pos
  have hu' : (u : H →L[ℂ] H) ∈ M ∧ (u : H →L[ℂ] H) ∈ M.commutant := hu
  obtain ⟨z, hz⟩ := hfac u hu'.2
  have hz0 : z = 0 := by
    rw [hz, map_smul, hτ.normalized, smul_eq_mul, mul_one] at hτu
    exact hτu
  have hu0 : u = 0 := by rw [hz, hz0, zero_smul]
  have h01 : (1 : M.toStarSubalgebra) = 0 := by
    rw [← hu1, hu0, star_zero, zero_mul]
  have h1 := hτ.normalized
  rw [h01, map_zero] at h1
  exact zero_ne_one h1
