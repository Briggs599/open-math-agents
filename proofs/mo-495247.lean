import OMAStatements.S_mo_495247

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
open OMA.S_mo_495247 in
theorem OMA.solution : type_of% @OMA.S_mo_495247.main := by
  intro n hn H _ _ _ _ θ _ ⟨V, hrow, hcomm⟩
  have key : ∀ (i : Fin n) (z : H),
      (ContinuousLinearMap.adjoint (V i).toContinuousLinearMap) (V i z) = z := by
    intro i z
    apply ext_inner_right ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hy := hcomm i0 i1 x
  have hny : ‖V i0 (V i1 x)‖ = ‖x‖ := by simp
  have h0 : ‖(ContinuousLinearMap.adjoint (V i0).toContinuousLinearMap) (V i0 (V i1 x))‖
      = ‖x‖ := by rw [key]; simp
  have h1 : ‖(ContinuousLinearMap.adjoint (V i1).toContinuousLinearMap) (V i0 (V i1 x))‖
      = ‖x‖ := by
    rw [hy, map_smul, key, norm_smul]
    simp [Complex.norm_exp]
  have hsum := hrow (V i0 (V i1 x))
  have hsub : ∑ i ∈ ({i0, i1} : Finset (Fin n)),
      ‖(ContinuousLinearMap.adjoint (V i).toContinuousLinearMap) (V i0 (V i1 x))‖ ^ 2
      ≤ ∑ i, ‖(ContinuousLinearMap.adjoint (V i).toContinuousLinearMap) (V i0 (V i1 x))‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  rw [Finset.sum_pair hne, h0, h1] at hsub
  rw [hny] at hsum
  nlinarith
