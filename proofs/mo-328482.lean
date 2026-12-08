import OMAStatements.S_mo_328482
import Mathlib

namespace OMA.mo_328482_proof

theorem main_proof : type_of% @OMA.S_mo_328482.main := by
  intro X _ _ _ f g m hKe hcoer _ _ _ _ _
  obtain ⟨K, hK⟩ := hKe
  have hsub : Subsingleton X := by
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨R, hR⟩ := hcoer ((K : ℝ) + |f 0| + 1)
    have hM : (0:ℝ) < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have h1 : ‖(max R 1 / ‖v‖) • v‖ = max R 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hM.le hvn.le),
        div_mul_cancel₀ _ hvn.ne']
    have hfst : ‖(max R 1 / ‖v‖) • v‖ ≤ ‖(((max R 1 / ‖v‖) • v, (0:X)) : X × X)‖ :=
      norm_fst_le (((max R 1 / ‖v‖) • v, (0:X)) : X × X)
    have hzR : R ≤ ‖(((max R 1 / ‖v‖) • v, (0:X)) : X × X)‖ := by
      linarith [le_max_left R 1]
    have hz1 : 1 ≤ ‖(((max R 1 / ‖v‖) • v, (0:X)) : X × X)‖ := by
      linarith [le_max_right R 1]
    have hc := hR _ hzR
    have hlip := hK.dist_le_mul (((max R 1 / ‖v‖) • v, (0:X)) : X × X) 0
    rw [dist_zero_right, Real.dist_eq] at hlip
    have h2 := (le_abs_self _).trans hlip
    have h3 := le_abs_self (f 0)
    have h4 := mul_le_mul_of_nonneg_left hz1 (by positivity : (0:ℝ) ≤ |f 0| + 1)
    nlinarith
  exact ⟨hsub, 0, fun x y => by rw [Subsingleton.elim x y, edist_self]; exact bot_le⟩

end OMA.mo_328482_proof

theorem OMA.solution : type_of% @OMA.S_mo_328482.main := OMA.mo_328482_proof.main_proof
