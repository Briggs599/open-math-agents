import OMAStatements.S_mo_182139

open scoped ContDiff
open Matrix
open OMA.S_mo_182139

theorem OMA.solution : type_of% @OMA.S_mo_182139.main := by
  intro X hX hXt
  refine ⟨fun q => (X q.1, (-(dotProduct (X q.1) q.2)) • q.1 + crossProduct q.1 q.2), ?_, ?_⟩
  · have hXi : ∀ i, ContDiff ℝ ∞ (fun q : V × V => X q.1 i) :=
      fun i => contDiff_pi.1 (hX.comp contDiff_fst) i
    have hp : ∀ i, ContDiff ℝ ∞ (fun q : V × V => q.1 i) := fun i => contDiff_pi.1 contDiff_fst i
    have hu : ∀ i, ContDiff ℝ ∞ (fun q : V × V => q.2 i) := fun i => contDiff_pi.1 contDiff_snd i
    refine (hX.comp contDiff_fst).prodMk (contDiff_pi.2 fun i => ?_)
    have h0 := hXi 0; have h1 := hXi 1; have h2 := hXi 2
    have p0 := hp 0; have p1 := hp 1; have p2 := hp 2
    have u0 := hu 0; have u1 := hu 1; have u2 := hu 2
    have hpi := hp i
    have hc : ∀ a b : V, crossProduct a b
        = ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := fun a b => by
      first | exact cross_apply a b | exact crossProduct_apply a b | rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three, hc]
    fin_cases i <;> simp <;> fun_prop
  · rintro p u ⟨hp, hu, hpu⟩
    have hup : dotProduct u p = 0 := by rw [dotProduct_comm]; exact hpu
    refine ⟨rfl, ?_, hXt p hp, ?_, ?_⟩
    · intro h
      have hw : (-(dotProduct (X p) u)) • p + crossProduct p u = 0 := congrArg Prod.snd h
      have e1 : dotProduct (crossProduct p u) p = 0 := by
        rw [dotProduct_comm]; exact dot_self_cross p u
      have e2 : dotProduct (crossProduct p u) (crossProduct p u) = 1 := by
        rw [cross_dot_cross, hp, hu, hpu, hup]; norm_num
      have := congrArg (dotProduct (crossProduct p u)) hw
      rw [dotProduct_add, dotProduct_smul, e1, e2, dotProduct_zero] at this
      norm_num at this
    · show dotProduct u ((-(dotProduct (X p) u)) • p + crossProduct p u) = 0
      rw [dotProduct_add, dotProduct_smul, hup, dot_cross_self]; simp
    · show dotProduct (X p) u + dotProduct p ((-(dotProduct (X p) u)) • p + crossProduct p u) = 0
      rw [dotProduct_add, dotProduct_smul, hp, dot_self_cross]; simp
