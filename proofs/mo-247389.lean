import OMAStatements.S_mo_247389

open IsLocalRing OMA.S_mo_247389 in
theorem OMA.solution : type_of% @OMA.S_mo_247389.main := by
  intro k R _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have hne : thick R n ≠ ⊤ := by
      intro h
      have h1 : thick R n ≤ maximalIdeal R := Ideal.pow_le_self (Nat.succ_ne_zero n)
      rw [h] at h1
      exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 h1)
    haveI : Nontrivial (R ⧸ thick R n) := Ideal.Quotient.nontrivial_iff.mpr hne
    haveI hloc : IsLocalRing (R ⧸ thick R n) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (thick R n)) Ideal.Quotient.mk_surjective
    haveI := IsLocalHom.of_surjective (Ideal.Quotient.mk (thick R n)) Ideal.Quotient.mk_surjective
    haveI : IsNoetherianRing (R ⧸ thick R n) :=
      isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk (thick R n)) Ideal.Quotient.mk_surjective
    refine ⟨?_, hloc⟩
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal]
    have hmap : (maximalIdeal R).map (Ideal.Quotient.mk (thick R n)) =
        maximalIdeal (R ⧸ thick R n) := by
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp [sup_eq_left.mpr (le_maximalIdeal hne)]
    refine ⟨n + 1, ?_⟩
    rw [← hmap, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  · intro A _ _ _
    obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rw [jacobson_eq_maximalIdeal _ bot_ne_top, Ideal.zero_eq_bot] at hm
    refine ⟨m, le_bot_iff.1 ?_⟩
    rw [← hm]
    exact Ideal.pow_le_pow_right (Nat.le_succ m)
  · intro A _ _ _ n hA f
    constructor
    · intro hf
      have hz : ∀ a : R, a ∈ thick R n → f a = 0 := by
        intro a ha
        have h1 : f a ∈ (maximalIdeal R ^ (n + 1)).map (f : R →+* A) := Ideal.mem_map_of_mem _ ha
        rw [Ideal.map_pow] at h1
        have h2 : ((maximalIdeal R).map (f : R →+* A)) ^ (n + 1) ≤ thick A n :=
          Ideal.pow_right_mono hf (n + 1)
        have h3 := h2 h1
        rw [hA] at h3
        exact (Submodule.mem_bot _).1 h3
      refine ⟨Ideal.Quotient.liftₐ (thick R n) f hz, Ideal.Quotient.liftₐ_comp _ f hz, ?_⟩
      intro g hg
      apply Ideal.Quotient.algHom_ext
      rw [hg, Ideal.Quotient.liftₐ_comp]
    · rintro ⟨g, hg, -⟩
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap]
      have hp : (f : R →+* A) x ^ (n + 1) = 0 := by
        have e1 : (f : R →+* A) x ^ (n + 1) = f (x ^ (n + 1)) := by simp
        rw [e1, ← hg, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [(Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.pow_mem_pow hx (n + 1)), map_zero]
      have h0 : (f : R →+* A) x ^ (n + 1) ∈ maximalIdeal A := by
        rw [hp]
        exact Ideal.zero_mem _
      exact (maximalIdeal.isMaximal A).isPrime.mem_of_pow_mem (n + 1) h0
  · intro A B _ _ _ _ u n m h g
    apply AlgHom.ext
    intro x
    rfl
