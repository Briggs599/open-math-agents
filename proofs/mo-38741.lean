import OMAStatements.S_mo_38741

theorem OMA.solution : type_of% @OMA.S_mo_38741.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ n M hM a b
    simp only [OMA.S_mo_38741.cartierEquation, QuotientGroup.mk'_apply]
    rw [QuotientGroup.eq_iff_div_mem, div_div]
  · intro R _ _ n M hM P Q
    have hP : IsUnit (P.val).det := Matrix.isUnits_det_units P
    have hQ : IsUnit (Q.val).det := Matrix.isUnits_det_units Q
    have hdet : (P.val * M * Q.val).det = (P.val).det * M.det * (Q.val).det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    have h' : (P.val * M * Q.val).det ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero hP.ne_zero hM) hQ.ne_zero
    refine ⟨h', ?_⟩
    simp only [OMA.S_mo_38741.cartierEquation, QuotientGroup.mk'_apply]
    rw [QuotientGroup.eq_iff_div_mem]
    unfold OMA.S_mo_38741.regularUnits
    rw [MonoidHom.mem_range]
    refine ⟨hP.unit * hQ.unit, ?_⟩
    apply Units.ext
    have hm : algebraMap R (FractionRing R) M.det ≠ 0 :=
      fun h => hM (IsFractionRing.to_map_eq_zero_iff.mp h)
    rw [Units.coe_map, Units.val_div_eq_div_val]
    simp only [OMA.S_mo_38741.jacobian, Units.val_mk0, Units.val_mul, IsUnit.unit_spec,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_mul, hdet]
    rw [eq_div_iff hm]
    ring
  · simp only [OMA.S_mo_38741.cartierEquation, QuotientGroup.mk'_apply]
    rw [Ne, QuotientGroup.eq_iff_div_mem]
    unfold OMA.S_mo_38741.regularUnits
    rw [MonoidHom.mem_range]
    rintro ⟨u, hu⟩
    have h1 : ((Units.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))).toMonoidHom u :
        (FractionRing (Polynomial ℚ))ˣ) : FractionRing (Polynomial ℚ))
        = algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X := by
      rw [hu]
      simp [OMA.S_mo_38741.affineLineCoordinate, OMA.S_mo_38741.jacobian]
    rw [Units.coe_map] at h1
    have h2 : (u : (Polynomial ℚ)) = Polynomial.X :=
      IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ)) h1
    exact Polynomial.not_isUnit_X (h2 ▸ u.isUnit)
