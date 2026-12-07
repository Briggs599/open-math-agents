import OMAStatements.S_mo_218740
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_218740.main := by
  intro p q hp hq
  set g : ℝ → ℝ := fun x => (1 - x ^ p) ^ q⁻¹ with hg
  have hset : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 ^ p + z.2 ^ q < 1}
      = regionBetween (fun _ => (0:ℝ)) g (Ioo 0 1) := by
    ext ⟨a, b⟩
    simp only [mem_setOf_eq, regionBetween, mem_Ioo, hg]
    constructor
    · rintro ⟨ha, hb, hab⟩
      have hbq : 0 < b ^ q := Real.rpow_pos_of_pos hb q
      have hap : a ^ p < 1 := by linarith
      have ha1 : a < 1 := by
        rcases (Real.rpow_lt_one_iff_of_pos ha).1 hap with h | h
        · exact absurd h.2 (not_lt.2 hp.le)
        · exact h.1
      refine ⟨⟨ha, ha1⟩, hb, ?_⟩
      rw [Real.lt_rpow_inv_iff_of_pos hb.le (by linarith) hq]
      linarith
    · rintro ⟨⟨ha, ha1⟩, hb, hlt⟩
      have hap : a ^ p < 1 := Real.rpow_lt_one ha.le ha1 hp
      rw [Real.lt_rpow_inv_iff_of_pos hb.le (by linarith) hq] at hlt
      exact ⟨ha, hb, by linarith⟩
  have gcont : Continuous g := by
    refine Continuous.rpow_const ?_ (fun _ => Or.inr (inv_nonneg.2 hq.le))
    exact continuous_const.sub (Real.continuous_rpow_const hp.le)
  have gint : IntegrableOn g (Ioo 0 1) :=
    (gcont.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  have hvol : volume {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 ^ p + z.2 ^ q < 1}
      = ENNReal.ofReal (∫ x in Ioo (0:ℝ) 1, g x) := by
    rw [hset, Measure.volume_eq_prod,
      volume_regionBetween_eq_integral (integrableOn_const (by simp)) gint measurableSet_Ioo
        (fun x hx => Real.rpow_nonneg (by
          have : x ^ p < 1 := Real.rpow_lt_one hx.1.le hx.2 hp
          linarith) _)]
    simp
  have hnn : 0 ≤ ∫ x in Ioo (0:ℝ) 1, g x :=
    setIntegral_nonneg measurableSet_Ioo (fun x hx => Real.rpow_nonneg (by
          have : x ^ p < 1 := Real.rpow_lt_one hx.1.le hx.2 hp
          linarith) _)
  rw [hvol, ENNReal.toReal_ofReal hnn, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  -- change of variables
  have himage : (fun x : ℝ => x ^ p) '' Ioo 0 1 = Ioo 0 1 := by
    ext t
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨Real.rpow_pos_of_pos hx0 p, Real.rpow_lt_one hx0.le hx1 hp⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨t ^ p⁻¹, ⟨Real.rpow_pos_of_pos ht0 _,
        Real.rpow_lt_one ht0.le ht1 (inv_pos.2 hp)⟩, ?_⟩
      exact Real.rpow_inv_rpow ht0.le hp.ne'
  have hderiv : ∀ x ∈ Ioo (0:ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => x ^ p) (p * x ^ (p - 1)) (Ioo 0 1) x :=
    fun x hx => (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => x ^ p) (Ioo 0 1) := by
    intro x hx y hy hxy
    have := congrArg (fun t : ℝ => t ^ p⁻¹) hxy
    simpa [Real.rpow_rpow_inv hx.1.le hp.ne', Real.rpow_rpow_inv hy.1.le hp.ne'] using this
  have hcongr : EqOn (fun x : ℝ => |p * x ^ (p - 1)| • ((x ^ p) ^ (p⁻¹ - 1) * (1 - x ^ p) ^ q⁻¹))
      (fun x => p * g x) (Ioo 0 1) := by
    intro x hx
    have hx0 := hx.1
    have hpos : 0 < p * x ^ (p - 1) := mul_pos hp (Real.rpow_pos_of_pos hx0 _)
    simp only [smul_eq_mul, abs_of_pos hpos, hg]
    rw [← Real.rpow_mul hx0.le]
    have h1 : x ^ (p - 1) * x ^ (p * (p⁻¹ - 1)) = 1 := by
      rw [← Real.rpow_add hx0]
      have : p - 1 + p * (p⁻¹ - 1) = 0 := by rw [mul_sub, mul_inv_cancel₀ hp.ne']; ring
      rw [this, Real.rpow_zero]
    calc p * x ^ (p - 1) * (x ^ (p * (p⁻¹ - 1)) * (1 - x ^ p) ^ q⁻¹)
        = p * (x ^ (p - 1) * x ^ (p * (p⁻¹ - 1))) * (1 - x ^ p) ^ q⁻¹ := by ring
      _ = p * (1 - x ^ p) ^ q⁻¹ := by rw [h1, mul_one]
  have key : ∫ t in Ioo (0:ℝ) 1, t ^ (p⁻¹ - 1) * (1 - t) ^ q⁻¹ = p * ∫ x in Ioo (0:ℝ) 1, g x := by
    conv_lhs => rw [← himage]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
  rw [key]
  field_simp

