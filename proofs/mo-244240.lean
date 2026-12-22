import OMAStatements.S_mo_244240

theorem OMA.solution : type_of% @OMA.S_mo_244240.main := by
  intro E l hl
  have hl2 : 0 < l ^ 2 := by positivity
  constructor
  · intro hc
    by_contra hE
    push_neg at hE
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max (C + 1) (l ^ 2 + 1) := ⟨_, rfl⟩
    have hR1 : C + 1 ≤ R := by rw [hR]; exact le_max_left _ _
    have hR2 : l ^ 2 + 1 ≤ R := by rw [hR]; exact le_max_right _ _
    have hRpos : 0 < R := by linarith
    have hR0 : R ≠ 0 := hRpos.ne'
    have hrad : 0 ≤ 2 * E + 2 / R - l ^ 2 / R ^ 2 := by
      have h1 : l ^ 2 / R ^ 2 ≤ 2 / R := by
        rw [div_le_div_iff₀ (by positivity) hRpos]
        nlinarith
      have h2 : 0 ≤ 2 / R := by positivity
      linarith
    have hs : Real.sqrt (R ^ 2 + (0 : ℝ) ^ 2) = R := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hRpos.le]
    have hE' : ((Real.sqrt (2 * E + 2 / R - l ^ 2 / R ^ 2)) ^ 2 + (l / R) ^ 2) / 2 -
        1 / Real.sqrt (R ^ 2 + (0 : ℝ) ^ 2) = E := by
      rw [Real.sq_sqrt hrad, hs]
      ring
    have hL' : R * (l / R) - (0 : ℝ) * Real.sqrt (2 * E + 2 / R - l ^ 2 / R ^ 2) = l := by
      rw [zero_mul, sub_zero, mul_div_assoc', mul_comm, mul_div_assoc, div_self hR0, mul_one]
    have hmem : (R, (0 : ℝ), Real.sqrt (2 * E + 2 / R - l ^ 2 / R ^ 2), l / R) ∈
        OMA.S_mo_244240.levelSet E l := by
      rw [OMA.S_mo_244240.levelSet, Set.mem_setOf_eq]
      exact ⟨Or.inl hR0, hE', hL'⟩
    have h1 := hC _ hmem
    have h2 := norm_fst_le (R, (0 : ℝ), Real.sqrt (2 * E + 2 / R - l ^ 2 / R ^ 2), l / R)
    have h3 : ‖(R, (0 : ℝ), Real.sqrt (2 * E + 2 / R - l ^ 2 / R ^ 2), l / R).1‖ = R := by
      show ‖R‖ = R
      rw [Real.norm_eq_abs, abs_of_pos hRpos]
    linarith
  · intro hE
    have key : ∀ z ∈ OMA.S_mo_244240.levelSet E l,
        l ^ 2 / 2 ≤ Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) ∧
        (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) * Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) =
          2 * E * Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) + 2 := by
      rintro ⟨a, b, c, d⟩ ⟨hq, hEq, hlq⟩
      dsimp only at hq hEq hlq ⊢
      have hq2 : 0 < a ^ 2 + b ^ 2 := by
        rcases hq with h | h
        · have := pow_pos (abs_pos.mpr h) 2
          rw [sq_abs] at this
          nlinarith [sq_nonneg b]
        · have := pow_pos (abs_pos.mpr h) 2
          rw [sq_abs] at this
          nlinarith [sq_nonneg a]
      set r := Real.sqrt (a ^ 2 + b ^ 2) with hr
      have hrpos : 0 < r := Real.sqrt_pos.mpr hq2
      have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hq2.le
      have hP : (c ^ 2 + d ^ 2) * r = 2 * E * r + 2 := by
        have h1 : c ^ 2 + d ^ 2 = 2 * E + 2 * (1 / r) := by linarith
        rw [h1, add_mul, mul_assoc 2 (1 / r), one_div_mul_cancel hrpos.ne', mul_one]
      have hlag : l ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
        rw [← hlq]
        nlinarith [sq_nonneg (a * c + b * d)]
      have h3 : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = r * (2 * E * r + 2) := by
        rw [← hr2, ← hP]
        ring
      have hEr : E * r ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hE.le (sq_nonneg _)
      refine ⟨?_, hP⟩
      nlinarith
    have hS : OMA.S_mo_244240.levelSet E l =
        {z : ℝ × ℝ × ℝ × ℝ | l ^ 2 / 2 ≤ Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)} ∩
        ({z : ℝ × ℝ × ℝ × ℝ | (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / 2 -
            1 / max (Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)) (l ^ 2 / 2) = E} ∩
          {z : ℝ × ℝ × ℝ × ℝ | z.1 * z.2.2.2 - z.2.1 * z.2.2.1 = l}) := by
      ext z
      constructor
      · intro hz
        obtain ⟨h1, -⟩ := key z hz
        obtain ⟨-, hEq, hlq⟩ := hz
        refine ⟨h1, ?_, hlq⟩
        show _ = E
        rw [max_eq_left h1]
        exact hEq
      · rintro ⟨h1, h2, h3⟩
        have h1' : l ^ 2 / 2 ≤ Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) := h1
        have h2' : (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / 2 -
            1 / max (Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)) (l ^ 2 / 2) = E := h2
        rw [max_eq_left h1'] at h2'
        refine ⟨?_, h2', h3⟩
        by_contra hcon
        push_neg at hcon
        rw [hcon.1, hcon.2] at h1'
        have h00 : Real.sqrt ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 0 := by simp
        rw [h00] at h1'
        linarith
    have hclosed : IsClosed (OMA.S_mo_244240.levelSet E l) := by
      have hsq : Continuous fun z : ℝ × ℝ × ℝ × ℝ => Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) :=
        Real.continuous_sqrt.comp (by fun_prop)
      have hmax : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
          max (Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)) (l ^ 2 / 2) := hsq.max continuous_const
      have hinv : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
          1 / max (Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)) (l ^ 2 / 2) := by
        simp only [one_div]
        exact hmax.inv₀ fun z => (lt_of_lt_of_le (half_pos hl2) (le_max_right _ _)).ne'
      rw [hS]
      exact IsClosed.inter (isClosed_le continuous_const hsq)
        (IsClosed.inter (isClosed_eq (Continuous.sub (by fun_prop) hinv) continuous_const)
          (isClosed_eq (by fun_prop) continuous_const))
    have hsqb : ∀ (x K : ℝ), x ^ 2 ≤ K → ‖x‖ ≤ K + 1 := by
      intro x K hx
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · nlinarith [sq_nonneg (x + 1 / 2)]
      · nlinarith [sq_nonneg (x - 1 / 2)]
    have hbdd : Bornology.IsBounded (OMA.S_mo_244240.levelSet E l) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨(1 / (-E)) ^ 2 + 4 / l ^ 2 + 1, ?_⟩
      rintro ⟨a, b, c, d⟩ hz
      obtain ⟨h1, hP⟩ := key _ hz
      dsimp only at h1 hP
      have hrpos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := by linarith [half_pos hl2]
      have hr2 : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hEr : -E * Real.sqrt (a ^ 2 + b ^ 2) ≤ 1 := by
        nlinarith [mul_nonneg (add_nonneg (sq_nonneg c) (sq_nonneg d)) hrpos.le]
      have hr1 : Real.sqrt (a ^ 2 + b ^ 2) ≤ 1 / (-E) := by
        rw [le_div_iff₀ (neg_pos.mpr hE)]
        linarith
      have hab : a ^ 2 + b ^ 2 ≤ (1 / (-E)) ^ 2 := by
        rw [← hr2]
        nlinarith [mul_le_mul hr1 hr1 hrpos.le (le_trans hrpos.le hr1)]
      have hcd : c ^ 2 + d ^ 2 ≤ 4 / l ^ 2 := by
        rw [le_div_iff₀ hl2]
        nlinarith [mul_nonneg (add_nonneg (sq_nonneg c) (sq_nonneg d)) (sub_nonneg.mpr h1),
          mul_neg_of_neg_of_pos hE hrpos]
      have h4 : 0 ≤ 4 / l ^ 2 := by positivity
      have h5 : 0 ≤ (1 / (-E)) ^ 2 := sq_nonneg _
      have ha := hsqb a ((1 / (-E)) ^ 2 + 4 / l ^ 2) (by nlinarith [sq_nonneg b])
      have hb := hsqb b ((1 / (-E)) ^ 2 + 4 / l ^ 2) (by nlinarith [sq_nonneg a])
      have hc' := hsqb c ((1 / (-E)) ^ 2 + 4 / l ^ 2) (by nlinarith [sq_nonneg d])
      have hd := hsqb d ((1 / (-E)) ^ 2 + 4 / l ^ 2) (by nlinarith [sq_nonneg c])
      exact norm_prod_le_iff.mpr ⟨ha, norm_prod_le_iff.mpr ⟨hb, norm_prod_le_iff.mpr ⟨hc', hd⟩⟩⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
