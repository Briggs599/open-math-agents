import OMAStatements.S_arxiv_2103_04202

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_04202.main := by
  intro n horizontal g perturbed κ K x hκ hK hc hx lower flatten jacobian
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => max s 0 ^ 3) (3 * max t 0 ^ 2) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have h0 : (fun s : ℝ => max s 0 ^ 3) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds ht] with s hs
        rw [max_eq_right hs.le]
        norm_num
      have h1 := (hasDerivAt_const (x := t) (c := (0 : ℝ))).congr_of_eventuallyEq h0
      have e : (3 : ℝ) * max t 0 ^ 2 = 0 := by
        rw [max_eq_right ht.le]
        norm_num
      rw [e]
      exact h1
    · subst ht
      have h1 : HasDerivWithinAt (fun s : ℝ => max s 0 ^ 3) 0 (Set.Ici 0) 0 := by
        have h3 := (hasDerivAt_pow 3 (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)
        refine (h3.congr_of_mem (fun s hs => ?_) (Set.mem_Ici.2 le_rfl)).congr_deriv (by norm_num)
        show max s 0 ^ 3 = s ^ 3
        rw [max_eq_left (Set.mem_Ici.mp hs)]
      have h2 : HasDerivWithinAt (fun s : ℝ => max s 0 ^ 3) 0 (Set.Iic 0) 0 := by
        refine (hasDerivWithinAt_const (x := (0 : ℝ)) (s := Set.Iic 0) (c := (0 : ℝ))).congr_of_mem
          (fun s hs => ?_) (Set.mem_Iic.2 le_rfl)
        show max s 0 ^ 3 = 0
        rw [max_eq_right (Set.mem_Iic.mp hs)]
        norm_num
      have h4 := h2.union h1
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h4
      have e : (3 : ℝ) * max 0 0 ^ 2 = 0 := by norm_num
      rw [e]
      exact h4
    · have h0 : (fun s : ℝ => max s 0 ^ 3) =ᶠ[nhds t] fun s => s ^ 3 := by
        filter_upwards [lt_mem_nhds ht] with s hs
        rw [max_eq_left hs.le]
      have h1 := (hasDerivAt_pow 3 t).congr_of_eventuallyEq h0
      have e : (3 : ℝ) * max t 0 ^ 2 = ((3 : ℕ) : ℝ) * t ^ (3 - 1) := by
        rw [max_eq_left ht.le]
        norm_num
      rw [e]
      exact h1
  have hK0 : 0 < K := by linarith
  have hKk : 0 < K * κ := mul_pos hK0 hκ
  have hlow : lower = perturbed - K * κ := rfl
  have hu : HasDerivAt (fun y : ℝ => (y - lower) / (K * κ)) (1 / (K * κ)) x :=
    ((hasDerivAt_id' (x := x)).sub_const lower).div_const (K * κ)
  have hcomp := (hφ ((x - lower) / (K * κ))).comp x hu
  have hfl : HasDerivAt flatten
      (1 - (perturbed - g) * (3 * max ((x - lower) / (K * κ)) 0 ^ 2 * (1 / (K * κ)))) x :=
    (hasDerivAt_id' (x := x)).sub (hcomp.const_mul (perturbed - g))
  have hdet : jacobian.det = deriv flatten x := by
    show (Matrix.fromBlocks 1 0 horizontal !![deriv flatten x]).det = deriv flatten x
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_fin_one_of, one_mul]
  rw [hdet, hfl.deriv]
  have hm0 : 0 ≤ max ((x - lower) / (K * κ)) 0 := le_max_right _ _
  have hm1 : max ((x - lower) / (K * κ)) 0 ≤ 1 := by
    refine max_le ?_ zero_le_one
    rw [div_le_iff₀ hKk]
    rw [hlow]
    linarith
  generalize max ((x - lower) / (K * κ)) 0 = m at hm0 hm1 ⊢
  have hm2 : m ^ 2 ≤ 1 := by nlinarith
  have hw0 : 0 ≤ 3 * m ^ 2 * (1 / (K * κ)) := by positivity
  have hkw : κ * (3 * m ^ 2 * (1 / (K * κ))) = 3 * m ^ 2 / K := by
    rw [one_div, mul_inv, div_eq_mul_inv]
    have hkk : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ.ne'
    calc κ * (3 * m ^ 2 * (K⁻¹ * κ⁻¹)) = 3 * m ^ 2 * K⁻¹ * (κ * κ⁻¹) := by ring
      _ = 3 * m ^ 2 * K⁻¹ := by rw [hkk, mul_one]
  have h3K : 3 * m ^ 2 / K ≤ 3 / K := (div_le_div_iff_of_pos_right hK0).2 (by linarith)
  have h3 : 3 / K < 1 / 2 := by
    rw [div_lt_iff₀ hK0]
    linarith
  have hc' := abs_lt.mp hc
  have e1 : (-κ) * (3 * m ^ 2 * (1 / (K * κ))) ≤ (perturbed - g) * (3 * m ^ 2 * (1 / (K * κ))) :=
    mul_le_mul_of_nonneg_right hc'.1.le hw0
  have e2 : (perturbed - g) * (3 * m ^ 2 * (1 / (K * κ))) ≤ κ * (3 * m ^ 2 * (1 / (K * κ))) :=
    mul_le_mul_of_nonneg_right hc'.2.le hw0
  constructor <;> nlinarith [e1, e2, hkw, h3K, h3]
