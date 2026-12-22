import OMAStatements.S_arxiv_2410_16075

namespace OMA.S_arxiv_2410_16075

theorem d294_core (f : ℝ → ℝ) (α t r A B : ℝ) (hα : 0 < α) (hα1 : α < 1) (hr : 0 < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ s ∈ Set.Ico (t - r ^ 2) t,
      |f s - f t| ≤ A ∧ |f s - f t| ≤ B * ((t - s) / r ^ 2)) :
    timeHolder f α t r ≤ B ∧ timeHolder f α t r ≤ A ^ (1 - α) * B ^ α := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hne : ((fun s : ℝ => |f s - f t| / ((t - s) / r ^ 2) ^ α) ''
      Set.Ico (t - r ^ 2) t).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (show t - r ^ 2 ∈ Set.Ico (t - r ^ 2) t from
      ⟨le_rfl, by linarith⟩)⟩
  have key : ∀ s ∈ Set.Ico (t - r ^ 2) t,
      |f s - f t| / ((t - s) / r ^ 2) ^ α ≤ B ∧
      |f s - f t| / ((t - s) / r ^ 2) ^ α ≤ A ^ (1 - α) * B ^ α := by
    intro s hs
    obtain ⟨h1, h2⟩ := hbound s hs
    have hu : 0 < (t - s) / r ^ 2 := div_pos (by linarith [hs.2]) hr2
    have hule : (t - s) / r ^ 2 ≤ 1 := by
      rw [div_le_one hr2]
      linarith [hs.1]
    have hua : 0 < ((t - s) / r ^ 2) ^ α := Real.rpow_pos_of_pos hu _
    have hD0 : 0 ≤ |f s - f t| := abs_nonneg _
    constructor
    · have hu1 : ((t - s) / r ^ 2) ^ (1 - α) ≤ 1 := Real.rpow_le_one hu.le hule (by linarith)
      have e : (t - s) / r ^ 2 / ((t - s) / r ^ 2) ^ α = ((t - s) / r ^ 2) ^ (1 - α) := by
        rw [Real.rpow_sub hu, Real.rpow_one]
      calc |f s - f t| / ((t - s) / r ^ 2) ^ α
          ≤ B * ((t - s) / r ^ 2) / ((t - s) / r ^ 2) ^ α :=
            div_le_div_of_nonneg_right h2 hua.le
        _ = B * ((t - s) / r ^ 2) ^ (1 - α) := by rw [mul_div_assoc, e]
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left hu1 hB
        _ = B := mul_one B
    · have hsplit : |f s - f t| = |f s - f t| ^ (1 - α) * |f s - f t| ^ α := by
        rw [← Real.rpow_add' hD0 (show (1 - α) + α ≠ 0 by norm_num), show (1 - α) + α = 1 by ring,
          Real.rpow_one]
      have hmin : |f s - f t| ≤ A ^ (1 - α) * (B * ((t - s) / r ^ 2)) ^ α := by
        calc |f s - f t| = |f s - f t| ^ (1 - α) * |f s - f t| ^ α := hsplit
          _ ≤ A ^ (1 - α) * (B * ((t - s) / r ^ 2)) ^ α :=
            mul_le_mul (Real.rpow_le_rpow hD0 h1 (by linarith))
              (Real.rpow_le_rpow hD0 h2 hα.le) (Real.rpow_nonneg hD0 _)
              (Real.rpow_nonneg hA _)
      calc |f s - f t| / ((t - s) / r ^ 2) ^ α
          ≤ A ^ (1 - α) * (B * ((t - s) / r ^ 2)) ^ α / ((t - s) / r ^ 2) ^ α :=
            div_le_div_of_nonneg_right hmin hua.le
        _ = A ^ (1 - α) * B ^ α := by
          rw [Real.mul_rpow hB hu.le, ← mul_assoc, mul_div_assoc, div_self (ne_of_gt hua),
            mul_one]
  refine ⟨csSup_le hne ?_, csSup_le hne ?_⟩
  · rintro y ⟨s, hs, rfl⟩
    exact (key s hs).1
  · rintro y ⟨s, hs, rfl⟩
    exact (key s hs).2

theorem d294_main : ∀ {ι : Type*} (ρ₀ : ι → ℝ) (f : ℝ → ℝ) (T α t r : ℝ),
    ContDiffOn ℝ 1 f (Set.Iio T) → t < T → 0 < α → α < 1 / 2 → 0 < r →
    r ∈ Set.Ioo (⨅ x, ρ₀ x) (⨆ x, ρ₀ x) →
    let I := Set.Icc (t - r ^ 2) t
    let A := 2 * sSup ((fun s => |f s|) '' I)
    let B := r ^ 2 * sSup ((fun s => |deriv f s|) '' I)
    timeHolder f α t r ≤ B ∧ timeHolder f α t r ≤ A ^ (1 - α) * B ^ α := by
  intro ι ρ₀ f T α t r hf htT hα hα2 hr _
  have hr2 : 0 < r ^ 2 := by positivity
  have hI : Set.Icc (t - r ^ 2) t ⊆ Set.Iio T := fun s hs => lt_of_le_of_lt hs.2 htT
  have hcont : ContinuousOn f (Set.Icc (t - r ^ 2) t) := hf.continuousOn.mono hI
  have hdcont : ContinuousOn (deriv f) (Set.Icc (t - r ^ 2) t) :=
    (hf.continuousOn_deriv_of_isOpen isOpen_Iio le_rfl).mono hI
  have hdiff : ∀ s ∈ Set.Icc (t - r ^ 2) t, DifferentiableAt ℝ f s := fun s hs =>
    (hf.differentiableOn one_ne_zero s (hI hs)).differentiableAt (Iio_mem_nhds (hI hs))
  have hbdf : BddAbove ((fun s => |f s|) '' Set.Icc (t - r ^ 2) t) :=
    (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
  have hbdd : BddAbove ((fun s => |deriv f s|) '' Set.Icc (t - r ^ 2) t) :=
    (isCompact_Icc.image_of_continuousOn hdcont.abs).bddAbove
  have htI : t ∈ Set.Icc (t - r ^ 2) t := ⟨by linarith, le_rfl⟩
  have hfle : ∀ s ∈ Set.Icc (t - r ^ 2) t,
      |f s| ≤ sSup ((fun s => |f s|) '' Set.Icc (t - r ^ 2) t) :=
    fun s hs => le_csSup hbdf (Set.mem_image_of_mem _ hs)
  have hdle : ∀ s ∈ Set.Icc (t - r ^ 2) t,
      |deriv f s| ≤ sSup ((fun s => |deriv f s|) '' Set.Icc (t - r ^ 2) t) :=
    fun s hs => le_csSup hbdd (Set.mem_image_of_mem _ hs)
  have hMf : 0 ≤ sSup ((fun s => |f s|) '' Set.Icc (t - r ^ 2) t) :=
    le_trans (abs_nonneg _) (hfle t htI)
  have hMd : 0 ≤ sSup ((fun s => |deriv f s|) '' Set.Icc (t - r ^ 2) t) :=
    le_trans (abs_nonneg _) (hdle t htI)
  intro I A B
  refine d294_core f α t r A B hα (by linarith) hr (mul_nonneg (by norm_num) hMf)
    (mul_nonneg hr2.le hMd) ?_
  intro s hs
  have hsI : s ∈ Set.Icc (t - r ^ 2) t := ⟨hs.1, hs.2.le⟩
  constructor
  · calc |f s - f t| ≤ |f s| + |f t| := abs_sub _ _
      _ ≤ sSup ((fun s => |f s|) '' Set.Icc (t - r ^ 2) t) +
          sSup ((fun s => |f s|) '' Set.Icc (t - r ^ 2) t) := add_le_add (hfle s hsI) (hfle t htI)
      _ = A := by
        show _ = 2 * sSup ((fun s => |f s|) '' Set.Icc (t - r ^ 2) t)
        ring
  · have hmvt := (convex_Icc (t - r ^ 2) t).norm_image_sub_le_of_norm_deriv_le hdiff
      (fun x hx => by rw [Real.norm_eq_abs]; exact hdle x hx) htI hsI
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (show s - t ≤ 0 by linarith [hs.2])] at hmvt
    show |f s - f t| ≤ r ^ 2 * sSup ((fun s => |deriv f s|) '' Set.Icc (t - r ^ 2) t) *
      ((t - s) / r ^ 2)
    calc |f s - f t| ≤ sSup ((fun s => |deriv f s|) '' Set.Icc (t - r ^ 2) t) * -(s - t) := hmvt
      _ = r ^ 2 * sSup ((fun s => |deriv f s|) '' Set.Icc (t - r ^ 2) t) * ((t - s) / r ^ 2) := by
        have e : r ^ 2 * ((t - s) / r ^ 2) = t - s := by field_simp
        calc sSup ((fun s => |deriv f s|) '' Set.Icc (t - r ^ 2) t) * -(s - t)
            = sSup ((fun s => |deriv f s|) '' Set.Icc (t - r ^ 2) t) *
                (r ^ 2 * ((t - s) / r ^ 2)) := by rw [e]; ring
          _ = _ := by ring

end OMA.S_arxiv_2410_16075

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16075.main := OMA.S_arxiv_2410_16075.d294_main
