import OMAStatements.S_mo_460169
import Mathlib

/-! Own proof of mo-460169 (lane D188).
(1) `-I` is central and left multiplication by it is a homeomorphism exchanging `-I` and `I`.
(2) The discriminant is continuous and conjugation invariant; `disc (-I) = 0`; density by the
perturbation `g · diag(1, 1 + t²)`, whose discriminant is `disc g + t² (A + d² t²)` with
`A = 2 (a + d) d - 4 det g` (not both `A` and `d` vanish since `det g ≠ 0`).
(3) The character only depends on `disc` and `det`; near a regular point it is locally constant
(elliptic) or `2 √|det| / √disc` (hyperbolic), both smooth.
(4) Along `-diag(1, 1 + t²) → -I` the discriminant is `t⁴` and the character is
`2 √(1 + t²) / t² → ∞`. -/

namespace OMA.S_mo_460169.Proof

open OMA.S_mo_460169 Filter Topology

theorem negId_val (n : ℕ) :
    ((negId n : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = -1 := rfl

theorem negId_sq (n : ℕ) : negId n * negId n = 1 := by
  apply Units.ext
  rw [Units.val_mul, negId_val, Units.val_one, neg_mul, one_mul, neg_neg]

theorem negId_center (n : ℕ) :
    negId n ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) ℝ) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, negId_val, mul_neg, mul_one, neg_mul, one_mul]

theorem part1 (n : ℕ) :
    negId n ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) ℝ) ∧
      ∀ (Θ : Matrix.GeneralLinearGroup (Fin n) ℝ → ℝ) (c : ℝ),
        c ≠ 0 →
        (∀ g, Θ (negId n * g) = c * Θ g) →
        (ContinuousAt Θ (negId n) ↔ ContinuousAt Θ 1) := by
  refine ⟨negId_center n, fun Θ c hc hΘ => ?_⟩
  have e : Θ = fun g => c⁻¹ * Θ (negId n * g) := by
    funext g
    rw [hΘ, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hm : Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℝ => negId n * g) :=
    continuous_mul_left _
  constructor
  · intro h
    rw [e]
    exact continuousAt_const.mul (h.comp_of_eq hm.continuousAt (mul_one _))
  · intro h
    rw [e]
    exact continuousAt_const.mul (h.comp_of_eq hm.continuousAt (negId_sq n))

/-! ## Discriminant -/

theorem disc_cont :
    Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ => gl2Disc g.val) := by
  unfold gl2Disc
  exact ((Units.continuous_val.matrix_trace).pow 2).sub
    (continuous_const.mul Units.continuous_val.matrix_det)

theorem conj_trace (g h : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    Matrix.trace (h * g * h⁻¹).val = Matrix.trace g.val := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem conj_det (g h : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    Matrix.det (h * g * h⁻¹).val = Matrix.det g.val := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]

theorem conj_disc (g h : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    gl2Disc (h * g * h⁻¹).val = gl2Disc g.val := by
  unfold gl2Disc
  rw [conj_trace, conj_det]

theorem det_neg2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix.det (-M) = Matrix.det M := by
  rw [Matrix.det_neg, Fintype.card_fin]
  norm_num

theorem disc_neg (M : Matrix (Fin 2) (Fin 2) ℝ) : gl2Disc (-M) = gl2Disc M := by
  unfold gl2Disc
  rw [Matrix.trace_neg, neg_sq, det_neg2]

theorem disc_negId : gl2Disc (negId 2).val = 0 := by
  rw [negId_val, disc_neg]
  unfold gl2Disc
  rw [Matrix.trace_one, Matrix.det_one, Fintype.card_fin]
  norm_num

theorem det_ne_zero (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix.det g.val ≠ 0 := by
  intro h
  have e := Matrix.det_mul g.val (g⁻¹).val
  rw [Units.mul_inv, Matrix.det_one, h, zero_mul] at e
  exact one_ne_zero e

/-- The diagonal unit `diag(1, 1 + t²)`. -/
noncomputable def dU (t : ℝ) : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.diagonal ![1, 1 + t ^ 2], Matrix.diagonal ![1, (1 + t ^ 2)⁻¹], by
    have ht : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [ht], by
    have ht : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [ht]⟩

theorem dU_val (t : ℝ) : (dU t).val = Matrix.diagonal ![1, 1 + t ^ 2] := rfl

theorem dU_cont : Continuous dU := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous (fun t : ℝ => Matrix.diagonal ![(1 : ℝ), 1 + t ^ 2])
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    fin_cases i
    · simp
      exact continuous_const
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons]
      fun_prop
  · show Continuous (fun t : ℝ => Matrix.diagonal ![(1 : ℝ), (1 + t ^ 2)⁻¹])
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    fin_cases i
    · simp
      exact continuous_const
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons]
      exact (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).inv₀ (fun t => by positivity)

theorem dU_zero : dU 0 = 1 := by
  apply Units.ext
  rw [dU_val, Units.val_one, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem disc_mul_dU (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) (t : ℝ) :
    gl2Disc (g * dU t).val = gl2Disc g.val + t ^ 2 * (2 * (g.val 0 0 + g.val 1 1) * g.val 1 1 -
      4 * Matrix.det g.val + g.val 1 1 ^ 2 * t ^ 2) := by
  rw [Units.val_mul, dU_val]
  simp only [gl2Disc, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem reg_dense : Dense gl2Reg := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨g, hg⟩ := hne
  by_cases h0 : gl2Disc g.val = 0
  · have hpc : Continuous (fun t : ℝ => g * dU t) := continuous_const.mul dU_cont
    have h0mem : (0 : ℝ) ∈ (fun t : ℝ => g * dU t) ⁻¹' U := by
      show g * dU 0 ∈ U
      rw [dU_zero, mul_one]
      exact hg
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hpc) 0 h0mem
    have hdet := det_ne_zero g
    have key : ∃ t : ℝ, 0 < t ∧ t < ε ∧
        2 * (g.val 0 0 + g.val 1 1) * g.val 1 1 - 4 * Matrix.det g.val +
          g.val 1 1 ^ 2 * t ^ 2 ≠ 0 := by
      by_cases hA : 2 * (g.val 0 0 + g.val 1 1) * g.val 1 1 - 4 * Matrix.det g.val +
          g.val 1 1 ^ 2 * (ε / 2) ^ 2 = 0
      · refine ⟨ε / 3, by linarith, by linarith, fun h => ?_⟩
        have hd : g.val 1 1 ^ 2 * ((ε / 2) ^ 2 - (ε / 3) ^ 2) = 0 := by linarith
        have hpos : (ε / 2) ^ 2 - (ε / 3) ^ 2 ≠ 0 := by nlinarith
        have hd2 : g.val 1 1 ^ 2 = 0 := by
          rcases mul_eq_zero.mp hd with h' | h'
          · exact h'
          · exact absurd h' hpos
        have hd3 : g.val 1 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hd2
        rw [hd3] at hA
        apply hdet
        linarith
      · exact ⟨ε / 2, by linarith, by linarith, hA⟩
    obtain ⟨t, ht0, htε, hA⟩ := key
    have htU : g * dU t ∈ U := by
      have hmem : t ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith, htε⟩
      exact hball hmem
    refine ⟨g * dU t, htU, ?_⟩
    show gl2Disc (g * dU t).val ≠ 0
    rw [disc_mul_dU, h0, zero_add]
    exact mul_ne_zero (by positivity) hA
  · exact ⟨g, hg, h0⟩

theorem part2 :
    IsOpen gl2Reg ∧ Dense gl2Reg ∧
      (∀ g h : Matrix.GeneralLinearGroup (Fin 2) ℝ, g ∈ gl2Reg → h * g * h⁻¹ ∈ gl2Reg) ∧
      negId 2 ∉ gl2Reg := by
  refine ⟨isOpen_ne_fun disc_cont continuous_const, reg_dense, fun g h hg => ?_, ?_⟩
  · show gl2Disc (h * g * h⁻¹).val ≠ 0
    rw [conj_disc]
    exact hg
  · intro h
    exact h disc_negId

/-! ## The character -/

theorem char_conj (g h : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    gl2PrincipalChar (h * g * h⁻¹).val = gl2PrincipalChar g.val := by
  unfold gl2PrincipalChar
  rw [conj_disc, conj_det]

theorem char_neg (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    gl2PrincipalChar (negId 2 * g).val = gl2PrincipalChar g.val := by
  have hv : (negId 2 * g).val = -g.val := by
    rw [Units.val_mul, negId_val, neg_one_mul]
  unfold gl2PrincipalChar
  rw [hv, disc_neg, det_neg2]

def detF (M : Fin 2 → Fin 2 → ℝ) : ℝ := M 0 0 * M 1 1 - M 0 1 * M 1 0

def discF (M : Fin 2 → Fin 2 → ℝ) : ℝ := (M 0 0 + M 1 1) ^ 2 - 4 * detF M

theorem detF_eq (M : Fin 2 → Fin 2 → ℝ) : Matrix.det (Matrix.of M) = detF M := by
  rw [Matrix.det_fin_two]
  rfl

theorem discF_eq (M : Fin 2 → Fin 2 → ℝ) : gl2Disc (Matrix.of M) = discF M := by
  unfold gl2Disc discF
  rw [Matrix.trace_fin_two, detF_eq]
  rfl

theorem detF_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) detF := by
  unfold detF
  fun_prop

theorem discF_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) discF := by
  unfold discF
  have := detF_smooth
  fun_prop

theorem char_smooth' (x0 : Fin 2 → Fin 2 → ℝ) (hd : discF x0 ≠ 0) (hdet : detF x0 ≠ 0) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun M : Fin 2 → Fin 2 → ℝ => gl2PrincipalChar (Matrix.of M)) x0 := by
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · -- elliptic: locally zero
    have hev : ∀ᶠ M in 𝓝 x0, discF M < 0 :=
      discF_smooth.continuous.continuousAt.eventually (eventually_lt_nhds hneg)
    have hc : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun _ : Fin 2 → Fin 2 → ℝ => (0 : ℝ)) x0 :=
      contDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [hev] with M hM
    show gl2PrincipalChar (Matrix.of M) = 0
    unfold gl2PrincipalChar
    rw [discF_eq, if_neg (by linarith)]
  · -- hyperbolic
    have hev : ∀ᶠ M in 𝓝 x0, 0 < discF M :=
      discF_smooth.continuous.continuousAt.eventually (eventually_gt_nhds hpos)
    obtain ⟨σ, hσ, hσabs⟩ : ∃ σ : ℝ, 0 < σ * detF x0 ∧
        ∀ y : ℝ, 0 < σ * y → |y| = σ * y := by
      rcases lt_or_gt_of_ne hdet with hn | hp
      · refine ⟨-1, by linarith, fun y hy => ?_⟩
        rw [abs_of_neg (by linarith)]
        ring
      · refine ⟨1, by linarith, fun y hy => ?_⟩
        rw [abs_of_pos (by linarith)]
        ring
    have h0 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) detF x0 := detF_smooth.contDiffAt
    have hev2 : ∀ᶠ M in 𝓝 x0, 0 < σ * detF M :=
      (continuousAt_const.mul h0.continuousAt).eventually (eventually_gt_nhds hσ)
    have hS : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
        (fun M : Fin 2 → Fin 2 → ℝ => 2 * Real.sqrt (σ * detF M) / Real.sqrt (discF M)) x0 := by
      have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun M : Fin 2 → Fin 2 → ℝ => σ * detF M) x0 :=
        contDiffAt_const.mul h0
      have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
          (fun M : Fin 2 → Fin 2 → ℝ => 2 * Real.sqrt (σ * detF M)) x0 :=
        contDiffAt_const.mul (h1.sqrt hσ.ne')
      have h3 : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
          (fun M : Fin 2 → Fin 2 → ℝ => Real.sqrt (discF M)) x0 :=
        (discF_smooth.contDiffAt (x := x0)).sqrt hpos.ne'
      exact h2.div h3 (Real.sqrt_pos.mpr hpos).ne'
    apply hS.congr_of_eventuallyEq
    filter_upwards [hev, hev2] with M hM hM2
    show gl2PrincipalChar (Matrix.of M) = 2 * Real.sqrt (σ * detF M) / Real.sqrt (discF M)
    unfold gl2PrincipalChar
    rw [discF_eq, detF_eq, if_pos hM, hσabs _ hM2]

theorem char_smooth (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) (hg : g ∈ gl2Reg) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun M : Fin 2 → Fin 2 → ℝ => gl2PrincipalChar (Matrix.of M)) g.val :=
  char_smooth' g.val (fun h => hg ((discF_eq g.val).trans h))
    (fun h => det_ne_zero g ((detF_eq g.val).trans h))

theorem char_cont (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) (hg : g ∈ gl2Reg) :
    ContinuousAt (fun x : Matrix.GeneralLinearGroup (Fin 2) ℝ => gl2PrincipalChar x.val) g := by
  have h1 : ContinuousAt (fun M : Fin 2 → Fin 2 → ℝ => gl2PrincipalChar (Matrix.of M)) g.val :=
    (char_smooth g hg).continuousAt
  have h2 : ContinuousAt (fun x : Matrix.GeneralLinearGroup (Fin 2) ℝ =>
      (x.val : Fin 2 → Fin 2 → ℝ)) g :=
    (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℝ)).continuousAt
  exact h1.comp h2

/-! ## Blow-up at `-I` -/

/-- The path `t ↦ -diag(1, 1 + t²)`. -/
noncomputable def qP (t : ℝ) : Matrix.GeneralLinearGroup (Fin 2) ℝ := negId 2 * dU t

theorem qP_cont : Continuous qP := continuous_const.mul dU_cont

theorem qP_zero : qP 0 = negId 2 := by
  unfold qP
  rw [dU_zero, mul_one]

theorem qP_val (t : ℝ) : (qP t).val = -Matrix.diagonal ![1, 1 + t ^ 2] := by
  unfold qP
  rw [Units.val_mul, negId_val, dU_val, neg_one_mul]

theorem qP_disc (t : ℝ) : gl2Disc (qP t).val = t ^ 4 := by
  rw [qP_val, disc_neg]
  unfold gl2Disc
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem qP_det (t : ℝ) : Matrix.det (qP t).val = 1 + t ^ 2 := by
  rw [qP_val, det_neg2, Matrix.det_fin_two]
  simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem qP_char (t : ℝ) (ht : t ≠ 0) :
    gl2PrincipalChar (qP t).val = 2 * Real.sqrt (1 + t ^ 2) / t ^ 2 := by
  unfold gl2PrincipalChar
  have h4 : (0 : ℝ) < t ^ 4 := by positivity
  rw [qP_disc, qP_det, if_pos h4, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]
  have e : t ^ 4 = (t ^ 2) ^ 2 := by ring
  rw [e, Real.sqrt_sq (by positivity)]

theorem char_negId : gl2PrincipalChar (negId 2).val = 0 := by
  unfold gl2PrincipalChar
  rw [disc_negId, if_neg (lt_irrefl 0)]

theorem blowup :
    ∀ U ∈ nhds (negId 2), ∀ M : ℝ, ∃ g ∈ U ∩ gl2Reg, M < gl2PrincipalChar g.val := by
  intro U hU M
  have hpre : qP ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    apply qP_cont.continuousAt.preimage_mem_nhds
    rw [qP_zero]
    exact hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hM1 : (0 : ℝ) < |M| + 1 := by positivity
  obtain ⟨t, ht0, htε, ht1, htM⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ t ≤ 1 ∧ (|M| + 1) * t ≤ 1 := by
    refine ⟨min (ε / 2) (1 / (|M| + 1)), lt_min (by linarith) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_, ?_⟩
    · refine le_trans (min_le_right _ _) ?_
      rw [div_le_one hM1]
      linarith [abs_nonneg M]
    · have h := min_le_right (ε / 2) (1 / (|M| + 1))
      rw [le_div_iff₀ hM1] at h
      linarith
  have htU : qP t ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith, htε⟩
  refine ⟨qP t, ⟨htU, ?_⟩, ?_⟩
  · show gl2Disc (qP t).val ≠ 0
    rw [qP_disc]
    positivity
  · rw [qP_char t ht0.ne', lt_div_iff₀ (by positivity)]
    have hs : 1 ≤ Real.sqrt (1 + t ^ 2) := by
      have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + t ^ 2 by nlinarith)
      rwa [Real.sqrt_one] at h
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 (le_abs_self M)),
      mul_nonneg (abs_nonneg M) (mul_nonneg ht0.le (sub_nonneg.2 ht1))]

theorem not_cont :
    ¬ ContinuousAt (fun x : Matrix.GeneralLinearGroup (Fin 2) ℝ => gl2PrincipalChar x.val)
      (negId 2) := by
  intro hc
  have h01 : gl2PrincipalChar (negId 2).val < 1 := by
    rw [char_negId]
    norm_num
  have hev : ∀ᶠ x in 𝓝 (negId 2), gl2PrincipalChar x.val < 1 :=
    hc.eventually (eventually_lt_nhds h01)
  obtain ⟨g, ⟨hgU, _⟩, hlt⟩ := blowup _ hev 1
  have : gl2PrincipalChar g.val < 1 := hgU
  linarith

theorem no_ext :
    ∀ (f : Matrix.GeneralLinearGroup (Fin 2) ℝ → ℝ),
      ContinuousAt f (negId 2) →
      ∀ U ∈ nhds (negId 2), ∃ g ∈ U ∩ gl2Reg, f g ≠ gl2PrincipalChar g.val := by
  intro f hf U hU
  have hev : ∀ᶠ x in 𝓝 (negId 2), f x < f (negId 2) + 1 :=
    hf.eventually (eventually_lt_nhds (lt_add_one _))
  obtain ⟨g, ⟨⟨hgU, hgf⟩, hgr⟩, hlt⟩ := blowup _ (Filter.inter_mem hU hev) (f (negId 2) + 1)
  refine ⟨g, ⟨hgU, hgr⟩, ?_⟩
  have : f g < f (negId 2) + 1 := hgf
  intro heq
  linarith

end OMA.S_mo_460169.Proof

open OMA.S_mo_460169.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_460169.main :=
  ⟨part1, part2, ⟨char_conj, char_neg, fun g hg => ⟨char_smooth g hg, char_cont g hg⟩⟩,
    ⟨blowup, not_cont, no_ext⟩⟩
