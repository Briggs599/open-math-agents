import OMAStatements.S_mo_304878

open MeasureTheory Set Filter OMA.S_mo_304878

namespace OMA.P304878

lemma cube_eq (n : ℕ) (R : ℝ) :
    cube n R = Set.univ.pi (fun _ : Fin n => Icc (-R) R) := (Set.pi_univ_Icc _ _).symm

lemma cube_compact (n : ℕ) (R : ℝ) : IsCompact (cube n R) := isCompact_Icc

lemma cube_meas (n : ℕ) (R : ℝ) : MeasurableSet (cube n R) := measurableSet_Icc

lemma intOn {n : ℕ} {f : Space n → ℝ} (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (cube n R) := hf.continuousOn.integrableOn_compact (cube_compact n R)

lemma intOn1 {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntegrableOn f (Icc a b) := hf.continuousOn.integrableOn_compact isCompact_Icc

/-- Fubini for product functions on the cube. -/
lemma int_prod {n : ℕ} (f : Fin n → ℝ → ℝ) (R : ℝ) :
    ∫ x in cube n R, ∏ j, f j (x j) = ∏ j, ∫ t in Icc (-R) R, f j t := by
  rw [cube_eq, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun j t => f j t)

lemma int_Icc_const (a b k : ℝ) (hab : a ≤ b) : ∫ _ in Icc a b, k = (b - a) * k := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const, smul_eq_mul]

/-- Partial derivatives of a product of one-variable functions. -/
lemma partial_prod {n : ℕ} (f : Fin n → ℝ → ℝ) (hf : ∀ j, Differentiable ℝ (f j))
    (x : Space n) (i : Fin n) :
    fderiv ℝ (fun y : Space n => ∏ j, f j (y j)) x (Pi.single i 1) =
      deriv (f i) (x i) * ∏ j ∈ Finset.univ.erase i, f j (x j) := by
  classical
  have hg : ∀ j ∈ (Finset.univ : Finset (Fin n)), HasFDerivAt (fun y : Space n => f j (y j))
      (deriv (f j) (x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
    fun j _ => ((hf j (x j)).hasDerivAt).comp_hasFDerivAt x (hasFDerivAt_apply j x)
  have h := HasFDerivAt.finsetProd hg
  have h2 : fderiv ℝ (fun y : Space n => ∏ j, f j (y j)) x =
      ∑ j ∈ Finset.univ, (∏ k ∈ Finset.univ.erase j, f k (x k)) •
        (deriv (f j) (x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) :=
    h.fderiv
  rw [h2, ContinuousLinearMap.sum_apply, Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji
    simp [Pi.single_apply, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma cont_partial {n : ℕ} {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) :
    Continuous (fun x => fderiv ℝ u x (Pi.single i 1)) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma cont_kin {n : ℕ} {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (fun x => ∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2) :=
  continuous_finset_sum _ fun i _ => (cont_partial hu i).pow 2

lemma cont_integrand {n : ℕ} {V : Space n → ℝ} (hV : Continuous V) {u : Space n → ℝ}
    (hu : ContDiff ℝ 1 u) :
    Continuous (fun x => (∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2) + V x * u x ^ 2) :=
  (cont_kin hu).add (hV.mul (hu.continuous.pow 2))

noncomputable def Q {n : ℕ} (R : ℝ) (V : Space n → ℝ) (u : Space n → ℝ) : ℝ :=
  ∫ x in cube n R, (∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2) + V x * u x ^ 2

noncomputable def M {n : ℕ} (R : ℝ) (u : Space n → ℝ) : ℝ := ∫ x in cube n R, u x ^ 2

lemma energy_def {n : ℕ} (R : ℝ) (V : Space n → ℝ) (B : (Space n → ℝ) → Prop) :
    energy R V B =
      sInf {e : ℝ | ∃ u, ContDiff ℝ 1 u ∧ B u ∧ 0 < M R u ∧ e = Q R V u / M R u} := rfl

lemma M_nonneg {n : ℕ} (R : ℝ) (u : Space n → ℝ) : 0 ≤ M R u :=
  setIntegral_nonneg (cube_meas n R) (fun x _ => sq_nonneg (u x))

lemma low {n : ℕ} {R : ℝ} {V : Space n → ℝ} (hV : Continuous V) {u : Space n → ℝ}
    (hu : ContDiff ℝ 1 u) (a : ℝ)
    (ha : ∀ x ∈ cube n R, a * u x ^ 2 ≤ V x * u x ^ 2) : a * M R u ≤ Q R V u := by
  unfold M Q
  rw [← integral_const_mul]
  apply setIntegral_mono_on (intOn (continuous_const.mul (hu.continuous.pow 2)) R)
    (intOn (cont_integrand hV hu) R) (cube_meas n R)
  intro x hx
  have h1 := ha x hx
  have h2 : 0 ≤ ∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  show a * u x ^ 2 ≤ (∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2) + V x * u x ^ 2
  linarith

lemma bdd {n : ℕ} {R : ℝ} {V : Space n → ℝ} (hV : Continuous V) (a : ℝ)
    (ha : ∀ x ∈ cube n R, a ≤ V x) (B : (Space n → ℝ) → Prop) :
    ∀ e ∈ {e : ℝ | ∃ u, ContDiff ℝ 1 u ∧ B u ∧ 0 < M R u ∧ e = Q R V u / M R u}, a ≤ e := by
  rintro e ⟨u, hu, -, hM, rfl⟩
  rw [le_div_iff₀ hM]
  exact low hV hu a (fun x hx => mul_le_mul_of_nonneg_right (ha x hx) (sq_nonneg _))

lemma exists_low {n : ℕ} {V : Space n → ℝ} (hV : Continuous V) (R : ℝ) :
    ∃ a, ∀ x ∈ cube n R, a ≤ V x := by
  obtain ⟨a, ha⟩ := (cube_compact n R).bddBelow_image hV.continuousOn
  exact ⟨a, fun x hx => ha ⟨x, hx, rfl⟩⟩

lemma energy_le {n : ℕ} {R : ℝ} {V : Space n → ℝ} (hV : Continuous V)
    {B : (Space n → ℝ) → Prop} {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) (hB : B u)
    (hM : 0 < M R u) : energy R V B ≤ Q R V u / M R u := by
  rw [energy_def]
  obtain ⟨a, ha⟩ := exists_low hV R
  exact csInf_le ⟨a, bdd hV a ha B⟩ ⟨u, hu, hB, hM, rfl⟩

lemma energy_le' {n : ℕ} {R : ℝ} {V : Space n → ℝ} (hV : Continuous V)
    {B : (Space n → ℝ) → Prop} {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) (hB : B u)
    (hM : 0 < M R u) : energy R V B * M R u ≤ Q R V u :=
  (le_div_iff₀ hM).1 (energy_le hV hu hB hM)

lemma le_energy {n : ℕ} {R : ℝ} {V : Space n → ℝ} {B : (Space n → ℝ) → Prop} (c : ℝ)
    (hne : ∃ u, ContDiff ℝ 1 u ∧ B u ∧ 0 < M R u)
    (h : ∀ u, ContDiff ℝ 1 u → B u → 0 < M R u → c * M R u ≤ Q R V u) :
    c ≤ energy R V B := by
  rw [energy_def]
  obtain ⟨u, hu, hB, hM⟩ := hne
  refine le_csInf ⟨Q R V u / M R u, u, hu, hB, hM, rfl⟩ ?_
  rintro e ⟨w, hw, hBw, hMw, rfl⟩
  rw [le_div_iff₀ hMw]
  exact h w hw hBw hMw

/-! ### The cosine product -/

noncomputable def th (R : ℝ) : ℝ := Real.pi / (2 * R)

lemma th_pos (R : ℝ) (hR : 0 < R) : 0 < th R := by
  unfold th; positivity

lemma th_mul (R : ℝ) (hR : 0 < R) : th R * R = Real.pi / 2 := by
  unfold th
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hR.ne']

lemma int_cos_sq (R : ℝ) (hR : 0 < R) :
    ∫ t in Icc (-R) R, Real.cos (th R * t) ^ 2 = R := by
  have hθ : th R ≠ 0 := (th_pos R hR).ne'
  have h1 : ∫ t in (-R)..R, Real.cos (th R * t) ^ 2 =
      (th R)⁻¹ • ∫ t in (th R * -R)..(th R * R), Real.cos t ^ 2 :=
    intervalIntegral.integral_comp_mul_left (fun t => Real.cos t ^ 2) hθ
  have h2 : th R * R = Real.pi / 2 := th_mul R hR
  have h3 : th R * -R = -(Real.pi / 2) := by rw [mul_neg, h2]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), h1,
    integral_cos_sq, h2, h3, Real.cos_neg, Real.cos_pi_div_two, smul_eq_mul]
  have h4 : (th R)⁻¹ = 2 * R / Real.pi := by
    unfold th; rw [inv_div]
  rw [h4]
  field_simp <;> ring

lemma int_sin_sq (R : ℝ) (hR : 0 < R) :
    ∫ t in Icc (-R) R, Real.sin (th R * t) ^ 2 = R := by
  have hθ : th R ≠ 0 := (th_pos R hR).ne'
  have h1 : ∫ t in (-R)..R, Real.sin (th R * t) ^ 2 =
      (th R)⁻¹ • ∫ t in (th R * -R)..(th R * R), Real.sin t ^ 2 :=
    intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2) hθ
  have h2 : th R * R = Real.pi / 2 := th_mul R hR
  have h3 : th R * -R = -(Real.pi / 2) := by rw [mul_neg, h2]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), h1,
    integral_sin_sq, h2, h3, Real.cos_neg, Real.cos_pi_div_two, smul_eq_mul]
  have h4 : (th R)⁻¹ = 2 * R / Real.pi := by
    unfold th; rw [inv_div]
  rw [h4]
  field_simp <;> ring

noncomputable def u0 (n : ℕ) (R : ℝ) (x : Space n) : ℝ := ∏ j, Real.cos (th R * x j)

lemma hasDerivAt_cos_th (R t : ℝ) :
    HasDerivAt (fun s => Real.cos (th R * s)) (-(Real.sin (th R * t)) * th R) t := by
  have := ((hasDerivAt_id t).const_mul (th R)).cos
  simpa using this

lemma u0_cd {n : ℕ} (R : ℝ) : ContDiff ℝ 1 (u0 n R) := by
  unfold u0
  apply contDiff_prod
  intro j _
  exact (contDiff_const.mul (contDiff_apply ℝ ℝ j)).cos

lemma u0_dir {n : ℕ} (R : ℝ) (hR : 0 < R) : dirichlet R (u0 n R) := by
  intro x _ hx
  obtain ⟨i, hi⟩ := hx
  show ∏ j, Real.cos (th R * x j) = 0
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with h | h <;> rw [h]
  · rw [mul_neg, th_mul R hR, Real.cos_neg, Real.cos_pi_div_two]
  · rw [th_mul R hR, Real.cos_pi_div_two]

lemma u0_sq_le_one {n : ℕ} (R : ℝ) (x : Space n) : u0 n R x ^ 2 ≤ 1 := by
  unfold u0
  rw [← Finset.prod_pow]
  apply Finset.prod_le_one
  · intro j _; exact sq_nonneg _
  · intro j _; exact Real.cos_sq_le_one _

lemma M_u0 {n : ℕ} (R : ℝ) (hR : 0 < R) : M R (u0 n R) = R ^ n := by
  unfold M u0
  simp_rw [← Finset.prod_pow]
  rw [int_prod (fun _ t => Real.cos (th R * t) ^ 2) R]
  simp only [int_cos_sq R hR, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma partial_u0_sq {n : ℕ} (R : ℝ) (x : Space n) (i : Fin n) :
    (fderiv ℝ (u0 n R) x (Pi.single i 1)) ^ 2 =
      th R ^ 2 * ∏ j, (if j = i then Real.sin (th R * x j) ^ 2
        else Real.cos (th R * x j) ^ 2) := by
  classical
  have hd : ∀ _j : Fin n, Differentiable ℝ (fun t => Real.cos (th R * t)) :=
    fun _ t => (hasDerivAt_cos_th R t).differentiableAt
  have h := partial_prod (fun _ t => Real.cos (th R * t)) hd x i
  have h' : fderiv ℝ (u0 n R) x (Pi.single i 1) =
      deriv (fun t => Real.cos (th R * t)) (x i) *
        ∏ j ∈ Finset.univ.erase i, Real.cos (th R * x j) := h
  have e := Finset.mul_prod_erase Finset.univ
    (fun j => if j = i then Real.sin (th R * x j) ^ 2 else Real.cos (th R * x j) ^ 2)
    (Finset.mem_univ i)
  simp only [if_pos] at e
  rw [h', (hasDerivAt_cos_th R (x i)).deriv, ← e]
  have hp : ∏ j ∈ Finset.univ.erase i,
      (if j = i then Real.sin (th R * x j) ^ 2 else Real.cos (th R * x j) ^ 2) =
      (∏ j ∈ Finset.univ.erase i, Real.cos (th R * x j)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))
  rw [hp]
  ring

lemma cont_hh {n : ℕ} (R : ℝ) (i j : Fin n) :
    Continuous (fun x : Space n => if j = i then Real.sin (th R * x j) ^ 2
      else Real.cos (th R * x j) ^ 2) := by
  by_cases h : j = i
  · simp only [if_pos h]; fun_prop
  · simp only [if_neg h]; fun_prop

lemma int_hh {n : ℕ} (R : ℝ) (hR : 0 < R) (i : Fin n) :
    ∫ x in cube n R, ∏ j, (if j = i then Real.sin (th R * x j) ^ 2
      else Real.cos (th R * x j) ^ 2) = R ^ n := by
  have e := int_prod (n := n)
    (fun j t => if j = i then Real.sin (th R * t) ^ 2 else Real.cos (th R * t) ^ 2) R
  rw [e]
  have h1 : ∀ j : Fin n, ∫ t in Icc (-R) R,
      (if j = i then Real.sin (th R * t) ^ 2 else Real.cos (th R * t) ^ 2) = R := by
    intro j
    by_cases h : j = i
    · simp only [if_pos h]; exact int_sin_sq R hR
    · simp only [if_neg h]; exact int_cos_sq R hR
  rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

lemma kin_u0 {n : ℕ} (R : ℝ) (hR : 0 < R) :
    ∫ x in cube n R, ∑ i : Fin n, (fderiv ℝ (u0 n R) x (Pi.single i 1)) ^ 2 =
      n * th R ^ 2 * R ^ n := by
  simp_rw [partial_u0_sq]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, int_hh R hR]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro i _
    exact intOn (continuous_const.mul
      (continuous_finset_prod _ fun j _ => cont_hh R i j)) R

/-! ### Parts 1 and 2 -/

lemma dir_per {n : ℕ} {R : ℝ} {u : Space n → ℝ} (hu : dirichlet R u) : periodic R u := by
  intro x hx i hi
  have hRR : -R ≤ R := by
    have h1 : -R ≤ x i := hx.1 i
    have h2 : x i ≤ R := hx.2 i
    linarith
  have hmem : Function.update x i R ∈ cube n R := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        exact hRR
      · rw [Function.update_of_ne hj]
        exact hx.1 j
    · by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, le_refl]
      · rw [Function.update_of_ne hj]
        exact hx.2 j
  rw [hu _ hmem ⟨i, Or.inr (by simp)⟩, hu x hx ⟨i, Or.inl hi⟩]

lemma M_u0_pos {n : ℕ} (R : ℝ) (hR : 0 < R) : 0 < M R (u0 n R) := by
  rw [M_u0 R hR]; positivity

lemma part1 {n : ℕ} {R : ℝ} {V : Space n → ℝ} (hV : Continuous V) (hR : 0 < R) :
    energy R V (fun _ => True) ≤ energy R V (periodic R) ∧
      energy R V (periodic R) ≤ energy R V (dirichlet R) := by
  obtain ⟨a, ha⟩ := exists_low hV R
  constructor
  · rw [energy_def, energy_def]
    apply csInf_le_csInf ⟨a, bdd hV a ha _⟩
    · exact ⟨_, u0 n R, u0_cd R, dir_per (u0_dir R hR), M_u0_pos R hR, rfl⟩
    · rintro e ⟨u, hu, -, hM, rfl⟩
      exact ⟨u, hu, trivial, hM, rfl⟩
  · rw [energy_def, energy_def]
    apply csInf_le_csInf ⟨a, bdd hV a ha _⟩
    · exact ⟨_, u0 n R, u0_cd R, u0_dir R hR, M_u0_pos R hR, rfl⟩
    · rintro e ⟨u, hu, hB, hM, rfl⟩
      exact ⟨u, hu, dir_per hB, hM, rfl⟩

lemma neumann_ge {n : ℕ} {R : ℝ} {V : Space n → ℝ} (hV : Continuous V) (hR : 0 < R) (a : ℝ)
    (ha : ∀ x ∈ cube n R, a ≤ V x) : a ≤ energy R V (fun _ => True) :=
  le_energy a ⟨u0 n R, u0_cd R, trivial, M_u0_pos R hR⟩
    (fun u hu _ _ => low hV hu a (fun x hx => mul_le_mul_of_nonneg_right (ha x hx) (sq_nonneg _)))

lemma part2a {n : ℕ} {R : ℝ} {V : Space n → ℝ} (hV : Continuous V) (hR : 0 < R) (a b : ℝ)
    (hab : ∀ x ∈ cube n R, a ≤ V x ∧ V x ≤ b) :
    energy R V (periodic R) - energy R V (fun _ => True) ≤ b - a := by
  have hu1 : ContDiff ℝ 1 (fun _ : Space n => (1 : ℝ)) := contDiff_const
  have hper : periodic R (fun _ : Space n => (1 : ℝ)) := fun _ _ _ _ => rfl
  have hM1 : 0 < M R (fun _ : Space n => (1 : ℝ)) := by
    refine lt_of_lt_of_le (M_u0_pos (n := n) R hR) ?_
    unfold M
    apply setIntegral_mono_on (intOn ((u0_cd R).continuous.pow 2) R)
      (intOn (by fun_prop) R) (cube_meas n R)
    intro x _
    simpa using u0_sq_le_one (n := n) R x
  have hQ1 : Q R V (fun _ : Space n => (1 : ℝ)) ≤ b * M R (fun _ : Space n => (1 : ℝ)) := by
    unfold Q M
    rw [← integral_const_mul]
    apply setIntegral_mono_on (intOn (cont_integrand hV hu1) R)
      (intOn (by fun_prop) R) (cube_meas n R)
    intro x hx
    have := (hab x hx).2
    simpa [fderiv_const_apply] using this
  have hP : energy R V (periodic R) ≤ b := by
    refine (energy_le hV hu1 hper hM1).trans ?_
    rw [div_le_iff₀ hM1]
    exact hQ1
  have hN := neumann_ge hV hR a (fun x hx => (hab x hx).1)
  linarith

lemma part2b {n : ℕ} {R : ℝ} {V : Space n → ℝ} (hV : Continuous V) (hR : 0 < R) (a b : ℝ)
    (hab : ∀ x ∈ cube n R, a ≤ V x ∧ V x ≤ b) :
    energy R V (dirichlet R) - energy R V (fun _ => True) ≤
      (n : ℝ) * (Real.pi / (2 * R)) ^ 2 + (b - a) := by
  have hQ : Q R V (u0 n R) ≤ n * th R ^ 2 * R ^ n + b * R ^ n := by
    unfold Q
    calc ∫ x in cube n R, (∑ i : Fin n, (fderiv ℝ (u0 n R) x (Pi.single i 1)) ^ 2) +
          V x * u0 n R x ^ 2
        ≤ ∫ x in cube n R, (∑ i : Fin n, (fderiv ℝ (u0 n R) x (Pi.single i 1)) ^ 2) +
          b * u0 n R x ^ 2 := by
          apply setIntegral_mono_on (intOn (cont_integrand hV (u0_cd R)) R)
            (intOn (cont_integrand (V := fun _ => b) continuous_const (u0_cd R)) R) (cube_meas n R)
          intro x hx
          have h1 := (hab x hx).2
          have h2 := sq_nonneg (u0 n R x)
          nlinarith
      _ = n * th R ^ 2 * R ^ n + b * R ^ n := by
          rw [integral_add (intOn (cont_kin (u0_cd R)) R)
            (intOn (f := fun x => b * u0 n R x ^ 2)
              (continuous_const.mul ((u0_cd R).continuous.pow 2)) R),
            integral_const_mul, kin_u0 R hR]
          have := M_u0 (n := n) R hR
          unfold M at this
          rw [this]
  have hD : energy R V (dirichlet R) ≤ n * th R ^ 2 + b := by
    refine (energy_le hV (u0_cd R) (u0_dir R hR) (M_u0_pos R hR)).trans ?_
    rw [M_u0 R hR, div_le_iff₀ (by positivity)]
    linarith
  have hN := neumann_ge hV hR a (fun x hx => (hab x hx).1)
  have hth : th R = Real.pi / (2 * R) := rfl
  rw [← hth]
  linarith

end OMA.P304878

namespace OMA.P304878

/-! ### Part 3: a one-dimensional bump and the localisation -/

noncomputable def φb : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def ψ : ℝ → ℝ := φb

lemma ψ_cd : ContDiff ℝ 1 ψ := φb.contDiff

lemma ψ_diff : Differentiable ℝ ψ := ψ_cd.differentiable one_ne_zero

lemma ψ_one {t : ℝ} (h : |t| ≤ 1 / 2) : ψ t = 1 := by
  apply φb.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact h

lemma ψ_zero {t : ℝ} (h : 1 ≤ |t|) : ψ t = 0 := by
  apply φb.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  exact h

lemma ψ_nonneg (t : ℝ) : 0 ≤ ψ t := φb.nonneg

lemma ψ_le_one (t : ℝ) : ψ t ≤ 1 := φb.le_one

lemma ψ_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv ψ t| ≤ C := by
  obtain ⟨C, hC⟩ := (ψ_cd.continuous_deriv le_rfl).bounded_above_of_compact_support
    (φb.hasCompactSupport.deriv)
  refine ⟨C, le_trans (norm_nonneg _) (hC 0), fun t => ?_⟩
  have := hC t
  rwa [Real.norm_eq_abs] at this

noncomputable def Mψ : ℝ := Classical.choose ψ_deriv_bound

lemma Mψ_nonneg : 0 ≤ Mψ := (Classical.choose_spec ψ_deriv_bound).1

lemma Mψ_bound (t : ℝ) : |deriv ψ t| ≤ Mψ := (Classical.choose_spec ψ_deriv_bound).2 t

lemma ψ_deriv_zero {t : ℝ} (ht : 1 < |t|) : deriv ψ t = 0 := by
  have h : ψ =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
    exact ψ_zero (le_of_lt hs)
  rw [h.deriv_eq]
  simp

/-- The rescaled bump `t ↦ ψ ((t - c) / ρ)`. -/
noncomputable def af (c ρ : ℝ) (t : ℝ) : ℝ := ψ ((t - c) / ρ)

lemma af_hasDeriv (c ρ t : ℝ) :
    HasDerivAt (af c ρ) (deriv ψ ((t - c) / ρ) * (1 / ρ)) t := by
  have h1 : HasDerivAt (fun s => (s - c) / ρ) (1 / ρ) t :=
    ((hasDerivAt_id t).sub_const c).div_const ρ
  exact (ψ_diff ((t - c) / ρ)).hasDerivAt.comp t h1

lemma af_cd (c ρ : ℝ) : ContDiff ℝ 1 (af c ρ) :=
  ψ_cd.comp ((contDiff_id.sub contDiff_const).div_const ρ)

lemma af_diff (c ρ : ℝ) : Differentiable ℝ (af c ρ) := (af_cd c ρ).differentiable one_ne_zero

lemma absdivρ {a ρ : ℝ} (hρ : 0 < ρ) : |a / ρ| = |a| / ρ := by
  rw [abs_div, abs_of_pos hρ]

lemma af_zero {c ρ t : ℝ} (hρ : 0 < ρ) (h : ρ ≤ |t - c|) : af c ρ t = 0 := by
  apply ψ_zero
  rw [absdivρ hρ, le_div_iff₀ hρ, one_mul]
  exact h

lemma af_one {c ρ t : ℝ} (hρ : 0 < ρ) (h : |t - c| ≤ ρ / 2) : af c ρ t = 1 := by
  apply ψ_one
  rw [absdivρ hρ, div_le_iff₀ hρ]
  linarith

lemma af_nonneg (c ρ t : ℝ) : 0 ≤ af c ρ t := ψ_nonneg _

lemma af_le_one (c ρ t : ℝ) : af c ρ t ≤ 1 := ψ_le_one _

lemma af_deriv (c ρ t : ℝ) : deriv (af c ρ) t = deriv ψ ((t - c) / ρ) * (1 / ρ) :=
  (af_hasDeriv c ρ t).deriv

lemma af_deriv_bound {c ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : |deriv (af c ρ) t| ≤ Mψ / ρ := by
  rw [af_deriv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ρ)]
  have := Mψ_bound ((t - c) / ρ)
  calc |deriv ψ ((t - c) / ρ)| * (1 / ρ) ≤ Mψ * (1 / ρ) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = Mψ / ρ := by ring

lemma af_deriv_zero {c ρ t : ℝ} (hρ : 0 < ρ) (h : ρ < |t - c|) : deriv (af c ρ) t = 0 := by
  rw [af_deriv, ψ_deriv_zero, zero_mul]
  rw [absdivρ hρ, lt_div_iff₀ hρ, one_mul]
  exact h

lemma af_sq_cont (c ρ : ℝ) : Continuous (fun t => af c ρ t ^ 2) :=
  (af_cd c ρ).continuous.pow 2

lemma af_dsq_cont (c ρ : ℝ) : Continuous (fun t => deriv (af c ρ) t ^ 2) :=
  ((af_cd c ρ).continuous_deriv le_rfl).pow 2

/-- Lower bound for the one-dimensional mass of the bump. -/
lemma af_mass {c ρ R : ℝ} (hρ : 0 < ρ) (h1 : -R ≤ c - ρ) (h2 : c + ρ ≤ R) :
    ρ ≤ ∫ t in Icc (-R) R, af c ρ t ^ 2 := by
  have hsub : Icc (c - ρ / 2) (c + ρ / 2) ⊆ Icc (-R) R := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hle := setIntegral_mono_set (μ := volume) (intOn1 (af_sq_cont c ρ) (-R) R)
    (ae_of_all _ (fun t => sq_nonneg (af c ρ t))) hsub.eventuallyLE
  have heq : ∫ t in Icc (c - ρ / 2) (c + ρ / 2), af c ρ t ^ 2 =
      ∫ _ in Icc (c - ρ / 2) (c + ρ / 2), (1 : ℝ) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have : |t - c| ≤ ρ / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [af_one hρ this, one_pow]
  rw [heq, int_Icc_const (c - ρ / 2) (c + ρ / 2) 1 (by linarith)] at hle
  linarith

/-- Upper bound for the one-dimensional kinetic energy of the bump. -/
lemma af_kin {c ρ R : ℝ} (hρ : 0 < ρ) (h1 : -R ≤ c - ρ) (h2 : c + ρ ≤ R) :
    ∫ t in Icc (-R) R, deriv (af c ρ) t ^ 2 ≤ 2 * Mψ ^ 2 / ρ := by
  have hsub : Icc (c - ρ) (c + ρ) ⊆ Icc (-R) R := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heq : ∫ t in Icc (-R) R, deriv (af c ρ) t ^ 2 =
      ∫ t in Icc (c - ρ) (c + ρ), deriv (af c ρ) t ^ 2 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub
    intro t ht
    have hn : ¬ (c - ρ ≤ t ∧ t ≤ c + ρ) := ht.2
    have : ρ < |t - c| := by
      by_cases h : c - ρ ≤ t
      · have : c + ρ < t := by
          by_contra h'
          exact hn ⟨h, not_lt.1 h'⟩
        exact lt_of_lt_of_le (by linarith) (le_abs_self (t - c))
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs (t - c))
    rw [af_deriv_zero hρ this]
    ring
  rw [heq]
  have hb : ∀ t ∈ Icc (c - ρ) (c + ρ), deriv (af c ρ) t ^ 2 ≤ (Mψ / ρ) ^ 2 := by
    intro t _
    have hd := af_deriv_bound (c := c) hρ t
    exact sq_le_sq' (by linarith [(abs_le.1 hd).1]) (abs_le.1 hd).2
  calc ∫ t in Icc (c - ρ) (c + ρ), deriv (af c ρ) t ^ 2
      ≤ ∫ _ in Icc (c - ρ) (c + ρ), (Mψ / ρ) ^ 2 :=
        setIntegral_mono_on (intOn1 (af_dsq_cont c ρ) _ _) (intOn1 continuous_const _ _)
          measurableSet_Icc hb
    _ = 2 * Mψ ^ 2 / ρ := by
        rw [int_Icc_const (c - ρ) (c + ρ) ((Mψ / ρ) ^ 2) (by linarith)]
        field_simp
        try ring

lemma af_kin_mass {c ρ R : ℝ} (hρ : 0 < ρ) (h1 : -R ≤ c - ρ) (h2 : c + ρ ≤ R) :
    ∫ t in Icc (-R) R, deriv (af c ρ) t ^ 2 ≤
      (2 * Mψ ^ 2 / ρ ^ 2) * ∫ t in Icc (-R) R, af c ρ t ^ 2 := by
  have hA := af_mass hρ h1 h2
  have hB := af_kin hρ h1 h2
  have hk : 0 ≤ 2 * Mψ ^ 2 / ρ ^ 2 := by positivity
  calc ∫ t in Icc (-R) R, deriv (af c ρ) t ^ 2 ≤ 2 * Mψ ^ 2 / ρ := hB
    _ = (2 * Mψ ^ 2 / ρ ^ 2) * ρ := by
        field_simp
        try ring
    _ ≤ (2 * Mψ ^ 2 / ρ ^ 2) * ∫ t in Icc (-R) R, af c ρ t ^ 2 :=
        mul_le_mul_of_nonneg_left hA hk

/-! ### Products of bumps -/

noncomputable def pw {n : ℕ} (c : Fin n → ℝ) (ρ : ℝ) (x : Space n) : ℝ :=
  ∏ j, af (c j) ρ (x j)

lemma pw_cd {n : ℕ} (c : Fin n → ℝ) (ρ : ℝ) : ContDiff ℝ 1 (pw c ρ) := by
  unfold pw
  apply contDiff_prod
  intro j _
  exact (af_cd (c j) ρ).comp (contDiff_apply ℝ ℝ j)

lemma pw_partial_sq {n : ℕ} (c : Fin n → ℝ) (ρ : ℝ) (x : Space n) (i : Fin n) :
    (fderiv ℝ (pw c ρ) x (Pi.single i 1)) ^ 2 =
      ∏ j, (if j = i then deriv (af (c j) ρ) (x j) ^ 2 else af (c j) ρ (x j) ^ 2) := by
  classical
  have h := partial_prod (fun j => af (c j) ρ) (fun j => af_diff (c j) ρ) x i
  have h' : fderiv ℝ (pw c ρ) x (Pi.single i 1) =
      deriv (af (c i) ρ) (x i) * ∏ j ∈ Finset.univ.erase i, af (c j) ρ (x j) := h
  have e := Finset.mul_prod_erase Finset.univ
    (fun j => if j = i then deriv (af (c j) ρ) (x j) ^ 2 else af (c j) ρ (x j) ^ 2)
    (Finset.mem_univ i)
  simp only [if_pos] at e
  rw [h', ← e]
  have hp : ∏ j ∈ Finset.univ.erase i,
      (if j = i then deriv (af (c j) ρ) (x j) ^ 2 else af (c j) ρ (x j) ^ 2) =
      (∏ j ∈ Finset.univ.erase i, af (c j) ρ (x j)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))
  rw [hp]
  ring

lemma kk_cont {n : ℕ} (c : Fin n → ℝ) (ρ : ℝ) (i j : Fin n) :
    Continuous (fun x : Space n => if j = i then deriv (af (c j) ρ) (x j) ^ 2
      else af (c j) ρ (x j) ^ 2) := by
  by_cases h : j = i
  · simp only [if_pos h]
    exact (af_dsq_cont (c j) ρ).comp (continuous_apply j)
  · simp only [if_neg h]
    exact (af_sq_cont (c j) ρ).comp (continuous_apply j)

lemma pw_M {n : ℕ} (c : Fin n → ℝ) (ρ R : ℝ) :
    M R (pw c ρ) = ∏ j, ∫ t in Icc (-R) R, af (c j) ρ t ^ 2 := by
  unfold M pw
  simp_rw [← Finset.prod_pow]
  rw [int_prod (fun j t => af (c j) ρ t ^ 2) R]

lemma pw_kin_i {n : ℕ} (c : Fin n → ℝ) {ρ R : ℝ} (hρ : 0 < ρ)
    (hc : ∀ j, -R ≤ c j - ρ ∧ c j + ρ ≤ R) (i : Fin n) :
    ∫ x in cube n R, (fderiv ℝ (pw c ρ) x (Pi.single i 1)) ^ 2 ≤
      (2 * Mψ ^ 2 / ρ ^ 2) * M R (pw c ρ) := by
  classical
  simp_rw [pw_partial_sq]
  have e := int_prod (n := n)
    (fun j t => if j = i then deriv (af (c j) ρ) t ^ 2 else af (c j) ρ t ^ 2) R
  rw [e, pw_M]
  have e1 := Finset.mul_prod_erase Finset.univ
    (fun j => ∫ t in Icc (-R) R,
      (if j = i then deriv (af (c j) ρ) t ^ 2 else af (c j) ρ t ^ 2))
    (Finset.mem_univ i)
  have e2 := Finset.mul_prod_erase Finset.univ
    (fun j => ∫ t in Icc (-R) R, af (c j) ρ t ^ 2) (Finset.mem_univ i)
  rw [← e1, ← e2]
  simp only [if_pos]
  have hp : ∏ j ∈ Finset.univ.erase i, ∫ t in Icc (-R) R,
      (if j = i then deriv (af (c j) ρ) t ^ 2 else af (c j) ρ t ^ 2) =
      ∏ j ∈ Finset.univ.erase i, ∫ t in Icc (-R) R, af (c j) ρ t ^ 2 := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [if_neg (Finset.ne_of_mem_erase hj)]
  rw [hp]
  have hP : 0 ≤ ∏ j ∈ Finset.univ.erase i, ∫ t in Icc (-R) R, af (c j) ρ t ^ 2 :=
    Finset.prod_nonneg (fun j _ =>
      setIntegral_nonneg measurableSet_Icc (fun t _ => sq_nonneg _))
  have hk := af_kin_mass (c := c i) hρ (hc i).1 (hc i).2
  calc (∫ t in Icc (-R) R, deriv (af (c i) ρ) t ^ 2) *
        ∏ j ∈ Finset.univ.erase i, ∫ t in Icc (-R) R, af (c j) ρ t ^ 2
      ≤ ((2 * Mψ ^ 2 / ρ ^ 2) * ∫ t in Icc (-R) R, af (c i) ρ t ^ 2) *
        ∏ j ∈ Finset.univ.erase i, ∫ t in Icc (-R) R, af (c j) ρ t ^ 2 :=
        mul_le_mul_of_nonneg_right hk hP
    _ = _ := by ring

lemma pw_M_pos {n : ℕ} (c : Fin n → ℝ) {ρ R : ℝ} (hρ : 0 < ρ)
    (hc : ∀ j, -R ≤ c j - ρ ∧ c j + ρ ≤ R) : 0 < M R (pw c ρ) := by
  rw [pw_M]
  apply Finset.prod_pos
  intro j _
  exact lt_of_lt_of_le hρ (af_mass hρ (hc j).1 (hc j).2)

/-! ### The far bump: Dirichlet energy is at most `L + ε + O(R⁻²)` -/

noncomputable def cc {n : ℕ} (R : ℝ) (j : Fin n) : ℝ := if (j : ℕ) = 0 then R / 2 else 0

lemma cc_ok {n : ℕ} {R : ℝ} (hR : 0 < R) (j : Fin n) :
    -R ≤ cc R j - R / 4 ∧ cc R j + R / 4 ≤ R := by
  unfold cc
  split_ifs <;> constructor <;> linarith

lemma pw_dir {n : ℕ} {R : ℝ} (hR : 0 < R) : dirichlet R (pw (n := n) (cc R) (R / 4)) := by
  intro x _ hx
  obtain ⟨i, hi⟩ := hx
  show ∏ j, af (cc R j) (R / 4) (x j) = 0
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply af_zero (by positivity)
  unfold cc
  rcases hi with h | h <;> rw [h] <;> split_ifs
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (le_abs_self _)

lemma dirichlet_upper {n : ℕ} (hn : 0 < n) {R ε L : ℝ} {V : Space n → ℝ} (hV : Continuous V)
    (hR : 0 < R) (hfar : ∀ x : Space n, R / 4 < ‖x‖ → |V x - L| < ε) :
    energy R V (dirichlet R) ≤ L + ε + n * (2 * Mψ ^ 2 / (R / 4) ^ 2) := by
  have hρ : 0 < R / 4 := by positivity
  set w := pw (n := n) (cc R) (R / 4) with hw
  have hwcd : ContDiff ℝ 1 w := pw_cd _ _
  have hMw : 0 < M R w := pw_M_pos _ hρ (cc_ok hR)
  have hkin : ∫ x in cube n R, ∑ i : Fin n, (fderiv ℝ w x (Pi.single i 1)) ^ 2 ≤
      n * (2 * Mψ ^ 2 / (R / 4) ^ 2) * M R w := by
    rw [integral_finsetSum]
    · calc ∑ i : Fin n, ∫ x in cube n R, (fderiv ℝ w x (Pi.single i 1)) ^ 2
          ≤ ∑ _i : Fin n, (2 * Mψ ^ 2 / (R / 4) ^ 2) * M R w :=
            Finset.sum_le_sum (fun i _ => pw_kin_i _ hρ (cc_ok hR) i)
        _ = n * (2 * Mψ ^ 2 / (R / 4) ^ 2) * M R w := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    · intro i _
      exact intOn ((cont_partial hwcd i).pow 2) R
  have hpot : ∀ x ∈ cube n R, V x * w x ^ 2 ≤ (L + ε) * w x ^ 2 := by
    intro x _
    by_cases h0 : w x = 0
    · rw [h0]; simp
    · have hne : af (cc R (⟨0, hn⟩ : Fin n)) (R / 4) (x ⟨0, hn⟩) ≠ 0 := by
        intro hz
        apply h0
        show ∏ j, af (cc R j) (R / 4) (x j) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ _) hz
      have hlt : |x ⟨0, hn⟩ - R / 2| < R / 4 := by
        by_contra hc
        apply hne
        apply af_zero hρ
        have : cc R (⟨0, hn⟩ : Fin n) = R / 2 := by unfold cc; simp
        rw [this]
        exact not_lt.1 hc
      have hx0 : R / 4 < x ⟨0, hn⟩ := by linarith [(abs_lt.1 hlt).1]
      have hnorm : R / 4 < ‖x‖ := by
        have h1 : ‖x ⟨0, hn⟩‖ ≤ ‖x‖ := norm_le_pi_norm x ⟨0, hn⟩
        rw [Real.norm_eq_abs] at h1
        linarith [le_abs_self (x ⟨0, hn⟩)]
      have hv := hfar x hnorm
      have hv2 : V x ≤ L + ε := by linarith [(abs_lt.1 hv).2]
      exact mul_le_mul_of_nonneg_right hv2 (sq_nonneg _)
  have hQ : Q R V w ≤ (n * (2 * Mψ ^ 2 / (R / 4) ^ 2) + (L + ε)) * M R w := by
    have h1 : ∫ x in cube n R, V x * w x ^ 2 ≤ (L + ε) * M R w := by
      unfold M
      rw [← integral_const_mul]
      exact setIntegral_mono_on (intOn (hV.mul (hwcd.continuous.pow 2)) R)
        (intOn (continuous_const.mul (hwcd.continuous.pow 2)) R) (cube_meas n R) hpot
    have h2 : Q R V w = (∫ x in cube n R, ∑ i : Fin n, (fderiv ℝ w x (Pi.single i 1)) ^ 2) +
        ∫ x in cube n R, V x * w x ^ 2 :=
      integral_add (intOn (cont_kin hwcd) R) (intOn (hV.mul (hwcd.continuous.pow 2)) R)
    rw [h2]
    linarith
  have hD' : energy R V (dirichlet R) * M R w ≤
      (L + ε + n * (2 * Mψ ^ 2 / (R / 4) ^ 2)) * M R w := by
    calc energy R V (dirichlet R) * M R w ≤ Q R V w := (le_div_iff₀ hMw).1
          (energy_le hV hwcd (pw_dir hR) hMw)
      _ ≤ _ := hQ
      _ = _ := by ring
  exact le_of_mul_le_mul_right hD' hMw

/-! ### The localisation (IMS) lower bound for the Neumann energy -/

noncomputable def gg (n : ℕ) (R : ℝ) (x : Space n) : ℝ :=
  Real.pi / 2 * ∏ j, af 0 R (x j)

lemma gg_cd {n : ℕ} (R : ℝ) : ContDiff ℝ 1 (gg n R) := by
  unfold gg
  apply contDiff_const.mul
  apply contDiff_prod
  intro j _
  exact (af_cd 0 R).comp (contDiff_apply ℝ ℝ j)

lemma gg_partial_bound {n : ℕ} {R : ℝ} (hR : 0 < R) (x : Space n) (i : Fin n) :
    |fderiv ℝ (gg n R) x (Pi.single i 1)| ≤ Real.pi / 2 * (Mψ / R) := by
  have hF : DifferentiableAt ℝ (fun y : Space n => ∏ j, af 0 R (y j)) x := by
    have : ContDiff ℝ 1 (fun y : Space n => ∏ j, af 0 R (y j)) := by
      apply contDiff_prod
      intro j _
      exact (af_cd 0 R).comp (contDiff_apply ℝ ℝ j)
    exact this.differentiable one_ne_zero x
  have e : fderiv ℝ (gg n R) x =
      (Real.pi / 2) • fderiv ℝ (fun y : Space n => ∏ j, af 0 R (y j)) x :=
    fderiv_const_mul hF _
  rw [e, ContinuousLinearMap.smul_apply, smul_eq_mul,
    partial_prod (fun _ => af 0 R) (fun _ => af_diff 0 R) x i]
  have hP0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, af 0 R (x j) :=
    Finset.prod_nonneg (fun j _ => af_nonneg _ _ _)
  have hP1 : ∏ j ∈ Finset.univ.erase i, af 0 R (x j) ≤ 1 :=
    Finset.prod_le_one (fun j _ => af_nonneg _ _ _) (fun j _ => af_le_one _ _ _)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2),
    abs_of_nonneg hP0]
  have hd := af_deriv_bound (c := 0) hR (x i)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc |deriv (af 0 R) (x i)| * ∏ j ∈ Finset.univ.erase i, af 0 R (x j)
      ≤ (Mψ / R) * 1 := mul_le_mul hd hP1 hP0 (div_nonneg Mψ_nonneg hR.le)
    _ = Mψ / R := mul_one _

lemma gg_bd {n : ℕ} {R : ℝ} (hR : 0 < R) (x : Space n) (hx : x ∈ cube n R)
    (h : ∃ i, x i = -R ∨ x i = R) : gg n R x = 0 := by
  obtain ⟨i, hi⟩ := h
  unfold gg
  rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
  apply af_zero hR
  rcases hi with h | h <;> rw [h, sub_zero]
  · rw [abs_neg]; exact le_abs_self R
  · exact le_abs_self R

lemma gg_far {n : ℕ} {R : ℝ} (hR : 0 < R) (x : Space n) (h : Real.cos (gg n R x) ≠ 0) :
    R / 2 < ‖x‖ := by
  by_contra hc
  push_neg at hc
  apply h
  have : ∏ j, af 0 R (x j) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    apply af_one hR
    rw [sub_zero]
    have h1 : ‖x j‖ ≤ ‖x‖ := norm_le_pi_norm x j
    rw [Real.norm_eq_abs] at h1
    linarith
  unfold gg
  rw [this, mul_one, Real.cos_pi_div_two]

lemma ims_pt {n : ℕ} {g u : Space n → ℝ} {x : Space n} (hg : DifferentiableAt ℝ g x)
    (hu : DifferentiableAt ℝ u x) (v : Space n) :
    (fderiv ℝ (fun y => Real.sin (g y) * u y) x v) ^ 2 +
      (fderiv ℝ (fun y => Real.cos (g y) * u y) x v) ^ 2 =
      (fderiv ℝ u x v) ^ 2 + u x ^ 2 * (fderiv ℝ g x v) ^ 2 := by
  have h1 : HasFDerivAt (fun y => Real.sin (g y) * u y)
      (Real.sin (g x) • fderiv ℝ u x + u x • (Real.cos (g x) • fderiv ℝ g x)) x :=
    (hg.hasFDerivAt.sin).mul hu.hasFDerivAt
  have h2 : HasFDerivAt (fun y => Real.cos (g y) * u y)
      (Real.cos (g x) • fderiv ℝ u x + u x • (-Real.sin (g x) • fderiv ℝ g x)) x :=
    (hg.hasFDerivAt.cos).mul hu.hasFDerivAt
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hsc := Real.sin_sq_add_cos_sq (g x)
  linear_combination ((fderiv ℝ u x v) ^ 2 + u x ^ 2 * (fderiv ℝ g x v) ^ 2) * hsc

lemma neumann_lower {n : ℕ} {R ε L : ℝ} {V : Space n → ℝ} (hV : Continuous V) (hR : 0 < R)
    (hfar : ∀ x : Space n, R / 4 < ‖x‖ → |V x - L| < ε) (m : ℝ)
    (hm1 : m ≤ energy R V (dirichlet R)) (hm2 : m ≤ L - ε) :
    m - n * (Real.pi / 2 * (Mψ / R)) ^ 2 ≤ energy R V (fun _ => True) := by
  apply le_energy _ ⟨u0 n R, u0_cd R, trivial, M_u0_pos R hR⟩
  intro u hu _ _
  have hg : ContDiff ℝ 1 (gg n R) := gg_cd R
  have h1cd : ContDiff ℝ 1 (fun y => Real.sin (gg n R y) * u y) := hg.sin.mul hu
  have h2cd : ContDiff ℝ 1 (fun y => Real.cos (gg n R y) * u y) := hg.cos.mul hu
  have hEcont : Continuous (fun x => u x ^ 2 *
      ∑ i : Fin n, (fderiv ℝ (gg n R) x (Pi.single i 1)) ^ 2) :=
    (hu.continuous.pow 2).mul (cont_kin hg)
  have hpt : ∀ x : Space n,
      ((∑ i : Fin n, (fderiv ℝ (fun y => Real.sin (gg n R y) * u y) x (Pi.single i 1)) ^ 2) +
          V x * (Real.sin (gg n R x) * u x) ^ 2) +
        ((∑ i : Fin n, (fderiv ℝ (fun y => Real.cos (gg n R y) * u y) x (Pi.single i 1)) ^ 2) +
          V x * (Real.cos (gg n R x) * u x) ^ 2) =
      ((∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2) + V x * u x ^ 2) +
        u x ^ 2 * ∑ i : Fin n, (fderiv ℝ (gg n R) x (Pi.single i 1)) ^ 2 := by
    intro x
    have hs : ∑ i : Fin n,
        ((fderiv ℝ (fun y => Real.sin (gg n R y) * u y) x (Pi.single i 1)) ^ 2 +
          (fderiv ℝ (fun y => Real.cos (gg n R y) * u y) x (Pi.single i 1)) ^ 2) =
        ∑ i : Fin n, ((fderiv ℝ u x (Pi.single i 1)) ^ 2 +
          u x ^ 2 * (fderiv ℝ (gg n R) x (Pi.single i 1)) ^ 2) :=
      Finset.sum_congr rfl (fun i _ =>
        ims_pt ((hg.differentiable one_ne_zero) x) ((hu.differentiable one_ne_zero) x) _)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hsc := Real.sin_sq_add_cos_sq (gg n R x)
    linear_combination hs + V x * u x ^ 2 * hsc
  have hims : Q R V (fun y => Real.sin (gg n R y) * u y) +
      Q R V (fun y => Real.cos (gg n R y) * u y) =
      Q R V u + ∫ x in cube n R, u x ^ 2 *
        ∑ i : Fin n, (fderiv ℝ (gg n R) x (Pi.single i 1)) ^ 2 := by
    unfold Q
    rw [← integral_add (intOn (cont_integrand hV h1cd) R) (intOn (cont_integrand hV h2cd) R),
      ← integral_add (intOn (cont_integrand hV hu) R) (intOn hEcont R)]
    congr 1
    funext x
    exact hpt x
  have hMsum : M R (fun y => Real.sin (gg n R y) * u y) +
      M R (fun y => Real.cos (gg n R y) * u y) = M R u := by
    unfold M
    rw [← integral_add (intOn (f := fun x => (Real.sin (gg n R x) * u x) ^ 2)
      (h1cd.continuous.pow 2) R) (intOn (f := fun x => (Real.cos (gg n R x) * u x) ^ 2)
      (h2cd.continuous.pow 2) R)]
    congr 1
    funext x
    have hsc := Real.sin_sq_add_cos_sq (gg n R x)
    linear_combination u x ^ 2 * hsc
  have hM1 := M_nonneg R (fun y => Real.sin (gg n R y) * u y)
  have hM2 := M_nonneg R (fun y => Real.cos (gg n R y) * u y)
  have hQ1 : m * M R (fun y => Real.sin (gg n R y) * u y) ≤
      Q R V (fun y => Real.sin (gg n R y) * u y) := by
    rcases hM1.lt_or_eq with hpos | hzero
    · have hdir : dirichlet R (fun y => Real.sin (gg n R y) * u y) := by
        intro x hx hb
        show Real.sin (gg n R x) * u x = 0
        rw [gg_bd hR x hx hb, Real.sin_zero, zero_mul]
      have := energy_le' hV h1cd hdir hpos
      have := mul_le_mul_of_nonneg_right hm1 hM1
      linarith
    · rw [← hzero, mul_zero]
      obtain ⟨a, ha⟩ := exists_low hV R
      have := low hV h1cd a (fun x hx => mul_le_mul_of_nonneg_right (ha x hx) (sq_nonneg _))
      rw [← hzero, mul_zero] at this
      exact this
  have hQ2 : (L - ε) * M R (fun y => Real.cos (gg n R y) * u y) ≤
      Q R V (fun y => Real.cos (gg n R y) * u y) := by
    apply low hV h2cd (L - ε)
    intro x _
    show (L - ε) * (Real.cos (gg n R x) * u x) ^ 2 ≤ V x * (Real.cos (gg n R x) * u x) ^ 2
    by_cases hc : Real.cos (gg n R x) = 0
    · rw [hc]; simp
    · have h1 := gg_far hR x hc
      have hv := hfar x (by linarith)
      have hv2 : L - ε ≤ V x := by linarith [(abs_lt.1 hv).1]
      exact mul_le_mul_of_nonneg_right hv2 (sq_nonneg _)
  have hE : ∫ x in cube n R, u x ^ 2 * ∑ i : Fin n, (fderiv ℝ (gg n R) x (Pi.single i 1)) ^ 2
      ≤ (n * (Real.pi / 2 * (Mψ / R)) ^ 2) * M R u := by
    unfold M
    rw [← integral_const_mul]
    apply setIntegral_mono_on (intOn hEcont R)
      (intOn (continuous_const.mul (hu.continuous.pow 2)) R) (cube_meas n R)
    intro x _
    have hsum : ∑ i : Fin n, (fderiv ℝ (gg n R) x (Pi.single i 1)) ^ 2 ≤
        n * (Real.pi / 2 * (Mψ / R)) ^ 2 := by
      calc ∑ i : Fin n, (fderiv ℝ (gg n R) x (Pi.single i 1)) ^ 2
          ≤ ∑ _i : Fin n, (Real.pi / 2 * (Mψ / R)) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have hb := gg_partial_bound hR x i
            exact sq_le_sq' (by linarith [(abs_le.1 hb).1]) (abs_le.1 hb).2
        _ = n * (Real.pi / 2 * (Mψ / R)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hu2 := sq_nonneg (u x)
    calc u x ^ 2 * ∑ i : Fin n, (fderiv ℝ (gg n R) x (Pi.single i 1)) ^ 2
        ≤ u x ^ 2 * (n * (Real.pi / 2 * (Mψ / R)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hu2
      _ = n * (Real.pi / 2 * (Mψ / R)) ^ 2 * u x ^ 2 := by ring
  have key : (m - n * (Real.pi / 2 * (Mψ / R)) ^ 2) * M R u =
      m * M R (fun y => Real.sin (gg n R y) * u y) +
        m * M R (fun y => Real.cos (gg n R y) * u y) -
        (n * (Real.pi / 2 * (Mψ / R)) ^ 2) * M R u := by
    rw [← hMsum]; ring
  have hmM2 : m * M R (fun y => Real.cos (gg n R y) * u y) ≤
      (L - ε) * M R (fun y => Real.cos (gg n R y) * u y) :=
    mul_le_mul_of_nonneg_right hm2 hM2
  rw [key]
  linarith

lemma far_bound {n : ℕ} {V : Space n → ℝ} {L : ℝ}
    (hL : Tendsto V (cocompact (Space n)) (nhds L)) (ε : ℝ) (hε : 0 < ε) :
    ∃ r, ∀ x : Space n, r < ‖x‖ → |V x - L| < ε := by
  have h : V ⁻¹' Metric.ball L ε ∈ cocompact (Space n) := hL (Metric.ball_mem_nhds L hε)
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1 h
  obtain ⟨r, hr⟩ := ht.isBounded.subset_closedBall 0
  refine ⟨r, fun x hx => ?_⟩
  have hxt : x ∉ t := by
    intro hxt
    have := hr hxt
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have := hts hxt
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at this
  exact this

lemma part3R {n : ℕ} (hn : 0 < n) {R ε L : ℝ} {V : Space n → ℝ} (hV : Continuous V)
    (hR : 0 < R) (hε : 0 ≤ ε) (hfar : ∀ x : Space n, R / 4 < ‖x‖ → |V x - L| < ε) :
    energy R V (dirichlet R) - energy R V (fun _ => True) ≤
      2 * ε + (n * 32 * Mψ ^ 2 + n * (Real.pi / 2 * Mψ) ^ 2) / R ^ 2 := by
  have hup := dirichlet_upper hn hV hR hfar
  have hK1 : (n : ℝ) * (2 * Mψ ^ 2 / (R / 4) ^ 2) = n * 32 * Mψ ^ 2 / R ^ 2 := by
    field_simp
    try ring
  have hK2 : (n : ℝ) * (Real.pi / 2 * (Mψ / R)) ^ 2 = n * (Real.pi / 2 * Mψ) ^ 2 / R ^ 2 := by
    field_simp
    try ring
  have hsplit : (n * 32 * Mψ ^ 2 + n * (Real.pi / 2 * Mψ) ^ 2) / R ^ 2 =
      n * 32 * Mψ ^ 2 / R ^ 2 + n * (Real.pi / 2 * Mψ) ^ 2 / R ^ 2 := add_div _ _ _
  have hK1n : 0 ≤ n * 32 * Mψ ^ 2 / R ^ 2 := by positivity
  have hK2n : 0 ≤ n * (Real.pi / 2 * Mψ) ^ 2 / R ^ 2 := by positivity
  rw [hsplit]
  rcases le_total (energy R V (dirichlet R)) (L - ε) with h | h
  · have hl := neumann_lower hV hR hfar _ le_rfl h
    rw [hK2] at hl
    linarith
  · have hl := neumann_lower hV hR hfar _ h le_rfl
    rw [hK2] at hl
    rw [hK1] at hup
    linarith

lemma part3 {n : ℕ} (hn : 0 < n) {V : Space n → ℝ} (hV : Continuous V) (L : ℝ)
    (hL : Tendsto V (cocompact (Space n)) (nhds L)) :
    Tendsto (fun R => energy R V (dirichlet R) - energy R V (fun _ => True)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε0 hε0
  obtain ⟨r0, hr0⟩ := far_bound hL (ε0 / 4) (by positivity)
  set C0 : ℝ := n * 32 * Mψ ^ 2 + n * (Real.pi / 2 * Mψ) ^ 2 with hC0
  have hC0n : 0 ≤ C0 := by positivity
  refine ⟨max (4 * |r0| + 1) (max 1 (4 * C0 / ε0 + 1)), fun R hR => ?_⟩
  have hR1 : 4 * |r0| + 1 ≤ R := le_trans (le_max_left _ _) hR
  have hR2 : 1 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR3 : 4 * C0 / ε0 + 1 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hRpos : 0 < R := by linarith
  have hfar : ∀ x : Space n, R / 4 < ‖x‖ → |V x - L| < ε0 / 4 := by
    intro x hx
    apply hr0 x
    have := le_abs_self r0
    linarith
  have h1 := part1 hV hRpos
  have h2 := part3R hn hV hRpos (by positivity) hfar
  have hnn : 0 ≤ energy R V (dirichlet R) - energy R V (fun _ => True) := by
    linarith [h1.1, h1.2]
  simp only [Real.dist_eq, sub_zero]
  rw [abs_of_nonneg hnn]
  have hC : C0 / R ^ 2 ≤ ε0 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : 4 * C0 / ε0 ≤ R := by linarith
    rw [div_le_iff₀ hε0] at h4
    nlinarith [mul_nonneg (mul_nonneg hε0.le hRpos.le) (sub_nonneg.2 hR2)]
  rw [← hC0] at h2
  linarith

end OMA.P304878

theorem OMA.solution : type_of% @OMA.S_mo_304878.main := by
  intro n hn V hV N P D
  exact ⟨fun R hR => OMA.P304878.part1 hV hR,
    fun R a b hR hab => ⟨OMA.P304878.part2a hV hR a b hab, OMA.P304878.part2b hV hR a b hab⟩,
    fun L hL => OMA.P304878.part3 hn hV L hL⟩
