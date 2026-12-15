import OMAStatements.S_arxiv_2103_02853
import Mathlib

/-! Own proof. All coordinates are measurable with values in `[0, 1]`, so every polynomial in
them is integrable. Parts 1 and 2: expand the centred products, use linearity of the integral
and the given mixed moments, split on which indices coincide, and clear denominators.
Part 3: the centred coordinate `Y` has integral `0`, so `∫_E Y = -∫_{Eᶜ} Y`. Cauchy–Schwarz on
`Eᶜ` comes from `0 ≤ ∫_{Eᶜ} (Y - t)²` for all real `t`, and `∫_{Eᶜ} Y² ≤ ∫ Y² =
ε r (1 - r) / (1 + ε) ≤ ε` by part 1. -/

namespace OMA.P_arxiv_2103_02853
open OMA.S_arxiv_2103_02853 MeasureTheory

lemma intg_of_bdd {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (f : Ω → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]; exact hC ω)

lemma lin {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (c : ℝ) :
    ∫ ω, (f ω + c * g ω) ∂ν = ∫ ω, f ω ∂ν + c * ∫ ω, g ω ∂ν := by
  rw [integral_add hf (hg.const_mul c), integral_const_mul]

lemma linI {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (c : ℝ) :
    Integrable (fun ω => f ω + c * g ω) ν := hf.add (hg.const_mul c)

lemma cs_real (W J s : ℝ) (hs : 0 < s) (h : ∀ t : ℝ, 0 ≤ W - 2 * t * J + t ^ 2 * s) :
    J ^ 2 ≤ s * W := by
  have hst : s * (J / s) = J := mul_div_cancel₀ J hs.ne'
  have key := h (J / s)
  have e : s * (W - 2 * (J / s) * J + (J / s) ^ 2 * s) =
      (s * (J / s) - J) ^ 2 + (s * W - J ^ 2) := by ring
  rw [hst, sub_self] at e
  nlinarith [mul_nonneg hs.le key, e]

theorem sol {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ)
    (X : Fin d → Ω → ℝ) (α : Fin d → ℝ) (β N : ℝ)
    (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hN : 0 < N) (hD : DirichletMoments μ X α β N) :
      (∀ i j, ∫ ω, (X i ω - rr α β i) * (X j ω - rr α β j) ∂μ =
        epsN α β N * rr α β i * ((if i = j then 1 else 0) - rr α β j) / (1 + epsN α β N)) ∧
      (∀ i j l, ∫ ω, (X i ω - rr α β i) * (X j ω - rr α β j) * (X l ω - rr α β l) ∂μ =
        epsN α β N ^ 2 * (4 * rr α β i * rr α β j * rr α β l
          - 2 * rr α β i * rr α β l * (if i = j then 1 else 0)
          - 2 * rr α β j * rr α β l * (if i = l then 1 else 0)
          - 2 * rr α β i * rr α β j * (if j = l then 1 else 0)
          + 2 * rr α β i * (if i = j ∧ j = l then 1 else 0)) /
        ((1 + epsN α β N) * (1 + 2 * epsN α β N))) ∧
      (∀ i (E : Set Ω), MeasurableSet E →
        |∫ ω in E, (X i ω - rr α β i) ∂μ| ≤ Real.sqrt (epsN α β N) * Real.sqrt (μ.real Eᶜ)) := by
  obtain ⟨hm, hb, h1, h2, h3⟩ := hD
  have hT : 0 < tot α β := by
    unfold tot
    have : 0 ≤ ∑ k, α k := Finset.sum_nonneg (fun k _ => (hα k).le)
    linarith
  have hε : epsN α β N = 1 / N / tot α β := by
    unfold epsN; ring
  have hε0 : 0 < epsN α β N := by
    unfold epsN; exact div_pos one_pos (mul_pos hN hT)
  have hu2 : (2 : ℝ) / N = 2 * (1 / N) := by ring
  have hX : ∀ k, Integrable (X k) μ := fun k =>
    intg_of_bdd μ (X k) (hm k) 1 (fun ω => by
      obtain ⟨a1, a2⟩ := hb k ω
      rw [abs_le]; constructor <;> linarith)
  have hXX : ∀ k m, Integrable (fun ω => X k ω * X m ω) μ := fun k m =>
    intg_of_bdd μ _ ((hm k).mul (hm m)) 1 (fun ω => by
      obtain ⟨a1, a2⟩ := hb k ω
      obtain ⟨a3, a4⟩ := hb m ω
      rw [abs_le]; constructor <;> nlinarith)
  have hXXX : ∀ k m n, Integrable (fun ω => X k ω * X m ω * X n ω) μ := fun k m n =>
    intg_of_bdd μ _ (((hm k).mul (hm m)).mul (hm n)) 1 (fun ω => by
      obtain ⟨a1, a2⟩ := hb k ω
      obtain ⟨a3, a4⟩ := hb m ω
      obtain ⟨a5, a6⟩ := hb n ω
      have p1 : 0 ≤ X k ω * X m ω := mul_nonneg a1 a3
      have p2 : X k ω * X m ω ≤ 1 := by nlinarith
      rw [abs_le]; constructor <;> nlinarith)
  have hone : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have hI1 : ∫ _ : Ω, (1 : ℝ) ∂μ = 1 := by
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have P1 : ∀ i j, ∫ ω, (X i ω - rr α β i) * (X j ω - rr α β j) ∂μ =
      epsN α β N * rr α β i * ((if i = j then 1 else 0) - rr α β j) / (1 + epsN α β N) := by
    intro i j
    have e : (fun ω => (X i ω - rr α β i) * (X j ω - rr α β j)) = fun ω =>
        X i ω * X j ω + (-rr α β j) * X i ω + (-rr α β i) * X j ω +
          (rr α β i * rr α β j) * 1 := by
      funext ω; ring
    rw [e, lin (linI (linI (hXX i j) (hX i) (-rr α β j)) (hX j) (-rr α β i)) hone,
      lin (linI (hXX i j) (hX i) (-rr α β j)) (hX j), lin (hXX i j) (hX i), hI1, h2 i j, h1 i, h1 j]
    simp only [rr]
    rw [hε]
    generalize hu : 1 / N = u
    have hu0 : 0 < u := by rw [← hu]; exact one_div_pos.mpr hN
    generalize hTd : tot α β = T
    have hT0 : 0 < T := by rw [← hTd]; exact hT
    have hTne : T ≠ 0 := hT0.ne'
    have hTu : T + u ≠ 0 := (by linarith : (0 : ℝ) < T + u).ne'
    rw [show (1 : ℝ) + u / T = (T + u) / T by rw [add_div, div_self hTne]]
    by_cases hij : i = j
    · rw [hij]
      simp only [ne_eq, not_true_eq_false, and_false, and_self, ↓reduceIte]
      field_simp <;> ring
    · simp only [hij, ne_eq, not_false_eq_true, and_true, and_false, ↓reduceIte, add_zero]
      field_simp <;> ring
  have P2 : ∀ i j l, ∫ ω, (X i ω - rr α β i) * (X j ω - rr α β j) * (X l ω - rr α β l) ∂μ =
        epsN α β N ^ 2 * (4 * rr α β i * rr α β j * rr α β l
          - 2 * rr α β i * rr α β l * (if i = j then 1 else 0)
          - 2 * rr α β j * rr α β l * (if i = l then 1 else 0)
          - 2 * rr α β i * rr α β j * (if j = l then 1 else 0)
          + 2 * rr α β i * (if i = j ∧ j = l then 1 else 0)) /
        ((1 + epsN α β N) * (1 + 2 * epsN α β N)) := by
    intro i j l
    have e : (fun ω => (X i ω - rr α β i) * (X j ω - rr α β j) * (X l ω - rr α β l)) = fun ω =>
        X i ω * X j ω * X l ω + (-rr α β l) * (X i ω * X j ω) + (-rr α β j) * (X i ω * X l ω) +
          (-rr α β i) * (X j ω * X l ω) + (rr α β j * rr α β l) * X i ω +
          (rr α β i * rr α β l) * X j ω + (rr α β i * rr α β j) * X l ω +
          (-(rr α β i * rr α β j * rr α β l)) * 1 := by
      funext ω; ring
    have I1 := linI (hXXX i j l) (hXX i j) (-rr α β l)
    have I2 := linI I1 (hXX i l) (-rr α β j)
    have I3 := linI I2 (hXX j l) (-rr α β i)
    have I4 := linI I3 (hX i) (rr α β j * rr α β l)
    have I5 := linI I4 (hX j) (rr α β i * rr α β l)
    have I6 := linI I5 (hX l) (rr α β i * rr α β j)
    rw [e, lin I6 hone, lin I5 (hX l), lin I4 (hX j), lin I3 (hX i), lin I2 (hXX j l),
      lin I1 (hXX i l), lin (hXXX i j l) (hXX i j), hI1, h3 i j l, h2 i j, h2 i l, h2 j l,
      h1 i, h1 j, h1 l]
    simp only [rr]
    rw [hε, hu2]
    generalize hu : 1 / N = u
    have hu0 : 0 < u := by rw [← hu]; exact one_div_pos.mpr hN
    generalize hTd : tot α β = T
    have hT0 : 0 < T := by rw [← hTd]; exact hT
    have hTne : T ≠ 0 := hT0.ne'
    have hTu : T + u ≠ 0 := (by linarith : (0 : ℝ) < T + u).ne'
    have hT2u : T + 2 * u ≠ 0 := (by linarith : (0 : ℝ) < T + 2 * u).ne'
    rw [show (1 : ℝ) + u / T = (T + u) / T by rw [add_div, div_self hTne],
      show (1 : ℝ) + 2 * (u / T) = (T + 2 * u) / T by rw [add_div, div_self hTne, mul_div_assoc]]
    by_cases hij : i = j
    · rw [hij]
      by_cases hjl : j = l
      · rw [hjl]
        simp only [ne_eq, not_true_eq_false, and_false, and_self, ↓reduceIte, add_zero]
        field_simp <;> ring
      · simp only [hjl, ne_eq, not_true_eq_false, and_false, and_self, ↓reduceIte, add_zero]
        field_simp <;> ring
    · by_cases hil : i = l
      · have hlj : ¬ l = j := fun h => hij (hil.trans h)
        have hjl : ¬ j = l := fun h => hij (hil.trans h.symm)
        rw [hil]
        simp only [hlj, hjl, ne_eq, not_false_eq_true, and_true, and_false, ↓reduceIte, add_zero]
        field_simp <;> ring
      · by_cases hjl : j = l
        · rw [hjl]
          simp only [hil, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, add_zero]
          field_simp <;> ring
        · simp only [hij, hil, hjl, ne_eq, not_false_eq_true, and_true, and_false, false_and,
            ↓reduceIte, add_zero]
          field_simp <;> ring
  refine ⟨P1, P2, ?_⟩
  intro i E hE
  have hY : Integrable (fun ω => X i ω - rr α β i) μ := (hX i).sub (integrable_const (rr α β i))
  have hYY : Integrable (fun ω => (X i ω - rr α β i) * (X i ω - rr α β i)) μ := by
    have := linI (linI (hXX i i) (hX i) (-2 * rr α β i)) hone (rr α β i ^ 2)
    convert this using 1
    funext ω; ring
  have hY0 : ∫ ω, (X i ω - rr α β i) ∂μ = 0 := by
    rw [integral_sub (hX i) (integrable_const (rr α β i)), integral_const, probReal_univ, smul_eq_mul,
      one_mul, h1 i]
    simp only [rr]; ring
  have hsplit := integral_add_compl hE hY
  have hEJ : ∫ ω in E, (X i ω - rr α β i) ∂μ = -∫ ω in Eᶜ, (X i ω - rr α β i) ∂μ := by
    linarith
  rw [hEJ, abs_neg]
  rcases (measureReal_nonneg (μ := μ) (s := Eᶜ)).lt_or_eq with hs | hs
  · -- Cauchy–Schwarz on `Eᶜ`
    have hq : ∀ t : ℝ, 0 ≤ (∫ ω in Eᶜ, (X i ω - rr α β i) * (X i ω - rr α β i) ∂μ)
        - 2 * t * (∫ ω in Eᶜ, (X i ω - rr α β i) ∂μ) + t ^ 2 * μ.real Eᶜ := by
      intro t
      have hnn : 0 ≤ ∫ ω in Eᶜ, (X i ω - rr α β i - t) * (X i ω - rr α β i - t) ∂μ :=
        integral_nonneg (fun ω => mul_self_nonneg _)
      have e : (fun ω => (X i ω - rr α β i - t) * (X i ω - rr α β i - t)) = fun ω =>
          (X i ω - rr α β i) * (X i ω - rr α β i) + (-2 * t) * (X i ω - rr α β i) + t ^ 2 * 1 := by
        funext ω; ring
      have hYc : Integrable (fun ω => X i ω - rr α β i) (μ.restrict Eᶜ) := hY.integrableOn
      have hYYc : Integrable (fun ω => (X i ω - rr α β i) * (X i ω - rr α β i))
          (μ.restrict Eᶜ) := hYY.integrableOn
      have honec : Integrable (fun _ : Ω => (1 : ℝ)) (μ.restrict Eᶜ) := integrable_const 1
      rw [e, lin (linI hYYc hYc (-2 * t)) honec, lin hYYc hYc, setIntegral_const, smul_eq_mul,
        mul_one] at hnn
      linarith
    have hcs := cs_real _ _ _ hs hq
    have hWV : ∫ ω in Eᶜ, (X i ω - rr α β i) * (X i ω - rr α β i) ∂μ ≤
        ∫ ω, (X i ω - rr α β i) * (X i ω - rr α β i) ∂μ :=
      setIntegral_le_integral hYY (ae_of_all _ fun ω => mul_self_nonneg (X i ω - rr α β i))
    have hV := P1 i i
    rw [if_pos rfl] at hV
    have hVle : epsN α β N * rr α β i * (1 - rr α β i) / (1 + epsN α β N) ≤ epsN α β N := by
      rw [div_le_iff₀ (show (0 : ℝ) < 1 + epsN α β N by linarith)]
      nlinarith [mul_nonneg hε0.le (sq_nonneg (rr α β i - 1 / 2)), sq_nonneg (epsN α β N)]
    have hJ2 : (∫ ω in Eᶜ, (X i ω - rr α β i) ∂μ) ^ 2 ≤ epsN α β N * μ.real Eᶜ := by
      have hW : ∫ ω in Eᶜ, (X i ω - rr α β i) * (X i ω - rr α β i) ∂μ ≤ epsN α β N := by
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hW hs.le]
    calc |∫ ω in Eᶜ, (X i ω - rr α β i) ∂μ|
        = Real.sqrt ((∫ ω in Eᶜ, (X i ω - rr α β i) ∂μ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (epsN α β N * μ.real Eᶜ) := Real.sqrt_le_sqrt hJ2
      _ = Real.sqrt (epsN α β N) * Real.sqrt (μ.real Eᶜ) := Real.sqrt_mul hε0.le _
  · -- `Eᶜ` is null
    have hnull : μ Eᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top μ Eᶜ)).mp hs.symm
    rw [setIntegral_measure_zero _ hnull, abs_zero]
    positivity

end OMA.P_arxiv_2103_02853

open OMA.P_arxiv_2103_02853 OMA.S_arxiv_2103_02853 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02853.main := by
  intro Ω _ μ _ d X α β N hα hβ hN hD
  exact sol μ d X α β N hα hβ hN hD
