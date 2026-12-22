import OMAStatements.S_mo_333226
import Mathlib

namespace OMA.mo_333226_proof

open Filter Topology

/-- the weighted Abel mean -/
noncomputable def W (a : ℕ → ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - x) * ∑' i, a i * x ^ i * h (x ^ i)

lemma pow_mem_Icc {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) (i : ℕ) : x ^ i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨pow_nonneg hx.1 i, pow_le_one₀ hx.1 hx.2.le⟩

lemma bound_term {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {h : ℝ → ℝ} {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖h t‖ ≤ M) {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) (i : ℕ) :
    ‖a i * x ^ i * h (x ^ i)‖ ≤ M * (a i * x ^ i) := by
  rw [norm_mul, Real.norm_eq_abs (a i * x ^ i),
    abs_of_nonneg (mul_nonneg (ha i) (pow_nonneg hx.1 i)), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM _ (pow_mem_Icc hx i)) (mul_nonneg (ha i) (pow_nonneg hx.1 i))

lemma summ {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ x ∈ Set.Ico (0:ℝ) 1, Summable (fun i => a i * x ^ i))
    {h : ℝ → ℝ} {M : ℝ} (hM : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖h t‖ ≤ M) {x : ℝ}
    (hx : x ∈ Set.Ico (0:ℝ) 1) : Summable (fun i => a i * x ^ i * h (x ^ i)) :=
  Summable.of_norm_bounded ((hs x hx).mul_left M) (bound_term ha hM hx)

lemma tsum_bound {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ x ∈ Set.Ico (0:ℝ) 1, Summable (fun i => a i * x ^ i))
    {h : ℝ → ℝ} {M : ℝ} (hM : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖h t‖ ≤ M) {x : ℝ}
    (hx : x ∈ Set.Ico (0:ℝ) 1) :
    ‖∑' i, a i * x ^ i * h (x ^ i)‖ ≤ M * ∑' i, a i * x ^ i := by
  have hb : ∀ i, ‖a i * x ^ i * h (x ^ i)‖ ≤ M * (a i * x ^ i) := bound_term ha hM hx
  have hT : Summable (fun i => M * (a i * x ^ i)) := (hs x hx).mul_left M
  have hN : Summable (fun i => ‖a i * x ^ i * h (x ^ i)‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hT
  calc ‖∑' i, a i * x ^ i * h (x ^ i)‖ ≤ ∑' i, ‖a i * x ^ i * h (x ^ i)‖ :=
        norm_tsum_le_tsum_norm hN
    _ ≤ ∑' i, M * (a i * x ^ i) := Summable.tsum_le_tsum hb hN hT
    _ = M * ∑' i, a i * x ^ i := tsum_mul_left

lemma poly_bound (p : Polynomial ℝ) : ∃ M, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖p.eval t‖ ≤ M :=
  isCompact_Icc.exists_bound_of_continuousOn (Polynomial.continuous (p := p)).continuousOn

lemma mono_lim (a : ℕ → ℝ) (L : ℝ)
    (hF : Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i) (𝓝[<] 1) (𝓝 L)) (k : ℕ) :
    Tendsto (W a (fun t => t ^ k)) (𝓝[<] 1) (𝓝 (L / ((k : ℝ) + 1))) := by
  have hy : Tendsto (fun x : ℝ => x ^ (k + 1)) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_pow (k + 1)).tendsto (1:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
      simpa using h
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
      exact pow_lt_one₀ hx.1.le hx.2 (Nat.succ_ne_zero k)
  have hFy := hF.comp hy
  have hcont : Continuous (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), x ^ j) := by fun_prop
  have hS : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), x ^ j) (𝓝[<] 1)
      (𝓝 ((k : ℝ) + 1)) := by
    have h := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
    convert h using 2
    simp
  have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
  refine (hFy.div hS hne).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
  have hSpos : 0 < ∑ j ∈ Finset.range (k + 1), x ^ j :=
    Finset.sum_pos (fun j _ => pow_pos hx.1 j) ⟨0, by simp⟩
  have hgeom : (1 - x) * ∑ j ∈ Finset.range (k + 1), x ^ j = 1 - x ^ (k + 1) := by
    linear_combination -(geom_sum_mul x (k + 1))
  show (1 - x ^ (k + 1)) * (∑' i, a i * (x ^ (k + 1)) ^ i) /
      (∑ j ∈ Finset.range (k + 1), x ^ j) = (1 - x) * ∑' i, a i * x ^ i * (x ^ i) ^ k
  have htsum : (∑' i, a i * x ^ i * (x ^ i) ^ k) = ∑' i, a i * (x ^ (k + 1)) ^ i := by
    refine tsum_congr fun i => ?_
    rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add, show i + i * k = (k + 1) * i by ring]
  rw [htsum, div_eq_iff hSpos.ne', ← hgeom]
  ring

lemma poly_lim (a : ℕ → ℝ) (L : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ x ∈ Set.Ico (0:ℝ) 1, Summable (fun i => a i * x ^ i))
    (hF : Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i) (𝓝[<] 1) (𝓝 L))
    (p : Polynomial ℝ) :
    Tendsto (W a (fun t => p.eval t)) (𝓝[<] 1) (𝓝 (L * ∫ t in (0:ℝ)..1, p.eval t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hint : ∫ t in (0:ℝ)..1, (p + q).eval t =
        (∫ t in (0:ℝ)..1, p.eval t) + ∫ t in (0:ℝ)..1, q.eval t := by
      simp only [Polynomial.eval_add]
      exact intervalIntegral.integral_add ((Polynomial.continuous (p := p)).intervalIntegrable _ _)
        ((Polynomial.continuous (p := q)).intervalIntegrable _ _)
    rw [hint, mul_add]
    refine (hp.add hq).congr' ?_
    obtain ⟨Mp, hMp⟩ := poly_bound p
    obtain ⟨Mq, hMq⟩ := poly_bound q
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    have hx' : x ∈ Set.Ico (0:ℝ) 1 := ⟨hx.1.le, hx.2⟩
    show (1 - x) * (∑' i, a i * x ^ i * p.eval (x ^ i)) +
        (1 - x) * (∑' i, a i * x ^ i * q.eval (x ^ i)) =
      (1 - x) * ∑' i, a i * x ^ i * (p + q).eval (x ^ i)
    simp only [Polynomial.eval_add, mul_add]
    rw [Summable.tsum_add (summ ha hs hMp hx') (summ ha hs hMq hx')]
    ring
  | monomial n c =>
    have hval : L * ∫ t in (0:ℝ)..1, (Polynomial.monomial n c).eval t = c * (L / ((n : ℝ) + 1)) := by
      simp only [Polynomial.eval_monomial]
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
        zero_pow (by omega : n + 1 ≠ 0), sub_zero]
      ring
    rw [hval]
    refine ((mono_lim a L hF n).const_mul c).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    show c * ((1 - x) * ∑' i, a i * x ^ i * (x ^ i) ^ n) =
      (1 - x) * ∑' i, a i * x ^ i * (Polynomial.monomial n c).eval (x ^ i)
    simp only [Polynomial.eval_monomial]
    rw [show (∑' i, a i * x ^ i * (c * (x ^ i) ^ n)) = c * ∑' i, a i * x ^ i * (x ^ i) ^ n by
      rw [← tsum_mul_left]
      exact tsum_congr fun i => by ring]
    ring

end OMA.mo_333226_proof

open Filter Topology OMA.mo_333226_proof in
theorem OMA.solution : type_of% @OMA.S_mo_333226.main := by
  intro a L g ha hs hF hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL1 : 0 < |L| + 1 := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg (ε / (4 * (|L| + 1)))
    (by positivity)
  set δ : ℝ := ε / (4 * (|L| + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδeq : δ * (4 * (|L| + 1)) = ε := by
    rw [hδ]
    field_simp
  have hP := poly_lim a L ha hs hF p
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨Mp, hMp⟩ := poly_bound p
  have hF1 := hF (Iio_mem_nhds (show L < |L| + 1 by linarith [le_abs_self L]))
  have hP2 := Metric.tendsto_nhds.1 hP (ε / 2) (by linarith)
  filter_upwards [hF1, hP2, Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x h1 h2 hx
  have h1' : (1 - x) * ∑' i, a i * x ^ i < |L| + 1 := h1
  have hx' : x ∈ Set.Ico (0:ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hSg := summ ha hs hMg hx'
  have hSp := summ ha hs hMp hx'
  have hA : 0 ≤ ∑' i, a i * x ^ i := tsum_nonneg fun i => mul_nonneg (ha i) (pow_nonneg hx.1.le i)
  have hdiff : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖g t - p.eval t‖ ≤ δ := fun t ht => by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp t ht).le
  have hD : ‖∑' i, a i * x ^ i * (g (x ^ i) - p.eval (x ^ i))‖ ≤ δ * ∑' i, a i * x ^ i :=
    tsum_bound (h := fun t => g t - p.eval t) ha hs hdiff hx'
  have hsub : ∑' i, a i * x ^ i * (g (x ^ i) - p.eval (x ^ i)) =
      (∑' i, a i * x ^ i * g (x ^ i)) - ∑' i, a i * x ^ i * p.eval (x ^ i) := by
    rw [← Summable.tsum_sub hSg hSp]
    exact tsum_congr fun i => by ring
  rw [hsub, Real.norm_eq_abs] at hD
  have hGP : |(1 - x) * ∑' i, a i * x ^ i * g (x ^ i) - W a (fun t => p.eval t) x|
      ≤ δ * (|L| + 1) := by
    have e : (1 - x) * ∑' i, a i * x ^ i * g (x ^ i) - W a (fun t => p.eval t) x =
        (1 - x) * ((∑' i, a i * x ^ i * g (x ^ i)) - ∑' i, a i * x ^ i * p.eval (x ^ i)) := by
      show _ - (1 - x) * ∑' i, a i * x ^ i * p.eval (x ^ i) = _
      ring
    rw [e, abs_mul, abs_of_pos (by linarith [hx.2] : (0:ℝ) < 1 - x)]
    calc (1 - x) * |(∑' i, a i * x ^ i * g (x ^ i)) - ∑' i, a i * x ^ i * p.eval (x ^ i)|
        ≤ (1 - x) * (δ * ∑' i, a i * x ^ i) :=
          mul_le_mul_of_nonneg_left hD (by linarith [hx.2])
      _ = δ * ((1 - x) * ∑' i, a i * x ^ i) := by ring
      _ ≤ δ * (|L| + 1) := mul_le_mul_of_nonneg_left h1'.le hδpos.le
  have hint : ‖∫ t in (0:ℝ)..1, (g t - p.eval t)‖ ≤ δ * |1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact hdiff t ⟨ht.1.le, ht.2⟩
  have hsubI : ∫ t in (0:ℝ)..1, (g t - p.eval t) =
      (∫ t in (0:ℝ)..1, g t) - ∫ t in (0:ℝ)..1, p.eval t :=
    intervalIntegral.integral_sub (hg.intervalIntegrable_of_Icc zero_le_one)
      ((Polynomial.continuous (p := p)).intervalIntegrable _ _)
  rw [hsubI, sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hint
  have hI : |L * (∫ t in (0:ℝ)..1, p.eval t) - L * (∫ t in (0:ℝ)..1, g t)| ≤ |L| * δ := by
    rw [← mul_sub, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hint (by positivity)
  rw [Real.dist_eq] at h2 ⊢
  have t1 := abs_sub_le ((1 - x) * ∑' i, a i * x ^ i * g (x ^ i)) (W a (fun t => p.eval t) x)
    (L * ∫ t in (0:ℝ)..1, g t)
  have t2 := abs_sub_le (W a (fun t => p.eval t) x) (L * ∫ t in (0:ℝ)..1, p.eval t)
    (L * ∫ t in (0:ℝ)..1, g t)
  linarith [hδeq, hδpos]
