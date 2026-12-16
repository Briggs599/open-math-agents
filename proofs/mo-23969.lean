import OMAStatements.S_mo_23969
import Mathlib

namespace OMA.mo_23969_proof

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open OMA.S_mo_23969

/-! ### The random jump index and the correction factors -/

/-- Block length for the `n`-th martingale. -/
def L (n : ℕ) : ℕ := (n + 1) ^ 2

/-- The jump index of the `n`-th martingale, as a function of the auxiliary number. -/
def K (n x : ℕ) : ℕ := if x < L n then L n else x - L n

lemma K_hit (n k : ℕ) : K n (k + L n) = k := by
  unfold K
  rw [if_neg (show ¬ (k + L n < L n) by omega)]
  omega

lemma succ_le_L (n : ℕ) : n + 1 ≤ L n := by
  unfold L
  nlinarith

lemma K_eq {n x : ℕ} (hx : x ≤ n) : K n x = L n := by
  unfold K
  have h := succ_le_L n
  rw [if_pos (show x < L n by omega)]

/-- Mass of the jump time. -/
noncomputable def bb (n k : ℕ) : ℝ := auxiliary.real {x | K n x = k}

/-- Mass after the jump time. -/
noncomputable def aa (n k : ℕ) : ℝ := auxiliary.real {x | k < K n x}

/-- The factor multiplying the `k`-th Brownian increment, given the jump index `r`. -/
noncomputable def cfun (n k r : ℕ) : ℝ :=
  (if r = k then -(aa n k / bb n k) else 0) + (if k < r then 1 else 0)

lemma bb_pos (n k : ℕ) : 0 < bb n k := by
  have h1 : (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval) ≠ 0 := by
    intro h
    have h' : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h
    norm_num at h'
  have h2 : (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval) ≠ 1 := by
    intro h
    have h' : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at h'
  have hpos := geometricMeasure_real_singleton_pos h1 h2 (k + L n)
  have hsub : ({k + L n} : Set ℕ) ⊆ {y | K n y = k} := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact K_hit n k
  exact hpos.trans_le (measureReal_mono hsub)

lemma cfun_bound (n k r : ℕ) : ‖cfun n k r‖ ≤ |aa n k / bb n k| + 1 := by
  rw [Real.norm_eq_abs]
  unfold cfun
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> simp
  · split_ifs <;> simp

lemma integrable_cfun (n k : ℕ) : Integrable (fun x => cfun n k (K n x)) auxiliary :=
  Integrable.of_bound
    (Measurable.of_discrete : Measurable (fun x : ℕ => cfun n k (K n x))).aestronglyMeasurable
    (|aa n k / bb n k| + 1)
    (Eventually.of_forall fun x => cfun_bound n k (K n x))

lemma cfun_one {n j r : ℕ} (h : j < r) : cfun n j r = 1 := by
  unfold cfun
  rw [if_neg (show ¬ (r = j) by omega), if_pos h]
  ring

lemma cfun_min {n j k : ℕ} (hj : j < k) (r : ℕ) : cfun n j r = cfun n j (min r k) := by
  unfold cfun
  by_cases ha : r = j
  · have hb : min r k = j := by omega
    rw [if_pos ha, if_pos hb, if_neg (show ¬ (j < r) by omega),
      if_neg (show ¬ (j < min r k) by omega)]
  · have hb : min r k ≠ j := by omega
    rw [if_neg ha, if_neg hb]
    by_cases hc : j < r
    · rw [if_pos hc, if_pos (show j < min r k by omega)]
    · rw [if_neg hc, if_neg (show ¬ (j < min r k) by omega)]

/-- The correction factor has zero integral over every event known before the jump decision. -/
lemma integral_cfun (n k : ℕ) (U : Set ℕ) :
    ∫ x in (fun x => min (K n x) k) ⁻¹' U, cfun n k (K n x) ∂auxiliary = 0 := by
  set T := (fun x => min (K n x) k) ⁻¹' U with hT
  have hfun : (fun x => cfun n k (K n x)) = fun x =>
      {y | K n y = k}.indicator (fun _ => -(aa n k / bb n k)) x +
        {y | k < K n y}.indicator (fun _ => (1 : ℝ)) x := by
    funext x
    simp only [cfun, Set.indicator_apply, Set.mem_setOf_eq]
  have m1 : MeasurableSet {y : ℕ | K n y = k} := MeasurableSet.of_discrete
  have m2 : MeasurableSet {y : ℕ | k < K n y} := MeasurableSet.of_discrete
  have i1 : Integrable ({y : ℕ | K n y = k}.indicator (fun _ => -(aa n k / bb n k)))
      (auxiliary.restrict T) := (integrable_const _).indicator m1
  have i2 : Integrable ({y : ℕ | k < K n y}.indicator (fun _ => (1 : ℝ)))
      (auxiliary.restrict T) := (integrable_const _).indicator m2
  rw [hfun, integral_add i1 i2, setIntegral_indicator m1, setIntegral_indicator m2,
    setIntegral_const, setIntegral_const]
  by_cases hk : k ∈ U
  · have e1 : T ∩ {y | K n y = k} = {y | K n y = k} := by
      ext y
      simp only [hT, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [show min (K n y) k = k by omega]
        exact hk
    have e2 : T ∩ {y | k < K n y} = {y | k < K n y} := by
      ext y
      simp only [hT, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [show min (K n y) k = k by omega]
        exact hk
    rw [e1, e2]
    show bb n k • (-(aa n k / bb n k)) + aa n k • (1 : ℝ) = 0
    rw [smul_eq_mul, smul_eq_mul, mul_neg, mul_div_cancel₀ _ (bb_pos n k).ne']
    ring
  · have e1 : T ∩ {y | K n y = k} = ∅ := by
      ext y
      simp only [hT, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h h2
      apply hk
      rwa [show min (K n y) k = k by omega] at h
    have e2 : T ∩ {y | k < K n y} = ∅ := by
      ext y
      simp only [hT, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h h2
      apply hk
      rwa [show min (K n y) k = k by omega] at h
    rw [e1, e2]
    simp

/-! ### The filtrations -/

/-- What is known about the auxiliary number at step `k`: the jump index, truncated at `k`. -/
noncomputable def G (n k : ℕ) : MeasurableSpace ℕ := MeasurableSpace.comap (fun x => min (K n x) k) ⊤

lemma G_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) : G n i ≤ G n j := by
  unfold G
  intro s hs
  rw [MeasurableSpace.measurableSet_comap] at hs ⊢
  obtain ⟨U, -, rfl⟩ := hs
  refine ⟨(fun x => min x i) ⁻¹' U, trivial, ?_⟩
  ext x
  simp only [Set.mem_preimage]
  rw [show min (min (K n x) j) i = min (K n x) i by omega]

/-- The filtration of the `n`-th martingale: all of `Ω`, and the truncated jump index. -/
noncomputable def filt {Ω : Type} (m : MeasurableSpace Ω) (n : ℕ) :
    @Filtration (Ω × ℕ) ℕ _ (@Prod.instMeasurableSpace Ω ℕ m Nat.instMeasurableSpace) where
  seq k := @Prod.instMeasurableSpace Ω ℕ m (G n k)
  mono' i j h := by
    show m.comap Prod.fst ⊔ (G n i).comap Prod.snd ≤ m.comap Prod.fst ⊔ (G n j).comap Prod.snd
    exact sup_le_sup_left (MeasurableSpace.comap_mono (G_mono n h)) _
  le' k := by
    show m.comap Prod.fst ⊔ (G n k).comap Prod.snd ≤
      m.comap Prod.fst ⊔ (⊤ : MeasurableSpace ℕ).comap Prod.snd
    exact sup_le_sup_left (MeasurableSpace.comap_mono le_top) _

lemma filt_eq {Ω : Type} (m : MeasurableSpace Ω) (n k : ℕ) :
    filt m n k = m.comap Prod.fst ⊔ (G n k).comap Prod.snd := rfl

lemma filt_le {Ω : Type} [m : MeasurableSpace Ω] (n k : ℕ) :
    @Prod.instMeasurableSpace Ω ℕ m (G n k) ≤ (inferInstance : MeasurableSpace (Ω × ℕ)) :=
  (filt m n).le k

/-! ### The martingales -/

variable {Ω : Type} [m : MeasurableSpace Ω]

/-- Grid times `j / (n + 1)`. -/
noncomputable def τ (n j : ℕ) : ℝ≥0 := ⟨(j : ℝ) / ((n : ℝ) + 1), by positivity⟩

lemma τ_zero (n : ℕ) : τ n 0 = 0 := by
  apply NNReal.eq
  show ((0 : ℕ) : ℝ) / ((n : ℝ) + 1) = ((0 : ℝ≥0) : ℝ)
  simp

lemma τ_one (n : ℕ) : τ n (n + 1) = 1 := by
  apply NNReal.eq
  show ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = ((1 : ℝ≥0) : ℝ)
  push_cast
  exact div_self (by positivity)

/-- The `n`-th martingale. -/
noncomputable def Mfun (B : ℝ≥0 → Ω → ℝ) (n k : ℕ) (z : Ω × ℕ) : ℝ :=
  B 1 z.1 + ∑ j ∈ Finset.range k, (B (τ n (j + 1)) z.1 - B (τ n j) z.1) * cfun n j (K n z.2)

/-- The same expression with the jump index replaced by a free second coordinate. -/
noncomputable def Phi (B : ℝ≥0 → Ω → ℝ) (n k : ℕ) (p : Ω × ℕ) : ℝ :=
  B 1 p.1 + ∑ j ∈ Finset.range k, (B (τ n (j + 1)) p.1 - B (τ n j) p.1) * cfun n j p.2

lemma Mfun_zero (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (z : Ω × ℕ) : Mfun B n 0 z = B 1 z.1 := by
  simp [Mfun]

lemma Mfun_zero' (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) (x : ℕ) : Mfun B n 0 (ω, x) = B 1 ω := by
  simp [Mfun]

lemma Mfun_eq (B : ℝ≥0 → Ω → ℝ) (n k : ℕ) (z : Ω × ℕ) :
    Mfun B n k z = Phi B n k (z.1, min (K n z.2) k) := by
  simp only [Mfun, Phi]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [cfun_min (Finset.mem_range.1 hj) (K n z.2)]

lemma Phi_measurable {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t)) (n k : ℕ) :
    Measurable (Phi B n k) := by
  unfold Phi
  have h1 : Measurable (fun p : Ω × ℕ => B 1 p.1) := (hBm 1).comp measurable_fst
  have h2 : Measurable (fun p : Ω × ℕ => ∑ j ∈ Finset.range k,
      (B (τ n (j + 1)) p.1 - B (τ n j) p.1) * cfun n j p.2) :=
    Finset.measurable_sum _ fun j _ =>
      (((hBm _).comp measurable_fst).sub ((hBm _).comp measurable_fst)).mul
        ((Measurable.of_discrete : Measurable (fun r : ℕ => cfun n j r)).comp measurable_snd)
  exact h1.add h2

lemma Mfun_adapted {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t)) (n : ℕ) :
    StronglyAdapted (filt m n) (Mfun B n) := by
  intro k
  have hfst : Measurable[filt m n k] (Prod.fst : Ω × ℕ → Ω) :=
    measurable_iff_comap_le.2 (by rw [filt_eq]; exact le_sup_left)
  have hsnd : @Measurable (Ω × ℕ) ℕ (filt m n k) (G n k) Prod.snd :=
    measurable_iff_comap_le.2 (by rw [filt_eq]; exact le_sup_right)
  have hminG : @Measurable ℕ ℕ (G n k) Nat.instMeasurableSpace (fun x => min (K n x) k) :=
    (comap_measurable (m := (⊤ : MeasurableSpace ℕ)) (fun x => min (K n x) k)).mono le_rfl le_top
  have hψ : Measurable[filt m n k] (fun z : Ω × ℕ => (z.1, min (K n z.2) k)) :=
    hfst.prodMk (hminG.comp hsnd)
  have hM : Mfun B n k = Phi B n k ∘ (fun z : Ω × ℕ => (z.1, min (K n z.2) k)) :=
    funext fun z => Mfun_eq B n k z
  rw [hM]
  exact ((Phi_measurable hBm n k).comp hψ).stronglyMeasurable

lemma Mfun_measurable {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t)) (n k : ℕ) :
    Measurable (Mfun B n k) :=
  ((Mfun_adapted hBm n k).measurable).mono ((filt m n).le k) le_rfl

lemma Mfun_integrable {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (n k : ℕ) :
    Integrable (Mfun B n k) (P.prod auxiliary) := by
  unfold Mfun
  have h1 : Integrable (fun z : Ω × ℕ => B 1 z.1) (P.prod auxiliary) :=
    (hB.integrable_eval 1).comp_fst auxiliary
  have h2 : Integrable (fun z : Ω × ℕ => ∑ j ∈ Finset.range k,
      (B (τ n (j + 1)) z.1 - B (τ n j) z.1) * cfun n j (K n z.2)) (P.prod auxiliary) :=
    integrable_finsetSum _ fun j _ =>
      ((hB.integrable_eval _).sub (hB.integrable_eval _)).mul_prod (integrable_cfun n j)
  exact h1.add h2

/-- The increment of the martingale has zero integral over every event of the filtration. -/
lemma setIntegral_incr_zero (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (a b : ℝ≥0) (hD : Integrable (fun ω => B a ω - B b ω) P) (n k : ℕ) (s : Set (Ω × ℕ))
    (hs : MeasurableSet[filt m n k] s) :
    ∫ z in s, (B a z.1 - B b z.1) * cfun n k (K n z.2) ∂(P.prod auxiliary) = 0 := by
  have hg : Integrable (fun z : Ω × ℕ => (B a z.1 - B b z.1) * cfun n k (K n z.2))
      (P.prod auxiliary) := hD.mul_prod (integrable_cfun n k)
  have htot : ∫ z, (B a z.1 - B b z.1) * cfun n k (K n z.2) ∂(P.prod auxiliary) = 0 := by
    have h := integral_prod_mul (μ := P) (ν := auxiliary) (fun ω => B a ω - B b ω)
      (fun x => cfun n k (K n x))
    have h2 := integral_cfun n k Set.univ
    simp only [Set.preimage_univ, Measure.restrict_univ] at h2
    simp only [h2, mul_zero] at h
    exact h
  have hle := filt_le (Ω := Ω) n k
  change MeasurableSet[@Prod.instMeasurableSpace Ω ℕ m (G n k)] s at hs
  induction s, hs using MeasurableSpace.induction_on_inter
      (@generateFrom_prod Ω ℕ m (G n k)).symm (@isPiSystem_prod Ω ℕ m (G n k)) with
  | empty => simp
  | basic t ht =>
    obtain ⟨A, -, T, hT, rfl⟩ := ht
    simp only [Set.mem_setOf_eq] at hT
    unfold G at hT
    rw [MeasurableSpace.measurableSet_comap] at hT
    obtain ⟨U, -, rfl⟩ := hT
    refine (setIntegral_prod_mul (μ := P) (ν := auxiliary) (fun ω => B a ω - B b ω)
      (fun x => cfun n k (K n x)) A _).trans ?_
    simp only [integral_cfun, mul_zero]
  | compl t htm ih =>
    rw [setIntegral_compl (hle t htm) hg, htot, ih, sub_zero]
  | iUnion f hdisj hfm ih =>
    rw [integral_iUnion (fun i => hle _ (hfm i)) hdisj hg.integrableOn]
    simp [ih]

lemma Mfun_martingale {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hB : IsBrownianReal B P) (n : ℕ) :
    Martingale (Mfun B n) (filt m n) (P.prod auxiliary) := by
  refine martingale_of_setIntegral_eq_succ (Mfun_adapted hBm n) (Mfun_integrable hB n) ?_
  intro k s hs
  have hD : Integrable (fun ω => B (τ n (k + 1)) ω - B (τ n k) ω) P :=
    (hB.integrable_eval _).sub (hB.integrable_eval _)
  have hg : Integrable (fun z : Ω × ℕ => (B (τ n (k + 1)) z.1 - B (τ n k) z.1) *
      cfun n k (K n z.2)) (P.prod auxiliary) := hD.mul_prod (integrable_cfun n k)
  have hadd : ∫ z in s, Mfun B n (k + 1) z ∂(P.prod auxiliary) =
      ∫ z in s, Mfun B n k z ∂(P.prod auxiliary) +
        ∫ z in s, (B (τ n (k + 1)) z.1 - B (τ n k) z.1) * cfun n k (K n z.2)
          ∂(P.prod auxiliary) := by
    rw [← integral_add (Mfun_integrable hB n k).integrableOn hg.integrableOn]
    congr 1
    funext z
    simp only [Mfun, Finset.sum_range_succ]
    ring
  rw [hadd, setIntegral_incr_zero P B _ _ hD n k s hs, add_zero]

/-! ### Paths before the jump -/

lemma Mfun_sub_eq (B : ℝ≥0 → Ω → ℝ) (n k : ℕ) (ω : Ω) (x : ℕ) (hk : k ≤ K n x) :
    Mfun B n k (ω, x) - Mfun B n 0 (ω, x) = B (τ n k) ω - B 0 ω := by
  have hc : ∀ j ∈ Finset.range k, (B (τ n (j + 1)) ω - B (τ n j) ω) * cfun n j (K n x) =
      B (τ n (j + 1)) ω - B (τ n j) ω := by
    intro j hj
    rw [cfun_one (lt_of_lt_of_le (Finset.mem_range.1 hj) hk), mul_one]
  simp only [Mfun, Finset.range_zero, Finset.sum_empty, add_zero, add_sub_cancel_left]
  rw [Finset.sum_congr rfl hc]
  have h := Finset.sum_range_sub (fun j => B (τ n j) ω) k
  simp only [τ_zero] at h
  exact h

lemma conv_uniform (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (x : ℕ) (hc : Continuous fun t => B t ω)
    (h0 : B 0 ω = 0) (T : ℝ≥0) :
    TendstoUniformlyOn (fun n t => Mfun B n (stepIndex n t) (ω, x) - Mfun B n 0 (ω, x))
      (fun t => B t ω) atTop (Iic T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have huc : UniformContinuousOn (fun t => B t ω) (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine Filter.eventually_atTop.2 ⟨x + ⌈(T : ℝ)⌉₊ + ⌈1 / δ⌉₊, fun n hn t ht => ?_⟩
  show dist (B t ω) (Mfun B n (stepIndex n t) (ω, x) - Mfun B n 0 (ω, x)) < ε
  have hTn : (T : ℝ) ≤ n :=
    (Nat.le_ceil (T : ℝ)).trans (by exact_mod_cast (by omega : ⌈(T : ℝ)⌉₊ ≤ n))
  have hδn : 1 / δ ≤ n :=
    (Nat.le_ceil (1 / δ)).trans (by exact_mod_cast (by omega : ⌈1 / δ⌉₊ ≤ n))
  have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
  have ht0 : (0 : ℝ) ≤ t := t.2
  have hq : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs1 : ((stepIndex n t : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * t := Nat.floor_le (by positivity)
  have hs2 : ((n : ℝ) + 1) * t < (stepIndex n t : ℕ) + 1 := Nat.lt_floor_add_one _
  have hK : K n x = L n := K_eq (by omega)
  have hsK : stepIndex n t ≤ K n x := by
    rw [hK]
    unfold L
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 := mul_le_mul_of_nonneg_left htT hq.le
    have h2 := mul_le_mul_of_nonneg_left hTn hq.le
    have : ((stepIndex n t : ℕ) : ℝ) ≤ (((n + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  rw [Mfun_sub_eq B n _ ω x hsK, h0, sub_zero]
  have hδq : 1 < δ * ((n : ℝ) + 1) := by
    have := (div_le_iff₀ hδ).1 hδn
    nlinarith
  have hτ : ((τ n (stepIndex n t) : ℝ≥0) : ℝ) = (stepIndex n t : ℝ) / ((n : ℝ) + 1) := rfl
  have hτt : ((τ n (stepIndex n t) : ℝ≥0) : ℝ) ≤ t := by
    rw [hτ, div_le_iff₀ hq]
    nlinarith
  have hkey : (t : ℝ) - δ < (stepIndex n t : ℝ) / ((n : ℝ) + 1) := by
    rw [lt_div_iff₀ hq]
    nlinarith
  apply hδ' t ⟨zero_le, ht⟩ (τ n (stepIndex n t)) ⟨zero_le, ?_⟩ ?_
  · exact NNReal.coe_le_coe.1 (hτt.trans htT)
  · rw [NNReal.dist_eq, abs_sub_lt_iff, hτ]
    constructor
    · linarith
    · rw [hτ] at hτt
      linarith

lemma Mfun_time_one (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) (x : ℕ) (hx : x ≤ n) (h0 : B 0 ω = 0) :
    Mfun B n (n + 1) (ω, x) = 2 * B 1 ω := by
  have hk : n + 1 ≤ K n x := by
    rw [K_eq hx]
    exact succ_le_L n
  have h := Mfun_sub_eq B n (n + 1) ω x hk
  rw [τ_one, h0, Mfun_zero'] at h
  linarith

/-! ### The non-degeneracy of `B 1` -/

lemma gaussian_half_aux :
    (gaussianReal 0 1 (Ici (0 : ℝ))) + gaussianReal 0 1 (Ici (0 : ℝ)) = 1 := by
  haveI := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) one_ne_zero
  have hsym : gaussianReal 0 1 (Iio (0 : ℝ)) = gaussianReal 0 1 (Ioi (0 : ℝ)) := by
    have hm := gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [neg_zero] at hm
    calc gaussianReal 0 1 (Iio (0 : ℝ))
        = ((gaussianReal 0 1).map (fun x : ℝ => -x)) (Iio (0 : ℝ)) := by rw [hm]
      _ = gaussianReal 0 1 ((fun x : ℝ => -x) ⁻¹' Iio (0 : ℝ)) :=
          Measure.map_apply measurable_neg measurableSet_Iio
      _ = gaussianReal 0 1 (Ioi (0 : ℝ)) := by
          congr 1
          ext x
          simp
  have hIci : gaussianReal 0 1 (Ici (0 : ℝ)) = gaussianReal 0 1 (Ioi (0 : ℝ)) :=
    (measure_congr Ioi_ae_eq_Ici).symm
  have htot := prob_add_prob_compl (μ := gaussianReal 0 1) (measurableSet_Ici (a := (0 : ℝ)))
  rw [Set.compl_Ici, hsym, ← hIci] at htot
  exact htot

end OMA.mo_23969_proof

theorem OMA.solution : type_of% @OMA.S_mo_23969.main := by
  intro Ω m P hP B hBm hB
  have hmeas1 : Measurable (fun z : Ω × ℕ => B 1 z.1) := (hBm 1).comp measurable_fst
  have hmap1 : (P.prod OMA.S_mo_23969.auxiliary).map (fun z : Ω × ℕ => B 1 z.1) =
      ProbabilityTheory.gaussianReal 0 1 := by
    rw [show (fun z : Ω × ℕ => B 1 z.1) = B 1 ∘ Prod.fst from rfl,
      ← MeasureTheory.Measure.map_map (hBm 1) measurable_fst,
      (MeasureTheory.measurePreserving_fst :
        MeasureTheory.MeasurePreserving Prod.fst (P.prod OMA.S_mo_23969.auxiliary) P).map_eq,
      (hB.hasLaw_eval 1).map_eq]
  have hgood : ∀ᵐ z ∂(P.prod OMA.S_mo_23969.auxiliary),
      Continuous (fun t => B t z.1) ∧ B 0 z.1 = 0 :=
    (MeasureTheory.measurePreserving_fst :
      MeasureTheory.MeasurePreserving Prod.fst (P.prod OMA.S_mo_23969.auxiliary) P
      ).quasiMeasurePreserving.ae (hB.cont.and hB.eval_zero_ae_eq_zero)
  refine ⟨OMA.mo_23969_proof.filt m, OMA.mo_23969_proof.Mfun B,
    fun n => OMA.mo_23969_proof.Mfun_martingale hBm hB n,
    fun n z => OMA.mo_23969_proof.Mfun_zero B n z, ?_, ?_, ?_⟩
  · filter_upwards [hgood] with ⟨ω, x⟩ hz T
    exact OMA.mo_23969_proof.conv_uniform B ω x hz.1 hz.2 T
  · intro hI
    have h := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.1 hI)
      (Set.Ici 0) (Set.Ici 0) measurableSet_Ici measurableSet_Ici
    rw [Set.inter_self] at h
    have hp : (P.prod OMA.S_mo_23969.auxiliary) ((fun z : Ω × ℕ => B 1 z.1) ⁻¹' Set.Ici 0) =
        ProbabilityTheory.gaussianReal 0 1 (Set.Ici 0) := by
      rw [← MeasureTheory.Measure.map_apply hmeas1 measurableSet_Ici, hmap1]
    rw [hp] at h
    have hsum := OMA.mo_23969_proof.gaussian_half_aux
    have hne : ProbabilityTheory.gaussianReal 0 1 (Set.Ici (0 : ℝ)) ≠ ⊤ :=
      MeasureTheory.measure_ne_top _ _
    have e1 : (ProbabilityTheory.gaussianReal 0 1 (Set.Ici (0 : ℝ)) +
        ProbabilityTheory.gaussianReal 0 1 (Set.Ici (0 : ℝ))).toReal = 1 := by
      rw [hsum]
      simp
    rw [ENNReal.toReal_add hne hne] at e1
    have e2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul] at e2
    nlinarith
  · intro hD
    have hX : ∀ n, AEMeasurable (fun z => OMA.mo_23969_proof.Mfun B n (n + 1) z)
        (P.prod OMA.S_mo_23969.auxiliary) :=
      fun n => (OMA.mo_23969_proof.Mfun_measurable hBm n (n + 1)).aemeasurable
    have hZm : Measurable (fun z : Ω × ℕ => 2 * B 1 z.1) := measurable_const.mul hmeas1
    have hae : ∀ᵐ z ∂(P.prod OMA.S_mo_23969.auxiliary),
        Filter.Tendsto (fun n => OMA.mo_23969_proof.Mfun B n (n + 1) z) Filter.atTop
          (nhds (2 * B 1 z.1)) := by
      filter_upwards [hgood] with ⟨ω, x⟩ hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop x] with n hn
      exact (OMA.mo_23969_proof.Mfun_time_one B n ω x hn hz.2).symm
    have h1 := MeasureTheory.tendstoInDistribution_of_ae_tendsto hX hZm.aemeasurable hae
    have huniq := MeasureTheory.tendstoInDistribution_unique
      (fun n => OMA.mo_23969_proof.Mfun B n (n + 1)) h1 hD
    rw [MeasureTheory.Measure.map_id] at huniq
    have hmap : (P.prod OMA.S_mo_23969.auxiliary).map (fun z : Ω × ℕ => 2 * B 1 z.1) =
        (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ => 2 * x) := by
      rw [← hmap1, MeasureTheory.Measure.map_map
        (by fun_prop : Measurable fun x : ℝ => 2 * x) hmeas1]
      all_goals rfl
    rw [hmap, ProbabilityTheory.gaussianReal_map_const_mul] at huniq
    have hv := congrArg (fun ν : MeasureTheory.Measure ℝ => ProbabilityTheory.variance id ν) huniq
    simp only [ProbabilityTheory.variance_id_gaussianReal] at hv
    norm_num at hv
