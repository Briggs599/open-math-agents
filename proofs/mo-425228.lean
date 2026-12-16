import OMAStatements.S_mo_425228
import Mathlib

/-! Own disproof. The statement asks for a Schauder-type basis of the Hardy space for EVERY
filtered probability space. Take `Ω = Unit`, the constant filtration and the Dirac measure.
Every local martingale started at `0` is then identically `0` (conditional expectations on a
point are the identity), so every decomposition has `A = X` and `hardyNorm 1 X ≥ TV(X)`.
Each basis vector `e i` therefore has bounded variation, hence countably many discontinuities.
Pick `s > 0` where all `e i` are continuous and let `X = 1_{[s, ∞)}` (càdlàg, finite norm).
A partial sum `Y` of the expansion is continuous at `s`, while `X` jumps by `1` there, so
`TV(X - Y) ≥ 1/2` for every partial sum: the expansion cannot converge. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace OMA.D69Disproof425228

open OMA.S_mo_425228

lemma ae_unit {p : Unit → Prop} (h : ∀ᵐ ω ∂(Measure.dirac ()), p ω) : p () := by
  by_contra hp
  rw [ae_iff] at h
  have hset : {a : Unit | ¬ p a} = Set.univ :=
    Set.eq_univ_of_forall (fun a => by cases a; exact hp)
  rw [hset, measure_univ] at h
  exact one_ne_zero h

lemma sm_unit {m : MeasurableSpace Unit} (f : Unit → ℝ) : StronglyMeasurable[m] f := by
  have hf : f = fun _ => f () := funext fun u => by cases u; rfl
  rw [hf]
  exact stronglyMeasurable_const

lemma adapt_unit {F : Filtration ℝ≥0 (by infer_instance : MeasurableSpace Unit)}
    (u : ℝ≥0 → Unit → ℝ) : Adapted F u := by
  intro t
  first
    | exact sm_unit _
    | exact (sm_unit _).measurable

/-- The constant filtration on a point. -/
def Fc : Filtration ℝ≥0 (by infer_instance : MeasurableSpace Unit) where
  seq := fun _ => by infer_instance
  mono' := fun _ _ _ => le_rfl
  le' := fun _ => le_rfl

lemma d69_coe_zero_le (x : WithTop ℝ≥0) : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ x := by
  induction x using WithTop.recTopCoe with
  | top => exact le_top
  | coe a => exact WithTop.coe_le_coe.mpr (by simp)

lemma M_zero (X : Process Unit) (d : Decomposition Fc (Measure.dirac ()) X) (t : ℝ≥0) :
    d.M t () = 0 := by
  have hl := d.localM
  unfold LocalMartingale at hl
  obtain ⟨-, -, τ, hτ, hmart⟩ := hl
  have hτ' := ae_unit hτ
  have h0 : d.M 0 () = 0 := ae_unit d.initial
  obtain ⟨n, hn⟩ := (hτ'.2 t).exists
  have key := (hmart n).2.2 0 t (by simp)
  rw [condExp_of_stronglyMeasurable (Fc.le 0) (sm_unit _) Integrable.of_finite] at key
  have key' := ae_unit key
  have e1 : stoppedProcess d.M (τ n) t () = d.M t () := by
    show d.M (min (t : WithTop ℝ≥0) (τ n ())).untopA () = d.M t ()
    rw [min_eq_left hn]
    first
      | rfl
      | simp
  have e2 : stoppedProcess d.M (τ n) 0 () = d.M 0 () := by
    show d.M (min ((0 : ℝ≥0) : WithTop ℝ≥0) (τ n ())).untopA () = d.M 0 ()
    rw [min_eq_left (d69_coe_zero_le _)]
    first
      | rfl
      | simp
  rw [← e1, key', e2, h0]

lemma tv_le (X : Process Unit) :
    totalVariation (fun t => X t ()) ≤ hardyNorm 1 Fc (Measure.dirac ()) X := by
  unfold hardyNorm
  refine le_iInf fun d => ?_
  have hA : (fun t => d.A t ()) = fun t => X t () := by
    funext t
    have h := ae_unit d.decomposition
    rw [h t, M_zero X d t, zero_add]
  rw [lintegral_dirac]
  simp only [div_one, ENNReal.rpow_one]
  rw [hA]
  exact le_add_self

lemma mono_ind (s : ℝ≥0) : Monotone (fun t : ℝ≥0 => if s ≤ t then (1 : ℝ) else 0) := by
  intro a b hab
  by_cases ha : s ≤ a
  · simp [ha, ha.trans hab]
  · by_cases hb : s ≤ b <;> simp [ha, hb]

lemma cadlag_const (c : ℝ) : Cadlag (fun _ : ℝ≥0 => c) := by
  unfold Cadlag
  exact ⟨fun _ => continuousWithinAt_const, fun _ _ => ⟨c, tendsto_const_nhds⟩⟩

lemma cadlag_ind (s : ℝ≥0) : Cadlag (fun t : ℝ≥0 => if s ≤ t then (1 : ℝ) else 0) := by
  unfold Cadlag
  refine ⟨fun t => ?_, fun t _ => ?_⟩
  · by_cases ht : s ≤ t
    · have hc : ContinuousWithinAt (fun _ : ℝ≥0 => (1 : ℝ)) (Set.Ici t) t :=
        continuousWithinAt_const
      exact hc.congr (fun u hu => by simp [ht.trans hu]) (by simp [ht])
    · have hev : (fun _ : ℝ≥0 => (0 : ℝ)) =ᶠ[𝓝 t] (fun u => if s ≤ u then (1 : ℝ) else 0) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds (not_le.mp ht))
          (fun u hu => by simp [not_le.mpr (Set.mem_Iio.mp hu)])
      exact (continuousAt_const.congr hev).continuousWithinAt
  · first
      | exact ⟨_, (mono_ind s).tendsto_nhdsLT t⟩
      | exact ⟨_, (mono_ind s).tendsto_nhdsWithin_Iio t⟩

lemma tv_ind_ne_top (s : ℝ≥0) :
    totalVariation (fun t : ℝ≥0 => if s ≤ t then (1 : ℝ) else 0) ≠ ∞ := by
  unfold totalVariation
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ?_⟩
  have hmaps : Set.MapsTo (fun t : ℝ≥0 => if s ≤ t then (1 : ℝ) else 0) Set.univ
      (Set.Icc (0 : ℝ) 1) := by
    intro x _
    by_cases hx : s ≤ x <;> simp [hx]
  have h1 := eVariationOn.comp_le_of_monotoneOn (fun x : ℝ => x)
    (fun t : ℝ≥0 => if s ≤ t then (1 : ℝ) else 0) ((mono_ind s).monotoneOn _) hmaps
  have h2 : eVariationOn (fun x : ℝ => x) (Set.Icc (0 : ℝ) 1) ≠ ∞ := by
    first
      | (have h3 := (monotoneOn_id (s := Set.Icc (0 : ℝ) 1)).eVariationOn_eq
          (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
         rw [Set.inter_self] at h3
         exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3.le)
      | (have h3 := (monotoneOn_id (s := Set.Icc (0 : ℝ) 1)).eVariationOn_le
          (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
         rw [Set.inter_self] at h3
         exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3)
  exact ne_top_of_le_ne_top h2 h1

lemma localM_zero : LocalMartingale Fc (Measure.dirac ()) (0 : Process Unit) := by
  unfold LocalMartingale
  refine ⟨adapt_unit _, ae_of_all _ (fun _ => cadlag_const 0), fun _ _ => ⊤,
    ae_of_all _ (fun _ => ⟨monotone_const, fun t => ?_⟩), fun n => ⟨fun j => ?_, ?_⟩⟩
  · first
      | exact Filter.Eventually.of_forall (fun _ => le_top)
      | exact Filter.eventually_of_forall (fun _ => le_top)
  · first
      | exact Subsingleton.measurableSet
      | exact MeasurableSet.const _
  · first
      | exact martingale_zero _ _ _
      | exact martingale_zero _ _
      | (rw [stoppedProcess_const_top]; exact martingale_zero _ _ _)

lemma qv_zero (k : ℕ) :
    TendstoInMeasure (Measure.dirac ()) (sumSquaredIncrements (0 : Process Unit) (k : ℝ≥0))
      atTop ((0 : ℕ → Unit → ℝ≥0) k) := by
  have hS : sumSquaredIncrements (0 : Process Unit) (k : ℝ≥0) = fun _ _ => 0 := by
    funext n ω
    simp [sumSquaredIncrements]
  rw [hS]
  unfold TendstoInMeasure
  intro ε hε
  simpa [hε.ne'] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

noncomputable def dInd (s : ℝ≥0) :
    Decomposition Fc (Measure.dirac ()) (fun t _ => if s ≤ t then (1 : ℝ) else 0) where
  M := 0
  A := fun t _ => if s ≤ t then (1 : ℝ) else 0
  q := 0
  localM := localM_zero
  initial := ae_of_all _ (fun _ => rfl)
  adaptedA := adapt_unit _
  variationA := ae_of_all _ (fun _ => ((mono_ind s).monotoneOn _).locallyBoundedVariationOn)
  decomposition := ae_of_all _ (fun _ _ => (zero_add _).symm)
  quadraticVariation := qv_zero

lemma hardy_ind_ne_top (s : ℝ≥0) :
    hardyNorm 1 Fc (Measure.dirac ()) (fun t _ => if s ≤ t then (1 : ℝ) else 0) ≠ ∞ := by
  unfold hardyNorm
  refine ne_top_of_le_ne_top ?_ (iInf_le _ (dInd s))
  rw [lintegral_dirac]
  simp only [div_one, ENNReal.rpow_one]
  refine ENNReal.add_ne_top.mpr ⟨?_, tv_ind_ne_top s⟩
  apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
  simp [dInd]

end OMA.D69Disproof425228

open OMA.S_mo_425228 OMA.D69Disproof425228 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425228.main) := by
  intro H
  obtain ⟨len, e, he⟩ := H 1 (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩) Unit _ Fc
    (Measure.dirac ()) inferInstance
  have hEbv : ∀ i, eVariationOn (fun t => (e i).val t ()) Set.univ ≠ ∞ := by
    intro i
    have h1 := tv_le (e i).val
    unfold totalVariation at h1
    exact ne_top_of_le_ne_top (e i).2.2.2 (le_trans le_add_self h1)
  have hEc : ∀ i, {t : ℝ≥0 | ¬ ContinuousAt (fun t => (e i).val t ()) t}.Countable := by
    intro i
    obtain ⟨p, q, hp, hq, hpq⟩ :=
      (BoundedVariationOn.locallyBoundedVariationOn (hEbv i)).exists_monotoneOn_sub_monotoneOn
    have hp' : Monotone p := monotoneOn_univ.mp hp
    have hq' : Monotone q := monotoneOn_univ.mp hq
    refine (hp'.countable_not_continuousAt.union hq'.countable_not_continuousAt).mono ?_
    intro t ht
    simp only [Set.mem_setOf_eq] at ht
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hcon
    apply ht
    rw [hpq]
    exact hcon.1.sub hcon.2
  have hD := Set.countable_iUnion hEc
  have hDR := hD.image (fun t : ℝ≥0 => (t : ℝ))
  obtain ⟨x, hx, hxD⟩ : ∃ x ∈ Set.Ioo (0 : ℝ) 1, x ∉ (fun t : ℝ≥0 => (t : ℝ)) ''
      (⋃ i, {t : ℝ≥0 | ¬ ContinuousAt (fun t => (e i).val t ()) t}) := by
    by_contra hcon
    push_neg at hcon
    have h1 : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) ≤ volume ((fun t : ℝ≥0 => (t : ℝ)) ''
        (⋃ i, {t : ℝ≥0 | ¬ ContinuousAt (fun t => (e i).val t ()) t})) := measure_mono hcon
    rw [hDR.measure_zero volume, Real.volume_Ioo] at h1
    norm_num at h1
  obtain ⟨s, rfl⟩ : ∃ s : ℝ≥0, (s : ℝ) = x := ⟨⟨x, hx.1.le⟩, rfl⟩
  have hs0 : (0 : ℝ) < s := hx.1
  have hcont : ∀ i, ContinuousAt (fun t => (e i).val t ()) s := by
    intro i
    by_contra hc
    exact hxD ⟨s, Set.mem_iUnion.mpr ⟨i, hc⟩, rfl⟩
  let Xs : HardyProcess 1 Fc (Measure.dirac ()) :=
    ⟨fun t _ => if s ≤ t then (1 : ℝ) else 0, adapt_unit _,
      ae_of_all _ (fun _ => cadlag_ind s), hardy_ind_ne_top s⟩
  obtain ⟨c, ⟨-, hc⟩, -⟩ := he Xs
  have hev := hc.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨n, hn⟩ := hev.exists
  have hTV := lt_of_le_of_lt (tv_le _) hn
  unfold totalVariation at hTV
  have hvar := lt_of_le_of_lt le_add_self hTV
  have hY : ContinuousAt (fun t : ℝ≥0 => ∑ i ∈ Finset.range n, c i * (e i).val t ()) s := by
    clear hn hTV hvar hev
    induction n with
    | zero =>
      simp only [Finset.sum_range_zero]
      exact continuousAt_const
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (continuousAt_const.mul (hcont k))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hY (1 / 2) (by norm_num)
  have hm0 : 0 < min (δ / 2) ((s : ℝ) / 2) := lt_min (by linarith) (by linarith)
  have hm1 : min (δ / 2) ((s : ℝ) / 2) ≤ (s : ℝ) / 2 := min_le_right _ _
  have hm2 : min (δ / 2) ((s : ℝ) / 2) ≤ δ / 2 := min_le_left _ _
  obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, (u : ℝ) = (s : ℝ) - min (δ / 2) ((s : ℝ) / 2) :=
    ⟨⟨(s : ℝ) - min (δ / 2) ((s : ℝ) / 2), by linarith⟩, rfl⟩
  have hus : u < s := by
    rw [← NNReal.coe_lt_coe, hu]
    linarith
  have hdist : dist u s < δ := by
    rw [NNReal.dist_eq, hu, abs_lt]
    constructor <;> linarith
  have hYu : dist (∑ i ∈ Finset.range n, c i * (e i).val u ())
      (∑ i ∈ Finset.range n, c i * (e i).val s ()) < 1 / 2 := hball hdist
  have hed := eVariationOn.edist_le
    (fun t => (fun t ω => Xs.val t ω - ∑ i ∈ Finset.range n, c i * (e i).val t ω) t ())
    (Set.mem_univ s) (Set.mem_univ u)
  have hlt := lt_of_le_of_lt hed hvar
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < 1 / 2 by norm_num)] at hlt
  change dist (((if s ≤ s then (1 : ℝ) else 0) - ∑ i ∈ Finset.range n, c i * (e i).val s ()))
    ((if s ≤ u then (1 : ℝ) else 0) - ∑ i ∈ Finset.range n, c i * (e i).val u ()) < 1 / 2 at hlt
  rw [if_pos le_rfl, if_neg (not_le.mpr hus), Real.dist_eq, abs_lt] at hlt
  rw [Real.dist_eq, abs_lt] at hYu
  obtain ⟨h1, h2⟩ := hlt
  obtain ⟨h3, h4⟩ := hYu
  linarith
