import OMAStatements.S_mo_115772
import Mathlib

namespace OMA.mo_115772_proof

open MeasureTheory Filter Set
open scoped NNReal ENNReal
open OMA.S_mo_115772

/-! ## Rational times and levels -/

/-- Rational times. -/
noncomputable abbrev qt (q : ℚ) : ℝ≥0 := Real.toNNReal q

/-- Levels increasing to `a`. -/
noncomputable def lvl (a : ℝ) (i : ℕ) : ℝ := a - a / ((i : ℝ) + 2)

theorem lvl_lt {a : ℝ} (ha : 0 < a) (i : ℕ) : lvl a i < a := by
  have : 0 < a / ((i : ℝ) + 2) := div_pos ha (by positivity)
  unfold lvl
  linarith

theorem lvl_pos {a : ℝ} (ha : 0 < a) (i : ℕ) : 0 < lvl a i := by
  have h1 : (1 : ℝ) < (i : ℝ) + 2 := by
    have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
    linarith
  have := div_lt_self ha h1
  unfold lvl
  linarith

theorem lvl_mono {a : ℝ} (ha : 0 < a) {i k : ℕ} (h : i ≤ k) : lvl a i ≤ lvl a k := by
  have hik : (i : ℝ) ≤ k := by exact_mod_cast h
  have h2 : a / ((k : ℝ) + 2) ≤ a / ((i : ℝ) + 2) :=
    div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
  unfold lvl
  linarith

theorem lvl_strict {a : ℝ} (ha : 0 < a) (i : ℕ) : lvl a i < lvl a (i + 1) := by
  have h2 : a / (((i + 1 : ℕ) : ℝ) + 2) < a / ((i : ℝ) + 2) :=
    div_lt_div_of_pos_left ha (by positivity) (by push_cast; linarith)
  unfold lvl
  linarith

theorem exists_lvl {a : ℝ} (ha : 0 < a) (y : ℝ) (hy : y < a) : ∃ k : ℕ, y < lvl a k := by
  obtain ⟨k, hk⟩ := exists_nat_gt (a / (a - y))
  refine ⟨k, ?_⟩
  have hay : 0 < a - y := by linarith
  have h1 : a < k * (a - y) := (div_lt_iff₀ hay).1 hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : a / ((k : ℝ) + 2) < a - y := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  unfold lvl
  linarith

/-! ## Pathwise facts for a continuous path started at `0` -/

theorem rat_left {s0 : ℝ≥0} (hs0 : s0 ≠ 0) {O : Set ℝ≥0} (hO : IsOpen O) (hs : s0 ∈ O) :
    ∃ r : ℚ, qt r < s0 ∧ qt r ∈ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO s0 hs
  have hpos : (0 : ℝ) < s0 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs0)
  obtain ⟨q, hq1, hq2⟩ :=
    exists_rat_btwn (show max ((s0 : ℝ) - ε) 0 < s0 from max_lt (by linarith) hpos)
  have hq0 : (0 : ℝ) ≤ q := le_trans (le_max_right _ _) hq1.le
  have hm := le_max_left ((s0 : ℝ) - ε) 0
  refine ⟨q, (Real.toNNReal_lt_iff_lt_coe hq0).2 hq2, hball ?_⟩
  rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_sub_lt_iff]
  constructor <;> linarith

theorem not_all_cond {x : ℝ≥0 → ℝ} (hx : Continuous x) {a : ℝ} (ha : 0 < a) (t : ℝ≥0)
    (hlt : ∀ y : ℝ≥0, y ≤ t → x y < a) :
    ¬ ∀ k : ℕ, ∃ r : ℚ, qt r < t ∧ lvl a k < x (qt r) := by
  intro hall
  have h0t : (0 : ℝ≥0) ≤ t := by simp
  obtain ⟨m0, hm0, hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMaxOn
    ⟨0, ⟨le_rfl, h0t⟩⟩ hx.continuousOn
  have hM : x m0 < a := hlt m0 hm0.2
  obtain ⟨k, hk⟩ := exists_lvl ha (x m0) hM
  obtain ⟨r, hr1, hr2⟩ := hall k
  have hr0 : (0 : ℝ≥0) ≤ qt r := by simp
  have : x (qt r) ≤ x m0 := isMaxOn_iff.1 hmax (qt r) ⟨hr0, hr1.le⟩
  linarith

theorem hit_le_iff {x : ℝ≥0 → ℝ} (hx : Continuous x) (hx0 : x 0 = 0) {a : ℝ} (ha : 0 < a)
    (t : ℝ≥0) :
    firstHit x a ≤ ((t : ℝ≥0) : ℝ≥0∞) ↔ ∀ k : ℕ, ∃ r : ℚ, qt r < t ∧ lvl a k < x (qt r) := by
  have hcl : IsClosed {y : ℝ≥0 | a ≤ x y} := isClosed_le continuous_const hx
  have hbdd : BddBelow {y : ℝ≥0 | a ≤ x y} := ⟨0, fun y _ => by simp⟩
  unfold firstHit
  split_ifs with hne
  · have hmem := hcl.csInf_mem hne hbdd
    have hmem' : a ≤ x (sInf {y : ℝ≥0 | a ≤ x y}) := hmem
    rw [ENNReal.coe_le_coe]
    constructor
    · intro hle k
      have hs0 : sInf {y : ℝ≥0 | a ≤ x y} ≠ 0 := by
        intro h0
        rw [h0, hx0] at hmem'
        linarith
      obtain ⟨r, hr1, hr2⟩ := rat_left hs0 (isOpen_lt continuous_const hx)
        (show lvl a k < x (sInf {y : ℝ≥0 | a ≤ x y}) from lt_of_lt_of_le (lvl_lt ha k) hmem')
      exact ⟨r, lt_of_lt_of_le hr1 hle, hr2⟩
    · intro hall
      by_contra hlt
      push_neg at hlt
      refine not_all_cond hx ha t ?_ hall
      intro y hy
      by_contra hya
      push_neg at hya
      exact notMem_of_lt_csInf (lt_of_le_of_lt hy hlt) hbdd hya
  · constructor
    · intro h
      exact absurd h (by simp)
    · intro hall
      exfalso
      refine not_all_cond hx ha t ?_ hall
      intro y _
      by_contra hya
      push_neg at hya
      exact hne ⟨y, hya⟩

theorem strict_gap {x : ℝ≥0 → ℝ} (hx : Continuous x) (hx0 : x 0 = 0) {a : ℝ} (ha : 0 < a)
    (hfin : firstHit x a ≠ ⊤) (k : ℕ) :
    ∃ s : ℝ≥0, (∃ r : ℚ, qt r < s ∧ lvl a k < x (qt r)) ∧
      ¬ (∃ r : ℚ, qt r < s ∧ lvl a (k + 1) < x (qt r)) := by
  have hne : ({y : ℝ≥0 | a ≤ x y}).Nonempty := by
    by_contra hne
    apply hfin
    unfold firstHit
    rw [if_neg hne]
  obtain ⟨y0, hy0⟩ := hne
  have hy0' : a ≤ x y0 := hy0
  have hcl : IsClosed {y : ℝ≥0 | lvl a (k + 1) ≤ x y} := isClosed_le continuous_const hx
  have hbdd : BddBelow {y : ℝ≥0 | lvl a (k + 1) ≤ x y} := ⟨0, fun y _ => by simp⟩
  have hHne : ({y : ℝ≥0 | lvl a (k + 1) ≤ x y}).Nonempty :=
    ⟨y0, le_trans (lvl_lt ha (k + 1)).le hy0'⟩
  have hmem := hcl.csInf_mem hHne hbdd
  have hmem' : lvl a (k + 1) ≤ x (sInf {y : ℝ≥0 | lvl a (k + 1) ≤ x y}) := hmem
  have hs0 : sInf {y : ℝ≥0 | lvl a (k + 1) ≤ x y} ≠ 0 := by
    intro h0
    rw [h0, hx0] at hmem'
    linarith [lvl_pos ha (k + 1)]
  refine ⟨sInf {y : ℝ≥0 | lvl a (k + 1) ≤ x y}, ?_, ?_⟩
  · obtain ⟨r, hr1, hr2⟩ := rat_left hs0 (isOpen_lt continuous_const hx)
      (show lvl a k < x (sInf {y : ℝ≥0 | lvl a (k + 1) ≤ x y}) from
        lt_of_lt_of_le (lvl_strict ha k) hmem')
    exact ⟨r, hr1, hr2⟩
  · rintro ⟨r, hr1, hr2⟩
    exact notMem_of_lt_csInf hr1 hbdd hr2.le

/-- Two extended reals are equal if they lie below the same finite reals. -/
theorem ennreal_eq_of_le_iff {x y : ℝ≥0∞} (h : ∀ t : ℝ≥0, x ≤ t ↔ y ≤ t) : x = y := by
  apply le_antisymm
  · by_cases hy : y = ⊤
    · rw [hy]
      exact le_top
    · lift y to ℝ≥0 using hy
      exact (h y).2 le_rfl
  · by_cases hx : x = ⊤
    · rw [hx]
      exact le_top
    · lift x to ℝ≥0 using hx
      exact (h x).1 le_rfl

/-! ## The raw stopping time -/

section construction

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {A : ℝ≥0 → Ω → ℝ}

/-- Raw versions at later rational times of the events `{A r > level}`. -/
noncomputable def ver (hA : AugmentedAdapted F P A) (a : ℝ) (r u : ℚ) (i : ℕ) : Set Ω := by
  classical
  exact if h : qt r < qt u then
    Classical.choose (hA (qt r) (qt u) h (Ioi (lvl a i)) measurableSet_Ioi) else ∅

theorem ver_meas (hA : AugmentedAdapted F P A) (a : ℝ) (r u : ℚ) (i : ℕ) :
    MeasurableSet[F (qt u)] (ver hA a r u i) := by
  unfold ver
  split_ifs with h
  · exact (Classical.choose_spec (hA (qt r) (qt u) h (Ioi (lvl a i)) measurableSet_Ioi)).1
  · exact @MeasurableSet.empty _ (F (qt u))

theorem ver_ae (hA : AugmentedAdapted F P A) (a : ℝ) (r u : ℚ) (i : ℕ) (h : qt r < qt u) :
    ver hA a r u i =ᵐ[P] (A (qt r) ⁻¹' Ioi (lvl a i)) := by
  unfold ver
  rw [dif_pos h]
  exact (Classical.choose_spec (hA (qt r) (qt u) h (Ioi (lvl a i)) measurableSet_Ioi)).2

/-- Level-`k` approximation, read off the raw versions. -/
noncomputable def approx (hA : AugmentedAdapted F P A) (a : ℝ) (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (u : ℚ) (_ : ∀ i, i ≤ k → ∃ r : ℚ, qt r < qt u ∧ ω ∈ ver hA a r u i),
    ((qt u : ℝ≥0) : ℝ≥0∞)

theorem approx_lt_iff (hA : AugmentedAdapted F P A) (a : ℝ) (k : ℕ) (ω : Ω) (s : ℝ≥0∞) :
    approx hA a k ω < s ↔
      ∃ u : ℚ, (∀ i, i ≤ k → ∃ r : ℚ, qt r < qt u ∧ ω ∈ ver hA a r u i) ∧
        ((qt u : ℝ≥0) : ℝ≥0∞) < s := by
  unfold approx
  simp only [iInf_lt_iff, exists_prop]

theorem approx_mono (hA : AugmentedAdapted F P A) (a : ℝ) (ω : Ω) {k k' : ℕ} (hk : k ≤ k') :
    approx hA a k ω ≤ approx hA a k' ω := by
  unfold approx
  exact iInf_mono fun u => iInf_mono' fun h => ⟨fun i hi => h i (le_trans hi hk), le_rfl⟩

theorem meas_approx_lt (hA : AugmentedAdapted F P A) (a : ℝ) (k : ℕ) (s : ℝ≥0) :
    MeasurableSet[F s] {ω | approx hA a k ω < ((s : ℝ≥0) : ℝ≥0∞)} := by
  have hset : {ω | approx hA a k ω < ((s : ℝ≥0) : ℝ≥0∞)} =
      ⋃ (u : ℚ) (_ : qt u < s), ⋂ (i : ℕ) (_ : i ≤ k),
        ⋃ (r : ℚ) (_ : qt r < qt u), ver hA a r u i := by
    ext ω
    rw [Set.mem_setOf_eq, approx_lt_iff]
    simp only [Set.mem_iUnion, Set.mem_iInter, exists_prop, ENNReal.coe_lt_coe]
    constructor
    · rintro ⟨u, h1, h2⟩
      exact ⟨u, h2, h1⟩
    · rintro ⟨u, h2, h1⟩
      exact ⟨u, h1, h2⟩
  rw [hset]
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun hu =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => ?_
  exact F.mono hu.le _ (ver_meas hA a r u i)

theorem meas_approx_le (hA : AugmentedAdapted F P A) (a : ℝ) (k : ℕ) (s t : ℝ≥0) (hst : s < t) :
    MeasurableSet[F t] {ω | approx hA a k ω ≤ ((s : ℝ≥0) : ℝ≥0∞)} := by
  have hset : {ω | approx hA a k ω ≤ ((s : ℝ≥0) : ℝ≥0∞)} =
      ⋂ (q : ℚ) (_ : s < qt q ∧ qt q < t), {ω | approx hA a k ω < ((qt q : ℝ≥0) : ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h q hq
      exact lt_of_le_of_lt h (ENNReal.coe_lt_coe.2 hq.1)
    · intro h
      by_contra hgt
      push_neg at hgt
      obtain ⟨q, _, hq1, hq2⟩ :=
        ENNReal.lt_iff_exists_rat_btwn.1 (lt_min hgt (ENNReal.coe_lt_coe.2 hst))
      have h3 := h q ⟨ENNReal.coe_lt_coe.1 hq1,
        ENNReal.coe_lt_coe.1 (lt_of_lt_of_le hq2 (min_le_right _ _))⟩
      exact absurd h3 (not_lt.2 (le_trans hq2.le (min_le_left _ _)))
  rw [hset]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun hq =>
    F.mono hq.2.le _ (meas_approx_lt hA a k (qt q))

theorem meas_between (hA : AugmentedAdapted F P A) (a : ℝ) (mm k : ℕ) (t : ℝ≥0) :
    MeasurableSet[F t] {ω | approx hA a mm ω < approx hA a k ω ∧
      approx hA a k ω < ((t : ℝ≥0) : ℝ≥0∞)} := by
  have hset : {ω | approx hA a mm ω < approx hA a k ω ∧
      approx hA a k ω < ((t : ℝ≥0) : ℝ≥0∞)} =
      ⋃ (q : ℚ) (_ : qt q < t), ({ω | approx hA a mm ω < ((qt q : ℝ≥0) : ℝ≥0∞)} ∩
        {ω | approx hA a k ω ≤ ((qt q : ℝ≥0) : ℝ≥0∞)}ᶜ ∩
          {ω | approx hA a k ω < ((t : ℝ≥0) : ℝ≥0∞)}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff, not_le,
      exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨q, _, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h1
      exact ⟨q, ENNReal.coe_lt_coe.1 (lt_trans hq2 h2), ⟨hq1, hq2⟩, h2⟩
    · rintro ⟨q, _, ⟨hq1, hq2⟩, h2⟩
      exact ⟨lt_trans hq1 hq2, h2⟩
  rw [hset]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_
  exact ((F.mono hq.le _ (meas_approx_lt hA a mm (qt q))).inter
    (meas_approx_le hA a k (qt q) t hq).compl).inter (meas_approx_lt hA a k t)

/-- The approximations are eventually constant. -/
def attained (hA : AugmentedAdapted F P A) (a : ℝ) (ω : Ω) : Prop :=
  ∃ mm : ℕ, ∀ k, mm ≤ k → approx hA a k ω ≤ approx hA a mm ω

/-- The raw stopping time: the supremum of the approximations, or `⊤` if they stabilise. -/
noncomputable def stopT (hA : AugmentedAdapted F P A) (a : ℝ) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact if attained hA a ω then ⊤ else ⨆ k, approx hA a k ω

theorem stopT_le_iff (hA : AugmentedAdapted F P A) (a : ℝ) (ω : Ω) (t : ℝ≥0) :
    stopT hA a ω ≤ ((t : ℝ≥0) : ℝ≥0∞) ↔
      (∀ k, approx hA a k ω < ((t : ℝ≥0) : ℝ≥0∞)) ∧ ¬ attained hA a ω := by
  unfold stopT
  split_ifs with hat
  · constructor
    · intro h
      exact absurd h (by simp)
    · rintro ⟨_, h⟩
      exact absurd hat h
  · constructor
    · intro hle
      refine ⟨fun k => ?_, hat⟩
      rcases (le_trans (le_iSup (fun k => approx hA a k ω) k) hle).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hat
        refine ⟨k, fun j _ => ?_⟩
        rw [h]
        exact le_trans (le_iSup (fun k => approx hA a k ω) j) hle
    · rintro ⟨hall, _⟩
      exact iSup_le fun k => (hall k).le

theorem stopT_isStoppingTime (hA : AugmentedAdapted F P A) (a : ℝ) :
    IsStoppingTime F (stopT hA a) := by
  intro t
  show MeasurableSet[F t] {ω | stopT hA a ω ≤ ((t : ℝ≥0) : ℝ≥0∞)}
  have hset : {ω | stopT hA a ω ≤ ((t : ℝ≥0) : ℝ≥0∞)} =
      (⋂ k, {ω | approx hA a k ω < ((t : ℝ≥0) : ℝ≥0∞)}) \
        ⋃ (mm : ℕ), ⋂ (k : ℕ) (_ : mm ≤ k),
          ({ω | approx hA a k ω < ((t : ℝ≥0) : ℝ≥0∞)} \
            {ω | approx hA a mm ω < approx hA a k ω ∧
              approx hA a k ω < ((t : ℝ≥0) : ℝ≥0∞)}) := by
    ext ω
    rw [Set.mem_setOf_eq, stopT_le_iff]
    constructor
    · rintro ⟨hall, hna⟩
      refine ⟨Set.mem_iInter.2 hall, ?_⟩
      intro hU
      obtain ⟨mm, hmm⟩ := Set.mem_iUnion.1 hU
      apply hna
      refine ⟨mm, fun k hk => ?_⟩
      have hk' := Set.mem_iInter₂.1 hmm k hk
      by_contra hlt
      push_neg at hlt
      exact hk'.2 ⟨hlt, hk'.1⟩
    · rintro ⟨hall, hnU⟩
      have hall' : ∀ k, approx hA a k ω < ((t : ℝ≥0) : ℝ≥0∞) := Set.mem_iInter.1 hall
      refine ⟨hall', ?_⟩
      rintro ⟨mm, hmm⟩
      apply hnU
      refine Set.mem_iUnion.2 ⟨mm, Set.mem_iInter₂.2 fun k hk => ⟨hall' k, fun h => ?_⟩⟩
      exact absurd (hmm k hk) (not_le.2 h.1)
  rw [hset]
  exact (MeasurableSet.iInter fun k => meas_approx_lt hA a k t).diff
    (MeasurableSet.iUnion fun mm => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      (meas_approx_lt hA a k t).diff (meas_between hA a mm k t))

theorem stopT_ae (hA : AugmentedAdapted F P A)
    (hpaths : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Continuous (fun t => A t ω)) (a : ℝ) (ha : 0 < a) :
    stopT hA a =ᵐ[P] (fun ω => firstHit (fun t => A t ω) a) := by
  have hver : ∀ᵐ ω ∂P, ∀ r u : ℚ, ∀ i : ℕ, qt r < qt u →
      (ω ∈ ver hA a r u i ↔ lvl a i < A (qt r) ω) := by
    rw [ae_all_iff]
    intro r
    rw [ae_all_iff]
    intro u
    rw [ae_all_iff]
    intro i
    by_cases h : qt r < qt u
    · filter_upwards [(ver_ae hA a r u i h).mem_iff] with ω hω
      intro _
      exact hω
    · exact Filter.Eventually.of_forall fun ω h' => absurd h' h
  filter_upwards [hpaths, hver] with ω hp hv
  obtain ⟨h0, hc⟩ := hp
  have G1 : ∀ (k : ℕ) (s : ℝ≥0), approx hA a k ω < ((s : ℝ≥0) : ℝ≥0∞) ↔
      ∃ r : ℚ, qt r < s ∧ lvl a k < A (qt r) ω := by
    intro k s
    rw [approx_lt_iff]
    constructor
    · rintro ⟨u, hu, hus⟩
      obtain ⟨r, hr, hmem⟩ := hu k le_rfl
      exact ⟨r, lt_trans hr (ENNReal.coe_lt_coe.1 hus), (hv r u k hr).1 hmem⟩
    · rintro ⟨r, hrs, hlv⟩
      obtain ⟨u, _, hu1, hu2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 hrs
      exact ⟨u, fun i hi => ⟨r, hu1, (hv r u i hu1).2 (lt_of_le_of_lt (lvl_mono ha hi) hlv)⟩,
        ENNReal.coe_lt_coe.2 hu2⟩
  apply ennreal_eq_of_le_iff
  intro t
  rw [stopT_le_iff, hit_le_iff hc h0 ha t]
  constructor
  · rintro ⟨hall, _⟩ k
    exact (G1 k t).1 (hall k)
  · intro hall
    refine ⟨fun k => (G1 k t).2 (hall k), ?_⟩
    rintro ⟨mm, hmm⟩
    have hfin : firstHit (fun t => A t ω) a ≠ ⊤ := by
      intro htop
      have h1 := (hit_le_iff hc h0 ha t).2 hall
      rw [htop] at h1
      exact absurd h1 (by simp)
    obtain ⟨s, hs1, hs2⟩ := strict_gap hc h0 ha hfin mm
    have h1 : approx hA a mm ω < ((s : ℝ≥0) : ℝ≥0∞) := (G1 mm s).2 hs1
    have h2 : ¬ approx hA a (mm + 1) ω < ((s : ℝ≥0) : ℝ≥0∞) :=
      fun h => hs2 ((G1 (mm + 1) s).1 h)
    exact h2 (lt_of_le_of_lt (hmm (mm + 1) (Nat.le_succ mm)) h1)

end construction

theorem core {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (A : ℝ≥0 → Ω → ℝ) (hA : AugmentedAdapted F P A)
    (hpaths : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Continuous (fun t => A t ω)) (a : ℝ) (ha : 0 < a) :
    ∃ S : Ω → ℝ≥0∞, IsStoppingTime F S ∧
      S =ᵐ[P] (fun ω => firstHit (fun t => A t ω) a) :=
  ⟨stopT hA a, stopT_isStoppingTime hA a, stopT_ae hA hpaths a ha⟩

end OMA.mo_115772_proof

theorem OMA.solution : type_of% @OMA.S_mo_115772.main := by
  intro Ω m P _ F A hA hpaths a ha
  exact OMA.mo_115772_proof.core P F A hA hpaths a ha
