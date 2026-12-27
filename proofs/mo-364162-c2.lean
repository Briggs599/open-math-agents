import OMAStatements.S_mo_364162_c2
import Mathlib

/-!
Proof of `mo-364162-c2`.

Write `r x` for the local enclosing radius of `f` at `x` and `ρ` for the supremum of `r`.

* Lower bound. If `h` is continuous and bounded with uniform error `e`, then near `x` the
  values `f y` lie within `e + ε` of the single point `h x`, so `r x ≤ e + ε` for every `ε > 0`.
  Hence `ρ ≤ e` for every continuous bounded `h`.
* Attainment. For every `x` and `τ > 0` some open `U ∋ x` and some `z` satisfy
  `‖f y - z‖ ≤ ρ + τ` on `U`. Gluing such local constants by a partition of unity
  (`exists_continuous_forall_mem_convex_of_local_const`, the target sets being convex) gives
  a continuous `g₀` with error at most `ρ + c₀`.
  Improvement step: let `m = 2^{-k}` and let `γ > 0` be the uniform convexity constant for the
  separation `m / (ρ + 2)` on the unit ball. Suppose `g` has error at most `ρ + c` with
  `c ≤ γ m / 8`. Near `x`, take the local centre `z` (error `ρ + τ`, `τ ≤ γ m / 8`).
  If `‖z - g x‖ ≤ m` use `z`. Otherwise let `c₂` be the point of the segment from `g x` to `z`
  at distance `m` from `g x`. The values `f y` near `x` lie in both closed balls of radius
  `ρ + c + τ` about `g x` and about `c₂`, so by uniform convexity they lie within
  `ρ + c + τ - γ m / 4 ≤ ρ` of the midpoint. In both cases the new local point moves by at
  most `2 m`. Gluing again gives `g'` with error at most `ρ + c'` (any prescribed `c' ≥ τ`)
  and `‖g' - g‖ ≤ 2 m`.
  Iterating, the moves are summable, so the sequence converges uniformly to a continuous `g`
  whose error is at most `ρ`. By the lower bound its error is exactly `ρ`, and it is optimal.
-/

namespace OMA.mo364162c2_proof

open OMA.S_mo_364162_c2
open Filter Topology

/-- The set whose infimum is the local radius. -/
def RS {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] (f : K → E) (x : K) :
    Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ (U : Set K) (z : E), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ‖f y - z‖ ≤ r}

lemma lr_eq {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] (f : K → E) (x : K) :
    localRadius f x = sInf (RS f x) := rfl

lemma mem_RS {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] {f : K → E} {x : K}
    {r : ℝ} :
    r ∈ RS f x ↔ 0 ≤ r ∧ ∃ (U : Set K) (z : E), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ‖f y - z‖ ≤ r :=
  Iff.rfl

lemma RS_bdd {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] (f : K → E) (x : K) :
    BddBelow (RS f x) := by
  refine ⟨0, ?_⟩
  intro r hr
  exact (mem_RS.mp hr).1

lemma bound_mem {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] (f : K → E) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, ‖f x‖ ≤ B) (x : K) : B ∈ RS f x := by
  refine mem_RS.mpr ⟨hB0, Set.univ, 0, isOpen_univ, Set.mem_univ x, ?_⟩
  intro y _
  rw [sub_zero]
  exact hB y

lemma lr_nonneg {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] (f : K → E) (x : K) :
    0 ≤ localRadius f x := by
  rw [lr_eq]
  exact Real.sInf_nonneg (fun r hr => (mem_RS.mp hr).1)

lemma lr_le {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] (f : K → E) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, ‖f x‖ ≤ B) (x : K) : localRadius f x ≤ B := by
  rw [lr_eq]
  exact csInf_le (RS_bdd f x) (bound_mem f hB0 hB x)

/-- Every continuous bounded approximant has error at least the supremum of local radii. -/
lemma lower_bound {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] (f : K → E) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (h : K → E) (hc : Continuous h) (hb : boundedValues h) :
    sSup (Set.range (localRadius f)) ≤ supError f h := by
  obtain ⟨Bh, _, hBh⟩ := hb
  have hbdd : BddAbove (Set.range fun x => ‖f x - h x‖) := by
    refine ⟨B + Bh, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hB y) (hBh y))
  have hpt : ∀ y, ‖f y - h y‖ ≤ supError f h := fun y => le_csSup hbdd (Set.mem_range_self y)
  have he0 : 0 ≤ supError f h := Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact norm_nonneg _)
  refine Real.sSup_le ?_ he0
  rintro _ ⟨x, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [lr_eq]
  refine csInf_le (RS_bdd f x) (mem_RS.mpr ⟨by linarith, h ⁻¹' Metric.ball (h x) ε, h x,
    Metric.isOpen_ball.preimage hc, Set.mem_preimage.mpr (Metric.mem_ball_self hε), ?_⟩)
  intro y hy
  have h2 : ‖h y - h x‖ < ε := by
    have := Metric.mem_ball.mp (Set.mem_preimage.mp hy)
    rwa [dist_eq_norm] at this
  have h3 := norm_sub_le_norm_sub_add_norm_sub (f y) (h y) (h x)
  have h4 := hpt y
  linarith

/-- Uniform convexity at an arbitrary positive radius. -/
lemma uc_scaled {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε γ : ℝ}
    (hγ : ∀ ⦃x : E⦄, ‖x‖ ≤ 1 → ∀ ⦃y : E⦄, ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖x + y‖ ≤ 2 - γ)
    {r : ℝ} (hr : 0 < r) {a b : E} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hab : ε * r ≤ ‖a - b‖) :
    ‖a + b‖ ≤ (2 - γ) * r := by
  have hr' : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have h1 : ‖r⁻¹ • a‖ ≤ 1 := by
    rw [norm_smul_of_nonneg hr']
    calc r⁻¹ * ‖a‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left ha hr'
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have h2 : ‖r⁻¹ • b‖ ≤ 1 := by
    rw [norm_smul_of_nonneg hr']
    calc r⁻¹ * ‖b‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hb hr'
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have h3 : ε ≤ ‖r⁻¹ • a - r⁻¹ • b‖ := by
    rw [← smul_sub, norm_smul_of_nonneg hr']
    calc ε = r⁻¹ * (ε * r) := by
          rw [mul_comm ε r, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      _ ≤ r⁻¹ * ‖a - b‖ := mul_le_mul_of_nonneg_left hab hr'
  have key := hγ h1 h2 h3
  rw [← smul_add, norm_smul_of_nonneg hr'] at key
  calc ‖a + b‖ = r * (r⁻¹ * ‖a + b‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    _ ≤ r * (2 - γ) := mul_le_mul_of_nonneg_left key hr.le
    _ = (2 - γ) * r := mul_comm _ _

/-- One improvement step. -/
lemma step_lemma {K E : Type} [TopologicalSpace K] [NormalSpace K] [ParacompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : K → E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hloc : ∀ x : K, ∀ τ : ℝ, 0 < τ →
      ∃ (U : Set K) (z : E), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ‖f y - z‖ ≤ ρ + τ)
    {m γ c c' τ : ℝ} (hm : 0 < m) (hγ0 : 0 < γ)
    (hγ : ∀ ⦃x : E⦄, ‖x‖ ≤ 1 → ∀ ⦃y : E⦄, ‖y‖ ≤ 1 → m / (ρ + 2) ≤ ‖x - y‖ →
      ‖x + y‖ ≤ 2 - γ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hcγ : c ≤ γ * m / 8)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτc' : τ ≤ c') (hτγ : τ ≤ γ * m / 8) (hτm : τ ≤ m)
    (g : C(K, E)) (hfg : ∀ y, ‖f y - g y‖ ≤ ρ + c) :
    ∃ g' : C(K, E), (∀ y, ‖f y - g' y‖ ≤ ρ + c') ∧ ∀ y, ‖g' y - g y‖ ≤ 2 * m := by
  have hrpos : 0 < ρ + c + τ := by linarith
  suffices H : ∀ x : K, ∃ w : E, ∀ᶠ y in 𝓝 x,
      w ∈ Metric.closedBall (f y) (ρ + c') ∩ Metric.closedBall (g y) (2 * m) by
    obtain ⟨g', hg'⟩ := exists_continuous_forall_mem_convex_of_local_const
      (t := fun y => Metric.closedBall (f y) (ρ + c') ∩ Metric.closedBall (g y) (2 * m))
      (fun y => (convex_closedBall _ _).inter (convex_closedBall _ _)) H
    exact ⟨g', fun y => mem_closedBall_iff_norm'.mp (hg' y).1,
      fun y => mem_closedBall_iff_norm.mp (hg' y).2⟩
  intro x
  obtain ⟨U, z, hU, hxU, hz⟩ := hloc x τ hτ0
  have hgx : ∀ᶠ y in 𝓝 x, dist (g y) (g x) < τ :=
    Metric.tendsto_nhds.mp g.continuous.continuousAt τ hτ0
  rcases le_or_gt ‖z - g x‖ m with hD | hD
  · refine ⟨z, ?_⟩
    filter_upwards [hU.mem_nhds hxU, hgx] with y hyU hyg
    rw [dist_eq_norm] at hyg
    have e1 := hz y hyU
    have e2 := norm_sub_le_norm_sub_add_norm_sub z (g x) (g y)
    rw [norm_sub_rev (g x) (g y)] at e2
    exact Set.mem_inter (mem_closedBall_iff_norm'.mpr (by linarith))
      (mem_closedBall_iff_norm.mpr (by linarith))
  · have hD0 : 0 < ‖z - g x‖ := lt_trans hm hD
    obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = m / ‖z - g x‖ := ⟨_, rfl⟩
    have hlam0 : 0 < lam := by rw [hlam]; exact div_pos hm hD0
    have hlam1 : lam < 1 := by rw [hlam]; exact (div_lt_one hD0).mpr hD
    have hlamD : lam * ‖z - g x‖ = m := by rw [hlam]; exact div_mul_cancel₀ m hD0.ne'
    obtain ⟨c2, hc2⟩ : ∃ c2 : E, c2 = g x + lam • (z - g x) := ⟨_, rfl⟩
    have hsep : ‖c2 - g x‖ = m := by
      rw [hc2, add_sub_cancel_left, norm_smul_of_nonneg hlam0.le, hlamD]
    refine ⟨(1 / 2 : ℝ) • (g x + c2), ?_⟩
    filter_upwards [hU.mem_nhds hxU, hgx] with y hyU hyg
    rw [dist_eq_norm] at hyg
    have hp1 : ‖f y - g x‖ ≤ ρ + c + τ := by
      have e1 := norm_sub_le_norm_sub_add_norm_sub (f y) (g y) (g x)
      have e2 := hfg y
      linarith
    have hp2 : ‖f y - z‖ ≤ ρ + c + τ := by
      have e1 := hz y hyU
      linarith
    have hp3 : ‖f y - c2‖ ≤ ρ + c + τ := by
      have hdecomp : f y - c2 = (1 - lam) • (f y - g x) + lam • (f y - z) := by
        rw [hc2]
        module
      rw [hdecomp]
      calc ‖(1 - lam) • (f y - g x) + lam • (f y - z)‖
          ≤ ‖(1 - lam) • (f y - g x)‖ + ‖lam • (f y - z)‖ := norm_add_le _ _
        _ = (1 - lam) * ‖f y - g x‖ + lam * ‖f y - z‖ := by
          rw [norm_smul_of_nonneg (show (0 : ℝ) ≤ 1 - lam by linarith),
            norm_smul_of_nonneg hlam0.le]
        _ ≤ (1 - lam) * (ρ + c + τ) + lam * (ρ + c + τ) :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 (by linarith))
            (mul_le_mul_of_nonneg_left hp2 hlam0.le)
        _ = ρ + c + τ := by ring
    have hab : (f y - g x) - (f y - c2) = c2 - g x := by abel
    have hm2r : m ≤ 2 * (ρ + c + τ) := by
      have e1 := norm_sub_le_norm_sub_add_norm_sub c2 (f y) (g x)
      rw [norm_sub_rev c2 (f y), hsep] at e1
      linarith
    have hε0r : m / (ρ + 2) * (ρ + c + τ) ≤ ‖(f y - g x) - (f y - c2)‖ := by
      rw [hab, hsep]
      calc m / (ρ + 2) * (ρ + c + τ) ≤ m / (ρ + 2) * (ρ + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hm.le (by linarith))
        _ = m := div_mul_cancel₀ m (show (0 : ℝ) < ρ + 2 by linarith).ne'
    have huc := uc_scaled hγ hrpos hp1 hp3 hε0r
    have hw : f y - (1 / 2 : ℝ) • (g x + c2) = (1 / 2 : ℝ) • ((f y - g x) + (f y - c2)) := by
      module
    have hprod : γ * m ≤ γ * (2 * (ρ + c + τ)) := mul_le_mul_of_nonneg_left hm2r hγ0.le
    have hnw : ‖f y - (1 / 2 : ℝ) • (g x + c2)‖ ≤ ρ + c' := by
      rw [hw, norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    have hmv : ‖(1 / 2 : ℝ) • (g x + c2) - g y‖ ≤ 2 * m := by
      have h1 : (1 / 2 : ℝ) • (g x + c2) - g x = (1 / 2 : ℝ) • (c2 - g x) := by module
      have h2 : ‖(1 / 2 : ℝ) • (g x + c2) - g x‖ = 1 / 2 * m := by
        rw [h1, norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hsep]
      have h3 := norm_sub_le_norm_sub_add_norm_sub ((1 / 2 : ℝ) • (g x + c2)) (g x) (g y)
      rw [norm_sub_rev (g x) (g y)] at h3
      linarith
    exact Set.mem_inter (mem_closedBall_iff_norm'.mpr hnw) (mem_closedBall_iff_norm.mpr hmv)

/-- Existence of a continuous approximant with error at most the supremum of local radii. -/
lemma construct {K E : Type} [TopologicalSpace K] [NormalSpace K] [ParacompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
    (f : K → E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hloc : ∀ x : K, ∀ τ : ℝ, 0 < τ →
      ∃ (U : Set K) (z : E), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ‖f y - z‖ ≤ ρ + τ) :
    ∃ g : C(K, E), ∀ y, ‖f y - g y‖ ≤ ρ := by
  have hm : ∀ k : ℕ, 0 < (1 / 2 : ℝ) ^ k := fun k => by positivity
  have hm1 : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hε : ∀ k : ℕ, 0 < (1 / 2 : ℝ) ^ k / (ρ + 2) :=
    fun k => div_pos (hm k) (by linarith)
  choose γ hγ0 hγ using fun k : ℕ => exists_forall_closed_ball_dist_add_le_two_sub E (hε k)
  have hG8 : ∀ k : ℕ, 0 < γ k * (1 / 2 : ℝ) ^ k / 8 :=
    fun k => div_pos (mul_pos (hγ0 k) (hm k)) (by norm_num)
  obtain ⟨c, hc0, hcγ, hcm⟩ : ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
      (∀ k, c k ≤ γ k * (1 / 2 : ℝ) ^ k / 8) ∧ (∀ k, c k ≤ (1 / 2 : ℝ) ^ k) :=
    ⟨fun k => min (γ k * (1 / 2 : ℝ) ^ k / 8) ((1 / 2 : ℝ) ^ k),
      fun k => lt_min (hG8 k) (hm k), fun k => min_le_left _ _, fun k => min_le_right _ _⟩
  obtain ⟨τ, hτ0, hτc, hτγ, hτm⟩ : ∃ τ : ℕ → ℝ, (∀ k, 0 < τ k) ∧ (∀ k, τ k ≤ c (k + 1)) ∧
      (∀ k, τ k ≤ γ k * (1 / 2 : ℝ) ^ k / 8) ∧ (∀ k, τ k ≤ (1 / 2 : ℝ) ^ k) :=
    ⟨fun k => min (min (c (k + 1)) (γ k * (1 / 2 : ℝ) ^ k / 8)) ((1 / 2 : ℝ) ^ k),
      fun k => lt_min (lt_min (hc0 _) (hG8 k)) (hm k),
      fun k => (min_le_left _ _).trans (min_le_left _ _),
      fun k => (min_le_left _ _).trans (min_le_right _ _),
      fun k => min_le_right _ _⟩
  obtain ⟨g0, hg0⟩ : ∃ g : C(K, E), ∀ y, ‖f y - g y‖ ≤ ρ + c 0 := by
    obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
      (t := fun y => Metric.closedBall (f y) (ρ + c 0)) (fun y => convex_closedBall _ _)
      (fun x => by
        obtain ⟨U, z, hU, hxU, hz⟩ := hloc x (c 0) (hc0 0)
        refine ⟨z, ?_⟩
        filter_upwards [hU.mem_nhds hxU] with y hy
        exact mem_closedBall_iff_norm'.mpr (hz y hy))
    exact ⟨g, fun y => mem_closedBall_iff_norm'.mp (hg y)⟩
  have hstep : ∀ (k : ℕ) (s : {g : C(K, E) // ∀ y, ‖f y - g y‖ ≤ ρ + c k}),
      ∃ s' : {g : C(K, E) // ∀ y, ‖f y - g y‖ ≤ ρ + c (k + 1)},
        ∀ y, ‖s'.1 y - s.1 y‖ ≤ 2 * (1 / 2 : ℝ) ^ k := by
    intro k s
    obtain ⟨g', h1, h2⟩ := step_lemma f hρ hloc (hm k) (hγ0 k) (hγ k) (hc0 k).le
      ((hcm k).trans (hm1 k)) (hcγ k) (hτ0 k) ((hτm k).trans (hm1 k)) (hτc k) (hτγ k) (hτm k)
      s.1 s.2
    exact ⟨⟨g', h1⟩, h2⟩
  choose nxt hnxt using hstep
  let seq : (k : ℕ) → {g : C(K, E) // ∀ y, ‖f y - g y‖ ≤ ρ + c k} := fun k =>
    Nat.rec (motive := fun k => {g : C(K, E) // ∀ y, ‖f y - g y‖ ≤ ρ + c k})
      ⟨g0, hg0⟩ (fun k s => nxt k s) k
  have hseq : ∀ k, seq (k + 1) = nxt k (seq k) := fun k => rfl
  have hmove : ∀ y k, dist ((seq k).1 y) ((seq (k + 1)).1 y) ≤ 2 * (1 / 2 : ℝ) ^ k := by
    intro y k
    have e := hnxt k (seq k) y
    rw [hseq k, dist_comm, dist_eq_norm]
    exact e
  have hcauchy : ∀ y, CauchySeq (fun k => (seq k).1 y) :=
    fun y => cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) (hmove y)
  choose G hG using fun y => cauchySeq_tendsto_of_complete (hcauchy y)
  have hdist : ∀ y k, dist ((seq k).1 y) (G y) ≤ 2 * (1 / 2 : ℝ) ^ k / (1 - 1 / 2) :=
    fun y k => dist_le_of_le_geometric_of_tendsto (1 / 2) 2 (by norm_num) (hmove y) (hG y) k
  have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim0 : Tendsto (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ k / (1 - 1 / 2)) atTop (𝓝 0) := by
    have e := (hpow.const_mul 2).div_const (1 - 1 / 2)
    rw [mul_zero, zero_div] at e
    exact e
  have hunif : TendstoUniformly (fun k y => (seq k).1 y) G atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(tendsto_order.1 hlim0).2 ε hε] with k hk
    intro y
    show dist (G y) ((seq k).1 y) < ε
    rw [dist_comm]
    exact (hdist y k).trans_lt hk
  have hGc : Continuous G :=
    hunif.continuous (Filter.Frequently.of_forall fun k => (seq k).1.continuous)
  refine ⟨⟨G, hGc⟩, fun y => ?_⟩
  show ‖f y - G y‖ ≤ ρ
  have h3 : ∀ q : ℝ, 2 * q / (1 - 1 / 2) = 4 * q := fun q => by ring
  have hb : ∀ k : ℕ, ‖f y - G y‖ ≤ ρ + 5 * (1 / 2 : ℝ) ^ k := by
    intro k
    have e1 := (seq k).2 y
    have e2 := hdist y k
    rw [dist_eq_norm, h3] at e2
    have e3 := hcm k
    have e4 := norm_sub_le_norm_sub_add_norm_sub (f y) ((seq k).1 y) (G y)
    linarith
  have hlim : Tendsto (fun k : ℕ => ρ + 5 * (1 / 2 : ℝ) ^ k) atTop (𝓝 ρ) := by
    have e := (tendsto_const_nhds : Tendsto (fun _ : ℕ => ρ) atTop (𝓝 ρ)).add
      (hpow.const_mul 5)
    rw [mul_zero, add_zero] at e
    exact e
  exact ge_of_tendsto' hlim hb

theorem result : ∀ (K E : Type) [TopologicalSpace K] [ParacompactSpace K] [T2Space K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [UniformConvexSpace E] (f : K → E), boundedValues f →
    ∃ g : K → E, (Continuous g ∧ boundedValues g) ∧
      supError f g = sSup (Set.range (localRadius f)) ∧
      ∀ h : K → E, Continuous h → boundedValues h →
        supError f g ≤ supError f h := by
  intro K E _ _ _ _ _ _ _ f hf
  obtain ⟨B, hB0, hB⟩ := hf
  have hbddR : BddAbove (Set.range (localRadius f)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact lr_le f hB0 hB x
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = sSup (Set.range (localRadius f)) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρdef]
    exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact lr_nonneg f x)
  have hloc : ∀ x : K, ∀ τ : ℝ, 0 < τ →
      ∃ (U : Set K) (z : E), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ‖f y - z‖ ≤ ρ + τ := by
    intro x τ hτ
    have h1 : localRadius f x ≤ ρ := by
      rw [hρdef]
      exact le_csSup hbddR (Set.mem_range_self x)
    have h2 : sInf (RS f x) < ρ + τ := by
      rw [← lr_eq]
      linarith
    obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt ⟨B, bound_mem f hB0 hB x⟩ h2
    obtain ⟨_, U, z, hU, hxU, hz⟩ := mem_RS.mp ha
    exact ⟨U, z, hU, hxU, fun y hy => (hz y hy).trans hat.le⟩
  obtain ⟨g, hg⟩ := construct f hρ0 hloc
  have hgb : boundedValues (g : K → E) := by
    refine ⟨B + ρ, by linarith, fun x => ?_⟩
    calc ‖g x‖ = ‖f x - (f x - g x)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖f x‖ + ‖f x - g x‖ := norm_sub_le _ _
      _ ≤ B + ρ := add_le_add (hB x) (hg x)
  have hup : supError f g ≤ ρ :=
    Real.sSup_le (by rintro _ ⟨y, rfl⟩; exact hg y) hρ0
  refine ⟨g, ⟨g.continuous, hgb⟩, ?_, ?_⟩
  · rw [← hρdef]
    refine le_antisymm hup ?_
    rw [hρdef]
    exact lower_bound f hB g g.continuous hgb
  · intro h hh hhb
    refine hup.trans ?_
    rw [hρdef]
    exact lower_bound f hB h hh hhb

end OMA.mo364162c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_364162_c2.main :=
  OMA.mo364162c2_proof.result
