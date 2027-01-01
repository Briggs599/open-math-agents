import OMAStatements.S_mo_439135_c2
import Mathlib

/-!
Ball packing. Let `f, r` realize `G` in dimension `d`, let `c` be a center (eccentricity = radius
`R`) and `s` a maximum independent set. Along a shortest walk every edge has length `< r`, so
`dist (f c) (f v) ≤ R r` for all `v`. Independent vertices are at distance `≥ r`, so the balls of
radius `r/2` around `f v`, `v ∈ s`, are disjoint and lie in the ball of radius `R r + r/2` around
`f c`. Comparing volumes (`vol (ball x ρ) = ρ^d vol (ball 0 1)`) gives `|s| ≤ (2R+1)^d`, hence
`clog_{2R+1} α ≤ d` for every realizable `d`.
-/

namespace MH1B

open MeasureTheory Metric OMA.S_mo_439135_c2

theorem walk_dist {V : Type} {G : SimpleGraph V} {d : ℕ} (f : V → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (hf : ∀ u v, u ≠ v → (G.Adj u v ↔ dist (f u) (f v) < r)) :
    ∀ {u v : V} (p : G.Walk u v), dist (f u) (f v) ≤ (p.length : ℝ) * r := by
  intro u v p
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have h1 : dist (f a) (f b) < r := (hf a b (G.ne_of_adj h)).mp h
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    calc dist (f a) (f c) ≤ dist (f a) (f b) + dist (f b) (f c) := dist_triangle _ _ _
      _ ≤ r + (p.length : ℝ) * r := by linarith
      _ = ((p.length : ℝ) + 1) * r := by ring

theorem ball_vol {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (hρ : 0 < ρ) :
    volume (ball x ρ) =
      ENNReal.ofReal (ρ ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) x hρ,
    finrank_euclideanSpace_fin]

theorem pack {V : Type} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (d : ℕ)
    (hd : Realizable G d) : G.indepNum ≤ (2 * G.radius.toNat + 1) ^ d := by
  classical
  obtain ⟨f, r, _hfi, hr, hf⟩ := hd
  haveI : Nonempty V := hconn.nonempty
  obtain ⟨c, hc⟩ := SimpleGraph.exists_eccent_eq_radius (G := G)
  have hrad : G.radius ≠ ⊤ := (SimpleGraph.radius_ne_top_iff (G := G)).mpr hconn
  have hdistc : ∀ v, dist (f c) (f v) ≤ (G.radius.toNat : ℝ) * r := by
    intro v
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist c v
    have h1 : (p.length : ℕ∞) ≤ (G.radius.toNat : ℕ∞) := by
      rw [hp, ENat.coe_toNat hrad, ← hc]
      exact SimpleGraph.edist_le_eccent (G := G)
    have h2 : p.length ≤ G.radius.toNat := by exact_mod_cast h1
    have h3 : (p.length : ℝ) ≤ (G.radius.toNat : ℝ) := by exact_mod_cast h2
    calc dist (f c) (f v) ≤ (p.length : ℝ) * r := walk_dist f r hf p
      _ ≤ (G.radius.toNat : ℝ) * r := mul_le_mul_of_nonneg_right h3 hr.le
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  have hcard : s.card = G.indepNum := hs.card_eq
  have hpw := (SimpleGraph.isIndepSet_iff (G := G)).mp hs.isIndepSet
  have hind : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → r ≤ dist (f u) (f v) := by
    intro u hu v hv huv
    have hna : ¬ G.Adj u v := hpw (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv
    by_contra hlt
    push_neg at hlt
    exact hna ((hf u v huv).mpr hlt)
  have hdisj : Set.PairwiseDisjoint (↑s : Set V) (fun v => ball (f v) (r / 2)) := by
    intro u hu v hv huv
    show Disjoint (ball (f u) (r / 2)) (ball (f v) (r / 2))
    rw [Set.disjoint_left]
    intro x hxu hxv
    rw [mem_ball] at hxu hxv
    have h4 := hind u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) huv
    have h3 : dist (f u) (f v) ≤ dist x (f u) + dist x (f v) := dist_triangle_left _ _ _
    linarith
  have hsub : (⋃ v ∈ s, ball (f v) (r / 2)) ⊆
      ball (f c) ((G.radius.toNat : ℝ) * r + r / 2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    rw [mem_ball] at hxv ⊢
    have h1 := hdistc v
    have h2 : dist x (f c) ≤ dist x (f v) + dist (f v) (f c) := dist_triangle _ _ _
    rw [dist_comm (f v) (f c)] at h2
    linarith
  have hr2 : 0 < r / 2 := half_pos hr
  have hbig : 0 < (G.radius.toNat : ℝ) * r + r / 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hr.le) hr2
  have hμ0 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (measure_ball_pos volume _ one_pos).ne'
  have hμT : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have e1 : volume (⋃ v ∈ s, ball (f v) (r / 2)) =
      ∑ v ∈ s, volume (ball (f v) (r / 2)) :=
    measure_biUnion_finset hdisj (fun v _ => measurableSet_ball)
  have e2 : ∑ v ∈ s, volume (ball (f v) (r / 2)) =
      (s.card : ENNReal) * (ENNReal.ofReal ((r / 2) ^ d) *
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
    rw [Finset.sum_congr rfl (fun v _ => ball_vol (f v) (r / 2) hr2), Finset.sum_const,
      nsmul_eq_mul]
  have hR : (G.radius.toNat : ℝ) * r + r / 2 =
      ((2 * G.radius.toNat + 1 : ℕ) : ℝ) * (r / 2) := by
    push_cast
    ring
  have hmeas : (s.card : ENNReal) * (ENNReal.ofReal ((r / 2) ^ d) *
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤
      (((2 * G.radius.toNat + 1) ^ d : ℕ) : ENNReal) * (ENNReal.ofReal ((r / 2) ^ d) *
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
    calc (s.card : ENNReal) * (ENNReal.ofReal ((r / 2) ^ d) *
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
        = ∑ v ∈ s, volume (ball (f v) (r / 2)) := e2.symm
      _ = volume (⋃ v ∈ s, ball (f v) (r / 2)) := e1.symm
      _ ≤ volume (ball (f c) ((G.radius.toNat : ℝ) * r + r / 2)) := measure_mono hsub
      _ = ENNReal.ofReal (((G.radius.toNat : ℝ) * r + r / 2) ^ d) *
            volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := ball_vol (f c) _ hbig
      _ = (((2 * G.radius.toNat + 1) ^ d : ℕ) : ENNReal) * (ENNReal.ofReal ((r / 2) ^ d) *
            volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
        rw [hR, mul_pow, ENNReal.ofReal_mul (by positivity), ← Nat.cast_pow,
          ENNReal.ofReal_natCast, mul_assoc]
  have hA0 : ENNReal.ofReal ((r / 2) ^ d) *
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hr2 d)).ne' hμ0
  have hAT : ENNReal.ofReal ((r / 2) ^ d) *
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμT
  have hfin : (s.card : ENNReal) ≤ (((2 * G.radius.toNat + 1) ^ d : ℕ) : ENNReal) :=
    (ENNReal.mul_le_mul_iff_left hA0 hAT).mp hmeas
  have hfin' : s.card ≤ (2 * G.radius.toNat + 1) ^ d := by exact_mod_cast hfin
  rw [← hcard]
  exact hfin'

theorem mainProof :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      (Nat.clog (2 * G.radius.toNat + 1) G.indepNum : ℕ∞) ≤ sphericity G := by
  intro V _ G hconn
  unfold sphericity
  refine le_iInf fun d => le_iInf fun hd => ?_
  have hp := pack G hconn d hd
  have hcl : Nat.clog (2 * G.radius.toNat + 1) G.indepNum ≤ d := by
    rcases Nat.eq_zero_or_pos G.radius.toNat with h0 | hpos
    · rw [h0, Nat.mul_zero, Nat.zero_add, Nat.clog_of_left_le_one le_rfl]
      exact Nat.zero_le _
    · exact (Nat.clog_le_iff_le_pow (by omega)).mpr hp
  exact_mod_cast hcl

end MH1B

theorem OMA.solution : type_of% @OMA.S_mo_439135_c2.main :=
  MH1B.mainProof
