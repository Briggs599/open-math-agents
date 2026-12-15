import OMAStatements.S_mo_365457
import Mathlib

namespace OMA.mo_365457_proof

open OMA.S_mo_365457

theorem hiso {X : Type} [MetricSpace X] (B : Set X) : Isometry (Subtype.val : B → X) :=
  Isometry.of_dist_eq fun _ _ => rfl

/-- The first copy of `X` inside the double. -/
noncomputable def inL {X : Type} [MetricSpace X] (B : Set X) [Nonempty B] (x : X) : Double B :=
  Metric.toGlueL (hiso B) (hiso B) x

/-- The second copy of `X` inside the double. -/
noncomputable def inR {X : Type} [MetricSpace X] (B : Set X) [Nonempty B] (x : X) : Double B :=
  Metric.toGlueR (hiso B) (hiso B) x

theorem dist_inL {X : Type} [MetricSpace X] (B : Set X) [Nonempty B] (x y : X) :
    dist (inL B x) (inL B y) = dist x y := rfl

theorem dist_inR {X : Type} [MetricSpace X] (B : Set X) [Nonempty B] (x y : X) :
    dist (inR B x) (inR B y) = dist x y := rfl

theorem dist_inL_inR {X : Type} [MetricSpace X] (B : Set X) [Nonempty B] (x y : X) :
    dist (inL B x) (inR B y) = (⨅ q : B, dist x (q : X) + dist y (q : X)) + 0 := rfl

theorem inL_eq_inR {X : Type} [MetricSpace X] (B : Set X) [Nonempty B] {p : X} (hp : p ∈ B) :
    inL B p = inR B p :=
  congrFun (Metric.toGlue_commute (hiso B) (hiso B)) ⟨p, hp⟩

theorem angle_collinear {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    comparisonAngle k a b (a + b) = Real.pi := by
  unfold comparisonAngle
  have h1 : Real.sinh (k * a) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hk ha)).ne'
  have h2 : Real.sinh (k * b) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hk hb)).ne'
  have hc : Real.cosh (k * (a + b)) =
      Real.cosh (k * a) * Real.cosh (k * b) + Real.sinh (k * a) * Real.sinh (k * b) := by
    rw [mul_add, Real.cosh_add]
  have hnum : Real.cosh (k * a) * Real.cosh (k * b) - Real.cosh (k * (a + b)) =
      -(Real.sinh (k * a) * Real.sinh (k * b)) := by
    rw [hc]; ring
  rw [hnum, neg_div, div_self (mul_ne_zero h1 h2), Real.arccos_neg_one]

theorem angle_pos {k b c : ℝ} (hk : 0 < k) (hb : 0 < b) (hc : 0 < c) :
    0 < comparisonAngle k b b c := by
  unfold comparisonAngle
  rw [Real.arccos_pos]
  have hs0 : 0 < Real.sinh (k * b) := Real.sinh_pos_iff.mpr (mul_pos hk hb)
  have hs : 0 < Real.sinh (k * b) * Real.sinh (k * b) := mul_pos hs0 hs0
  rw [div_lt_one hs]
  have h1 : Real.cosh (k * b) * Real.cosh (k * b) - Real.sinh (k * b) * Real.sinh (k * b) = 1 := by
    have := Real.cosh_sq_sub_sinh_sq (k * b)
    rw [sq, sq] at this
    exact this
  have h2 : 1 < Real.cosh (k * c) := Real.one_lt_cosh.mpr (mul_pos hk hc).ne'
  linarith

end OMA.mo_365457_proof

open OMA.S_mo_365457 OMA.mo_365457_proof

theorem OMA.solution : type_of% @OMA.S_mo_365457.main := by
  intro X _ B _ hB hk γ hγ h0 h1 t ht hγt
  obtain ⟨k, hk, hcomp⟩ := hk
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have ha_eq : dist (γ t) (γ 0) = t * dist (γ 0) (γ 1) := by
    rw [hγ t ht 0 h0I, sub_zero, abs_of_nonneg ht.1]
  have hb_eq : dist (γ t) (γ 1) = (1 - t) * dist (γ 0) (γ 1) := by
    rw [hγ t ht 1 h1I, abs_sub_comm, abs_of_nonneg (show (0:ℝ) ≤ 1 - t by linarith [ht.2])]
  have hab : dist (γ 0) (γ 1) = dist (γ t) (γ 0) + dist (γ t) (γ 1) := by
    rw [ha_eq, hb_eq]; ring
  have ha : 0 < dist (γ t) (γ 0) := by
    apply dist_pos.mpr
    intro h
    apply h0
    rw [← h]
    exact hγt
  have hb : 0 < dist (γ t) (γ 1) := by
    apply dist_pos.mpr
    intro h
    apply h1
    rw [← h]
    exact hγt
  have hPR : inL B (γ t) = inR B (γ t) := inL_eq_inR B hγt
  -- the distances in the double
  have dPX : dist (inL B (γ t)) (inL B (γ 0)) = dist (γ t) (γ 0) := dist_inL B _ _
  have dPY : dist (inL B (γ t)) (inL B (γ 1)) = dist (γ t) (γ 1) := dist_inL B _ _
  have dPZ : dist (inL B (γ t)) (inR B (γ 1)) = dist (γ t) (γ 1) := by
    rw [hPR]; exact dist_inR B _ _
  have dXY : dist (inL B (γ 0)) (inL B (γ 1)) = dist (γ t) (γ 0) + dist (γ t) (γ 1) := by
    rw [dist_inL]; exact hab
  have dZX : dist (inR B (γ 1)) (inL B (γ 0)) = dist (γ t) (γ 1) + dist (γ t) (γ 0) := by
    rw [dist_comm (inR B (γ 1)) (inL B (γ 0))]
    apply le_antisymm
    · calc dist (inL B (γ 0)) (inR B (γ 1))
          ≤ dist (inL B (γ 0)) (inL B (γ t)) + dist (inL B (γ t)) (inR B (γ 1)) :=
            dist_triangle _ _ _
        _ = dist (γ t) (γ 1) + dist (γ t) (γ 0) := by
            rw [dPZ, dist_comm (inL B (γ 0)) (inL B (γ t)), dPX]; ring
    · rw [dist_inL_inR, add_zero]
      apply le_ciInf
      intro q
      have := dist_triangle_right (γ 0) (γ 1) (q : X)
      linarith
  have dYZ : 0 < dist (inL B (γ 1)) (inR B (γ 1)) := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl (γ 1) h1
    have hq : ∀ q : B, ε ≤ dist (γ 1) (q : X) := by
      intro q
      by_contra hlt
      push_neg at hlt
      have hmem : (q : X) ∈ Metric.ball (γ 1) ε := by
        rw [Metric.mem_ball, dist_comm]
        exact hlt
      exact absurd q.2 (hball hmem)
    have hinf : ε + ε ≤ ⨅ q : B, dist (γ 1) (q : X) + dist (γ 1) (q : X) :=
      le_ciInf fun q => add_le_add (hq q) (hq q)
    rw [dist_inL_inR, add_zero]
    linarith
  have hc := hcomp (inL B (γ t)) (inL B (γ 0)) (inL B (γ 1)) (inR B (γ 1))
    (by rw [dPX]; exact ha) (by rw [dPY]; exact hb) (by rw [dPZ]; exact hb)
  have e1 : comparisonAngle k (dist (inL B (γ t)) (inL B (γ 0)))
      (dist (inL B (γ t)) (inL B (γ 1))) (dist (inL B (γ 0)) (inL B (γ 1))) = Real.pi := by
    rw [dPX, dPY, dXY]; exact angle_collinear hk ha hb
  have e2 : 0 < comparisonAngle k (dist (inL B (γ t)) (inL B (γ 1)))
      (dist (inL B (γ t)) (inR B (γ 1))) (dist (inL B (γ 1)) (inR B (γ 1))) := by
    rw [dPY, dPZ]; exact angle_pos hk hb dYZ
  have e3 : comparisonAngle k (dist (inL B (γ t)) (inR B (γ 1)))
      (dist (inL B (γ t)) (inL B (γ 0))) (dist (inR B (γ 1)) (inL B (γ 0))) = Real.pi := by
    rw [dPZ, dPX, dZX]; exact angle_collinear hk hb ha
  linarith
