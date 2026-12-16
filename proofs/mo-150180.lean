import OMAStatements.S_mo_150180
import Mathlib

namespace OMA.P_mo_150180

open OMA.S_mo_150180

variable {N : ℕ}

theorem scale_apply (a : ℂˣ) (z : ℂ) : scale a z = (a : ℂ) * z := rfl

theorem mem_lifted (x : Enhanced N) (z : ℂ) :
    z ∈ x.liftedPeriods ↔ ((z : ℂ ⧸ x.curve.periods) ∈ x.level) := Iff.rfl

theorem mem_lifted_enh (f : CyclicIsogeny N) (z : ℂ) :
    z ∈ f.enhanced.liftedPeriods ↔ scale f.scalar z ∈ f.target.periods := by
  show ((scale f.scalar z : ℂ) : ℂ ⧸ f.target.periods) = 0 ↔ _
  exact QuotientAddGroup.eq_zero_iff _

theorem fwd_resp {f g : CyclicIsogeny N} (h : IsogenyIso f g) :
    EnhancedIso f.enhanced g.enhanced := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  refine ⟨a, ha, fun z => ?_⟩
  rw [mem_lifted_enh, mem_lifted_enh]
  have hab' := congrArg (fun u : ℂˣ => (u : ℂ)) hab
  simp only [Units.val_mul] at hab'
  have key : scale g.scalar (scale a z) = scale b (scale f.scalar z) := by
    rw [scale_apply, scale_apply, scale_apply, scale_apply]
    linear_combination (-z) * hab'
  rw [key]
  exact hb _

theorem lifted_le (x : Enhanced N) : x.curve.periods ≤ x.liftedPeriods := by
  intro z hz
  rw [mem_lifted, (QuotientAddGroup.eq_zero_iff z).mpr hz]
  exact x.level.zero_mem

theorem nsmul_mem (hN : 0 < N) (x : Enhanced N) {z : ℂ} (hz : z ∈ x.liftedPeriods) :
    (N : ℂ) * z ∈ x.curve.periods := by
  haveI : Finite x.level := Nat.finite_of_card_ne_zero (by rw [x.order]; exact hN.ne')
  have h1 : Nat.card x.level • (⟨(z : ℂ ⧸ x.curve.periods), hz⟩ : x.level) = 0 :=
    card_nsmul_eq_zero'
  rw [x.order] at h1
  have h2 : N • (z : ℂ ⧸ x.curve.periods) = 0 := by
    have h3 := congrArg Subtype.val h1
    exact h3
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, nsmul_eq_mul] at h2
  exact h2

theorem lifted_discrete (hN : 0 < N) (x : Enhanced N) : DiscreteTopology x.liftedPeriods := by
  haveI := x.curve.discrete
  refine DiscreteTopology.of_continuous_injective
    (f := fun w : x.liftedPeriods => (⟨(N : ℂ) * w, nsmul_mem hN x w.2⟩ : x.curve.periods))
    ?_ ?_
  · exact Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  · intro u v huv
    have h := congrArg (fun w : x.curve.periods => (w : ℂ)) huv
    simp only at h
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    exact Subtype.ext (mul_left_cancel₀ hN' h)

theorem lifted_spans (x : Enhanced N) :
    Submodule.span ℝ (x.liftedPeriods : Set ℂ) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← x.curve.spans]
  exact Submodule.span_mono (lifted_le x)

/-- The quotient lattice of an enhanced curve. -/
def invTarget (hN : 0 < N) (x : Enhanced N) : PeriodLattice :=
  ⟨x.liftedPeriods, lifted_discrete hN x, lifted_spans x⟩

theorem inv_maps (hN : 0 < N) (x : Enhanced N) :
    x.curve.periods ≤ (invTarget hN x).periods.comap (scale 1) := by
  intro z hz
  rw [AddSubgroup.mem_comap, scale_apply, Units.val_one, one_mul]
  exact lifted_le x hz

theorem inv_ker (hN : 0 < N) (x : Enhanced N) :
    (pointMap 1 (inv_maps hN x)).ker = x.level := by
  ext w
  induction w using QuotientAddGroup.induction_on with
  | H z =>
    rw [AddMonoidHom.mem_ker]
    show ((scale 1 z : ℂ) : ℂ ⧸ x.liftedPeriods) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, scale_apply, Units.val_one, one_mul]
    all_goals exact Iff.rfl

/-- The isogeny onto the quotient by the level structure. -/
def invIso (hN : 0 < N) (x : Enhanced N) : CyclicIsogeny N where
  source := x.curve
  target := invTarget hN x
  scalar := 1
  maps_periods := inv_maps hN x
  cyclic := (inv_ker hN x) ▸ x.cyclic
  degree := (inv_ker hN x) ▸ x.order

theorem inv_resp (hN : 0 < N) {x y : Enhanced N} (h : EnhancedIso x y) :
    IsogenyIso (invIso hN x) (invIso hN y) := by
  obtain ⟨c, hc, hl⟩ := h
  exact ⟨c, c, hc, hl, by show c * 1 = 1 * c; rw [mul_one, one_mul]⟩

theorem round1 (hN : 0 < N) (f : CyclicIsogeny N) : IsogenyIso (invIso hN f.enhanced) f := by
  refine ⟨1, f.scalar, fun z => ?_, fun z => (mem_lifted_enh f z).symm, ?_⟩
  · rw [scale_apply, Units.val_one, one_mul]
    all_goals exact Iff.rfl
  · rfl

theorem round2 (hN : 0 < N) (x : Enhanced N) : EnhancedIso (invIso hN x).enhanced x := by
  refine ⟨1, fun z => ?_, fun z => ?_⟩
  · rw [scale_apply, Units.val_one, one_mul]
    all_goals exact Iff.rfl
  · rw [mem_lifted_enh]
    exact Iff.rfl

/-- The equivalence of the two moduli descriptions. -/
def equivQ (hN : 0 < N) : Quot (@IsogenyIso N) ≃ Quot (@EnhancedIso N) where
  toFun := Quot.lift (fun f => Quot.mk _ f.enhanced) (fun _ _ h => Quot.sound (fwd_resp h))
  invFun := Quot.lift (fun x => Quot.mk _ (invIso hN x)) (fun _ _ h => Quot.sound (inv_resp hN h))
  left_inv := fun q => Quot.inductionOn q (fun f => Quot.sound (round1 hN f))
  right_inv := fun q => Quot.inductionOn q (fun x => Quot.sound (round2 hN x))

end OMA.P_mo_150180

open OMA.P_mo_150180 in
theorem OMA.solution : type_of% @OMA.S_mo_150180.main := by
  intro N hN
  exact ⟨equivQ hN, fun f => rfl, fun x => ⟨invIso hN x, rfl, rfl, rfl, rfl⟩⟩
