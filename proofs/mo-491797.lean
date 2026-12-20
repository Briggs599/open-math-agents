import OMAStatements.S_mo_491797

open Set Filter Topology OMA.S_mo_491797
open scoped ContDiff

namespace OMA.D491797

instance factOnePos : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The cylinder `S¹ × ℝ`, foliated by the circles `S¹ × {t}`. -/
abbrev Cyl := AddCircle (1 : ℝ) × ℝ

noncomputable abbrev eC (a : ℝ) : OpenPartialHomeomorph ℝ (AddCircle (1 : ℝ)) :=
  AddCircle.openPartialHomeomorphCoe (1 : ℝ) a

/-- Foliated chart: an arc coordinate on the circle factor, identity on the line factor. -/
noncomputable def ch (a : ℝ) : OpenPartialHomeomorph Cyl (Coord 1) where
  toFun x := (fun _ => (eC a).symm x.1, x.2)
  invFun v := (eC a (v.1 0), v.2)
  source := {x | x.1 ∈ (eC a).target}
  target := {v | v.1 0 ∈ (eC a).source}
  map_source' := fun x hx => (eC a).map_target hx
  map_target' := fun v hv => (eC a).map_source hv
  left_inv' := fun x hx => Prod.ext ((eC a).right_inv hx) rfl
  right_inv' := fun v hv => Prod.ext (funext fun i => by
      rw [Subsingleton.elim i 0]
      exact (eC a).left_inv hv) rfl
  open_source := (eC a).open_target.preimage continuous_fst
  open_target := (eC a).open_source.preimage ((continuous_apply 0).comp continuous_fst)
  continuousOn_toFun := by
    show ContinuousOn (fun x : Cyl => ((fun _ : Fin 1 => (eC a).symm x.1), x.2))
      {x : Cyl | x.1 ∈ (eC a).target}
    apply ContinuousOn.prodMk
    · apply continuousOn_pi.2
      intro _
      exact (eC a).continuousOn_symm.comp continuous_fst.continuousOn (fun x hx => hx)
    · exact continuous_snd.continuousOn
  continuousOn_invFun := by
    show ContinuousOn (fun v : Coord 1 => (eC a (v.1 0), v.2))
      {v : Coord 1 | v.1 0 ∈ (eC a).source}
    apply ContinuousOn.prodMk
    · exact (eC a).continuousOn.comp ((continuous_apply 0).comp continuous_fst).continuousOn
        (fun v hv => hv)
    · exact continuous_snd.continuousOn

lemma coe_ne {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) (0 + 1)) (ht : t ∈ Ico (0 : ℝ) (0 + 1))
    (hst : s ≠ t) : (s : AddCircle (1 : ℝ)) ≠ (t : AddCircle (1 : ℝ)) := by
  intro h
  exact hst ((AddCircle.coe_eq_coe_iff_of_mem_Ico hs ht).1 h)

/-- Transition map between two arc charts. -/
noncomputable abbrev tr (a b : ℝ) : OpenPartialHomeomorph (Coord 1) (Coord 1) :=
  (ch a).symm.trans (ch b)

lemma offset {a b : ℝ} {w : Coord 1} (hw : w ∈ (tr a b).source) :
    ∃ m : ℤ, (tr a b w).1 0 = w.1 0 + m := by
  have hw' : w ∈ (ch a).symm.source ∩ (ch a).symm ⁻¹' (ch b).source := by
    rw [← OpenPartialHomeomorph.trans_source]
    exact hw
  have h2 : eC a (w.1 0) ∈ (eC b).target := hw'.2
  have h3 : (((tr a b w).1 0 : ℝ) : AddCircle (1 : ℝ)) =
      ((w.1 0 : ℝ) : AddCircle (1 : ℝ)) := (eC b).right_inv h2
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h3.symm)
  refine ⟨k, ?_⟩
  have hk' : (k : ℝ) = -(w.1 0) + (tr a b w).1 0 := by
    rw [← hk, zsmul_eq_mul, mul_one]
  linarith

lemma trans_smooth (a b : ℝ) : ContDiffOn ℝ ∞ (tr a b) (tr a b).source := by
  intro v hv
  obtain ⟨m, hm⟩ := offset hv
  have hcont : ContinuousAt (fun w : Coord 1 => (tr a b w).1 0 - w.1 0) v := by
    have h1 : ContinuousAt (tr a b) v :=
      (tr a b).continuousOn.continuousAt ((tr a b).open_source.mem_nhds hv)
    exact (((continuous_apply 0).comp continuous_fst).continuousAt.comp h1).sub
      ((continuous_apply 0).comp continuous_fst).continuousAt
  have hev : (fun w : Coord 1 => (tr a b w).1 0 - w.1 0) ⁻¹'
      Metric.ball ((tr a b v).1 0 - v.1 0) (1 / 2) ∈ 𝓝 v :=
    hcont (Metric.ball_mem_nhds _ (by norm_num))
  have heq : (tr a b) =ᶠ[𝓝 v] (fun w : Coord 1 => ((fun _ : Fin 1 => w.1 0 + m), w.2)) := by
    filter_upwards [hev, (tr a b).open_source.mem_nhds hv] with w hw hws
    obtain ⟨mw, hmw⟩ := offset hws
    have hd : dist ((tr a b w).1 0 - w.1 0) ((tr a b v).1 0 - v.1 0) < 1 / 2 := hw
    rw [hmw, hm, Real.dist_eq] at hd
    obtain ⟨hd1, hd2⟩ := abs_sub_lt_iff.1 hd
    have h5 : |(mw : ℝ) - m| < 1 / 2 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    have hmm : mw = m := by
      by_contra hne
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|mw - m| : ℤ) : ℝ) :=
        Int.cast_le.2 (Int.one_le_abs (sub_ne_zero.2 hne))
      rw [Int.cast_abs, Int.cast_sub, Int.cast_one] at h2
      linarith
    refine Prod.ext (funext fun i => ?_) rfl
    rw [Subsingleton.elim i 0, hmw, hmm]
  have hcd : ContDiff ℝ ∞ (fun w : Coord 1 => ((fun _ : Fin 1 => w.1 0 + m), w.2)) := by
    apply ContDiff.prodMk
    · apply contDiff_pi.2
      intro _
      exact ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst).add contDiff_const
    · exact contDiff_snd
  exact (hcd.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

lemma mem_ch_source {a : ℝ} {x : Cyl} :
    x ∈ (ch a).source ↔ x.1 ≠ ((a : ℝ) : AddCircle (1 : ℝ)) := Iff.rfl

/-- The foliation of the cylinder by circles. -/
noncomputable def FF : OrientedFoliation 1 Cyl where
  Index := Bool
  chart b := ch (cond b (1 / 2) 0)
  covers x := by
    by_cases h : x.1 = ((0 : ℝ) : AddCircle (1 : ℝ))
    · refine ⟨true, ?_⟩
      show x.1 ≠ (((1 / 2 : ℝ)) : AddCircle (1 : ℝ))
      rw [h]
      exact coe_ne ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    · exact ⟨false, h⟩
  box b := ⟨{w : Fin 1 → ℝ | w 0 ∈ Ioo (cond b (1 / 2) 0) (cond b (1 / 2) 0 + 1)}, univ, by
      intro x hx y hy s t hs ht hst
      show s * x 0 + t * y 0 ∈ Ioo (cond b (1 / 2) 0) (cond b (1 / 2) 0 + 1)
      exact (convex_Ioo _ _) hx hy hs ht hst,
    Set.ext fun v => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩⟩
  smooth i j := trans_smooth _ _
  transverse i j z _ := ⟨univ, id, univ_mem, strictMonoOn_id, fun w _ => rfl⟩

lemma quarter_mem (b : Bool) (t : ℝ) :
    ((((1 / 4 : ℝ)) : AddCircle (1 : ℝ)), t) ∈ (FF.chart b).source := by
  cases b
  · show (((1 / 4 : ℝ)) : AddCircle (1 : ℝ)) ≠ (((0 : ℝ)) : AddCircle (1 : ℝ))
    exact coe_ne ⟨by norm_num, by norm_num⟩ ⟨le_refl 0, by norm_num⟩ (by norm_num)
  · show (((1 / 4 : ℝ)) : AddCircle (1 : ℝ)) ≠ (((1 / 2 : ℝ)) : AddCircle (1 : ℝ))
    exact coe_ne ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

lemma eqv_snd {x y : Cyl} (h : Relation.EqvGen FF.SamePlaque x y) : x.2 = y.2 := by
  induction h with
  | rel x y h =>
    obtain ⟨i, -, -, h⟩ := h
    exact h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma mem_leaf {x y : Cyl} : y ∈ FF.leaf x ↔ y.2 = x.2 := by
  constructor
  · intro h
    exact (eqv_snd h).symm
  · intro hy
    obtain ⟨i, hi⟩ := FF.covers x
    obtain ⟨j, hj⟩ := FF.covers y
    have h1 : FF.SamePlaque x ((((1 / 4 : ℝ)) : AddCircle (1 : ℝ)), x.2) :=
      ⟨i, hi, quarter_mem i x.2, rfl⟩
    have h2 : FF.SamePlaque ((((1 / 4 : ℝ)) : AddCircle (1 : ℝ)), x.2) y :=
      ⟨j, quarter_mem j x.2, hj, hy.symm⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1)
      (Relation.EqvGen.rel _ _ h2)

lemma leaf_eq (x : Cyl) : FF.leaf x = univ ×ˢ {x.2} :=
  Set.ext fun y => ⟨fun h => ⟨trivial, mem_leaf.1 h⟩, fun h => mem_leaf.2 h.2⟩

lemma cpt (x : Cyl) : FF.IsCompactLeaf x := by
  refine ⟨?_, ?_⟩
  · rw [leaf_eq]
    exact isCompact_univ.prod isCompact_singleton
  · intro y hy
    obtain ⟨i, hi⟩ := FF.covers y
    refine ⟨i, (FF.chart i).source, (FF.chart i).open_source.mem_nhds hi, subset_rfl,
      fun z _ => ?_⟩
    have hy' := mem_leaf.1 hy
    rw [mem_leaf]
    show z.2 = x.2 ↔ z.2 = y.2
    rw [hy']

lemma pi1_infinite (x : Cyl) :
    ¬ Finite (FundamentalGroup (FF.leaf x) (⟨x, Relation.EqvGen.refl x⟩ : FF.leaf x)) := by
  intro hfin
  let gL : C(FF.leaf x, AddCircle (1 : ℝ)) :=
    ⟨fun y => y.1.1, continuous_fst.comp continuous_subtype_val⟩
  let hL : C(AddCircle (1 : ℝ), FF.leaf x) :=
    ⟨fun θ => ⟨(θ, x.2), mem_leaf.2 rfl⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have hp := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  obtain ⟨s0, hs⟩ : ∃ s0 : ℝ, ((s0 : ℝ) : AddCircle (1 : ℝ)) = x.1 :=
    QuotientAddGroup.mk_surjective x.1
  let e : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {x.1} := ⟨s0, hs⟩
  have hΦ := hp.fundamentalGroupToMulOpposite_surjective e
  have hΨ : Function.Surjective
      (FundamentalGroup.map gL (⟨x, Relation.EqvGen.refl x⟩ : FF.leaf x)) := by
    intro γ
    refine ⟨FundamentalGroup.map hL x.1 γ, ?_⟩
    rcases γ with ⟨q⟩
    rfl
  have hfin2 : Finite (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))ᵐᵒᵖ :=
    Finite.of_surjective _ (hΦ.comp hΨ)
  have hinj : Function.Injective (fun n : ℤ => MulOpposite.op (Multiplicative.ofAdd
      (⟨(n : ℝ), AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp⟩⟩ :
        AddSubgroup.zmultiples (1 : ℝ)))) := by
    intro m n h
    simpa using h
  have : Finite ℤ := Finite.of_injective _ hinj
  exact not_finite ℤ

end OMA.D491797

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491797.main) := by
  intro h
  obtain ⟨x, -, hx⟩ := h 1 OMA.D491797.Cyl OMA.D491797.FF (fun x => OMA.D491797.cpt x)
  exact OMA.D491797.pi1_infinite x hx
