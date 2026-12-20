import OMAStatements.S_mo_262067

open Set Topology OMA.S_mo_262067

namespace W262067

noncomputable section

def pr (p : AddCircle (2 : ℝ) × ℝ) : OpenMobiusBand := Quotient.mk bandRel p

theorem one_one : ((1 : ℝ) : AddCircle (2 : ℝ)) + ((1 : ℝ) : AddCircle (2 : ℝ)) = 0 := by
  rw [← AddCircle.coe_add, show (1 : ℝ) + 1 = 2 by norm_num, AddCircle.coe_period]

theorem turn_turn (p : AddCircle (2 : ℝ) × ℝ) : turn (turn p) = p := by
  have h := one_one
  exact Prod.ext (by simp [turn, add_assoc, h]) (by simp [turn])

theorem turn_cont : Continuous turn := by
  show Continuous (fun p : AddCircle (2 : ℝ) × ℝ => (p.1 + ((1 : ℝ) : AddCircle (2 : ℝ)), -p.2))
  exact (continuous_fst.add continuous_const).prodMk continuous_snd.neg

theorem pr_eq {p q : AddCircle (2 : ℝ) × ℝ} : pr p = pr q ↔ (p = q ∨ turn p = q) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem pr_cont : Continuous pr := continuous_quotient_mk'

theorem pr_open : IsOpenMap pr := by
  intro W hW
  have e : pr ⁻¹' (pr '' W) = W ∪ turn ⁻¹' W := by
    ext q
    simp only [mem_preimage, mem_image, mem_union]
    constructor
    · rintro ⟨w, hw, he⟩
      rcases pr_eq.1 he with e | e
      · exact Or.inl (e ▸ hw)
      · exact Or.inr (by rw [← e, turn_turn]; exact hw)
    · rintro (h | h)
      · exact ⟨q, h, rfl⟩
      · exact ⟨turn q, h, pr_eq.2 (Or.inr (turn_turn q))⟩
  show IsOpen (pr ⁻¹' (pr '' W))
  rw [e]
  exact hW.union (hW.preimage turn_cont)

instance bandT2 : T2Space OpenMobiusBand := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  obtain ⟨q, rfl⟩ := Quotient.exists_rep y
  have h1 : p ≠ q := fun e => hxy (by rw [e])
  have h2 : turn p ≠ q := fun e => hxy (Quotient.sound (Or.inr e))
  obtain ⟨U1, V1, hU1, hV1, hp1, hq1, hd1⟩ := t2_separation h1
  obtain ⟨U2, V2, hU2, hV2, hp2, hq2, hd2⟩ := t2_separation h2
  refine ⟨pr '' (U1 ∩ turn ⁻¹' U2), pr '' (V1 ∩ V2), pr_open _ (hU1.inter (hU2.preimage turn_cont)),
    pr_open _ (hV1.inter hV2), ⟨p, ⟨hp1, hp2⟩, rfl⟩, ⟨q, ⟨hq1, hq2⟩, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩ ⟨v, ⟨hv1, hv2⟩, he⟩
  rcases pr_eq.1 he with e | e
  · subst e
    exact Set.disjoint_left.1 hd1 hu1 hv1
  · have ht : turn u = v := by rw [← e, turn_turn]
    exact Set.disjoint_left.1 hd2 (show turn u ∈ U2 from hu2) (ht ▸ hv2)

def Q (q : ℝ × ℝ) : OpenMobiusBand := pr ((q.1 : AddCircle (2 : ℝ)), q.2)

theorem hcc : Continuous (fun x : ℝ => (x : AddCircle (2 : ℝ))) := AddCircle.continuous_mk' (2 : ℝ)

theorem hco : IsOpenMap (fun x : ℝ => (x : AddCircle (2 : ℝ))) := QuotientAddGroup.isOpenMap_coe

theorem Q_cont : Continuous Q := pr_cont.comp ((hcc.comp continuous_fst).prodMk continuous_snd)

theorem Q_open : IsOpenMap Q := pr_open.comp (hco.prodMap IsOpenMap.id)

theorem Q_surj : Function.Surjective Q := by
  intro x
  obtain ⟨⟨θ, y⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact ⟨(s, y), rfl⟩

instance bandSC : SecondCountableTopology OpenMobiusBand := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis (ℝ × ℝ)
  exact (hB.isQuotientMap (Q_open.isQuotientMap Q_cont Q_surj) Q_open).secondCountableTopology (hBc.image _)

theorem Q_inj {s0 a b x y : ℝ} (ha : s0 - 1 / 2 < a ∧ a < s0 + 1 / 2) (hb : s0 - 1 / 2 < b ∧ b < s0 + 1 / 2)
    (h : Q (a, x) = Q (b, y)) : a = b ∧ x = y := by
  haveI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  rcases pr_eq.1 h with e | e
  · have e1 : ((a : ℝ) : AddCircle (2 : ℝ)) = (b : AddCircle (2 : ℝ)) := congrArg Prod.fst e
    have e2 : x = y := congrArg Prod.snd e
    exact ⟨(AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (2 : ℝ)) (a := s0 - 1 / 2) (x := a) (y := b)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).1 e1, e2⟩
  · have e1 : ((a : ℝ) : AddCircle (2 : ℝ)) + ((1 : ℝ) : AddCircle (2 : ℝ)) = (b : AddCircle (2 : ℝ)) :=
      congrArg Prod.fst e
    rw [← AddCircle.coe_add] at e1
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (2 : ℝ)) (a := s0 - 1 / 2) (x := a + 1) (y := b)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).1 e1
    exfalso; linarith

theorem charts : ∀ x : OpenMobiusBand, HasSurfaceChart x := by
  intro x
  obtain ⟨q, rfl⟩ := Q_surj x
  left
  have hU : IsOpen {p : ℝ × ℝ | q.1 - 1 / 2 < p.1 ∧ p.1 < q.1 + 1 / 2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  refine ⟨{p : ℝ × ℝ | q.1 - 1 / 2 < p.1 ∧ p.1 < q.1 + 1 / 2}, hU, fun p => Q p.1, ?_,
    ⟨⟨q, by constructor <;> linarith⟩, rfl⟩⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (Q_cont.comp continuous_subtype_val) ?_
    (Q_open.comp hU.isOpenMap_subtype_val)
  intro p1 p2 he
  have := Q_inj (s0 := q.1) (x := p1.1.2) (y := p2.1.2) p1.2 p2.2 he
  exact Subtype.ext (Prod.ext this.1 this.2)

theorem hval : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
theorem hre : Continuous (fun z : Circle => (z : ℂ).re) := Complex.continuous_re.comp hval
theorem him : Continuous (fun z : Circle => (z : ℂ).im) := Complex.continuous_im.comp hval

def cv (c : ℝ) (z : Circle) : OpenMobiusBand := Q ((1 / 10 : ℝ) * (z : ℂ).im, c + (1 / 10 : ℝ) * (z : ℂ).re)

theorem cv_cont (c : ℝ) : Continuous (cv c) :=
  Q_cont.comp ((continuous_const.mul him).prodMk (continuous_const.add (continuous_const.mul hre)))

theorem nsq (z : Circle) : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  exact this

theorem imb (z : Circle) : -1 ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ 1 := by
  have := nsq z
  constructor <;> nlinarith [sq_nonneg (z : ℂ).re, sq_nonneg ((z : ℂ).im - 1), sq_nonneg ((z : ℂ).im + 1)]

theorem cv_eq {c d : ℝ} {z1 z2 : Circle} (h : cv c z1 = cv d z2) :
    (z1 : ℂ).im = (z2 : ℂ).im ∧ c + (1 / 10 : ℝ) * (z1 : ℂ).re = d + (1 / 10 : ℝ) * (z2 : ℂ).re := by
  have b1 := imb z1
  have b2 := imb z2
  have := Q_inj (s0 := 0) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
  exact ⟨by linarith [this.1], this.2⟩

theorem cv_inj (c : ℝ) : Function.Injective (cv c) := by
  intro z1 z2 h
  have := cv_eq h
  apply Circle.ext
  apply Complex.ext
  · linarith [this.2]
  · exact this.1

theorem cv_emb (c : ℝ) : IsEmbedding (cv c) :=
  ((cv_cont c).isClosedEmbedding (cv_inj c)).toIsEmbedding

theorem tang : cv 0 1 = cv (1 / 5) (-1) := by
  simp only [cv, Circle.coe_one, Circle.coe_neg, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]
  norm_num

theorem inter_ab : ∀ x ∈ range (cv 0) ∩ range (cv (1 / 5)), x = cv 0 1 := by
  rintro x ⟨⟨z1, rfl⟩, ⟨z2, h⟩⟩
  have n1 := nsq z1
  have n2 := nsq z2
  have e := cv_eq h
  have hr : (z1 : ℂ).re = (z2 : ℂ).re + 2 := by linarith [e.2]
  have hi : (z1 : ℂ).im = (z2 : ℂ).im := e.1.symm
  rw [hr, hi] at n1
  have hr2 : (z2 : ℂ).re = -1 := by nlinarith
  have h1 : (z1 : ℂ).re = 1 := by rw [hr, hr2]; norm_num
  have hsq : (z2 : ℂ).im * (z2 : ℂ).im = 0 := by rw [hr2] at n2; linarith
  have h2 : (z1 : ℂ).im = 0 := by rw [hi]; exact mul_self_eq_zero.1 hsq
  have hz : z1 = 1 := by
    apply Circle.ext
    apply Complex.ext
    · simp [h1]
    · simp [h2]
  rw [hz]

theorem disj_ab : range (cv 0) ∩ range (cv (1 / 2)) = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨z1, rfl⟩ ⟨z2, h⟩
  have n1 := nsq z1
  have n2 := nsq z2
  have e := cv_eq h
  have hr : (z1 : ℂ).re = (z2 : ℂ).re + 5 := by linarith [e.2]
  have hi : (z1 : ℂ).im = (z2 : ℂ).im := e.1.symm
  rw [hr, hi] at n1
  have hr2 : (z2 : ℂ).re = -5 / 2 := by nlinarith
  rw [hr2] at n2
  nlinarith [mul_self_nonneg (z2 : ℂ).im]

theorem not_min : ¬ MinimalPosition (cv 0) (cv (1 / 5)) := by
  intro hmin
  have hF : Continuous (fun p : unitInterval × Circle => cv (1 / 5 + 3 / 10 * (p.1 : ℝ)) p.2) :=
    Q_cont.comp ((continuous_const.mul (him.comp continuous_snd)).prodMk
      ((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).add
        (continuous_const.mul (hre.comp continuous_snd))))
  have i1 : Isotopic (cv 0) (cv 0) :=
    ⟨fun p => cv 0 p.2, (cv_cont 0).comp continuous_snd, fun _ => cv_emb 0, fun _ => rfl, fun _ => rfl⟩
  have i2 : Isotopic (cv (1 / 5)) (cv (1 / 2)) :=
    ⟨fun p => cv (1 / 5 + 3 / 10 * (p.1 : ℝ)) p.2, hF, fun t => cv_emb (1 / 5 + 3 / 10 * (t : ℝ)), fun z => by simp,
      fun z => by norm_num⟩
  have hle := hmin (cv 0) (cv (1 / 2)) i1 i2
  rw [disj_ab, Set.encard_empty, nonpos_iff_eq_zero, Set.encard_eq_zero] at hle
  have hm : cv 0 1 ∈ range (cv 0) ∩ range (cv (1 / 5)) := ⟨⟨1, rfl⟩, ⟨-1, tang.symm⟩⟩
  rw [hle] at hm
  exact hm

theorem not_bigon : ¬ CoboundBigon (cv 0) (cv (1 / 5)) := by
  rintro ⟨d, u, v, _, hu, _, hua, hvb, h0, h1, _, _⟩
  have p0 : u 0 = cv 0 1 := inter_ab (u 0) ⟨hua ⟨0, rfl⟩, h0 ▸ hvb ⟨0, rfl⟩⟩
  have p1 : u 1 = cv 0 1 := inter_ab (u 1) ⟨hua ⟨1, rfl⟩, h1 ▸ hvb ⟨1, rfl⟩⟩
  have h01 := hu.injective (p0.trans p1.symm)
  have : ((0 : unitInterval) : ℝ) = ((1 : unitInterval) : ℝ) := congrArg Subtype.val h01
  simp at this

end

end W262067

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262067.main) := by
  intro h
  have hS : OMA.S_mo_262067.IsNonorientableSurface OMA.S_mo_262067.OpenMobiusBand :=
    ⟨W262067.bandT2, W262067.bandSC, W262067.charts, ⟨id, Topology.IsOpenEmbedding.id⟩⟩
  have key := h OMA.S_mo_262067.OpenMobiusBand hS (W262067.cv 0) (W262067.cv (1 / 5))
    (W262067.cv_emb 0) (W262067.cv_emb (1 / 5))
  exact W262067.not_min (key.2 W262067.not_bigon)
