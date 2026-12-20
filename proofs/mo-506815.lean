import OMAStatements.S_mo_506815

open Matrix Topology OMA.S_mo_506815
open scoped Matrix.Norms.Elementwise

namespace OMA.D259M506815

noncomputable section

variable {n : ℕ} {c : ℂ}

def E (n : ℕ) (c : ℂ) : Rotated n c → Mat n :=
  Quotient.lift (fun p : Level n c => vecMulVec p.val.1 p.val.2) (by
    intro p q h
    obtain ⟨s, _, hz, hw⟩ := h
    ext i j
    show p.val.1 i * p.val.2 j = q.val.1 i * q.val.2 j
    rw [hz i, hw j]
    ring)

theorem E_mk (p : Level n c) : E n c (project p) = vecMulVec p.val.1 p.val.2 := rfl

theorem E_cont : Continuous (E n c) := by
  apply Continuous.quotient_lift
  exact Continuous.matrix_vecMulVec (continuous_fst.comp continuous_subtype_val)
    (continuous_snd.comp continuous_subtype_val)

/-- the local section through the `i`-th column and row -/
def colF (i : Fin (n + 1)) : Mat n → V n := fun B j => B j i
def rowF (i : Fin (n + 1)) : Mat n → V n := fun B l => B i l
def invF (i : Fin (n + 1)) : Mat n → ℂ := fun B => (B i i)⁻¹
def G (i : Fin (n + 1)) : Mat n → Pairs n := fun B => (colF i B, (invF i • rowF i) B)

theorem sec_spec (A : Mat n) (hA : A ∈ affineLocus n c) (i : Fin (n + 1)) (hi : A i i ≠ 0) :
    (G i A).1 ⬝ᵥ (G i A).2 = c ∧ vecMulVec (G i A).1 (G i A).2 = A := by
  obtain ⟨htr, hm⟩ := hA
  have key : ∀ j l, A j i * ((A i i)⁻¹ * A i l) = A j l := by
    intro j l
    calc A j i * ((A i i)⁻¹ * A i l) = (A i i)⁻¹ * (A j i * A i l) := by ring
      _ = (A i i)⁻¹ * (A j l * A i i) := by rw [hm j i i l]
      _ = A j l := by rw [mul_comm (A j l), ← mul_assoc, inv_mul_cancel₀ hi, one_mul]
  constructor
  · have h1 : (G i A).1 ⬝ᵥ (G i A).2 = ∑ j, A j i * ((A i i)⁻¹ * A i j) := rfl
    rw [h1, ← htr]
    exact Finset.sum_congr rfl (fun j _ => key j j)
  · ext j l
    exact key j l

theorem exists_diag (A : Mat n) (hc : c ≠ 0) (htr : A.trace = c) : ∃ i, A i i ≠ 0 := by
  by_contra hall
  push_neg at hall
  apply hc
  rw [← htr]
  exact Finset.sum_eq_zero (fun i _ => hall i)

theorem range_E (hc : c ≠ 0) : Set.range (E n c) = affineLocus n c := by
  ext A
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    have hp := p.property
    refine And.intro ?_ ?_
    · show (vecMulVec p.val.1 p.val.2).trace = c
      exact (show (vecMulVec p.val.1 p.val.2).trace = p.val.1 ⬝ᵥ p.val.2 from rfl).trans hp
    · intro i j k l
      show p.val.1 i * p.val.2 k * (p.val.1 j * p.val.2 l) =
        p.val.1 i * p.val.2 l * (p.val.1 j * p.val.2 k)
      ring
  · intro hA
    have htrA : A.trace = c := by
      obtain ⟨h, -⟩ := hA
      exact h
    obtain ⟨i, hi⟩ := exists_diag A hc htrA
    obtain ⟨h1, h2⟩ := sec_spec A hA i hi
    exact ⟨project ⟨G i A, h1⟩, h2⟩

theorem E_inj (hc : c ≠ 0) : Function.Injective (E n c) := by
  intro x y hxy
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  obtain ⟨q, rfl⟩ := Quotient.exists_rep y
  have h : ∀ a b, p.val.1 a * p.val.2 b = q.val.1 a * q.val.2 b := by
    intro a b
    have := congrFun (congrFun hxy a) b
    exact this
  have hp := p.property
  obtain ⟨i, hi⟩ : ∃ i, p.val.1 i * p.val.2 i ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hc
    rw [← hp]
    exact Finset.sum_eq_zero (fun i _ => hall i)
  have hp1 : p.val.1 i ≠ 0 := left_ne_zero_of_mul hi
  have hqq : q.val.1 i * q.val.2 i ≠ 0 := by rw [← h i i]; exact hi
  have hq1 : q.val.1 i ≠ 0 := left_ne_zero_of_mul hqq
  have hq2 : q.val.2 i ≠ 0 := right_ne_zero_of_mul hqq
  apply Quotient.sound
  refine Exists.intro (q.val.1 i / p.val.1 i) ⟨div_ne_zero hq1 hp1, fun j => ?_, fun j => ?_⟩
  · have k1 : q.val.2 i * (q.val.1 j * p.val.1 i) = q.val.2 i * (q.val.1 i * p.val.1 j) := by
      linear_combination (-p.val.1 i) * (h j i) + (p.val.1 j) * (h i i)
    have k2 := mul_left_cancel₀ hq2 k1
    rw [div_mul_eq_mul_div, eq_div_iff hp1]
    exact k2
  · rw [div_mul_eq_mul_div, eq_div_iff hp1]
    linear_combination (h i j)

theorem locus_closed : IsClosed (affineLocus n c) := by
  have h : affineLocus n c = {A : Mat n | A.trace = c} ∩
      ⋂ i, ⋂ j, ⋂ k, ⋂ l, {A : Mat n | A i k * A j l = A i l * A j k} := by
    ext A
    simp only [affineLocus, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [h]
  refine IsClosed.inter (isClosed_eq continuous_id.matrix_trace continuous_const) ?_
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_iInter fun l => isClosed_eq ?_ ?_
  · exact (continuous_id.matrix_elem i k).mul (continuous_id.matrix_elem j l)
  · exact (continuous_id.matrix_elem i l).mul (continuous_id.matrix_elem j k)

def colL (i : Fin (n + 1)) : Mat n →L[ℂ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun := colF i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def rowL (i : Fin (n + 1)) : Mat n →L[ℂ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun := rowF i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def entL (i : Fin (n + 1)) : Mat n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => B i i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem G_analytic (i : Fin (n + 1)) (B : Mat n) (hB : B i i ≠ 0) : AnalyticAt ℂ (G i) B := by
  have hcol : AnalyticAt ℂ (colF i) B := (colL i).analyticAt B
  have hrow : AnalyticAt ℂ (rowF i) B := (rowL i).analyticAt B
  have hent : AnalyticAt ℂ (fun B : Mat n => B i i) B := (entL i).analyticAt B
  have hinv : AnalyticAt ℂ (invF i) B := hent.inv hB
  exact hcol.prod (hinv.smul hrow)

def bil (n : ℕ) : V n →L[ℂ] V n →L[ℂ] Mat n :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V n →ₗ[ℂ] Mat n) ≃ₗ[ℂ] (V n →L[ℂ] Mat n)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℂ (fun z w : V n => vecMulVec z w)
        (fun a b w => add_vecMulVec a b w) (fun r a w => smul_vecMulVec r a w)
        (fun z a b => vecMulVec_add z a b) (fun r z a => vecMulVec_smul r z a))

theorem bil_apply (z w : V n) : bil n z w = vecMulVec z w := rfl

theorem G_cont (i : Fin (n + 1)) :
    Continuous (fun B : {B : Set.range (E n c) // B.val i i ≠ 0} => G i B.val.val) := by
  have h1 : Continuous (fun B : {B : Set.range (E n c) // B.val i i ≠ 0} => B.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hc : Continuous (fun B : {B : Set.range (E n c) // B.val i i ≠ 0} => colF i B.val.val) :=
    (colL i).continuous.comp h1
  have hr : Continuous (fun B : {B : Set.range (E n c) // B.val i i ≠ 0} => rowF i B.val.val) :=
    (rowL i).continuous.comp h1
  have he : Continuous (fun B : {B : Set.range (E n c) // B.val i i ≠ 0} => B.val.val i i) :=
    (entL i).continuous.comp h1
  have hi : Continuous (fun B : {B : Set.range (E n c) // B.val i i ≠ 0} =>
      (B.val.val i i)⁻¹) := he.inv₀ (fun B => B.property)
  exact hc.prodMk (hi.smul hr)

theorem E_closedEmb (hc : c ≠ 0) : IsClosedEmbedding (E n c) := by
  let e' : Rotated n c → Set.range (E n c) := Set.rangeFactorization (E n c)
  let r : Set.range (E n c) → Rotated n c := Set.rangeSplitting (E n c)
  have hinj := E_inj (n := n) hc
  have hli : Function.LeftInverse r e' := by
    intro x
    apply hinj
    exact Set.apply_rangeSplitting (E n c) (e' x)
  have he' : Continuous e' := E_cont.subtype_mk _
  have hr : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro A
    have hA : A.val ∈ affineLocus n c := by
      rw [← range_E hc]
      exact A.property
    have htrA : A.val.trace = c := by
      obtain ⟨h, -⟩ := hA
      exact h
    obtain ⟨i, hi⟩ := exists_diag A.val hc htrA
    let S : Set (Set.range (E n c)) := {B | B.val i i ≠ 0}
    have hS : IsOpen S :=
      isOpen_ne_fun (continuous_subtype_val.matrix_elem i i) continuous_const
    have hon : ContinuousOn r S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hlev : ∀ B : S, (G i B.val.val).1 ⬝ᵥ (G i B.val.val).2 = c := by
        intro B
        have hB : B.val.val ∈ affineLocus n c := by
          rw [← range_E hc]
          exact B.val.property
        exact (sec_spec B.val.val hB i B.property).1
      have heq : S.domRestrict r = fun B => project ⟨G i B.val.val, hlev B⟩ := by
        funext B
        apply hinj
        have hB : B.val.val ∈ affineLocus n c := by
          rw [← range_E hc]
          exact B.val.property
        show E n c (r B.val) = vecMulVec (G i B.val.val).1 (G i B.val.val).2
        rw [(sec_spec B.val.val hB i B.property).2]
        exact Set.apply_rangeSplitting (E n c) B.val
      rw [heq]
      exact continuous_quotient_mk'.comp ((G_cont (c := c) i).subtype_mk _)
    exact hon.continuousAt (hS.mem_nhds hi)
  have hemb : IsEmbedding e' := IsEmbedding.of_leftInverse hli hr he'
  refine ⟨IsEmbedding.subtypeVal.comp hemb, ?_⟩
  rw [range_E hc]
  exact locus_closed

end

end OMA.D259M506815

open OMA.D259M506815 in
theorem OMA.solution : type_of% @OMA.S_mo_506815.main := by
  intro n c hc
  refine ⟨E n c, E_closedEmb hc, range_E hc, ?_, ?_, ?_⟩
  · intro g p
    show vecMulVec (g.val *ᵥ p.val.1) (p.val.2 ᵥ* star g.val) =
      g.val * vecMulVec p.val.1 p.val.2 * star g.val
    rw [mul_vecMulVec, vecMulVec_mul]
  · refine ⟨fun x => bil n x.1 x.2, fun x _ => (bil n).analyticAt_bilinear x, ?_⟩
    intro p
    rfl
  · intro A hA
    rw [range_E hc] at hA
    have htrA : A.trace = c := by
      obtain ⟨h, -⟩ := hA
      exact h
    obtain ⟨i, hi⟩ := exists_diag A hc htrA
    refine ⟨{B | B i i ≠ 0}, ?_, hi, G i, ?_, ?_⟩
    · exact isOpen_ne_fun (continuous_id.matrix_elem i i) continuous_const
    · intro B hB
      exact G_analytic i B hB
    · rintro B ⟨hB1, hB2⟩
      rw [range_E hc] at hB2
      obtain ⟨h1, h2⟩ := sec_spec B hB2 i hB1
      exact ⟨⟨G i B, h1⟩, rfl, h2⟩
