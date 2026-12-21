import OMAStatements.S_mo_206638

namespace P206638
open OMA.S_mo_206638
open OMA.S_mo_206638 renaming milnorCoordOpt → mO, milnorWeight → mW, milnorAct → mA, milnorEMap → mEM, milnorBMap → mBM, milnorBaseSetoid → mBS, milnorRawSetoid → mRS, assocSetoid → aS, assocMk → aMk, assocProj → aP, unitaryStd → uS, toUnitary → tU, MilnorE → ME, MilnorB → MB, MilnorRaw → MR, IsComplexVectorBundle → ICVB, OrthonormalBasis' → ONB, InvHermForm → IHF
open Quotient renaming mk → qmk, ind → qind, sound → qsd

open scoped Matrix ComplexOrder Topology
open Topology
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev GLn (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ
abbrev UG (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ
section Basics
variable {H : Type} [Group H]
lemma opt_mk (p : MR H) (i : ℕ) :
  mO i (qmk (mRS H) p) =
   if p.weight i ≠ 0 then some (p.coord i) else none := rfl
lemma wt_nonneg (e : ME H) (i : ℕ) : 0 ≤ mW i e := by
 induction e using qind with
 | _ p => exact p.nonneg i
lemma ext_E {e₁ e₂ : ME H} (hw : ∀ i, mW i e₁ = mW i e₂)
  (ho : ∀ i, mO i e₁ = mO i e₂) : e₁ = e₂ := by
 induction e₁ using qind with
 | _ p =>
 induction e₂ using qind with
 | _ q =>
 have hw' : ∀ i, p.weight i = q.weight i := λ i => hw i
 refine qsd ⟨Finsupp.ext hw', λ i hi => ?_⟩
 have h1 := ho i
 have hi' : q.weight i ≠ 0 := by rw [← hw' i]; exact hi
 rw [opt_mk, opt_mk, if_pos hi, if_pos hi'] at h1
 exact Option.some.inj h1
lemma opt_eq_none {e : ME H} {i : ℕ} :
  mO i e = none ↔ mW i e = 0 := by
 induction e using qind with
 | _ p =>
  rw [opt_mk]
  show _ ↔ p.weight i = 0
  by_cases h : p.weight i = 0
  ·simp [h]
  ·simp [h]
noncomputable def xc (i : ℕ) (e : ME H) : H := (mO i e).getD 1
lemma opt_eq_some {e : ME H} {i : ℕ} (h : 0 < mW i e) :
  mO i e = some (xc i e) := by
 unfold xc
 cases hc : mO i e with
 | none => exact absurd (opt_eq_none.1 hc) h.ne'
 | some x => rfl
lemma opt_eq_none' {e : ME H} {i : ℕ} (h : ¬ 0 < mW i e) :
  mO i e = none :=
 opt_eq_none.2 (le_antisymm (not_lt.1 h) (wt_nonneg e i))
lemma wt_act (h : H) (e : ME H) (i : ℕ) :
  mW i (mA h e) = mW i e := by
 induction e using qind with
 | _ p => rfl
lemma opt_act (h : H) (e : ME H) (i : ℕ) :
  mO i (mA h e) = (mO i e).map (h * ·) := by
 induction e using qind with
 | _ p =>
  show (if p.weight i ≠ 0 then some (h * p.coord i) else none) = _
  rw [opt_mk]
  split_ifs <;> rfl
lemma act_act (h k : H) (e : ME H) :
  mA h (mA k e) = mA (h * k) e := by
 refine ext_E (λ i => by simp only [wt_act]) (λ i => ?_)
 rw [opt_act, opt_act, opt_act]
 cases mO i e <;> simp [mul_assoc]
lemma act_one (e : ME H) : mA (1 : H) e = e := by
 refine ext_E (λ i => by simp only [wt_act]) (λ i => ?_)
 rw [opt_act]
 cases mO i e <;> simp
lemma xc_act {i : ℕ} {e : ME H} (hp : 0 < mW i e) (h : H) :
  xc i (mA h e) = h * xc i e := by
 unfold xc
 rw [opt_act, opt_eq_some hp]
 rfl
lemma act_free {h k : H} {x : ME H} (hx : mA h x = mA k x) : h = k := by
 obtain ⟨i, hi⟩ : ∃ i, 0 < mW i x := by
  induction x using qind with
  | _ p =>
   by_contra hcon
   push_neg at hcon
   have h0 : ∀ i, p.weight i = 0 := λ i => le_antisymm (hcon i) (p.nonneg i)
   have := p.sum_one
   rw [show p.weight = 0 from Finsupp.ext h0, Finsupp.sum_zero_index] at this
   exact zero_ne_one this
 have := congrArg (xc i) hx
 rw [xc_act hi, xc_act hi] at this
 exact mul_right_cancel this
lemma exists_pos (e : ME H) : ∃ i, 0 < mW i e := by
 induction e using qind with
 | _ p =>
  by_contra hcon
  push_neg at hcon
  have h0 : ∀ i, p.weight i = 0 := λ i => le_antisymm (hcon i) (p.nonneg i)
  have := p.sum_one
  rw [show p.weight = 0 from Finsupp.ext h0, Finsupp.sum_zero_index] at this
  exact zero_ne_one this
noncomputable def nrm (i : ℕ) (e : ME H) : ME H := mA (xc i e)⁻¹ e
lemma nrm_act {i : ℕ} {e : ME H} (hp : 0 < mW i e) (h : H) :
  nrm i (mA h e) = nrm i e := by
 unfold nrm
 rw [xc_act hp, act_act, mul_inv_rev, inv_mul_cancel_right]
lemma xc_nrm {i : ℕ} {e : ME H} (hp : 0 < mW i e) : xc i (nrm i e) = 1 := by
 unfold nrm
 rw [xc_act hp, inv_mul_cancel]
lemma wt_nrm (i j : ℕ) (e : ME H) : mW j (nrm i e) = mW j e :=
 wt_act _ _ _
lemma qB_act (h : H) (e : ME H) :
  (qmk (mBS H) (mA h e) : MB H) =
   qmk (mBS H) e :=
 Eq.symm (qsd ⟨h, rfl⟩)
def wB (i : ℕ) : MB H → ℝ :=
 Quotient.lift (s := mBS H) (mW i)
  (λ a b hab => by
   obtain ⟨h, hab⟩ := hab
   rw [← hab, wt_act])
noncomputable def sec (i : ℕ) (b : MB H) : ME H :=
 nrm i (Quotient.out (s := mBS H) b)
lemma sec_mk {i : ℕ} {e : ME H} (hp : 0 < mW i e) :
  sec i (qmk (mBS H) e) = nrm i e := by
 unfold sec
 obtain ⟨h, hh⟩ : ∃ h, mA h (Quotient.out (s := mBS H)
   (qmk (mBS H) e)) = e :=
  Quotient.exact (Quotient.out_eq (qmk (mBS H) e : MB H))
 generalize Quotient.out (s := mBS H) (qmk (mBS H) e) = o at hh ⊢
 subst hh
 rw [wt_act] at hp
 exact (nrm_act hp h).symm
lemma qB_sec (i : ℕ) (b : MB H) :
  (qmk (mBS H) (sec i b) : MB H) = b := by
 unfold sec nrm
 rw [qB_act]
 exact Quotient.out_eq b
def rAct (u : H) (e : ME H) : ME H :=
 Quotient.lift (s := mRS H)
  (λ p : MR H => qmk (mRS H)
   ⟨p.weight, p.nonneg, p.sum_one, λ i => p.coord i * u⟩)
  (λ a b hab => qsd ⟨hab.1, λ i hi => by simp only [hab.2 i hi]⟩)
  e
lemma wt_rAct (u : H) (e : ME H) (i : ℕ) :
  mW i (rAct u e) = mW i e := by
 induction e using qind with
 | _ p => rfl
lemma opt_rAct (u : H) (e : ME H) (i : ℕ) :
  mO i (rAct u e) = (mO i e).map (· * u) := by
 induction e using qind with
 | _ p =>
  show (if p.weight i ≠ 0 then some (p.coord i * u) else none) = _
  rw [opt_mk]
  split_ifs <;> rfl
lemma act_rAct (h u : H) (e : ME H) :
  mA h (rAct u e) = rAct u (mA h e) := by
 refine ext_E (λ i => by simp only [wt_act, wt_rAct]) (λ i => ?_)
 rw [opt_act, opt_rAct, opt_rAct, opt_act]
 cases mO i e <;> simp [mul_assoc]
lemma rAct_one (e : ME H) : rAct (1 : H) e = e := by
 refine ext_E (λ i => by simp only [wt_rAct]) (λ i => ?_)
 rw [opt_rAct]
 cases mO i e <;> simp
variable {K : Type} [Group K]
lemma wt_EMap (φ : H →* K) (e : ME H) (i : ℕ) :
  mW i (mEM φ e) = mW i e := by
 induction e using qind with
 | _ p => rfl
lemma opt_EMap (φ : H →* K) (e : ME H) (i : ℕ) :
  mO i (mEM φ e) = (mO i e).map φ := by
 induction e using qind with
 | _ p =>
  show (if p.weight i ≠ 0 then some (φ (p.coord i)) else none) = _
  rw [opt_mk]
  split_ifs <;> rfl
lemma EMap_act (φ : H →* K) (g : H) (e : ME H) :
  mEM φ (mA g e) = mA (φ g) (mEM φ e) := by
 refine ext_E (λ i => by simp only [wt_act, wt_EMap]) (λ i => ?_)
 rw [opt_EMap, opt_act, opt_act, opt_EMap]
 cases mO i e <;> simp [map_mul]
lemma xc_EMap (φ : H →* K) {i : ℕ} {e : ME H} (hp : 0 < mW i e) :
  xc i (mEM φ e) = φ (xc i e) := by
 unfold xc
 rw [opt_EMap, opt_eq_some hp]
 rfl
lemma exists_posB (b : MB H) : ∃ i, 0 < wB i b := by
 induction b using qind with
 | _ e => exact exists_pos e
lemma wB_BMap (φ : H →* K) (b : MB H) (i : ℕ) :
  wB i (mBM φ b) = wB i b := by
 induction b using qind with
 | _ e => exact wt_EMap φ e i
end Basics
section Topo
variable {H : Type} [Group H] [TopologicalSpace H]
lemma some_mem_image {U : Set H} {x : H} :
  (some x ∈ (some '' U : Set (Option H))) ↔ x ∈ U :=
 ⟨λ ⟨y, hy, hyx⟩ => by rw [← Option.some.inj hyx]; exact hy, λ hx => ⟨x, hx, rfl⟩⟩
lemma none_mem_image {U : Set H} : (none ∈ (some '' U : Set (Option H))) ↔ False :=
 ⟨λ ⟨_, _, hy⟩ => Option.some_ne_none _ hy, False.elim⟩
lemma continuous_wt (i : ℕ) : Continuous (mW (H := H) i) :=
 continuous_iff_le_induced.2 (inf_le_left.trans
  (iInf_le (λ j => TopologicalSpace.induced (mW (H := H) j) inferInstance) i))
lemma continuous_opt (i : ℕ) :
  @Continuous _ _ _ (optCoordTop H) (mO (H := H) i) :=
 continuous_iff_le_induced.2 (inf_le_right.trans
  (iInf_le (λ j => TopologicalSpace.induced (mO (H := H) j) (optCoordTop H)) i))
lemma isOpen_pos (i : ℕ) : IsOpen {e : ME H | 0 < mW i e} :=
 isOpen_lt continuous_const (continuous_wt i)
lemma isOpen_opt (i : ℕ) {U : Set H} (hU : IsOpen U) :
  IsOpen ((mO (H := H) i) ⁻¹' (some '' U)) := by
 letI : TopologicalSpace (Option H) := optCoordTop H
 exact (continuous_opt i).isOpen_preimage _ (Or.inr ⟨U, hU, rfl⟩)
lemma contOn_xc (i : ℕ) : ContinuousOn (xc (H := H) i) {e | 0 < mW i e} := by
 rw [continuousOn_iff']
 intro t ht
 refine ⟨(mO i) ⁻¹' (some '' t), isOpen_opt i ht, ?_⟩
 ext e
 simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
 constructor
 ·rintro ⟨h1, h2⟩
  exact ⟨by rw [opt_eq_some h2]; exact some_mem_image.2 h1, h2⟩
 ·rintro ⟨h1, h2⟩
  rw [opt_eq_some h2] at h1
  exact ⟨some_mem_image.1 h1, h2⟩
lemma contE {X : Type} [TopologicalSpace X] (f : X → ME H)
  (hw : ∀ i, Continuous λ x => mW i (f x))
  (ho : ∀ i (U : Set H), IsOpen U →
   IsOpen ((λ x => mO i (f x)) ⁻¹' (some '' U))) :
  Continuous f := by
 have k1 : ∀ i, Continuous[_, TopologicalSpace.induced (mW (H := H) i) inferInstance] f :=
  λ i => continuous_induced_rng.2 (hw i)
 have k2 : ∀ i, Continuous[_, TopologicalSpace.induced (mO (H := H) i) (optCoordTop H)] f := by
  intro i
  refine continuous_induced_rng.2 ?_
  letI : TopologicalSpace (Option H) := optCoordTop H
  rw [continuous_def]
  intro s hs
  have hs' : s = Set.univ ∨ ∃ U : Set H, IsOpen U ∧ s = some '' U := hs
  rcases hs' with rfl | ⟨U, hU, rfl⟩
  ·exact isOpen_univ
  ·exact ho i U hU
 exact continuous_inf_rng.2 ⟨continuous_iInf_rng.2 k1, continuous_iInf_rng.2 k2⟩
lemma contE' {X : Type} [TopologicalSpace X] (f : X → ME H) (w : ℕ → X → ℝ)
  (y : ℕ → X → H) (hw : ∀ j x, mW j (f x) = w j x) (hwc : ∀ j, Continuous (w j))
  (hy : ∀ j x, 0 < w j x → mO j (f x) = some (y j x))
  (hyc : ∀ j, ContinuousOn (y j) {x | 0 < w j x}) : Continuous f := by
 refine contE f (λ j => ?_) (λ j U hU => ?_)
 ·simp only [hw]; exact hwc j
 ·have hS : IsOpen ({x | 0 < w j x} ∩ (y j) ⁻¹' U) :=
   (hyc j).isOpen_inter_preimage (isOpen_lt continuous_const (hwc j)) hU
  convert hS using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
  by_cases hx : 0 < w j x
  ·rw [hy j x hx, some_mem_image]; simp [hx]
  ·have : mO j (f x) = none := opt_eq_none' (by rw [hw]; exact hx)
   rw [this, none_mem_image]; simp [hx]
lemma continuous_act [ContinuousMul H] (h : H) : Continuous (mA (H := H) h) :=
 contE' _ (λ j e => mW j e) (λ j e => h * xc j e) (λ j e => wt_act h e j)
  continuous_wt (λ j e hp => by rw [opt_act, opt_eq_some hp]; rfl)
  (λ j => (continuous_mul_left h).comp_continuousOn (contOn_xc j))
lemma oq_of {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y)
  (hq : IsQuotientMap q) (a : ι → X → X) (ha : ∀ i, Continuous (a i))
  (hsat : ∀ x y, q x = q y → ∃ i, a i x = y) (hinv : ∀ i x, q (a i x) = q x) :
  IsOpenQuotientMap q := by
 refine ⟨hq.surjective, hq.continuous, λ U hU => ?_⟩
 rw [← hq.isOpen_preimage]
 have : q ⁻¹' (q '' U) = ⋃ i, (a i) ⁻¹' U := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
  constructor
  ·rintro ⟨u, hu, hux⟩
   obtain ⟨i, hi⟩ := hsat x u hux.symm
   exact ⟨i, by rw [hi]; exact hu⟩
  ·rintro ⟨i, hi⟩
   exact ⟨_, hi, hinv i x⟩
 rw [this]
 exact isOpen_iUnion λ i => (ha i).isOpen_preimage U hU
lemma qBoq [ContinuousMul H] :
  IsOpenQuotientMap (λ e : ME H => (qmk (mBS H) e : MB H)) :=
 oq_of _ isQuotientMap_quotient_mk' (λ h : H => mA h) continuous_act
  (λ x y hxy => Quotient.exact hxy) (λ h x => qB_act h x)
lemma isOpen_base [ContinuousMul H] (i : ℕ) : IsOpen {b : MB H | 0 < wB i b} :=
 (qBoq.isQuotientMap.isOpen_preimage).1 (isOpen_pos i)
lemma nrm_contAt [IsTopologicalGroup H] {i : ℕ} {e : ME H}
  (hp : 0 < mW i e) : ContinuousAt (nrm i) e := by
 have hc : Continuous λ p : {e : ME H // 0 < mW i e} => nrm i p.1 := by
  have hxi : Continuous λ p : {e : ME H // 0 < mW i e} => xc i p.1 :=
   (contOn_xc i).comp_continuous continuous_subtype_val (λ p => p.2)
  refine contE' _ (λ j p => mW j p.1) (λ j p => (xc i p.1)⁻¹ * xc j p.1)
   (λ j p => wt_nrm i j p.1) (λ j => (continuous_wt j).comp continuous_subtype_val)
   (λ j p hp => ?_) (λ j => ?_)
  ·have hp' : 0 < mW j p.1 := hp
   unfold nrm
   rw [opt_act, opt_eq_some hp']
   rfl
  ·exact hxi.continuousOn.inv.mul
    ((contOn_xc j).comp continuous_subtype_val.continuousOn (λ p hp => hp))
 have h2 : ContinuousOn (nrm (H := H) i) {e | 0 < mW i e} := by
  rw [continuousOn_iff_continuous_restrict]
  exact hc
 exact h2.continuousAt ((isOpen_pos i).mem_nhds hp)
lemma sec_contAt [IsTopologicalGroup H] {i : ℕ} {e : ME H}
  (hp : 0 < mW i e) :
  ContinuousAt (sec i) (qmk (mBS H) e : MB H) := by
 refine (qBoq.continuousAt_comp_iff (x := e)).1 ?_
 refine (nrm_contAt hp).congr ?_
 filter_upwards [(isOpen_pos i).mem_nhds hp] with x hx
 exact (sec_mk hx).symm
variable {n : ℕ}
lemma qAoq [ContinuousMul H] (ρ : H →* GLn n) :
  IsOpenQuotientMap (λ p : ME H × (Fin n → ℂ) =>
   (qmk (aS ρ) p : Assoc ρ)) :=
 oq_of _ isQuotientMap_quotient_mk'
  (λ (h : H) (p : ME H × (Fin n → ℂ)) =>
   (mA h p.1, (ρ h : Mat n) *ᵥ p.2))
  (λ h => by
   have h1 : Continuous λ v : Fin n → ℂ => (ρ h : Mat n) *ᵥ v :=
    continuous_const.matrix_mulVec continuous_id
   exact ((continuous_act h).comp continuous_fst).prodMk (h1.comp continuous_snd))
  (λ x y hxy => by
   obtain ⟨h, h1, h2⟩ := Quotient.exact hxy
   exact ⟨h, Prod.ext h1 h2⟩)
  (λ h x => Eq.symm (qsd ⟨h, rfl, rfl⟩))
lemma continuous_proj [ContinuousMul H] (ρ : H →* GLn n) :
  Continuous (aP ρ) :=
 (qAoq ρ).continuous_comp_iff.1 (qBoq.continuous.comp continuous_fst)
noncomputable def fc (ρ : H →* GLn n) (i : ℕ)
  (p : ME H × (Fin n → ℂ)) : Fin n → ℂ :=
 (mO i p.1).elim 0
  (λ x => ((ρ x⁻¹ : GLn n) : Mat n) *ᵥ p.2)
lemma fc_act (ρ : H →* GLn n) (i : ℕ) (h : H)
  (e : ME H) (v : Fin n → ℂ) :
  fc ρ i (mA h e, (ρ h : Mat n) *ᵥ v) = fc ρ i (e, v) := by
 show (mO i (mA h e)).elim _ _ = (mO i e).elim _ _
 rw [opt_act]
 cases mO i e with
 | none => rfl
 | some x =>
  show ((ρ (h * x)⁻¹ : GLn n) : Mat n) *ᵥ
    ((ρ h : Mat n) *ᵥ v) =
   ((ρ x⁻¹ : GLn n) : Mat n) *ᵥ v
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
lemma fc_some (ρ : H →* GLn n) {i : ℕ} {e : ME H}
  (hp : 0 < mW i e) (v : Fin n → ℂ) :
  fc ρ i (e, v) =
   ((ρ (xc i e)⁻¹ : GLn n) : Mat n) *ᵥ v := by
 unfold fc
 rw [opt_eq_some hp]
 rfl
noncomputable def tF (ρ : H →* GLn n) (i : ℕ) :
  Assoc ρ → MB H × (Fin n → ℂ) :=
 Quotient.lift (s := aS ρ)
  (λ p => ((qmk (mBS H) p.1 : MB H), fc ρ i p))
  (by
   rintro ⟨e, v⟩ ⟨e', v'⟩ ⟨h, h1, h2⟩
   dsimp only at h1 h2
   subst h1 h2
   exact Prod.ext (qB_act h e).symm (fc_act ρ i h e v).symm)
noncomputable def tI (ρ : H →* GLn n) (i : ℕ)
  (q : MB H × (Fin n → ℂ)) : Assoc ρ :=
 aMk ρ (sec i q.1) q.2
lemma fc_contOn [IsTopologicalGroup H] (ρ : H →* GLn n)
  (hρ : Continuous λ h : H => ((ρ h⁻¹ : GLn n) : Mat n)) (i : ℕ) :
  ContinuousOn (fc ρ i) {p : ME H × (Fin n → ℂ) | 0 < mW i p.1} := by
 have h3 : Continuous λ q : Mat n × (Fin n → ℂ) => q.1 *ᵥ q.2 :=
  continuous_fst.matrix_mulVec continuous_snd
 have h1 : ContinuousOn (λ p : ME H × (Fin n → ℂ) => ((ρ (xc i p.1)⁻¹ : GLn n) : Mat n))
   {p | 0 < mW i p.1} :=
  hρ.comp_continuousOn ((contOn_xc i).comp continuous_fst.continuousOn (λ p hp => hp))
 refine (h3.comp_continuousOn (h1.prodMk continuousOn_snd)).congr ?_
 rintro ⟨a, b⟩ hp
 have hp' : 0 < mW i a := hp
 exact fc_some ρ hp' b
lemma fc_contAt [IsTopologicalGroup H] (ρ : H →* GLn n)
  (hρ : Continuous λ h : H => ((ρ h⁻¹ : GLn n) : Mat n))
  {i : ℕ} {e : ME H} (hp : 0 < mW i e) (v : Fin n → ℂ) :
  ContinuousAt (fc ρ i) (e, v) := by
 have hm : {p : ME H × (Fin n → ℂ) | 0 < mW i p.1} ∈ nhds (e, v) :=
  ((isOpen_pos i).preimage continuous_fst).mem_nhds hp
 exact (fc_contOn ρ hρ i).continuousAt hm
lemma tF_contOn [IsTopologicalGroup H] (ρ : H →* GLn n)
  (hρ : Continuous λ h : H =>
   ((ρ h⁻¹ : GLn n) : Mat n)) (i : ℕ) :
  ContinuousOn (tF ρ i) (aP ρ ⁻¹' {b | 0 < wB i b}) := by
 intro x hx
 induction x using qind with
 | _ p =>
 obtain ⟨e, v⟩ := p
 have hp : 0 < mW i e := hx
 refine ContinuousAt.continuousWithinAt ?_
 refine ((qAoq ρ).continuousAt_comp_iff (x := (e, v))).1 ?_
 show ContinuousAt (λ p : ME H × (Fin n → ℂ) => ((qmk (mBS H) p.1 : MB H), fc ρ i p)) (e, v)
 exact ((qBoq.continuous.comp continuous_fst).continuousAt).prodMk (fc_contAt ρ hρ hp v)
lemma tI_contOn [IsTopologicalGroup H] (ρ : H →* GLn n) (i : ℕ) :
  ContinuousOn (tI ρ i) ({b | 0 < wB i b} ×ˢ Set.univ) := by
 rintro ⟨b, w⟩ ⟨hb, -⟩
 induction b using qind with
 | _ e =>
 have hp : 0 < mW i e := hb
 refine ContinuousAt.continuousWithinAt ?_
 refine ((qBoq.prodMap IsOpenQuotientMap.id).continuousAt_comp_iff (x := (e, w))).1 ?_
 have hev : (λ p : ME H × (Fin n → ℂ) => aMk ρ (nrm i p.1) p.2) =ᶠ[nhds (e, w)]
   (tI ρ i ∘ Prod.map (λ e => (qmk (mBS H) e : MB H)) id) := by
  filter_upwards [((isOpen_pos i).preimage continuous_fst).mem_nhds hp] with p hp'
  have hp'' : 0 < mW i p.1 := hp'
  show aMk ρ (nrm i p.1) p.2 = aMk ρ (sec i (qmk _ p.1)) p.2
  rw [sec_mk hp'']
 refine ContinuousAt.congr ?_ hev
 exact (qAoq ρ).continuous.continuousAt.comp
  ((ContinuousAt.comp (g := nrm i) (f := Prod.fst) (nrm_contAt hp)
   continuous_fst.continuousAt).prodMk continuous_snd.continuousAt)
noncomputable def triv [IsTopologicalGroup H] (ρ : H →* GLn n)
  (hρ : Continuous λ h : H =>
   ((ρ h⁻¹ : GLn n) : Mat n)) (i : ℕ) :
  Bundle.Trivialization (Fin n → ℂ) (aP ρ) where
 toFun := tF ρ i
 invFun := tI ρ i
 source := aP ρ ⁻¹' {b | 0 < wB i b}
 target := {b | 0 < wB i b} ×ˢ Set.univ
 map_source' := by
  intro x hx
  induction x using qind with
  | _ p => exact ⟨hx, Set.mem_univ _⟩
 map_target' := by
  rintro ⟨b, w⟩ ⟨hb, -⟩
  show 0 < wB i (qmk (mBS H) (sec i b))
  rw [qB_sec]
  exact hb
 left_inv' := by
  intro x hx
  induction x using qind with
  | _ p =>
   obtain ⟨e, v⟩ := p
   have hp : 0 < mW i e := hx
   show aMk ρ (sec i (qmk _ e)) (fc ρ i (e, v)) = qmk _ (e, v)
   rw [sec_mk hp, fc_some ρ hp]
   exact Eq.symm (qsd ⟨(xc i e)⁻¹, rfl, rfl⟩)
 right_inv' := by
  rintro ⟨b, w⟩ ⟨hb, -⟩
  induction b using qind with
  | _ e =>
   have hp : 0 < mW i e := hb
   show ((qmk (mBS H) (sec i (qmk _ e)) : MB H),
    fc ρ i (sec i (qmk _ e), w)) = (qmk _ e, w)
   rw [sec_mk hp]
   have hq : 0 < mW i (nrm i e) := by rw [wt_nrm]; exact hp
   refine Prod.ext (qB_act _ _) ?_
   show fc ρ i (nrm i e, w) = w
   rw [fc_some ρ hq, xc_nrm hp]
   simp
 open_source := (isOpen_base i).preimage (continuous_proj ρ)
 open_target := (isOpen_base i).prod isOpen_univ
 continuousOn_toFun := tF_contOn ρ hρ i
 continuousOn_invFun := tI_contOn ρ i
 baseSet := {b | 0 < wB i b}
 open_baseSet := isOpen_base i
 source_eq := rfl
 target_eq := rfl
 proj_toFun := by
  intro x _
  induction x using qind with
  | _ p => rfl
lemma bundle [IsTopologicalGroup H] (ρ : H →* GLn n)
  (hρ : Continuous λ h : H =>
   ((ρ h⁻¹ : GLn n) : Mat n)) :
  ICVB ρ := by
 intro b
 induction b using qind with
 | _ e =>
 obtain ⟨i, hi⟩ := exists_pos e
 refine ⟨triv ρ hρ i, hi, λ e' _ => ?_⟩
 show IsLinearMap ℂ λ v => fc ρ i (e', v)
 by_cases hq : 0 < mW i e'
 ·simp only [fc_some ρ hq]
  exact ⟨λ a b => Matrix.mulVec_add _ a b, λ c a => Matrix.mulVec_smul _ c a⟩
 ·have h0 : ∀ v, fc ρ i (e', v) = 0 := λ v => by unfold fc; rw [opt_eq_none' hq]; rfl
  simp only [h0]
  exact ⟨λ _ _ => (add_zero 0).symm, λ c _ => (smul_zero c).symm⟩
end Topo
lemma hstd (n : ℕ) : Continuous λ h : UG n =>
  ((uS n h⁻¹ : GLn n) : Mat n) := by
 show Continuous λ h : UG n =>
  ((h⁻¹ : UG n) : Mat n)
 exact continuous_subtype_val.comp continuous_inv
lemma bundle_std (n : ℕ) : ICVB (uS n) :=
 bundle (uS n) (hstd n)
section LinAlg
variable {n : ℕ}
lemma mas (a b c : Mat n) : a * b * c = a * (b * c) := Matrix.mul_assoc a b c
lemma m1l (a : Mat n) : 1 * a = a := Matrix.one_mul a
lemma m1r (a : Mat n) : a * 1 = a := Matrix.mul_one a
lemma mvv (a b : Mat n) (v : Fin n → ℂ) : a *ᵥ (b *ᵥ v) = (a * b) *ᵥ v := by
 rw [Matrix.mulVec_mulVec]
lemma m1v (v : Fin n → ℂ) : (1 : Mat n) *ᵥ v = v := Matrix.one_mulVec v
lemma star_ofReal' (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
lemma diagPD {M : Mat n} (hM : M.PosDef) :
  ∃ (u : Mat n) (l : Fin n → ℝ), star u * u = 1 ∧ u * star u = 1 ∧ (∀ i, 0 < l i) ∧
   M = u * Matrix.diagonal (λ i => (l i : ℂ)) * star u := by
 refine ⟨hM.1.eigenvectorUnitary, hM.1.eigenvalues, Unitary.coe_star_mul_self _,
  Unitary.coe_mul_star_self _, hM.eigenvalues_pos, ?_⟩
 conv_lhs => rw [hM.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
 rfl
lemma sc1 {x : ℝ} (hx : 0 < x) :
  (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * ((x : ℂ) * (((Real.sqrt x)⁻¹ : ℝ) : ℂ)) = 1 := by
 have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
 have h : (Real.sqrt x)⁻¹ * (x * (Real.sqrt x)⁻¹) = 1 := by
  rw [show (Real.sqrt x)⁻¹ * (x * (Real.sqrt x)⁻¹) = x * (Real.sqrt x ^ 2)⁻¹ by ring, hs,
   mul_inv_cancel₀ hx.ne']
 exact_mod_cast h
lemma sc2 {x : ℝ} (hx : 0 < x) :
  ((Real.sqrt x : ℝ) : ℂ) * (((Real.sqrt x)⁻¹ : ℝ) : ℂ) = 1 := by
 have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
 rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs0, Complex.ofReal_one]
lemma mul3 (a b c x : Mat n) (h : a * (b * c) = 1) :
  a * (b * (c * x)) = x := by
 rw [← mas b, ← mas a, h, m1l]
lemma dstar {c : Fin n → ℝ} :
  star (Matrix.diagonal (λ i => (c i : ℂ))) = Matrix.diagonal (λ i => (c i : ℂ)) := by
 rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
 congr 1
 funext i
 exact star_ofReal' (c i)
lemma part3 {G : Type} [Group G] [Fintype G] (ρ : Rep G n) :
  ∃ M : IHF ρ, Nonempty (ONB M) := by
 classical
 have hPD : (∑ g : G, (ρ g : Mat n)ᴴ * (ρ g : Mat n)).PosDef := by
  refine Matrix.posDef_sum Finset.univ_nonempty λ g _ => ?_
  exact Matrix.PosDef.conjTranspose_mul_self _
   (Matrix.mulVec_injective_iff_isUnit.2 (Units.isUnit _))
 have hinv : ∀ h : G, (ρ h : Mat n)ᴴ *
   (∑ g : G, (ρ g : Mat n)ᴴ * (ρ g : Mat n)) *
    (ρ h : Mat n) =
   ∑ g : G, (ρ g : Mat n)ᴴ * (ρ g : Mat n) := by
  intro h
  rw [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight h)
   (λ g => (ρ g : Mat n)ᴴ * (ρ g : Mat n))]
  refine Finset.sum_congr rfl λ g _ => ?_
  simp only [Equiv.coe_mulRight, map_mul, Units.val_mul, Matrix.conjTranspose_mul,
   mas]
 obtain ⟨u, l, hUU, hUU', hl, hM⟩ := diagPD hPD
 set M := ∑ g : G, (ρ g : Mat n)ᴴ * (ρ g : Mat n) with hMdef
 have hc1 : ∀ X : Mat n, star u * (u * X) = X :=
  λ X => by rw [← mas, hUU, m1l]
 have hc2 : ∀ X : Mat n, u * (star u * X) = X :=
  λ X => by rw [← mas, hUU', m1l]
 let dc : Mat n := Matrix.diagonal (λ i => (((Real.sqrt (l i))⁻¹ : ℝ) : ℂ))
 let dd : Mat n := Matrix.diagonal (λ i => ((Real.sqrt (l i) : ℝ) : ℂ))
 have hcd : dc * dd = 1 := by
  simp only [dc, dd, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  rw [mul_comm]
  exact sc2 (hl i)
 have hdc : dd * dc = 1 := by
  simp only [dc, dd, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  exact sc2 (hl i)
 have hcLc : dc * (Matrix.diagonal (λ i => (l i : ℂ)) * dc) = 1 := by
  simp only [dc, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  exact sc1 (hl i)
 let Bm : Mat n := u * dc
 let Bi : Mat n := dd * star u
 have h1 : Bm * Bi = 1 := by
  simp only [Bm, Bi, mas]
  rw [← mas dc, hcd, m1l, hUU']
 have h2 : Bi * Bm = 1 := by
  simp only [Bm, Bi, mas, hc1]
  exact hdc
 let Bg : GLn n := ⟨Bm, Bi, h1, h2⟩
 have horth : (Bg : Mat n)ᴴ * M * (Bg : Mat n) = 1 := by
  show Bmᴴ * M * Bm = 1
  rw [← Matrix.star_eq_conjTranspose, hM]
  simp only [Bm, star_mul, star_star, dstar, dc, mas, hc1]
  exact hcLc
 exact ⟨⟨M, hPD, hinv⟩, ⟨⟨Bg, horth⟩⟩⟩
lemma comm_diag {R : Mat n} {l : Fin n → ℝ} (f : ℝ → ℝ)
  (h : Matrix.diagonal (λ i => (l i : ℂ)) * R = R * Matrix.diagonal (λ i => (l i : ℂ))) :
  Matrix.diagonal (λ i => (f (l i) : ℂ)) * R = R * Matrix.diagonal (λ i => (f (l i) : ℂ)) := by
 ext j k
 have hjk := congrArg (λ A : Mat n => A j k) h
 simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hjk ⊢
 by_cases hR : R j k = 0
 ·simp [hR]
 ·have h1 : (l j : ℂ) = l k := mul_right_cancel₀ hR (hjk.trans (mul_comm _ _))
  have h2 : l j = l k := by exact_mod_cast h1
  rw [h2, mul_comm]
lemma polar {G : Type} [Group G] (φ ψ : G →* UG n)
  (C : Mat n) (hCu : IsUnit C)
  (hC : ∀ g, C * (φ g : Mat n) = (ψ g : Mat n) * C) :
  ∃ W : UG n, ∀ g,
   (W : Mat n) * φ g = (ψ g : Mat n) * W := by
 have hD : (star C * C).PosDef := by
  rw [Matrix.star_eq_conjTranspose]
  exact Matrix.PosDef.conjTranspose_mul_self C (Matrix.mulVec_injective_iff_isUnit.2 hCu)
 have hDP : ∀ g, star C * C * (φ g : Mat n) =
   (φ g : Mat n) * (star C * C) := by
  intro g
  have e1 : star (φ g : Mat n) * star C = star C * star (ψ g : Mat n) := by
   rw [← star_mul, ← star_mul, hC g]
  have h1 : star C * (ψ g : Mat n) = (φ g : Mat n) * star C := by
   calc
    star C * (ψ g : Mat n)
     = (φ g : Mat n) * (star (φ g : Mat n) * star C) *
       (ψ g : Mat n) := by
      rw [← mas (φ g : Mat n), Unitary.mul_star_self_of_mem (φ g).2,
       m1l]
    _ = (φ g : Mat n) * star C *
       (star (ψ g : Mat n) * (ψ g : Mat n)) := by
      rw [e1]; simp only [mas]
    _ = _ := by rw [Unitary.star_mul_self_of_mem (ψ g).2, m1r]
  calc
   star C * C * (φ g : Mat n)
    = star C * (C * (φ g : Mat n)) := mas _ _ _
   _ = star C * (ψ g : Mat n) * C := by rw [hC g, mas]
   _ = _ := by rw [h1, mas]
 obtain ⟨u, l, hUU, hUU', hl, hDe⟩ := diagPD hD
 have hc1 : ∀ X : Mat n, star u * (u * X) = X :=
  λ X => by rw [← mas, hUU, m1l]
 have hc2 : ∀ X : Mat n, u * (star u * X) = X :=
  λ X => by rw [← mas, hUU', m1l]
 obtain ⟨Λ, hΛ⟩ : ∃ Λ : Mat n, Λ = Matrix.diagonal (λ i => (l i : ℂ)) :=
  ⟨_, rfl⟩
 obtain ⟨dc, hdc⟩ : ∃ dc : Mat n,
   dc = Matrix.diagonal (λ i => (((Real.sqrt (l i))⁻¹ : ℝ) : ℂ)) := ⟨_, rfl⟩
 rw [← hΛ] at hDe
 have hcLc : dc * (Λ * dc) = 1 := by
  rw [hdc, hΛ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact sc1 (hl i)
 have hPinvH : star (u * dc * star u) =
   u * dc * star u := by
  rw [star_mul, star_mul, star_star, hdc, dstar, mas]
 have hPc : ∀ g, u * dc * star u *
   (φ g : Mat n) = (φ g : Mat n) *
    (u * dc * star u) := by
  intro g
  obtain ⟨P, hPdef⟩ : ∃ P : Mat n, P = (φ g : Mat n) :=
   ⟨_, rfl⟩
  rw [← hPdef]
  have hDPg := hDP g
  rw [← hPdef, hDe] at hDPg
  have hΛR : Λ * (star u * P * u) =
    (star u * P * u) * Λ := by
   have := congrArg (λ X => star u * X * u) hDPg
   simp only [mas, hc1, hUU, m1r] at this ⊢
   exact this
  have hRc : dc * (star u * P * u) =
    (star u * P * u) * dc := by
   rw [hΛ] at hΛR
   rw [hdc]
   exact comm_diag (λ x : ℝ => (Real.sqrt x)⁻¹) hΛR
  have hP : P = u * (star u * P * u) * star u := by
   simp only [mas, hUU', m1r, hc2]
  calc
   u * dc * star u * P
    = u * dc * star u *
      (u * (star u * P * u) * star u) := by
     rw [← hP]
   _ = u * (dc * (star u * P * u)) * star u := by
     simp only [mas, hc1]
   _ = u * ((star u * P * u) * dc) * star u := by
     rw [hRc]
   _ = (u * (star u * P * u) * star u) *
      (u * dc * star u) := by
     simp only [mas, hc1]
   _ = P * (u * dc * star u) := by rw [← hP]
 have hWW : star (C * (u * dc * star u)) *
   (C * (u * dc * star u)) = 1 := by
  rw [star_mul, hPinvH]
  calc
   u * dc * star u * star C *
     (C * (u * dc * star u))
    = (u * dc * star u) * (star C * C) *
      (u * dc * star u) := by simp only [mas]
   _ = (u * dc * star u) * (u * Λ * star u) *
      (u * dc * star u) := by rw [hDe]
   _ = 1 := by
     simp only [mas, hc1]
     rw [mul3 _ _ _ _ hcLc, hUU']
 refine ⟨⟨C * (u * dc * star u),
  (Matrix.mem_unitaryGroup_iff').2 hWW⟩, λ g => ?_⟩
 show C * (u * dc * star u) *
   (φ g : Mat n) = (ψ g : Mat n) *
    (C * (u * dc * star u))
 calc
  C * (u * dc * star u) *
    (φ g : Mat n)
   = C * (u * dc * star u *
    (φ g : Mat n)) := mas _ _ _
  _ = C * ((φ g : Mat n) *
    (u * dc * star u)) := by
   rw [hPc g]
  _ = C * (φ g : Mat n) *
    (u * dc * star u) :=
   (mas _ _ _).symm
  _ = (ψ g : Mat n) * C *
    (u * dc * star u) := by
   rw [hC g]
  _ = _ := mas _ _ _
end LinAlg
section PathU
variable {n : ℕ}
lemma q_unitary {V : Mat n} (hV : star V * V = 1) (z : Fin n → ℂ) :
  star (V *ᵥ z) ⬝ᵥ (V *ᵥ z) = star z ⬝ᵥ z := by
 rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, mvv,
  ← Matrix.star_eq_conjTranspose, hV, m1v]
lemma q_smul (r : ℝ) (z : Fin n → ℂ) :
  star ((r : ℂ) • z) ⬝ᵥ ((r : ℂ) • z) = ((r ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ z) := by
 rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, star_ofReal']
 push_cast
 ring
lemma cayley {V : Mat n} (hV : V ∈ UG n)
  (h1 : IsUnit (1 + V)) :
  Joined (1 : UG n) ⟨V, hV⟩ := by
 have hVV : star V * V = 1 := (Matrix.mem_unitaryGroup_iff').1 hV
 let A : unitInterval → Mat n := λ s =>
  (((1 - (s : ℝ)) : ℝ) : ℂ) • (1 : Mat n) + (((1 + (s : ℝ)) : ℝ) : ℂ) • V
 let N : unitInterval → Mat n := λ s =>
  (((1 + (s : ℝ)) : ℝ) : ℂ) • (1 : Mat n) + (((1 - (s : ℝ)) : ℝ) : ℂ) • V
 have hN : ∀ s, IsUnit (N s).det := by
  intro s
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  by_cases hs : (s : ℝ) = 0
  ·have : N s = 1 + V := by simp only [N, hs, sub_zero, add_zero, Complex.ofReal_one, one_smul]
   rw [this]
   exact Matrix.mulVec_injective_iff_isUnit.2 h1
  ·have key : ∀ z, N s *ᵥ z = 0 → z = 0 := by
    intro z hz
    have e1 : (((1 + (s : ℝ)) : ℝ) : ℂ) • z = -((((1 - (s : ℝ)) : ℝ) : ℂ) • (V *ᵥ z)) := by
     simp only [N, Matrix.add_mulVec, Matrix.smul_mulVec, m1v] at hz
     exact eq_neg_of_add_eq_zero_left hz
    have e2 := congrArg (λ w => star w ⬝ᵥ w) e1
    simp only [star_neg, neg_dotProduct, dotProduct_neg, neg_neg] at e2
    rw [q_smul, q_smul, q_unitary hVV] at e2
    have e3 : (((4 * (s : ℝ)) : ℝ) : ℂ) * (star z ⬝ᵥ z) = 0 := by
     have : (((4 * (s : ℝ)) : ℝ) : ℂ) =
       (((1 + (s : ℝ)) ^ 2 : ℝ) : ℂ) - (((1 - (s : ℝ)) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
     rw [this, sub_mul, e2, sub_self]
    have hq : star z ⬝ᵥ z = 0 := by
     rcases mul_eq_zero.1 e3 with h | h
     ·exfalso
      have : (4 : ℝ) * (s : ℝ) = 0 := Complex.ofReal_eq_zero.1 h
      exact hs (by linarith)
     ·exact h
    exact dotProduct_star_self_eq_zero.1 hq
   intro x y hxy
   have := key (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self])
   exact sub_eq_zero.1 this
 have hAN : ∀ s, star (A s) * A s = star (N s) * N s := by
  intro s
  simp only [A, N, star_add, star_smul, star_one, star_ofReal', add_mul, mul_add,
   smul_mul_assoc, mul_smul_comm, m1l, m1r, hVV]
  module
 have hmem : ∀ s, A s * (N s)⁻¹ ∈ UG n := by
  intro s
  rw [Matrix.mem_unitaryGroup_iff']
  calc
   star (A s * (N s)⁻¹) * (A s * (N s)⁻¹)
    = star (N s)⁻¹ * (star (A s) * A s) * (N s)⁻¹ := by simp only [star_mul, mas]
   _ = star (N s)⁻¹ * (star (N s) * N s) * (N s)⁻¹ := by rw [hAN]
   _ = star (N s * (N s)⁻¹) * (N s * (N s)⁻¹) := by simp only [star_mul, mas]
   _ = 1 := by rw [Matrix.mul_nonsing_inv _ (hN s), star_one, m1l]
 have hr1 : Continuous λ s : unitInterval => (((1 - (s : ℝ)) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)
 have hr2 : Continuous λ s : unitInterval => (((1 + (s : ℝ)) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_const.add continuous_subtype_val)
 have hAc : Continuous A := (hr1.smul continuous_const).add (hr2.smul continuous_const)
 have hNc : Continuous N := (hr2.smul continuous_const).add (hr1.smul continuous_const)
 have hcont : Continuous λ s => A s * (N s)⁻¹ := by
  refine continuous_iff_continuousAt.2 λ s => hAc.continuousAt.mul ?_
  refine (continuousAt_matrix_inv _ ?_).comp hNc.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (hN s).ne_zero
 refine ⟨{ toFun := λ s => ⟨A s * (N s)⁻¹, hmem s⟩, continuous_toFun := hcont.subtype_mk _, source' := ?_, target' := ?_ }⟩
 ·apply Subtype.ext
  show A 0 * (N 0)⁻¹ = 1
  have : A 0 = N 0 := by simp only [A, N, Set.Icc.coe_zero, sub_zero, add_zero]
  rw [this, Matrix.mul_nonsing_inv _ (hN 0)]
 ·apply Subtype.ext
  show A 1 * (N 1)⁻¹ = V
  have : A 1 = V * N 1 := by
   simp only [A, N, Set.Icc.coe_one, sub_self, Complex.ofReal_zero, zero_smul, zero_add,
    add_zero, Matrix.mul_smul, m1r]
  rw [this, mas, Matrix.mul_nonsing_inv _ (hN 1), m1r]
lemma exists_good (W : Mat n) :
  ∃ μ : ℂ, star μ * μ = 1 ∧ μ ≠ 1 ∧ (Matrix.scalar (Fin n) μ - W).det ≠ 0 := by
 have hfin : {μ : ℂ | W.charpoly.IsRoot μ}.Finite :=
  Polynomial.finite_setOfPred_isRoot W.charpoly_monic.ne_zero
 let t : ℕ → ℝ := λ k => (k : ℝ) + 1
 have ht : ∀ k, 0 < t k := λ k => by simp only [t]; positivity
 let f : ℕ → ℂ := λ k => ⟨(t k ^ 2 - 1) / (t k ^ 2 + 1), 2 * t k / (t k ^ 2 + 1)⟩
 have hden : ∀ k, t k ^ 2 + 1 ≠ 0 := λ k => by have := ht k; positivity
 have hinj : Function.Injective f := by
  intro a b hab
  have hre := congrArg Complex.re hab
  simp only [f] at hre
  have ha := hden a
  have hb := hden b
  rw [div_eq_div_iff ha hb] at hre
  have h2 : t a ^ 2 = t b ^ 2 := by nlinarith
  have h3 : t a = t b := by
   have := ht a; have := ht b
   nlinarith [sq_nonneg (t a - t b), sq_nonneg (t a + t b)]
  simp only [t] at h3
  exact_mod_cast (by linarith : (a : ℝ) = b)
 obtain ⟨μ, hμ1, hμ2⟩ := ((Set.infinite_range_of_injective hinj).diff hfin).nonempty
 obtain ⟨k, rfl⟩ := hμ1
 refine ⟨f k, ?_, ?_, ?_⟩
 ·have hs : star (f k) = (starRingEnd ℂ) (f k) := rfl
  rw [hs]
  apply Complex.ext
  ·simp only [f, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]
   have := hden k
   field_simp
   ring
  ·simp only [f, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]
   ring
 ·intro h
  have him := congrArg Complex.im h
  simp only [f, Complex.one_im] at him
  have := ht k
  have := hden k
  rw [div_eq_zero_iff] at him
  rcases him with h' | h'
  ·linarith
  ·exact hden k h'
 ·intro h
  apply hμ2
  show W.charpoly.IsRoot (f k)
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  exact h
lemma pathU (W : UG n) :
  Joined (1 : UG n) W := by
 obtain ⟨μ, hμ, hμ1, hdet⟩ := exists_good (W : Mat n)
 have hμ' : μ * star μ = 1 := by rw [mul_comm]; exact hμ
 have hμ0 : star μ ≠ 0 := by
  intro h; rw [h, zero_mul] at hμ; exact zero_ne_one hμ
 have hWW : star (W : Mat n) * W = 1 := Unitary.coe_star_mul_self W
 have hVm : (-star μ) • (W : Mat n) ∈ UG n := by
  rw [Matrix.mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm, hWW, star_neg, star_star]
  rw [neg_mul_neg, hμ', one_smul]
 have hZm : (-μ) • (1 : Mat n) ∈ UG n := by
  rw [Matrix.mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm, star_one, m1l,
   star_neg, neg_mul_neg, hμ, one_smul]
 have hV1 : IsUnit (1 + (-star μ) • (W : Mat n)) := by
  have : (1 : Mat n) + (-star μ) • (W : Mat n) =
    star μ • (Matrix.scalar (Fin n) μ - W) := by
   rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_sub, smul_smul, hμ, one_smul,
    neg_smul, sub_eq_add_neg]
  rw [this, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact ((IsUnit.mk0 _ hμ0).pow _).mul (IsUnit.mk0 _ hdet)
 have hZ1 : IsUnit (1 + (-μ) • (1 : Mat n)) := by
  have hne : (1 - μ) ≠ 0 := sub_ne_zero.2 (Ne.symm hμ1)
  have : (1 : Mat n) + (-μ) • (1 : Mat n) =
    (1 - μ) • (1 : Mat n) := by
   rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg]
  rw [this, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
  exact (IsUnit.mk0 _ hne).pow _
 have j1 := cayley hZm hZ1
 have j2 := cayley hVm hV1
 have j3 := j1.mul j2
 rw [mul_one] at j3
 convert j3 using 1
 apply Subtype.ext
 show (W : Mat n) = (-μ) • (1 : Mat n) *
  ((-star μ) • (W : Mat n))
 rw [smul_mul_smul_comm, m1l, neg_mul_neg, hμ', one_smul]
end PathU
section Homotopy
noncomputable def hF {G H : Type} [Group G] [Group H] (φ : G →* H) (γ : unitInterval → H)
  (p : unitInterval × MB G) : MB H :=
 Quotient.lift (s := mBS G)
  (λ e => (qmk (mBS H) (rAct (γ p.1) (mEM φ e)) : MB H))
  (λ a b hab => by
   obtain ⟨g, hg⟩ := hab
   rw [← hg, EMap_act, ← act_rAct, qB_act]) p.2
lemma hF_cont {G H : Type} [Group G] [Group H] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace H] [IsTopologicalGroup H] (φ : G →* H) {γ : unitInterval → H}
  (hγ : Continuous γ) : Continuous (hF φ γ) := by
 refine (IsOpenQuotientMap.id.prodMap qBoq).continuous_comp_iff.1 ?_
 show Continuous λ p : unitInterval × ME G =>
  (qmk (mBS H) (rAct (γ p.1) (mEM φ p.2)) : MB H)
 refine qBoq.continuous.comp (contE' _ (λ j p => mW j p.2)
  (λ j p => φ (xc j p.2) * γ p.1) (λ j p => ?_) (λ j => ?_) (λ j p hp => ?_) (λ j => ?_))
 ·simp only [wt_rAct, wt_EMap]
 ·exact (continuous_wt j).comp continuous_snd
 ·have hp' : 0 < mW j p.2 := hp
  rw [opt_rAct, opt_EMap, opt_eq_some hp']
  rfl
 ·have h1 : ContinuousOn (λ p : unitInterval × ME G => xc j p.2)
    {p | 0 < mW j p.2} :=
   (contOn_xc j).comp continuous_snd.continuousOn (λ p hp => hp)
  have hφ : Continuous (φ : G → H) := continuous_of_discreteTopology
  exact (hφ.comp_continuousOn h1).mul (hγ.comp continuous_fst).continuousOn
lemma part4 {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G] {n : ℕ}
  {ρ σ : Rep G n} (hiso : RepIso ρ σ) {M : IHF ρ} (B : ONB M)
  {M' : IHF σ} (B' : ONB M') :
  Homotopic (mBM (tU B)) (mBM (tU B')) := by
 obtain ⟨A, hA⟩ := hiso
 let C : Mat n :=
  ((B'.basis⁻¹ : GLn n) : Mat n) *
   (A : Mat n) * (B.basis : Mat n)
 have hCu : IsUnit C := ((Units.isUnit _).mul (Units.isUnit _)).mul (Units.isUnit _)
 have hC : ∀ g, C * (tU B g : Mat n) =
   (tU B' g : Mat n) * C := by
  intro g
  show ((B'.basis⁻¹ : GLn n) : Mat n) *
    (A : Mat n) * (B.basis : Mat n) *
    (((B.basis⁻¹ : GLn n) : Mat n) *
     (ρ g : Mat n) * (B.basis : Mat n)) =
   (((B'.basis⁻¹ : GLn n) : Mat n) *
     (σ g : Mat n) * (B'.basis : Mat n)) *
    (((B'.basis⁻¹ : GLn n) : Mat n) *
     (A : Mat n) * (B.basis : Mat n))
  simp only [mas, Units.mul_inv_cancel_left]
  rw [← mas (A : Mat n) (ρ g : Mat n), hA g,
   mas]
 obtain ⟨W, hW⟩ := polar (tU B) (tU B') C hCu hC
 have hψ : ∀ g, tU B' g = W * tU B g * W⁻¹ := by
  intro g
  rw [eq_mul_inv_iff_mul_eq]
  exact (Subtype.ext (hW g)).symm
 obtain ⟨γ⟩ := pathU (W⁻¹)
 refine ⟨hF (tU B) γ, hF_cont (tU B) γ.continuous, λ x => ?_, λ x => ?_⟩
 ·induction x using qind with
  | _ e =>
  show (qmk (mBS _) (rAct (γ 0) (mEM (tU B) e)) : MB _) =
   qmk (mBS _) (mEM (tU B) e)
  rw [γ.source, rAct_one]
 ·induction x using qind with
  | _ e =>
  show (qmk (mBS _) (rAct (γ 1) (mEM (tU B) e)) : MB _) =
   qmk (mBS _) (mEM (tU B') e)
  rw [γ.target, ← qB_act W]
  congr 1
  refine ext_E (λ i => by simp only [wt_act, wt_rAct, wt_EMap]) (λ i => ?_)
  rw [opt_act, opt_rAct, opt_EMap, opt_EMap]
  cases mO i e <;> simp [hψ, mul_assoc]
end Homotopy
section Pullback
variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G] {n : ℕ}
 {ρ : Rep G n} {M : IHF ρ}
abbrev PT (B : ONB M) := PullbackTotal (mBM (tU B)) (aP (uS n))
lemma continuous_EMap {K : Type} [Group K] [TopologicalSpace K] (φ : G →* K) :
  Continuous (mEM φ) :=
 contE' _ (λ j e => mW j e) (λ j e => φ (xc j e)) (λ j e => wt_EMap φ e j)
  continuous_wt (λ j e hp => by rw [opt_EMap, opt_eq_some hp]; rfl)
  (λ j => (continuous_of_discreteTopology (f := (φ : G → K))).comp_continuousOn (contOn_xc j))
noncomputable def Xi (B : ONB M) :
  Assoc ρ → PT B :=
 Quotient.lift (s := aS ρ)
  (λ p => ⟨((qmk (mBS G) p.1 : MB G),
   aMk (uS n) (mEM (tU B) p.1)
    (((B.basis⁻¹ : GLn n) : Mat n) *ᵥ p.2)),
   rfl⟩)
  (by
   rintro ⟨e, v⟩ ⟨e', v'⟩ ⟨g, h1, h2⟩
   dsimp only at h1 h2
   subst h1 h2
   apply Subtype.ext
   refine Prod.ext (qB_act g e).symm ?_
   refine qsd ⟨tU B g, (EMap_act _ g e).symm, ?_⟩
   show (((B.basis⁻¹ : GLn n) : Mat n) *
     (ρ g : Mat n) * (B.basis : Mat n)) *ᵥ
     (((B.basis⁻¹ : GLn n) : Mat n) *ᵥ v) =
    ((B.basis⁻¹ : GLn n) : Mat n) *ᵥ
     ((ρ g : Mat n) *ᵥ v)
   simp only [mvv, mas, Units.mul_inv, m1r])
lemma Xi_fst (B : ONB M) (x : Assoc ρ) : (Xi B x).1.1 = aP ρ x := by
 induction x using qind with
 | _ p => rfl
lemma Xi_cont (B : ONB M) : Continuous (Xi B) := by
 refine (qAoq ρ).continuous_comp_iff.1 ?_
 show Continuous λ p : ME G × (Fin n → ℂ) =>
  (⟨((qmk (mBS G) p.1 : MB G),
   aMk (uS n) (mEM (tU B) p.1)
    (((B.basis⁻¹ : GLn n) : Mat n) *ᵥ p.2)),
   rfl⟩ : PT B)
 refine Continuous.subtype_mk (Continuous.prodMk (qBoq.continuous.comp continuous_fst) ?_) _
 have hm : Continuous λ p : ME G × (Fin n → ℂ) =>
   ((B.basis⁻¹ : GLn n) : Mat n) *ᵥ p.2 :=
  continuous_const.matrix_mulVec continuous_snd
 exact (qAoq (uS n)).continuous.comp
  (((continuous_EMap (tU B)).comp continuous_fst).prodMk hm)
lemma Xi_inj (B : ONB M) : Function.Injective (Xi B) := by
 intro a1 a2 h
 induction a1 using qind with
 | _ p1 =>
 induction a2 using qind with
 | _ p2 =>
 obtain ⟨e1, v1⟩ := p1
 obtain ⟨e2, v2⟩ := p2
 have h1 : (qmk (mBS G) e1 : MB G) = qmk _ e2 :=
  congrArg (λ x => x.1.1) h
 have h2 : (qmk (aS (uS n)) (mEM (tU B) e1,
    ((B.basis⁻¹ : GLn n) : Mat n) *ᵥ v1) :
    Assoc (uS n)) =
   qmk (aS (uS n)) (mEM (tU B) e2,
    ((B.basis⁻¹ : GLn n) : Mat n) *ᵥ v2) :=
  congrArg (λ x => x.1.2) h
 obtain ⟨g, hg⟩ := Quotient.exact h1
 obtain ⟨k, hk1, hk2⟩ := Quotient.exact h2
 dsimp only at hk1 hk2
 subst hg
 rw [EMap_act] at hk1
 have hkg := act_free hk1
 subst hkg
 apply qsd
 refine ⟨g, rfl, ?_⟩
 show (ρ g : Mat n) *ᵥ v1 = v2
 have e3 : (B.basis : Mat n) *ᵥ
   ((((B.basis⁻¹ : GLn n) : Mat n) *
     (ρ g : Mat n) * (B.basis : Mat n)) *ᵥ
    (((B.basis⁻¹ : GLn n) : Mat n) *ᵥ v1)) =
   (B.basis : Mat n) *ᵥ
    (((B.basis⁻¹ : GLn n) : Mat n) *ᵥ v2) := by
  rw [← hk2]
  rfl
 simpa only [mvv, mas, Units.mul_inv, Units.mul_inv_cancel_left,
  m1v, m1r] using e3
noncomputable def Th (B : ONB M) (i : ℕ)
  (p : PT B) : Assoc ρ :=
 aMk ρ (sec i p.1.1) ((B.basis : Mat n) *ᵥ (tF (uS n) i p.1.2).2)
lemma Xi_Th (B : ONB M) (i : ℕ)
  (p : PT B)
  (hp : 0 < wB i p.1.1) : Xi B (Th B i p) = p := by
 rcases p with ⟨⟨b, a⟩, hab⟩
 induction b using qind with
 | _ e =>
 induction a using qind with
 | _ q =>
 obtain ⟨e', w⟩ := q
 have hp' : 0 < mW i e := hp
 have hab' : (qmk (mBS _) (mEM (tU B) e) :
   MB (UG n)) = qmk _ e' := hab
 obtain ⟨k, hk⟩ : ∃ k, mA k (mEM (tU B) (nrm i e)) = e' := by
  have : (qmk (mBS _) (mEM (tU B) (nrm i e)) :
    MB (UG n)) = qmk _ e' := by
   rw [nrm, EMap_act, qB_act]; exact hab'
  exact Quotient.exact this
 have hpn : 0 < mW i (nrm i e) := by rw [wt_nrm]; exact hp'
 have hpe : 0 < mW i (mEM (tU B) (nrm i e)) := by
  rw [wt_EMap]; exact hpn
 have hxk : xc i e' = k := by
  rw [← hk, xc_act hpe, xc_EMap _ hpn, xc_nrm hp', map_one, mul_one]
 have hpe' : 0 < mW i e' := by rw [← hk, wt_act]; exact hpe
 apply Subtype.ext
 refine Prod.ext ?_ ?_
 ·exact qB_sec i _
 ·show aMk (uS n) (mEM (tU B) (sec i (qmk _ e)))
    (((B.basis⁻¹ : GLn n) : Mat n) *ᵥ
     ((B.basis : Mat n) *ᵥ fc (uS n) i (e', w))) =
   qmk _ (e', w)
  rw [sec_mk hp', fc_some (uS n) hpe', hxk]
  simp only [mvv, ← mas, Units.inv_mul, m1l]
  rw [← hk]
  refine qsd ⟨k, rfl, ?_⟩
  show ((uS n k : GLn n) : Mat n) *ᵥ
    (((uS n k⁻¹ : GLn n) : Mat n) *ᵥ w) = w
  rw [mvv, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
   m1v]
lemma Th_contAt (B : ONB M) (i : ℕ)
  (p : PT B)
  (hp : 0 < wB i p.1.1) : ContinuousAt (Th B i) p := by
 obtain ⟨⟨b, a⟩, hab⟩ := p
 induction b using qind with
 | _ e =>
 have hp' : 0 < mW i e := hp
 have hsrc : a ∈ aP (uS n) ⁻¹' {b | 0 < wB i b} := by
  show 0 < wB i (aP (uS n) a)
  rw [← hab, wB_BMap]
  exact hp
 have h1 : ContinuousAt (λ p : PT B => sec i p.1.1) ⟨(qmk _ e, a), hab⟩ :=
  ContinuousAt.comp (g := sec i) (f := λ p : PT B => p.1.1) (sec_contAt hp')
   (continuous_fst.comp continuous_subtype_val).continuousAt
 have h2 : ContinuousAt (λ p : PT B => (tF (uS n) i p.1.2).2) ⟨(qmk _ e, a), hab⟩ := by
  have h3 : ContinuousAt (tF (uS n) i) a :=
   (tF_contOn (uS n) (hstd n) i).continuousAt
    (((isOpen_base i).preimage (continuous_proj _)).mem_nhds hsrc)
  exact continuous_snd.continuousAt.comp (ContinuousAt.comp (g := tF (uS n) i)
   (f := λ p : PT B => p.1.2) h3 (continuous_snd.comp continuous_subtype_val).continuousAt)
 have hm : Continuous λ x : Fin n → ℂ => (B.basis : Mat n) *ᵥ x :=
  continuous_const.matrix_mulVec continuous_id
 exact (qAoq ρ).continuous.continuousAt.comp (h1.prodMk (hm.continuousAt.comp h2))
lemma part5 (B : ONB M) :
  ∃ Θ : PT B ≃ₜ Assoc ρ,
   (∀ p, aP ρ (Θ p) = p.1.1) ∧
   ∀ (e : ME G) (e' : ME (UG n))
    (h : mBM (tU B) (qmk (mBS G) e) =
     qmk (mBS _) e'),
    ∃ L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ), ∀ v : Fin n → ℂ,
     Θ ⟨(qmk (mBS G) e, aMk (uS n) e' v), h⟩ =
      aMk ρ e (L v) := by
 have hsurj : Function.Surjective (Xi B) := by
  intro p
  obtain ⟨i, hi⟩ := exists_posB p.1.1
  exact ⟨Th B i p, Xi_Th B i p hi⟩
 let eqv := Equiv.ofBijective (Xi B) ⟨Xi_inj B, hsurj⟩
 have hsymm : ∀ (i : ℕ) (p : PT B),
   0 < wB i p.1.1 → eqv.symm p = Th B i p := by
  intro i p hp
  rw [Equiv.symm_apply_eq]
  exact (Xi_Th B i p hp).symm
 have hcont : Continuous eqv.symm := by
  refine continuous_iff_continuousAt.2 λ p => ?_
  obtain ⟨i, hi⟩ := exists_posB p.1.1
  refine (Th_contAt B i p hi).congr ?_
  have hO : IsOpen {q : PT B |
    0 < wB i q.1.1} :=
   (isOpen_base i).preimage (continuous_fst.comp continuous_subtype_val)
  filter_upwards [hO.mem_nhds hi] with q hq
  exact (hsymm i q hq).symm
 refine ⟨{ toEquiv := eqv.symm, continuous_toFun := hcont, continuous_invFun := Xi_cont B },
  λ p => ?_, λ e e' h => ?_⟩
 ·show aP ρ (eqv.symm p) = p.1.1
  rw [← Xi_fst B]
  exact congrArg (λ q => q.1.1) (eqv.apply_symm_apply p)
 ·obtain ⟨k, hk⟩ : ∃ k, mA k (mEM (tU B) e) = e' :=
   Quotient.exact (h : (qmk (mBS _) (mEM (tU B) e) :
    MB (UG n)) = qmk _ e')
  refine ⟨Matrix.mulVecLin ((B.basis : Mat n) *
   ((k⁻¹ : UG n) : Mat n)), λ v => ?_⟩
  show eqv.symm _ = _
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  refine Prod.ext rfl ?_
  show aMk (uS n) e' v = aMk (uS n) (mEM (tU B) e)
   (((B.basis⁻¹ : GLn n) : Mat n) *ᵥ
    (Matrix.mulVecLin ((B.basis : Mat n) *
     ((k⁻¹ : UG n) : Mat n)) v))
  rw [Matrix.mulVecLin_apply, mvv, ← mas, Units.inv_mul,
   m1l]
  subst hk
  refine Eq.symm (qsd ⟨k, rfl, ?_⟩)
  show (k : Mat n) *ᵥ (((k⁻¹ : UG n) :
   Mat n) *ᵥ v) = v
  have hk1 : (k : Mat n) * ((k⁻¹ : UG n) : Mat n) = 1 := by
   show ((k * k⁻¹ : UG n) : Mat n) = 1
   rw [mul_inv_cancel]
   rfl
  rw [mvv, hk1, m1v]
end Pullback

end P206638

open P206638 in
theorem OMA.solution : type_of% @OMA.S_mo_206638.main := by
  intro G _ _ _ _
  exact ⟨fun n ρ => bundle ρ continuous_of_discreteTopology, fun n => bundle_std n,
    fun n ρ => part3 ρ, fun n ρ σ h M B M' B' => part4 h B B', fun n ρ M B => part5 B⟩
