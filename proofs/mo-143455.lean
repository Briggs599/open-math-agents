import OMAStatements.S_mo_143455
import Mathlib

namespace OMA.mo_143455_proof

open OMA.S_mo_143455

/-! ### Unfolding the projective levels -/

theorem sig_zero {X : Type} [MeasurableSpace X] (p : X → Prop) :
    SigmaLevel 0 p ↔ MeasurableSet {x | p x} := by
  first
  | exact Iff.rfl
  | simp only [SigmaLevel]
  | rw [SigmaLevel]

theorem sig_succ (k : ℕ) {X : Type} [MeasurableSpace X] (p : X → Prop) :
    SigmaLevel (k + 1) p ↔
      ∃ q : X × Baire → Prop, SigmaLevel k q ∧ ∀ x, p x ↔ ∃ y, ¬ q (x, y) := by
  first
  | exact Iff.rfl
  | simp only [SigmaLevel]
  | rw [SigmaLevel]

theorem sig_congr {k : ℕ} {X : Type} [MeasurableSpace X] {p q : X → Prop}
    (h : ∀ x, p x ↔ q x) (hp : SigmaLevel k p) : SigmaLevel k q := by
  have e : p = q := funext fun x => propext (h x)
  subst e
  exact hp

/-! ### Splitting a point of the Baire space into two -/

/-- Even coordinates. -/
def bpl (y : Baire) : Baire := fun i => y (2 * i)

/-- Odd coordinates. -/
def bpr (y : Baire) : Baire := fun i => y (2 * i + 1)

/-- Interleaving of two points. -/
def bjoin (a b : Baire) : Baire := fun j => if j % 2 = 0 then a (j / 2) else b (j / 2)

theorem bpl_bjoin (a b : Baire) : bpl (bjoin a b) = a := by
  funext i
  show (if 2 * i % 2 = 0 then a (2 * i / 2) else b (2 * i / 2)) = a i
  rw [if_pos (show 2 * i % 2 = 0 by omega), show 2 * i / 2 = i by omega]

theorem bpr_bjoin (a b : Baire) : bpr (bjoin a b) = b := by
  funext i
  show (if (2 * i + 1) % 2 = 0 then a ((2 * i + 1) / 2) else b ((2 * i + 1) / 2)) = b i
  rw [if_neg (show ¬ ((2 * i + 1) % 2 = 0) by omega), show (2 * i + 1) / 2 = i by omega]

theorem meas_bpl : Measurable bpl :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (2 * i))

theorem meas_bpr : Measurable bpr :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (2 * i + 1))

/-! ### Closure properties of the levels -/

theorem sig_comp (k : ℕ) : ∀ {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {p : X → Prop} {g : Z → X}, SigmaLevel k p → Measurable g →
    SigmaLevel k (fun z => p (g z)) := by
  induction k with
  | zero =>
    intro X Z _ _ p g hp hg
    rw [sig_zero] at hp ⊢
    exact hg hp
  | succ k ih =>
    intro X Z _ _ p g hp hg
    rw [sig_succ] at hp ⊢
    obtain ⟨q, hq, hpq⟩ := hp
    refine ⟨fun zy => q (g zy.1, zy.2), ?_, fun z => hpq (g z)⟩
    exact ih (p := q) (g := fun zy : Z × Baire => (g zy.1, zy.2)) hq
      ((hg.comp measurable_fst).prodMk measurable_snd)

theorem pi_comp {k : ℕ} {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {p : X → Prop} {g : Z → X} (hp : PiLevel k p) (hg : Measurable g) :
    PiLevel k (fun z => p (g z)) :=
  sig_comp k (p := fun x => ¬ p x) (g := g) hp hg

theorem sig_of_meas (k : ℕ) : ∀ {X : Type} [MeasurableSpace X] {p : X → Prop},
    MeasurableSet {x | p x} → SigmaLevel k p := by
  induction k with
  | zero =>
    intro X _ p hp
    rw [sig_zero]
    exact hp
  | succ k ih =>
    intro X _ p hp
    rw [sig_succ]
    refine ⟨fun xy => ¬ p xy.1, ih (p := fun xy : X × Baire => ¬ p xy.1) ?_, fun x => ?_⟩
    · exact (measurable_fst hp).compl
    · constructor
      · intro h
        exact ⟨fun _ => 0, Classical.not_not.mpr h⟩
      · rintro ⟨_, h⟩
        exact Classical.not_not.mp h

theorem pi_of_meas (k : ℕ) {X : Type} [MeasurableSpace X] {p : X → Prop}
    (hp : MeasurableSet {x | p x}) : PiLevel k p :=
  sig_of_meas k (p := fun x => ¬ p x) hp.compl

theorem sig_succ_of_pi {k : ℕ} {X : Type} [MeasurableSpace X] {p : X → Prop}
    (hp : PiLevel k p) : SigmaLevel (k + 1) p := by
  rw [sig_succ]
  refine ⟨fun xy => ¬ p xy.1, ?_, fun x => ?_⟩
  · exact sig_comp k (p := fun x => ¬ p x) (g := Prod.fst) hp measurable_fst
  · constructor
    · intro h
      exact ⟨fun _ => 0, Classical.not_not.mpr h⟩
    · rintro ⟨_, h⟩
      exact Classical.not_not.mp h

theorem sig_mono (k : ℕ) : ∀ {X : Type} [MeasurableSpace X] {p : X → Prop},
    SigmaLevel k p → SigmaLevel (k + 1) p := by
  induction k with
  | zero =>
    intro X _ p hp
    rw [sig_zero] at hp
    exact sig_of_meas 1 hp
  | succ k ih =>
    intro X _ p hp
    rw [sig_succ] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    rw [sig_succ]
    exact ⟨q, ih hq, hpq⟩

theorem pi_not_of_sig {k : ℕ} {X : Type} [MeasurableSpace X] {p : X → Prop}
    (hp : SigmaLevel k p) : PiLevel k (fun x => ¬ p x) :=
  sig_congr (p := p) (q := fun x => ¬ ¬ p x) (fun _ => Classical.not_not.symm) hp

theorem sig_and_or (k : ℕ) : ∀ {X : Type} [MeasurableSpace X] {p q : X → Prop},
    SigmaLevel k p → SigmaLevel k q →
    SigmaLevel k (fun x => p x ∧ q x) ∧ SigmaLevel k (fun x => p x ∨ q x) := by
  induction k with
  | zero =>
    intro X _ p q hp hq
    rw [sig_zero] at hp hq
    rw [sig_zero, sig_zero]
    exact ⟨hp.inter hq, hp.union hq⟩
  | succ k ih =>
    intro X _ p q hp hq
    rw [sig_succ] at hp hq
    obtain ⟨a, ha, hpa⟩ := hp
    obtain ⟨b, hb, hqb⟩ := hq
    constructor
    · rw [sig_succ]
      refine ⟨fun xy => a (xy.1, bpl xy.2) ∨ b (xy.1, bpr xy.2), ?_, fun x => ?_⟩
      · have h1 : SigmaLevel k (fun xy : X × Baire => a (xy.1, bpl xy.2)) :=
          sig_comp k (p := a) (g := fun xy : X × Baire => (xy.1, bpl xy.2)) ha
            (measurable_fst.prodMk (meas_bpl.comp measurable_snd))
        have h2 : SigmaLevel k (fun xy : X × Baire => b (xy.1, bpr xy.2)) :=
          sig_comp k (p := b) (g := fun xy : X × Baire => (xy.1, bpr xy.2)) hb
            (measurable_fst.prodMk (meas_bpr.comp measurable_snd))
        exact (ih h1 h2).2
      · show (p x ∧ q x) ↔ ∃ y, ¬ (a (x, bpl y) ∨ b (x, bpr y))
        rw [hpa x, hqb x]
        constructor
        · rintro ⟨⟨y1, h1⟩, ⟨y2, h2⟩⟩
          refine ⟨bjoin y1 y2, ?_⟩
          rw [bpl_bjoin, bpr_bjoin]
          exact fun h => h.elim h1 h2
        · rintro ⟨y, hy⟩
          exact ⟨⟨bpl y, fun h => hy (Or.inl h)⟩, ⟨bpr y, fun h => hy (Or.inr h)⟩⟩
    · rw [sig_succ]
      refine ⟨fun xy => a xy ∧ b xy, (ih ha hb).1, fun x => ?_⟩
      show (p x ∨ q x) ↔ ∃ y, ¬ (a (x, y) ∧ b (x, y))
      rw [hpa x, hqb x]
      constructor
      · rintro (⟨y, h⟩ | ⟨y, h⟩)
        · exact ⟨y, fun h' => h h'.1⟩
        · exact ⟨y, fun h' => h h'.2⟩
      · rintro ⟨y, hy⟩
        by_cases h : a (x, y)
        · exact Or.inr ⟨y, fun h' => hy ⟨h, h'⟩⟩
        · exact Or.inl ⟨y, h⟩

theorem sig_and {k : ℕ} {X : Type} [MeasurableSpace X] {p q : X → Prop}
    (hp : SigmaLevel k p) (hq : SigmaLevel k q) : SigmaLevel k (fun x => p x ∧ q x) :=
  (sig_and_or k hp hq).1

theorem sig_or {k : ℕ} {X : Type} [MeasurableSpace X] {p q : X → Prop}
    (hp : SigmaLevel k p) (hq : SigmaLevel k q) : SigmaLevel k (fun x => p x ∨ q x) :=
  (sig_and_or k hp hq).2

theorem pi_and {k : ℕ} {X : Type} [MeasurableSpace X] {p q : X → Prop}
    (hp : PiLevel k p) (hq : PiLevel k q) : PiLevel k (fun x => p x ∧ q x) :=
  sig_congr (p := fun x => ¬ p x ∨ ¬ q x) (q := fun x => ¬ (p x ∧ q x))
    (fun _ => not_and_or.symm)
    (sig_or (p := fun x => ¬ p x) (q := fun x => ¬ q x) hp hq)

theorem pi_or {k : ℕ} {X : Type} [MeasurableSpace X] {p q : X → Prop}
    (hp : PiLevel k p) (hq : PiLevel k q) : PiLevel k (fun x => p x ∨ q x) :=
  sig_congr (p := fun x => ¬ p x ∧ ¬ q x) (q := fun x => ¬ (p x ∨ q x))
    (fun _ => not_or.symm)
    (sig_and (p := fun x => ¬ p x) (q := fun x => ¬ q x) hp hq)

theorem sig_exists (k : ℕ) {X : Type} [MeasurableSpace X] {p : X × Baire → Prop}
    (hp : SigmaLevel (k + 1) p) : SigmaLevel (k + 1) (fun x => ∃ y, p (x, y)) := by
  rw [sig_succ] at hp ⊢
  obtain ⟨q, hq, hpq⟩ := hp
  refine ⟨fun xw => q ((xw.1, bpl xw.2), bpr xw.2), ?_, fun x => ?_⟩
  · exact sig_comp k (p := q)
      (g := fun xw : X × Baire => ((xw.1, bpl xw.2), bpr xw.2)) hq
      ((measurable_fst.prodMk (meas_bpl.comp measurable_snd)).prodMk
        (meas_bpr.comp measurable_snd))
  · show (∃ y, p (x, y)) ↔ ∃ w, ¬ q ((x, bpl w), bpr w)
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, hz⟩ := (hpq (x, y)).1 hy
      refine ⟨bjoin y z, ?_⟩
      rw [bpl_bjoin, bpr_bjoin]
      exact hz
    · rintro ⟨w, hw⟩
      exact ⟨bpl w, (hpq (x, bpl w)).2 ⟨bpr w, hw⟩⟩

theorem pi_forall (k : ℕ) {X : Type} [MeasurableSpace X] {p : X × Baire → Prop}
    (hp : PiLevel (k + 1) p) : PiLevel (k + 1) (fun x => ∀ y, p (x, y)) :=
  sig_congr (p := fun x => ∃ y, ¬ p (x, y)) (q := fun x => ¬ ∀ y, p (x, y))
    (fun _ => Classical.not_forall.symm) (sig_exists k (p := fun z => ¬ p z) hp)

theorem sig_exists_forall (n : ℕ) {X : Type} [MeasurableSpace X]
    {P : (X × Baire) × Baire → Prop} (hP : PiLevel (n + 1) P) :
    SigmaLevel (n + 1 + 1) (fun x => ∃ s, ∀ m, P ((x, s), m)) := by
  rw [sig_succ]
  refine ⟨fun xs => ¬ ∀ m, P (xs, m), pi_forall n hP, fun x => ?_⟩
  exact ⟨fun ⟨s, h⟩ => ⟨s, Classical.not_not.mpr h⟩,
    fun ⟨s, h⟩ => ⟨s, Classical.not_not.mp h⟩⟩

/-! ### Measurability of the graph of a continuous map -/

theorem meas_graph (f : C(Baire, Baire)) :
    MeasurableSet {yx : Baire × Baire | f yx.2 = yx.1} := by
  have hf : Measurable (fun yx : Baire × Baire => f yx.2) :=
    f.continuous.measurable.comp measurable_snd
  have e : {yx : Baire × Baire | f yx.2 = yx.1} =
      ⋂ i : ℕ, ⋃ m : ℕ, ((fun yx : Baire × Baire => f yx.2 i) ⁻¹' {m} ∩
        (fun yx : Baire × Baire => yx.1 i) ⁻¹' {m}) := by
    ext yx
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h i
      exact ⟨yx.1 i, by rw [h], rfl⟩
    · intro h
      funext i
      obtain ⟨m, h1, h2⟩ := h i
      rw [h1, h2]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun m => ?_
  exact (((measurable_pi_apply i).comp hf) (MeasurableSet.singleton m)).inter
    (((measurable_pi_apply i).comp measurable_fst) (MeasurableSet.singleton m))

/-! ### Codes for `Δ` sets: a norm cut and a continuous reduction -/

section Codes

variable {k : ℕ} (N : CompleteNorm (k + 1)) (C : ContinuousCodes)

/-- The set coded by `p`, read through the `Π` description of the norm. -/
def codeP (p x : Baire) : Prop := N.belowPi (C.eval (bpr p, x), bpl p)

/-- The set coded by `p`, read through the `Σ` description of the norm. -/
def codeS (p x : Baire) : Prop := N.belowSigma (C.eval (bpr p, x), bpl p)

theorem codeS_iff (p : Baire) (hv : N.U (bpl p)) (x : Baire) :
    codeS N C p x ↔ codeP N C p x := by
  unfold codeS codeP
  rw [N.pi_spec _ hv, N.sigma_spec _ hv]

theorem codeP_pi {Z : Type} [MeasurableSpace Z] {φ ψ : Z → Baire}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    PiLevel (k + 1) (fun z => codeP N C (φ z) (ψ z)) :=
  sig_comp (k + 1) (p := fun y : Baire × Baire => ¬ N.belowPi y)
    (g := fun z => (C.eval (bpr (φ z), ψ z), bpl (φ z))) N.pi_class
    ((C.measurable_eval.comp ((meas_bpr.comp hφ).prodMk hψ)).prodMk (meas_bpl.comp hφ))

theorem codeS_sig {Z : Type} [MeasurableSpace Z] {φ ψ : Z → Baire}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    SigmaLevel (k + 1) (fun z => codeS N C (φ z) (ψ z)) :=
  sig_comp (k + 1) (p := N.belowSigma)
    (g := fun z => (C.eval (bpr (φ z), ψ z), bpl (φ z))) N.sigma_class
    ((C.measurable_eval.comp ((meas_bpr.comp hφ).prodMk hψ)).prodMk (meas_bpl.comp hφ))

theorem delta_code (p : Baire) (hv : N.U (bpl p)) : DeltaLevel (k + 1) (codeP N C p) := by
  have hs : SigmaLevel (k + 1) (fun x => codeS N C p x) :=
    codeS_sig N C (φ := fun _ : Baire => p) (ψ := fun x : Baire => x)
      measurable_const measurable_id
  have hp : PiLevel (k + 1) (fun x => codeP N C p x) :=
    codeP_pi N C (φ := fun _ : Baire => p) (ψ := fun x : Baire => x)
      measurable_const measurable_id
  exact ⟨sig_congr (fun x => codeS_iff N C p hv x) hs, hp⟩

theorem delta_not {A : Baire → Prop} (h : DeltaLevel (k + 1) A) :
    DeltaLevel (k + 1) (fun x => ¬ A x) :=
  ⟨h.2, sig_congr (p := A) (q := fun x => ¬ ¬ A x) (fun _ => Classical.not_not.symm) h.1⟩

/-- Every `Δ` set has a valid code (completeness plus boundedness). -/
theorem coding (A : Baire → Prop) (hA : DeltaLevel (k + 1) A) :
    ∃ p, N.U (bpl p) ∧ ∀ x, codeP N C p x ↔ A x := by
  obtain ⟨hAs, hAp⟩ := hA
  obtain ⟨f, hf⟩ := N.complete A hAp
  have h1 : SigmaLevel (k + 1) (fun yx : Baire × Baire => A yx.2 ∧ f yx.2 = yx.1) :=
    sig_and (sig_comp (k + 1) (p := A) (g := Prod.snd) hAs measurable_snd)
      (sig_of_meas (k + 1) (p := fun yx : Baire × Baire => f yx.2 = yx.1) (meas_graph f))
  have hS : SigmaLevel (k + 1) (fun y : Baire => ∃ x, A x ∧ f x = y) :=
    sig_exists k h1
  have hsub : ∀ y, (∃ x, A x ∧ f x = y) → N.U y := by
    rintro y ⟨x, hx, rfl⟩
    exact (hf x).1 hx
  obtain ⟨t, ht, hbd⟩ := N.bounded (fun y : Baire => ∃ x, A x ∧ f x = y) hS hsub
  obtain ⟨c, hc⟩ := C.codes f
  refine ⟨bjoin t c, by rw [bpl_bjoin]; exact ht, fun x => ?_⟩
  unfold codeP
  rw [bpl_bjoin, bpr_bjoin, hc x, N.pi_spec t ht (f x)]
  constructor
  · rintro ⟨hU, _⟩
    exact (hf x).2 hU
  · intro hx
    exact ⟨(hf x).1 hx, hbd (f x) ⟨x, hx, rfl⟩⟩

theorem exists_invalid : ∃ p : Baire, ¬ N.U (bpl p) := by
  have hA : PiLevel (k + 1) (fun _ : Baire => False) :=
    sig_of_meas (k + 1) (p := fun _ : Baire => ¬ False) (by simp)
  obtain ⟨f, hf⟩ := N.complete (fun _ : Baire => False) hA
  refine ⟨bjoin (f (fun _ => 0)) (fun _ => 0), ?_⟩
  rw [bpl_bjoin]
  exact fun h => (hf (fun _ => 0)).2 h

end Codes

/-! ### The ranking of codes -/

section Rank

variable {k : ℕ} {α : Ordinal.{0}} (N : CompleteNorm (k + 1)) (C : ContinuousCodes)
  (G : WadgeGames (k + 1)) (W : WadgeRanking (k + 1) α)

/-- Valid codes get the Wadge rank of the coded set, invalid codes the top value `α`. -/
noncomputable def rkF (p : Baire) : Set.Iio (Order.succ α) := by
  classical
  exact if h : N.U (bpl p) then
      ⟨(W.rank ⟨codeP N C p, delta_code N C p h⟩).1, Set.mem_Iio.mpr
        (lt_trans (Set.mem_Iio.mp (W.rank ⟨codeP N C p, delta_code N C p h⟩).2)
          (Order.lt_succ α))⟩
    else ⟨α, Set.mem_Iio.mpr (Order.lt_succ α)⟩

theorem rkF_valid (p : Baire) (h : N.U (bpl p)) :
    (rkF N C W p).1 = (W.rank ⟨codeP N C p, delta_code N C p h⟩).1 := by
  first
  | (unfold rkF; rw [dif_pos h])
  | simp only [rkF, dif_pos h]

theorem rkF_invalid (p : Baire) (h : ¬ N.U (bpl p)) : (rkF N C W p).1 = α := by
  first
  | (unfold rkF; rw [dif_neg h])
  | simp only [rkF, dif_neg h]

theorem rkF_surj : Function.Surjective (rkF N C W) := by
  rintro ⟨β, hβ⟩
  have hβ' : β ≤ α := Order.lt_succ_iff.mp (Set.mem_Iio.mp hβ)
  rcases hβ'.lt_or_eq with hlt | heq
  · obtain ⟨A, hA⟩ := W.onto ⟨β, Set.mem_Iio.mpr hlt⟩
    obtain ⟨p, hv, hp⟩ := coding N C A.1 A.2
    refine ⟨p, Subtype.ext ?_⟩
    rw [rkF_valid N C W p hv]
    have e : (⟨codeP N C p, delta_code N C p hv⟩ :
        {A : Baire → Prop // DeltaLevel (k + 1) A}) = A :=
      Subtype.ext (funext fun x => propext (hp x))
    rw [e, hA]
  · obtain ⟨p, hp⟩ := exists_invalid N
    refine ⟨p, Subtype.ext ?_⟩
    rw [rkF_invalid N C W p hp]
    exact heq.symm

theorem rkF_le_iff (p1 p2 : Baire) : rkF N C W p1 ≤ rkF N C W p2 ↔
    (¬ N.U (bpl p2) ∨ (N.U (bpl p1) ∧ N.U (bpl p2) ∧
      (WadgeLE (codeP N C p1) (codeP N C p2) ∨
        WadgeLE (codeP N C p1) (fun x => ¬ codeP N C p2 x)))) := by
  show (rkF N C W p1).1 ≤ (rkF N C W p2).1 ↔ _
  by_cases h2 : N.U (bpl p2)
  · by_cases h1 : N.U (bpl p1)
    · rw [rkF_valid N C W p1 h1, rkF_valid N C W p2 h2]
      refine (W.compare ⟨codeP N C p1, delta_code N C p1 h1⟩
        ⟨codeP N C p2, delta_code N C p2 h2⟩).trans ⟨?_, ?_⟩
      · intro h
        exact Or.inr ⟨h1, h2, h⟩
      · rintro (h | ⟨-, -, h⟩)
        · exact absurd h2 h
        · exact h
    · rw [rkF_invalid N C W p1 h1, rkF_valid N C W p2 h2]
      have hlt : (W.rank ⟨codeP N C p2, delta_code N C p2 h2⟩).1 < α :=
        Set.mem_Iio.mp (W.rank ⟨codeP N C p2, delta_code N C p2 h2⟩).2
      constructor
      · intro h
        exact absurd hlt (not_lt.mpr h)
      · rintro (h | ⟨h, -, -⟩)
        · exact absurd h2 h
        · exact absurd h h1
  · rw [rkF_invalid N C W p2 h2]
    have hle : (rkF N C W p1).1 < Order.succ α := Set.mem_Iio.mp (rkF N C W p1).2
    exact iff_of_true (Order.lt_succ_iff.mp hle) (Or.inl h2)

/-! ### The games, in `Π` and `Σ` form -/

/-- Player II's win for `codeP p1 ≤ codeP p2`, written with the `Π` reading. -/
def winLP (p1 p2 s m : Baire) : Prop :=
  G.second.legal (s, m) ∧
    ((codeP N C p1 (G.second.left (s, m)) ∧ codeP N C p2 (G.second.right (s, m))) ∨
      (¬ codeS N C p1 (G.second.left (s, m)) ∧ ¬ codeS N C p2 (G.second.right (s, m))))

/-- Player I's win in the same game, written with the `Σ` reading. -/
def winLS (p1 p2 s m : Baire) : Prop :=
  G.first.legal (s, m) ∧
    ((codeS N C p1 (G.first.left (s, m)) ∧ codeS N C p2 (G.first.right (s, m))) ∨
      (¬ codeP N C p1 (G.first.left (s, m)) ∧ ¬ codeP N C p2 (G.first.right (s, m))))

/-- Player II's win for `codeP p1 ≤ ¬ codeP p2`, `Π` reading. -/
def winMP (p1 p2 s m : Baire) : Prop :=
  G.second.legal (s, m) ∧
    ((codeP N C p1 (G.second.left (s, m)) ∧ ¬ codeS N C p2 (G.second.right (s, m))) ∨
      (¬ codeS N C p1 (G.second.left (s, m)) ∧ codeP N C p2 (G.second.right (s, m))))

/-- Player I's win for `codeP p1 ≤ ¬ codeP p2`, `Σ` reading. -/
def winMS (p1 p2 s m : Baire) : Prop :=
  G.first.legal (s, m) ∧
    ((codeS N C p1 (G.first.left (s, m)) ∧ ¬ codeP N C p2 (G.first.right (s, m))) ∨
      (¬ codeP N C p1 (G.first.left (s, m)) ∧ codeS N C p2 (G.first.right (s, m))))

theorem winLP_iff (p1 p2 : Baire) (h1 : N.U (bpl p1)) (h2 : N.U (bpl p2)) (s m : Baire) :
    G.second.win (codeP N C p1) (codeP N C p2) (s, m) ↔ winLP N C G p1 p2 s m := by
  simp only [Plays.win, winLP]
  rw [codeS_iff N C p1 h1, codeS_iff N C p2 h2]
  tauto

theorem winLS_iff (p1 p2 : Baire) (h1 : N.U (bpl p1)) (h2 : N.U (bpl p2)) (s m : Baire) :
    G.first.win (codeP N C p1) (codeP N C p2) (s, m) ↔ winLS N C G p1 p2 s m := by
  simp only [Plays.win, winLS]
  rw [codeS_iff N C p1 h1, codeS_iff N C p2 h2]
  tauto

theorem winMP_iff (p1 p2 : Baire) (h1 : N.U (bpl p1)) (h2 : N.U (bpl p2)) (s m : Baire) :
    G.second.win (codeP N C p1) (fun x => ¬ codeP N C p2 x) (s, m) ↔
      winMP N C G p1 p2 s m := by
  simp only [Plays.win, winMP]
  rw [codeS_iff N C p1 h1, codeS_iff N C p2 h2]
  tauto

theorem winMS_iff (p1 p2 : Baire) (h1 : N.U (bpl p1)) (h2 : N.U (bpl p2)) (s m : Baire) :
    G.first.win (codeP N C p1) (fun x => ¬ codeP N C p2 x) (s, m) ↔
      winMS N C G p1 p2 s m := by
  simp only [Plays.win, winMS]
  rw [codeS_iff N C p1 h1, codeS_iff N C p2 h2]
  tauto

theorem L_iff (p1 p2 : Baire) (h1 : N.U (bpl p1)) (h2 : N.U (bpl p2)) :
    WadgeLE (codeP N C p1) (codeP N C p2) ↔ ∃ s, ∀ m, winLP N C G p1 p2 s m := by
  rw [G.second_spec _ _ (delta_code N C p1 h1) (delta_code N C p2 h2)]
  exact exists_congr fun s => forall_congr' fun m => winLP_iff N C G p1 p2 h1 h2 s m

theorem notL_iff (p1 p2 : Baire) (h1 : N.U (bpl p1)) (h2 : N.U (bpl p2)) :
    ¬ WadgeLE (codeP N C p1) (codeP N C p2) ↔ ∃ s, ∀ m, ¬ winLS N C G p1 p2 s m := by
  rw [G.first_spec _ _ (delta_code N C p1 h1) (delta_code N C p2 h2)]
  exact exists_congr fun s => forall_congr' fun m =>
    not_congr (winLS_iff N C G p1 p2 h1 h2 s m)

theorem M_iff (p1 p2 : Baire) (h1 : N.U (bpl p1)) (h2 : N.U (bpl p2)) :
    WadgeLE (codeP N C p1) (fun x => ¬ codeP N C p2 x) ↔
      ∃ s, ∀ m, winMP N C G p1 p2 s m := by
  rw [G.second_spec _ _ (delta_code N C p1 h1) (delta_not (delta_code N C p2 h2))]
  exact exists_congr fun s => forall_congr' fun m => winMP_iff N C G p1 p2 h1 h2 s m

theorem notM_iff (p1 p2 : Baire) (h1 : N.U (bpl p1)) (h2 : N.U (bpl p2)) :
    ¬ WadgeLE (codeP N C p1) (fun x => ¬ codeP N C p2 x) ↔
      ∃ s, ∀ m, ¬ winMS N C G p1 p2 s m := by
  rw [G.first_spec _ _ (delta_code N C p1 h1) (delta_not (delta_code N C p2 h2))]
  exact exists_congr fun s => forall_congr' fun m =>
    not_congr (winMS_iff N C G p1 p2 h1 h2 s m)

theorem rkF_le_iff' (p1 p2 : Baire) : rkF N C W p1 ≤ rkF N C W p2 ↔
    (¬ N.U (bpl p2) ∨ (N.U (bpl p1) ∧ N.U (bpl p2) ∧
      ((∃ s, ∀ m, winLP N C G p1 p2 s m) ∨ (∃ s, ∀ m, winMP N C G p1 p2 s m)))) := by
  rw [rkF_le_iff N C W p1 p2]
  by_cases h2 : N.U (bpl p2)
  · by_cases h1 : N.U (bpl p1)
    · rw [L_iff N C G p1 p2 h1 h2, M_iff N C G p1 p2 h1 h2]
    · exact iff_of_false (fun h => h.elim (fun h' => h' h2) (fun h' => h1 h'.1))
        (fun h => h.elim (fun h' => h' h2) (fun h' => h1 h'.1))
  · exact iff_of_true (Or.inl h2) (Or.inl h2)

theorem rkF_nle_iff' (p1 p2 : Baire) : ¬ (rkF N C W p1 ≤ rkF N C W p2) ↔
    (N.U (bpl p2) ∧ (¬ N.U (bpl p1) ∨ (N.U (bpl p1) ∧
      (∃ s, ∀ m, ¬ winLS N C G p1 p2 s m) ∧ (∃ s, ∀ m, ¬ winMS N C G p1 p2 s m)))) := by
  rw [rkF_le_iff N C W p1 p2]
  by_cases h2 : N.U (bpl p2)
  · by_cases h1 : N.U (bpl p1)
    · constructor
      · intro h
        refine ⟨h2, Or.inr ⟨h1, ?_, ?_⟩⟩
        · exact (notL_iff N C G p1 p2 h1 h2).1 (fun hl => h (Or.inr ⟨h1, h2, Or.inl hl⟩))
        · exact (notM_iff N C G p1 p2 h1 h2).1 (fun hm => h (Or.inr ⟨h1, h2, Or.inr hm⟩))
      · rintro ⟨-, hh⟩ h
        rcases hh with hn | ⟨-, hl, hm⟩
        · exact hn h1
        · rcases h with hn | ⟨-, -, hlm⟩
          · exact hn h2
          · rcases hlm with hl' | hm'
            · exact (notL_iff N C G p1 p2 h1 h2).2 hl hl'
            · exact (notM_iff N C G p1 p2 h1 h2).2 hm hm'
    · exact iff_of_true (fun h => h.elim (fun h' => h' h2) (fun h' => h1 h'.1))
        ⟨h2, Or.inl h1⟩
  · exact iff_of_false (fun h => h (Or.inl h2)) (fun h => h2 h.1)

/-! ### Complexity of the comparison of codes -/

/-- Codes, strategy and opponent moves. -/
abbrev ZZ := ((Baire × Baire) × Baire) × Baire

theorem mZ_c1 : Measurable fun z : ZZ => z.1.1.1 :=
  measurable_fst.comp (measurable_fst.comp measurable_fst)

theorem mZ_c2 : Measurable fun z : ZZ => z.1.1.2 :=
  measurable_snd.comp (measurable_fst.comp measurable_fst)

theorem mZ_sm : Measurable fun z : ZZ => (z.1.2, z.2) :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

theorem winLP_pi :
    PiLevel (k + 1) (fun z : ZZ => winLP N C G z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  have hl : Measurable fun z : ZZ => G.second.left (z.1.2, z.2) :=
    G.second.measurable_left.comp mZ_sm
  have hr : Measurable fun z : ZZ => G.second.right (z.1.2, z.2) :=
    G.second.measurable_right.comp mZ_sm
  have hleg : PiLevel (k + 1) (fun z : ZZ => G.second.legal (z.1.2, z.2)) :=
    pi_of_meas (k + 1) (p := fun z : ZZ => G.second.legal (z.1.2, z.2))
      (mZ_sm G.second.measurable_legal)
  have a1 : PiLevel (k + 1) (fun z : ZZ => codeP N C z.1.1.1 (G.second.left (z.1.2, z.2))) :=
    codeP_pi N C mZ_c1 hl
  have a2 : PiLevel (k + 1) (fun z : ZZ => codeP N C z.1.1.2 (G.second.right (z.1.2, z.2))) :=
    codeP_pi N C mZ_c2 hr
  have b1 : PiLevel (k + 1)
      (fun z : ZZ => ¬ codeS N C z.1.1.1 (G.second.left (z.1.2, z.2))) :=
    pi_not_of_sig (codeS_sig N C mZ_c1 hl)
  have b2 : PiLevel (k + 1)
      (fun z : ZZ => ¬ codeS N C z.1.1.2 (G.second.right (z.1.2, z.2))) :=
    pi_not_of_sig (codeS_sig N C mZ_c2 hr)
  exact pi_and hleg (pi_or (pi_and a1 a2) (pi_and b1 b2))

theorem winMP_pi :
    PiLevel (k + 1) (fun z : ZZ => winMP N C G z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  have hl : Measurable fun z : ZZ => G.second.left (z.1.2, z.2) :=
    G.second.measurable_left.comp mZ_sm
  have hr : Measurable fun z : ZZ => G.second.right (z.1.2, z.2) :=
    G.second.measurable_right.comp mZ_sm
  have hleg : PiLevel (k + 1) (fun z : ZZ => G.second.legal (z.1.2, z.2)) :=
    pi_of_meas (k + 1) (p := fun z : ZZ => G.second.legal (z.1.2, z.2))
      (mZ_sm G.second.measurable_legal)
  have a1 : PiLevel (k + 1) (fun z : ZZ => codeP N C z.1.1.1 (G.second.left (z.1.2, z.2))) :=
    codeP_pi N C mZ_c1 hl
  have a2 : PiLevel (k + 1) (fun z : ZZ => codeP N C z.1.1.2 (G.second.right (z.1.2, z.2))) :=
    codeP_pi N C mZ_c2 hr
  have b1 : PiLevel (k + 1)
      (fun z : ZZ => ¬ codeS N C z.1.1.1 (G.second.left (z.1.2, z.2))) :=
    pi_not_of_sig (codeS_sig N C mZ_c1 hl)
  have b2 : PiLevel (k + 1)
      (fun z : ZZ => ¬ codeS N C z.1.1.2 (G.second.right (z.1.2, z.2))) :=
    pi_not_of_sig (codeS_sig N C mZ_c2 hr)
  exact pi_and hleg (pi_or (pi_and a1 b2) (pi_and b1 a2))

theorem winLS_sig :
    SigmaLevel (k + 1) (fun z : ZZ => winLS N C G z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  have hl : Measurable fun z : ZZ => G.first.left (z.1.2, z.2) :=
    G.first.measurable_left.comp mZ_sm
  have hr : Measurable fun z : ZZ => G.first.right (z.1.2, z.2) :=
    G.first.measurable_right.comp mZ_sm
  have hleg : SigmaLevel (k + 1) (fun z : ZZ => G.first.legal (z.1.2, z.2)) :=
    sig_of_meas (k + 1) (p := fun z : ZZ => G.first.legal (z.1.2, z.2))
      (mZ_sm G.first.measurable_legal)
  have a1 : SigmaLevel (k + 1)
      (fun z : ZZ => codeS N C z.1.1.1 (G.first.left (z.1.2, z.2))) :=
    codeS_sig N C mZ_c1 hl
  have a2 : SigmaLevel (k + 1)
      (fun z : ZZ => codeS N C z.1.1.2 (G.first.right (z.1.2, z.2))) :=
    codeS_sig N C mZ_c2 hr
  have b1 : SigmaLevel (k + 1)
      (fun z : ZZ => ¬ codeP N C z.1.1.1 (G.first.left (z.1.2, z.2))) :=
    codeP_pi N C mZ_c1 hl
  have b2 : SigmaLevel (k + 1)
      (fun z : ZZ => ¬ codeP N C z.1.1.2 (G.first.right (z.1.2, z.2))) :=
    codeP_pi N C mZ_c2 hr
  exact sig_and hleg (sig_or (sig_and a1 a2) (sig_and b1 b2))

theorem winMS_sig :
    SigmaLevel (k + 1) (fun z : ZZ => winMS N C G z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  have hl : Measurable fun z : ZZ => G.first.left (z.1.2, z.2) :=
    G.first.measurable_left.comp mZ_sm
  have hr : Measurable fun z : ZZ => G.first.right (z.1.2, z.2) :=
    G.first.measurable_right.comp mZ_sm
  have hleg : SigmaLevel (k + 1) (fun z : ZZ => G.first.legal (z.1.2, z.2)) :=
    sig_of_meas (k + 1) (p := fun z : ZZ => G.first.legal (z.1.2, z.2))
      (mZ_sm G.first.measurable_legal)
  have a1 : SigmaLevel (k + 1)
      (fun z : ZZ => codeS N C z.1.1.1 (G.first.left (z.1.2, z.2))) :=
    codeS_sig N C mZ_c1 hl
  have a2 : SigmaLevel (k + 1)
      (fun z : ZZ => codeS N C z.1.1.2 (G.first.right (z.1.2, z.2))) :=
    codeS_sig N C mZ_c2 hr
  have b1 : SigmaLevel (k + 1)
      (fun z : ZZ => ¬ codeP N C z.1.1.1 (G.first.left (z.1.2, z.2))) :=
    codeP_pi N C mZ_c1 hl
  have b2 : SigmaLevel (k + 1)
      (fun z : ZZ => ¬ codeP N C z.1.1.2 (G.first.right (z.1.2, z.2))) :=
    codeP_pi N C mZ_c2 hr
  exact sig_and hleg (sig_or (sig_and a1 b2) (sig_and b1 a2))

include G in
theorem rkF_delta :
    DeltaLevel (k + 1 + 1) (fun q : Baire × Baire => rkF N C W q.1 ≤ rkF N C W q.2) := by
  have hv1 : PiLevel (k + 1) (fun q : Baire × Baire => N.U (bpl q.1)) :=
    pi_comp (p := N.U) (g := fun q : Baire × Baire => bpl q.1) N.coanalytic
      (meas_bpl.comp measurable_fst)
  have hv2 : PiLevel (k + 1) (fun q : Baire × Baire => N.U (bpl q.2)) :=
    pi_comp (p := N.U) (g := fun q : Baire × Baire => bpl q.2) N.coanalytic
      (meas_bpl.comp measurable_snd)
  have sv1 : SigmaLevel (k + 1 + 1) (fun q : Baire × Baire => N.U (bpl q.1)) :=
    sig_succ_of_pi hv1
  have sv2 : SigmaLevel (k + 1 + 1) (fun q : Baire × Baire => N.U (bpl q.2)) :=
    sig_succ_of_pi hv2
  have snv1 : SigmaLevel (k + 1 + 1) (fun q : Baire × Baire => ¬ N.U (bpl q.1)) :=
    sig_mono (k + 1) (p := fun q : Baire × Baire => ¬ N.U (bpl q.1)) hv1
  have snv2 : SigmaLevel (k + 1 + 1) (fun q : Baire × Baire => ¬ N.U (bpl q.2)) :=
    sig_mono (k + 1) (p := fun q : Baire × Baire => ¬ N.U (bpl q.2)) hv2
  have lp : SigmaLevel (k + 1 + 1)
      (fun q : Baire × Baire => ∃ s, ∀ m, winLP N C G q.1 q.2 s m) :=
    sig_exists_forall k (P := fun z : ZZ => winLP N C G z.1.1.1 z.1.1.2 z.1.2 z.2)
      (winLP_pi N C G)
  have mp : SigmaLevel (k + 1 + 1)
      (fun q : Baire × Baire => ∃ s, ∀ m, winMP N C G q.1 q.2 s m) :=
    sig_exists_forall k (P := fun z : ZZ => winMP N C G z.1.1.1 z.1.1.2 z.1.2 z.2)
      (winMP_pi N C G)
  have ln : SigmaLevel (k + 1 + 1)
      (fun q : Baire × Baire => ∃ s, ∀ m, ¬ winLS N C G q.1 q.2 s m) :=
    sig_exists_forall k (P := fun z : ZZ => ¬ winLS N C G z.1.1.1 z.1.1.2 z.1.2 z.2)
      (pi_not_of_sig (winLS_sig N C G))
  have mn : SigmaLevel (k + 1 + 1)
      (fun q : Baire × Baire => ∃ s, ∀ m, ¬ winMS N C G q.1 q.2 s m) :=
    sig_exists_forall k (P := fun z : ZZ => ¬ winMS N C G z.1.1.1 z.1.1.2 z.1.2 z.2)
      (pi_not_of_sig (winMS_sig N C G))
  have hpos := sig_or snv2 (sig_and sv1 (sig_and sv2 (sig_or lp mp)))
  have hneg := sig_and sv2 (sig_or snv1 (sig_and sv1 (sig_and ln mn)))
  refine ⟨?_, ?_⟩
  · exact sig_congr (fun q => (rkF_le_iff' N C G W q.1 q.2).symm) hpos
  · show SigmaLevel (k + 1 + 1) (fun q : Baire × Baire => ¬ (rkF N C W q.1 ≤ rkF N C W q.2))
    exact sig_congr (fun q => (rkF_nle_iff' N C G W q.1 q.2).symm) hneg

end Rank

/-! ### Bounding the lengths of prewellorders -/

theorem bound_of_surj {β : Ordinal.{0}} (r : Baire → Set.Iio β)
    (hr : Function.Surjective r) : β < (Order.succ (Cardinal.mk Baire)).ord := by
  rw [Cardinal.lt_ord]
  have h := Cardinal.lift_mk_le_lift_mk_of_surjective hr
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_uzero, Cardinal.lift_le] at h
  exact Order.lt_succ_iff.mpr h

theorem final {k : ℕ} {α : Ordinal.{0}} (N : CompleteNorm (k + 1)) (C : ContinuousCodes)
    (G : WadgeGames (k + 1)) (W : WadgeRanking (k + 1) α) :
    α < projectiveOrdinal (k + 1 + 1) := by
  have hmem : Order.succ α ∈ {β : Ordinal.{0} | ∃ r : Baire → Set.Iio β,
      Function.Surjective r ∧
        DeltaLevel (k + 1 + 1) (fun p : Baire × Baire => r p.1 ≤ r p.2)} :=
    ⟨rkF N C W, rkF_surj N C W, rkF_delta N C G W⟩
  have hbdd : BddAbove {β : Ordinal.{0} | ∃ r : Baire → Set.Iio β,
      Function.Surjective r ∧
        DeltaLevel (k + 1 + 1) (fun p : Baire × Baire => r p.1 ≤ r p.2)} := by
    refine ⟨(Order.succ (Cardinal.mk Baire)).ord, ?_⟩
    rintro β ⟨r, hr, -⟩
    exact le_of_lt (bound_of_surj r hr)
  unfold projectiveOrdinal
  exact lt_of_lt_of_le (Order.lt_succ α) (le_csSup hbdd hmem)

end OMA.mo_143455_proof

theorem OMA.solution : type_of% @OMA.S_mo_143455.main := by
  intro n hn α N C G W
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    obtain ⟨j, hj⟩ := hn
    exact ⟨2 * j, hj⟩
  exact OMA.mo_143455_proof.final N C G W
