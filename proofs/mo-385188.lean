import OMAStatements.S_mo_385188
import Mathlib

/-! Own proof of mo-385188 (lane D157). Pick `κ` strictly above the supports of `p` and of
every condition occurring in the name `a` (possible since set-indexed families are bounded),
and let `π` swap the two factors at coordinate `κ`. -/

namespace OMA.S_mo_385188.Proof

open OMA.S_mo_385188

section

variable {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}

theorem ubTwo (a b : I) : ∃ c : I, a ≤ c ∧ b ≤ c ∧ (c = a ∨ c = b) := by
  rcases le_or_gt a b with h | h
  · exact ⟨b, h, le_refl b, Or.inr rfl⟩
  · exact ⟨a, le_refl a, le_of_lt h, Or.inl rfl⟩

def updv (c : EastonCond Q) (κ : I) (v : (Q κ).Carrier) : ∀ i, (Q i).Carrier :=
  fun i => if h : i = κ then cast (congrArg (fun j => (Q j).Carrier) h.symm) v else c.val i

theorem updv_self (c : EastonCond Q) (κ : I) (v : (Q κ).Carrier) : updv c κ v κ = v := by
  unfold updv
  rw [dif_pos rfl]
  rfl

theorem updv_ne (c : EastonCond Q) (κ : I) (v : (Q κ).Carrier) {i : I} (h : i ≠ κ) :
    updv c κ v i = c.val i := by
  unfold updv
  rw [dif_neg h]

def updC (c : EastonCond Q) (κ : I) (v : (Q κ).Carrier) : EastonCond Q where
  val := updv c κ v
  bounded := by
    obtain ⟨b, hb⟩ := c.bounded
    obtain ⟨d, hbd, hκd, _⟩ := ubTwo b κ
    refine ⟨d, fun i hi => ?_⟩
    by_cases h : i = κ
    · rw [h]; exact hκd
    · rw [updv_ne c κ v h] at hi; exact le_trans (hb i hi) hbd
  easton := by
    intro μ hμ
    obtain ⟨α, hαμ, hα⟩ := c.easton μ hμ
    by_cases hκ : κ < μ
    · obtain ⟨d, had, hκd, hd⟩ := ubTwo α κ
      refine ⟨d, ?_, fun i hi hne => ?_⟩
      · rcases hd with h | h
        · rw [h]; exact hαμ
        · rw [h]; exact hκ
      · by_cases h : i = κ
        · rw [h]; exact hκd
        · rw [updv_ne c κ v h] at hne; exact le_trans (hα i hi hne) had
    · refine ⟨α, hαμ, fun i hi hne => ?_⟩
      have h : i ≠ κ := fun h => hκ (h ▸ hi)
      rw [updv_ne c κ v h] at hne
      exact hα i hi hne

theorem upd_self (c : EastonCond Q) (κ : I) (v : (Q κ).Carrier) : (updC c κ v).val κ = v :=
  updv_self c κ v

theorem upd_ne (c : EastonCond Q) (κ : I) (v : (Q κ).Carrier) {i : I} (h : i ≠ κ) :
    (updC c κ v).val i = c.val i :=
  updv_ne c κ v h

theorem ecExt {c d : EastonCond Q} (h : ∀ i, c.val i = d.val i) : c = d := by
  cases c
  cases d
  congr
  funext i
  exact h i

def swK (κ : I) (q : EastonCond Q × EastonCond Q) : EastonCond Q × EastonCond Q :=
  (updC q.1 κ (q.2.val κ), updC q.2 κ (q.1.val κ))

theorem sw_invol (κ : I) (q : EastonCond Q × EastonCond Q) : swK κ (swK κ q) = q := by
  obtain ⟨a, b⟩ := q
  show (updC (updC a κ (b.val κ)) κ ((updC b κ (a.val κ)).val κ),
    updC (updC b κ (a.val κ)) κ ((updC a κ (b.val κ)).val κ)) = (a, b)
  have e1 : updC (updC a κ (b.val κ)) κ ((updC b κ (a.val κ)).val κ) = a := by
    apply ecExt
    intro i
    by_cases h : i = κ
    · rw [h, upd_self, upd_self]
    · rw [upd_ne _ _ _ h, upd_ne _ _ _ h]
  have e2 : updC (updC b κ (a.val κ)) κ ((updC a κ (b.val κ)).val κ) = b := by
    apply ecExt
    intro i
    by_cases h : i = κ
    · rw [h, upd_self, upd_self]
    · rw [upd_ne _ _ _ h, upd_ne _ _ _ h]
  rw [e1, e2]

theorem sw_le (κ : I) (q r : EastonCond Q × EastonCond Q) :
    ProdCond.le q r ↔ ProdCond.le (swK κ q) (swK κ r) := by
  constructor
  · intro hqr
    obtain ⟨h1, h2⟩ := hqr
    refine ⟨fun i => ?_, fun i => ?_⟩
    · show (Q i).le ((updC q.1 κ (q.2.val κ)).val i) ((updC r.1 κ (r.2.val κ)).val i)
      by_cases h : i = κ
      · rw [h, upd_self, upd_self]; exact h2 κ
      · rw [upd_ne _ _ _ h, upd_ne _ _ _ h]; exact h1 i
    · show (Q i).le ((updC q.2 κ (q.1.val κ)).val i) ((updC r.2 κ (r.1.val κ)).val i)
      by_cases h : i = κ
      · rw [h, upd_self, upd_self]; exact h1 κ
      · rw [upd_ne _ _ _ h, upd_ne _ _ _ h]; exact h2 i
  · intro hqr
    obtain ⟨h1, h2⟩ := hqr
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases h : i = κ
      · rw [h]
        have h3 := h2 κ
        change (Q κ).le ((updC q.2 κ (q.1.val κ)).val κ) ((updC r.2 κ (r.1.val κ)).val κ) at h3
        rw [upd_self, upd_self] at h3
        exact h3
      · have h3 := h1 i
        change (Q i).le ((updC q.1 κ (q.2.val κ)).val i) ((updC r.1 κ (r.2.val κ)).val i) at h3
        rw [upd_ne _ _ _ h, upd_ne _ _ _ h] at h3
        exact h3
    · by_cases h : i = κ
      · rw [h]
        have h3 := h1 κ
        change (Q κ).le ((updC q.1 κ (q.2.val κ)).val κ) ((updC r.1 κ (r.2.val κ)).val κ) at h3
        rw [upd_self, upd_self] at h3
        exact h3
      · have h3 := h2 i
        change (Q i).le ((updC q.2 κ (q.1.val κ)).val i) ((updC r.2 κ (r.1.val κ)).val i) at h3
        rw [upd_ne _ _ _ h, upd_ne _ _ _ h] at h3
        exact h3

theorem sw_fix (κ : I) (c : EastonCond Q × EastonCond Q) (h1 : c.1.val κ = (Q κ).top)
    (h2 : c.2.val κ = (Q κ).top) : swK κ c = c := by
  obtain ⟨a, b⟩ := c
  change a.val κ = (Q κ).top at h1
  change b.val κ = (Q κ).top at h2
  show (updC a κ (b.val κ), updC b κ (a.val κ)) = (a, b)
  have e1 : updC a κ (b.val κ) = a := by
    apply ecExt
    intro i
    by_cases h : i = κ
    · rw [h, upd_self, h1, h2]
    · rw [upd_ne _ _ _ h]
  have e2 : updC b κ (a.val κ) = b := by
    apply ecExt
    intro i
    by_cases h : i = κ
    · rw [h, upd_self, h1, h2]
    · rw [upd_ne _ _ _ h]
  rw [e1, e2]

theorem pair_bound (c : EastonCond Q × EastonCond Q) :
    ∃ b : I, ∀ κ, b < κ → c.1.val κ = (Q κ).top ∧ c.2.val κ = (Q κ).top := by
  obtain ⟨b1, hb1⟩ := c.1.bounded
  obtain ⟨b2, hb2⟩ := c.2.bounded
  obtain ⟨d, h1, h2, _⟩ := ubTwo b1 b2
  refine ⟨d, fun κ hκ => ⟨?_, ?_⟩⟩
  · apply Classical.byContradiction
    intro hne
    exact lt_irrefl κ (lt_of_le_of_lt (le_trans (hb1 κ hne) h1) hκ)
  · apply Classical.byContradiction
    intro hne
    exact lt_irrefl κ (lt_of_le_of_lt (le_trans (hb2 κ hne) h2) hκ)

theorem name_fix (H : ∀ (ι : Type) (f : ι → I), ∃ b : I, ∀ x : ι, f x < b)
    (a : ForcingName (EastonCond Q × EastonCond Q)) :
    ∃ b : I, ∀ κ, b < κ → ForcingName.map (swK κ) a = a := by
  induction a with
  | mk ι sub cond ih =>
    have hx : ∀ x : ι, ∃ b : I, (∀ κ, b < κ → ForcingName.map (swK κ) (sub x) = sub x) ∧
        (∀ κ, b < κ → swK κ (cond x) = cond x) := by
      intro x
      obtain ⟨b1, hb1⟩ := ih x
      obtain ⟨b2, hb2⟩ := pair_bound (cond x)
      obtain ⟨d, h1, h2, _⟩ := ubTwo b1 b2
      exact ⟨d, fun κ hκ => hb1 κ (lt_of_le_of_lt h1 hκ), fun κ hκ =>
        sw_fix κ (cond x) (hb2 κ (lt_of_le_of_lt h2 hκ)).1 (hb2 κ (lt_of_le_of_lt h2 hκ)).2⟩
    obtain ⟨B, hB⟩ := H ι (fun x => Classical.choose (hx x))
    refine ⟨B, fun κ hκ => ?_⟩
    have e1 : (fun x => ForcingName.map (swK κ) (sub x)) = sub :=
      funext fun x => (Classical.choose_spec (hx x)).1 κ (lt_trans (hB x) hκ)
    have e2 : (fun x => swK κ (cond x)) = cond :=
      funext fun x => (Classical.choose_spec (hx x)).2 κ (lt_trans (hB x) hκ)
    show ForcingName.mk ι (fun x => ForcingName.map (swK κ) (sub x)) (fun x => swK κ (cond x)) =
      ForcingName.mk ι sub cond
    rw [e1, e2]

theorem denseK (κ : I) (q : EastonCond Q × EastonCond Q) :
    ∃ r, ProdCond.le r q ∧
      ¬ ∃ w : EastonCond Q, EastonCond.le w r.1 ∧ EastonCond.le w (swK κ r).1 := by
  by_cases hc : ∃ w, (Q κ).le w (q.1.val κ) ∧ (Q κ).le w (q.2.val κ)
  · obtain ⟨w, hw1, hw2⟩ := hc
    obtain ⟨y, z, hy, hz, hyz⟩ := (Q κ).splitting w
    refine ⟨(updC q.1 κ y, updC q.2 κ z), ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · show (Q i).le ((updC q.1 κ y).val i) (q.1.val i)
      by_cases h : i = κ
      · rw [h, upd_self]; exact (Q κ).le_trans _ _ _ hy hw1
      · rw [upd_ne _ _ _ h]; exact (Q i).le_refl _
    · show (Q i).le ((updC q.2 κ z).val i) (q.2.val i)
      by_cases h : i = κ
      · rw [h, upd_self]; exact (Q κ).le_trans _ _ _ hz hw2
      · rw [upd_ne _ _ _ h]; exact (Q i).le_refl _
    · intro hw
      obtain ⟨w', h1, h2⟩ := hw
      apply hyz
      refine ⟨w'.val κ, ?_, ?_⟩
      · have h3 := h1 κ
        change (Q κ).le (w'.val κ) ((updC q.1 κ y).val κ) at h3
        rw [upd_self] at h3
        exact h3
      · have h3 := h2 κ
        change (Q κ).le (w'.val κ) ((updC (updC q.1 κ y) κ ((updC q.2 κ z).val κ)).val κ) at h3
        rw [upd_self, upd_self] at h3
        exact h3
  · refine ⟨q, ⟨fun i => (Q i).le_refl _, fun i => (Q i).le_refl _⟩, ?_⟩
    intro hw
    obtain ⟨w', h1, h2⟩ := hw
    apply hc
    refine ⟨w'.val κ, h1 κ, ?_⟩
    have h3 := h2 κ
    change (Q κ).le (w'.val κ) ((updC q.1 κ (q.2.val κ)).val κ) at h3
    rw [upd_self] at h3
    exact h3

end

end OMA.S_mo_385188.Proof

open OMA.S_mo_385188.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_385188.main := by
  intro I _ H Q p a
  obtain ⟨b1, hb1⟩ := pair_bound p
  obtain ⟨b2, hb2⟩ := name_fix H a
  obtain ⟨d, h1, h2, _⟩ := ubTwo b1 b2
  obtain ⟨κ, hκ⟩ := H Unit (fun _ => d)
  have hdκ : d < κ := hκ ()
  refine ⟨swK κ, κ, fun q => sw_invol κ q, fun q r => sw_le κ q r, ?_,
    hb2 κ (lt_of_le_of_lt h2 hdκ), fun q => ⟨upd_self _ _ _, upd_self _ _ _⟩,
    fun q => denseK κ q⟩
  exact sw_fix κ p (hb1 κ (lt_of_le_of_lt h1 hdκ)).1 (hb1 κ (lt_of_le_of_lt h1 hdκ)).2
