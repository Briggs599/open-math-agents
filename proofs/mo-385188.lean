import OMAStatements.S_mo_385188
import Mathlib

namespace OMA.T1M385188
open OMA.S_mo_385188 Cardinal

theorem Cohen.eq_of {κ : Cardinal.{0}} {s t : Cohen κ} (h : ∀ x, s.fn x = t.fn x) : s = t := by
  obtain ⟨f, hf⟩ := s
  obtain ⟨g, hg⟩ := t
  have h' : f = g := funext h
  subst h'
  rfl

theorem Cond.eq_of {p q : Cond} (h : ∀ l, p.val l = q.val l) : p = q := by
  obtain ⟨f, hf, hf'⟩ := p
  obtain ⟨g, hg, hg'⟩ := q
  have h' : f = g := funext h
  subst h'
  rfl

theorem cohen_refl {κ : Cardinal.{0}} (s : Cohen κ) : s ≤ s := fun _ _ h => h

theorem cond_refl (p : Cond) : p ≤ p := fun _ => cohen_refl _

section
open Classical

/-- Replace the coordinate `κ` of a condition. -/
noncomputable def setAt (p : Cond) (κ : Reg) (c : Cohen κ.1) : Cond where
  val := Function.update p.val κ c
  bounded := by
    refine (p.bounded.union (bddAbove_singleton (a := κ))).mono ?_
    rintro l ⟨x, hx⟩
    by_cases h : l = κ
    · exact Or.inr h
    · refine Or.inl ⟨x, ?_⟩
      rwa [Function.update_of_ne h] at hx
  easton := by
    intro μ
    have hω : ℵ₀ ≤ lift.{1} μ.1 := aleph0_le_lift.2 μ.2.1
    have hsub : support (Function.update p.val κ c) ∩ Set.Iio μ ⊆
        insert κ (support p.val ∩ Set.Iio μ) := by
      rintro l ⟨⟨x, hx⟩, hl⟩
      by_cases h : l = κ
      · exact Or.inl h
      · refine Or.inr ⟨⟨x, ?_⟩, hl⟩
        rwa [Function.update_of_ne h] at hx
    exact ((mk_le_mk_of_subset hsub).trans mk_insert_le).trans_lt
      (add_lt_of_lt hω (p.easton μ) (one_lt_aleph0.trans_le hω))

theorem setAt_same (p : Cond) (κ : Reg) (c : Cohen κ.1) : (setAt p κ c).val κ = c :=
  Function.update_self _ _ _

theorem setAt_ne (p : Cond) {κ l : Reg} (c : Cohen κ.1) (h : l ≠ κ) :
    (setAt p κ c).val l = p.val l :=
  Function.update_of_ne h _ _

/-- Define a Cohen condition at one more point. -/
noncomputable def addPt {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (s : Cohen κ) (x : κ.out) (b : Bool) :
    Cohen κ where
  fn := Function.update s.fn x (some b)
  small := by
    have hsub : {y : κ.out | Function.update s.fn x (some b) y ≠ none} ⊆
        insert x {y : κ.out | s.fn y ≠ none} := by
      intro y hy
      by_cases h : y = x
      · exact Or.inl h
      · refine Or.inr ?_
        have hy' : Function.update s.fn x (some b) y ≠ none := hy
        rw [Function.update_of_ne h] at hy'
        exact hy'
    exact ((mk_le_mk_of_subset hsub).trans mk_insert_le).trans_lt
      (add_lt_of_lt hκ s.small (one_lt_aleph0.trans_le hκ))

theorem addPt_same {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (s : Cohen κ) (x : κ.out) (b : Bool) :
    (addPt hκ s x b).fn x = some b := by
  unfold addPt
  exact Function.update_self x (some b) s.fn

theorem addPt_le {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (s : Cohen κ) (x : κ.out) (b : Bool)
    (hx : s.fn x = none) : addPt hκ s x b ≤ s := by
  intro y c hy
  have h : y ≠ x := by
    rintro rfl
    rw [hx] at hy
    cases hy
  have h2 : (addPt hκ s x b).fn y = s.fn y := Function.update_of_ne h _ _
  rw [h2, hy]

end

theorem exists_free {κ : Cardinal.{0}} (s : Cohen κ) : ∃ x, s.fn x = none := by
  by_contra h
  have h1 : {x : κ.out | s.fn x ≠ none} = Set.univ :=
    Set.eq_univ_of_forall fun x hx => h ⟨x, hx⟩
  have h2 := s.small
  rw [h1, mk_univ, mk_out] at h2
  exact lt_irrefl _ h2

/-- Exchange the factors at `κ`. -/
noncomputable def sw (κ : Reg) (q : Cond × Cond) : Cond × Cond :=
  (setAt q.1 κ (q.2.val κ), setAt q.2 κ (q.1.val κ))

theorem sw_one (κ : Reg) (q : Cond × Cond) : (sw κ q).1.val κ = q.2.val κ := setAt_same _ _ _

theorem sw_two (κ : Reg) (q : Cond × Cond) : (sw κ q).2.val κ = q.1.val κ := setAt_same _ _ _

theorem sw_one_ne (κ : Reg) (q : Cond × Cond) {l : Reg} (h : l ≠ κ) :
    (sw κ q).1.val l = q.1.val l := setAt_ne _ _ h

theorem sw_two_ne (κ : Reg) (q : Cond × Cond) {l : Reg} (h : l ≠ κ) :
    (sw κ q).2.val l = q.2.val l := setAt_ne _ _ h

theorem sw_sw (κ : Reg) (q : Cond × Cond) : sw κ (sw κ q) = q := by
  refine Prod.ext (Cond.eq_of fun l => ?_) (Cond.eq_of fun l => ?_)
  · by_cases h : l = κ
    · subst h
      rw [sw_one, sw_two]
    · rw [sw_one_ne _ _ h, sw_one_ne _ _ h]
  · by_cases h : l = κ
    · subst h
      rw [sw_two, sw_one]
    · rw [sw_two_ne _ _ h, sw_two_ne _ _ h]

theorem sw_mono (κ : Reg) {q r : Cond × Cond} (h : q ≤ r) : sw κ q ≤ sw κ r := by
  have h1 : ∀ l, q.1.val l ≤ r.1.val l := h.1
  have h2 : ∀ l, q.2.val l ≤ r.2.val l := h.2
  refine ⟨fun l => ?_, fun l => ?_⟩
  · by_cases hl : l = κ
    · subst hl
      rw [sw_one, sw_one]
      exact h2 _
    · rw [sw_one_ne _ _ hl, sw_one_ne _ _ hl]
      exact h1 _
  · by_cases hl : l = κ
    · subst hl
      rw [sw_two, sw_two]
      exact h1 _
    · rw [sw_two_ne _ _ hl, sw_two_ne _ _ hl]
      exact h2 _

noncomputable def swIso (κ : Reg) : Cond × Cond ≃o Cond × Cond where
  toFun := sw κ
  invFun := sw κ
  left_inv := sw_sw κ
  right_inv := sw_sw κ
  map_rel_iff' := by
    intro q r
    refine ⟨fun h => ?_, fun h => sw_mono κ h⟩
    have h2 := sw_mono κ (q := sw κ q) (r := sw κ r) h
    rwa [sw_sw, sw_sw] at h2

theorem sw_fix (κ : Reg) (q : Cond × Cond) (h1 : κ ∉ support q.1.val)
    (h2 : κ ∉ support q.2.val) : sw κ q = q := by
  have h1' : ∀ x, (q.1.val κ).fn x = none := by
    intro x
    by_contra hx
    exact h1 ⟨x, hx⟩
  have h2' : ∀ x, (q.2.val κ).fn x = none := by
    intro x
    by_contra hx
    exact h2 ⟨x, hx⟩
  have he : q.1.val κ = q.2.val κ := Cohen.eq_of fun x => by rw [h1', h2']
  refine Prod.ext (Cond.eq_of fun l => ?_) (Cond.eq_of fun l => ?_)
  · by_cases h : l = κ
    · subst h
      rw [sw_one, he]
    · rw [sw_one_ne _ _ h]
  · by_cases h : l = κ
    · subst h
      rw [sw_two, he]
    · rw [sw_two_ne _ _ h]

/-- A bound above everything in the pair of conditions. -/
theorem cond_bound (q : Cond × Cond) : ∃ b : Reg, ∀ κ, b < κ → sw κ q = q := by
  obtain ⟨b1, h1⟩ := q.1.bounded
  obtain ⟨b2, h2⟩ := q.2.bounded
  refine ⟨max b1 b2, fun κ hκ => sw_fix κ q (fun h => ?_) (fun h => ?_)⟩
  · exact absurd (h1 h) (not_le.2 ((le_max_left _ _).trans_lt hκ))
  · exact absurd (h2 h) (not_le.2 ((le_max_right _ _).trans_lt hκ))

/-- A set of regular cardinals has a regular upper bound. -/
theorem fam_bound {ι : Type} (f : ι → Reg) : ∃ b : Reg, ∀ i, f i < b := by
  refine ⟨⟨Order.succ (max (⨆ i, (f i).1) ℵ₀), isRegular_succ (le_max_right _ _)⟩, fun i => ?_⟩
  show (f i).1 < Order.succ (max (⨆ i, (f i).1) ℵ₀)
  exact Order.lt_succ_of_le
    ((le_ciSup (bddAbove_range fun i => (f i).1) i).trans (le_max_left _ _))

theorem name_bound (a : PName) : ∃ b : Reg, ∀ κ, b < κ → a.act (sw κ) = a := by
  induction a with
  | node J elt tag ih =>
    choose f hf using ih
    choose g hg using fun i => cond_bound (tag i)
    obtain ⟨b, hb⟩ := fam_bound f
    obtain ⟨c, hc⟩ := fam_bound g
    refine ⟨max b c, fun κ hκ => ?_⟩
    have e1 : (fun i => (elt i).act (sw κ)) = elt :=
      funext fun i => hf i κ ((hb i).trans ((le_max_left _ _).trans_lt hκ))
    have e2 : (fun i => sw κ (tag i)) = tag :=
      funext fun i => hg i κ ((hc i).trans ((le_max_right _ _).trans_lt hκ))
    rw [PName.act, e1, e2]

theorem dense_part (κ : Reg) (τ : κ.1.out → Set Cond) (q : Cond × Cond) :
    ∃ r ≤ q, ∃ x : κ.1.out,
      ((∃ s ∈ τ x, r.1 ≤ s) ∧ ((sw κ r).1.val κ).fn x = some false) ∨
      ((∀ s ∈ τ x, ¬ ∃ t, t ≤ r.1 ∧ t ≤ s) ∧ ((sw κ r).1.val κ).fn x = some true) := by
  obtain ⟨x, hx⟩ := exists_free (q.2.val κ)
  have key : ∀ (b : Bool), setAt q.2 κ (addPt κ.2.1 (q.2.val κ) x b) ≤ q.2 := by
    intro b l
    by_cases h : l = κ
    · subst h
      rw [setAt_same]
      exact addPt_le _ _ _ _ hx
    · rw [setAt_ne _ _ h]
      exact cohen_refl _
  have val : ∀ (t : Cond) (b : Bool),
      ((sw κ (t, setAt q.2 κ (addPt κ.2.1 (q.2.val κ) x b))).1.val κ).fn x = some b := by
    intro t b
    rw [sw_one]
    show ((setAt q.2 κ (addPt κ.2.1 (q.2.val κ) x b)).val κ).fn x = some b
    rw [setAt_same, addPt_same]
  by_cases h : ∃ s ∈ τ x, ∃ t, t ≤ q.1 ∧ t ≤ s
  · obtain ⟨s, hs, t, ht, hts⟩ := h
    exact ⟨(t, setAt q.2 κ (addPt κ.2.1 (q.2.val κ) x false)), ⟨ht, key false⟩, x,
      Or.inl ⟨⟨s, hs, hts⟩, val t false⟩⟩
  · refine ⟨(q.1, setAt q.2 κ (addPt κ.2.1 (q.2.val κ) x true)), ⟨cond_refl _, key true⟩, x,
      Or.inr ⟨fun s hs hst => h ⟨s, hs, hst⟩, val q.1 true⟩⟩

end OMA.T1M385188

theorem OMA.solution : type_of% @OMA.S_mo_385188.main := by
  intro p a
  obtain ⟨b, hb⟩ := OMA.T1M385188.cond_bound p
  obtain ⟨c, hc⟩ := OMA.T1M385188.name_bound a
  obtain ⟨κ, hκ⟩ := OMA.T1M385188.fam_bound (ι := Bool) (fun i => if i then b else c)
  have h1 : b < κ := hκ true
  have h2 : c < κ := hκ false
  exact ⟨κ, OMA.T1M385188.swIso κ,
    fun q => ⟨OMA.T1M385188.sw_one κ q, OMA.T1M385188.sw_two κ q,
      fun l hl => ⟨OMA.T1M385188.sw_one_ne κ q hl, OMA.T1M385188.sw_two_ne κ q hl⟩⟩,
    hb κ h1, hc κ h2, fun τ q => OMA.T1M385188.dense_part κ τ q⟩
