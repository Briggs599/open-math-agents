import OMAStatements.S_mo_348999
import Mathlib

namespace OMA.mo_348999_proof

universe u

open Set OMA.S_mo_348999

/-! ### Closed bounded sets of ordinals that are not regular cardinals -/

/-- `c` is a closed bounded subset of `κ` with maximum `m` and without regular cardinals. -/
structure IsNode (κ : Cardinal.{u}) (c : Set Ordinal.{u}) (m : Ordinal.{u}) : Prop where
  mem : m ∈ c
  le : ∀ x ∈ c, x ≤ m
  lt : m < κ.ord
  closed : ∀ s ⊆ c, s.Nonempty → sSup s ∈ c
  nonreg : ∀ x ∈ c, ∀ μ : Cardinal.{u}, μ.IsRegular → x ≠ μ.ord

/-- The conditions of the club shooting forcing. -/
structure Node (κ : Cardinal.{u}) where
  c : Set Ordinal.{u}
  m : Ordinal.{u}
  ok : IsNode κ c m

theorem Node.ext' {κ : Cardinal.{u}} {a b : Node κ} (h : a.c = b.c) : a = b := by
  have hm : a.m = b.m := by
    apply le_antisymm
    · exact b.ok.le _ (h.subset a.ok.mem)
    · exact a.ok.le _ (h.symm.subset b.ok.mem)
  obtain ⟨c₁, m₁, o₁⟩ := a
  obtain ⟨c₂, m₂, o₂⟩ := b
  have h' : c₁ = c₂ := h
  have hm' : m₁ = m₂ := hm
  subst h'
  subst hm'
  rfl

/-- `a ≤ b` if `a` end-extends `b`. -/
instance (κ : Cardinal.{u}) : PartialOrder (Node κ) where
  le a b := b.c = a.c ∩ Iic b.m
  le_refl a := (inter_eq_left.2 (fun x hx => a.ok.le x hx)).symm
  le_trans a b d h1 h2 := by
    have h1' : b.c = a.c ∩ Iic b.m := h1
    have h2' : d.c = b.c ∩ Iic d.m := h2
    show d.c = a.c ∩ Iic d.m
    have hd : d.m ≤ b.m := by
      have : d.m ∈ b.c ∩ Iic d.m := h2'.subset d.ok.mem
      exact b.ok.le _ this.1
    ext x
    constructor
    · intro hx
      have hx2 : x ∈ b.c ∩ Iic d.m := h2'.subset hx
      have hx3 : x ∈ a.c ∩ Iic b.m := h1'.subset hx2.1
      exact ⟨hx3.1, hx2.2⟩
    · rintro ⟨hx, hxd⟩
      have hxd' : x ≤ d.m := hxd
      rw [h2', h1']
      exact ⟨⟨hx, hxd'.trans hd⟩, hxd⟩
  le_antisymm a b h1 h2 := by
    have h1' : b.c = a.c ∩ Iic b.m := h1
    have h2' : a.c = b.c ∩ Iic a.m := h2
    apply Node.ext'
    apply Subset.antisymm
    · intro x hx
      have : x ∈ b.c ∩ Iic a.m := h2'.subset hx
      exact this.1
    · intro x hx
      have : x ∈ a.c ∩ Iic b.m := h1'.subset hx
      exact this.1

theorem le_def {κ : Cardinal.{u}} {a b : Node κ} : a ≤ b ↔ b.c = a.c ∩ Iic b.m := Iff.rfl

theorem sub_of_le {κ : Cardinal.{u}} {a b : Node κ} (h : a ≤ b) : b.c ⊆ a.c := by
  intro x hx
  have h' : b.c = a.c ∩ Iic b.m := h
  have : x ∈ a.c ∩ Iic b.m := h'.subset hx
  exact this.1

theorem m_le {κ : Cardinal.{u}} {a b : Node κ} (h : a ≤ b) : b.m ≤ a.m :=
  a.ok.le _ (sub_of_le h b.ok.mem)

theorem mem_of_le {κ : Cardinal.{u}} {a b : Node κ} (h : a ≤ b) {x : Ordinal.{u}}
    (hx : x ∈ a.c) (hxb : x ≤ b.m) : x ∈ b.c := by
  have h' : b.c = a.c ∩ Iic b.m := h
  rw [h']
  exact ⟨hx, hxb⟩

theorem mem_of_comp {κ : Cardinal.{u}} {a b : Node κ} (h : a ≤ b ∨ b ≤ a) {x : Ordinal.{u}}
    (hx : x ∈ a.c) (hxb : x ≤ b.m) : x ∈ b.c := by
  rcases h with h | h
  · exact mem_of_le h hx hxb
  · exact sub_of_le h hx

theorem tree {κ : Cardinal.{u}} {a b d : Node κ} (h1 : a ≤ b) (h2 : a ≤ d) (hm : b.m ≤ d.m) :
    d ≤ b := by
  show b.c = d.c ∩ Iic b.m
  apply Subset.antisymm
  · intro x hx
    have hxb : x ≤ b.m := b.ok.le x hx
    exact ⟨mem_of_le h2 (sub_of_le h1 hx) (hxb.trans hm), hxb⟩
  · rintro x ⟨hx, hxb⟩
    exact mem_of_le h1 (sub_of_le h2 hx) hxb

theorem tree_total {κ : Cardinal.{u}} {a b d : Node κ} (h1 : a ≤ b) (h2 : a ≤ d) :
    b ≤ d ∨ d ≤ b := by
  rcases le_total b.m d.m with h | h
  · exact Or.inr (tree h1 h2 h)
  · exact Or.inl (tree h2 h1 h)

theorem pos_of_limit {o : Ordinal.{u}} (h : Order.IsSuccLimit o) : 0 < o :=
  lt_of_lt_of_le Ordinal.omega0_pos (Ordinal.omega0_le_of_isSuccLimit h)

theorem succ_nonreg (x : Ordinal.{u}) (μ : Cardinal.{u}) (hμ : μ.IsRegular) :
    Order.succ x ≠ μ.ord := by
  intro h
  have h1 : Order.IsSuccLimit μ.ord := Cardinal.isSuccLimit_ord hμ.1
  have h2 : x < μ.ord := lt_of_lt_of_eq (Order.lt_succ x) h
  have h3 := h1.succ_lt h2
  rw [h] at h3
  exact lt_irrefl _ h3

theorem exists_ext {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) (a : Node κ) {β : Ordinal.{u}}
    (hβ : β < κ.ord) : ∃ n : Node κ, n ≤ a ∧ β < n.m := by
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ
  set y : Ordinal.{u} := Order.succ (max a.m β) with hy
  have hay : a.m < y := lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)
  have hby : β < y := lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
  have hyκ : y < κ.ord := hlim.succ_lt (max_lt a.ok.lt hβ)
  have hle : ∀ x ∈ a.c ∪ {y}, x ≤ y := by
    rintro x (hx | hx)
    · exact (a.ok.le x hx).trans hay.le
    · exact le_of_eq hx
  refine ⟨⟨a.c ∪ {y}, y, ⟨Or.inr rfl, hle, hyκ, ?_, ?_⟩⟩, ?_, hby⟩
  · intro s hs hne
    by_cases hys : y ∈ s
    · right
      show sSup s = y
      exact le_antisymm (csSup_le hne (fun x hx => hle x (hs hx)))
        (le_csSup ⟨y, fun x hx => hle x (hs hx)⟩ hys)
    · left
      apply a.ok.closed s _ hne
      intro x hx
      rcases hs hx with h | h
      · exact h
      · have h' : x = y := h
        exact (hys (h' ▸ hx)).elim
  · rintro x (hx | hx) μ hμ
    · exact a.ok.nonreg x hx μ hμ
    · have h' : x = y := hx
      rw [h']
      exact succ_nonreg _ μ hμ
  · show a.c = (a.c ∪ {y}) ∩ Iic a.m
    apply Subset.antisymm
    · intro x hx
      exact ⟨Or.inl hx, a.ok.le x hx⟩
    · rintro x ⟨hx | hx, hxa⟩
      · exact hx
      · have h' : x = y := hx
        have h2 : x ≤ a.m := hxa
        exact absurd (h'.ge.trans h2) (not_le.2 hay)

/-- The condition `{0}`. -/
def base {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) : Node κ where
  c := {0}
  m := 0
  ok := by
    refine ⟨Set.mem_singleton 0, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact le_of_eq hx
    · exact pos_of_limit (Cardinal.isSuccLimit_ord hκ)
    · intro s hs hne
      have : s = {0} := (subset_singleton_iff_eq.1 hs).resolve_left hne.ne_empty
      rw [this, csSup_singleton]
      exact Set.mem_singleton 0
    · intro x hx μ hμ h
      have hx' : x = 0 := hx
      have h1 : (0 : Ordinal.{u}) < μ.ord := pos_of_limit (Cardinal.isSuccLimit_ord hμ.1)
      rw [← h, hx'] at h1
      exact lt_irrefl _ h1

theorem sup_lt {μ : Cardinal.{u}} (hμ : μ.IsRegular) {ξ : Ordinal.{u}} (hξ : ξ < μ.ord)
    (f : Ordinal.{u} → Ordinal.{u}) (hf : ∀ ζ < ξ, f ζ < μ.ord) :
    ∃ b < μ.ord, ∀ ζ < ξ, f ζ ≤ b := by
  refine ⟨⨆ i : ξ.ToType, f (Ordinal.ToType.mk.symm i : Set.Iio ξ).1, ?_, ?_⟩
  · apply Ordinal.iSup_lt_of_lt_cof
    · rw [hμ.cof_ord, Cardinal.mk_toType]
      exact Cardinal.lt_ord.1 hξ
    · intro i
      exact hf _ (Ordinal.ToType.mk.symm i : Set.Iio ξ).2
  · intro ζ hζ
    have h := Ordinal.le_iSup (fun i : ξ.ToType => f (Ordinal.ToType.mk.symm i : Set.Iio ξ).1)
      (Ordinal.ToType.mk ⟨ζ, hζ⟩)
    simp only [OrderIso.symm_apply_apply] at h
    exact h

theorem limit_lb {κ : Cardinal.{u}} (hκ : κ.IsRegular) (p : Ordinal.{u} → Node κ)
    {ξ : Ordinal.{u}} (h1ξ : 1 < ξ) (hξ : ξ < κ.ord)
    (dec : ∀ η < ξ, ∀ ζ < η, p η ≤ p ζ) (h1 : ξ ≤ (p 1).m) :
    ∃ n : Node κ, ∀ η < ξ, n ≤ p η := by
  have comp : ∀ η < ξ, ∀ ζ < ξ, p η ≤ p ζ ∨ p ζ ≤ p η := by
    intro η hη ζ hζ
    rcases lt_trichotomy η ζ with h | h | h
    · exact Or.inr (dec ζ hζ η h)
    · exact Or.inl (le_of_eq (congrArg p h))
    · exact Or.inl (dec η hη ζ h)
  obtain ⟨b, hbκ, hb⟩ := sup_lt hκ hξ (fun ζ => (p ζ).m) (fun ζ _ => (p ζ).ok.lt)
  set S : Set Ordinal.{u} := {x | ∃ ζ < ξ, (p ζ).m = x} with hS
  have hSne : S.Nonempty := ⟨(p 1).m, 1, h1ξ, rfl⟩
  have hSb : BddAbove S := by
    refine ⟨b, ?_⟩
    rintro x ⟨ζ, hζ, rfl⟩
    exact hb ζ hζ
  have hlub : IsLUB S (sSup S) := isLUB_csSup hSne hSb
  set δ : Ordinal.{u} := sSup S with hδ
  have hmδ : ∀ ζ < ξ, (p ζ).m ≤ δ := fun ζ hζ => hlub.1 ⟨ζ, hζ, rfl⟩
  have hδb : δ ≤ b := by
    apply hlub.2
    rintro x ⟨ζ, hζ, rfl⟩
    exact hb ζ hζ
  have hδκ : δ < κ.ord := lt_of_le_of_lt hδb hbκ
  have hδreg : ∀ μ : Cardinal.{u}, μ.IsRegular → δ ≠ μ.ord := by
    intro μ hμ hδμ
    by_cases hatt : ∃ ζ < ξ, (p ζ).m = δ
    · obtain ⟨ζ, _, hζδ⟩ := hatt
      exact (p ζ).ok.nonreg _ (p ζ).ok.mem μ hμ (hζδ.trans hδμ)
    · have hlt : ∀ ζ < ξ, (p ζ).m < δ := by
        intro ζ hζ
        exact lt_of_le_of_ne (hmδ ζ hζ) (fun h => hatt ⟨ζ, hζ, h⟩)
      have hξμ : ξ < μ.ord := lt_of_lt_of_eq (lt_of_le_of_lt h1 (hlt 1 h1ξ)) hδμ
      obtain ⟨b', hb'μ, hb'⟩ := sup_lt hμ hξμ (fun ζ => (p ζ).m)
        (fun ζ hζ => lt_of_lt_of_eq (hlt ζ hζ) hδμ)
      have : δ ≤ b' := by
        apply hlub.2
        rintro x ⟨ζ, hζ, rfl⟩
        exact hb' ζ hζ
      rw [hδμ] at this
      exact absurd hb'μ (not_lt.2 this)
  have hle : ∀ x, ((∃ ζ < ξ, x ∈ (p ζ).c) ∨ x = δ) → x ≤ δ := by
    rintro x (⟨ζ, hζ, hx⟩ | hx)
    · exact ((p ζ).ok.le x hx).trans (hmδ ζ hζ)
    · exact le_of_eq hx
  refine ⟨⟨{x | (∃ ζ < ξ, x ∈ (p ζ).c) ∨ x = δ}, δ, ⟨Or.inr rfl, hle, hδκ, ?_, ?_⟩⟩, ?_⟩
  · intro s hs hne
    have hsb : BddAbove s := ⟨δ, fun x hx => hle x (hs hx)⟩
    have htle : sSup s ≤ δ := csSup_le hne (fun x hx => hle x (hs hx))
    rcases eq_or_lt_of_le htle with h | h
    · exact Or.inr h
    · left
      obtain ⟨x, ⟨ζ, hζ, rfl⟩, hx⟩ := (lt_isLUB_iff hlub).1 h
      refine ⟨ζ, hζ, (p ζ).ok.closed s ?_ hne⟩
      intro y hy
      have hyt : y ≤ sSup s := le_csSup hsb hy
      rcases hs hy with ⟨η, hη, hyη⟩ | hyδ
      · exact mem_of_comp (comp η hη ζ hζ) hyη (hyt.trans hx.le)
      · exact absurd (hyδ.ge.trans hyt) (not_le.2 h)
  · rintro x (⟨ζ, _, hx⟩ | hx) μ hμ
    · exact (p ζ).ok.nonreg x hx μ hμ
    · rw [hx]
      exact hδreg μ hμ
  · intro η hη
    show (p η).c = {x | (∃ ζ < ξ, x ∈ (p ζ).c) ∨ x = δ} ∩ Iic (p η).m
    apply Subset.antisymm
    · intro x hx
      exact ⟨Or.inl ⟨η, hη, hx⟩, (p η).ok.le x hx⟩
    · rintro x ⟨⟨ζ, hζ, hx⟩ | hx, hxm⟩
      · exact mem_of_comp (comp ζ hζ η hη) hx hxm
      · have hxm' : x ≤ (p η).m := hxm
        have h2 : x = (p η).m := le_antisymm hxm' ((hmδ η hη).trans hx.ge)
        rw [h2]
        exact (p η).ok.mem

/-- One step of the strategy: whenever the moves so far are decreasing, and at limit stages the
move at stage `1` was above `α`, there is an answer above `α`. -/
theorem answer {κ : Cardinal.{u}} (hκ : κ.IsRegular) (p : Ordinal.{u} → Node κ)
    {α ξ : Ordinal.{u}} (hα : α < κ.ord) (hξ : ξ < α)
    (dec : ∀ η < ξ, ∀ ζ < η, p η ≤ p ζ)
    (h1 : Order.IsSuccLimit ξ → α < (p 1).m) :
    ∃ n : Node κ, (∀ η < ξ, n ≤ p η) ∧ α < n.m := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with h | ⟨η, h⟩ | h
  · obtain ⟨n, _, hn⟩ := exists_ext hκ.1 (base hκ.1) hα
    refine ⟨n, ?_, hn⟩
    intro η hη
    rw [h] at hη
    exact absurd hη (not_lt.2 bot_le)
  · obtain ⟨n, hnp, hn⟩ := exists_ext hκ.1 (p η) hα
    refine ⟨n, ?_, hn⟩
    intro ζ hζ
    have hηξ : η < ξ := lt_of_lt_of_eq (Order.lt_succ η) h
    have hζη : ζ ≤ η := by
      rw [← h] at hζ
      exact Order.lt_succ_iff.1 hζ
    rcases eq_or_lt_of_le hζη with h2 | h2
    · rw [h2]
      exact hnp
    · exact hnp.trans (dec η hηξ ζ h2)
  · have h1' := h1 h
    have h1ξ : (1 : Ordinal.{u}) < ξ :=
      lt_of_lt_of_le Ordinal.one_lt_omega0 (Ordinal.omega0_le_of_isSuccLimit h)
    obtain ⟨n, hn⟩ := limit_lb hκ p h1ξ (hξ.trans hα) dec (hξ.trans h1').le
    exact ⟨n, hn, lt_of_lt_of_le h1' (m_le (hn 1 h1ξ))⟩

/-! ### The forcing as a poset in the right universe -/

instance smallNode (κ : Cardinal.{u}) : Small.{u} (Node κ) := by
  apply small_of_injective (f := fun a : Node κ => {x : Set.Iio κ.ord | x.1 ∈ a.c})
  intro a b hab
  have hab' : {x : Set.Iio κ.ord | x.1 ∈ a.c} = {x : Set.Iio κ.ord | x.1 ∈ b.c} := hab
  apply Node.ext'
  ext x
  constructor
  · intro hx
    have hxκ : x < κ.ord := lt_of_le_of_lt (a.ok.le x hx) a.ok.lt
    have : (⟨x, hxκ⟩ : Set.Iio κ.ord) ∈ {x : Set.Iio κ.ord | x.1 ∈ a.c} := hx
    rw [hab'] at this
    exact this
  · intro hx
    have hxκ : x < κ.ord := lt_of_le_of_lt (b.ok.le x hx) b.ok.lt
    have : (⟨x, hxκ⟩ : Set.Iio κ.ord) ∈ {x : Set.Iio κ.ord | x.1 ∈ b.c} := hx
    rw [← hab'] at this
    exact this

/-- The club shooting forcing in the universe of `κ`. -/
def PN (κ : Cardinal.{u}) : Type u := Shrink.{u} (Node κ)

noncomputable def ePN (κ : Cardinal.{u}) : PN κ ≃ Node κ := (equivShrink (Node κ)).symm

noncomputable instance (κ : Cardinal.{u}) : PartialOrder (PN κ) :=
  PartialOrder.lift (ePN κ) (ePN κ).injective

theorem PN_le {κ : Cardinal.{u}} {a b : PN κ} : a ≤ b ↔ ePN κ a ≤ ePN κ b := Iff.rfl

theorem strategicallyClosed {κ : Cardinal.{u}} (hκ : κ.IsRegular) {α : Ordinal.{u}}
    (hα : α < κ.ord) : StrategicallyClosed α (PN κ) := by
  classical
  let σ : (ξ : Ordinal.{u}) → (Iio ξ → PN κ) → PN κ := fun ξ g =>
    if h : ∃ n : PN κ, (∀ ζ, n ≤ g ζ) ∧ α < (ePN κ n).m then Classical.choose h
    else (ePN κ).symm (base hκ.1)
  have hσ : ∀ (ξ : Ordinal.{u}) (g : Iio ξ → PN κ),
      (∃ n : PN κ, (∀ ζ, n ≤ g ζ) ∧ α < (ePN κ n).m) →
      (∀ ζ, σ ξ g ≤ g ζ) ∧ α < (ePN κ (σ ξ g)).m := by
    intro ξ g h
    have h2 : σ ξ g = Classical.choose h := dif_pos h
    rw [h2]
    exact Classical.choose_spec h
  have key : ∀ (p : Ordinal.{u} → PN κ) (ξ : Ordinal.{u}), ξ < α →
      (∀ η < ξ, ∀ ζ < η, p η ≤ p ζ) →
      (Order.IsSuccLimit ξ → α < (ePN κ (p 1)).m) →
      ∃ n : PN κ, (∀ ζ : Iio ξ, n ≤ p ζ) ∧ α < (ePN κ n).m := by
    intro p ξ hξ dec h1
    obtain ⟨n, hn, hnα⟩ := answer hκ (fun ζ => ePN κ (p ζ)) hα hξ
      (fun η hη ζ hζ => dec η hη ζ hζ) h1
    refine ⟨(ePN κ).symm n, ?_, ?_⟩
    · intro ζ
      rw [PN_le, Equiv.apply_symm_apply]
      exact hn ζ.1 ζ.2
    · rw [Equiv.apply_symm_apply]
      exact hnα
  refine ⟨σ, ?_⟩
  intro p ξ hξ hII dec fol η hη
  refine (hσ ξ (fun ζ => p ζ) (key p ξ hξ dec ?_)).1 ⟨η, hη⟩
  intro hlim
  have h1ξ : (1 : Ordinal.{u}) < ξ :=
    lt_of_lt_of_le Ordinal.one_lt_omega0 (Ordinal.omega0_le_of_isSuccLimit hlim)
  have hs1 : StageII (1 : Ordinal.{u}) :=
    ⟨0, 1, by simp, Or.inl ⟨rfl, odd_one⟩⟩
  have hp1 := fol 1 h1ξ hs1
  rw [hp1]
  refine (hσ 1 (fun ζ => p ζ) (key p 1 (h1ξ.trans hξ) ?_ ?_)).2
  · intro η' hη' ζ hζ
    exact dec η' (hη'.trans h1ξ) ζ hζ
  · intro hlim1
    have := Ordinal.omega0_le_of_isSuccLimit hlim1
    exact absurd Ordinal.one_lt_omega0 (not_lt.2 this)

/-- At a Mahlo cardinal the forcing has no branch of length `κ`. -/
theorem no_branch {κ : Cardinal.{u}} (h : IsMahlo κ) (W : Set (Node κ))
    (chain : ∀ a ∈ W, ∀ b ∈ W, a ≤ b ∨ b ≤ a) (unb : ∀ β < κ.ord, ∃ a ∈ W, β < a.m) : False := by
  obtain ⟨μ, hμ, a, _, hμa⟩ := h.2 {x | ∃ a ∈ W, x ∈ a.c} (by
      rintro x ⟨a, _, hx⟩
      exact lt_of_le_of_lt (a.ok.le x hx) a.ok.lt) (by
      intro β hβ
      obtain ⟨a, ha, hβa⟩ := unb β hβ
      exact ⟨a.m, ⟨a, ha, a.ok.mem⟩, hβa⟩) (by
      intro s hs hne hsκ
      obtain ⟨a, ha, hsa⟩ := unb _ hsκ
      refine ⟨a, ha, a.ok.closed s ?_ hne⟩
      intro x hx
      obtain ⟨b, hb, hxb⟩ := hs hx
      have hbdd : BddAbove s := by
        refine ⟨κ.ord, ?_⟩
        intro y hy
        obtain ⟨d, _, hyd⟩ := hs hy
        exact ((d.ok.le y hyd).trans_lt d.ok.lt).le
      exact mem_of_comp (chain b hb a ha) hxb ((le_csSup hbdd hx).trans hsa.le))
  exact a.ok.nonreg _ hμa μ hμ rfl

/-! ### The specialising forcing -/

/-- Finite sets of indexed nodes whose nodes are pairwise incomparable. -/
def QOK {κ : Cardinal.{u}} (F : Finset (Ordinal.{u} × Node κ)) : Prop :=
  (∀ x ∈ F, x.1 < x.2.m) ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ (x.2 ≤ y.2 ∨ y.2 ≤ x.2)

instance smallQ (κ : Cardinal.{u}) :
    Small.{u} {F : Finset (Ordinal.{u} × Node κ) // QOK F} := by
  apply small_of_injective
    (f := fun F : {F : Finset (Ordinal.{u} × Node κ) // QOK F} =>
      {x : Set.Iio κ.ord × Node κ | (x.1.1, x.2) ∈ F.1})
  intro F G hFG
  have hFG' : {x : Set.Iio κ.ord × Node κ | (x.1.1, x.2) ∈ F.1} =
    {x : Set.Iio κ.ord × Node κ | (x.1.1, x.2) ∈ G.1} := hFG
  apply Subtype.ext
  ext x
  constructor
  · intro hx
    have hxκ : x.1 < κ.ord := (F.2.1 x hx).trans x.2.ok.lt
    have : ((⟨x.1, hxκ⟩, x.2) : Set.Iio κ.ord × Node κ) ∈
      {x : Set.Iio κ.ord × Node κ | (x.1.1, x.2) ∈ F.1} := hx
    rw [hFG'] at this
    exact this
  · intro hx
    have hxκ : x.1 < κ.ord := (G.2.1 x hx).trans x.2.ok.lt
    have : ((⟨x.1, hxκ⟩, x.2) : Set.Iio κ.ord × Node κ) ∈
      {x : Set.Iio κ.ord × Node κ | (x.1.1, x.2) ∈ G.1} := hx
    rw [← hFG'] at this
    exact this

/-- The specialising forcing in the universe of `κ`. -/
def QN (κ : Cardinal.{u}) : Type u :=
  Shrink.{u} {F : Finset (Ordinal.{u} × Node κ) // QOK F}

noncomputable def eQN (κ : Cardinal.{u}) :
    QN κ ≃ {F : Finset (Ordinal.{u} × Node κ) // QOK F} := (equivShrink _).symm

noncomputable instance (κ : Cardinal.{u}) : PartialOrder (QN κ) where
  le a b := (eQN κ b).1 ⊆ (eQN κ a).1
  le_refl a := Finset.Subset.refl _
  le_trans a b d h1 h2 := Finset.Subset.trans h2 h1
  le_antisymm a b h1 h2 := (eQN κ).injective (Subtype.ext (Finset.Subset.antisymm h2 h1))

theorem QN_le {κ : Cardinal.{u}} {a b : QN κ} : a ≤ b ↔ (eQN κ b).1 ⊆ (eQN κ a).1 := Iff.rfl

theorem incompatible_iff {κ : Cardinal.{u}} {a b : QN κ} (h : Incompatible a b) :
    ∃ x ∈ (eQN κ a).1, ∃ y ∈ (eQN κ b).1, x ≠ y ∧ (x.2 ≤ y.2 ∨ y.2 ≤ x.2) := by
  classical
  by_contra hno
  unfold Incompatible at h
  apply h
  have hno' : ∀ x ∈ (eQN κ a).1, ∀ y ∈ (eQN κ b).1, x ≠ y → ¬ (x.2 ≤ y.2 ∨ y.2 ≤ x.2) :=
    fun x hx y hy hxy hc => hno ⟨x, hx, y, hy, hxy, hc⟩
  have hok : QOK ((eQN κ a).1 ∪ (eQN κ b).1) := by
    constructor
    · intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact (eQN κ a).2.1 x hx
      · exact (eQN κ b).2.1 x hx
    · intro x hx y hy hxy
      rcases Finset.mem_union.1 hx with hx | hx
      · rcases Finset.mem_union.1 hy with hy | hy
        · exact (eQN κ a).2.2 x hx y hy hxy
        · exact hno' x hx y hy hxy
      · rcases Finset.mem_union.1 hy with hy | hy
        · intro hc
          exact hno' y hy x hx hxy.symm hc.symm
        · exact (eQN κ b).2.2 x hx y hy hxy
  refine ⟨(eQN κ).symm ⟨_, hok⟩, ?_, ?_⟩
  · rw [QN_le, Equiv.apply_symm_apply]
    exact Finset.subset_union_left
  · rw [QN_le, Equiv.apply_symm_apply]
    exact Finset.subset_union_right

/-! ### The chain condition of the specialising forcing -/

/-- `A` contains arbitrarily large ordinals below `κ`. -/
def Unb (κ : Cardinal.{u}) (A : Set Ordinal.{u}) : Prop :=
  ∀ β < κ.ord, ∃ ξ ∈ A, β < ξ ∧ ξ < κ.ord

theorem pigeon {κ : Cardinal.{u}} (hκ : κ.IsRegular) {A : Set Ordinal.{u}} (hA : Unb κ A)
    {ι : Type u} (hι : Cardinal.mk ι < κ) {X : Type*} (φ : Ordinal.{u} → X) (ψ : ι → X)
    (h : ∀ ξ ∈ A, ∃ i, φ ξ = ψ i) : ∃ v, Unb κ {ξ | ξ ∈ A ∧ φ ξ = v} := by
  by_contra hno
  have h1 : ∀ i : ι, ∃ b < κ.ord, ∀ ξ ∈ A, φ ξ = ψ i → ξ < κ.ord → ξ ≤ b := by
    intro i
    by_contra hi
    apply hno
    refine ⟨ψ i, ?_⟩
    intro β hβ
    by_contra hβ'
    apply hi
    refine ⟨β, hβ, ?_⟩
    intro ξ hξ hξi hξκ
    by_contra hlt
    exact hβ' ⟨ξ, ⟨hξ, hξi⟩, not_le.1 hlt, hξκ⟩
  choose b hb hb' using h1
  have hB : (⨆ i, b i) < κ.ord := by
    apply Ordinal.iSup_lt_of_lt_cof _ hb
    rw [hκ.cof_ord]
    exact hι
  obtain ⟨ξ, hξA, hBξ, hξκ⟩ := hA _ hB
  obtain ⟨i, hi⟩ := h ξ hξA
  have h2 : ξ ≤ ⨆ i, b i := (hb' i ξ hξA hi hξκ).trans (Ordinal.le_iSup b i)
  exact absurd hBξ (not_lt.2 h2)

/-- The dichotomy for one coordinate. -/
theorem refine_one {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) {A : Set Ordinal.{u}}
    (hA : Unb κ A) (g : Ordinal.{u} → Ordinal.{u} × Node κ) (hg : ∀ ξ ∈ A, (g ξ).1 < (g ξ).2.m) :
    ∃ A' ⊆ A, Unb κ A' ∧ ((∃ v, ∀ ξ ∈ A', g ξ = v) ∨
      ∀ γ < κ.ord, ∃ β < κ.ord, ∀ ξ ∈ A', β < ξ → ξ < κ.ord → γ < (g ξ).2.m) := by
  have hreg : κ.IsRegular := hκ.isRegular
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hreg.1
  by_cases H : ∃ γ < κ.ord, Unb κ {ξ | ξ ∈ A ∧ (g ξ).2.m ≤ γ}
  · obtain ⟨γ, hγ, hU⟩ := H
    have hcard : Cardinal.mk ((Order.succ γ).ToType × Set (Order.succ γ).ToType) < κ := by
      have h1 : (Order.succ γ).card < κ := Cardinal.lt_ord.1 (hlim.succ_lt hγ)
      rw [← Cardinal.mul_def, Cardinal.mk_set, Cardinal.mk_toType]
      exact Cardinal.mul_lt_of_lt hreg.1 h1 (hκ.isStrongPrelimit h1)
    obtain ⟨v, hv⟩ := pigeon hreg hU hcard (fun ξ => ((g ξ).1, (g ξ).2.c))
      (fun i => ((Ordinal.ToType.mk.symm i.1 : Set.Iio (Order.succ γ)).1,
        {x | ∃ j ∈ i.2, (Ordinal.ToType.mk.symm j : Set.Iio (Order.succ γ)).1 = x})) (by
      rintro ξ ⟨hξA, hξγ⟩
      have h1 : (g ξ).1 < Order.succ γ :=
        ((hg ξ hξA).trans_le hξγ).trans (Order.lt_succ γ)
      refine ⟨(Ordinal.ToType.mk ⟨(g ξ).1, h1⟩,
        {j | (Ordinal.ToType.mk.symm j : Set.Iio (Order.succ γ)).1 ∈ (g ξ).2.c}), ?_⟩
      refine Prod.ext ?_ ?_
      · show (g ξ).1 = (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨(g ξ).1, h1⟩) :
          Set.Iio (Order.succ γ)).1
        rw [OrderIso.symm_apply_apply]
      · ext x
        constructor
        · intro hx
          have hx2 : x < Order.succ γ :=
            (((g ξ).2.ok.le x hx).trans hξγ).trans_lt (Order.lt_succ γ)
          change ∃ j ∈ {j : (Order.succ γ).ToType |
            (Ordinal.ToType.mk.symm j : Set.Iio (Order.succ γ)).1 ∈ (g ξ).2.c},
            (Ordinal.ToType.mk.symm j : Set.Iio (Order.succ γ)).1 = x
          refine ⟨Ordinal.ToType.mk ⟨x, hx2⟩, ?_, ?_⟩
          · show (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨x, hx2⟩) :
              Set.Iio (Order.succ γ)).1 ∈ (g ξ).2.c
            rw [OrderIso.symm_apply_apply]
            exact hx
          · show (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨x, hx2⟩) :
              Set.Iio (Order.succ γ)).1 = x
            rw [OrderIso.symm_apply_apply]
        · rintro ⟨j, hj, rfl⟩
          exact hj)
    refine ⟨_, ?_, hv, Or.inl ?_⟩
    · rintro ξ ⟨⟨hξ, _⟩, _⟩
      exact hξ
    · obtain ⟨ξ₀, hξ₀, _⟩ := hv 0 (pos_of_limit hlim)
      refine ⟨g ξ₀, ?_⟩
      intro ξ hξ
      have h1 : ((g ξ).1, (g ξ).2.c) = ((g ξ₀).1, (g ξ₀).2.c) := hξ.2.trans hξ₀.2.symm
      obtain ⟨ha, hb⟩ := Prod.mk.inj h1
      exact Prod.ext ha (Node.ext' hb)
  · refine ⟨A, Subset.refl _, hA, Or.inr ?_⟩
    intro γ hγ
    by_contra hno
    apply H
    refine ⟨γ, hγ, ?_⟩
    intro β hβ
    by_contra hβ'
    apply hno
    refine ⟨β, hβ, ?_⟩
    intro ξ hξ hβξ hξκ
    by_contra hlt
    exact hβ' ⟨ξ, ⟨hξ, not_lt.1 hlt⟩, hβξ, hξκ⟩

theorem refine_all {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) {A : Set Ordinal.{u}}
    (hA : Unb κ A) {n : ℕ} (e : Ordinal.{u} → Fin n → Ordinal.{u} × Node κ)
    (he : ∀ ξ ∈ A, ∀ i, (e ξ i).1 < (e ξ i).2.m) (s : Finset (Fin n)) :
    ∃ A' ⊆ A, Unb κ A' ∧ ∀ i ∈ s, ((∃ v, ∀ ξ ∈ A', e ξ i = v) ∨
      ∀ γ < κ.ord, ∃ β < κ.ord, ∀ ξ ∈ A', β < ξ → ξ < κ.ord → γ < (e ξ i).2.m) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A, Subset.refl _, hA, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s _ ih =>
    obtain ⟨A₁, hA₁, hU₁, h₁⟩ := ih
    obtain ⟨A₂, hA₂, hU₂, h₂⟩ := refine_one hκ hU₁ (fun ξ => e ξ i)
      (fun ξ hξ => he ξ (hA₁ hξ) i)
    refine ⟨A₂, hA₂.trans hA₁, hU₂, ?_⟩
    intro j hj
    rcases Finset.mem_insert.1 hj with hj | hj
    · rw [hj]
      exact h₂
    · rcases h₁ j hj with ⟨v, hv⟩ | hv
      · exact Or.inl ⟨v, fun ξ hξ => hv ξ (hA₂ hξ)⟩
      · right
        intro γ hγ
        obtain ⟨β, hβ, hβ'⟩ := hv γ hγ
        exact ⟨β, hβ, fun ξ hξ => hβ' ξ (hA₂ hξ)⟩

theorem exists_ultra {κ : Cardinal.{u}} (hlim : Order.IsSuccLimit κ.ord) {A : Set Ordinal.{u}}
    (hA : Unb κ A) : ∃ U : Ultrafilter {ξ : Ordinal.{u} // ξ ∈ A ∧ ξ < κ.ord},
      ∀ β < κ.ord, ∀ᶠ ξ in (U : Filter {ξ : Ordinal.{u} // ξ ∈ A ∧ ξ < κ.ord}), β < ξ.1 := by
  obtain ⟨ξ₀, hξ₀A, _, hξ₀⟩ := hA 0 (pos_of_limit hlim)
  haveI : Nonempty {ξ : Ordinal.{u} // ξ ∈ A ∧ ξ < κ.ord} := ⟨⟨ξ₀, hξ₀A, hξ₀⟩⟩
  refine ⟨Ultrafilter.of Filter.atTop, ?_⟩
  intro β hβ
  obtain ⟨ξ₁, hξ₁A, hβξ₁, hξ₁⟩ := hA β hβ
  have h1 : ∀ᶠ ξ : {ξ : Ordinal.{u} // ξ ∈ A ∧ ξ < κ.ord} in Filter.atTop, β < ξ.1 := by
    filter_upwards [Filter.eventually_ge_atTop
      (⟨ξ₁, hξ₁A, hξ₁⟩ : {ξ : Ordinal.{u} // ξ ∈ A ∧ ξ < κ.ord})] with ξ hξ
    have h2 : ξ₁ ≤ ξ.1 := hξ
    exact lt_of_lt_of_le hβξ₁ h2
  exact h1.filter_mono (Ultrafilter.of_le _)

/-- Two different indexed nodes with comparable nodes. -/
def RelN {κ : Cardinal.{u}} (x y : Ordinal.{u} × Node κ) : Prop :=
  x ≠ y ∧ (x.2 ≤ y.2 ∨ y.2 ≤ x.2)

theorem chainCondition {κ : Cardinal.{u}} (h : IsMahlo κ) : ChainCondition κ (QN κ) := by
  classical
  rintro ⟨f, hf⟩
  have hin : κ.IsInaccessible := h.1
  have hreg : κ.IsRegular := hin.isRegular
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hreg.1
  -- all sets may be assumed to have the same size
  obtain ⟨n, hn⟩ := pigeon hreg (A := Set.univ)
    (fun β hβ => ⟨Order.succ β, Set.mem_univ _, Order.lt_succ β, hlim.succ_lt hβ⟩)
    (ι := ULift.{u} ℕ) (by simpa using hin.aleph0_lt)
    (fun ξ => (eQN κ (f ξ)).1.card) (fun i => i.down) (fun ξ _ => ⟨ULift.up (eQN κ (f ξ)).1.card, rfl⟩)
  have hen : ∀ ξ : Ordinal.{u}, ∃ e : Fin n → Ordinal.{u} × Node κ,
      (eQN κ (f ξ)).1.card = n →
      (∀ i, e i ∈ (eQN κ (f ξ)).1) ∧ ∀ x ∈ (eQN κ (f ξ)).1, ∃ i, e i = x := by
    intro ξ
    by_cases hc : (eQN κ (f ξ)).1.card = n
    · refine ⟨fun i => ((Finset.equivFinOfCardEq hc).symm i).1, fun _ => ⟨?_, ?_⟩⟩
      · intro i
        exact ((Finset.equivFinOfCardEq hc).symm i).2
      · intro x hx
        refine ⟨Finset.equivFinOfCardEq hc ⟨x, hx⟩, ?_⟩
        show ((Finset.equivFinOfCardEq hc).symm (Finset.equivFinOfCardEq hc ⟨x, hx⟩)).1 = x
        rw [Equiv.symm_apply_apply]
    · exact ⟨fun _ => (0, base hreg.1), fun hc' => absurd hc' hc⟩
  choose e he using hen
  obtain ⟨A, hAsub, hAU, hA⟩ := refine_all hin hn e
    (fun ξ hξ i => (eQN κ (f ξ)).2.1 _ ((he ξ hξ.2).1 i)) Finset.univ
  have hmem : ∀ ξ ∈ A, ∀ i, e ξ i ∈ (eQN κ (f ξ)).1 := fun ξ hξ => (he ξ (hAsub hξ).2).1
  have hsurj : ∀ ξ ∈ A, ∀ x ∈ (eQN κ (f ξ)).1, ∃ i, e ξ i = x :=
    fun ξ hξ => (he ξ (hAsub hξ).2).2
  obtain ⟨U, tail⟩ := exists_ultra hlim hAU
  have hR : ∀ ξ : {ξ : Ordinal.{u} // ξ ∈ A ∧ ξ < κ.ord}, ∃ ij : Fin n × Fin n,
      ∀ᶠ η in (U : Filter {ξ : Ordinal.{u} // ξ ∈ A ∧ ξ < κ.ord}),
        RelN (e ξ.1 ij.1) (e η.1 ij.2) := by
    intro ξ
    refine Ultrafilter.eventually_exists_iff.1 ?_
    filter_upwards [tail ξ.1 ξ.2.2] with η hη
    obtain ⟨x, hx, y, hy, hxy, hc⟩ :=
      incompatible_iff (hf ξ.1 ξ.2.2 η.1 η.2.2 (ne_of_lt hη))
    obtain ⟨i, hi⟩ := hsurj ξ.1 ξ.2.1 x hx
    obtain ⟨j, hj⟩ := hsurj η.1 η.2.1 y hy
    refine ⟨(i, j), ?_⟩
    show e ξ.1 i ≠ e η.1 j ∧ ((e ξ.1 i).2 ≤ (e η.1 j).2 ∨ (e η.1 j).2 ≤ (e ξ.1 i).2)
    rw [hi, hj]
    exact ⟨hxy, hc⟩
  choose k hk using hR
  obtain ⟨⟨i, j⟩, hij⟩ : ∃ ij : Fin n × Fin n, 
      ∀ᶠ ξ in (U : Filter {ξ : Ordinal.{u} // ξ ∈ A ∧ ξ < κ.ord}), k ξ = ij := by
    refine Ultrafilter.eventually_exists_iff.1 ?_
    exact Filter.Eventually.of_forall (fun ξ => ⟨k ξ, rfl⟩)
  have hB : ∀ᶠ ξ in (U : Filter {ξ : Ordinal.{u} // ξ ∈ A ∧ ξ < κ.ord}),
      ∀ᶠ η in (U : Filter {ξ : Ordinal.{u} // ξ ∈ A ∧ ξ < κ.ord}),
        RelN (e ξ.1 i) (e η.1 j) := by
    filter_upwards [hij] with ξ hξ
    have := hk ξ
    rw [hξ] at this
    exact this
  rcases hA j (Finset.mem_univ j) with ⟨v, hv⟩ | hj
  · obtain ⟨ξ, hξ⟩ := hB.exists
    obtain ⟨η, hη1, hη2⟩ := hξ.exists
    have h1 : e η.1 j = e ξ.1 j := (hv η.1 η.2.1).trans (hv ξ.1 ξ.2.1).symm
    rw [h1] at hη1 hη2
    exact (eQN κ (f ξ.1)).2.2 _ (hmem ξ.1 ξ.2.1 i) _ (hmem ξ.1 ξ.2.1 j) hη1 hη2
  rcases hA i (Finset.mem_univ i) with ⟨v, hv⟩ | hi
  · obtain ⟨ξ, hξ⟩ := hB.exists
    obtain ⟨η, hη1, hη2⟩ := hξ.exists
    have h1 : e ξ.1 i = e η.1 i := (hv ξ.1 ξ.2.1).trans (hv η.1 η.2.1).symm
    rw [h1] at hη1 hη2
    exact (eQN κ (f η.1)).2.2 _ (hmem η.1 η.2.1 i) _ (hmem η.1 η.2.1 j) hη1 hη2
  apply no_branch h {a | ∃ ξ : {ξ : Ordinal.{u} // ξ ∈ A ∧ ξ < κ.ord},
    (∀ᶠ η in (U : Filter {ξ : Ordinal.{u} // ξ ∈ A ∧ ξ < κ.ord}),
      RelN (e ξ.1 i) (e η.1 j)) ∧ (e ξ.1 i).2 = a}
  · rintro a ⟨ξ, hξ, rfl⟩ b ⟨ξ', hξ', rfl⟩
    obtain ⟨β, hβ, hβ'⟩ := hj (max (e ξ.1 i).2.m (e ξ'.1 i).2.m)
      (max_lt (e ξ.1 i).2.ok.lt (e ξ'.1 i).2.ok.lt)
    obtain ⟨η, ⟨hη1, hη2⟩, hη3⟩ := ((hξ.and hξ').and (tail β hβ)).exists
    have hm := hβ' η.1 η.2.1 hη3 η.2.2
    have hz1 : (e η.1 j).2 ≤ (e ξ.1 i).2 := by
      rcases hη1.2 with h1 | h1
      · exact absurd ((le_max_left _ _).trans_lt hm) (not_lt.2 (m_le h1))
      · exact h1
    have hz2 : (e η.1 j).2 ≤ (e ξ'.1 i).2 := by
      rcases hη2.2 with h1 | h1
      · exact absurd ((le_max_right _ _).trans_lt hm) (not_lt.2 (m_le h1))
      · exact h1
    exact tree_total hz1 hz2
  · intro β hβ
    obtain ⟨β', hβ'κ, hβ'⟩ := hi β hβ
    obtain ⟨ξ, hξ1, hξ2⟩ := (hB.and (tail β' hβ'κ)).exists
    exact ⟨_, ⟨ξ, hξ1, rfl⟩, hβ' ξ.1 ξ.2.1 hξ2 ξ.2.2⟩

/-! ### The generic branch is an antichain of size `κ` -/

theorem forcesAntichain {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ForcesAntichain κ ((ePN κ).symm (base hκ.1))
      (fun ξ (r : PN κ) (q : QN κ) => ∃ d : Node κ, ePN κ r ≤ d ∧ ξ < d.m ∧
        (∀ d', ePN κ r ≤ d' → ξ < d'.m → d' ≤ d) ∧ (eQN κ q).1 = {(ξ, d)}) where
  mono := by
    rintro ξ _ r r' q hr ⟨d, hd, hξd, hmin, hq⟩
    have hr' : ePN κ r' ≤ ePN κ r := hr
    refine ⟨d, hr'.trans hd, hξd, ?_, hq⟩
    intro d' hd' hξd'
    rcases le_total d.m d'.m with h | h
    · exact tree (hr'.trans hd) hd' h
    · exact hmin d' (hd.trans (tree hd' (hr'.trans hd) h)) hξd'
  unique := by
    rintro ξ _ r q q' ⟨d, hd, hξd, hmin, hq⟩ ⟨d', hd', hξd', hmin', hq'⟩
    have hdd : d = d' := le_antisymm (hmin' d hd hξd) (hmin d' hd' hξd')
    apply (eQN κ).injective
    apply Subtype.ext
    rw [hq, hq', hdd]
  dense := by
    intro ξ hξ r _
    obtain ⟨a, har, hξa⟩ := exists_ext hκ.1 (ePN κ r) hξ
    obtain ⟨m, ⟨d, had, hξd, hdm⟩, hmin⟩ := Ordinal.lt_wf.has_min
      {m : Ordinal.{u} | ∃ d : Node κ, a ≤ d ∧ ξ < d.m ∧ d.m = m} ⟨a.m, a, le_refl a, hξa, rfl⟩
    have hok : QOK ({(ξ, d)} : Finset (Ordinal.{u} × Node κ)) := by
      constructor
      · intro x hx
        rw [Finset.mem_singleton.1 hx]
        exact hξd
      · intro x hx y hy hxy
        exact absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) hxy
    refine ⟨(ePN κ).symm a, ?_, (eQN κ).symm ⟨_, hok⟩, d, ?_, hξd, ?_, ?_⟩
    · rw [PN_le, Equiv.apply_symm_apply]
      exact har
    · rw [Equiv.apply_symm_apply]
      exact had
    · intro d' hd' hξd'
      rw [Equiv.apply_symm_apply] at hd'
      have h1 := hmin d'.m ⟨d', hd', hξd', rfl⟩
      rw [← hdm] at h1
      exact tree had hd' (not_lt.1 h1)
    · rw [Equiv.apply_symm_apply]
  incompatible := by
    rintro ξ _ η _ hξη r q q' ⟨d, hd, _, _, hq⟩ ⟨d', hd', _, _, hq'⟩ ⟨s, hs, hs'⟩
    have h1 : (ξ, d) ∈ (eQN κ s).1 :=
      QN_le.1 hs (by rw [hq]; exact Finset.mem_singleton_self _)
    have h2 : (η, d') ∈ (eQN κ s).1 :=
      QN_le.1 hs' (by rw [hq']; exact Finset.mem_singleton_self _)
    exact (eQN κ s).2.2 _ h1 _ h2 (fun h => hξη (congrArg Prod.fst h)) (tree_total hd hd')

theorem not_question_mahlo {κ : Cardinal.{u}} (h : IsMahlo κ) : ¬ Question κ := by
  intro hQ
  have hreg : κ.IsRegular := h.1.isRegular
  exact hQ (PN κ) (fun α hα => strategicallyClosed hreg hα) (QN κ) (chainCondition h)
    ⟨_, _, forcesAntichain hreg⟩

/-! ### The positive answer at `ℵ₁` -/

theorem lt_omega_one {x : Ordinal.{u}} :
    x < (Cardinal.aleph 1).ord ↔ x.card ≤ Cardinal.aleph0 :=
  Cardinal.lt_ord.trans Cardinal.lt_aleph_one_iff

theorem nat_of_lt {ζ : Ordinal.{u}} {n : ℕ} (h : ζ < (n : Ordinal.{u})) :
    ∃ k : ℕ, ζ = (k : Ordinal.{u}) ∧ k < n := by
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 (h.trans (Ordinal.natCast_lt_omega0 n))
  exact ⟨k, rfl, Nat.cast_lt.1 h⟩

theorem exists_enum {x : Ordinal.{u}} (hx : x.card ≤ Cardinal.aleph0) (h0 : 0 < x) :
    ∃ s : ℕ → Ordinal.{u}, (∀ n, s n < x) ∧ ∀ δ < x, ∃ n, s n = δ := by
  haveI : Countable x.ToType :=
    Cardinal.mk_le_aleph0_iff.1 (by rw [Cardinal.mk_toType]; exact hx)
  haveI : Nonempty x.ToType := ⟨Ordinal.ToType.mk ⟨0, h0⟩⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat x.ToType
  refine ⟨fun n => (Ordinal.ToType.mk.symm (s n) : Set.Iio x).1,
    fun n => (Ordinal.ToType.mk.symm (s n) : Set.Iio x).2, ?_⟩
  intro δ hδ
  obtain ⟨n, hn⟩ := hs (Ordinal.ToType.mk ⟨δ, hδ⟩)
  refine ⟨n, ?_⟩
  show (Ordinal.ToType.mk.symm (s n) : Set.Iio x).1 = δ
  rw [hn, OrderIso.symm_apply_apply]

/-- A parent function on the countable ordinals which takes every value cofinally often below
every limit ordinal. -/
theorem exists_parent : ∃ par : Ordinal.{u} → Ordinal.{u}, ∀ β, Order.IsSuccLimit β →
    β < (Cardinal.aleph 1).ord → ∀ δ < β, ∀ γ < β, ∃ x, γ < x ∧ δ < x ∧ x < β ∧ par x = δ := by
  have h1 : ∀ ν : Ordinal.{u}, ∃ e : ℕ → Ordinal.{u},
      (Ordinal.omega0 * ν + Ordinal.omega0).card ≤ Cardinal.aleph0 →
      ∀ δ < Ordinal.omega0 * ν + Ordinal.omega0, ∀ N : ℕ, ∃ n, N ≤ n ∧ e n = δ := by
    intro ν
    by_cases hc : (Ordinal.omega0 * ν + Ordinal.omega0).card ≤ Cardinal.aleph0
    · have hpos : 0 < Ordinal.omega0 * ν + Ordinal.omega0 := by
        have h2 : Ordinal.omega0 * ν + 0 < Ordinal.omega0 * ν + Ordinal.omega0 :=
          (add_lt_add_iff_left _).2 Ordinal.omega0_pos
        exact lt_of_le_of_lt bot_le h2
      obtain ⟨s, _, hs⟩ := exists_enum hc hpos
      refine ⟨fun n => s (Nat.unpair n).1, fun _ δ hδ N => ?_⟩
      obtain ⟨k, hk⟩ := hs δ hδ
      refine ⟨Nat.pair k N, Nat.right_le_pair k N, ?_⟩
      show s (Nat.unpair (Nat.pair k N)).1 = δ
      rw [Nat.unpair_pair]
      exact hk
    · exact ⟨fun _ => 0, fun h => absurd h hc⟩
  choose e he using h1
  refine ⟨fun x => e (x / Ordinal.omega0) (Cardinal.toNat (x % Ordinal.omega0).card), ?_⟩
  intro β hlim hβ δ hδ γ hγ
  have hmaxβ : max δ γ < β := max_lt hδ hγ
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = max δ γ := ⟨_, rfl⟩
  rw [← hμ] at hmaxβ
  have hδμ : δ ≤ μ := (le_max_left δ γ).trans hμ.ge
  have hγμ : γ ≤ μ := (le_max_right δ γ).trans hμ.ge
  obtain ⟨ν, hν⟩ : ∃ ν, ν = μ / Ordinal.omega0 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt μ Ordinal.omega0_ne_zero)
  have hμk : Ordinal.omega0 * ν + (k : Ordinal.{u}) = μ := by
    rw [hν, ← hk]
    exact Ordinal.div_add_mod μ Ordinal.omega0
  have hνμ : Ordinal.omega0 * ν ≤ μ := by
    rw [hν]
    exact Ordinal.mul_div_le μ Ordinal.omega0
  have hle : Ordinal.omega0 * ν + Ordinal.omega0 ≤ β := by
    by_contra hlt
    obtain ⟨d, hd, hβd⟩ := (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).1 (not_le.1 hlt)
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hd
    exact absurd (hlim.add_natCast_lt (hνμ.trans_lt hmaxβ) n) (not_lt.2 hβd)
  have hc : (Ordinal.omega0 * ν + Ordinal.omega0).card ≤ Cardinal.aleph0 :=
    (Ordinal.card_le_card hle).trans (lt_omega_one.1 hβ)
  have hμω : μ < Ordinal.omega0 * ν + Ordinal.omega0 := by
    rw [← hμk]
    exact (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 k)
  obtain ⟨n, hkn, hen⟩ := he ν hc δ (hδμ.trans_lt hμω) (k + 1)
  have hμx : μ < Ordinal.omega0 * ν + (n : Ordinal.{u}) := by
    rw [← hμk]
    exact (add_lt_add_iff_left _).2 (Nat.cast_lt.2 hkn)
  refine ⟨Ordinal.omega0 * ν + (n : Ordinal.{u}), hγμ.trans_lt hμx, hδμ.trans_lt hμx, ?_, ?_⟩
  · exact lt_of_lt_of_le ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 n)) hle
  · show e ((Ordinal.omega0 * ν + (n : Ordinal.{u})) / Ordinal.omega0)
      (Cardinal.toNat ((Ordinal.omega0 * ν + (n : Ordinal.{u})) % Ordinal.omega0).card) = δ
    rw [Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
      Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 n), add_zero,
      Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (Ordinal.natCast_lt_omega0 n),
      Ordinal.card_nat, Cardinal.toNat_natCast]
    exact hen

/-- Transfinite recursion for a predicate depending on the earlier values. -/
theorem exists_rec {S : Type*} [Nonempty S]
    (G : Ordinal.{u} → (Ordinal.{u} → S) → S → Prop)
    (hcongr : ∀ β g g' s, (∀ γ < β, g γ = g' γ) → G β g s → G β g' s)
    (hex : ∀ β g, (∀ γ < β, G γ g (g γ)) → ∃ s, G β g s) :
    ∃ f : Ordinal.{u} → S, ∀ β, G β f (f β) := by
  classical
  obtain ⟨d⟩ : Nonempty S := inferInstance
  let F : (β : Ordinal.{u}) → ((γ : Ordinal.{u}) → γ < β → S) → S := fun β rec =>
    if h : ∃ s, G β (fun γ => if hγ : γ < β then rec γ hγ else d) s
    then Classical.choose h else d
  let f : Ordinal.{u} → S := Ordinal.lt_wf.fix F
  have hf : ∀ β, f β = F β (fun γ _ => f γ) := fun β => Ordinal.lt_wf.fix_eq F β
  refine ⟨f, fun β => ?_⟩
  induction β using WellFoundedLT.induction with
  | ind β IH =>
    have hag : ∀ γ < β, (fun γ => if _hγ : γ < β then f γ else d) γ = f γ :=
      fun γ hγ => dif_pos hγ
    have h : ∃ s, G β (fun γ => if _hγ : γ < β then f γ else d) s := by
      apply hex
      intro γ hγ
      have h1 := hcongr γ f (fun γ => if _hγ : γ < β then f γ else d) (f γ)
        (fun ζ hζ => (hag ζ (hζ.trans hγ)).symm) (IH γ hγ)
      rw [← hag γ hγ] at h1
      exact h1
    have h2 : f β = Classical.choose h := (hf β).trans (dif_pos h)
    have h3 := hcongr β _ f _ hag (Classical.choose_spec h)
    rw [← h2] at h3
    exact h3

/-- The first `N` moves `w` are decreasing and Player II has followed `σ`. -/
def Legal {P : Type u} [PartialOrder P] (σ : (ξ : Ordinal.{u}) → (Iio ξ → P) → P)
    (N : Ordinal.{u}) (w : Ordinal.{u} → P) : Prop :=
  (∀ η < N, ∀ ζ < η, w η ≤ w ζ) ∧
    ∀ η < N, StageII η → w η = σ η (fun ζ => w ζ)

theorem legal_step {P : Type u} [PartialOrder P] {σ : (ξ : Ordinal.{u}) → (Iio ξ → P) → P}
    {N : Ordinal.{u}} {w : Ordinal.{u} → P} {x : P} (h : Legal σ N w)
    (hx : ∀ ζ < N, x ≤ w ζ) (hs : StageII N → x = σ N (fun ζ => w ζ)) :
    Legal σ (N + 1) (fun ξ => if ξ < N then w ξ else x) := by
  have hfun : ∀ η ≤ N, (fun ζ : Iio η => if (ζ : Ordinal.{u}) < N then w ζ else x) =
      fun ζ : Iio η => w ζ := by
    intro η hη
    funext ζ
    have h1 : (ζ : Ordinal.{u}) < η := ζ.2
    exact if_pos (h1.trans_le hη)
  constructor
  · intro η hη ζ hζ
    show (if η < N then w η else x) ≤ (if ζ < N then w ζ else x)
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.1 hη) with h1 | h1
    · rw [if_pos h1, if_pos (hζ.trans h1)]
      exact h.1 η h1 ζ hζ
    · rw [h1] at hζ ⊢
      rw [if_neg (lt_irrefl N), if_pos hζ]
      exact hx ζ hζ
  · intro η hη hII
    show (if η < N then w η else x) =
      σ η (fun ζ : Iio η => if (ζ : Ordinal.{u}) < N then w ζ else x)
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.1 hη) with h1 | h1
    · rw [hfun η h1.le, if_pos h1]
      exact h.2 η h1 hII
    · rw [h1] at hII ⊢
      rw [hfun N le_rfl, if_neg (lt_irrefl N)]
      exact hs hII

theorem stageII_nat (m : ℕ) : StageII (m : Ordinal.{u}) → Odd m := by
  rintro ⟨l, n, h, ⟨hl, ho⟩ | ⟨hl, _⟩⟩
  · rw [hl, zero_add] at h
    have h' : m = n := Nat.cast_injective h
    rw [h']
    exact ho
  · have h1 : Ordinal.omega0 ≤ l + (n : Ordinal.{u}) :=
      (Ordinal.omega0_le_of_isSuccLimit hl).trans le_self_add
    rw [← h] at h1
    exact absurd (Ordinal.natCast_lt_omega0 m) (not_lt.2 h1)

theorem extend_aux {P : Type u} [PartialOrder P]
    {σ : (ξ : Ordinal.{u}) → (Iio ξ → P) → P} (hσ : WinsII (Ordinal.omega0 + 1) P σ)
    (N : Ordinal.{u}) (w : Ordinal.{u} → P) (hw : Legal σ N w) (q : P)
    (hq : ∀ ζ < N, q ≤ w ζ) (hstage : ¬ StageII N) (hstage1 : StageII (N + 1))
    (hlt : N + 1 < Ordinal.omega0 + 1) :
    ∃ w' : Ordinal.{u} → P, Legal σ (N + 1 + 1) w' ∧ (∀ ζ < N, w' ζ = w ζ) ∧ w' N = q := by
  have h1 := legal_step (x := q) hw hq (fun hs => absurd hs hstage)
  have hx := hσ (fun ξ => if ξ < N then w ξ else q) (N + 1) hlt hstage1 h1.1 h1.2
  have h2 := legal_step h1 hx (fun _ => rfl)
  have hNN : N < N + 1 := Order.lt_add_one_iff.2 le_rfl
  refine ⟨_, h2, ?_, ?_⟩
  · intro ζ hζ
    show (if ζ < N + 1 then (if ζ < N then w ζ else q) else _) = w ζ
    rw [if_pos (hζ.trans hNN), if_pos hζ]
  · show (if N < N + 1 then (if N < N then w N else q) else _) = q
    rw [if_pos hNN, if_neg (lt_irrefl N)]

theorem extend {P : Type u} [PartialOrder P] {σ : (ξ : Ordinal.{u}) → (Iio ξ → P) → P}
    (hσ : WinsII (Ordinal.omega0 + 1) P σ) (m : ℕ) (w : Ordinal.{u} → P)
    (hw : Legal σ ((2 * m : ℕ) : Ordinal.{u}) w) (q : P)
    (hq : ∀ ζ < ((2 * m : ℕ) : Ordinal.{u}), q ≤ w ζ) :
    ∃ w' : Ordinal.{u} → P, Legal σ ((2 * (m + 1) : ℕ) : Ordinal.{u}) w' ∧
      (∀ ζ < ((2 * m : ℕ) : Ordinal.{u}), w' ζ = w ζ) ∧
      w' ((2 * m : ℕ) : Ordinal.{u}) = q := by
  have hN1 : ((2 * m + 1 : ℕ) : Ordinal.{u}) = ((2 * m : ℕ) : Ordinal.{u}) + 1 :=
    Nat.cast_succ _
  have hN2 : ((2 * (m + 1) : ℕ) : Ordinal.{u}) = ((2 * m : ℕ) : Ordinal.{u}) + 1 + 1 := by
    have h : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h, Nat.cast_succ, hN1]
  rw [hN2]
  refine extend_aux hσ _ w hw q hq ?_ ?_ ?_
  · exact fun hs => Nat.not_odd_iff_even.2 (even_two_mul m) (stageII_nat _ hs)
  · exact ⟨0, 2 * m + 1, by rw [zero_add, hN1], Or.inl ⟨rfl, ⟨m, rfl⟩⟩⟩
  · rw [← hN1]
    exact (Ordinal.natCast_lt_omega0 _).trans (Order.lt_add_one_iff.2 le_rfl)

/-- The last move of Player I in a stored finite play. -/
def topS {P : Type u} (s : (Ordinal.{u} → P) × ℕ) : P := s.1 ((2 * s.2 : ℕ) : Ordinal.{u})

/-- The answer of Player II to it. -/
def repS {P : Type u} (s : (Ordinal.{u} → P) × ℕ) : P := s.1 ((2 * s.2 + 1 : ℕ) : Ordinal.{u})

theorem rep_le {P : Type u} [PartialOrder P] {σ : (ξ : Ordinal.{u}) → (Iio ξ → P) → P}
    {s : (Ordinal.{u} → P) × ℕ} (hs : Legal σ ((2 * (s.2 + 1) : ℕ) : Ordinal.{u}) s.1)
    {ζ : Ordinal.{u}} (hζ : ζ < ((2 * (s.2 + 1) : ℕ) : Ordinal.{u})) : repS s ≤ s.1 ζ := by
  obtain ⟨k, rfl, hk⟩ := nat_of_lt hζ
  show s.1 ((2 * s.2 + 1 : ℕ) : Ordinal.{u}) ≤ s.1 (k : Ordinal.{u})
  rcases Nat.lt_or_ge k (2 * s.2 + 1) with h | h
  · exact hs.1 _ (Nat.cast_lt.2 (by omega)) _ (Nat.cast_lt.2 h)
  · have h' : k = 2 * s.2 + 1 := by omega
    rw [h']

theorem rep_le_top {P : Type u} [PartialOrder P] {σ : (ξ : Ordinal.{u}) → (Iio ξ → P) → P}
    {s : (Ordinal.{u} → P) × ℕ} (hs : Legal σ ((2 * (s.2 + 1) : ℕ) : Ordinal.{u}) s.1) :
    repS s ≤ topS s :=
  rep_le hs (Nat.cast_lt.2 (by omega))

/-- A branch cofinal in a countable limit ordinal. -/
theorem exists_branch {par : Ordinal.{u} → Ordinal.{u}}
    (hpar : ∀ β, Order.IsSuccLimit β → β < (Cardinal.aleph 1).ord →
      ∀ δ < β, ∀ γ < β, ∃ x, γ < x ∧ δ < x ∧ x < β ∧ par x = δ)
    {β : Ordinal.{u}} (hlim : Order.IsSuccLimit β) (hβ : β < (Cardinal.aleph 1).ord) :
    ∃ b : ℕ → Ordinal.{u}, (∀ n, b n < β) ∧ (∀ n, par (b (n + 1)) = b n) ∧
      (∀ n, b n < b (n + 1)) ∧ ∀ γ < β, ∃ n, γ < b n := by
  obtain ⟨c, hc, hcs⟩ := exists_enum (lt_omega_one.1 hβ) (pos_of_limit hlim)
  have step : ∀ (x : {x : Ordinal.{u} // x < β}) (n : ℕ), ∃ y : {x : Ordinal.{u} // x < β},
      c n < y.1 ∧ x.1 < y.1 ∧ par y.1 = x.1 := by
    intro x n
    obtain ⟨y, h1, h2, h3, h4⟩ := hpar β hlim hβ x.1 x.2 (c n) (hc n)
    exact ⟨⟨y, h3⟩, h1, h2, h4⟩
  choose nx hnx using step
  let b : ℕ → {x : Ordinal.{u} // x < β} :=
    fun n => Nat.rec (motive := fun _ => {x : Ordinal.{u} // x < β}) ⟨0, pos_of_limit hlim⟩ (fun k x => nx x k) n
  have hb : ∀ n, b (n + 1) = nx (b n) n := fun _ => rfl
  refine ⟨fun n => (b n).1, fun n => (b n).2, ?_, ?_, ?_⟩
  · intro n
    show par (b (n + 1)).1 = (b n).1
    rw [hb n]
    exact (hnx (b n) n).2.2
  · intro n
    show (b n).1 < (b (n + 1)).1
    rw [hb n]
    exact (hnx (b n) n).2.1
  · intro γ hγ
    obtain ⟨n, hn⟩ := hcs γ hγ
    refine ⟨n + 1, ?_⟩
    show γ < (b (n + 1)).1
    rw [hb n, ← hn]
    exact (hnx (b n) n).1

/-- The limit step: along a cofinal branch the stored plays fit together to a play of length
`ω`, and the answer of `σ` at stage `ω` is below everything constructed so far. -/
theorem limit_case {P : Type u} [PartialOrder P] {σ : (ξ : Ordinal.{u}) → (Iio ξ → P) → P}
    (hσ : WinsII (Ordinal.omega0 + 1) P σ) {par : Ordinal.{u} → Ordinal.{u}}
    (hpar : ∀ β, Order.IsSuccLimit β → β < (Cardinal.aleph 1).ord →
      ∀ δ < β, ∀ γ < β, ∃ x, γ < x ∧ δ < x ∧ x < β ∧ par x = δ)
    {β : Ordinal.{u}} (hlim : Order.IsSuccLimit β) (hβ : β < (Cardinal.aleph 1).ord)
    (g : Ordinal.{u} → (Ordinal.{u} → P) × ℕ)
    (hL : ∀ γ < β, Legal σ ((2 * ((g γ).2 + 1) : ℕ) : Ordinal.{u}) (g γ).1)
    (hT : ∀ γ < β, ∀ δ < γ, topS (g γ) ≤ repS (g δ))
    (hE : ∀ γ < β, par γ < γ → (g γ).2 = (g (par γ)).2 + 1 ∧
      ∀ ζ < ((2 * ((g (par γ)).2 + 1) : ℕ) : Ordinal.{u}), (g γ).1 ζ = (g (par γ)).1 ζ) :
    ∃ q : P, ∀ γ < β, q ≤ repS (g γ) := by
  obtain ⟨b, hbβ, hbp, hbs, hbc⟩ := exists_branch hpar hlim hβ
  have hstep : ∀ n, (g (b (n + 1))).2 = (g (b n)).2 + 1 ∧
      ∀ ζ < ((2 * ((g (b n)).2 + 1) : ℕ) : Ordinal.{u}),
        (g (b (n + 1))).1 ζ = (g (b n)).1 ζ := by
    intro n
    have h1 : par (b (n + 1)) < b (n + 1) := by
      rw [hbp n]
      exact hbs n
    have h2 := hE (b (n + 1)) (hbβ (n + 1)) h1
    rw [hbp n] at h2
    exact h2
  have hadd : ∀ n k, (g (b (n + k))).2 = (g (b n)).2 + k := by
    intro n k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 := (hstep (n + k)).1
      have h2 : (g (b (n + (k + 1)))).2 = (g (b (n + k + 1))).2 := rfl
      omega
  have hge : ∀ n, n ≤ (g (b n)).2 := by
    intro n
    have h1 := hadd 0 n
    rw [Nat.zero_add] at h1
    omega
  have hagree : ∀ n k, ∀ i : ℕ, i < 2 * ((g (b n)).2 + 1) →
      (g (b (n + k))).1 (i : Ordinal.{u}) = (g (b n)).1 (i : Ordinal.{u}) := by
    intro n k i hi
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 := hadd n k
      have h2 := (hstep (n + k)).2 (i : Ordinal.{u}) (Nat.cast_lt.2 (by omega))
      exact h2.trans ih
  obtain ⟨W, hW⟩ : ∃ W : Ordinal.{u} → P, ∀ i : ℕ,
      W (i : Ordinal.{u}) = (g (b i)).1 (i : Ordinal.{u}) := by
    refine ⟨fun ζ => (g (b (Cardinal.toNat ζ.card))).1 ζ, ?_⟩
    intro i
    show (g (b (Cardinal.toNat (i : Ordinal.{u}).card))).1 (i : Ordinal.{u}) = _
    rw [Ordinal.card_nat, Cardinal.toNat_natCast]
  have hWn : ∀ n i : ℕ, i < 2 * ((g (b n)).2 + 1) →
      W (i : Ordinal.{u}) = (g (b n)).1 (i : Ordinal.{u}) := by
    intro n i hi
    rw [hW i]
    rcases le_total n i with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hagree n k (n + k) hi
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have h1 := hge i
      exact (hagree i k i (by omega)).symm
  have hWL : Legal σ Ordinal.omega0 W := by
    constructor
    · intro η hη ζ hζ
      obtain ⟨i, rfl⟩ := Ordinal.lt_omega0.1 hη
      obtain ⟨j, rfl, hj⟩ := nat_of_lt hζ
      have h1 := hge i
      rw [hWn i i (by omega), hWn i j (by omega)]
      exact (hL (b i) (hbβ i)).1 _ (Nat.cast_lt.2 (by omega)) _ hζ
    · intro η hη hII
      obtain ⟨i, rfl⟩ := Ordinal.lt_omega0.1 hη
      have h1 := hge i
      have h2 : (fun ζ : Iio (i : Ordinal.{u}) => W ζ) =
          fun ζ : Iio (i : Ordinal.{u}) => (g (b i)).1 ζ := by
        funext ζ
        have h3 : (ζ : Ordinal.{u}) < (i : Ordinal.{u}) := ζ.2
        obtain ⟨j, hj, hji⟩ := nat_of_lt h3
        rw [hj]
        exact hWn i j (by omega)
      rw [h2, hWn i i (by omega)]
      exact (hL (b i) (hbβ i)).2 _ (Nat.cast_lt.2 (by omega)) hII
  have hII : StageII Ordinal.omega0.{u} :=
    ⟨Ordinal.omega0, 0, by simp, Or.inr ⟨Ordinal.isSuccLimit_omega0, ⟨0, rfl⟩⟩⟩
  have hq := hσ W Ordinal.omega0 (Order.lt_add_one_iff.2 le_rfl) hII hWL.1 hWL.2
  refine ⟨σ Ordinal.omega0 (fun ζ => W ζ), fun γ hγ => ?_⟩
  obtain ⟨n, hn⟩ := hbc γ hγ
  have h1 := hq _ (Ordinal.natCast_lt_omega0 (2 * (g (b n)).2 + 1))
  rw [hWn n (2 * (g (b n)).2 + 1) (by omega)] at h1
  have h2 : repS (g (b n)) ≤ topS (g (b n)) := rep_le_top (hL (b n) (hbβ n))
  exact (h1.trans h2).trans (hT (b n) (hbβ n) γ hn)

theorem question_aleph_one : Question.{u} (Cardinal.aleph 1) := by
  classical
  intro P _ hP Q _ hQ
  rintro ⟨p₀, D, hD⟩
  have hωω : Ordinal.omega0.{u} + 1 < (Cardinal.aleph 1).ord := by
    have h1 : Order.IsSuccLimit (Cardinal.aleph.{u} 1).ord :=
      Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
    apply h1.add_one_lt
    rw [lt_omega_one, Ordinal.card_omega0]
  obtain ⟨σ, hσ⟩ := hP _ hωω
  obtain ⟨par, hpar⟩ := exists_parent.{u}
  haveI : Nonempty ((Ordinal.{u} → P) × ℕ) := ⟨(fun _ => p₀, 0)⟩
  obtain ⟨f, hf⟩ := exists_rec (S := (Ordinal.{u} → P) × ℕ)
    (fun β g s => β < (Cardinal.aleph 1).ord →
      Legal σ ((2 * (s.2 + 1) : ℕ) : Ordinal.{u}) s.1 ∧ topS s ≤ p₀ ∧
      (∀ γ < β, topS s ≤ repS (g γ)) ∧ (∃ a, D β (topS s) a) ∧
      (par β < β → s.2 = (g (par β)).2 + 1 ∧
        ∀ ζ < ((2 * ((g (par β)).2 + 1) : ℕ) : Ordinal.{u}), s.1 ζ = (g (par β)).1 ζ))
    (by
      intro β g g' s hgg hs hβ
      obtain ⟨h1, h2, h3, h4, h5⟩ := hs hβ
      refine ⟨h1, h2, ?_, h4, ?_⟩
      · intro γ hγ
        rw [← hgg γ hγ]
        exact h3 γ hγ
      · intro hp
        rw [← hgg _ hp]
        exact h5 hp)
    (by
      intro β g IH
      by_cases hβ : β < (Cardinal.aleph 1).ord
      swap
      · exact ⟨(fun _ => p₀, 0), fun h => absurd h hβ⟩
      have IH' := fun γ (hγ : γ < β) => IH γ hγ (hγ.trans hβ)
      have hq₀ : ∃ q₀ ≤ p₀, ∀ γ < β, q₀ ≤ repS (g γ) := by
        rcases Ordinal.zero_or_succ_or_isSuccLimit β with h | ⟨δ, h⟩ | h
        · refine ⟨p₀, le_rfl, ?_⟩
          intro γ hγ
          rw [h] at hγ
          exact absurd hγ (not_lt.2 bot_le)
        · have hδ : δ < β := lt_of_lt_of_eq (Order.lt_succ δ) h
          have h1 : repS (g δ) ≤ topS (g δ) := rep_le_top (IH' δ hδ).1
          refine ⟨repS (g δ), h1.trans (IH' δ hδ).2.1, ?_⟩
          intro γ hγ
          have hγδ : γ ≤ δ := by
            rw [← h] at hγ
            exact Order.lt_succ_iff.1 hγ
          rcases eq_or_lt_of_le hγδ with h2 | h2
          · rw [h2]
          · exact h1.trans ((IH' δ hδ).2.2.1 γ h2)
        · obtain ⟨q, hq⟩ := limit_case hσ hpar h hβ g (fun γ hγ => (IH' γ hγ).1)
            (fun γ hγ => (IH' γ hγ).2.2.1) (fun γ hγ => (IH' γ hγ).2.2.2.2)
          have h0 : 0 < β := pos_of_limit h
          exact ⟨q, (hq 0 h0).trans ((rep_le_top (IH' 0 h0).1).trans (IH' 0 h0).2.1), hq⟩
      obtain ⟨q₀, hq₀p, hq₀⟩ := hq₀
      obtain ⟨q, hqq, a, ha⟩ := hD.dense β hβ q₀ hq₀p
      by_cases hp : par β < β
      · have hL := (IH' _ hp).1
        obtain ⟨w, hw, hag, hwq⟩ := extend hσ ((g (par β)).2 + 1) (g (par β)).1 hL q
          (fun ζ hζ => (hqq.trans (hq₀ _ hp)).trans (rep_le hL hζ))
        refine ⟨(w, (g (par β)).2 + 1), fun _ => ?_⟩
        have ht : topS (w, (g (par β)).2 + 1) = q := hwq
        rw [ht]
        exact ⟨hw, hqq.trans hq₀p, fun γ hγ => hqq.trans (hq₀ γ hγ), ⟨a, ha⟩, fun _ => ⟨rfl, hag⟩⟩
      · have hvac : ∀ ζ : Ordinal.{u}, ¬ ζ < ((2 * 0 : ℕ) : Ordinal.{u}) := by
          intro ζ
          simp
        obtain ⟨w, hw, _, hwq⟩ := extend hσ 0 (fun _ => q)
          ⟨fun η hη => absurd hη (hvac η), fun η hη => absurd hη (hvac η)⟩ q
          (fun ζ hζ => absurd hζ (hvac ζ))
        refine ⟨(w, 0), fun _ => ?_⟩
        have ht : topS (w, 0) = q := hwq
        rw [ht]
        exact ⟨hw, hqq.trans hq₀p, fun γ hγ => hqq.trans (hq₀ γ hγ), ⟨a, ha⟩,
          fun h => absurd h hp⟩)
  have h0 : 0 < (Cardinal.aleph.{u} 1).ord :=
    lt_of_le_of_lt bot_le hωω
  obtain ⟨a₀, _⟩ := (hf 0 h0).2.2.2.1
  have hch : ∀ ξ : Ordinal.{u}, ∃ a : Q, ξ < (Cardinal.aleph 1).ord → D ξ (topS (f ξ)) a := by
    intro ξ
    by_cases hξ : ξ < (Cardinal.aleph 1).ord
    · obtain ⟨a, ha⟩ := (hf ξ hξ).2.2.2.1
      exact ⟨a, fun _ => ha⟩
    · exact ⟨a₀, fun h => absurd h hξ⟩
  choose A hA using hch
  have hinc : ∀ ξ η : Ordinal.{u}, ξ < η → η < (Cardinal.aleph 1).ord →
      Incompatible (A ξ) (A η) := by
    intro ξ η hξη hη
    have hξ := hξη.trans hη
    have h1 : topS (f η) ≤ topS (f ξ) :=
      ((hf η hη).2.2.1 ξ hξη).trans (rep_le_top (hf ξ hξ).1)
    exact hD.incompatible ξ hξ η hη (ne_of_lt hξη) (topS (f η)) _ _
      (hD.mono ξ hξ _ _ _ h1 (hA ξ hξ)) (hA η hη)
  refine hQ ⟨A, ?_⟩
  intro ξ hξ η hη hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hinc ξ η h hη
  · rintro ⟨s, hs, hs'⟩
    exact hinc η ξ h hξ ⟨s, hs', hs⟩

theorem main_proof : Question.{u} (Cardinal.aleph 1) ∧
    ∀ κ : Cardinal.{u}, IsMahlo κ → ¬ Question κ :=
  ⟨question_aleph_one, fun _ h => not_question_mahlo h⟩

end OMA.mo_348999_proof

theorem OMA.solution : type_of% @OMA.S_mo_348999.main := @OMA.mo_348999_proof.main_proof
