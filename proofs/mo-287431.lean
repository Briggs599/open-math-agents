import OMAStatements.S_mo_287431
import Mathlib

namespace OMA.LaverOrd

open OMA.S_mo_287431

variable {I X : Type}

theorem um {α : Type} (U : Ultrafilter α) {s t : Set α} (h : s ∈ U) (hst : s ⊆ t) : t ∈ U :=
  Ultrafilter.mem_coe.1 (Filter.mem_of_superset (Ultrafilter.mem_coe.2 h) hst)

theorem uu {α : Type} (U : Ultrafilter α) : (Set.univ : Set α) ∈ U :=
  Ultrafilter.mem_coe.1 Filter.univ_mem

theorem walk_mono {E F : Edges I X} (h : ∀ i j, E i j ⊆ F i j) :
    ∀ (w : List (I × I)) (x y : X), walk E w x y → walk F w x y := by
  intro w
  induction w with
  | nil => exact fun x y hw => hw
  | cons a w ih =>
    intro x y hw
    obtain ⟨z, h1, h2⟩ := hw
    exact ⟨z, h _ _ h1, ih z y h2⟩

theorem walk_append {E : Edges I X} :
    ∀ (w v : List (I × I)) (x y z : X), walk E w x y → walk E v y z → walk E (w ++ v) x z := by
  intro w v
  induction w with
  | nil =>
    intro x y z h1 h2
    have h3 : x = y := h1
    rw [h3]
    exact h2
  | cons a w ih =>
    intro x y z h1 h2
    obtain ⟨u, h3, h4⟩ := h1
    exact ⟨u, h3, ih u y z h4 h2⟩

theorem walk_lt {A : X → X → Prop} (hA : strict A) {E : Edges I X} {r : I → I → Prop}
    (hE : ∀ i j, r i j → ∀ x y : X, (x, y) ∈ E i j → A x y) :
    ∀ (w : List (I × I)) (x y : X), w ≠ [] → (∀ a ∈ w, r a.1 a.2) → walk E w x y → A x y := by
  intro w
  induction w with
  | nil => exact fun x y h => absurd rfl h
  | cons a w ih =>
    intro x y _ hr hw
    obtain ⟨z, h1, h2⟩ := hw
    have h3 : A x z := hE a.1 a.2 (hr a List.mem_cons_self) x z h1
    by_cases hn : w = []
    · subst hn
      have h4 : z = y := h2
      rw [← h4]
      exact h3
    · exact hA.2.1 x z y h3 (ih z y hn (fun b hb => hr b (List.mem_cons_of_mem a hb)) h2)

theorem induced_not {D : DataSet I X} {r : I → I → Prop} (h : induced D r) :
    ¬ obstruction D r := by
  rintro ⟨w, hw, hr, hob⟩
  obtain ⟨A, hA, hD⟩ := h
  have hE : ∀ i j, {p : X × X | r i j → A p.1 p.2} ∈ D i j := by
    intro i j
    by_cases hij : r i j
    · exact um (D i j) (hD i j hij) (fun p hp _ => hp)
    · exact um (D i j) (uu (D i j)) (fun p _ h' => absurd h' hij)
  obtain ⟨x, hx⟩ := hob (fun i j => {p : X × X | r i j → A p.1 p.2}) hE
  exact hA.1 x (walk_lt hA (r := r) (E := fun i j => {p : X × X | r i j → A p.1 p.2}) (fun i j hij x y hp => hp hij) w x x hw hr hx)

theorem not_induced [Countable I] {D : DataSet I X}
    (hD : ∀ i j, CountableInterFilter (D i j : Filter (X × X))) {r : I → I → Prop}
    (hn : ¬ obstruction D r) : induced D r := by
  have h : ∀ w : List (I × I), ∃ E : Edges I X, (∀ i j, E i j ∈ D i j) ∧
      (w ≠ [] → (∀ a ∈ w, r a.1 a.2) → ∀ x, ¬ walk E w x x) := by
    intro w
    by_cases hw : w ≠ [] ∧ ∀ a ∈ w, r a.1 a.2
    · by_contra hc
      apply hn
      refine ⟨w, hw.1, hw.2, fun E hE => ?_⟩
      by_contra hx
      exact hc ⟨E, hE, fun _ _ x hxx => hx ⟨x, hxx⟩⟩
    · exact ⟨fun _ _ => Set.univ, fun i j => uu (D i j), fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose E hE hw using h
  let F : Edges I X := fun i j => ⋂ w : List (I × I), E w i j
  have hF : ∀ i j, F i j ∈ D i j := by
    intro i j
    haveI := hD i j
    have h1 : (⋂ w : List (I × I), E w i j) ∈ (D i j : Filter (X × X)) :=
      countable_iInter_mem.2 fun w => Ultrafilter.mem_coe.2 (hE w i j)
    exact Ultrafilter.mem_coe.1 h1
  let G : X → X → Prop := fun x y =>
    ∃ w : List (I × I), w ≠ [] ∧ (∀ a ∈ w, r a.1 a.2) ∧ walk F w x y
  have Girr : ∀ x, ¬ G x x := by
    rintro x ⟨w, h1, h2, h3⟩
    exact hw w h1 h2 x (walk_mono (E := F) (fun i j => Set.iInter_subset (fun w => E w i j) w) w x x h3)
  have Gtr : ∀ x y z, G x y → G y z → G x z := by
    rintro x y z ⟨w, h1, h2, h3⟩ ⟨v, h4, h5, h6⟩
    refine ⟨w ++ v, ?_, ?_, walk_append w v x y z h3 h6⟩
    · intro h7
      exact h1 (List.append_eq_nil_iff.1 h7).1
    · intro a ha
      rcases List.mem_append.1 ha with h7 | h7
      · exact h2 a h7
      · exact h5 a h7
  haveI hpo : IsPartialOrder X (fun x y => x = y ∨ G x y) :=
    { refl := fun x => Or.inl rfl
      trans := by
        intro x y z h1 h2
        rcases h1 with h1 | h1
        · rw [h1]
          exact h2
        · rcases h2 with h2 | h2
          · rw [← h2]
            exact Or.inr h1
          · exact Or.inr (Gtr x y z h1 h2)
      antisymm := by
        intro x y h1 h2
        rcases h1 with h1 | h1
        · exact h1
        · rcases h2 with h2 | h2
          · exact h2.symm
          · exact absurd (Gtr x y x h1 h2) (Girr x) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder (fun x y => x = y ∨ G x y)
  haveI := hs
  have st : ∀ x y z, s x y → s y z → s x z := fun x y z h1 h2 => _root_.trans h1 h2
  have sa : ∀ x y, s x y → s y x → x = y := fun x y h1 h2 => _root_.antisymm h1 h2
  have so : ∀ x y, s x y ∨ s y x := fun x y => Std.Total.total x y
  refine ⟨fun x y => s x y ∧ x ≠ y, ⟨fun x h1 => h1.2 rfl, ?_, ?_⟩, ?_⟩
  · intro x y z h1 h2
    refine ⟨st x y z h1.1 h2.1, fun h3 => ?_⟩
    apply h1.2
    apply sa x y h1.1
    rw [h3]
    exact h2.1
  · intro x y hxy
    rcases so x y with h1 | h1
    · exact Or.inl ⟨h1, hxy⟩
    · exact Or.inr ⟨h1, fun h2 => hxy h2.symm⟩
  · intro i j hij
    refine um (D i j) (hF i j) fun p hp => ?_
    have h1 : G p.1 p.2 := by
      refine ⟨[(i, j)], List.cons_ne_nil _ _, ?_, ⟨p.2, hp, rfl⟩⟩
      intro a ha
      rw [List.mem_singleton.1 ha]
      exact hij
    refine ⟨hrs p.1 p.2 (Or.inr h1), fun h2 => ?_⟩
    apply Girr p.1
    have h3 := h1
    rw [← h2] at h3
    exact h3

theorem flip_strict [LinearOrder I] (c : I → I → ℕ)
    (hc : ∀ i j k, i < j → j < k → c i k = c i j ∨ c i k = c j k) (S : Set ℕ) :
    strict (flipBy c S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
  · intro x y z h1 h2
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · refine Or.inl ⟨lt_trans a1 b1, ?_⟩
        rcases hc x y z a1 b1 with e | e
        · rw [e]
          exact a2
        · rw [e]
          exact b2
      · rcases lt_trichotomy x z with h | h | h
        · rcases hc x z y h b1 with e | e
          · rw [e] at a2
            exact Or.inl ⟨h, a2⟩
          · rw [e] at a2
            exact absurd b2 a2
        · rw [← h] at b2
          exact absurd b2 a2
        · rcases hc z x y h a1 with e | e
          · rw [e] at b2
            exact Or.inr ⟨h, b2⟩
          · rw [e] at b2
            exact absurd b2 a2
    · rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · rcases lt_trichotomy x z with h | h | h
        · rcases hc y x z a1 h with e | e
          · rw [e] at b2
            exact absurd a2 b2
          · rw [e] at b2
            exact Or.inl ⟨h, b2⟩
        · rw [← h] at b2
          exact absurd a2 b2
        · rcases hc y z x b1 h with e | e
          · rw [e] at a2
            exact absurd a2 b2
          · rw [e] at a2
            exact Or.inr ⟨h, a2⟩
      · refine Or.inr ⟨lt_trans b1 a1, ?_⟩
        rcases hc z y x b1 a1 with e | e
        · rw [e]
          exact b2
        · rw [e]
          exact a2
  · intro x y hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · by_cases hS : c x y ∈ S
      · exact Or.inr (Or.inr ⟨h, hS⟩)
      · exact Or.inl (Or.inl ⟨h, hS⟩)
    · by_cases hS : c y x ∈ S
      · exact Or.inl (Or.inr ⟨h, hS⟩)
      · exact Or.inr (Or.inl ⟨h, hS⟩)

theorem flip_induced [LinearOrder I] [LinearOrder X] {D : DataSet I X}
    (hD : ∀ i j, i ≠ j → D j i = (D i j).map Prod.swap) {t : X → ℕ} {c : I → I → ℕ}
    (hc : ∀ i j, i < j → {p : X × X | p.1 < p.2 ∧ t p.1 = c i j} ∈ D i j) (S : Set ℕ) :
    induced D (flipBy c S) := by
  refine ⟨flipBy (fun x _ => t x) S, flip_strict _ (fun _ _ _ _ _ => Or.inl rfl) S, ?_⟩
  intro i j h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine um (D i j) (hc i j h1) fun p hp => Or.inl ⟨hp.1, ?_⟩
    show t p.1 ∉ S
    rw [hp.2]
    exact h2
  · rw [hD j i (ne_of_lt h1), Ultrafilter.mem_map]
    refine um (D j i) (hc j i h1) fun p hp => ?_
    show flipBy (fun x _ => t x) S p.2 p.1
    refine Or.inr ⟨hp.1, ?_⟩
    show t p.1 ∈ S
    rw [hp.2]
    exact h2

theorem flip_sub [LinearOrder I] {c : I → I → ℕ} {S S' : Set ℕ} (hS : S ⊆ used c)
    (e : flipBy c S = flipBy c S') : S ⊆ S' := by
  intro v hv
  obtain ⟨i, j, hij, hv'⟩ := hS hv
  have h : flipBy c S j i := Or.inr ⟨hij, by rw [hv']; exact hv⟩
  rw [e] at h
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact absurd h1 (lt_asymm hij)
  · rw [hv'] at h2
    exact h2

end OMA.LaverOrd

theorem OMA.solution : type_of% @OMA.S_mo_287431.main := by
  intro n X _ D hD
  refine ⟨fun r _ => ⟨OMA.LaverOrd.induced_not, OMA.LaverOrd.not_induced hD.1⟩, ?_⟩
  intro t c hc
  refine ⟨fun S => ⟨OMA.LaverOrd.flip_strict c hc.1 S,
    OMA.LaverOrd.flip_induced hD.2 hc.2 S⟩, ?_⟩
  intro S hS S' hS' e
  exact Set.Subset.antisymm (OMA.LaverOrd.flip_sub hS e) (OMA.LaverOrd.flip_sub hS' e.symm)
