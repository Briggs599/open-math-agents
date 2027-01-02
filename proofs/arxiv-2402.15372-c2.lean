import OMAStatements.S_arxiv_2402_15372_c2
import Mathlib

namespace P15372

open OMA.S_arxiv_2402_15372_c2
open Finset

section cells

variable {N : ℕ}

def cnt (s : Finset (Fin N)) (t : ℕ) : ℕ := (s.filter fun x => x.val < t).card

theorem cnt_mono (s : Finset (Fin N)) {t t' : ℕ} (h : t ≤ t') : cnt s t ≤ cnt s t' := by
  unfold cnt
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

theorem cnt_lt (s : Finset (Fin N)) {x : Fin N} (hx : x ∈ s) {t t' : ℕ} (h1 : t ≤ x.val)
    (h2 : x.val < t') : cnt s t < cnt s t' := by
  unfold cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, Finset.mem_filter.2 ⟨hx, h2⟩, fun h => ?_⟩
    have := (Finset.mem_filter.1 h).2
    omega
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    have := hy.2
    exact ⟨hy.1, by omega⟩

theorem card_lt (t : ℕ) (h : t ≤ N) : (univ.filter fun x : Fin N => x.val < t).card = t := by
  rw [Fin.card_filter_val_lt]
  exact Nat.min_eq_right h

theorem cnt_add (s : Finset (Fin N)) {t : ℕ} (h : t ≤ N) : cnt sᶜ t + cnt s t = t := by
  have h1 := card_lt (N := N) t h
  have h2 : cnt s t + cnt sᶜ t = (univ.filter fun x : Fin N => x.val < t).card := by
    unfold cnt
    rw [← Finset.card_union_of_disjoint]
    · apply congrArg Finset.card
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      tauto
    · rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_compl.1 (Finset.mem_filter.1 hy).1) (Finset.mem_filter.1 hx).1
  omega

theorem cnt_zero (s : Finset (Fin N)) : cnt s 0 = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  exact Nat.not_lt_zero _ h

theorem cnt_top (s : Finset (Fin N)) : cnt s N = s.card := by
  unfold cnt
  rw [Finset.filter_true_of_mem]
  intro x _
  exact x.isLt

theorem cnt_le (s : Finset (Fin N)) (t : ℕ) : cnt s t ≤ s.card := Finset.card_filter_le _ _

theorem cnt_enum (s : Finset (Fin N)) {m : ℕ} (h : s.card = m) (t : ℕ) :
    (univ.filter fun k : Fin m => (s.orderEmbOfFin h k).val < t).card = cnt s t := by
  have h1 : s.filter (fun x => x.val < t) =
      (univ.filter fun k : Fin m => (s.orderEmbOfFin h k).val < t).map
        (s.orderEmbOfFin h).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hxt⟩
      have h2 : x ∈ Set.range (s.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      obtain ⟨k, hk⟩ := h2
      refine ⟨k, ?_, hk⟩
      rw [hk]
      exact hxt
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s h k, hk⟩
  unfold cnt
  rw [h1, Finset.card_map]

theorem cnt_enum' (s : Finset (Fin N)) {m : ℕ} (h : s.card = m) (t : ℕ) (p : Fin m → Prop)
    [DecidablePred p] (hp : ∀ k, p k ↔ (s.orderEmbOfFin h k).val < t) :
    (univ.filter p).card = cnt s t := by
  rw [← cnt_enum s h]
  apply congrArg Finset.card
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hp k

theorem enum_lt (s : Finset (Fin N)) {m : ℕ} (h : s.card = m) (k k' : Fin m) :
    (s.orderEmbOfFin h k).val < (s.orderEmbOfFin h k').val ↔ k.val < k'.val :=
  (s.orderEmbOfFin h).lt_iff_lt

theorem cnt_at (s : Finset (Fin N)) {m : ℕ} (h : s.card = m) (k : Fin m) :
    cnt s (s.orderEmbOfFin h k).val = k.val := by
  rw [← cnt_enum s h]
  have h1 : (univ.filter fun k' : Fin m => (s.orderEmbOfFin h k').val < (s.orderEmbOfFin h k).val)
      = univ.filter fun k' : Fin m => k'.val < k.val := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact enum_lt s h k' k
  rw [h1, Fin.card_filter_val_lt]
  exact Nat.min_eq_right k.isLt.le

theorem sum_enum (s : Finset (Fin N)) {m : ℕ} (h : s.card = m) (φ : Fin N → ℕ) :
    ∑ k : Fin m, φ (s.orderEmbOfFin h k) = ∑ x ∈ s, φ x := by
  have h1 : ∑ x ∈ Finset.map (s.orderEmbOfFin h).toEmbedding Finset.univ, φ x = ∑ x ∈ s, φ x := by
    rw [Finset.map_orderEmbOfFin_univ]
  rw [← h1, Finset.sum_map]
  rfl

def H (g : Fin N → ℕ) (t : ℕ) : ℕ := (univ.filter fun j => g j ≤ t).card

def Dyck (g : Fin N → ℕ) : Prop := Monotone g ∧ ∀ j, g j ≤ j.val

theorem H_iff {g : Fin N → ℕ} (hg : Monotone g) (j : Fin N) (t : ℕ) : g j ≤ t ↔ j.val < H g t := by
  constructor
  · intro h
    have h1 : (univ.filter fun x : Fin N => x.val < j.val + 1).card ≤ H g t := by
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      have hx2 := hx.2
      exact ⟨Finset.mem_univ _, le_trans (hg (Fin.le_def.2 (by omega))) h⟩
    rw [card_lt _ j.isLt] at h1
    omega
  · intro h
    by_contra hc
    have h1 : H g t ≤ (univ.filter fun x : Fin N => x.val < j.val).card := by
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hx2
      have h3 : g j ≤ g x := hg (Fin.le_def.2 (by omega))
      have h4 := hx.2
      omega
    rw [card_lt _ j.isLt.le] at h1
    omega

theorem H_le (g : Fin N → ℕ) (t : ℕ) : H g t ≤ N :=
  (Finset.card_le_univ _).trans (Fintype.card_fin N).le

def T (g : Fin N → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => H g (T g r)

theorem T_le (g : Fin N → ℕ) (r : ℕ) : T g r ≤ N := by
  cases r with
  | zero => exact Nat.zero_le _
  | succ r => exact H_le g _

theorem T_grow {g : Fin N → ℕ} (hg : Dyck g) (r : ℕ) : r ≤ N → r ≤ T g r := by
  induction r with
  | zero => intro _; exact Nat.zero_le _
  | succ r ih =>
    intro h
    have h1 := ih (by omega)
    have h2 : g ⟨r, h⟩ ≤ r := hg.2 ⟨r, h⟩
    have h3 : r < H g (T g r) := (H_iff hg.1 ⟨r, h⟩ (T g r)).1 (h2.trans h1)
    exact h3

theorem T_top {g : Fin N → ℕ} (hg : Dyck g) : T g N = N :=
  le_antisymm (T_le g N) (T_grow hg N le_rfl)

def indeg (g : Fin N → ℕ) (j : Fin N) : ℕ := j.val - g j

def outdeg (g : Fin N → ℕ) (i : Fin N) : ℕ :=
  (univ.filter fun j : Fin N => i.val < j.val ∧ g j ≤ i.val).card

theorem outdeg_eq {g : Fin N → ℕ} (hg : Dyck g) (i : Fin N) :
    outdeg g i + (i.val + 1) = H g i.val := by
  have h1 := card_lt (N := N) (i.val + 1) i.isLt
  unfold outdeg H
  rw [← h1, ← Finset.card_union_of_disjoint]
  · apply congrArg Finset.card
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hg.2 x
    omega
  · rw [Finset.disjoint_left]
    intro x hx hy
    have h3 := (Finset.mem_filter.1 hx).2
    have h4 := (Finset.mem_filter.1 hy).2
    omega

def flat (g : Fin N → ℕ) : Finset (Fin N) :=
  univ.filter fun j => ∀ i : Fin N, i.val + 1 = j.val → g i = g j

def free (g : Fin N → ℕ) : Finset (Fin N) :=
  univ.filter fun i => ∀ j : Fin N, g j ≠ i.val + 1

theorem mem_flat {g : Fin N → ℕ} {j : Fin N} :
    j ∈ flat g ↔ ∀ i : Fin N, i.val + 1 = j.val → g i = g j := by
  unfold flat
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem mem_free {g : Fin N → ℕ} {i : Fin N} :
    i ∈ free g ↔ ∀ j : Fin N, g j ≠ i.val + 1 := by
  unfold free
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem cnt_ge {g : Fin N → ℕ} (hg : Dyck g) (m : ℕ) :
    (univ.filter fun i => m ≤ outdeg g i).card = (univ.filter fun j => m ≤ indeg g j).card := by
  have key : ∀ i : Fin N, m ≤ outdeg g i → i.val + m < H g i.val := by
    intro i h
    have := outdeg_eq hg i
    omega
  apply Finset.card_bij (fun (i : Fin N) hi =>
    (⟨i.val + m, lt_of_lt_of_le (key i (Finset.mem_filter.1 hi).2) (H_le g _)⟩ : Fin N))
  · intro i hi
    have h1 := key i (Finset.mem_filter.1 hi).2
    have h2 := (H_iff hg.1 ⟨i.val + m, lt_of_lt_of_le h1 (H_le g _)⟩ i.val).2 h1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show m ≤ (i.val + m) - g ⟨i.val + m, lt_of_lt_of_le h1 (H_le g _)⟩
    omega
  · intro a ha b hb hab
    have h1 : a.val + m = b.val + m := congrArg Fin.val hab
    exact Fin.ext (by omega)
  · intro j hj
    have h1 : m ≤ j.val - g j := (Finset.mem_filter.1 hj).2
    have h2 := hg.2 j
    have h0 := j.isLt
    have h3 : j.val - m < N := by omega
    have h4 := (H_iff hg.1 j (j.val - m)).1 (by omega)
    have h5 : outdeg g ⟨j.val - m, h3⟩ + (j.val - m + 1) = H g (j.val - m) :=
      outdeg_eq hg ⟨j.val - m, h3⟩
    refine ⟨⟨j.val - m, h3⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, Fin.ext ?_⟩
    show j.val - m + m = j.val
    omega

theorem split_card (p q r : Fin N → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h1 : ∀ x, r x ↔ p x ∨ q x) (h2 : ∀ x, p x → ¬ q x) :
    (univ.filter r).card = (univ.filter p).card + (univ.filter q).card := by
  rw [← Finset.card_union_of_disjoint]
  · apply congrArg Finset.card
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h1 x
  · rw [Finset.disjoint_left]
    intro x hx hy
    exact h2 x (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2

theorem cnt_deg {g : Fin N → ℕ} (hg : Dyck g) (m : ℕ) :
    (univ.filter fun i => outdeg g i = m).card = (univ.filter fun j => indeg g j = m).card := by
  have h1 := split_card (fun i => outdeg g i = m) (fun i => m + 1 ≤ outdeg g i)
    (fun i => m ≤ outdeg g i) (fun x => by omega) (fun x h => by omega)
  have h2 := split_card (fun i => indeg g i = m) (fun i => m + 1 ≤ indeg g i)
    (fun i => m ≤ indeg g i) (fun x => by omega) (fun x h => by omega)
  have h3 := cnt_ge hg m
  have h4 := cnt_ge hg (m + 1)
  omega

theorem nonflat_H {g : Fin N → ℕ} (hg : Dyck g) {j : Fin N} (hj : j ∉ flat g) :
    1 ≤ g j ∧ H g (g j - 1) = j.val := by
  rw [mem_flat] at hj
  push_neg at hj
  obtain ⟨i, hi, hne⟩ := hj
  have h1 : g i ≤ g j := hg.1 (Fin.le_def.2 (by omega))
  have h2 := H_iff hg.1 i (g j - 1)
  have h3 := H_iff hg.1 j (g j - 1)
  have h4 : i.val < H g (g j - 1) := h2.1 (by omega)
  have h5 : ¬ j.val < H g (g j - 1) := fun h => by
    have := h3.2 h
    omega
  omega

theorem cnt_non {g : Fin N → ℕ} (hg : Dyck g) (m : ℕ) :
    (univ.filter fun j => j ∉ flat g ∧ indeg g j = m).card =
      (univ.filter fun i => i ∉ free g ∧ outdeg g i = m).card := by
  apply Finset.card_bij (fun (j : Fin N) _ =>
    (⟨g j - 1, lt_of_le_of_lt ((Nat.sub_le _ _).trans (hg.2 j)) j.isLt⟩ : Fin N))
  · intro j hj
    obtain ⟨-, hj1, hj2⟩ := Finset.mem_filter.1 hj
    obtain ⟨h1, h2⟩ := nonflat_H hg hj1
    have h0 : g j - 1 < N := lt_of_le_of_lt ((Nat.sub_le _ _).trans (hg.2 j)) j.isLt
    have h3 : outdeg g ⟨g j - 1, h0⟩ + (g j - 1 + 1) = H g (g j - 1) := outdeg_eq hg ⟨g j - 1, h0⟩
    have h4 : j.val - g j = m := hj2
    have h5 := hg.2 j
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [mem_free]
      intro h
      apply h j
      show g j = g j - 1 + 1
      omega
    · show outdeg g ⟨g j - 1, h0⟩ = m
      omega
  · intro a ha b hb hab
    obtain ⟨-, ha1, -⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, hb1, -⟩ := Finset.mem_filter.1 hb
    have h1 : g a - 1 = g b - 1 := congrArg Fin.val hab
    have h2 := (nonflat_H hg ha1).2
    have h3 := (nonflat_H hg hb1).2
    rw [h1, h3] at h2
    exact Fin.ext h2.symm
  · intro i hi
    obtain ⟨-, hi1, hi2⟩ := Finset.mem_filter.1 hi
    rw [mem_free] at hi1
    push_neg at hi1
    obtain ⟨j, hj⟩ := hi1
    have h1 := outdeg_eq hg i
    have h2 : ¬ j.val < H g i.val := fun h => by
      have := (H_iff hg.1 j i.val).2 h
      omega
    have h3 := j.isLt
    have h4 : H g i.val < N := by omega
    have h5 : g ⟨H g i.val, h4⟩ ≤ g j := hg.1 (Fin.le_def.2 (show H g i.val ≤ j.val by omega))
    have h6 : ¬ g ⟨H g i.val, h4⟩ ≤ i.val := fun h =>
      lt_irrefl _ ((H_iff hg.1 ⟨H g i.val, h4⟩ i.val).1 h)
    have h7 : H g i.val - 1 < N := by omega
    have h8 : g ⟨H g i.val - 1, h7⟩ ≤ i.val :=
      (H_iff hg.1 ⟨H g i.val - 1, h7⟩ i.val).2 (show H g i.val - 1 < H g i.val by omega)
    refine ⟨⟨H g i.val, h4⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, Fin.ext ?_⟩
    · rw [mem_flat]
      intro h
      have h9 := h ⟨H g i.val - 1, h7⟩ (show H g i.val - 1 + 1 = H g i.val by omega)
      omega
    · show H g i.val - g ⟨H g i.val, h4⟩ = m
      omega
    · show g ⟨H g i.val, h4⟩ - 1 = i.val
      omega

theorem cnt_good {g : Fin N → ℕ} (hg : Dyck g) (m : ℕ) :
    (univ.filter fun j => j ∈ flat g ∧ indeg g j = m).card =
      (univ.filter fun i => i ∈ free g ∧ outdeg g i = m).card := by
  have h1 := split_card (fun j => j ∈ flat g ∧ indeg g j = m) (fun j => j ∉ flat g ∧ indeg g j = m)
    (fun j => indeg g j = m) (fun x => by tauto) (fun x h => by tauto)
  have h2 := split_card (fun j => j ∈ free g ∧ outdeg g j = m)
    (fun j => j ∉ free g ∧ outdeg g j = m)
    (fun j => outdeg g j = m) (fun x => by tauto) (fun x h => by tauto)
  have h3 := cnt_deg hg m
  have h4 := cnt_non hg m
  omega

theorem exists_perm (g : Fin N → ℕ) : ∃ σ : Equiv.Perm (Fin N), Dyck g →
    ∀ x ∈ flat g, σ x ∈ free g ∧ outdeg g (σ x) = indeg g x := by
  by_cases hg : Dyck g
  swap
  · exact ⟨Equiv.refl _, fun h => absurd h hg⟩
  let F1 : Fin N → ℕ := fun x => if x ∈ flat g then 2 * indeg g x else 2 * indeg g x + 1
  let F2 : Fin N → ℕ := fun x => if x ∈ free g then 2 * outdeg g x else 2 * outdeg g x + 1
  have hc : ∀ c, Fintype.card {a // F1 a = c} = Fintype.card {b // F2 b = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases Nat.even_or_odd' c with ⟨m, hm | hm⟩
    · have e1 : (univ.filter fun x => F1 x = c) =
          univ.filter fun j => j ∈ flat g ∧ indeg g j = m := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F1]
        split_ifs with hx
        · constructor
          · intro h
            exact ⟨hx, by omega⟩
          · intro h
            have := h.2
            omega
        · constructor
          · intro h
            omega
          · intro h
            exact absurd h.1 hx
      have e2 : (univ.filter fun x => F2 x = c) =
          univ.filter fun j => j ∈ free g ∧ outdeg g j = m := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F2]
        split_ifs with hx
        · constructor
          · intro h
            exact ⟨hx, by omega⟩
          · intro h
            have := h.2
            omega
        · constructor
          · intro h
            omega
          · intro h
            exact absurd h.1 hx
      rw [e1, e2]
      exact cnt_good hg m
    · have e1 : (univ.filter fun x => F1 x = c) =
          univ.filter fun j => j ∉ flat g ∧ indeg g j = m := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F1]
        split_ifs with hx
        · constructor
          · intro h
            omega
          · intro h
            exact absurd hx h.1
        · constructor
          · intro h
            exact ⟨hx, by omega⟩
          · intro h
            have := h.2
            omega
      have e2 : (univ.filter fun x => F2 x = c) =
          univ.filter fun j => j ∉ free g ∧ outdeg g j = m := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F2]
        split_ifs with hx
        · constructor
          · intro h
            omega
          · intro h
            exact absurd hx h.1
        · constructor
          · intro h
            exact ⟨hx, by omega⟩
          · intro h
            have := h.2
            omega
      rw [e1, e2]
      exact cnt_non hg m
  refine ⟨Equiv.ofFiberEquiv (f := F1) (g := F2) fun c => Fintype.equivOfCardEq (hc c),
    fun _ x hx => ?_⟩
  have h1 : F2 (Equiv.ofFiberEquiv (f := F1) (g := F2) (fun c => Fintype.equivOfCardEq (hc c)) x)
      = F1 x := Equiv.ofFiberEquiv_map _ x
  generalize Equiv.ofFiberEquiv (f := F1) (g := F2) (fun c => Fintype.equivOfCardEq (hc c)) x = y
    at h1 ⊢
  simp only [F1, F2, if_pos hx] at h1
  split_ifs at h1 with hy
  · exact ⟨hy, by omega⟩
  · omega

theorem dc (g : Fin N → ℕ) (hg : Dyck g) (S : Finset (Fin N)) :
    ∑ j : Fin N, cnt S j.val = ∑ j : Fin N, cnt S (g j) + ∑ i ∈ S, outdeg g i := by
  have h1 : ∀ j : Fin N, cnt S j.val =
      cnt S (g j) + (S.filter fun i => i.val < j.val ∧ g j ≤ i.val).card := by
    intro j
    unfold cnt
    rw [← Finset.card_union_of_disjoint]
    · apply congrArg Finset.card
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      have := hg.2 j
      constructor
      · rintro ⟨hx, h⟩
        by_cases hc : x.val < g j
        · exact Or.inl ⟨hx, hc⟩
        · exact Or.inr ⟨hx, h, by omega⟩
      · rintro (⟨hx, h⟩ | ⟨hx, h, -⟩)
        · exact ⟨hx, by omega⟩
        · exact ⟨hx, h⟩
    · rw [Finset.disjoint_left]
      intro x hx hy
      have h3 := (Finset.mem_filter.1 hx).2
      have h4 := (Finset.mem_filter.1 hy).2
      omega
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib]
  congr 1
  unfold outdeg
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-- The number of complement cells before `g j` decides whether `g j ≤ t`. -/
theorem free_key {g : Fin N → ℕ} (hg : Dyck g) {S : Finset (Fin N)} (hS : S ⊆ free g) (j : Fin N)
    (t : ℕ) : cnt Sᶜ (g j) ≤ cnt Sᶜ t ↔ g j ≤ t := by
  constructor
  · intro h
    by_contra hc
    have h1 := hg.2 j
    have h2 := j.isLt
    have h3 : g j - 1 < N := by omega
    have h4 : (⟨g j - 1, h3⟩ : Fin N) ∈ Sᶜ := by
      rw [Finset.mem_compl]
      intro hm
      have h5 := mem_free.1 (hS hm) j
      apply h5
      show g j = g j - 1 + 1
      omega
    have h6 := cnt_lt Sᶜ h4 (t := t) (t' := g j) (show t ≤ g j - 1 by omega)
      (show g j - 1 < g j by omega)
    omega
  · exact fun h => cnt_mono _ h

end cells

section conf

variable {n d : ℕ}

theorem cl_eq (a : Fin n → ℕ) (b : Fin d → ℕ) (ha : ∀ k, a k < n + d) (P Q : ℕ) :
    cliqueCount ((fun k => n + d - 1 - a k, b) : Conf n d) P Q =
      (univ.filter fun k => a k ≤ P + Q).card := by
  unfold cliqueCount
  apply congrArg Finset.card
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := ha k
  omega

theorem in_eq (a : Fin n → ℕ) (b : Fin d → ℕ) (hb : ∀ k, b k ≤ n) (P : ℕ) :
    indepCount ((a, fun l => n - b l) : Conf n d) P = (univ.filter fun l => b l ≤ P).card := by
  unfold indepCount
  apply congrArg Finset.card
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := hb k
  omega

/-- The configuration read by the CTI rule from a path and a set of flat cells. -/
def encC (g : Fin (n + d) → ℕ) (S : Finset (Fin (n + d))) (h : S.card = d) (h' : Sᶜ.card = n) :
    Conf n d :=
  (fun k => n + d - 1 - g (Sᶜ.orderEmbOfFin h' k),
    fun l => n - cnt Sᶜ (S.orderEmbOfFin h l).val)

/-- The configuration read by the ITC rule from a path and a set of free cells. -/
def encI (g : Fin (n + d) → ℕ) (S : Finset (Fin (n + d))) (h : S.card = d) (h' : Sᶜ.card = n) :
    Conf n d :=
  (fun k => n + d - 1 - (cnt Sᶜ (g (Sᶜ.orderEmbOfFin h' k)) + cnt S (Sᶜ.orderEmbOfFin h' k).val),
    fun l => n - cnt Sᶜ (g (S.orderEmbOfFin h l)))

theorem boundI {g : Fin (n + d) → ℕ} (hg : Dyck g) (S : Finset (Fin (n + d))) (j : Fin (n + d)) :
    cnt Sᶜ (g j) + cnt S j.val ≤ j.val := by
  have h1 := cnt_add S j.isLt.le
  have h2 := cnt_mono Sᶜ (hg.2 j)
  omega

theorem state_C {g : Fin (n + d) → ℕ} (hg : Dyck g) {S : Finset (Fin (n + d))} (hS : S ⊆ flat g)
    (h : S.card = d) (h' : Sᶜ.card = n) (r : ℕ) :
    state roundCTI (encC g S h h') r = (cnt Sᶜ (T g r), cnt S (T g r)) := by
  induction r with
  | zero =>
    show ((0, 0) : ℕ × ℕ) = (cnt Sᶜ 0, cnt S 0)
    rw [cnt_zero, cnt_zero]
  | succ r ih =>
    have hP : cliqueCount (encC g S h h') (cnt Sᶜ (T g r)) (cnt S (T g r)) =
        cnt Sᶜ (H g (T g r)) := by
      unfold encC
      rw [cl_eq _ _ (fun k => lt_of_le_of_lt (hg.2 _) (Fin.isLt _)), cnt_add S (T_le g r)]
      exact cnt_enum' Sᶜ h' _ _ fun k => H_iff hg.1 _ _
    have hQ : indepCount (encC g S h h') (cnt Sᶜ (H g (T g r))) = cnt S (H g (T g r)) := by
      unfold encC
      rw [in_eq _ _ (fun k => (cnt_le _ _).trans h'.le)]
      refine cnt_enum' S h _ _ fun l => ⟨fun hl => ?_, fun hl => cnt_mono _ hl.le⟩
      by_contra hc
      have hf := Finset.orderEmbOfFin_mem S h l
      generalize S.orderEmbOfFin h l = f at hl hc hf
      have h0 := f.isLt
      have h1 : H g (T g r) < n + d := by omega
      have h2 : ¬ g ⟨H g (T g r), h1⟩ ≤ T g r := fun h3 =>
        lt_irrefl _ ((H_iff hg.1 ⟨H g (T g r), h1⟩ (T g r)).1 h3)
      have h3 : (⟨H g (T g r), h1⟩ : Fin (n + d)) ∈ S := by
        by_contra h4
        have h5 : f.val ≠ H g (T g r) := by
          intro h6
          apply h4
          have h7 : (⟨H g (T g r), h1⟩ : Fin (n + d)) = f := Fin.ext h6.symm
          rw [h7]
          exact hf
        have h6 := cnt_lt Sᶜ (Finset.mem_compl.2 h4) (t := H g (T g r)) (t' := f.val) le_rfl
          (show H g (T g r) < f.val by omega)
        omega
      have h4 := mem_flat.1 (hS h3)
      have h5 : 0 < H g (T g r) := by
        have h6 : g ⟨0, by omega⟩ ≤ 0 := hg.2 ⟨0, by omega⟩
        exact (H_iff hg.1 ⟨0, by omega⟩ (T g r)).1 (h6.trans (Nat.zero_le _))
      have h6 := h4 ⟨H g (T g r) - 1, by omega⟩
        (show H g (T g r) - 1 + 1 = H g (T g r) by omega)
      have h7 := (H_iff hg.1 ⟨H g (T g r) - 1, by omega⟩ (T g r)).2
        (show H g (T g r) - 1 < H g (T g r) by omega)
      omega
    show roundCTI (encC g S h h') (state roundCTI (encC g S h h') r) =
      (cnt Sᶜ (H g (T g r)), cnt S (H g (T g r)))
    rw [ih]
    show (cliqueCount (encC g S h h') (cnt Sᶜ (T g r)) (cnt S (T g r)),
      indepCount (encC g S h h') (cliqueCount (encC g S h h') (cnt Sᶜ (T g r)) (cnt S (T g r)))) = _
    rw [hP, hQ]

theorem state_I {g : Fin (n + d) → ℕ} (hg : Dyck g) {S : Finset (Fin (n + d))} (hS : S ⊆ free g)
    (h : S.card = d) (h' : Sᶜ.card = n) (r : ℕ) :
    state roundITC (encI g S h h') r = (cnt Sᶜ (T g r), cnt S (T g r)) := by
  induction r with
  | zero =>
    show ((0, 0) : ℕ × ℕ) = (cnt Sᶜ 0, cnt S 0)
    rw [cnt_zero, cnt_zero]
  | succ r ih =>
    have hQ : indepCount (encI g S h h') (cnt Sᶜ (T g r)) = cnt S (H g (T g r)) := by
      unfold encI
      rw [in_eq _ _ (fun k => (cnt_le _ _).trans h'.le)]
      exact cnt_enum' S h _ _ fun l => (free_key hg hS _ _).trans (H_iff hg.1 _ _)
    have hP : cliqueCount (encI g S h h') (cnt Sᶜ (T g r)) (cnt S (H g (T g r))) =
        cnt Sᶜ (H g (T g r)) := by
      unfold encI
      rw [cl_eq _ _ (fun k => lt_of_le_of_lt (boundI hg S _) (Fin.isLt _))]
      refine cnt_enum' Sᶜ h' _ _ fun k => ?_
      generalize Sᶜ.orderEmbOfFin h' k = e
      have h1 := H_iff hg.1 e (T g r)
      have h2 := free_key hg hS e (T g r)
      constructor
      · intro h3
        by_contra h4
        have h5 := cnt_mono S (not_lt.1 h4)
        have h6 : ¬ cnt Sᶜ (g e) ≤ cnt Sᶜ (T g r) := fun h7 => h4 (h1.1 (h2.1 h7))
        omega
      · intro h3
        have h4 := h2.2 (h1.2 h3)
        have h5 := cnt_mono S h3.le
        omega
    show roundITC (encI g S h h') (state roundITC (encI g S h h') r) =
      (cnt Sᶜ (H g (T g r)), cnt S (H g (T g r)))
    rw [ih]
    show (cliqueCount (encI g S h h') (cnt Sᶜ (T g r))
      (indepCount (encI g S h h') (cnt Sᶜ (T g r))),
      indepCount (encI g S h h') (cnt Sᶜ (T g r))) = _
    rw [hQ, hP]

theorem wt_of {round : Conf n d → ℕ × ℕ → ℕ × ℕ} {c : Conf n d} {g : Fin (n + d) → ℕ}
    {S : Finset (Fin (n + d))}
    (h : ∀ r, state round c r = (cnt Sᶜ (T g r), cnt S (T g r))) :
    wtopple round c = ∑ r ∈ Finset.range (n + d), (r + 1) * (T g (r + 1) - T g r) := by
  unfold wtopple
  apply Finset.sum_congr rfl
  intro r _
  rw [h, h]
  show (r + 1) * ((cnt Sᶜ (T g (r + 1)) + cnt S (T g (r + 1))) -
    (cnt Sᶜ (T g r) + cnt S (T g r))) = _
  rw [cnt_add S (T_le g _), cnt_add S (T_le g _)]

theorem sub_sum {m : ℕ} (M : ℕ) (a : Fin m → ℕ) (ha : ∀ k, a k ≤ M) :
    ∑ k, (M - a k) + ∑ k, a k = m * M := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (ha k)]
  simp

theorem sum_self (S : Finset (Fin (n + d))) (h : S.card = d) :
    ∑ j ∈ S, cnt S j.val = ∑ l : Fin d, l.val := by
  rw [← sum_enum S h fun j => cnt S j.val]
  exact Finset.sum_congr rfl fun l _ => cnt_at S h l

theorem ht_C {g : Fin (n + d) → ℕ} (hg : Dyck g) (S : Finset (Fin (n + d)))
    (h : S.card = d) (h' : Sᶜ.card = n) :
    height (encC g S h h') + (∑ j, g j + ∑ j ∈ S, indeg g j) =
      n * (n + d - 1) + d * n + ∑ l : Fin d, l.val := by
  have h1 := sub_sum (n + d - 1) (fun k => g (Sᶜ.orderEmbOfFin h' k)) fun k => by
    have h2 := hg.2 (Sᶜ.orderEmbOfFin h' k)
    have h3 := (Sᶜ.orderEmbOfFin h' k).isLt
    omega
  have h2 := sub_sum n (fun l => cnt Sᶜ (S.orderEmbOfFin h l).val) fun l => (cnt_le _ _).trans h'.le
  rw [sum_enum Sᶜ h' g] at h1
  rw [sum_enum S h fun x => cnt Sᶜ x.val] at h2
  have h3 := sum_self S h
  have h4 : ∑ j ∈ S, cnt Sᶜ j.val + ∑ j ∈ S, cnt S j.val = ∑ j ∈ S, g j + ∑ j ∈ S, indeg g j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [cnt_add S j.isLt.le]
    have := hg.2 j
    unfold indeg
    omega
  have h5 : ∑ j ∈ S, g j + ∑ j ∈ Sᶜ, g j = ∑ j, g j := Finset.sum_add_sum_compl S g
  have h6 : height (encC g S h h') = ∑ k, (n + d - 1 - g (Sᶜ.orderEmbOfFin h' k)) +
    ∑ l, (n - cnt Sᶜ (S.orderEmbOfFin h l).val) := rfl
  omega

theorem ht_I {g : Fin (n + d) → ℕ} (hg : Dyck g) (S : Finset (Fin (n + d)))
    (h : S.card = d) (h' : Sᶜ.card = n) :
    height (encI g S h h') + (∑ j, g j + ∑ j ∈ S, outdeg g j) =
      n * (n + d - 1) + d * n + ∑ l : Fin d, l.val := by
  have h1 := sub_sum (n + d - 1) (fun k => cnt Sᶜ (g (Sᶜ.orderEmbOfFin h' k)) +
      cnt S (Sᶜ.orderEmbOfFin h' k).val) fun k => by
    have h2 := boundI hg S (Sᶜ.orderEmbOfFin h' k)
    have h3 := (Sᶜ.orderEmbOfFin h' k).isLt
    omega
  have h2 := sub_sum n (fun l => cnt Sᶜ (g (S.orderEmbOfFin h l))) fun l => (cnt_le _ _).trans h'.le
  rw [sum_enum Sᶜ h' fun x => cnt Sᶜ (g x) + cnt S x.val, Finset.sum_add_distrib] at h1
  rw [sum_enum S h fun x => cnt Sᶜ (g x)] at h2
  have h3 := sum_self S h
  have h4 := dc g hg S
  have h5 : ∑ j ∈ S, cnt Sᶜ (g j) + ∑ j ∈ Sᶜ, cnt Sᶜ (g j) = ∑ j, cnt Sᶜ (g j) :=
    Finset.sum_add_sum_compl S fun j => cnt Sᶜ (g j)
  have h6 : ∑ j ∈ S, cnt S j.val + ∑ j ∈ Sᶜ, cnt S j.val = ∑ j : Fin (n + d), cnt S j.val :=
    Finset.sum_add_sum_compl S fun j => cnt S j.val
  have h7 : ∑ j, cnt Sᶜ (g j) + ∑ j, cnt S (g j) = ∑ j, g j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact cnt_add S ((hg.2 j).trans j.isLt.le)
  have h8 : height (encI g S h h') = ∑ k, (n + d - 1 - (cnt Sᶜ (g (Sᶜ.orderEmbOfFin h' k)) +
      cnt S (Sᶜ.orderEmbOfFin h' k).val)) + ∑ l, (n - cnt Sᶜ (g (S.orderEmbOfFin h l))) := rfl
  omega

theorem clique_mono (c : Conf n d) {P P' Q Q' : ℕ} (h : P + Q ≤ P' + Q') :
    cliqueCount c P Q ≤ cliqueCount c P' Q' := by
  unfold cliqueCount
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  have := hi.2
  exact ⟨hi.1, by omega⟩

theorem indep_mono (c : Conf n d) {P P' : ℕ} (h : P ≤ P') : indepCount c P ≤ indepCount c P' := by
  unfold indepCount
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  have := hi.2
  exact ⟨hi.1, by omega⟩

theorem clique_le (c : Conf n d) (P Q : ℕ) : cliqueCount c P Q ≤ n :=
  (Finset.card_le_univ _).trans (Fintype.card_fin n).le

theorem indep_le (c : Conf n d) (P : ℕ) : indepCount c P ≤ d :=
  (Finset.card_le_univ _).trans (Fintype.card_fin d).le

theorem stuck_C (c : Conf n d) {P Q : ℕ} (h1 : cliqueCount c P Q ≤ P) (h2 : indepCount c P ≤ Q)
    (r : ℕ) : (state roundCTI c r).1 ≤ P ∧ (state roundCTI c r).2 ≤ Q := by
  induction r with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ r ih =>
    have h3 : cliqueCount c (state roundCTI c r).1 (state roundCTI c r).2 ≤ P :=
      (clique_mono c (Nat.add_le_add ih.1 ih.2)).trans h1
    exact ⟨h3, (indep_mono c h3).trans h2⟩

theorem stuck_I (c : Conf n d) {P Q : ℕ} (h1 : cliqueCount c P Q ≤ P) (h2 : indepCount c P ≤ Q)
    (r : ℕ) : (state roundITC c r).1 ≤ P ∧ (state roundITC c r).2 ≤ Q := by
  induction r with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ r ih =>
    have h3 : indepCount c (state roundITC c r).1 ≤ Q := (indep_mono c ih.1).trans h2
    exact ⟨(clique_mono c (Nat.add_le_add ih.1 h3)).trans h1, h3⟩

theorem full_C (c : Conf n d)
    (h : ∀ P Q, cliqueCount c P Q ≤ P → indepCount c P ≤ Q → n ≤ P ∧ d ≤ Q) :
    state roundCTI c (n + d) = (n, d) := by
  have hm : ∀ r, (state roundCTI c r).1 ≤ (state roundCTI c (r + 1)).1 ∧
      (state roundCTI c r).2 ≤ (state roundCTI c (r + 1)).2 := by
    intro r
    induction r with
    | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | succ r ih =>
      have h3 : cliqueCount c (state roundCTI c r).1 (state roundCTI c r).2 ≤
          cliqueCount c (state roundCTI c (r + 1)).1 (state roundCTI c (r + 1)).2 :=
        clique_mono c (Nat.add_le_add ih.1 ih.2)
      exact ⟨h3, indep_mono c h3⟩
  have hs : ∀ r, r ≤ (state roundCTI c r).1 + (state roundCTI c r).2 ∨
      (n ≤ (state roundCTI c r).1 ∧ d ≤ (state roundCTI c r).2) := by
    intro r
    induction r with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ r ih =>
      have h1 := hm r
      rcases ih with ih | ih
      · by_cases he : (state roundCTI c (r + 1)).1 ≤ (state roundCTI c r).1 ∧
          (state roundCTI c (r + 1)).2 ≤ (state roundCTI c r).2
        · right
          have h3 : cliqueCount c (state roundCTI c r).1 (state roundCTI c r).2 =
              (state roundCTI c r).1 := le_antisymm he.1 h1.1
          have h4 : indepCount c (cliqueCount c (state roundCTI c r).1 (state roundCTI c r).2) ≤
              (state roundCTI c r).2 := he.2
          rw [h3] at h4
          have h5 := h _ _ h3.le h4
          omega
        · left
          omega
      · right
        omega
  have hb : ∀ r, (state roundCTI c r).1 ≤ n ∧ (state roundCTI c r).2 ≤ d := by
    intro r
    cases r with
    | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | succ r => exact ⟨clique_le _ _ _, indep_le _ _⟩
  have h1 := hs (n + d)
  have h2 := hb (n + d)
  apply Prod.ext
  · show (state roundCTI c (n + d)).1 = n
    omega
  · show (state roundCTI c (n + d)).2 = d
    omega

theorem rec_I {g : Fin (n + d) → ℕ} (hg : Dyck g) {S : Finset (Fin (n + d))} (hS : S ⊆ free g)
    (h : S.card = d) (h' : Sᶜ.card = n) : SortedRec (encI g S h h') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k k' hk
    have h1 : Sᶜ.orderEmbOfFin h' k ≤ Sᶜ.orderEmbOfFin h' k' :=
      (Sᶜ.orderEmbOfFin h').monotone hk
    have h2 := cnt_mono Sᶜ (hg.1 h1)
    have h3 := cnt_mono S (Fin.le_def.1 h1)
    show n + d - 1 - (cnt Sᶜ (g (Sᶜ.orderEmbOfFin h' k')) + cnt S (Sᶜ.orderEmbOfFin h' k').val) ≤
      n + d - 1 - (cnt Sᶜ (g (Sᶜ.orderEmbOfFin h' k)) + cnt S (Sᶜ.orderEmbOfFin h' k).val)
    omega
  · intro k k' hk
    have h1 : S.orderEmbOfFin h k ≤ S.orderEmbOfFin h k' := (S.orderEmbOfFin h).monotone hk
    have h2 := cnt_mono Sᶜ (hg.1 h1)
    show n - cnt Sᶜ (g (S.orderEmbOfFin h k')) ≤ n - cnt Sᶜ (g (S.orderEmbOfFin h k))
    omega
  · intro i
    have := i.isLt
    show n + d - 1 - _ < n + d
    omega
  · intro j
    show n - _ < n + 1
    omega
  · apply full_C
    intro P Q h1 h2
    have h3 := stuck_I _ h1 h2 (n + d)
    rw [state_I hg hS h h', T_top hg, cnt_top, cnt_top, h, h'] at h3
    exact h3

theorem inj_I {g g' : Fin (n + d) → ℕ} (hg : Dyck g) (hg' : Dyck g') {S S' : Finset (Fin (n + d))}
    (hS : S ⊆ free g) (hS' : S' ⊆ free g')
    (h : S.card = d) (h' : Sᶜ.card = n) (k : S'.card = d) (k' : S'ᶜ.card = n)
    (he : encI g S h h' = encI g' S' k k') : g = g' ∧ S = S' := by
  have hb : ∀ l, cnt Sᶜ (g (S.orderEmbOfFin h l)) = cnt S'ᶜ (g' (S'.orderEmbOfFin k l)) := by
    intro l
    have h1 : n - cnt Sᶜ (g (S.orderEmbOfFin h l)) = n - cnt S'ᶜ (g' (S'.orderEmbOfFin k l)) :=
      congrFun (congrArg Prod.snd he) l
    have h2 := (cnt_le Sᶜ (g (S.orderEmbOfFin h l))).trans h'.le
    have h3 := (cnt_le S'ᶜ (g' (S'.orderEmbOfFin k l))).trans k'.le
    omega
  have ha : ∀ i, cnt Sᶜ (g (Sᶜ.orderEmbOfFin h' i)) + cnt S (Sᶜ.orderEmbOfFin h' i).val =
      cnt S'ᶜ (g' (S'ᶜ.orderEmbOfFin k' i)) + cnt S' (S'ᶜ.orderEmbOfFin k' i).val := by
    intro i
    have h1 : n + d - 1 - (cnt Sᶜ (g (Sᶜ.orderEmbOfFin h' i)) +
        cnt S (Sᶜ.orderEmbOfFin h' i).val) =
        n + d - 1 - (cnt S'ᶜ (g' (S'ᶜ.orderEmbOfFin k' i)) +
        cnt S' (S'ᶜ.orderEmbOfFin k' i).val) := congrFun (congrArg Prod.fst he) i
    have h2 := boundI hg S (Sᶜ.orderEmbOfFin h' i)
    have h3 := boundI hg' S' (S'ᶜ.orderEmbOfFin k' i)
    have h4 := (Sᶜ.orderEmbOfFin h' i).isLt
    have h5 := (S'ᶜ.orderEmbOfFin k' i).isLt
    omega
  have key : ∀ (γ : Fin (n + d) → ℕ) (_ : Dyck γ) (R : Finset (Fin (n + d))) (q : R.card = d)
      (q' : Rᶜ.card = n) (i : Fin n) (l : Fin d),
      (R.orderEmbOfFin q l).val < (Rᶜ.orderEmbOfFin q' i).val ↔
        l.val + cnt Rᶜ (γ (R.orderEmbOfFin q l)) <
          cnt Rᶜ (γ (Rᶜ.orderEmbOfFin q' i)) + cnt R (Rᶜ.orderEmbOfFin q' i).val := by
    intro γ hγ R q q' i l
    have h1 := cnt_at R q l
    have h2 := Finset.orderEmbOfFin_mem R q l
    have h3 := Finset.orderEmbOfFin_mem Rᶜ q' i
    generalize R.orderEmbOfFin q l = f at h1 h2 ⊢
    generalize Rᶜ.orderEmbOfFin q' i = e at h3 ⊢
    constructor
    · intro h4
      have h5 := cnt_lt R h2 (le_refl f.val) h4
      have h6 := cnt_mono Rᶜ (hγ.1 (Fin.le_def.2 h4.le))
      omega
    · intro h4
      by_contra h5
      have h6 : e.val ≤ f.val := not_lt.1 h5
      have h7 := cnt_mono R h6
      have h8 := cnt_mono Rᶜ (hγ.1 (Fin.le_def.2 h6))
      omega
  have hc : ∀ i, cnt S (Sᶜ.orderEmbOfFin h' i).val = cnt S' (S'ᶜ.orderEmbOfFin k' i).val := by
    intro i
    rw [← cnt_enum S h, ← cnt_enum S' k]
    apply congrArg Finset.card
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [key g hg S h h' i l, key g' hg' S' k k' i l, ha i, hb l]
  have hee : ∀ i, Sᶜ.orderEmbOfFin h' i = S'ᶜ.orderEmbOfFin k' i := by
    intro i
    apply Fin.ext
    have h1 := cnt_add S (Sᶜ.orderEmbOfFin h' i).isLt.le
    have h2 := cnt_add S' (S'ᶜ.orderEmbOfFin k' i).isLt.le
    rw [cnt_at Sᶜ h' i] at h1
    rw [cnt_at S'ᶜ k' i] at h2
    have h3 := hc i
    omega
  have hSS : S = S' := by
    have h1 : Sᶜ = S'ᶜ := by
      rw [← Finset.map_orderEmbOfFin_univ Sᶜ h', ← Finset.map_orderEmbOfFin_univ S'ᶜ k']
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, (hee i).symm.trans hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, (hee i).trans hi⟩
    exact compl_injective h1
  subst hSS
  refine ⟨?_, rfl⟩
  have hj : ∀ j, cnt Sᶜ (g j) = cnt Sᶜ (g' j) := by
    intro j
    by_cases hjS : j ∈ S
    · have h2 : j ∈ Set.range (S.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]
        exact hjS
      obtain ⟨l, rfl⟩ := h2
      exact hb l
    · have h2 : j ∈ Set.range (Sᶜ.orderEmbOfFin h') := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 (Finset.mem_compl.2 hjS)
      obtain ⟨i, rfl⟩ := h2
      have h3 := ha i
      omega
  funext j
  exact le_antisymm ((free_key hg hS j (g' j)).1 (hj j).le)
    ((free_key hg' hS' j (g j)).1 (hj j).ge)

theorem surj_C (c : Conf n d) (hc : SortedRec c) :
    ∃ (g : Fin (n + d) → ℕ) (S : Finset (Fin (n + d))) (h : S.card = d) (h' : Sᶜ.card = n),
      Dyck g ∧ S ⊆ flat g ∧ c = encC g S h h' := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hc
  let b : Fin d → ℕ := fun l => n - c.2 l
  let a : Fin n → ℕ := fun k => n + d - 1 - c.1 k
  have hbn : ∀ l, b l ≤ n := fun l => Nat.sub_le _ _
  have hbm : Monotone b := fun l l' hl => Nat.sub_le_sub_left (hc2 hl) n
  have ham : Monotone a := fun l l' hl => Nat.sub_le_sub_left (hc1 hl) (n + d - 1)
  let f : Fin d → Fin (n + d) := fun l => ⟨l.val + b l, by
    have := hbn l
    have := l.isLt
    omega⟩
  have hfv : ∀ l, (f l).val = l.val + b l := fun l => rfl
  have hf : StrictMono f := by
    intro l l' hl
    have h1 := hbm hl.le
    have h2 : l.val < l'.val := hl
    show l.val + b l < l'.val + b l'
    omega
  let S : Finset (Fin (n + d)) := univ.image f
  have h : S.card = d := by
    show (univ.image f).card = d
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have h' : Sᶜ.card = n := by
    rw [Finset.card_compl, h, Fintype.card_fin]
    omega
  have hfe : f = S.orderEmbOfFin h :=
    Finset.orderEmbOfFin_unique h (fun x => Finset.mem_image_of_mem f (Finset.mem_univ x)) hf
  have hSf : ∀ l, cnt Sᶜ (f l).val = b l := by
    intro l
    have h1 := cnt_add S (f l).isLt.le
    have h2 : cnt S (f l).val = l.val := by
      rw [hfe]
      exact cnt_at S h l
    have h3 := hfv l
    omega
  let g : Fin (n + d) → ℕ := fun j =>
    (univ.filter fun k : Fin n => Sᶜ.orderEmbOfFin h' k ≤ j).sup a
  have hge : ∀ k, g (Sᶜ.orderEmbOfFin h' k) = a k := by
    intro k
    apply le_antisymm
    · apply Finset.sup_le
      intro k' hk'
      have h1 := (Finset.mem_filter.1 hk').2
      exact ham ((Sᶜ.orderEmbOfFin h').le_iff_le.1 h1)
    · exact Finset.le_sup (f := a) (Finset.mem_filter.2 ⟨Finset.mem_univ k, le_refl _⟩)
  have hak : ∀ k, a k ≤ (Sᶜ.orderEmbOfFin h' k).val := by
    intro k
    by_contra hcon
    have h1 := cnt_add S (Sᶜ.orderEmbOfFin h' k).isLt.le
    have h2 := cnt_at Sᶜ h' k
    have h3 : cliqueCount c k.val (cnt S (Sᶜ.orderEmbOfFin h' k).val) ≤ k.val := by
      have h4 : cliqueCount c k.val (cnt S (Sᶜ.orderEmbOfFin h' k).val) ≤
          (univ.filter fun i : Fin n => i.val < k.val).card := by
        unfold cliqueCount
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra h5
        have h6 : a k ≤ a i := ham (Fin.le_def.2 (not_lt.1 h5))
        have h7 : a i = n + d - 1 - c.1 i := rfl
        have h8 := hi.2
        have h9 := hc3 i
        omega
      rw [card_lt _ k.isLt.le] at h4
      exact h4
    have h4 : indepCount c k.val ≤ cnt S (Sᶜ.orderEmbOfFin h' k).val := by
      rw [← cnt_enum S h]
      unfold indepCount
      apply Finset.card_le_card
      intro l hl
      rw [Finset.mem_filter] at hl ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h5 : b l ≤ k.val := by
        have h6 := hl.2
        have h7 : b l = n - c.2 l := rfl
        omega
      rw [← hfe]
      by_contra h6
      have h7 : (Sᶜ.orderEmbOfFin h' k).val ≠ (f l).val := by
        intro h8
        have h9 := Finset.orderEmbOfFin_mem Sᶜ h' k
        rw [Fin.ext h8] at h9
        exact Finset.mem_compl.1 h9 (Finset.mem_image_of_mem f (Finset.mem_univ l))
      have h8 := cnt_lt Sᶜ (Finset.orderEmbOfFin_mem Sᶜ h' k) (le_refl _)
        (show (Sᶜ.orderEmbOfFin h' k).val < (f l).val by omega)
      rw [hSf l, h2] at h8
      omega
    have h5 := stuck_C c h3 h4 (n + d)
    rw [hc5] at h5
    have h6 : n ≤ k.val := h5.1
    have h7 := k.isLt
    omega
  refine ⟨g, S, h, h', ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j j' hj
    apply Finset.sup_mono
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.trans hj⟩
  · intro j
    apply Finset.sup_le
    intro k hk
    exact (hak k).trans (Fin.le_def.1 (Finset.mem_filter.1 hk).2)
  · intro j hj
    rw [mem_flat]
    intro i hi
    have h1 : (univ.filter fun k : Fin n => Sᶜ.orderEmbOfFin h' k ≤ i) =
        univ.filter fun k : Fin n => Sᶜ.orderEmbOfFin h' k ≤ j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 : (Sᶜ.orderEmbOfFin h' k).val ≠ j.val := by
        intro h8
        have h9 := Finset.orderEmbOfFin_mem Sᶜ h' k
        rw [Fin.ext h8] at h9
        exact Finset.mem_compl.1 h9 hj
      rw [Fin.le_def, Fin.le_def]
      omega
    show (univ.filter fun k : Fin n => Sᶜ.orderEmbOfFin h' k ≤ i).sup a =
      (univ.filter fun k : Fin n => Sᶜ.orderEmbOfFin h' k ≤ j).sup a
    rw [h1]
  · apply Prod.ext
    · funext k
      show c.1 k = n + d - 1 - g (Sᶜ.orderEmbOfFin h' k)
      rw [hge k]
      have h1 : a k = n + d - 1 - c.1 k := rfl
      have h2 := hc3 k
      omega
    · funext l
      show c.2 l = n - cnt Sᶜ (S.orderEmbOfFin h l).val
      rw [← hfe, hSf l]
      have h1 : b l = n - c.2 l := rfl
      have h2 := hc4 l
      omega

theorem exists_map (n d : ℕ) : ∃ φ : Conf n d → Conf n d,
    (∀ c, SortedRec c → SortedRec (φ c) ∧ height (φ c) = height c ∧
      wtopple roundITC (φ c) = wtopple roundCTI c) ∧
    ∀ c c', SortedRec c → SortedRec c' → φ c = φ c' → c = c' := by
  choose σ hσ using fun g : Fin (n + d) → ℕ => exists_perm g
  have hR : ∀ c : Conf n d, ∃ c' : Conf n d, SortedRec c →
      ∃ (g : Fin (n + d) → ℕ) (S : Finset (Fin (n + d))) (h : S.card = d) (h' : Sᶜ.card = n)
        (k : (S.map (σ g).toEmbedding).card = d) (k' : (S.map (σ g).toEmbedding)ᶜ.card = n),
        Dyck g ∧ S ⊆ flat g ∧ c = encC g S h h' ∧ c' = encI g (S.map (σ g).toEmbedding) k k' := by
    intro c
    by_cases hc : SortedRec c
    · obtain ⟨g, S, h, h', hg, hS, he⟩ := surj_C c hc
      have k : (S.map (σ g).toEmbedding).card = d := by rw [Finset.card_map, h]
      have k' : (S.map (σ g).toEmbedding)ᶜ.card = n := by
        rw [Finset.card_compl, k, Fintype.card_fin]
        omega
      exact ⟨encI g (S.map (σ g).toEmbedding) k k', fun _ => ⟨g, S, h, h', k, k', hg, hS, he, rfl⟩⟩
    · exact ⟨c, fun h => absurd h hc⟩
  have hfree : ∀ (g : Fin (n + d) → ℕ) (S : Finset (Fin (n + d))), Dyck g → S ⊆ flat g →
      S.map (σ g).toEmbedding ⊆ free g := by
    intro g S hg hS x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact (hσ g hg y (hS hy)).1
  choose φ hφ using hR
  refine ⟨φ, ?_, ?_⟩
  · intro c hc
    obtain ⟨g, S, h, h', k, k', hg, hS, he, he'⟩ := hφ c hc
    have hF := hfree g S hg hS
    have h1 := ht_C hg S h h'
    have h2 := ht_I hg _ k k'
    have h3 : ∑ j ∈ S.map (σ g).toEmbedding, outdeg g j = ∑ j ∈ S, indeg g j := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j hj => (hσ g hg j (hS hj)).2
    rw [h3] at h2
    refine ⟨?_, ?_, ?_⟩
    · rw [he']
      exact rec_I hg hF k k'
    · rw [he', he]
      omega
    · rw [he', he, wt_of (state_I hg hF k k'), wt_of (state_C hg hS h h')]
  · intro c₁ c₂ hc₁ hc₂ heq
    obtain ⟨g, S, h, h', k, k', hg, hS, he, he'⟩ := hφ c₁ hc₁
    obtain ⟨g₂, S₂, h₂, h₂', k₂, k₂', hg₂, hS₂, he₂, he₂'⟩ := hφ c₂ hc₂
    rw [he', he₂'] at heq
    obtain ⟨hgg, hSS⟩ := inj_I hg hg₂ (hfree g S hg hS) (hfree g₂ S₂ hg₂ hS₂) k k' k₂ k₂' heq
    subst hgg
    have hS3 : S = S₂ := Finset.map_injective _ hSS
    subst hS3
    rw [he, he₂]

theorem rec_finite (n d : ℕ) : {c : Conf n d | SortedRec c}.Finite := by
  have h1 : (Set.univ.pi fun _ : Fin n => Set.Iio (n + d)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Iio _
  have h2 : (Set.univ.pi fun _ : Fin d => Set.Iio (n + 1)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Iio _
  apply (h1.prod h2).subset
  intro c hc
  exact ⟨fun i _ => hc.2.2.1 i, fun j _ => hc.2.2.2.1 j⟩

end conf

end P15372

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372_c2.main := by
  intro n d h w
  obtain ⟨φ, h1, h2⟩ := P15372.exists_map n d
  have hmaps : Set.MapsTo φ {c | OMA.S_arxiv_2402_15372_c2.SortedRec c}
      {c | OMA.S_arxiv_2402_15372_c2.SortedRec c} := fun c hc => (h1 c hc).1
  have hinj : Set.InjOn φ {c | OMA.S_arxiv_2402_15372_c2.SortedRec c} :=
    fun c hc c' hc' he => h2 c c' hc hc' he
  have hbij := ((P15372.rec_finite n d).injOn_iff_bijOn_of_mapsTo hmaps).1 hinj
  refine Set.ncard_congr (fun c _ => φ c) ?_ ?_ ?_
  · rintro c ⟨hc, hh, hw⟩
    obtain ⟨k1, k2, k3⟩ := h1 c hc
    exact ⟨k1, k2.trans hh, k3.trans hw⟩
  · intro c c' hc hc' he
    exact h2 c c' hc.1 hc'.1 he
  · rintro b ⟨hb, hh, hw⟩
    obtain ⟨c, hc, rfl⟩ := hbij.surjOn hb
    obtain ⟨k1, k2, k3⟩ := h1 c hc
    exact ⟨c, ⟨hc, k2.symm.trans hh, k3.symm.trans hw⟩, rfl⟩
