import OMAStatements.S_mo_238718
import Mathlib

namespace OMA.UT
open OMA.S_mo_238718 Cardinal

instance : Nonempty InfNat := ⟨⟨id, strictMono_id⟩⟩

/-! ### enumerations of infinite sets of naturals -/

theorem self_le (a : InfNat) (n : ℕ) : n ≤ a.1 n := a.2.le_apply

theorem as_refl (a : InfNat) : almostSubset a a := ⟨0, fun i _ => ⟨i, rfl⟩⟩

theorem as_trans {a b c : InfNat} (h₁ : almostSubset a b) (h₂ : almostSubset b c) :
    almostSubset a c := by
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  refine ⟨max N₁ (b.1 N₂), fun i hi => ?_⟩
  obtain ⟨j, hj⟩ := h₁ i (le_trans (le_max_left _ _) hi)
  have h3 : b.1 N₂ ≤ b.1 j := by
    rw [hj]
    exact le_trans (le_trans (le_max_right _ _) hi) (self_le a i)
  obtain ⟨k, hk⟩ := h₂ j (b.2.le_iff_le.1 h3)
  exact ⟨k, hk.trans hj⟩

theorem shift {a b : InfNat} (h : almostSubset a b) : ∃ c, ∀ n, b.1 n ≤ a.1 (n + c) := by
  obtain ⟨N, h⟩ := h
  have h' : ∀ k, ∃ j, b.1 j = a.1 (k + N) := fun k => h (k + N) (Nat.le_add_left N k)
  choose j hj using h'
  have hm : StrictMono j := by
    intro x y hxy
    apply b.2.lt_iff_lt.1
    rw [hj, hj]
    exact a.2 (by omega)
  refine ⟨N, fun n => ?_⟩
  rw [← hj n]
  exact b.2.monotone hm.le_apply

theorem el_trans {f g h : ℕ → ℕ} (h₁ : eventuallyLe f g) (h₂ : eventuallyLe g h) :
    eventuallyLe f h := by
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  exact ⟨max N₁ N₂, fun n hn => (h₁ n (le_trans (le_max_left _ _) hn)).trans
    (h₂ n (le_trans (le_max_right _ _) hn))⟩

/-- If `a ⊆* b` then the enumeration of `b` is dominated by `n ↦ a (2 n)`. -/
theorem dbl {a b : InfNat} (h : almostSubset a b) :
    eventuallyLe b.1 (fun n => a.1 (2 * n)) := by
  obtain ⟨c, h⟩ := shift h
  refine ⟨c, fun n hn => (h n).trans (a.2.monotone ?_)⟩
  have : c ≤ n := hn
  omega

theorem bd_of_as {a b : InfNat} {g : ℕ → ℕ} (h : almostSubset a b)
    (hg : eventuallyLe a.1 g) : eventuallyLe b.1 (fun n => g (2 * n)) := by
  obtain ⟨c, h⟩ := dbl h
  obtain ⟨N, hg⟩ := hg
  refine ⟨max c N, fun n hn => (h n (le_trans (le_max_left _ _) hn)).trans (hg (2 * n) ?_)⟩
  have : N ≤ n := le_trans (le_max_right c N) hn
  show N ≤ 2 * n
  omega

theorem exists_enum (p : ℕ → Prop) (hp : ∀ m, ∃ n, m ≤ n ∧ p n) :
    ∃ a : InfNat, (∀ n, p (a.1 n)) ∧ ∀ n, p n → ∃ j, a.1 j = n := by
  have hf : (Set.ofPred p).Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨n, hn, hpn⟩ := hp (B + 1)
    have h1 : n ≤ B := hB (show n ∈ Set.ofPred p from hpn)
    omega
  refine ⟨⟨Nat.nth p, Nat.nth_strictMono hf⟩, fun n => Nat.nth_mem_of_infinite hf n,
    fun n hn => ?_⟩
  have h : n ∈ Set.range (Nat.nth p) := by
    rw [Nat.range_nth_of_infinite hf]
    exact hn
  exact h

def up (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => up f n + f (n + 1) + 1

theorem exists_ge (f : ℕ → ℕ) : ∃ a : InfNat, ∀ n, f n ≤ a.1 n := by
  refine ⟨⟨up f, strictMono_nat_of_lt_succ fun n => ?_⟩, fun n => ?_⟩
  · show up f n < up f n + f (n + 1) + 1
    omega
  · cases n with
    | zero => exact le_rfl
    | succ n =>
      show f (n + 1) ≤ up f n + f (n + 1) + 1
      omega

theorem no_pseudo {X : Set InfNat} (hX : ¬ IsBounded X) :
    ¬ ∃ p : InfNat, IsPseudointersection p X := by
  rintro ⟨p, hp⟩
  exact hX ⟨fun n => p.1 (2 * n), fun a ha => dbl (hp a ha)⟩

/-- Below any `p` there is a strictly smaller set with a large enumeration. -/
theorem thin (p f : InfNat) :
    ∃ q : InfNat, strictAlmostSubset q p ∧ ∀ n, f.1 n ≤ q.1 n := by
  have hm : StrictMono fun n => p.1 (2 * f.1 n) := fun x y h => p.2 (by
    have := f.2 h
    omega)
  refine ⟨⟨_, hm⟩, ⟨⟨0, fun i _ => ⟨2 * f.1 i, rfl⟩⟩, ?_⟩, fun n => ?_⟩
  · rintro ⟨N, hN⟩
    obtain ⟨j, hj⟩ := hN (2 * N + 1) (by omega)
    have hj' : p.1 (2 * f.1 j) = p.1 (2 * N + 1) := hj
    have := p.2.injective hj'
    omega
  · show f.1 n ≤ p.1 (2 * f.1 n)
    have := self_le p (2 * f.1 n)
    omega

/-! ### the cardinals `b` and `d` -/

theorem univ_unbounded : ¬ IsBounded (Set.univ : Set InfNat) := by
  rintro ⟨g, hg⟩
  obtain ⟨a, ha⟩ := exists_ge (fun n => g n + 1)
  obtain ⟨N, hN⟩ := hg a (Set.mem_univ _)
  have h1 : g N + 1 ≤ a.1 N := ha N
  have h2 : a.1 N ≤ g N := hN N le_rfl
  omega

theorem univ_dom : IsDominating (Set.univ : Set InfNat) := by
  intro f
  obtain ⟨a, ha⟩ := exists_ge f
  exact ⟨a, Set.mem_univ _, 0, fun n _ => ha n⟩

theorem dom_unbounded {D : Set InfNat} (hD : IsDominating D) : ¬ IsBounded D := by
  rintro ⟨g, hg⟩
  obtain ⟨a, ha, N, hN⟩ := hD (fun n => g n + 1)
  obtain ⟨M, hM⟩ := hg a ha
  have h1 : g (max N M) + 1 ≤ a.1 (max N M) := hN _ (le_max_left _ _)
  have h2 : a.1 (max N M) ≤ g (max N M) := hM (max N M) (le_max_right _ _)
  omega

theorem bNum_mem : ∃ X : Set InfNat, #X = boundingNum ∧ ¬ IsBounded X := by
  have h : ({κ : Cardinal.{0} | ∃ X : Set InfNat, #X = κ ∧ ¬ IsBounded X}).Nonempty :=
    ⟨_, Set.univ, rfl, univ_unbounded⟩
  exact csInf_mem h

theorem dNum_mem : ∃ X : Set InfNat, #X = dominatingNum ∧ IsDominating X := by
  have h : ({κ : Cardinal.{0} | ∃ X : Set InfNat, #X = κ ∧ IsDominating X}).Nonempty :=
    ⟨_, Set.univ, rfl, univ_dom⟩
  exact csInf_mem h

theorem b_le {X : Set InfNat} (hX : ¬ IsBounded X) : boundingNum ≤ #X :=
  csInf_le' ⟨X, rfl, hX⟩

theorem d_le {X : Set InfNat} (hX : IsDominating X) : dominatingNum ≤ #X :=
  csInf_le' ⟨X, rfl, hX⟩

theorem bounded_of_lt {X : Set InfNat} (h : #X < boundingNum) : IsBounded X := by
  by_contra hX
  exact absurd (b_le hX) (not_le.2 h)

theorem b_le_d : boundingNum ≤ dominatingNum := by
  obtain ⟨D, hD, hdom⟩ := dNum_mem
  rw [← hD]
  exact b_le (dom_unbounded hdom)

theorem d_le_c : dominatingNum ≤ Cardinal.continuum := by
  refine (d_le univ_dom).trans ?_
  rw [Cardinal.mk_univ]
  refine (Cardinal.mk_subtype_le _).trans ?_
  have h : #(ℕ → ℕ) = Cardinal.continuum := by
    rw [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
  exact h.le

/-! ### cofinality of decreasing sequences -/

theorem wk {W : Type} [LinearOrder W] {u : W → InfNat}
    (hu : ∀ α β, α < β → strictAlmostSubset (u β) (u α)) :
    ∀ α β, α ≤ β → almostSubset (u β) (u α) := by
  intro α β h
  rcases h.eq_or_lt with h | h
  · rw [h]
    exact as_refl _
  · exact (hu _ _ h).1

theorem bd_of_cofinal {W : Type} [LinearOrder W] {u : W → InfNat}
    (hu : ∀ α β, α ≤ β → almostSubset (u β) (u α)) {C : Set W} (hC : IsCofinal C)
    (hb : IsBounded (u '' C)) : IsBounded (Set.range u) := by
  obtain ⟨g, hg⟩ := hb
  refine ⟨fun n => g (2 * n), ?_⟩
  rintro _ ⟨α, rfl⟩
  obtain ⟨β, hβ, hαβ⟩ := hC α
  exact bd_of_as (hu α β hαβ) (hg _ ⟨β, hβ, rfl⟩)

theorem b_le_cof {W : Type} [LinearOrder W] {u : W → InfNat}
    (hu : ∀ α β, α ≤ β → almostSubset (u β) (u α)) (hb : ¬ IsBounded (Set.range u)) :
    boundingNum ≤ Order.cof W := by
  obtain ⟨C, hC, hc⟩ := Order.exists_cof_eq W
  rw [← hc]
  have h : ¬ IsBounded (u '' C) := fun h => hb (bd_of_cofinal hu hC h)
  exact (b_le h).trans Cardinal.mk_image_le

theorem cof_le_d {W : Type} [LinearOrder W] {u : W → InfNat}
    (hu : ∀ α β, α ≤ β → almostSubset (u β) (u α)) (hb : ¬ IsBounded (Set.range u)) :
    Order.cof W ≤ dominatingNum := by
  obtain ⟨D, hD, hdom⟩ := dNum_mem
  have h1 : ∀ a : D, ∃ α : W, ¬ eventuallyLe (u α).1 a.1.1 := by
    intro a
    by_contra h
    refine hb ⟨a.1.1, ?_⟩
    rintro _ ⟨α, rfl⟩
    by_contra h2
    exact h ⟨α, h2⟩
  choose α hα using h1
  have hcof : IsCofinal (Set.range α) := by
    by_contra hn
    rw [not_isCofinal_iff] at hn
    obtain ⟨β, hβ⟩ := hn
    obtain ⟨a, ha, hle⟩ := hdom (fun n => (u β).1 (2 * n))
    exact hα ⟨a, ha⟩ (el_trans (dbl (hu _ _ (hβ _ ⟨⟨a, ha⟩, rfl⟩).le)) hle)
  rw [← hD]
  exact (Order.cof_le hcof).trans Cardinal.mk_range_le

theorem mk_Iio_lt {κ : Cardinal.{0}} (a : κ.ord.ToType) : #(Set.Iio a) < κ := by
  have h : Ordinal.typein (α := κ.ord.ToType) (· < ·) a < κ.ord := Ordinal.typein_lt_self a
  have h3 := Cardinal.lt_ord.1 h
  exact h3

theorem exists_gt_all {W : Type} [LinearOrder W] {ι : Type} (h : #ι < Order.cof W)
    (f : ι → W) : ∃ w, ∀ i, f i < w := by
  have hn : ¬ IsCofinal (Set.range f) := fun hc =>
    absurd ((Order.cof_le hc).trans Cardinal.mk_range_le) (not_le.2 h)
  rw [not_isCofinal_iff] at hn
  obtain ⟨w, hw⟩ := hn
  exact ⟨w, fun i => hw _ ⟨i, rfl⟩⟩

/-- Transfinite recursion with a choice at each stage. -/
theorem wrec {B : Type} [LinearOrder B] [WellFoundedLT B] {T : Type} [Nonempty T]
    (P : ∀ a : B, (Set.Iio a → T) → T → Prop) :
    ∃ s : B → T, ∀ a, (∃ t, P a (fun b => s b.1) t) → P a (fun b => s b.1) (s a) := by
  let F : ∀ a : B, (∀ b, b < a → T) → T := fun a g =>
    Classical.epsilon (P a (fun b => g b.1 b.2))
  let s : B → T := (wellFounded_lt (α := B)).fix F
  have e : ∀ a, s a = Classical.epsilon (P a (fun b => s b.1)) := fun a =>
    (wellFounded_lt (α := B)).fix_eq F a
  refine ⟨s, fun a h => ?_⟩
  have h2 := Classical.epsilon_spec h
  rw [← e a] at h2
  exact h2

theorem cof_seq (W : Type) [LinearOrder W] [WellFoundedLT W] :
    ∃ e : (Order.cof W).ord.ToType → W, StrictMono e ∧ IsCofinal (Set.range e) := by
  obtain ⟨S, hS, ht⟩ := Ordinal.exists_ord_cof_eq W
  obtain ⟨i⟩ := Ordinal.type_eq.1 ((Ordinal.type_toType _).trans ht.symm)
  refine ⟨fun x => (i x).1, fun x y h => ?_, fun w => ?_⟩
  · exact Subtype.coe_lt_coe.2 (i.map_rel_iff.2 h)
  · obtain ⟨z, hz, hwz⟩ := hS w
    refine ⟨z, ⟨i.symm ⟨z, hz⟩, ?_⟩, hwz⟩
    show (i (i.symm ⟨z, hz⟩)).1 = z
    rw [RelIso.apply_symm_apply]

theorem pseudo_of_small {W : Type} [LinearOrder W] [WellFoundedLT W] {u : W → InfNat}
    (hu : ∀ α β, α < β → strictAlmostSubset (u β) (u α))
    (hT : ¬ ∃ s : (Order.cof W).ord.ToType → InfNat, IsTower (Order.cof W).ord s) :
    ∃ p : InfNat, ∀ α, almostSubset p (u α) := by
  obtain ⟨e, he, hc⟩ := cof_seq W
  by_contra hp
  refine hT ⟨fun x => u (e x), fun x y h => hu _ _ (he h), ?_⟩
  rintro ⟨p, hp'⟩
  refine hp ⟨p, fun α => ?_⟩
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hc α
  have h1 : almostSubset p (u (e x)) := hp' _ ⟨x, rfl⟩
  exact as_trans h1 (wk hu _ _ hx)

theorem pseudo_countable {W : Type} [LinearOrder W] [Countable W] {u : W → InfNat}
    (hu : ∀ α β, α < β → strictAlmostSubset (u β) (u α)) :
    ∃ p : InfNat, ∀ α, almostSubset p (u α) := by
  rcases isEmpty_or_nonempty W with h | h
  · exact ⟨⟨id, strictMono_id⟩, fun α => (h.false α).elim⟩
  obtain ⟨e, he⟩ := exists_surjective_nat W
  have hM : ∀ n : ℕ, ∃ M : W, ∀ i ≤ n, e i ≤ M := by
    intro n
    induction n with
    | zero => exact ⟨e 0, fun i hi => by rw [Nat.le_zero.1 hi]⟩
    | succ n ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max M (e (n + 1)), fun i hi => ?_⟩
      rcases Nat.lt_or_ge n i with h | h
      · have h2 : i = n + 1 := by omega
        rw [h2]
        exact le_max_right _ _
      · exact (hM i h).trans (le_max_left _ _)
  have hx : ∀ n m : ℕ, ∃ x, m < x ∧ ∀ i ≤ n, ∃ j, (u (e i)).1 j = x := by
    intro n m
    obtain ⟨M, hM⟩ := hM n
    have h1 : ∀ i, ∃ N : ℕ, i ≤ n → ∀ k ≥ N, ∃ j, (u (e i)).1 j = (u M).1 k := by
      intro i
      by_cases hi : i ≤ n
      · obtain ⟨N, hN⟩ := wk hu _ _ (hM i hi)
        exact ⟨N, fun _ => hN⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose N hN using h1
    obtain ⟨K, hK⟩ : ∃ K, K = (Finset.range (n + 1)).sup N + m + 1 := ⟨_, rfl⟩
    refine ⟨(u M).1 K, ?_, fun i hi => hN i hi K ?_⟩
    · have := self_le (u M) K
      omega
    · have h3 : N i ≤ (Finset.range (n + 1)).sup N :=
        Finset.le_sup (f := N) (Finset.mem_range.2 (by omega))
      show N i ≤ K
      omega
  choose x hx1 hx2 using hx
  let p : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ) (x 0 0) (fun k r => x (k + 1) r) n
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun n => hx1 (n + 1) (p n)
  have hp2 : ∀ n, ∀ i ≤ n, ∃ j, (u (e i)).1 j = p n := by
    intro n
    cases n with
    | zero => exact hx2 0 0
    | succ n => exact hx2 (n + 1) (p n)
  refine ⟨⟨p, hp⟩, fun α => ?_⟩
  obtain ⟨i, rfl⟩ := he α
  exact ⟨i, fun n hn => hp2 n i hn⟩

/-! ### constructions of unbounded towers of height `b` -/

/-- If no cardinal below `b` is the height of a tower, a recursion of length `b` works. -/
theorem thmA (hT : ∀ κ < boundingNum, ¬ ∃ s : κ.ord.ToType → InfNat, IsTower κ.ord s) :
    AxiomBT := by
  obtain ⟨X, hX, hXu⟩ := bNum_mem
  have hcard : #(boundingNum.ord.ToType) = #X := by rw [Cardinal.mk_ord_toType, hX]
  obtain ⟨f⟩ := Cardinal.eq.1 hcard
  obtain ⟨s, hs⟩ := wrec (B := boundingNum.ord.ToType) (T := InfNat)
    (fun a g t => (∀ b, strictAlmostSubset t (g b)) ∧ ∀ n, (f a).1.1 n ≤ t.1 n)
  have key : ∀ a, (∀ b : Set.Iio a, strictAlmostSubset (s a) (s b.1)) ∧
      ∀ n, (f a).1.1 n ≤ (s a).1 n := by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a ih =>
      refine hs a ?_
      have hd : ∀ α β : Set.Iio a, α < β → strictAlmostSubset (s β.1) (s α.1) :=
        fun α β h => (ih β.1 β.2).1 ⟨α.1, h⟩
      have hlt : Order.cof (Set.Iio a) < boundingNum :=
        (Order.cof_le_cardinalMk _).trans_lt (mk_Iio_lt a)
      obtain ⟨p, hp⟩ := pseudo_of_small (u := fun α : Set.Iio a => s α.1) hd (hT _ hlt)
      obtain ⟨q, hq1, hq2⟩ := thin p (f a).1
      exact ⟨q, fun b => ⟨as_trans hq1.1 (hp b), fun hh => hq1.2 (as_trans (hp b) hh)⟩, hq2⟩
  have hub : ¬ IsBounded (Set.range s) := by
    rintro ⟨g, hg⟩
    refine hXu ⟨g, fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := f.surjective ⟨x, hx⟩
    have h1 := (key a).2
    rw [ha] at h1
    exact el_trans ⟨0, fun n _ => h1 n⟩ (hg _ ⟨a, rfl⟩)
  exact ⟨s, ⟨fun α β h => (key β).1 ⟨α, h⟩, no_pseudo hub⟩, hub⟩

/-- A weakly decreasing unbounded sequence of cofinality at most `b` gives `BT`. -/
theorem thmC {W : Type} [LinearOrder W] {u : W → InfNat}
    (hu : ∀ α β, α ≤ β → almostSubset (u β) (u α)) (hb : ¬ IsBounded (Set.range u))
    (hle : Order.cof W ≤ boundingNum) : AxiomBT := by
  have hcof : Order.cof W = boundingNum := le_antisymm hle (b_le_cof hu hb)
  obtain ⟨C, hC, hc⟩ := Order.exists_cof_eq W
  have hcard : #(boundingNum.ord.ToType) = #C := by rw [Cardinal.mk_ord_toType, hc, hcof]
  obtain ⟨c⟩ := Cardinal.eq.1 hcard
  have hne : Nonempty W := by
    by_contra h
    refine hb ⟨fun _ => 0, ?_⟩
    rintro _ ⟨α, _⟩
    exact absurd ⟨α⟩ h
  have hsep : ∀ w, ∃ w', w ≤ w' ∧ ¬ almostSubset (u w) (u w') := by
    intro w
    by_contra h
    refine no_pseudo hb ⟨u w, ?_⟩
    rintro _ ⟨α, rfl⟩
    by_contra h1
    exact h ⟨max w α, le_max_left _ _,
      fun h2 => h1 (as_trans h2 (hu _ _ (le_max_right _ _)))⟩
  choose σ hσ1 hσ2 using hsep
  obtain ⟨v, hv⟩ := wrec (B := boundingNum.ord.ToType) (T := W)
    (fun a g t => (∀ b, σ (g b) < t) ∧ (c a).1 ≤ t)
  have key : ∀ a, (∀ b : Set.Iio a, σ (v b.1) < v a) ∧ (c a).1 ≤ v a := by
    intro a
    refine hv a ?_
    have hlt : #(Set.Iio a) < Order.cof W := by
      rw [hcof]
      exact mk_Iio_lt a
    obtain ⟨w, hw⟩ := exists_gt_all hlt (fun b => σ (v b.1))
    exact ⟨max w (c a).1, fun b => (hw b).trans_le (le_max_left _ _), le_max_right _ _⟩
  have hub : ¬ IsBounded (Set.range fun a => u (v a)) := by
    intro h
    have hcv : IsCofinal (Set.range v) := by
      intro w
      obtain ⟨z, hz, hwz⟩ := hC w
      obtain ⟨a, ha⟩ := c.surjective ⟨z, hz⟩
      refine ⟨v a, ⟨a, rfl⟩, hwz.trans ?_⟩
      have h1 := (key a).2
      rw [ha] at h1
      exact h1
    refine hb (bd_of_cofinal hu hcv ?_)
    have e : u '' Set.range v = Set.range (fun a => u (v a)) := (Set.range_comp u v).symm
    rw [e]
    exact h
  refine ⟨fun a => u (v a), ⟨fun α β h => ?_, no_pseudo hub⟩, hub⟩
  have h1 : σ (v α) < v β := (key β).1 ⟨α, h⟩
  exact ⟨hu _ _ ((hσ1 _).trans h1.le),
    fun h2 => hσ2 (v α) (as_trans h2 (hu _ _ h1.le))⟩

/-- If `b < d`, a `≤*`-increasing unbounded sequence that is not dominating gives a
decreasing sequence of sets `{n | F α n < g n}`. -/
theorem thmB (hlt : boundingNum < dominatingNum) : AxiomBT := by
  obtain ⟨X, hX, hXu⟩ := bNum_mem
  have hcard : #(boundingNum.ord.ToType) = #X := by rw [Cardinal.mk_ord_toType, hX]
  obtain ⟨f⟩ := Cardinal.eq.1 hcard
  obtain ⟨F, hF⟩ := wrec (B := boundingNum.ord.ToType) (T := InfNat)
    (fun a g t => (∀ b, eventuallyLe (g b).1 t.1) ∧ ∀ n, (f a).1.1 n ≤ t.1 n)
  have key : ∀ a, (∀ b : Set.Iio a, eventuallyLe (F b.1).1 (F a).1) ∧
      ∀ n, (f a).1.1 n ≤ (F a).1 n := by
    intro a
    refine hF a ?_
    obtain ⟨g, hg⟩ := bounded_of_lt (X := Set.range fun b : Set.Iio a => F b.1)
      (Cardinal.mk_range_le.trans_lt (mk_Iio_lt a))
    obtain ⟨t, ht⟩ := exists_ge (fun n => max (g n) ((f a).1.1 n))
    exact ⟨t, fun b => el_trans (hg _ ⟨b, rfl⟩) ⟨0, fun n _ => (le_max_left _ _).trans (ht n)⟩,
      fun n => (le_max_right _ _).trans (ht n)⟩
  have hnd : ¬ IsDominating (Set.range F) := by
    intro h
    have h2 : #(Set.range F) ≤ boundingNum :=
      Cardinal.mk_range_le.trans (Cardinal.mk_ord_toType _).le
    exact absurd ((d_le h).trans h2) (not_le.2 hlt)
  have hh : ∃ h : ℕ → ℕ, ∀ a, ¬ eventuallyLe h (F a).1 := by
    by_contra hn
    apply hnd
    intro h
    by_contra h2
    exact hn ⟨h, fun a ha => h2 ⟨F a, ⟨a, rfl⟩, ha⟩⟩
  obtain ⟨h, hh⟩ := hh
  obtain ⟨g, hg⟩ := exists_ge h
  have hinf : ∀ a, ∀ m, ∃ n, m ≤ n ∧ (F a).1 n < g.1 n := by
    intro a m
    by_contra hn
    refine hh a ⟨m, fun n hmn => ?_⟩
    by_contra h3
    exact hn ⟨n, hmn, (not_le.1 h3).trans_le (hg n)⟩
  have hex : ∀ a, ∃ v : InfNat, (∀ n, (F a).1 (v.1 n) < g.1 (v.1 n)) ∧
      ∀ n, (F a).1 n < g.1 n → ∃ j, v.1 j = n := fun a =>
    exists_enum (fun n => (F a).1 n < g.1 n) (hinf a)
  choose u hu1 hu2 using hex
  have hdec : ∀ α β, α ≤ β → almostSubset (u β) (u α) := by
    intro α β hab
    rcases hab.eq_or_lt with hab | hab
    · rw [hab]
      exact as_refl _
    · obtain ⟨N, hN⟩ := (key β).1 ⟨α, hab⟩
      refine ⟨N, fun i hi => hu2 α _ ?_⟩
      exact (hN _ (le_trans hi (self_le (u β) i))).trans_lt (hu1 β i)
  have hub : ¬ IsBounded (Set.range u) := by
    rintro ⟨G, hG⟩
    refine hXu ⟨fun n => g.1 (G n), fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := f.surjective ⟨x, hx⟩
    have h1 := (key a).2
    rw [ha] at h1
    obtain ⟨N, hN⟩ := hG _ ⟨a, rfl⟩
    refine ⟨N, fun n hn => ?_⟩
    calc x.1 n ≤ (F a).1 n := h1 n
      _ ≤ (F a).1 ((u a).1 n) := (F a).2.monotone (self_le _ _)
      _ ≤ g.1 ((u a).1 n) := (hu1 a n).le
      _ ≤ g.1 (G n) := g.2.monotone (hN n hn)
  exact thmC hdec hub ((Order.cof_le_cardinalMk _).trans (Cardinal.mk_ord_toType _).le)

/-! ### the tower number -/

theorem exists_tower_le :
    ∃ κ ≤ boundingNum, ∃ s : κ.ord.ToType → InfNat, IsTower κ.ord s := by
  by_contra h
  obtain ⟨s, hs⟩ := thmA (fun κ hκ hT => h ⟨κ, hκ.le, hT⟩)
  exact h ⟨_, le_rfl, s, hs.1⟩

theorem t_le {κ : Cardinal.{0}} (hT : ∃ s : κ.ord.ToType → InfNat, IsTower κ.ord s) :
    towerNum ≤ κ := csInf_le' hT

theorem t_le_b : towerNum ≤ boundingNum := by
  obtain ⟨κ, hκ, hT⟩ := exists_tower_le
  exact (t_le hT).trans hκ

theorem aleph1_le_t : Cardinal.aleph 1 ≤ towerNum := by
  obtain ⟨κ, hκ, hT⟩ := exists_tower_le
  have hne : ({κ : Cardinal.{0} | ∃ s : κ.ord.ToType → InfNat, IsTower κ.ord s}).Nonempty :=
    ⟨κ, hT⟩
  refine le_csInf hne ?_
  rintro c ⟨s, hs⟩
  by_contra hc
  have h1 : c ≤ ℵ₀ := Cardinal.lt_aleph_one_iff.1 (not_le.1 hc)
  have : Countable c.ord.ToType :=
    Cardinal.mk_le_aleph0_iff.1 ((Cardinal.mk_ord_toType c).le.trans h1)
  obtain ⟨p, hp⟩ := pseudo_countable (u := s) hs.1
  refine hs.2 ⟨p, ?_⟩
  rintro _ ⟨α, rfl⟩
  exact hp α

theorem bt_of_eq (h : towerNum = boundingNum) : AxiomBT := by
  refine thmA (fun κ hκ hT => ?_)
  rw [← h] at hκ
  exact absurd (t_le hT) (not_le.2 hκ)

end OMA.UT

open OMA.S_mo_238718 OMA.UT in
theorem OMA.solution : type_of% @OMA.S_mo_238718.main := by
  refine ⟨⟨aleph1_le_t, t_le_b, b_le_d, d_le_c⟩, fun X h => no_pseudo h, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ s
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, no_pseudo h.2⟩, h.2⟩⟩
  · intro θ s h
    have hu := wk (u := s) h.1.1
    rw [← Ordinal.cof_toType]
    exact ⟨b_le_cof hu h.2, cof_le_d hu h.2⟩
  · rintro (h | h)
    · exact bt_of_eq h
    · exact thmB h
  · intro hc
    exact bt_of_eq (le_antisymm t_le_b ((b_le_d.trans d_le_c).trans (hc.le.trans aleph1_le_t)))
  · constructor
    · rintro ⟨κ, s, hs⟩
      have hu := wk (u := s) hs.1.1
      by_cases hle : Order.cof κ.ord.ToType ≤ boundingNum
      · exact thmC hu hs.2 hle
      · exact thmB ((not_le.1 hle).trans_le (cof_le_d hu hs.2))
    · rintro ⟨s, hs⟩
      exact ⟨_, s, hs⟩
