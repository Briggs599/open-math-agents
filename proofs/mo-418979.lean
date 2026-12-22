import OMAStatements.S_mo_418979

namespace D265Z

open ZFSet Cardinal Ordinal

section P1

variable (M : Set ZFSet.{0})

theorem p1_sep_eq (X Y : ZFSet.{0}) (h : ∀ z ∈ Y, z ∈ X) : Y = X.sep (fun z => z ∈ Y) :=
  ZFSet.ext fun z => by
    rw [ZFSet.mem_sep]
    exact ⟨fun hz => ⟨h z hz, hz⟩, fun hz => hz.2⟩

theorem p1_empty (hSep : ∀ X ∈ M, ∀ P : ZFSet.{0} → Prop, X.sep P ∈ M) (X : ZFSet.{0})
    (hX : X ∈ M) : (∅ : ZFSet.{0}) ∈ M := by
  rw [p1_sep_eq X ∅ (fun z hz => absurd hz (ZFSet.notMem_empty z))]
  exact hSep X hX _

theorem p1_single (hSep : ∀ X ∈ M, ∀ P : ZFSet.{0} → Prop, X.sep P ∈ M)
    (hRefl : ∀ S : Finset ZFSet.{0}, (∀ x ∈ S, x ∈ M) →
      ∃ α : Ordinal.{0}, V_ α ∈ M ∧ ∀ x ∈ S, x ∈ V_ α) (a : ZFSet.{0}) (ha : a ∈ M) :
    ({a} : ZFSet.{0}) ∈ M := by
  classical
  obtain ⟨α, hV, hS⟩ := hRefl {a} (fun x hx => by
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact ha)
  rw [p1_sep_eq (V_ α) {a} (fun z hz => by
    rw [ZFSet.mem_singleton] at hz
    rw [hz]
    exact hS a (Finset.mem_singleton_self a))]
  exact hSep _ hV _

theorem p1_pair (hSep : ∀ X ∈ M, ∀ P : ZFSet.{0} → Prop, X.sep P ∈ M)
    (hRefl : ∀ S : Finset ZFSet.{0}, (∀ x ∈ S, x ∈ M) →
      ∃ α : Ordinal.{0}, V_ α ∈ M ∧ ∀ x ∈ S, x ∈ V_ α) (a : ZFSet.{0}) (ha : a ∈ M)
    (b : ZFSet.{0}) (hb : b ∈ M) : ({a, b} : ZFSet.{0}) ∈ M := by
  classical
  obtain ⟨α, hV, hS⟩ := hRefl {a, b} (fun x hx => by
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · rw [h]; exact ha
    · rw [h]; exact hb)
  rw [p1_sep_eq (V_ α) {a, b} (fun z hz => by
    rw [ZFSet.mem_pair] at hz
    rcases hz with h | h
    · rw [h]; exact hS a (by simp)
    · rw [h]; exact hS b (by simp))]
  exact hSep _ hV _

theorem part1 :
    ∀ M : Set ZFSet.{0},
      (∀ x ∈ M, ∀ y, y ∈ x → y ∈ M) →
      (∀ X ∈ M, ∀ P : ZFSet.{0} → Prop, X.sep P ∈ M) →
      (∀ S : Finset ZFSet.{0}, (∀ x ∈ S, x ∈ M) →
        ∃ α : Ordinal.{0}, V_ α ∈ M ∧ ∀ x ∈ S, x ∈ V_ α) →
      (∃ α : Ordinal.{0}, V_ α ∈ M ∧ (∅ : ZFSet.{0}) ∈ V_ α ∧
        ∀ x ∈ V_ α, insert x x ∈ V_ α) →
      (∀ A ∈ M, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ A, F x ∈ M) →
        ∃ α : Ordinal.{0}, V_ α ∈ M ∧ ∀ x ∈ A, F x ∈ V_ α) →
      (∅ : ZFSet.{0}) ∈ M ∧
      (∀ a ∈ M, ∀ b ∈ M, ({a, b} : ZFSet.{0}) ∈ M) ∧
      (∀ A ∈ M, ⋃₀ A ∈ M) ∧
      (∀ A ∈ M, powerset A ∈ M) ∧
      ZFSet.omega.{0} ∈ M ∧
      (∀ A ∈ M, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ A, F x ∈ M) →
        ∃ Y ∈ M, ∀ y, y ∈ Y ↔ ∃ x ∈ A, F x = y) ∧
      (∀ A ∈ M, (∀ x ∈ A, x.Nonempty) →
        ∃ G ∈ M, ∀ x ∈ A, ∃ y ∈ x, ZFSet.pair x y ∈ G ∧
          ∀ z, ZFSet.pair x z ∈ G → z = y) := by
  intro M htrans hSep hRefl hInf hImg
  obtain ⟨α0, hV0, h00, hsucc0⟩ := hInf
  have hpair := p1_pair M hSep hRefl
  refine ⟨p1_empty M hSep _ hV0, hpair, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨α, hV, hS⟩ := hImg A hA id (fun x hx => htrans A hA x hx)
    rw [p1_sep_eq (V_ α) (⋃₀ A) (fun z hz => by
      obtain ⟨y, hy, hzy⟩ := ZFSet.mem_sUnion.mp hz
      exact ZFSet.isTransitive_vonNeumann α y (hS y hy) hzy)]
    exact hSep _ hV _
  · intro A hA
    classical
    obtain ⟨α, hV, hS⟩ := hRefl {A} (fun x hx => by
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact hA)
    have hAV : A ∈ V_ α := hS A (Finset.mem_singleton_self A)
    rw [p1_sep_eq (V_ α) (powerset A) (fun z hz =>
      ZFSet.mem_vonNeumann_of_subset (ZFSet.mem_powerset.mp hz) hAV)]
    exact hSep _ hV _
  · have key : ∀ k : ℕ, ZFSet.mk (PSet.ofNat k) ∈ V_ α0 := by
      intro k
      induction k with
      | zero => exact h00
      | succ k ih => exact hsucc0 _ ih
    have hsub : ∀ z ∈ ZFSet.omega.{0}, z ∈ V_ α0 := by
      intro z hz
      induction z using Quotient.inductionOn with
      | h x =>
        have hz' : x ∈ PSet.omega := ZFSet.mk_mem_iff.mp hz
        obtain ⟨⟨k⟩, hk⟩ := PSet.mem_def.mp hz'
        have e : (⟦x⟧ : ZFSet.{0}) = ZFSet.mk (PSet.ofNat k) := ZFSet.eq.mpr hk
        rw [e]
        exact key k
    rw [p1_sep_eq (V_ α0) ZFSet.omega hsub]
    exact hSep _ hV0 _
  · intro A hA F hF
    obtain ⟨α, hV, hS⟩ := hImg A hA F hF
    refine ⟨(V_ α).sep (fun y => ∃ x ∈ A, F x = y), hSep _ hV _, fun y => ?_⟩
    rw [ZFSet.mem_sep]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨x, hx, rfl⟩ := h
      exact hS x hx
  · intro A hA hne
    classical
    let c : ZFSet.{0} → ZFSet.{0} := fun x =>
      if h : x.Nonempty then Classical.choose h else ∅
    have hcm : ∀ x ∈ A, c x ∈ x := by
      intro x hx
      have h := hne x hx
      simp only [c, dif_pos h]
      exact Classical.choose_spec h
    have hFM : ∀ x ∈ A, ZFSet.pair x (c x) ∈ M := by
      intro x hx
      have hxM : x ∈ M := htrans A hA x hx
      have hcM : c x ∈ M := htrans x hxM _ (hcm x hx)
      exact hpair _ (p1_single M hSep hRefl x hxM) _ (hpair x hxM (c x) hcM)
    obtain ⟨β, hVβ, hSβ⟩ := hImg A hA (fun x => ZFSet.pair x (c x)) hFM
    refine ⟨(V_ β).sep (fun z => ∃ x ∈ A, z = ZFSet.pair x (c x)), hSep _ hVβ _,
      fun x hx => ⟨c x, hcm x hx, ?_, ?_⟩⟩
    · rw [ZFSet.mem_sep]
      exact ⟨hSβ x hx, x, hx, rfl⟩
    · intro z hz
      rw [ZFSet.mem_sep] at hz
      obtain ⟨_, x', _, he⟩ := hz
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp he
      subst h1
      exact h2

end P1

section P2

theorem part2 (β : Ordinal.{0}) (S : Finset ZFSet.{0})
    (f : ℕ → ZFSet.{0} → ZFSet.{0}) (g : ℕ → ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :
    ∃ α : Ordinal.{0}, β ≤ α ∧
      (∀ x ∈ S, x ∈ V_ α) ∧
      (∀ n, ∀ x ∈ V_ α, f n x ∈ V_ α) ∧
      (∀ n, ∀ x ∈ V_ α, ∀ y ∈ V_ α, g n x y ∈ V_ α) := by
  let R : Ordinal.{0} → ZFSet.{0} := fun γ =>
    ZFSet.range (fun p : ℕ × (V_ γ) × (V_ γ) =>
      ({f p.1 p.2.1, g p.1 p.2.1 p.2.2} : ZFSet.{0}))
  let nx : Ordinal.{0} → Ordinal.{0} := fun γ => max γ (rank (R γ))
  let o0 : Ordinal.{0} := max β (S.sup fun x => Order.succ (rank x))
  let o : ℕ → Ordinal.{0} := fun k => nx^[k] o0
  have hstep : ∀ k, o (k + 1) = nx (o k) := fun k => Function.iterate_succ_apply' nx k o0
  have hmono : Monotone o := monotone_nat_of_le_succ fun k => by
    rw [hstep k]
    exact le_max_left _ _
  have hbdd : BddAbove (Set.range o) := Ordinal.bddAbove_range o
  have hle : ∀ k, o k ≤ ⨆ k, o k := fun k => le_ciSup hbdd k
  have hlt : ∀ x ∈ V_ (⨆ k, o k), ∃ k, x ∈ V_ (o k) := by
    intro x hx
    rw [ZFSet.mem_vonNeumann] at hx
    obtain ⟨k, hk⟩ := (lt_ciSup_iff hbdd).mp hx
    exact ⟨k, ZFSet.mem_vonNeumann.mpr hk⟩
  have hclose : ∀ k n (x y : ZFSet.{0}) (hx : x ∈ V_ (o k)) (hy : y ∈ V_ (o k)),
      f n x ∈ V_ (o (k + 1)) ∧ g n x y ∈ V_ (o (k + 1)) := by
    intro k n x y hx hy
    have hmem : ({f n x, g n x y} : ZFSet.{0}) ∈ R (o k) :=
      ZFSet.mem_range.mpr ⟨(n, ⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
    have hr := ZFSet.rank_lt_of_mem hmem
    have hR : rank (R (o k)) ≤ o (k + 1) := by
      rw [hstep k]
      exact le_max_right _ _
    constructor
    · rw [ZFSet.mem_vonNeumann]
      exact ((ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (Or.inl rfl))).trans hr).trans_le hR
    · rw [ZFSet.mem_vonNeumann]
      exact ((ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (Or.inr rfl))).trans hr).trans_le hR
  refine ⟨⨆ k, o k, (le_max_left _ _).trans (hle 0), fun x hx => ?_, fun n x hx => ?_,
    fun n x hx y hy => ?_⟩
  · rw [ZFSet.mem_vonNeumann]
    have h1 : Order.succ (rank x) ≤ S.sup fun x => Order.succ (rank x) :=
      Finset.le_sup (f := fun x => Order.succ (rank x)) hx
    exact (Order.lt_succ (rank x)).trans_le ((h1.trans (le_max_right _ _)).trans (hle 0))
  · obtain ⟨k, hk⟩ := hlt x hx
    exact ZFSet.vonNeumann_subset_of_le (hle (k + 1)) (hclose k n x x hk hk).1
  · obtain ⟨k1, hk1⟩ := hlt x hx
    obtain ⟨k2, hk2⟩ := hlt y hy
    have h1 : x ∈ V_ (o (max k1 k2)) :=
      ZFSet.vonNeumann_subset_of_le (hmono (le_max_left k1 k2)) hk1
    have h2 : y ∈ V_ (o (max k1 k2)) :=
      ZFSet.vonNeumann_subset_of_le (hmono (le_max_right k1 k2)) hk2
    exact ZFSet.vonNeumann_subset_of_le (hle _) (hclose _ n x y h1 h2).2

end P2

section P3

theorem bound (α : Ordinal.{0})
    (hR : ∀ a ∈ V_ α, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ α) →
      ∃ Y ∈ V_ α, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y)
    (a : ZFSet.{0}) (ha : a ∈ V_ α) (e : ZFSet.{0} → Ordinal.{0}) (he : ∀ z ∈ a, e z < α) :
    ∃ δ < α, ∀ z ∈ a, e z < δ := by
  obtain ⟨Y, hY, hYm⟩ := hR a ha (fun z => V_ (e z))
    (fun z hz => ZFSet.vonNeumann_mem_vonNeumann_iff.mpr (he z hz))
  refine ⟨rank Y, ZFSet.mem_vonNeumann.mp hY, fun z hz => ?_⟩
  have hm : V_ (e z) ∈ Y := (hYm _).mpr ⟨z, hz, rfl⟩
  have h := ZFSet.rank_lt_of_mem hm
  rwa [ZFSet.rank_vonNeumann] at h

theorem bound2 (α : Ordinal.{0})
    (hR : ∀ a ∈ V_ α, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ α) →
      ∃ Y ∈ V_ α, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y)
    (ι : Type) (f : ι → Ordinal.{0}) (hι : (#ι).ord < α) (hf : ∀ i, f i < α) :
    ∃ δ < α, ∀ i, f i < δ := by
  obtain ⟨β, hβ⟩ : ∃ β : Ordinal.{0}, β = (#ι).ord := ⟨_, rfl⟩
  rw [← hβ] at hι
  have hmk : #(Set.Iio β) = #(ULift.{1} ι) := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_uLift, hβ, Cardinal.card_ord]
  obtain ⟨E⟩ := Cardinal.eq.mp hmk
  let e' : Ordinal.{0} → Ordinal.{0} := fun γ => if h : γ < β then f (E ⟨γ, h⟩).down else 0
  have ha : β.toZFSet ∈ V_ α := by
    rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
    exact hι
  obtain ⟨δ, hδ, hb⟩ := bound α hR β.toZFSet ha (fun z => e' (rank z)) (fun z hz => by
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    show e' (rank γ.toZFSet) < α
    rw [Ordinal.rank_toZFSet]
    simp only [e', dif_pos hγ]
    exact hf _)
  refine ⟨δ, hδ, fun i => ?_⟩
  let p := E.symm ⟨i⟩
  have hz : p.1.toZFSet ∈ β.toZFSet := Ordinal.mem_toZFSet_iff.mpr ⟨p.1, p.2, rfl⟩
  have h := hb _ hz
  have e1 : e' (rank p.1.toZFSet) = f i := by
    rw [Ordinal.rank_toZFSet]
    show (if h : p.1 < β then f (E ⟨p.1, h⟩).down else 0) = f i
    rw [dif_pos (show p.1 < β from p.2), Subtype.coe_eta, Equiv.apply_symm_apply]
  rw [← e1]
  exact h

theorem part3 (α : Ordinal.{0}) (hω : ω < α) :
    (((∀ x ∈ V_ α, powerset x ∈ V_ α) ∧
        (∀ a ∈ V_ α, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ α) →
          ∃ Y ∈ V_ α, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y)) ↔
       (∃ κ : Cardinal.{0}, ℵ₀ < κ ∧ κ.IsRegular ∧ κ.IsStrongLimit ∧ α = κ.ord)) := by
  classical
  constructor
  · rintro ⟨hP, hR⟩
    have hsucc : ∀ γ < α, Order.succ γ < α := fun γ hγ => by
      have h1 : V_ γ ∈ V_ α := ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hγ
      have h2 := hP _ h1
      rw [← ZFSet.vonNeumann_succ] at h2
      exact ZFSet.vonNeumann_mem_vonNeumann_iff.mp h2
    have hord : α.card.ord = α := by
      refine (Cardinal.ord_card_le α).antisymm (not_lt.mp fun hlt => ?_)
      obtain ⟨δ, hδ, hb⟩ := bound2 α hR α.ToType
        (fun t => Ordinal.typein (α := α.ToType) (· < ·) t)
        (by rw [Cardinal.mk_toType]; exact hlt) (fun t => Ordinal.typein_lt_self t)
      obtain ⟨t, ht⟩ := Ordinal.typein_surj (α := α.ToType) (· < ·)
        (show δ < typeLT α.ToType by rw [Ordinal.type_toType]; exact hδ)
      have := hb t
      rw [ht] at this
      exact lt_irrefl _ this
    have hκ0 : ℵ₀ < α.card := by
      have h := hω
      rw [← hord] at h
      have h2 := Cardinal.lt_ord.mp h
      rwa [Ordinal.card_omega0] at h2
    have hreg : α.card.IsRegular := by
      refine ⟨hκ0.le, ?_⟩
      by_contra hc
      push_neg at hc
      rw [hord] at hc
      obtain ⟨ι, f, hf, hι⟩ := Ordinal.exists_lsub_cof α
      obtain ⟨δ, hδ, hb⟩ := bound2 α hR ι f
        (by
          calc (#ι).ord = α.cof.ord := by rw [hι]
            _ < α.card.ord := Cardinal.ord_lt_ord.mpr hc
            _ = α := hord)
        (fun i => hf ▸ Ordinal.lt_lsub f i)
      rw [← hf] at hδ
      obtain ⟨i, hi⟩ := Ordinal.lt_lsub_iff.mp hδ
      exact absurd (hb i) (not_lt.mpr hi)
    have hsl : α.card.IsStrongLimit := by
      refine ⟨(Cardinal.aleph0_pos.trans hκ0).ne', fun μ hμ => ?_⟩
      have hγ : μ.ord < α := hord ▸ Cardinal.ord_lt_ord.mpr hμ
      have hs : Order.succ μ.ord < α := hsucc _ hγ
      have hxV : V_ (Order.succ μ.ord) ∈ V_ α := ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hs
      have hcard : ZFSet.card (V_ (Order.succ μ.ord)) < α.card := by
        by_contra hc
        push_neg at hc
        have hle : #α.ToType ≤ #(Shrink (V_ (Order.succ μ.ord))) := by
          rw [Cardinal.mk_toType]
          exact hc
        obtain ⟨j⟩ := (Cardinal.le_def _ _).mp hle
        haveI hne : Nonempty α.ToType := by
          rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_toType]
          exact (Cardinal.aleph0_pos.trans hκ0).ne'
        let x := V_ (Order.succ μ.ord)
        let e : ZFSet.{0} → Ordinal.{0} := fun z =>
          if h : z ∈ x then
            Ordinal.typein (α := α.ToType) (· < ·) (Function.invFun j (equivShrink x ⟨z, h⟩))
          else 0
        obtain ⟨δ, hδ, hb⟩ := bound α hR x hxV e (fun z hz => by
          simp only [e, dif_pos hz]
          exact Ordinal.typein_lt_self _)
        obtain ⟨t, ht⟩ := Ordinal.typein_surj (α := α.ToType) (· < ·)
          (show δ < typeLT α.ToType by rw [Ordinal.type_toType]; exact hδ)
        have hz : ((equivShrink x).symm (j t)).1 ∈ x := ((equivShrink x).symm (j t)).2
        have h1 := hb _ hz
        have h2 : e ((equivShrink x).symm (j t)).1 = δ := by
          show (if h : ((equivShrink x).symm (j t)).1 ∈ x then
            Ordinal.typein (α := α.ToType) (· < ·)
              (Function.invFun j (equivShrink x ⟨((equivShrink x).symm (j t)).1, h⟩))
            else 0) = δ
          rw [dif_pos hz, Subtype.coe_eta, Equiv.apply_symm_apply,
            Function.leftInverse_invFun j.injective t, ht]
        rw [h2] at h1
        exact lt_irrefl _ h1
      have hμle : μ ≤ ZFSet.card (V_ μ.ord) := by
        have := Ordinal.card_le_card_vonNeumann μ.ord
        rwa [Cardinal.card_ord] at this
      calc (2 : Cardinal) ^ μ ≤ 2 ^ ZFSet.card (V_ μ.ord) :=
            Cardinal.power_le_power_left two_ne_zero hμle
        _ = ZFSet.card (V_ (Order.succ μ.ord)) := by
            rw [ZFSet.vonNeumann_succ, ZFSet.card_powerset]
        _ < α.card := hcard
    exact ⟨α.card, hκ0, hreg, hsl, hord.symm⟩
  · rintro ⟨κ, hκ0, hreg, hsl, rfl⟩
    have hinacc : Cardinal.IsInaccessible κ := Cardinal.isInaccessible_def.mpr ⟨hκ0, hreg, hsl⟩
    have hlim := Cardinal.isSuccLimit_ord hreg.aleph0_le
    constructor
    · intro x hx
      rw [ZFSet.mem_vonNeumann] at hx ⊢
      rw [ZFSet.rank_powerset]
      exact hlim.succ_lt hx
    · intro a ha F hF
      refine ⟨ZFSet.range (fun i : Shrink a => F ((equivShrink a).symm i).1), ?_, fun y => ?_⟩
      · rw [ZFSet.mem_vonNeumann, ZFSet.rank_range]
        apply Ordinal.iSup_lt_of_lt_cof
        · rw [hreg.cof_ord]
          have h1 : ZFSet.card a ≤ ZFSet.card (V_ (rank a)) :=
            ZFSet.card_mono (ZFSet.subset_vonNeumann.mpr le_rfl)
          rw [ZFSet.card_vonNeumann] at h1
          have h2 : Cardinal.preBeth (rank a) < κ := by
            rw [← hinacc.preBeth_ord]
            exact Cardinal.preBeth_lt_preBeth.mpr (ZFSet.mem_vonNeumann.mp ha)
          exact h1.trans_lt h2
        · intro i
          exact hlim.succ_lt (ZFSet.mem_vonNeumann.mp (hF _ ((equivShrink a).symm i).2))
      · rw [ZFSet.mem_range]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨_, ((equivShrink a).symm i).2, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨equivShrink a ⟨x, hx⟩, by simp⟩

end P3

end D265Z

open ZFSet Cardinal Ordinal in
theorem OMA.solution : type_of% @OMA.S_mo_418979.main :=
  ⟨D265Z.part1, fun β S f g => D265Z.part2 β S f g, fun α hω => D265Z.part3 α hω⟩
