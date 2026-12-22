import OMAStatements.S_mo_48221

namespace OMA.S_mo_48221
namespace D226

section Koszul
variable {m : ℕ} {A : Type} [AddCommGroup A]

def sgn (J : Finset (Fin m)) (j : Fin m) : ℤ := (-1) ^ (J.filter (· < j)).card

theorem smul_fsum {γ : Type} [DecidableEq γ] (c : ℤ) (s : Finset γ) (f : γ → A) :
    c • ∑ i ∈ s, f i = ∑ i ∈ s, c • f i := by
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, zsmul_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zsmul_add, ih]

def Dg (g : Finset (Fin m) → A) (J : Finset (Fin m)) : A :=
  ∑ j ∈ J, sgn J j • g (J.erase j)

theorem sgn_pair (K : Finset (Fin m)) (j k : Fin m) (hj : j ∈ K) (hk : k ∈ K) (hjk : j ≠ k) :
    sgn K j * sgn (K.erase j) k = -(sgn K k * sgn (K.erase k) j) := by
  unfold sgn
  rw [Finset.filter_erase, Finset.filter_erase]
  rcases lt_or_gt_of_ne hjk with h | h
  · have h1 : j ∈ K.filter (· < k) := Finset.mem_filter.2 ⟨hj, h⟩
    have h2 : k ∉ K.filter (· < j) := fun hh =>
      absurd (Finset.mem_filter.1 hh).2 (not_lt.2 (le_of_lt h))
    rw [Finset.erase_eq_self.2 h2, Finset.card_erase_of_mem h1]
    obtain ⟨c, hc⟩ : ∃ c, (K.filter (· < k)).card = c + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨j, h1⟩)).symm⟩
    rw [hc, Nat.add_sub_cancel, pow_succ]
    grind
  · have h1 : k ∈ K.filter (· < j) := Finset.mem_filter.2 ⟨hk, h⟩
    have h2 : j ∉ K.filter (· < k) := fun hh =>
      absurd (Finset.mem_filter.1 hh).2 (not_lt.2 (le_of_lt h))
    rw [Finset.erase_eq_self.2 h2, Finset.card_erase_of_mem h1]
    obtain ⟨c, hc⟩ : ∃ c, (K.filter (· < j)).card = c + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨k, h1⟩)).symm⟩
    rw [hc, Nat.add_sub_cancel, pow_succ]
    grind

theorem DD (g : Finset (Fin m) → A) (K : Finset (Fin m)) : Dg (Dg g) K = 0 := by
  unfold Dg
  simp only [smul_fsum, ← mul_zsmul]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hj, hk⟩ := Finset.mem_sigma.1 hx
    have hk' := Finset.mem_erase.1 hk
    dsimp only
    rw [Finset.erase_right_comm (s := K) (a := x.2) (b := x.1),
      sgn_pair K x.1 x.2 hj hk'.2 (Ne.symm hk'.1), neg_zsmul, neg_add_cancel]
  · intro x hx _ h
    have hk' := Finset.mem_erase.1 (Finset.mem_sigma.1 hx).2
    exact hk'.1 (congrArg Sigma.fst h)
  · intro x hx
    obtain ⟨hj, hk⟩ := Finset.mem_sigma.1 hx
    have hk' := Finset.mem_erase.1 hk
    exact Finset.mem_sigma.2 ⟨hk'.2, Finset.mem_erase.2 ⟨Ne.symm hk'.1, hj⟩⟩
  · intro x hx
    rfl

theorem Dg_congr (g g' : Finset (Fin m) → A) (J : Finset (Fin m))
    (h : ∀ j ∈ J, g (J.erase j) = g' (J.erase j)) : Dg g J = Dg g' J := by
  unfold Dg
  exact Finset.sum_congr rfl fun j hj => by rw [h j hj]

def Hg (i0 : Fin m) (g : Finset (Fin m) → A) (I : Finset (Fin m)) : A :=
  if i0 ∈ I then 0 else g (insert i0 I)

theorem sgn_min (J : Finset (Fin m)) (i0 : Fin m) (hmin : ∀ j ∈ J, i0 ≤ j) : sgn J i0 = 1 := by
  unfold sgn
  have : J.filter (· < i0) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro j hj hlt
    exact absurd (hmin j hj) (not_le.2 hlt)
  rw [this, Finset.card_empty, pow_zero]

theorem homotopy (i0 : Fin m) (g : Finset (Fin m) → A) (J : Finset (Fin m))
    (hmin : ∀ j ∈ J, i0 ≤ j) : Dg (Hg i0 g) J + Hg i0 (Dg g) J = g J := by
  by_cases h : i0 ∈ J
  · have h2 : Hg i0 (Dg g) J = 0 := by unfold Hg; rw [if_pos h]
    rw [h2, add_zero]
    unfold Dg
    rw [Finset.sum_eq_single i0]
    · unfold Hg
      rw [if_neg (Finset.notMem_erase i0 J), Finset.insert_erase h, sgn_min J i0 hmin, one_zsmul]
    · intro j hj hne
      unfold Hg
      rw [if_pos (Finset.mem_erase.2 ⟨Ne.symm hne, h⟩), zsmul_zero]
    · intro hn
      exact absurd h hn
  · have h2 : Hg i0 (Dg g) J = Dg g (insert i0 J) := by unfold Hg; rw [if_neg h]
    rw [h2]
    unfold Dg
    rw [Finset.sum_insert h, Finset.erase_insert h]
    have hs0 : sgn (insert i0 J) i0 = 1 := by
      apply sgn_min
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact le_refl _
      · exact hmin j hj'
    rw [hs0, one_zsmul]
    have hrest : ∑ x ∈ J, sgn (insert i0 J) x • g ((insert i0 J).erase x) =
        -∑ x ∈ J, sgn J x • Hg i0 g (J.erase x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i0 ≠ j := fun e => h (e ▸ hj)
      have hlt : i0 < j := lt_of_le_of_ne (hmin j hj) hne
      rw [Finset.erase_insert_of_ne hne]
      unfold Hg
      rw [if_neg (fun hh => h (Finset.mem_of_mem_erase hh))]
      unfold sgn
      rw [Finset.filter_insert, if_pos hlt, Finset.card_insert_of_notMem
        (fun hh => h (Finset.mem_of_mem_filter i0 hh)), pow_succ, mul_neg_one, neg_zsmul]
    rw [hrest, add_comm (g J), add_neg_cancel_left]

end Koszul

variable {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A] (x : X)

open Classical in
noncomputable def fext (p : ℕ) (f : StalkIE S A x p) (I : Finset (Fin m)) : A :=
  if h : I.card = p ∧ ∀ i ∈ I, x ∈ S i then f ⟨I, h⟩ else 0

theorem fext_valid (p : ℕ) (f : StalkIE S A x p) (I : {I : Finset (Fin m) // I.card = p ∧ ∀ i ∈ I, x ∈ S i}) :
    fext S x p f I.1 = f I := by
  unfold fext
  rw [dif_pos I.2]

theorem stalkDiff_eq (p : ℕ) (f : StalkIE S A x p) (J) :
    stalkDiff S A x p f J = Dg (fext S x p f) J.1 := by
  unfold Dg
  rw [← Finset.sum_attach J.1]
  show ∑ j ∈ J.1.attach, _ = _
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv : (J.1.erase j.1).card = p ∧ ∀ i ∈ J.1.erase j.1, x ∈ S i :=
    ⟨by rw [Finset.card_erase_of_mem j.2, J.2.1]; simp,
      fun i hi => J.2.2 i (Finset.mem_of_mem_erase hi)⟩
  rw [fext_valid S x p f ⟨J.1.erase j.1, hv⟩]
  rfl

theorem d_comp (p : ℕ) : (stalkDiff S A x (p + 1)).comp (stalkDiff S A x p) = 0 := by
  apply AddMonoidHom.ext
  intro f
  funext K
  change stalkDiff S A x (p + 1) (stalkDiff S A x p f) K = 0
  rw [stalkDiff_eq]
  have : Dg (fext S x (p + 1) (stalkDiff S A x p f)) K.1 = Dg (Dg (fext S x p f)) K.1 := by
    apply Dg_congr
    intro j hj
    have hv : (K.1.erase j).card = p + 1 ∧ ∀ i ∈ K.1.erase j, x ∈ S i :=
      ⟨by rw [Finset.card_erase_of_mem hj, K.2.1]; simp,
        fun i hi => K.2.2 i (Finset.mem_of_mem_erase hi)⟩
    rw [fext_valid S x (p + 1) _ ⟨K.1.erase j, hv⟩, stalkDiff_eq]
  rw [this, DD]

theorem part1 :
    (∀ {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A] (x : X),
      (x ∈ openComplement S → (stalkDiff S A x 0).ker = ⊤) ∧
      (x ∉ openComplement S → (stalkDiff S A x 0).ker = ⊥) ∧
      (∀ p : ℕ, (stalkDiff S A x (p + 1)).comp (stalkDiff S A x p) = 0) ∧
      (∀ p : ℕ, (stalkDiff S A x (p + 1)).ker = (stalkDiff S A x p).range)) := by
  intro X m S A _ x
  refine ⟨fun hU => ?_, fun hU => ?_, fun p => d_comp S x p, fun p => ?_⟩
  · apply eq_top_iff.2
    intro f _
    apply AddMonoidHom.mem_ker.2
    funext J
    exfalso
    obtain ⟨i, hi⟩ := (Finset.card_pos (s := J.1)).1 (by rw [J.2.1]; exact Nat.one_pos)
    exact hU i (J.2.2 i hi)
  · apply eq_bot_iff.2
    intro f hf
    have hf' := AddMonoidHom.mem_ker.1 hf
    simp only [openComplement, Set.mem_setOf_eq, not_forall, not_not] at hU
    obtain ⟨i, hi⟩ := hU
    have hJ : ({i} : Finset (Fin m)).card = 0 + 1 ∧ ∀ j ∈ ({i} : Finset (Fin m)), x ∈ S j :=
      ⟨by simp, fun j hj => by rw [Finset.mem_singleton.1 hj]; exact hi⟩
    have h1 := congrFun hf' ⟨{i}, hJ⟩
    rw [stalkDiff_eq] at h1
    unfold Dg at h1
    rw [Finset.sum_singleton, Finset.erase_singleton] at h1
    have hv : (∅ : Finset (Fin m)).card = 0 ∧ ∀ j ∈ (∅ : Finset (Fin m)), x ∈ S j :=
      ⟨rfl, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    rw [fext_valid S x 0 f ⟨∅, hv⟩, sgn_min _ _ (fun j hj => le_of_eq (Finset.mem_singleton.1 hj).symm),
      one_zsmul] at h1
    apply AddSubgroup.mem_bot.2
    funext I
    have hI : I.1 = ∅ := Finset.card_eq_zero.1 I.2.1
    have : I = ⟨∅, hv⟩ := Subtype.ext hI
    rw [this]
    exact h1
  · apply le_antisymm
    · intro f hf
      have hf' := AddMonoidHom.mem_ker.1 hf
      classical
      by_cases hT : ∃ i, x ∈ S i
      · have hne : (Finset.univ.filter (fun i : Fin m => x ∈ S i)).Nonempty := by
          obtain ⟨i, hi⟩ := hT
          exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
        let i0 : Fin m := (Finset.univ.filter (fun i : Fin m => x ∈ S i)).min' hne
        have hmin : ∀ i : Fin m, x ∈ S i → i0 ≤ i := fun i hi =>
          Finset.min'_le (Finset.univ.filter (fun i : Fin m => x ∈ S i)) i
            (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
        have hi0 : x ∈ S i0 := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
        refine AddMonoidHom.mem_range.2 ⟨fun I => Hg i0 (fext S x (p + 1) f) I.1, ?_⟩
        funext J
        rw [stalkDiff_eq]
        have e1 : Dg (fext S x p (fun I => Hg i0 (fext S x (p + 1) f) I.1)) J.1 =
            Dg (Hg i0 (fext S x (p + 1) f)) J.1 := by
          apply Dg_congr
          intro j hj
          have hv : (J.1.erase j).card = p ∧ ∀ i ∈ J.1.erase j, x ∈ S i :=
            ⟨by rw [Finset.card_erase_of_mem hj, J.2.1]; simp,
              fun i hi => J.2.2 i (Finset.mem_of_mem_erase hi)⟩
          rw [fext_valid S x p _ ⟨J.1.erase j, hv⟩]
        rw [e1]
        have hh := homotopy i0 (fext S x (p + 1) f) J.1 (fun j hj => hmin j (J.2.2 j hj))
        have hz : Hg i0 (Dg (fext S x (p + 1) f)) J.1 = 0 := by
          unfold Hg
          split_ifs with h0
          · rfl
          · have hv : (insert i0 J.1).card = p + 1 + 1 ∧ ∀ i ∈ insert i0 J.1, x ∈ S i :=
              ⟨by rw [Finset.card_insert_of_notMem h0, J.2.1],
                fun i hi => by
                  rcases Finset.mem_insert.1 hi with rfl | hi'
                  · exact hi0
                  · exact J.2.2 i hi'⟩
            have := congrFun hf' ⟨insert i0 J.1, hv⟩
            rw [stalkDiff_eq] at this
            exact this
        rw [hz, add_zero] at hh
        rw [hh, fext_valid]
      · have : f = 0 := by
          funext J
          exfalso
          obtain ⟨i, hi⟩ := (Finset.card_pos (s := J.1)).1 (by rw [J.2.1]; exact Nat.succ_pos p)
          exact hT ⟨i, J.2.2 i hi⟩
        rw [this]
        exact zero_mem _
    · intro f0 hf0
      obtain ⟨g, rfl⟩ := AddMonoidHom.mem_range.1 hf0
      apply AddMonoidHom.mem_ker.2
      have := congrArg (fun φ => φ g) (d_comp S x p)
      exact this

end D226
end OMA.S_mo_48221

namespace OMA.S_mo_48221
namespace D226

theorem rep (K : DoubleComplex) (α : E2 K 0 1) :
    ∃ (x : (K.dv 0 1).ker) (y : K.obj 1 0), K.dv 1 0 y = K.dh 0 1 x.1 ∧
      (QuotientAddGroup.mk x : E1 K 0 1) = α.1 := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (α.1 : E1 K 0 1)
  have h0 : d1 K 0 1 α.1 = 0 := α.2
  rw [← hx] at h0
  change (QuotientAddGroup.mk (⟨K.dh 0 1 x.1, _⟩ : (K.dv 1 1).ker) : E1 K 1 1) = 0 at h0
  have h1 := (QuotientAddGroup.eq_zero_iff _).1 h0
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range] at h1
  obtain ⟨y, hy⟩ := h1
  exact ⟨x, y, hy, hx⟩

/-- The element of `E2 K 2 0` produced by a zigzag. -/
def zz (K : DoubleComplex) (x : (K.dv 0 1).ker) (y : K.obj 1 0)
    (hy : K.dv 1 0 y = K.dh 0 1 x.1) : E2 K 2 0 :=
  QuotientAddGroup.mk
    (⟨(⟨K.dh 1 0 y, by rw [AddMonoidHom.mem_ker, K.comm, hy, K.dh_comp]⟩ : E1 K 2 0),
      by
        change d1 K 2 0 ⟨K.dh 1 0 y, _⟩ = 0
        apply Subtype.ext
        exact K.dh_comp 1 0 y⟩ : (d1 K 2 0).ker)

theorem isD2_iff (K : DoubleComplex) (α : E2 K 0 1) (β : E2 K 2 0) :
    IsD2Image K α β ↔ ∃ (x : (K.dv 0 1).ker) (y : K.obj 1 0)
      (hy : K.dv 1 0 y = K.dh 0 1 x.1),
      (QuotientAddGroup.mk x : E1 K 0 1) = α.1 ∧ β = zz K x y hy := Iff.rfl

theorem zz_congr (K : DoubleComplex) (x1 x2 : (K.dv 0 1).ker) (y1 y2 : K.obj 1 0)
    (hy1 : K.dv 1 0 y1 = K.dh 0 1 x1.1) (hy2 : K.dv 1 0 y2 = K.dh 0 1 x2.1)
    (hx : (QuotientAddGroup.mk x1 : E1 K 0 1) = QuotientAddGroup.mk x2) :
    zz K x1 y1 hy1 = zz K x2 y2 hy2 := by
  have hx' := QuotientAddGroup.eq.1 hx
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range] at hx'
  obtain ⟨z, hz⟩ := hx'
  have hz' : K.dv 0 0 z = -x1.1 + x2.1 := hz
  have hc : K.dv 1 0 (K.dh 0 0 z) = K.dh 0 1 (K.dv 0 0 z) := K.comm 0 0 z
  have hw : K.dv 1 0 (-y1 + y2 - K.dh 0 0 z) = 0 := by
    calc K.dv 1 0 (-y1 + y2 - K.dh 0 0 z)
        = -K.dv 1 0 y1 + K.dv 1 0 y2 - K.dv 1 0 (K.dh 0 0 z) := by
          rw [map_sub, map_add, map_neg]
      _ = -K.dh 0 1 x1.1 + K.dh 0 1 x2.1 - K.dh 0 1 (K.dv 0 0 z) := by rw [hy1, hy2, hc]
      _ = 0 := by rw [hz', map_add, map_neg]; exact sub_self _
  unfold zz
  apply QuotientAddGroup.eq.2
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
  refine ⟨⟨-y1 + y2 - K.dh 0 0 z, hw⟩, ?_⟩
  apply Subtype.ext
  change K.dh 1 0 (-y1 + y2 - K.dh 0 0 z) = -K.dh 1 0 y1 + K.dh 1 0 y2
  rw [map_sub, map_add, map_neg, K.dh_comp, sub_zero]

theorem uniq (K : DoubleComplex) (α : E2 K 0 1) (β1 β2 : E2 K 2 0)
    (h1 : IsD2Image K α β1) (h2 : IsD2Image K α β2) : β1 = β2 := by
  obtain ⟨x1, y1, hy1, hx1, rfl⟩ := h1
  obtain ⟨x2, y2, hy2, hx2, rfl⟩ := h2
  exact zz_congr K x1 x2 y1 y2 hy1 hy2 (hx1.trans hx2.symm)

theorem exists_image (K : DoubleComplex) (α : E2 K 0 1) : ∃ β, IsD2Image K α β := by
  obtain ⟨x, y, hy, hx⟩ := rep K α
  exact ⟨zz K x y hy, x, y, hy, hx, rfl⟩

noncomputable def d2fun (K : DoubleComplex) (α : E2 K 0 1) : E2 K 2 0 :=
  (exists_image K α).choose

theorem d2fun_spec (K : DoubleComplex) (α : E2 K 0 1) : IsD2Image K α (d2fun K α) :=
  (exists_image K α).choose_spec

theorem isD2_add (K : DoubleComplex) (α1 α2 : E2 K 0 1) (β1 β2 : E2 K 2 0)
    (h1 : IsD2Image K α1 β1) (h2 : IsD2Image K α2 β2) : IsD2Image K (α1 + α2) (β1 + β2) := by
  obtain ⟨x1, y1, hy1, hx1, rfl⟩ := h1
  obtain ⟨x2, y2, hy2, hx2, rfl⟩ := h2
  have hy : K.dv 1 0 (y1 + y2) = K.dh 0 1 (x1 + x2).1 := by
    rw [map_add, hy1, hy2]
    change _ = K.dh 0 1 (x1.1 + x2.1)
    rw [map_add]
  refine ⟨x1 + x2, y1 + y2, hy, ?_, ?_⟩
  · rw [QuotientAddGroup.mk_add, hx1, hx2]
    rfl
  · show zz K x1 y1 hy1 + zz K x2 y2 hy2 = zz K (x1 + x2) (y1 + y2) hy
    unfold zz
    refine Eq.trans (QuotientAddGroup.mk_add _ _ _).symm
      (congrArg (fun z => (QuotientAddGroup.mk z : E2 K 2 0)) ?_)
    apply Subtype.ext
    apply Subtype.ext
    change K.dh 1 0 y1 + K.dh 1 0 y2 = K.dh 1 0 (y1 + y2)
    rw [map_add]

noncomputable def d2hom (K : DoubleComplex) : E2 K 0 1 →+ E2 K 2 0 :=
  AddMonoidHom.mk' (d2fun K) fun a b => uniq K (a + b) _ _ (d2fun_spec K (a + b))
    (isD2_add K a b _ _ (d2fun_spec K a) (d2fun_spec K b))

theorem part2 : ∀ K : DoubleComplex,
    ∃! d2 : E2 K 0 1 →+ E2 K 2 0, ∀ α : E2 K 0 1, IsD2Image K α (d2 α) := by
  intro K
  refine ⟨d2hom K, fun α => d2fun_spec K α, fun d h => ?_⟩
  ext α
  exact uniq K α _ _ (h α) (d2fun_spec K α)

end D226
end OMA.S_mo_48221

namespace OMA.S_mo_48221
namespace D226

def e4 (a b c d : ℤ) : Fin 4 → ℤ := fun i =>
  match i with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

theorem fin4_ext {f g : Fin 4 → ℤ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) : f = g := by
  funext ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

theorem orient (c : (Fin 4 → ℤ) × (Fin 4 → ℤ)) : ∑ k : Fin 4, torusDv01 c k = 0 := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
    first
    | decide
    | rfl
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc, ← add_assoc]
  show (c.1 1 - c.2 1) + (c.2 3 - c.1 3) + (c.1 0 + c.2 1 + c.1 2 - c.2 2 - c.1 1 - c.2 0) +
    (c.1 3 + c.2 0 - c.1 0 - c.2 3 - c.1 2 + c.2 2) = 0
  omega

/-- Faces of `torusDv01` at concrete indices. -/
theorem dv01_eqs (c : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (h : torusDv01 c = 0) :
    c.1 1 - c.2 1 = 0 ∧ c.2 3 - c.1 3 = 0 ∧
    c.1 0 + c.2 1 + c.1 2 - c.2 2 - c.1 1 - c.2 0 = 0 ∧
    c.1 3 + c.2 0 - c.1 0 - c.2 3 - c.1 2 + c.2 2 = 0 :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩

/-- A function with vanishing cyclic differences is constant. -/
theorem const_of_delta (f : Fin 4 → ℤ) (h : (fun i => f (i + 1) - f i) = 0) :
    f 1 = f 0 ∧ f 2 = f 0 ∧ f 3 = f 0 := by
  have h0 : f 1 - f 0 = 0 := congrFun h 0
  have h1 : f 2 - f 1 = 0 := congrFun h 1
  have h2 : f 3 - f 2 = 0 := congrFun h 2
  omega

/-! ### Subsingleton entries -/

theorem sub00 : Subsingleton (E2 torusDC 0 0) := by
  have key : ∀ a : E2 torusDC 0 0, a = 0 := by
    intro a
    have h := AddMonoidHom.mem_ker.1 a.2
    have h2 : ((d1 torusDC 0 0 a.1).1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)) = 0 := by rw [h]; rfl
    have h3 : (a.1.1 : Fin 4 → ℤ) = 0 := congrArg Prod.fst h2
    exact Subtype.ext (Subtype.ext h3)
  exact ⟨fun a b => by rw [key a, key b]⟩

theorem sub10 : Subsingleton (E2 torusDC 1 0) := by
  have key : ∀ q : E2 torusDC 1 0, q = 0 := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    apply (QuotientAddGroup.eq_zero_iff _).2
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
    have ha := AddMonoidHom.mem_ker.1 a.2
    have ha2 : ((d1 torusDC 1 0 a.1).1 : Fin 4 → ℤ) = 0 := by rw [ha]; rfl
    have ha3 : (a.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 - (a.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 = 0 :=
      ha2
    have hb := AddMonoidHom.mem_ker.1 a.1.2
    have hb1 : (fun i => (a.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 (i + 1) -
        (a.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 i) = 0 := congrArg Prod.fst hb
    refine ⟨⟨(a.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1, ?_⟩, ?_⟩
    · apply AddMonoidHom.mem_ker.2
      exact Prod.ext hb1 hb1
    · apply Subtype.ext
      change ((a.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1, (a.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1) =
        (a.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ))
      exact Prod.ext rfl (sub_eq_zero.1 ha3).symm
  exact ⟨fun a b => by rw [key a, key b]⟩

theorem sub21 : Subsingleton (E2 torusDC 2 1) := by
  have key : ∀ q : E2 torusDC 2 1, q = 0 := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    have : a = 0 := by
      apply Subtype.ext
      obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective a.1
      rw [← hb]
      have hb0 : b = 0 := Subtype.ext (funext fun i => i.elim0)
      rw [hb0]
      rfl
    rw [this]
    rfl
  exact ⟨fun a b => by rw [key a, key b]⟩

theorem sub12 : Subsingleton (E2 torusDC 1 2) := by
  have key : ∀ q : E2 torusDC 1 2, q = 0 := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    have : a = 0 := by
      apply Subtype.ext
      obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective a.1
      rw [← hb]
      have hb0 : b = 0 := Subtype.ext (funext fun i => i.elim0)
      rw [hb0]
      rfl
    rw [this]
    rfl
  exact ⟨fun a b => by rw [key a, key b]⟩

theorem sub22 : Subsingleton (E2 torusDC 2 2) := by
  have key : ∀ q : E2 torusDC 2 2, q = 0 := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    have : a = 0 := by
      apply Subtype.ext
      obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective a.1
      rw [← hb]
      have hb0 : b = 0 := Subtype.ext (funext fun i => i.elim0)
      rw [hb0]
      rfl
    rw [this]
    rfl
  exact ⟨fun a b => by rw [key a, key b]⟩

/-- `E1 torusDC 1 2` and `E1 torusDC 2 1` have only zero. -/
theorem e1_12_zero (a : E1 torusDC 1 2) : a = 0 := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective a
  have hb0 : b = 0 := Subtype.ext (funext fun i => i.elim0)
  rw [hb0]
  rfl

theorem e1_21_zero (a : E1 torusDC 2 1) : a = 0 := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective a
  have hb0 : b = 0 := Subtype.ext (funext fun i => i.elim0)
  rw [hb0]
  rfl

/-! ### `E2^{2,0} ≃ ℤ^3` -/

def L20 : (Fin 4 → ℤ) →+ (Fin 3 → ℤ) :=
  AddMonoidHom.mk' (fun g j => g j.succ - g 0) (by
    intro a b
    funext j
    simp only [Pi.add_apply]
    omega)

def psi20 : (d1 torusDC 2 0).ker →+ (Fin 3 → ℤ) :=
  L20.comp (((torusDC.dv 2 0).ker.subtype).comp (d1 torusDC 2 0).ker.subtype)

theorem psi20_apply (a : (d1 torusDC 2 0).ker) (j : Fin 3) :
    psi20 a j = (a.1.1 : Fin 4 → ℤ) j.succ - (a.1.1 : Fin 4 → ℤ) 0 := rfl

theorem psi20_le : (d1 torusDC 1 0).range.comap (d1 torusDC 2 0).ker.subtype ≤ psi20.ker := by
  intro a ha
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range] at ha
  obtain ⟨w, hw⟩ := ha
  have hw1 : ((d1 torusDC 1 0 w).1 : Fin 4 → ℤ) = a.1.1 := congrArg Subtype.val hw
  have hw2 : (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 - (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 =
      (a.1.1 : Fin 4 → ℤ) := hw1
  have hk := AddMonoidHom.mem_ker.1 w.2
  have c1 := const_of_delta (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 (congrArg Prod.fst hk)
  have c2 := const_of_delta (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 (congrArg Prod.snd hk)
  apply AddMonoidHom.mem_ker.2
  funext j
  rw [psi20_apply]
  have e0 := congrFun hw2 0
  have e1 := congrFun hw2 1
  have e2 := congrFun hw2 2
  have e3 := congrFun hw2 3
  simp only [Pi.sub_apply] at e0 e1 e2 e3
  change (a.1.1 : Fin 4 → ℤ) j.succ - (a.1.1 : Fin 4 → ℤ) 0 = 0
  match j with
  | ⟨0, _⟩ => show (a.1.1 : Fin 4 → ℤ) 1 - (a.1.1 : Fin 4 → ℤ) 0 = 0; omega
  | ⟨1, _⟩ => show (a.1.1 : Fin 4 → ℤ) 2 - (a.1.1 : Fin 4 → ℤ) 0 = 0; omega
  | ⟨2, _⟩ => show (a.1.1 : Fin 4 → ℤ) 3 - (a.1.1 : Fin 4 → ℤ) 0 = 0; omega

noncomputable def phi20 : E2 torusDC 2 0 →+ (Fin 3 → ℤ) :=
  QuotientAddGroup.lift _ psi20 psi20_le

theorem phi20_bij : Function.Bijective phi20 := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    have h : psi20 a = 0 := hq
    apply (QuotientAddGroup.eq_zero_iff _).2
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    rw [psi20_apply] at h0 h1 h2
    have h0' : (a.1.1 : Fin 4 → ℤ) 1 - (a.1.1 : Fin 4 → ℤ) 0 = 0 := h0
    have h1' : (a.1.1 : Fin 4 → ℤ) 2 - (a.1.1 : Fin 4 → ℤ) 0 = 0 := h1
    have h2' : (a.1.1 : Fin 4 → ℤ) 3 - (a.1.1 : Fin 4 → ℤ) 0 = 0 := h2
    refine ⟨⟨((0 : Fin 4 → ℤ), fun _ => (a.1.1 : Fin 4 → ℤ) 0), ?_⟩, ?_⟩
    · apply AddMonoidHom.mem_ker.2
      apply Prod.ext
      · funext i
        show (0 : ℤ) - 0 = 0
        rfl
      · funext i
        show (a.1.1 : Fin 4 → ℤ) 0 - (a.1.1 : Fin 4 → ℤ) 0 = 0
        omega
    · apply Subtype.ext
      change (fun _ => (a.1.1 : Fin 4 → ℤ) 0) - (0 : Fin 4 → ℤ) = (a.1.1 : Fin 4 → ℤ)
      apply fin4_ext
      · show (a.1.1 : Fin 4 → ℤ) 0 - 0 = _; omega
      · show (a.1.1 : Fin 4 → ℤ) 0 - 0 = _; omega
      · show (a.1.1 : Fin 4 → ℤ) 0 - 0 = _; omega
      · show (a.1.1 : Fin 4 → ℤ) 0 - 0 = _; omega
  · intro t
    let g : Fin 4 → ℤ := fun i => if h : i.val = 0 then 0 else t ⟨i.val - 1, by have := i.2; omega⟩
    have hg1 : g ∈ (torusDC.dv 2 0).ker := AddMonoidHom.mem_ker.2 rfl
    have hg2 : (⟨g, hg1⟩ : E1 torusDC 2 0) ∈ (d1 torusDC 2 0).ker := by
      apply AddMonoidHom.mem_ker.2
      exact Subtype.ext (funext fun i => i.elim0)
    refine ⟨QuotientAddGroup.mk ⟨⟨g, hg1⟩, hg2⟩, ?_⟩
    change psi20 ⟨⟨g, hg1⟩, hg2⟩ = t
    funext j
    rw [psi20_apply]
    show g j.succ - g 0 = t j
    have hs : ¬ (j.succ : Fin 4).val = 0 := fun h => Fin.succ_ne_zero j (Fin.ext h)
    simp only [g, dif_neg hs, dif_pos (show (0 : Fin 4).val = 0 from rfl), sub_zero]
    congr 1

/-! ### `E2^{0,2} ≃ ℤ` -/

def S4 : (Fin 4 → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun g => g 0 + g 1 + g 2 + g 3) (by
    intro a b
    simp only [Pi.add_apply]
    omega)

def psi02 : (torusDC.dv 0 2).ker →+ ℤ :=
  S4.comp (torusDC.dv 0 2).ker.subtype

theorem psi02_le : (torusDC.dv 0 1).range.comap (torusDC.dv 0 2).ker.subtype ≤ psi02.ker := by
  intro a ha
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range] at ha
  obtain ⟨c, hc⟩ := ha
  apply AddMonoidHom.mem_ker.2
  change (a.1 : Fin 4 → ℤ) 0 + a.1 1 + a.1 2 + a.1 3 = 0
  have hc' : torusDv01 c = (a.1 : Fin 4 → ℤ) := hc
  rw [← hc']
  show (c.1 1 - c.2 1) + (c.2 3 - c.1 3) + (c.1 0 + c.2 1 + c.1 2 - c.2 2 - c.1 1 - c.2 0) +
    (c.1 3 + c.2 0 - c.1 0 - c.2 3 - c.1 2 + c.2 2) = 0
  omega

noncomputable def phi02 : E2 torusDC 0 2 →+ ℤ :=
  (QuotientAddGroup.lift _ psi02 psi02_le).comp (d1 torusDC 0 2).ker.subtype

theorem phi02_bij : Function.Bijective phi02 := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective q.1
    have h : psi02 a = 0 := by
      have : phi02 q = psi02 a := by
        change QuotientAddGroup.lift _ psi02 psi02_le q.1 = _
        rw [← ha]
        rfl
      rw [← this]
      exact hq
    have h' : (a.1 : Fin 4 → ℤ) 0 + a.1 1 + a.1 2 + a.1 3 = 0 := h
    apply Subtype.ext
    rw [← ha]
    apply (QuotientAddGroup.eq_zero_iff _).2
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
    refine ⟨(e4 ((a.1 : Fin 4 → ℤ) 0 + (a.1 : Fin 4 → ℤ) 2) ((a.1 : Fin 4 → ℤ) 0) 0 0,
      e4 0 0 0 ((a.1 : Fin 4 → ℤ) 1)), ?_⟩
    change torusDv01 _ = (a.1 : Fin 4 → ℤ)
    apply fin4_ext
    · show (a.1 : Fin 4 → ℤ) 0 - 0 = (a.1 : Fin 4 → ℤ) 0
      omega
    · show (a.1 : Fin 4 → ℤ) 1 - 0 = (a.1 : Fin 4 → ℤ) 1
      omega
    · show (a.1 : Fin 4 → ℤ) 0 + (a.1 : Fin 4 → ℤ) 2 + 0 + 0 - 0 - (a.1 : Fin 4 → ℤ) 0 - 0 =
        (a.1 : Fin 4 → ℤ) 2
      omega
    · show 0 + 0 - ((a.1 : Fin 4 → ℤ) 0 + (a.1 : Fin 4 → ℤ) 2) - (a.1 : Fin 4 → ℤ) 1 - 0 + 0 =
        (a.1 : Fin 4 → ℤ) 3
      omega
  · intro n
    have hg1 : (e4 n 0 0 0) ∈ (torusDC.dv 0 2).ker := AddMonoidHom.mem_ker.2 rfl
    have hg2 : (QuotientAddGroup.mk ⟨e4 n 0 0 0, hg1⟩ : E1 torusDC 0 2) ∈ (d1 torusDC 0 2).ker :=
      AddMonoidHom.mem_ker.2 (e1_12_zero _)
    refine ⟨⟨QuotientAddGroup.mk ⟨e4 n 0 0 0, hg1⟩, hg2⟩, ?_⟩
    change n + 0 + 0 + 0 = n
    omega

end D226
end OMA.S_mo_48221

namespace OMA.S_mo_48221
namespace D226

/-! ### `E2^{0,1} ≃ ℤ` -/

def P01 : (Fin 4 → ℤ) × (Fin 4 → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun c => c.1 0 - c.2 0) (by
    intro a b
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    omega)

def psi01 : (torusDC.dv 0 1).ker →+ ℤ :=
  P01.comp (torusDC.dv 0 1).ker.subtype

theorem psi01_le : (torusDC.dv 0 0).range.comap (torusDC.dv 0 1).ker.subtype ≤ psi01.ker := by
  intro a ha
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range] at ha
  obtain ⟨f, hf⟩ := ha
  apply AddMonoidHom.mem_ker.2
  have hf' : torusDv00 f = (a.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)) := hf
  change (a.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 - (a.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 = 0
  rw [← hf']
  show (f 1 - f 0) - (f 1 - f 0) = 0
  omega

noncomputable def phi01 : E2 torusDC 0 1 →+ ℤ :=
  (QuotientAddGroup.lift _ psi01 psi01_le).comp (d1 torusDC 0 1).ker.subtype

theorem phi01_mk (q : E2 torusDC 0 1) (x : (torusDC.dv 0 1).ker)
    (hx : (QuotientAddGroup.mk x : E1 torusDC 0 1) = q.1) : phi01 q = psi01 x := by
  change QuotientAddGroup.lift _ psi01 psi01_le q.1 = _
  rw [← hx]
  rfl

/-- Key lemma: a cycle `x` in `ker dv01` which restricts to coboundaries on both circles and
has `x.1 0 = x.2 0` is a coboundary on the torus. -/
theorem key01 (x : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (hx : torusDv01 x = 0)
    (f1 f2 : Fin 4 → ℤ) (hf : torusDv10 (f1, f2) = x) (h0 : x.1 0 = x.2 0) :
    torusDv00 f1 = x := by
  obtain ⟨e0, e1, e2, e3⟩ := dv01_eqs x hx
  have hf1 : (fun i => f1 (i + 1) - f1 i) = x.1 := congrArg Prod.fst hf
  have hf2 : (fun i => f2 (i + 1) - f2 i) = x.2 := congrArg Prod.snd hf
  have hx12 : x.1 = x.2 := fin4_ext h0 (by omega) (by omega) (by omega)
  apply Prod.ext
  · exact hf1
  · exact hf1.trans hx12

theorem phi01_bij : Function.Bijective phi01 := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q.1
    have h : psi01 x = 0 := by rw [← phi01_mk q x hx]; exact hq
    have h0 : (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 = (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 := by
      have : (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 - (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 = 0 := h
      omega
    have hq2 := AddMonoidHom.mem_ker.1 q.2
    rw [← hx] at hq2
    change (QuotientAddGroup.mk (⟨torusDC.dh 0 1 x.1, _⟩ : (torusDC.dv 1 1).ker) : E1 torusDC 1 1) = 0
      at hq2
    have hq3 := (QuotientAddGroup.eq_zero_iff _).1 hq2
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range] at hq3
    obtain ⟨y, hy⟩ := hq3
    have hy' : torusDv10 y = (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)) := hy
    have hxk : torusDv01 (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)) = 0 := AddMonoidHom.mem_ker.1 x.2
    have hk := key01 x.1 hxk y.1 y.2 hy' h0
    apply Subtype.ext
    rw [← hx]
    apply (QuotientAddGroup.eq_zero_iff _).2
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
    exact ⟨y.1, hk⟩
  · intro n
    let g : (Fin 4 → ℤ) × (Fin 4 → ℤ) := (e4 n 0 (-n) 0, 0)
    have hg1 : g ∈ (torusDC.dv 0 1).ker := by
      apply AddMonoidHom.mem_ker.2
      apply fin4_ext
      · show (0 : ℤ) - 0 = 0; rfl
      · show (0 : ℤ) - 0 = 0; rfl
      · show n + 0 + -n - 0 - 0 - 0 = (0 : ℤ); omega
      · show (0 : ℤ) + 0 - n - 0 - -n + 0 = 0; omega
    have hg2 : (QuotientAddGroup.mk ⟨g, hg1⟩ : E1 torusDC 0 1) ∈ (d1 torusDC 0 1).ker := by
      apply AddMonoidHom.mem_ker.2
      change (QuotientAddGroup.mk (⟨torusDC.dh 0 1 g, _⟩ : (torusDC.dv 1 1).ker) : E1 torusDC 1 1) = 0
      apply (QuotientAddGroup.eq_zero_iff _).2
      rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
      refine ⟨(e4 0 n n 0, 0), ?_⟩
      apply Prod.ext
      · apply fin4_ext
        · show n - 0 = n; omega
        · show n - n = (0 : ℤ); omega
        · show 0 - n = -n; omega
        · show (0 : ℤ) - 0 = 0; rfl
      · funext i
        show (0 : ℤ) - 0 = 0
        rfl
    refine ⟨⟨QuotientAddGroup.mk ⟨g, hg1⟩, hg2⟩, ?_⟩
    refine (phi01_mk _ ⟨g, hg1⟩ rfl).trans ?_
    show n - 0 = n
    omega

/-! ### `E2^{1,1} ≃ ℤ` -/

def P11 : (Fin 4 → ℤ) × (Fin 4 → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun c => (c.1 0 + c.1 1 + c.1 2 + c.1 3) - (c.2 0 + c.2 1 + c.2 2 + c.2 3))
    (by
      intro a b
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      omega)

def psi11a : (torusDC.dv 1 1).ker →+ ℤ :=
  P11.comp (torusDC.dv 1 1).ker.subtype

theorem psi11a_le : (torusDC.dv 1 0).range.comap (torusDC.dv 1 1).ker.subtype ≤ psi11a.ker := by
  intro a ha
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range] at ha
  obtain ⟨f, hf⟩ := ha
  apply AddMonoidHom.mem_ker.2
  have hf' : torusDv10 f = (a.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)) := hf
  change P11 (a.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)) = 0
  rw [← hf']
  show ((f.1 1 - f.1 0) + (f.1 2 - f.1 1) + (f.1 3 - f.1 2) + (f.1 0 - f.1 3)) -
    ((f.2 1 - f.2 0) + (f.2 2 - f.2 1) + (f.2 3 - f.2 2) + (f.2 0 - f.2 3)) = 0
  omega

noncomputable def psi11 : (d1 torusDC 1 1).ker →+ ℤ :=
  (QuotientAddGroup.lift _ psi11a psi11a_le).comp (d1 torusDC 1 1).ker.subtype

theorem psi11_mk (e : (d1 torusDC 1 1).ker) (c : (torusDC.dv 1 1).ker)
    (hc : (QuotientAddGroup.mk c : E1 torusDC 1 1) = e.1) : psi11 e = P11 c.1 := by
  change QuotientAddGroup.lift _ psi11a psi11a_le e.1 = _
  rw [← hc]
  rfl

theorem psi11_le : (d1 torusDC 0 1).range.comap (d1 torusDC 1 1).ker.subtype ≤ psi11.ker := by
  intro e he
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range] at he
  obtain ⟨w, hw⟩ := he
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
  have hxk : torusDv01 (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)) = 0 := AddMonoidHom.mem_ker.1 x.2
  obtain ⟨e0, e1, e2, e3⟩ := dv01_eqs x.1 hxk
  apply AddMonoidHom.mem_ker.2
  rw [psi11_mk e ⟨torusDC.dh 0 1 x.1, AddMonoidHom.mem_ker.2 rfl⟩ hw]
  show P11 (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)) = 0
  show ((x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 + (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 1 +
      (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 2 + (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 3) -
    ((x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 + (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 1 +
      (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 2 + (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 3) = 0
  omega

theorem integ (e : Fin 4 → ℤ) (t : ℤ) (hs : e 0 + e 1 + e 2 + e 3 = t) :
    (fun i => e4 0 (e 0 - t) (e 0 - t + e 1) (e 0 - t + e 1 + e 2) (i + 1) -
      e4 0 (e 0 - t) (e 0 - t + e 1) (e 0 - t + e 1 + e 2) i) = -(e4 t 0 0 0) + e := by
  apply fin4_ext
  · show (e 0 - t) - 0 = -t + e 0; omega
  · show (e 0 - t + e 1) - (e 0 - t) = -0 + e 1; omega
  · show (e 0 - t + e 1 + e 2) - (e 0 - t + e 1) = -0 + e 2; omega
  · show 0 - (e 0 - t + e 1 + e 2) = -0 + e 3; omega

noncomputable def phi11 : E2 torusDC 1 1 →+ ℤ :=
  QuotientAddGroup.lift _ psi11 psi11_le

theorem phi11_bij : Function.Bijective phi11 := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective e.1
    have h : P11 c.1 = 0 := by rw [← psi11_mk e c hc]; exact hq
    have h' : ((c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 + (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 1 +
        (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 2 + (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 3) -
      ((c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 + (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 1 +
        (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 2 + (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 3) = 0 := h
    apply (QuotientAddGroup.eq_zero_iff _).2
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 +
        (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 1 + (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 2 +
        (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 3 = t := ⟨_, rfl⟩
    have ht2 : (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 +
        (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 1 + (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 2 +
        (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 3 = t := by omega
    have hx : ((e4 t 0 0 0, e4 t 0 0 0) : (Fin 4 → ℤ) × (Fin 4 → ℤ)) ∈ (torusDC.dv 0 1).ker := by
      apply AddMonoidHom.mem_ker.2
      apply fin4_ext
      · show (0 : ℤ) - 0 = 0; rfl
      · show (0 : ℤ) - 0 = 0; rfl
      · show t + 0 + 0 - 0 - 0 - t = (0 : ℤ); omega
      · show (0 : ℤ) + t - t - 0 - 0 + 0 = 0; omega
    refine ⟨QuotientAddGroup.mk ⟨(e4 t 0 0 0, e4 t 0 0 0), hx⟩, ?_⟩
    change (QuotientAddGroup.mk (⟨torusDC.dh 0 1 (e4 t 0 0 0, e4 t 0 0 0), _⟩ :
      (torusDC.dv 1 1).ker) : E1 torusDC 1 1) = e.1
    rw [← hc]
    apply QuotientAddGroup.eq.2
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
    refine ⟨(e4 0 ((c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 - t)
        ((c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 - t + (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 1)
        ((c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 - t + (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 1 +
          (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 2),
      e4 0 ((c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 - t)
        ((c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 - t + (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 1)
        ((c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 - t + (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 1 +
          (c.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 2)), ?_⟩
    apply Prod.ext
    · exact integ _ t ht
    · exact integ _ t ht2
  · intro n
    have hg1 : ((e4 n 0 0 0, 0) : (Fin 4 → ℤ) × (Fin 4 → ℤ)) ∈ (torusDC.dv 1 1).ker :=
      AddMonoidHom.mem_ker.2 rfl
    have hg2 : (QuotientAddGroup.mk ⟨(e4 n 0 0 0, 0), hg1⟩ : E1 torusDC 1 1) ∈
        (d1 torusDC 1 1).ker :=
      AddMonoidHom.mem_ker.2 (e1_21_zero _)
    refine ⟨QuotientAddGroup.mk ⟨QuotientAddGroup.mk ⟨(e4 n 0 0 0, 0), hg1⟩, hg2⟩, ?_⟩
    change psi11 ⟨QuotientAddGroup.mk ⟨(e4 n 0 0 0, 0), hg1⟩, hg2⟩ = n
    rw [psi11_mk _ ⟨(e4 n 0 0 0, 0), hg1⟩ rfl]
    show (n + 0 + 0 + 0) - ((0 : ℤ) + 0 + 0 + 0) = n
    omega

/-! ### The torus `d_2` -/

theorem d2_torus : ∃ d2 : E2 torusDC 0 1 →+ E2 torusDC 2 0,
    (∀ α : E2 torusDC 0 1, IsD2Image torusDC α (d2 α)) ∧
    Function.Injective d2 ∧ ∃ α : E2 torusDC 0 1, d2 α ≠ 0 := by
  have hinj : Function.Injective (d2hom torusDC) := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    obtain ⟨x, y, hy, hx, hβ⟩ := d2fun_spec torusDC α
    have h0 : zz torusDC x y hy = 0 := hβ.symm.trans hα
    unfold zz at h0
    have h1 := (QuotientAddGroup.eq_zero_iff _).1 h0
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range] at h1
    obtain ⟨w, hw⟩ := h1
    have hw1 : ((d1 torusDC 1 0 w).1 : Fin 4 → ℤ) = torusDC.dh 1 0 y := congrArg Subtype.val hw
    have hw2 : (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 - (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 =
        (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 - (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 := hw1
    have hk := AddMonoidHom.mem_ker.1 w.2
    have hu1 : (fun i => (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 (i + 1) -
        (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 i) = 0 := congrArg Prod.fst hk
    have hu2 : (fun i => (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 (i + 1) -
        (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 i) = 0 := congrArg Prod.snd hk
    have hy' : torusDv10 y = (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)) := hy
    have hxk : torusDv01 (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)) = 0 := AddMonoidHom.mem_ker.1 x.2
    -- x.1 0 = x.2 0 from the constancy of f2 - f1
    have hf1 : (fun i => (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 (i + 1) -
        (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 i) = (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 :=
      congrArg Prod.fst hy'
    have hf2 : (fun i => (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 (i + 1) -
        (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 i) = (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 :=
      congrArg Prod.snd hy'
    have a0' : (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 1 - (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 =
        (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 := congrFun hf1 0
    have b0' : (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 1 - (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 =
        (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 := congrFun hf2 0
    have u10' : (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 1 - (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 = 0 :=
      congrFun hu1 0
    have u20' : (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 1 - (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 = 0 :=
      congrFun hu2 0
    have w0' : (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 - (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 =
        (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 - (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 := congrFun hw2 0
    have w1' : (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 1 - (w.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 1 =
        (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 1 - (y : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 1 := congrFun hw2 1
    have h00 : (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 0 = (x.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 0 := by
      omega
    have hk2 := key01 x.1 hxk y.1 y.2 hy' h00
    apply Subtype.ext
    rw [← hx]
    apply (QuotientAddGroup.eq_zero_iff _).2
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
    exact ⟨y.1, hk2⟩
  refine ⟨d2hom torusDC, fun α => d2fun_spec torusDC α, hinj, ?_⟩
  obtain ⟨α, hα⟩ := phi01_bij.2 1
  refine ⟨α, fun h => ?_⟩
  have : α = 0 := hinj (by rw [h, map_zero])
  rw [this, map_zero] at hα
  exact absurd hα (by decide)

end D226
end OMA.S_mo_48221

theorem OMA.solution : type_of% @OMA.S_mo_48221.main := by
  obtain ⟨d, h1, h2, h3⟩ := OMA.S_mo_48221.D226.d2_torus
  exact ⟨OMA.S_mo_48221.D226.part1, OMA.S_mo_48221.D226.part2,
    OMA.S_mo_48221.D226.orient, OMA.S_mo_48221.D226.sub00, OMA.S_mo_48221.D226.sub10,
    ⟨AddEquiv.ofBijective OMA.S_mo_48221.D226.phi20 OMA.S_mo_48221.D226.phi20_bij⟩,
    ⟨AddEquiv.ofBijective OMA.S_mo_48221.D226.phi01 OMA.S_mo_48221.D226.phi01_bij⟩,
    ⟨AddEquiv.ofBijective OMA.S_mo_48221.D226.phi11 OMA.S_mo_48221.D226.phi11_bij⟩,
    OMA.S_mo_48221.D226.sub21,
    ⟨AddEquiv.ofBijective OMA.S_mo_48221.D226.phi02 OMA.S_mo_48221.D226.phi02_bij⟩,
    OMA.S_mo_48221.D226.sub12, OMA.S_mo_48221.D226.sub22,
    Exists.intro d (And.intro h1 (And.intro h2 h3))⟩
