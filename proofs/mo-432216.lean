import OMAStatements.S_mo_432216
import Mathlib

namespace OMA.mo_432216_proof

open OMA.S_mo_432216

universe u

section
variable (S : Sections.{u})

lemma mem_bd {C : OMA.S_mo_432216.Complex.{u}} {p : ℕ} (z : Cycles C (p + 1)) :
    z ∈ Boundaries C (p + 1) ↔ ∃ w, C.d p w = z.1 := by
  show z ∈ (C.d p).range.comap (Cycles C (p + 1)).subtype ↔ _
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
  rfl

lemma bd_zero {C : OMA.S_mo_432216.Complex.{u}} (z : Cycles C 0) : z ∈ Boundaries C 0 ↔ z = 0 := by
  show z ∈ (⊥ : AddSubgroup (Cycles C 0)) ↔ _
  exact AddSubgroup.mem_bot

lemma stage_mono (q : ℕ) (a : S.U.obj q) (n : ℕ) :
    ∀ k, (S.restrictStage (n + k)).f q a = 0 → (S.restrictStage n).f q a = 0 := by
  intro k
  induction k with
  | zero => exact id
  | succ k ih =>
    intro h
    apply ih
    rw [← S.step_res (n + k) q a, show (S.restrictStage (n + k + 1)).f q a = 0 from h, map_zero]

lemma delta_eq_zero {q : ℕ} {x : S.product.obj q} (h : S.delta q x = 0) :
    ∀ n, (x n).1 = (x 0).1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : (x n).1 - (x (n + 1)).1 = 0 := congrArg (fun v => (v n).1) h
    rw [← ih]
    exact (sub_eq_zero.1 h1).symm

lemma const_support {q : ℕ} {x : S.product.obj q} (h : S.delta q x = 0) :
    (x 0).1 ∈ (S.restrictU.f q).ker := by
  rw [AddMonoidHom.mem_ker]
  obtain ⟨a, -, ha⟩ := S.glue q (fun _ => 0) (fun n => map_zero _)
  have e1 : S.restrictU.f q (x 0).1 = a := ha _ (fun n => by
    show (S.restrictStage n).f q (S.restrictU.f q (x 0).1) = 0
    rw [← delta_eq_zero S h n]
    exact AddMonoidHom.mem_ker.1 (x n).2)
  have e2 : (0 : S.U.obj q) = a := ha _ (fun n => map_zero _)
  rw [e1, ← e2]

lemma delta_surj (q : ℕ) (y : S.product.obj q) : ∃ u, S.delta q u = y := by
  let s : ℕ → S.X.obj q := fun n => ∑ m ∈ Finset.range n, (y m).1
  have hs : ∀ n, (S.restriction n).f q (s (n + 1)) = (S.restriction n).f q (s n) := by
    intro n
    simp only [s, Finset.sum_range_succ, map_add]
    rw [AddMonoidHom.mem_ker.1 (y n).2, add_zero]
  obtain ⟨a, ha, -⟩ := S.glue q (fun n => (S.restriction n).f q (s n)) (fun n => by
    show (S.step n).f q ((S.restriction (n + 1)).f q (s (n + 1))) = (S.restriction n).f q (s n)
    rw [← hs n]
    exact S.step_res n q _)
  obtain ⟨t, ht⟩ := S.liftSection q a
  have hmem : ∀ n, t - s n ∈ ((S.restriction n).f q).ker := fun n => by
    rw [AddMonoidHom.mem_ker, map_sub]
    show (S.restrictStage n).f q (S.restrictU.f q t) - (S.restriction n).f q (s n) = 0
    have han : (S.restrictStage n).f q a = (S.restriction n).f q (s n) := ha n
    rw [ht, han, sub_self]
  refine ⟨fun n => ⟨t - s n, hmem n⟩, ?_⟩
  funext n
  apply Subtype.ext
  show (t - s n) - (t - s (n + 1)) = (y n).1
  simp only [s, Finset.sum_range_succ]
  abel

lemma delta_d (q : ℕ) (x : S.product.obj q) :
    S.delta (q + 1) (S.product.d q x) = S.product.d q (S.delta q x) := by
  funext n
  apply Subtype.ext
  show S.X.d q (x n).1 - S.X.d q (x (n + 1)).1 = S.X.d q ((x n).1 - (x (n + 1)).1)
  rw [map_sub]

lemma fix_x (p : ℕ) (x : S.product.obj p) (y : Previous S.product p)
    (h : S.delta p x = prevDiff S.product p y) :
    ∃ x'', S.delta p x'' = 0 ∧ S.product.d p x'' = S.product.d p x := by
  cases p with
  | zero => exact ⟨x, h, rfl⟩
  | succ r =>
    obtain ⟨u, hu⟩ := delta_surj S r y
    have h' : S.delta (r + 1) x = S.product.d r y := h
    refine ⟨x - S.product.d r u, ?_, ?_⟩
    · rw [map_sub, delta_d, hu, h', sub_self]
    · rw [map_sub, S.product.square r u, sub_zero]

lemma aug_inj (q : ℕ) : Function.Injective (Hmap S.augmentation q) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hb : cyclesMap S.augmentation q z ∈ Boundaries S.total q :=
    (QuotientAddGroup.eq_zero_iff _).1 hc
  refine (QuotientAddGroup.eq_zero_iff z).2 ?_
  cases q with
  | zero =>
    have hb' := (bd_zero _).1 hb
    have h1 : z.1.1 = 0 :=
      congrArg (fun v : Cycles S.total 0 => ((v.1.1 0).1 : S.X.obj 0)) hb'
    exact (bd_zero _).2 (Subtype.ext (Subtype.ext h1))
  | succ p =>
    obtain ⟨w, hw⟩ := (mem_bd _).1 hb
    have hw1 : S.product.d p w.1 = fun n => (S.toStage n).f (p + 1) z.1 := congrArg Prod.fst hw
    have hw2 : S.delta p w.1 - prevDiff S.product p w.2 = 0 := congrArg Prod.snd hw
    obtain ⟨x'', h0, hd⟩ := fix_x S p w.1 w.2 (sub_eq_zero.1 hw2)
    refine (mem_bd _).2 ⟨⟨(x'' 0).1, const_support S h0⟩, ?_⟩
    apply Subtype.ext
    show S.X.d p (x'' 0).1 = z.1.1
    exact congrArg (fun v => (v 0).1) (hd.trans hw1)

lemma aug_surj (q : ℕ) : Function.Surjective (Hmap S.augmentation q) := by
  intro c
  obtain ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hxy' : S.total.d q (x, y) = 0 := AddMonoidHom.mem_ker.1 hxy
  have hfst : S.product.d q x = 0 := congrArg Prod.fst hxy'
  have hsnd : S.delta q x - prevDiff S.product q y = 0 := congrArg Prod.snd hxy'
  cases q with
  | zero =>
    have h0 : S.delta 0 x = 0 := sub_eq_zero.1 hsnd
    have hcyc : (⟨(x 0).1, const_support S h0⟩ : S.support.obj 0) ∈ (S.support.d 0).ker := by
      apply AddMonoidHom.mem_ker.2
      apply Subtype.ext
      exact congrArg (fun v => (v 0).1) hfst
    refine ⟨QuotientAddGroup.mk ⟨_, hcyc⟩, ?_⟩
    show (QuotientAddGroup.mk (cyclesMap S.augmentation 0 ⟨_, hcyc⟩) : H S.total 0) = _
    congr 1
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    funext n
    apply Subtype.ext
    exact (delta_eq_zero S h0 n).symm
  | succ p =>
    obtain ⟨u, hu⟩ := delta_surj S p y
    have h' : S.delta (p + 1) x = S.product.d p y := sub_eq_zero.1 hsnd
    have h0 : S.delta (p + 1) (x - S.product.d p u) = 0 := by
      rw [map_sub, delta_d, hu, h', sub_self]
    have hcyc : (⟨((x - S.product.d p u) 0).1, const_support S h0⟩ : S.support.obj (p + 1)) ∈
        (S.support.d (p + 1)).ker := by
      apply AddMonoidHom.mem_ker.2
      apply Subtype.ext
      show S.X.d (p + 1) ((x 0).1 - S.X.d p (u 0).1) = 0
      rw [map_sub, S.X.square p (u 0).1, sub_zero]
      exact congrArg (fun v => (v 0).1) hfst
    refine ⟨QuotientAddGroup.mk ⟨_, hcyc⟩, ?_⟩
    show (QuotientAddGroup.mk (cyclesMap S.augmentation (p + 1) ⟨_, hcyc⟩) : H S.total (p + 1)) = _
    rw [QuotientAddGroup.eq_iff_sub_mem, mem_bd]
    refine ⟨(-u, 0), ?_⟩
    apply Prod.ext
    · funext n
      apply Subtype.ext
      have hn := delta_eq_zero S h0 n
      show S.X.d p (-(u n).1) = ((x - S.product.d p u) 0).1 - (x n).1
      rw [← hn]
      show S.X.d p (-(u n).1) = ((x n).1 - S.X.d p (u n).1) - (x n).1
      rw [map_neg]
      abel
    · show S.delta p (-u) - prevDiff S.product p (0 : Previous S.product p) = (0 : Previous S.product (p + 1)) - y
      rw [map_neg, map_zero, hu, sub_zero, zero_sub]
      exact rfl

end

end OMA.mo_432216_proof

open OMA.S_mo_432216 OMA.mo_432216_proof in
theorem OMA.solution : type_of% @OMA.S_mo_432216.main := by
  intro S q
  refine ⟨⟨aug_inj S q, aug_surj S q⟩, ?_⟩
  have hk : ∀ c : H S.support q,
      (S.edge q).comp (Hmap S.augmentation q) c ∈ (S.cohomologyDelta q).ker := by
    intro c
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    apply AddMonoidHom.mem_ker.2
    funext n
    show (S.edge q (Hmap S.augmentation q (QuotientAddGroup.mk z))) n -
      (Hmap (S.transition n) q) ((S.edge q (Hmap S.augmentation q (QuotientAddGroup.mk z))) (n + 1))
        = 0
    rw [sub_eq_zero]
    rfl
  refine ⟨AddMonoidHom.codRestrict ((S.edge q).comp (Hmap S.augmentation q))
    (S.cohomologyDelta q).ker hk, AddMonoidHom.ext fun c => rfl, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    choose z hz using fun n => QuotientAddGroup.mk_surjective (v n)
    have hv' : ∀ n, v n - Hmap (S.transition n) q (v (n + 1)) = 0 := fun n =>
      congrFun (AddMonoidHom.mem_ker.1 hv) n
    let x : S.product.obj q := fun n => (z n).1
    have hy : ∃ y : Previous S.product q, S.delta q x = prevDiff S.product q y := by
      cases q with
      | zero =>
        refine ⟨0, ?_⟩
        funext n
        apply Subtype.ext
        have e : z n - cyclesMap (S.transition n) 0 (z (n + 1)) = 0 := by
          refine (bd_zero _).1 ((QuotientAddGroup.eq_zero_iff _).1 ?_)
          rw [QuotientAddGroup.mk_sub]
          have := hv' n
          rw [← hz n, ← hz (n + 1)] at this
          exact this
        have e' := congrArg (fun w : Cycles (S.stage n) 0 => (w.1.1 : S.X.obj 0)) e
        show (z n).1.1 - (z (n + 1)).1.1 = 0
        exact e'
      | succ p =>
        have hb : ∀ n, ∃ w : (S.stage n).obj p,
            (S.stage n).d p w = (z n - cyclesMap (S.transition n) (p + 1) (z (n + 1))).1 := by
          intro n
          refine (mem_bd _).1 ((QuotientAddGroup.eq_zero_iff _).1 ?_)
          rw [QuotientAddGroup.mk_sub]
          have := hv' n
          rw [← hz n, ← hz (n + 1)] at this
          exact this
        choose w hw using hb
        refine ⟨w, ?_⟩
        funext n
        apply Subtype.ext
        show (z n).1.1 - (z (n + 1)).1.1 = ((S.stage n).d p (w n)).1
        rw [hw n]
        rfl
    obtain ⟨y, hy⟩ := hy
    have hcyc : ((x, y) : S.total.obj q) ∈ (S.total.d q).ker := by
      apply AddMonoidHom.mem_ker.2
      apply Prod.ext
      · funext n
        exact AddMonoidHom.mem_ker.1 (z n).2
      · show S.delta q x - prevDiff S.product q y = 0
        rw [hy, sub_self]
    obtain ⟨c, hc⟩ := aug_surj S q (QuotientAddGroup.mk ⟨(x, y), hcyc⟩)
    refine ⟨c, Subtype.ext ?_⟩
    funext n
    show S.edge q (Hmap S.augmentation q c) n = v n
    rw [hc, ← hz n]
    rfl
  · intro n
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    rfl
