import OMAStatements.S_mo_175779
import Mathlib

/-!
# Proof of mo-175779

For `x` outside the base locus the unique point of the pencil graph over `x` is
`[s₁(x) : -s₀(x)]`: any `[a : b]` with `a s₀ + b s₁ = 0` is a nonzero multiple of it. Over the base
locus every point of `ℙ¹` lies in the graph. The Jacobian statements are linear algebra (vary
`u₀, u₁` resp. use `u₀ = u₁ = 0`). For the count, `ℙ¹(K) ≃ Option K` (`[1 : a] ↔ a`,
`[0 : 1] ↔ none`) and the graph is `(X \ B) ⊕ (B × ℙ¹(K))`.
-/

namespace OMA.mo_175779_proof

open OMA.S_mo_175779

/-- The point `[a : b]`. -/
def mkP {K : Type} [Field K] (a b : K) (h : (a, b) ≠ (0, 0)) : P1 K :=
  Quotient.mk (p1Setoid K) ⟨(a, b), h⟩

theorem ne_zero_pair {K : Type} [Field K] (a b : K) : (a, b) ≠ (0, 0) ↔ ¬ (a = 0 ∧ b = 0) := by
  constructor
  · intro h hab
    apply h
    rw [hab.1, hab.2]
  · intro h hab
    apply h
    exact ⟨congrArg Prod.fst hab, congrArg Prod.snd hab⟩

theorem graph_mk {K X : Type} [Field K] (s0 s1 : X → K) (x : X) (a b : K) (h) :
    inPencilGraph s0 s1 x (mkP a b h) ↔ a * s0 x + b * s1 x = 0 := Iff.rfl

theorem good_pt {K X : Type} [Field K] (s0 s1 : X → K) (x : X) (hx : ¬ (s0 x = 0 ∧ s1 x = 0)) :
    (s1 x, -s0 x) ≠ (0, 0) := by
  rw [ne_zero_pair]
  intro h
  apply hx
  exact ⟨neg_eq_zero.1 h.2, h.1⟩

theorem unique_pt {K X : Type} [Field K] (s0 s1 : X → K) (x : X)
    (hx : ¬ (s0 x = 0 ∧ s1 x = 0)) (p : P1 K) (hp : inPencilGraph s0 s1 x p) :
    p = mkP (s1 x) (-s0 x) (good_pt s0 s1 x hx) := by
  induction p using Quotient.inductionOn with
  | h t =>
    obtain ⟨⟨a, b⟩, hab⟩ := t
    have hab' := (ne_zero_pair a b).1 hab
    have hp' : a * s0 x + b * s1 x = 0 := hp
    apply Quotient.sound
    show ∃ c : K, c ≠ 0 ∧ c * a = s1 x ∧ c * b = -s0 x
    by_cases h0 : s0 x = 0
    · have h1 : s1 x ≠ 0 := fun h => hx ⟨h0, h⟩
      rw [h0, mul_zero, zero_add] at hp'
      have hb : b = 0 := (mul_eq_zero.1 hp').resolve_right h1
      have ha : a ≠ 0 := fun h => hab' ⟨h, hb⟩
      refine ⟨s1 x / a, div_ne_zero h1 ha, ?_, ?_⟩
      · show s1 x / a * a = s1 x
        exact div_mul_cancel₀ _ ha
      · show s1 x / a * b = -s0 x
        rw [hb, h0, mul_zero, neg_zero]
    · have hb : b ≠ 0 := by
        intro hb
        rw [hb, zero_mul, add_zero] at hp'
        exact hab' ⟨(mul_eq_zero.1 hp').resolve_right h0, hb⟩
      refine ⟨-s0 x / b, div_ne_zero (neg_ne_zero.2 h0) hb, ?_, ?_⟩
      · show -s0 x / b * a = s1 x
        rw [div_mul_eq_mul_div, div_eq_iff hb]
        linear_combination -hp'
      · show -s0 x / b * b = -s0 x
        exact div_mul_cancel₀ _ hb

theorem base_all {K X : Type} [Field K] (s0 s1 : X → K) (x : X) (hx : s0 x = 0 ∧ s1 x = 0)
    (p : P1 K) : inPencilGraph s0 s1 x p := by
  induction p using Quotient.inductionOn with
  | h t =>
    show t.1.1 * s0 x + t.1.2 * s1 x = 0
    rw [hx.1, hx.2, mul_zero, mul_zero, add_zero]

/-- `Option K ≃ ℙ¹(K)`. -/
noncomputable def optEquiv (K : Type) [Field K] : Option K ≃ P1 K := by
  have h01 : ((0 : K), (1 : K)) ≠ (0, 0) := by
    rw [ne_zero_pair]; intro h; exact one_ne_zero h.2
  have h1a : ∀ a : K, ((1 : K), a) ≠ (0, 0) := by
    intro a; rw [ne_zero_pair]; intro h; exact one_ne_zero h.1
  let e : Option K → P1 K := fun o => match o with
    | none => mkP 0 1 h01
    | some a => mkP 1 a (h1a a)
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro o1 o2 h
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some b =>
        obtain ⟨c, hc, h1, _⟩ := Quotient.exact h
        exfalso
        have h1' : c * 0 = 1 := h1
        rw [mul_zero] at h1'
        exact zero_ne_one h1'
    | some a =>
      cases o2 with
      | none =>
        obtain ⟨c, hc, h1, _⟩ := Quotient.exact h
        exfalso
        have h1' : c * 1 = 0 := h1
        rw [mul_one] at h1'
        exact hc h1'
      | some b =>
        obtain ⟨c, hc, h1, h2⟩ := Quotient.exact h
        have h1' : c * 1 = 1 := h1
        have h2' : c * a = b := h2
        rw [mul_one] at h1'
        rw [h1', one_mul] at h2'
        rw [h2']
  · intro p
    induction p using Quotient.inductionOn with
    | h t =>
      obtain ⟨⟨x, y⟩, hxy⟩ := t
      have hxy' := (ne_zero_pair x y).1 hxy
      by_cases hx : x = 0
      · have hy : y ≠ 0 := fun h => hxy' ⟨hx, h⟩
        refine ⟨none, Quotient.sound ?_⟩
        show ∃ c : K, c ≠ 0 ∧ c * 0 = x ∧ c * 1 = y
        exact ⟨y, hy, by rw [mul_zero, hx], by rw [mul_one]⟩
      · refine ⟨some (y / x), Quotient.sound ?_⟩
        show ∃ c : K, c ≠ 0 ∧ c * 1 = x ∧ c * (y / x) = y
        exact ⟨x, hx, by rw [mul_one], by field_simp⟩

end OMA.mo_175779_proof

open OMA.S_mo_175779 in
theorem OMA.solution : type_of% @OMA.S_mo_175779.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K X _ s0 s1
    refine ⟨fun x hx => ?_, fun x hx p => OMA.mo_175779_proof.base_all s0 s1 x hx p⟩
    have hx' : ¬ (s0 x = 0 ∧ s1 x = 0) := by
      intro h
      rcases hx with h' | h'
      · exact h' h.1
      · exact h' h.2
    refine ⟨OMA.mo_175779_proof.mkP (s1 x) (-s0 x) (OMA.mo_175779_proof.good_pt s0 s1 x hx'),
      ?_, fun p hp => OMA.mo_175779_proof.unique_pt s0 s1 x hx' p hp⟩
    show s1 x * s0 x + -s0 x * s1 x = 0
    ring
  · intro K X _ s0 s1
    refine ⟨fun x hx p => OMA.mo_175779_proof.base_all s0 s1 x hx p, fun x p1 p2 hne h1 h2 => ?_⟩
    by_contra hx
    apply hne
    rw [OMA.mo_175779_proof.unique_pt s0 s1 x hx p1 h1,
      OMA.mo_175779_proof.unique_pt s0 s1 x hx p2 h2]
  · intro K V _ _ _ s0x s1x ds0 ds1
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨?_, ?_⟩
    · intro hs t0 t1 _
      unfold OMA.S_mo_175779.pencilJacobianNonzero
      intro hall
      have e1 := hall v 0 0
      have e2 := hall v 1 0
      have e3 := hall v 0 1
      rcases hs with h | h
      · exact h (by linear_combination e2 - e1)
      · exact h (by linear_combination e3 - e1)
    · intro hs
      constructor
      · intro hJ a b hab
        by_contra hne
        have hne' : (a, b) ≠ (0, 0) := (OMA.mo_175779_proof.ne_zero_pair a b).2 hne
        have hJ' := hJ a b hne'
        unfold OMA.S_mo_175779.pencilJacobianNonzero at hJ'
        apply hJ'
        intro w u0 u1
        rw [hs.1, hs.2, mul_zero, mul_zero, add_zero, add_zero]
        exact hab w
      · intro hind t0 t1 ht
        unfold OMA.S_mo_175779.pencilJacobianNonzero
        intro hall
        have h0 : ∀ w, t0 * ds0 w + t1 * ds1 w = 0 := by
          intro w
          have := hall w 0 0
          rw [hs.1, hs.2, mul_zero, add_zero, add_zero] at this
          exact this
        exact (OMA.mo_175779_proof.ne_zero_pair t0 t1).1 ht (hind t0 t1 h0)
  · intro K X _ _ _ _ _ s0 s1
    let eP := OMA.mo_175779_proof.optEquiv K
    letI instP1 : Fintype (P1 K) := Fintype.ofEquiv (Option K) eP
    let Sty := {x : X // ¬ (s0 x = 0 ∧ s1 x = 0)} ⊕ (BaseLocus s0 s1 × P1 K)
    let e2 : Sty ≃ PencilGraph s0 s1 :=
      { toFun := Sum.elim
          (fun z => ⟨(z.1, OMA.mo_175779_proof.mkP (s1 z.1) (-s0 z.1)
              (OMA.mo_175779_proof.good_pt s0 s1 z.1 z.2)), by
                show s1 z.1 * s0 z.1 + -s0 z.1 * s1 z.1 = 0
                ring⟩)
          (fun w => ⟨(w.1.1, w.2), OMA.mo_175779_proof.base_all s0 s1 w.1.1 w.1.2 w.2⟩)
        invFun := fun z => if hb : s0 z.1.1 = 0 ∧ s1 z.1.1 = 0 then Sum.inr (⟨z.1.1, hb⟩, z.1.2)
          else Sum.inl ⟨z.1.1, hb⟩
        left_inv := by
          intro z
          rcases z with z | w
          · have hz : ¬ (s0 z.1 = 0 ∧ s1 z.1 = 0) := z.2
            simp only [Sum.elim_inl]
            exact dif_neg hz
          · have hw : s0 w.1.1 = 0 ∧ s1 w.1.1 = 0 := w.1.2
            simp only [Sum.elim_inr]
            exact dif_pos hw
        right_inv := by
          intro z
          obtain ⟨⟨x, p⟩, hz⟩ := z
          by_cases hb : s0 x = 0 ∧ s1 x = 0
          · simp only [dif_pos hb, Sum.elim_inr]
          · simp only [dif_neg hb, Sum.elim_inl]
            apply Subtype.ext
            show (x, OMA.mo_175779_proof.mkP (s1 x) (-s0 x) _) = (x, p)
            rw [← OMA.mo_175779_proof.unique_pt s0 s1 x hb p hz] }
    refine ⟨instP1, Fintype.ofEquiv Sty e2, inferInstance, ?_, ?_⟩
    · rw [Fintype.card_congr eP.symm, Fintype.card_option]
    · rw [Fintype.ofEquiv_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_congr eP.symm,
        Fintype.card_option]
      have hc : Fintype.card {x : X // ¬ (s0 x = 0 ∧ s1 x = 0)} =
          Fintype.card X - Fintype.card {x : X // s0 x = 0 ∧ s1 x = 0} :=
        Fintype.card_subtype_compl _
      have hB : Fintype.card {x : X // s0 x = 0 ∧ s1 x = 0} = Fintype.card (BaseLocus s0 s1) :=
        Fintype.card_congr (Equiv.refl _)
      have hB2 : @Fintype.card (BaseLocus s0 s1) inferInstance = Fintype.card (BaseLocus s0 s1) :=
        Fintype.card_congr (Equiv.refl _)
      have hB3 : Fintype.card (BaseLocus s0 s1 × P1 K) =
          Fintype.card (BaseLocus s0 s1) * (Fintype.card K + 1) := by
        rw [Fintype.card_prod, Fintype.card_congr eP.symm, Fintype.card_option]
      have hle : Fintype.card (BaseLocus s0 s1) ≤ Fintype.card X := Fintype.card_subtype_le _
      have hm : Fintype.card (BaseLocus s0 s1) * (Fintype.card K + 1) =
          Fintype.card K * Fintype.card (BaseLocus s0 s1) + Fintype.card (BaseLocus s0 s1) := by
        rw [Nat.mul_succ, Nat.mul_comm]
      omega
