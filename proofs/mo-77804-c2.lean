import OMAStatements.S_mo_77804_c2
import Mathlib

namespace LV33mo77804

open OMA.S_mo_77804_c2

theorem acyc_of_lt {N : ℕ} (E : Finset (Fin N × Fin N)) (h : ∀ e ∈ E, e.1 < e.2) :
    IsAcyclic E := by
  have key : ∀ a b, Relation.TransGen (fun a b => (a, b) ∈ E) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact lt_trans ih (h _ hbc)
  intro v hv
  exact lt_irrefl v (key v v hv)

theorem card_le_choose {N : ℕ} (E : Finset (Fin N × Fin N)) (hE : IsAcyclic E) :
    E.card ≤ N * (N - 1) / 2 := by
  have hloop : ∀ e ∈ E, e.1 ≠ e.2 := by
    rintro ⟨a, b⟩ he heq
    simp only at heq
    rw [heq] at he
    exact hE b (Relation.TransGen.single he)
  have hanti : ∀ e ∈ E, e.swap ∉ E := by
    rintro ⟨a, b⟩ he h
    simp only [Prod.swap_prod_mk] at h
    exact hE a (Relation.TransGen.head he (Relation.TransGen.single h))
  have hdisj : Disjoint E (E.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hb
    exact hanti e he ha
  have hsub : E ∪ E.image Prod.swap ⊆ (Finset.univ : Finset (Fin N)).offDiag := by
    intro a ha
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hloop a ha
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
      exact fun h => hloop e he h.symm
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Prod.swap_injective,
    Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h1
  rw [Nat.le_div_iff_mul_le (by norm_num), Nat.mul_sub_one]
  omega

theorem card_le_deg {N k : ℕ} (E : Finset (Fin N × Fin N)) (hd : ∀ v, degree E v < k) :
    E.card ≤ N * (k - 1) / 2 := by
  have h1 : E.card = ∑ v : Fin N, (E.filter (fun e => e.1 = v)).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
  have h2 : E.card = ∑ v : Fin N, (E.filter (fun e => e.2 = v)).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => Finset.mem_univ _)
  have h3 : ∑ v : Fin N, degree E v ≤ ∑ _v : Fin N, (k - 1) :=
    Finset.sum_le_sum (fun v _ => by have := hd v; omega)
  have h4 : ∑ v : Fin N, degree E v = 2 * E.card := by
    unfold degree
    rw [Finset.sum_add_distrib, ← h1, ← h2]
    ring
  rw [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  linarith

/-- The degree of the image of an injective edge map, all of whose edges go upwards. -/
theorem deg_image {α : Type} [Fintype α] [DecidableEq α] {N : ℕ} (f : α → Fin N × Fin N)
    (hf : Function.Injective f) (hlt : ∀ a, (f a).1 < (f a).2) (x : Fin N) :
    degree (Finset.univ.image f) x =
      (Finset.univ.filter (fun a => (f a).1 = x ∨ (f a).2 = x)).card := by
  unfold degree
  rw [Finset.filter_image, Finset.filter_image, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hf, Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro a _ h1 h2
  have := hlt a
  rw [h1, h2] at this
  exact lt_irrefl _ this

theorem deg_union {N : ℕ} (E F : Finset (Fin N × Fin N)) (x : Fin N) :
    degree (E ∪ F) x ≤ degree E x + degree F x := by
  unfold degree
  rw [Finset.filter_union, Finset.filter_union]
  have := Finset.card_union_le (E.filter fun e => e.1 = x) (F.filter fun e => e.1 = x)
  have := Finset.card_union_le (E.filter fun e => e.2 = x) (F.filter fun e => e.2 = x)
  omega

/-- All pairs `a < b`. -/
theorem full_case (N : ℕ) :
    ∃ E : Finset (Fin N × Fin N), (∀ e ∈ E, e.1 < e.2) ∧ (∀ v, degree E v ≤ N - 1) ∧
      E.card = N * (N - 1) / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin N × Fin N), T = Finset.univ.filter (fun e => e.1 < e.2) :=
    ⟨_, rfl⟩
  have hmem : ∀ e, e ∈ T ↔ e.1 < e.2 := by
    intro e
    rw [hT, Finset.mem_filter]
    simp
  refine ⟨T, fun e he => (hmem e).1 he, ?_, ?_⟩
  · intro x
    have hdis : Disjoint (T.filter fun e => e.1 = x) (T.filter fun e => e.2 = x) := by
      rw [Finset.disjoint_filter]
      intro e he h1 h2
      have := (hmem e).1 he
      rw [h1, h2] at this
      exact lt_irrefl _ this
    unfold degree
    rw [← Finset.card_union_of_disjoint hdis]
    have hle : ((T.filter fun e => e.1 = x) ∪ (T.filter fun e => e.2 = x)).card ≤
        ((Finset.univ : Finset (Fin N)).erase x).card := by
      apply Finset.card_le_card_of_injOn (fun e => if e.1 = x then e.2 else e.1)
      · intro e he
        have he' := Finset.mem_coe.1 he
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at he'
        apply Finset.mem_coe.2
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rcases he' with ⟨he, h1⟩ | ⟨he, h2⟩
        · have := (hmem e).1 he
          show (if e.1 = x then e.2 else e.1) ≠ x
          rw [if_pos h1]
          intro h
          rw [h1, h] at this
          exact lt_irrefl _ this
        · have := (hmem e).1 he
          by_cases h1 : e.1 = x
          · rw [h1, h2] at this
            exact absurd this (lt_irrefl _)
          · show (if e.1 = x then e.2 else e.1) ≠ x
            rw [if_neg h1]
            exact h1
      · intro e he e' he' hee
        have hA := Finset.mem_coe.1 he
        have hB := Finset.mem_coe.1 he'
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hA hB
        have lt1 : e.1 < e.2 := by
          rcases hA with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (hmem e).1 h
        have lt2 : e'.1 < e'.2 := by
          rcases hB with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (hmem e').1 h
        have hx : e.1 = x ∨ e.2 = x := by
          rcases hA with ⟨_, h⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr h
        have hx' : e'.1 = x ∨ e'.2 = x := by
          rcases hB with ⟨_, h⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr h
        replace hee : (if e.1 = x then e.2 else e.1) = (if e'.1 = x then e'.2 else e'.1) := hee
        by_cases c1 : e.1 = x <;> by_cases c2 : e'.1 = x
        · rw [if_pos c1, if_pos c2] at hee
          exact Prod.ext (c1.trans c2.symm) hee
        · rw [if_pos c1, if_neg c2] at hee
          have c2' : e'.2 = x := hx'.resolve_left c2
          rw [← hee, c2', ← c1] at lt2
          exact absurd (lt_trans lt1 lt2) (lt_irrefl _)
        · rw [if_neg c1, if_pos c2] at hee
          have c1' : e.2 = x := hx.resolve_left c1
          rw [hee, c1', ← c2] at lt1
          exact absurd (lt_trans lt1 lt2) (lt_irrefl _)
        · rw [if_neg c1, if_neg c2] at hee
          exact Prod.ext hee ((hx.resolve_left c1).trans (hx'.resolve_left c2).symm)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  · have hdisj : Disjoint T (T.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hb
      have h1 := (hmem e).1 he
      have h2 := (hmem _).1 ha
      simp only [Prod.fst_swap, Prod.snd_swap] at h2
      exact absurd (lt_trans h1 h2) (lt_irrefl _)
    have hU : T ∪ T.image Prod.swap = (Finset.univ : Finset (Fin N)).offDiag := by
      ext a
      rw [Finset.mem_union, Finset.mem_offDiag, Finset.mem_image]
      constructor
      · rintro (ha | ⟨e, he, rfl⟩)
        · exact ⟨Finset.mem_univ _, Finset.mem_univ _, ne_of_lt ((hmem a).1 ha)⟩
        · refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
          simp only [Prod.fst_swap, Prod.snd_swap]
          exact ne_of_gt ((hmem e).1 he)
      · rintro ⟨-, -, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ((hmem a).2 h)
        · exact Or.inr ⟨a.swap, (hmem _).2 h, Prod.swap_swap a⟩
    have h1 := congrArg Finset.card hU
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Prod.swap_injective,
      Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h1
    rw [Nat.mul_sub_one]
    omega

/-- The circulant edge map: vertex `v`, offset `s + 1`, wrapping around. -/
def phi (N h : ℕ) (hh : h < N) (p : Fin N × Fin h) : Fin N × Fin N :=
  if hc : p.1.val + p.2.val + 1 < N then (p.1, ⟨p.1.val + p.2.val + 1, hc⟩)
  else (⟨p.1.val + p.2.val + 1 - N, by have := p.1.isLt; have := p.2.isLt; omega⟩, p.1)

theorem phi_spec (N h : ℕ) (hh : h < N) (p : Fin N × Fin h) :
    ((phi N h hh p).1.val = p.1.val ∧ (phi N h hh p).2.val = p.1.val + p.2.val + 1 ∧
        p.1.val + p.2.val + 1 < N) ∨
      ((phi N h hh p).1.val = p.1.val + p.2.val + 1 - N ∧ (phi N h hh p).2.val = p.1.val ∧
        N ≤ p.1.val + p.2.val + 1) := by
  unfold phi
  split_ifs with hc
  · exact Or.inl ⟨rfl, rfl, hc⟩
  · exact Or.inr ⟨rfl, rfl, by omega⟩

theorem phi_lt (N h : ℕ) (hh : h < N) (p : Fin N × Fin h) :
    (phi N h hh p).1 < (phi N h hh p).2 := by
  have hs := p.2.isLt
  rw [Fin.lt_def]
  rcases phi_spec N h hh p with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2]; omega
  · rw [h1, h2]; omega

theorem phi_inj (N h : ℕ) (hh : h < N) (h2 : 2 * h < N) : Function.Injective (phi N h hh) := by
  intro p q e
  have e1 : (phi N h hh p).1.val = (phi N h hh q).1.val := by rw [e]
  have e2 : (phi N h hh p).2.val = (phi N h hh q).2.val := by rw [e]
  have hp := p.2.isLt
  have hq := q.2.isLt
  have hp1 := p.1.isLt
  have hq1 := q.1.isLt
  have key : p.1.val = q.1.val ∧ p.2.val = q.2.val := by
    rcases phi_spec N h hh p with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
      rcases phi_spec N h hh q with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · constructor <;> omega
    · exfalso; omega
    · exfalso; omega
    · constructor <;> omega
  exact Prod.ext (Fin.ext key.1) (Fin.ext key.2)

theorem phi_deg (N h : ℕ) (hh : h < N) (h2 : 2 * h < N) (x : Fin N) :
    degree (Finset.univ.image (phi N h hh)) x ≤ 2 * h := by
  rw [deg_image _ (phi_inj N h hh h2) (phi_lt N h hh)]
  set B1 := Finset.univ.filter (fun p : Fin N × Fin h => p.1.val = x.val) with hB1
  set B2 := Finset.univ.filter (fun p : Fin N × Fin h =>
    p.1.val + p.2.val + 1 = x.val ∨ p.1.val + p.2.val + 1 = x.val + N) with hB2
  have hsub : Finset.univ.filter (fun p => (phi N h hh p).1 = x ∨ (phi N h hh p).2 = x) ⊆
      B1 ∪ B2 := by
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    have hx : (phi N h hh p).1.val = x.val ∨ (phi N h hh p).2.val = x.val := by
      rcases hp' with h1 | h1
      · exact Or.inl (by rw [h1])
      · exact Or.inr (by rw [h1])
    rw [Finset.mem_union, hB1, hB2, Finset.mem_filter, Finset.mem_filter]
    rcases phi_spec N h hh p with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · rw [a1, a2] at hx
      rcases hx with hx | hx
      · exact Or.inl ⟨Finset.mem_univ _, hx⟩
      · exact Or.inr ⟨Finset.mem_univ _, Or.inl hx⟩
    · rw [a1, a2] at hx
      rcases hx with hx | hx
      · exact Or.inr ⟨Finset.mem_univ _, Or.inr (by omega)⟩
      · exact Or.inl ⟨Finset.mem_univ _, hx⟩
  have hB1c : B1.card ≤ h := by
    have := Finset.card_le_card_of_injOn (s := B1) (t := (Finset.univ : Finset (Fin h)))
      (fun p => p.2) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
        intro p hp q hq e
        have hp1 := Finset.mem_coe.1 hp
        have hq1 := Finset.mem_coe.1 hq
        rw [hB1, Finset.mem_filter] at hp1 hq1
        exact Prod.ext (Fin.ext (hp1.2.trans hq1.2.symm)) e)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hB2c : B2.card ≤ h := by
    have := Finset.card_le_card_of_injOn (s := B2) (t := (Finset.univ : Finset (Fin h)))
      (fun p => p.2) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
        intro p hp q hq e
        have hp1 := Finset.mem_coe.1 hp
        have hq1 := Finset.mem_coe.1 hq
        rw [hB2, Finset.mem_filter] at hp1 hq1
        have hp2 := hp1.2
        have hq2 := hq1.2
        have e' : p.2.val = q.2.val := by rw [show p.2 = q.2 from e]
        have := p.1.isLt
        have := q.1.isLt
        exact Prod.ext (Fin.ext (by omega)) e)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have := Finset.card_le_card hsub
  have := Finset.card_union_le B1 B2
  omega

theorem phi_card (N h : ℕ) (hh : h < N) (h2 : 2 * h < N) :
    (Finset.univ.image (phi N h hh)).card = N * h := by
  rw [Finset.card_image_of_injective _ (phi_inj N h hh h2), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The matching `v ↦ v + N/2` for `v < N/2`. -/
def psi (N : ℕ) (v : Fin (N / 2)) : Fin N × Fin N :=
  (⟨v.val, by have := v.isLt; omega⟩, ⟨v.val + N / 2, by have := v.isLt; omega⟩)

theorem psi_inj (N : ℕ) : Function.Injective (psi N) := by
  intro a b e
  have : (psi N a).1.val = (psi N b).1.val := by rw [e]
  exact Fin.ext this

theorem psi_lt (N : ℕ) (v : Fin (N / 2)) : (psi N v).1 < (psi N v).2 := by
  have := v.isLt
  rw [Fin.lt_def]
  show v.val < v.val + N / 2
  omega

theorem psi_deg (N : ℕ) (x : Fin N) : degree (Finset.univ.image (psi N)) x ≤ 1 := by
  rw [deg_image _ (psi_inj N) (psi_lt N)]
  rw [Finset.card_le_one]
  intro a ha b hb
  have ha' := (Finset.mem_filter.1 ha).2
  have hb' := (Finset.mem_filter.1 hb).2
  have hav : a.val = x.val ∨ a.val + N / 2 = x.val := by
    rcases ha' with h | h
    · exact Or.inl (by rw [← h]; rfl)
    · exact Or.inr (by rw [← h]; rfl)
  have hbv : b.val = x.val ∨ b.val + N / 2 = x.val := by
    rcases hb' with h | h
    · exact Or.inl (by rw [← h]; rfl)
    · exact Or.inr (by rw [← h]; rfl)
  have := a.isLt
  have := b.isLt
  apply Fin.ext
  omega

theorem psi_card (N : ℕ) : (Finset.univ.image (psi N)).card = N / 2 := by
  rw [Finset.card_image_of_injective _ (psi_inj N), Finset.card_univ, Fintype.card_fin]

theorem phi_psi_disj (N h : ℕ) (hh : h < N) (h3 : 2 * h + 3 ≤ N) :
    Disjoint (Finset.univ.image (phi N h hh)) (Finset.univ.image (psi N)) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨v, -, hv⟩ := Finset.mem_image.1 he'
  have e1 : (psi N v).1.val = (phi N h hh p).1.val := by rw [hv]
  have e2 : (psi N v).2.val = (phi N h hh p).2.val := by rw [hv]
  have hpv : (psi N v).1.val = v.val := rfl
  have hpv2 : (psi N v).2.val = v.val + N / 2 := rfl
  have hs := p.2.isLt
  have := v.isLt
  rcases phi_spec N h hh p with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> omega

end LV33mo77804

theorem OMA.solution : type_of% @OMA.S_mo_77804_c2.main := by
  intro N k hk
  refine ⟨?_, ?_⟩
  · show ∃ E : Finset (Fin N × Fin N), OMA.S_mo_77804_c2.IsAcyclic E ∧
      (∀ v : Fin N, OMA.S_mo_77804_c2.degree E v < k) ∧
      E.card = min (N * (N - 1) / 2) (N * (k - 1) / 2)
    by_cases hNk : N ≤ k
    · obtain ⟨E, hlt, hdeg, hcard⟩ := LV33mo77804.full_case N
      have hmin : min (N * (N - 1) / 2) (N * (k - 1) / 2) = N * (N - 1) / 2 :=
        min_eq_left (Nat.div_le_div_right (Nat.mul_le_mul_left N (by omega)))
      refine ⟨E, LV33mo77804.acyc_of_lt E hlt, fun v => ?_, by rw [hmin, hcard]⟩
      have := hdeg v
      omega
    · push_neg at hNk
      obtain ⟨d, hd⟩ : ∃ d, d = k - 1 := ⟨_, rfl⟩
      rw [← hd]
      have hdN : d + 2 ≤ N := by omega
      have hmin : min (N * (N - 1) / 2) (N * d / 2) = N * d / 2 :=
        min_eq_right (Nat.div_le_div_right (Nat.mul_le_mul_left N (by omega)))
      rw [hmin]
      obtain ⟨h, hh2⟩ : ∃ h, h = d / 2 := ⟨_, rfl⟩
      have hhN : h < N := by omega
      have h2 : 2 * h < N := by omega
      rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
      · -- `d = 2 h`
        have hdh : d = 2 * h := by omega
        refine ⟨Finset.univ.image (LV33mo77804.phi N h hhN), LV33mo77804.acyc_of_lt _ ?_,
          fun v => ?_, ?_⟩
        · intro e he
          obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
          exact LV33mo77804.phi_lt N h hhN p
        · have := LV33mo77804.phi_deg N h hhN h2 v
          omega
        · rw [LV33mo77804.phi_card N h hhN h2, hdh]
          have : N * (2 * h) = 2 * (N * h) := by ring
          rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      · -- `d = 2 h + 1`
        have hdh : d = 2 * h + 1 := by omega
        have h3 : 2 * h + 3 ≤ N := by omega
        refine ⟨Finset.univ.image (LV33mo77804.phi N h hhN) ∪ Finset.univ.image (LV33mo77804.psi N),
          LV33mo77804.acyc_of_lt _ ?_, fun v => ?_, ?_⟩
        · intro e he
          rcases Finset.mem_union.1 he with he | he
          · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
            exact LV33mo77804.phi_lt N h hhN p
          · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
            exact LV33mo77804.psi_lt N p
        · have := LV33mo77804.deg_union (Finset.univ.image (LV33mo77804.phi N h hhN))
            (Finset.univ.image (LV33mo77804.psi N)) v
          have := LV33mo77804.phi_deg N h hhN h2 v
          have := LV33mo77804.psi_deg N v
          omega
        · rw [Finset.card_union_of_disjoint (LV33mo77804.phi_psi_disj N h hhN h3),
            LV33mo77804.phi_card N h hhN h2, LV33mo77804.psi_card N, hdh]
          have : N * (2 * h + 1) = N + 2 * (N * h) := by ring
          rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
          ring
  · rintro m ⟨E, hE, hdeg, rfl⟩
    exact le_min (LV33mo77804.card_le_choose E hE) (LV33mo77804.card_le_deg E hdeg)
