import OMAStatements.S_mo_275129
import Mathlib

namespace OMA.mo_275129_proof
open OMA.S_mo_275129

noncomputable def H (x y u v : ℝ) : ℝ := (if u < x then 1 else 0) * (if v < y then 1 else 0)

noncomputable def D (p q u v : ℝ) : ℝ := (if u = p then 1 else 0) * (if v = q then 1 else 0)

def corner (Ψ : ℝ → ℝ → ℝ) (c : Rect) : ℝ := Ψ c.l c.b - Ψ c.l c.t - Ψ c.r c.b + Ψ c.r c.t

lemma step1 (l r x : ℝ) (h : l < r) :
    ((if l < x then (1:ℝ) else 0) - (if r < x then 1 else 0)) = if l < x ∧ x ≤ r then 1 else 0 := by
  by_cases h1 : l < x
  · by_cases h2 : r < x
    · rw [if_pos h1, if_pos h2, if_neg (show ¬ (l < x ∧ x ≤ r) from fun hh => by linarith [hh.2])]
      all_goals ring
    · rw [if_pos h1, if_neg h2, if_pos (show l < x ∧ x ≤ r from ⟨h1, not_lt.mp h2⟩)]
      all_goals ring
  · rw [if_neg h1, if_neg (show ¬ (r < x) from fun hh => h1 (lt_trans h hh)),
      if_neg (show ¬ (l < x ∧ x ≤ r) from fun hh => h1 hh.1)]
    all_goals ring

lemma corner_H (c : Rect) (x y : ℝ) :
    corner (H x y) c = if (c.l < x ∧ x ≤ c.r ∧ c.b < y ∧ y ≤ c.t) then 1 else 0 := by
  have e1 := step1 c.l c.r x c.lr
  have e2 := step1 c.b c.t y c.bt
  have hc : corner (H x y) c = ((if c.l < x then (1:ℝ) else 0) - (if c.r < x then 1 else 0)) *
      ((if c.b < y then (1:ℝ) else 0) - (if c.t < y then 1 else 0)) := by
    unfold corner H
    all_goals ring
  rw [hc, e1, e2]
  by_cases hA : c.l < x ∧ x ≤ c.r
  · by_cases hB : c.b < y ∧ y ≤ c.t
    · rw [if_pos hA, if_pos hB, if_pos (show c.l < x ∧ x ≤ c.r ∧ c.b < y ∧ y ≤ c.t from
        ⟨hA.1, hA.2, hB.1, hB.2⟩)]
      all_goals ring
    · rw [if_pos hA, if_neg hB, if_neg (show ¬ (c.l < x ∧ x ≤ c.r ∧ c.b < y ∧ y ≤ c.t) from
        fun hh => hB ⟨hh.2.2.1, hh.2.2.2⟩)]
      all_goals ring
  · rw [if_neg hA, if_neg (show ¬ (c.l < x ∧ x ≤ c.r ∧ c.b < y ∧ y ≤ c.t) from
      fun hh => hA ⟨hh.1, hh.2.1⟩)]
    all_goals ring

lemma cover_eq (R : Finset Rect) (x y : ℝ) :
    (cover R x y : ℝ) = ∑ c ∈ R, corner (H x y) c := by
  unfold cover
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [corner_H]
  by_cases hc : c.contains x y
  · rw [if_pos hc, if_pos (show c.l < x ∧ x ≤ c.r ∧ c.b < y ∧ y ≤ c.t from hc)]
    all_goals simp
  · rw [if_neg hc, if_neg (show ¬ (c.l < x ∧ x ≤ c.r ∧ c.b < y ∧ y ≤ c.t) from hc)]
    all_goals simp

lemma step2 (p e u : ℝ) (he : 0 < e) (hu : ¬ (p < u ∧ u < p + e)) :
    (if u < p + e then (1:ℝ) else 0) - (if u < p then 1 else 0) = if u = p then 1 else 0 := by
  by_cases h1 : u < p
  · rw [if_pos (show u < p + e by linarith), if_pos h1, if_neg (show ¬ (u = p) from ne_of_lt h1)]
    all_goals ring
  · by_cases h2 : u = p
    · rw [if_pos (show u < p + e by rw [h2]; linarith), if_neg h1, if_pos h2]
      all_goals ring
    · have h3 : p < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      rw [if_neg (show ¬ (u < p + e) from fun hh => hu ⟨h3, hh⟩), if_neg h1, if_neg h2]
      all_goals ring

lemma pt {p q e u v : ℝ} (he : 0 < e) (hu : ¬ (p < u ∧ u < p + e))
    (hv : ¬ (q < v ∧ v < q + e)) :
    D p q u v = H (p + e) (q + e) u v - H p (q + e) u v - H (p + e) q u v + H p q u v := by
  unfold D H
  rw [← step2 p e u he hu, ← step2 q e v he hv]
  all_goals ring

lemma evg (p u : ℝ) : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ¬ (p < u ∧ u < p + e) := by
  by_cases hu : p < u
  · have hm : Set.Iio (u - p) ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hu))
    filter_upwards [hm] with e he
    intro hh
    have he' : e < u - p := he
    linarith [hh.2]
  · filter_upwards with e hh
    exact hu hh.1

lemma point (R S : Finset Rect)
    (h : ∀ x y, ∑ c ∈ R, corner (H x y) c = ∑ c ∈ S, corner (H x y) c) (p q : ℝ) :
    ∑ c ∈ R, corner (D p q) c = ∑ c ∈ S, corner (D p q) c := by
  classical
  have h0 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ∈ Set.Ioi (0:ℝ) :=
    eventually_mem_nhdsWithin
  have h1 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ c ∈ R ∪ S,
      (¬ (p < c.l ∧ c.l < p + e)) ∧ (¬ (p < c.r ∧ c.r < p + e)) ∧
      (¬ (q < c.b ∧ c.b < q + e)) ∧ (¬ (q < c.t ∧ c.t < q + e)) :=
    (Filter.eventually_all_finset _).2
      (fun c _ => (evg p c.l).and ((evg p c.r).and ((evg q c.b).and (evg q c.t))))
  obtain ⟨e, he0, hg⟩ := (h0.and h1).exists
  have he : 0 < e := he0
  have key : ∀ c ∈ R ∪ S, corner (D p q) c = corner (H (p + e) (q + e)) c
      - corner (H p (q + e)) c - corner (H (p + e) q) c + corner (H p q) c := by
    intro c hc
    obtain ⟨g1, g2, g3, g4⟩ := hg c hc
    unfold corner
    rw [pt he g1 g3, pt he g1 g4, pt he g2 g3, pt he g2 g4]
    all_goals ring
  rw [Finset.sum_congr rfl (fun c hc => key c (Finset.mem_union_left S hc)),
    Finset.sum_congr rfl (fun c hc => key c (Finset.mem_union_right R hc))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h, h, h, h]

lemma general (R S : Finset Rect)
    (h : ∀ x y, ∑ c ∈ R, corner (H x y) c = ∑ c ∈ S, corner (H x y) c) (Ψ : ℝ → ℝ → ℝ) :
    ∑ c ∈ R, corner Ψ c = ∑ c ∈ S, corner Ψ c := by
  classical
  let K : Finset (ℝ × ℝ) :=
    (R ∪ S).biUnion (fun c => {(c.l, c.b), (c.l, c.t), (c.r, c.b), (c.r, c.t)})
  have rep : ∀ u v, (u, v) ∈ K → Ψ u v = ∑ w ∈ K, Ψ w.1 w.2 * D w.1 w.2 u v := by
    intro u v huv
    rw [Finset.sum_eq_single (u, v)]
    · simp [D]
    · intro w _ hw
      have hz : D w.1 w.2 u v = 0 := by
        unfold D
        by_cases h1 : u = w.1
        · have h2 : ¬ (v = w.2) := fun h2 => hw (Prod.ext h1.symm h2.symm)
          rw [if_neg h2]
          all_goals ring
        · rw [if_neg h1]
          all_goals ring
      rw [hz, mul_zero]
    · intro h'
      exact absurd huv h'
  have cK : ∀ c ∈ R ∪ S, corner Ψ c = ∑ w ∈ K, Ψ w.1 w.2 * corner (D w.1 w.2) c := by
    intro c hc
    have m : ∀ z ∈ ({(c.l, c.b), (c.l, c.t), (c.r, c.b), (c.r, c.t)} : Finset (ℝ × ℝ)),
        z ∈ K := fun z hz => Finset.mem_biUnion.2 ⟨c, hc, hz⟩
    unfold corner
    rw [rep c.l c.b (m (c.l, c.b) (by simp)), rep c.l c.t (m (c.l, c.t) (by simp)),
      rep c.r c.b (m (c.r, c.b) (by simp)), rep c.r c.t (m (c.r, c.t) (by simp))]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => by ring)
  calc ∑ c ∈ R, corner Ψ c
      = ∑ c ∈ R, ∑ w ∈ K, Ψ w.1 w.2 * corner (D w.1 w.2) c :=
        Finset.sum_congr rfl (fun c hc => cK c (Finset.mem_union_left S hc))
    _ = ∑ w ∈ K, Ψ w.1 w.2 * ∑ c ∈ R, corner (D w.1 w.2) c := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = ∑ w ∈ K, Ψ w.1 w.2 * ∑ c ∈ S, corner (D w.1 w.2) c := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [point R S h w.1 w.2]
    _ = ∑ c ∈ S, ∑ w ∈ K, Ψ w.1 w.2 * corner (D w.1 w.2) c := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = ∑ c ∈ S, corner Ψ c :=
        (Finset.sum_congr rfl (fun c hc => cK c (Finset.mem_union_right R hc))).symm

lemma bil (a b : ℝ →ₗ[ℚ] ℝ) (c : Rect) :
    a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b)
      = corner (fun u v => a u * b v - b u * a v) c := by
  simp only [corner, map_sub]
  all_goals ring

end OMA.mo_275129_proof

theorem OMA.solution : type_of% @OMA.S_mo_275129.main := by
  intro R S hcov hsq a b
  have h : ∀ x y, ∑ c ∈ R, OMA.mo_275129_proof.corner (OMA.mo_275129_proof.H x y) c
      = ∑ c ∈ S, OMA.mo_275129_proof.corner (OMA.mo_275129_proof.H x y) c := by
    intro x y
    rw [← OMA.mo_275129_proof.cover_eq, ← OMA.mo_275129_proof.cover_eq, hcov x y]
  rw [Finset.sum_congr rfl (fun c _ => OMA.mo_275129_proof.bil a b c),
    OMA.mo_275129_proof.general R S h]
  apply Finset.sum_eq_zero
  intro c hc
  rw [← OMA.mo_275129_proof.bil a b c, hsq c hc]
  ring
