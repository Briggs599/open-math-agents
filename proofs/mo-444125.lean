import OMAStatements.S_mo_444125
import Mathlib

/-! Own proof of mo-444125 (lane D188).
(1) For each `k` the function `r ↦ dist (π k) (P (γ k (ℓ + r)))` is 1-Lipschitz; the family is
bounded above (continuous on a compact space), so its supremum is 1-Lipschitz.
(2) Continuity induction: the supremum `L` of the lengths `l` with `Q` on `[0, l]` is finite if
`Q` fails somewhere; closedness gives `Q` on `[0, L]`, and the extension step contradicts
maximality. -/

namespace OMA.S_mo_444125.Proof

theorem part1 {M K : Type} [MetricSpace M] [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (P : M → M) (π : K → M) (γ : K → ℝ → M) (ℓ : ℝ) (hP : LipschitzWith 1 P)
    (hπ : Continuous π) (hγc : ∀ t : ℝ, Continuous (fun k : K => γ k t))
    (hγ : ∀ k : K, LipschitzWith 1 (γ k)) :
    LipschitzWith 1
      (fun r : ℝ => sSup (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + r)))))) := by
  have hbdd : ∀ r : ℝ, BddAbove (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + r))))) := by
    intro r
    have hc : Continuous (fun k : K => dist (π k) (P (γ k (ℓ + r)))) :=
      hπ.dist (hP.continuous.comp (hγc (ℓ + r)))
    exact (isCompact_range hc).bddAbove
  have hPd : ∀ a b : M, dist (P a) (P b) ≤ dist a b := by
    intro a b
    have h := lipschitzWith_iff_dist_le_mul.mp hP a b
    simpa using h
  have hγd : ∀ (k : K) (a b : ℝ), dist (γ k a) (γ k b) ≤ dist a b := by
    intro k a b
    have h := lipschitzWith_iff_dist_le_mul.mp (hγ k) a b
    simpa using h
  apply LipschitzWith.of_le_add
  intro x y
  apply csSup_le (Set.range_nonempty _)
  rintro v ⟨k, rfl⟩
  have h1 : dist (π k) (P (γ k (ℓ + x))) ≤
      dist (π k) (P (γ k (ℓ + y))) + dist (P (γ k (ℓ + y))) (P (γ k (ℓ + x))) :=
    dist_triangle _ _ _
  have h4 : dist (ℓ + y) (ℓ + x) = dist x y := by
    have e : ℓ + y - (ℓ + x) = -(x - y) := by ring
    rw [Real.dist_eq, Real.dist_eq, e, abs_neg]
  have h2 : dist (P (γ k (ℓ + y))) (P (γ k (ℓ + x))) ≤ dist x y := by
    have a1 := hPd (γ k (ℓ + y)) (γ k (ℓ + x))
    have a2 := hγd k (ℓ + y) (ℓ + x)
    rw [h4] at a2
    linarith
  have h3 : dist (π k) (P (γ k (ℓ + y))) ≤
      sSup (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + y))))) :=
    le_csSup (hbdd y) ⟨k, rfl⟩
  linarith

/-- Lengths `l ≥ 0` such that `Q` holds on `[0, l]`. -/
def goodSet (Q : ℝ → Prop) : Set ℝ := {l | 0 ≤ l ∧ ∀ t : ℝ, 0 ≤ t → t ≤ l → Q t}

theorem mem_goodSet (Q : ℝ → Prop) (l : ℝ) :
    l ∈ goodSet Q ↔ 0 ≤ l ∧ ∀ t : ℝ, 0 ≤ t → t ≤ l → Q t := Iff.rfl

theorem part2 (Q : ℝ → Prop) (h0 : Q 0) (hcl : IsClosed {t : ℝ | 0 ≤ t ∧ Q t})
    (hext : ∀ l : ℝ, 0 ≤ l → (∀ t : ℝ, 0 ≤ t → t ≤ l → Q t) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ l + ε → Q t) :
    ∀ t : ℝ, 0 ≤ t → Q t := by
  by_contra hne
  push_neg at hne
  obtain ⟨t0, ht0, hQ0⟩ := hne
  have h0S : (0 : ℝ) ∈ goodSet Q := by
    rw [mem_goodSet]
    refine ⟨le_rfl, fun t ht1 ht2 => ?_⟩
    have e : t = 0 := le_antisymm ht2 ht1
    rw [e]
    exact h0
  have hbdd : BddAbove (goodSet Q) := by
    refine ⟨t0, fun l hl => ?_⟩
    rw [mem_goodSet] at hl
    by_contra hlt
    push_neg at hlt
    exact hQ0 (hl.2 t0 ht0 hlt.le)
  have hL0 : 0 ≤ sSup (goodSet Q) := le_csSup hbdd h0S
  have hbelow : ∀ t : ℝ, 0 ≤ t → t < sSup (goodSet Q) → Q t := by
    intro t ht htL
    obtain ⟨l, hl, htl⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ htL
    rw [mem_goodSet] at hl
    exact hl.2 t ht htl.le
  have hQL : Q (sSup (goodSet Q)) := by
    rcases eq_or_lt_of_le hL0 with h | h
    · rw [← h]
      exact h0
    · have hsub : Set.Ico 0 (sSup (goodSet Q)) ⊆ {t : ℝ | 0 ≤ t ∧ Q t} :=
        fun t ht => ⟨ht.1, hbelow t ht.1 ht.2⟩
      have hcl' := hcl.closure_subset_iff.mpr hsub
      rw [closure_Ico h.ne] at hcl'
      exact (hcl' ⟨hL0, le_rfl⟩).2
  have hLS : ∀ t : ℝ, 0 ≤ t → t ≤ sSup (goodSet Q) → Q t := by
    intro t ht htL
    rcases eq_or_lt_of_le htL with h | h
    · rw [h]
      exact hQL
    · exact hbelow t ht h
  obtain ⟨ε, hε, hQε⟩ := hext _ hL0 hLS
  have hmem : sSup (goodSet Q) + ε ∈ goodSet Q := by
    rw [mem_goodSet]
    exact ⟨by linarith, hQε⟩
  have := le_csSup hbdd hmem
  linarith

end OMA.S_mo_444125.Proof

open OMA.S_mo_444125.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_444125.main :=
  ⟨fun P π γ ℓ hP hπ hγc hγ => part1 P π γ ℓ hP hπ hγc hγ, part2⟩
