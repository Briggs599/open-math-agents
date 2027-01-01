import OMAStatements.S_mo_451314_c2
import Mathlib

/-!
Forward: for a countably directed `A`, pick a countable `C ⊆ A` with `sSup C = sSup A`; an upper
bound `a ∈ A` of `C` then satisfies `sSup A ≤ a`, so `a` is the greatest element (dually for `sInf`).
Backward: apply the greatest-element property to `A = {sSup C | C ⊆ S countable}`, which is closed
under countable unions; its greatest element `sSup C₀` bounds every `s ∈ S` (take `C = {s}`), so
`sSup C₀ = sSup S`. The `sInf` half is the same with least elements.
-/

namespace MH1A

open Set

theorem fwd (L : Type) [CompleteLattice L]
    (h : ∀ S : Set L,
        (∃ C ⊆ S, C.Countable ∧ sSup C = sSup S) ∧
        (∃ D ⊆ S, D.Countable ∧ sInf D = sInf S)) :
      (∀ A : Set L, (∀ B ⊆ A, B.Countable → ∃ a ∈ A, ∀ b ∈ B, b ≤ a) →
        ∃ a, IsGreatest A a) ∧
      (∀ A : Set L, (∀ B ⊆ A, B.Countable → ∃ a ∈ A, ∀ b ∈ B, a ≤ b) →
        ∃ a, IsLeast A a) := by
  refine ⟨?_, ?_⟩
  · intro A hA
    obtain ⟨C, hCA, hCc, hCe⟩ := (h A).1
    obtain ⟨a, haA, hab⟩ := hA C hCA hCc
    have hle : sSup A ≤ a := by
      rw [← hCe]
      exact sSup_le hab
    refine ⟨a, haA, ?_⟩
    rw [mem_upperBounds]
    intro x hx
    exact le_trans (le_sSup hx) hle
  · intro A hA
    obtain ⟨D, hDA, hDc, hDe⟩ := (h A).2
    obtain ⟨a, haA, hab⟩ := hA D hDA hDc
    have hle : a ≤ sInf A := by
      rw [← hDe]
      exact le_sInf hab
    refine ⟨a, haA, ?_⟩
    rw [mem_lowerBounds]
    intro x hx
    exact le_trans hle (sInf_le hx)

theorem bwdSup (L : Type) [CompleteLattice L]
    (hG : ∀ A : Set L, (∀ B ⊆ A, B.Countable → ∃ a ∈ A, ∀ b ∈ B, b ≤ a) →
        ∃ a, IsGreatest A a) (S : Set L) :
    ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
  obtain ⟨A, hAdef⟩ : ∃ A : Set L, A = {x | ∃ C ⊆ S, C.Countable ∧ sSup C = x} := ⟨_, rfl⟩
  have hA : ∀ B ⊆ A, B.Countable → ∃ a ∈ A, ∀ b ∈ B, b ≤ a := by
    intro B hBA hBc
    have hch : ∀ b ∈ B, ∃ C ⊆ S, C.Countable ∧ sSup C = b := by
      intro b hb
      have hbA : b ∈ A := hBA hb
      rw [hAdef, Set.mem_setOf_eq] at hbA
      exact hbA
    choose f hfS hfc hfe using hch
    refine ⟨sSup (⋃ b, ⋃ hb : b ∈ B, f b hb), ?_, ?_⟩
    · rw [hAdef, Set.mem_setOf_eq]
      refine ⟨⋃ b, ⋃ hb : b ∈ B, f b hb, ?_, ?_, rfl⟩
      · intro x hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨b, hb, hxb⟩ := hx
        exact hfS b hb hxb
      · exact hBc.biUnion (fun b hb => hfc b hb)
    · intro b hb
      rw [← hfe b hb]
      apply sSup_le_sSup
      intro x hx
      simp only [Set.mem_iUnion]
      exact ⟨b, hb, hx⟩
  obtain ⟨g, hgA, hgub⟩ := hG A hA
  have hgA' := hgA
  rw [hAdef, Set.mem_setOf_eq] at hgA'
  obtain ⟨C0, hC0S, hC0c, hC0e⟩ := hgA'
  refine ⟨C0, hC0S, hC0c, le_antisymm (sSup_le_sSup hC0S) ?_⟩
  rw [hC0e]
  apply sSup_le
  intro s hs
  have hsA : s ∈ A := by
    rw [hAdef, Set.mem_setOf_eq]
    exact ⟨{s}, Set.singleton_subset_iff.mpr hs, Set.countable_singleton s, sSup_singleton⟩
  exact (mem_upperBounds.mp hgub) s hsA

theorem bwdInf (L : Type) [CompleteLattice L]
    (hL : ∀ A : Set L, (∀ B ⊆ A, B.Countable → ∃ a ∈ A, ∀ b ∈ B, a ≤ b) →
        ∃ a, IsLeast A a) (S : Set L) :
    ∃ D ⊆ S, D.Countable ∧ sInf D = sInf S := by
  obtain ⟨A, hAdef⟩ : ∃ A : Set L, A = {x | ∃ D ⊆ S, D.Countable ∧ sInf D = x} := ⟨_, rfl⟩
  have hA : ∀ B ⊆ A, B.Countable → ∃ a ∈ A, ∀ b ∈ B, a ≤ b := by
    intro B hBA hBc
    have hch : ∀ b ∈ B, ∃ D ⊆ S, D.Countable ∧ sInf D = b := by
      intro b hb
      have hbA : b ∈ A := hBA hb
      rw [hAdef, Set.mem_setOf_eq] at hbA
      exact hbA
    choose f hfS hfc hfe using hch
    refine ⟨sInf (⋃ b, ⋃ hb : b ∈ B, f b hb), ?_, ?_⟩
    · rw [hAdef, Set.mem_setOf_eq]
      refine ⟨⋃ b, ⋃ hb : b ∈ B, f b hb, ?_, ?_, rfl⟩
      · intro x hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨b, hb, hxb⟩ := hx
        exact hfS b hb hxb
      · exact hBc.biUnion (fun b hb => hfc b hb)
    · intro b hb
      rw [← hfe b hb]
      apply sInf_le_sInf
      intro x hx
      simp only [Set.mem_iUnion]
      exact ⟨b, hb, hx⟩
  obtain ⟨g, hgA, hglb⟩ := hL A hA
  have hgA' := hgA
  rw [hAdef, Set.mem_setOf_eq] at hgA'
  obtain ⟨D0, hD0S, hD0c, hD0e⟩ := hgA'
  refine ⟨D0, hD0S, hD0c, le_antisymm ?_ (sInf_le_sInf hD0S)⟩
  rw [hD0e]
  apply le_sInf
  intro s hs
  have hsA : s ∈ A := by
    rw [hAdef, Set.mem_setOf_eq]
    exact ⟨{s}, Set.singleton_subset_iff.mpr hs, Set.countable_singleton s, sInf_singleton⟩
  exact (mem_lowerBounds.mp hglb) s hsA

theorem mainProof :
    ∀ (L : Type) [CompleteLattice L],
      (∀ S : Set L,
        (∃ C ⊆ S, C.Countable ∧ sSup C = sSup S) ∧
        (∃ D ⊆ S, D.Countable ∧ sInf D = sInf S)) ↔
      (∀ A : Set L, (∀ B ⊆ A, B.Countable → ∃ a ∈ A, ∀ b ∈ B, b ≤ a) →
        ∃ a, IsGreatest A a) ∧
      (∀ A : Set L, (∀ B ⊆ A, B.Countable → ∃ a ∈ A, ∀ b ∈ B, a ≤ b) →
        ∃ a, IsLeast A a) := by
  intro L _
  constructor
  · intro h
    exact fwd L h
  · rintro ⟨hG, hL⟩ S
    exact ⟨bwdSup L hG S, bwdInf L hL S⟩

end MH1A

theorem OMA.solution : type_of% @OMA.S_mo_451314_c2.main :=
  MH1A.mainProof
