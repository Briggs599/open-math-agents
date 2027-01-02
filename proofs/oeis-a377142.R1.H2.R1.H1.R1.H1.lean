import OMAReductions.R_oeis_a377142_R1_H2_R1_H1_R1
import Mathlib

/-!
Step H1 of reduction oeis-a377142.R1.H2.R1.H1.R1: split Icc 3 (2^n) into the dyadic blocks
Ioc (2^i) (2^(i+1)), i < n, by induction on n.
-/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a377142_R1_H2_R1_H1_R1.H1 := by
  intro P _ n
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    simp only [Finset.mem_Icc, pow_zero] at hx
    exact (by omega : False).elim
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    have hsplit : (Icc 3 (2 ^ (n + 1))).filter P =
        (Icc 3 (2 ^ n)).filter P ∪ (Ioc (2 ^ n) (2 ^ (n + 1))).filter (fun p => 3 ≤ p ∧ P p) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h3, hp⟩, hP⟩
        by_cases hle : p ≤ 2 ^ n
        · exact Or.inl ⟨⟨h3, hle⟩, hP⟩
        · exact Or.inr ⟨⟨by omega, hp⟩, h3, hP⟩
      · rintro (⟨⟨h3, hp⟩, hP⟩ | ⟨⟨_, hp⟩, h3, hP⟩)
        · exact ⟨⟨h3, by omega⟩, hP⟩
        · exact ⟨⟨h3, hp⟩, hP⟩
    have hdisj : Disjoint ((Icc 3 (2 ^ n)).filter P)
        ((Ioc (2 ^ n) (2 ^ (n + 1))).filter (fun p => 3 ≤ p ∧ P p)) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp hq
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
