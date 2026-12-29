import OMAStatements.S_mo_391668_c2
import Mathlib

namespace OMA.mo_391668_c2_disproof

open OMA.S_mo_391668_c2

/-! A counterexample for `n = 3` with six nonempty closed sets, all of them faces. The set of a
word depends only on its first two letters `a b`:
`01 ↦ whole triangle, 12 ↦ face{1,2}, 20 ↦ face{0}, 02 ↦ face{0,2}, 21 ↦ face{1,2}, 10 ↦ face{0,1}`.
Every face `s` lies in the set of one word in which `s` comes first (words `012, 120, 210, 021`).
The three cyclic shifts `ab, bc, ca` of either cyclic class give faces with no common vertex, so
their intersection would be a point of the simplex with all coordinates `0`. -/

/-- The face assigned to a word starting with `a b`. -/
def Tw (a b : Fin 3) : Finset (Fin 3) :=
  if a = 0 ∧ b = 1 then Finset.univ
  else if a = 1 ∧ b = 2 then {1, 2}
  else if a = 2 ∧ b = 0 then {0}
  else if a = 0 ∧ b = 2 then {0, 2}
  else if a = 2 ∧ b = 1 then {1, 2}
  else if a = 1 ∧ b = 0 then {0, 1}
  else Finset.univ

/-- The counterexample family. -/
def A (σ : Equiv.Perm (Fin 3)) : Set (stdSimplex ℝ (Fin 3)) :=
  face (Tw (σ 0) (σ 1))

theorem face_mono {s t : Finset (Fin 3)} (h : s ⊆ t) : face s ⊆ face t := by
  intro x hx
  simp only [face, Set.mem_setOf_eq] at hx ⊢
  intro j hj
  exact hx j (fun hjs => hj (h hjs))

theorem face_closed (t : Finset (Fin 3)) : IsClosed (face t) := by
  have e : face t = ⋂ j : Fin 3, ⋂ (_ : j ∉ t), {x : stdSimplex ℝ (Fin 3) | x.val j = 0} := by
    ext x
    simp only [face, Set.mem_setOf_eq, Set.mem_iInter]
  rw [e]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const

theorem key : ∀ s : Finset (Fin 3), s.Nonempty →
    ∃ σ ∈ ([1, finRotate 3, Equiv.swap 0 2, Equiv.swap 1 2] : List (Equiv.Perm (Fin 3))),
      (∀ i : Fin 3, (σ i ∈ s ↔ i.val < s.card)) ∧ s ⊆ Tw (σ 0) (σ 1) := by
  decide

theorem tri : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c → Tw a b ∩ Tw b c ∩ Tw c a = ∅ := by
  decide

theorem rot_vals : (finRotate 3 ^ 0) 0 = 0 ∧ (finRotate 3 ^ 0) 1 = 1 ∧
    (finRotate 3 ^ 1) 0 = 1 ∧ (finRotate 3 ^ 1) 1 = 2 ∧
    (finRotate 3 ^ 2) 0 = 2 ∧ (finRotate 3 ^ 2) 1 = 0 := by
  decide

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_391668_c2.main) := by
  intro h
  obtain ⟨r00, r01, r10, r11, r20, r21⟩ := rot_vals
  have hclosed : ∀ σ, IsClosed (A σ) := fun σ => face_closed _
  have hcover : ∀ s : Finset (Fin 3), s.Nonempty →
      face s ⊆ ⋃ σ ∈ {σ : Equiv.Perm (Fin 3) | AppearFirst s σ}, A σ := by
    intro s hs x hx
    obtain ⟨σ, -, hσ, hsub⟩ := key s hs
    refine Set.mem_iUnion₂.mpr ⟨σ, hσ, ?_⟩
    exact face_mono hsub hx
  obtain ⟨σ, x, hx⟩ := h 3 (by norm_num) A hclosed hcover
  have h0 := Set.mem_iInter.mp hx 0
  have h1 := Set.mem_iInter.mp hx 1
  have h2 := Set.mem_iInter.mp hx 2
  change x ∈ face (Tw ((σ * finRotate 3 ^ 0) 0) ((σ * finRotate 3 ^ 0) 1)) at h0
  change x ∈ face (Tw ((σ * finRotate 3 ^ 1) 0) ((σ * finRotate 3 ^ 1) 1)) at h1
  change x ∈ face (Tw ((σ * finRotate 3 ^ 2) 0) ((σ * finRotate 3 ^ 2) 1)) at h2
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, r00, r01] at h0
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, r10, r11] at h1
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, r20, r21] at h2
  simp only [face, Set.mem_setOf_eq] at h0 h1 h2
  have hab : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hbc : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hac : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hempty := tri (σ 0) (σ 1) (σ 2) hab hbc hac
  have hzero : ∀ j : Fin 3, x.val j = 0 := by
    intro j
    have hj : j ∉ Tw (σ 0) (σ 1) ∩ Tw (σ 1) (σ 2) ∩ Tw (σ 2) (σ 0) := by
      rw [hempty]
      simp
    simp only [Finset.mem_inter, not_and_or] at hj
    rcases hj with (hj | hj) | hj
    · exact h0 j hj
    · exact h1 j hj
    · exact h2 j hj
  have hsum : ∑ i, x.val i = 1 := x.2.2
  rw [Finset.sum_eq_zero (fun i _ => hzero i)] at hsum
  exact zero_ne_one hsum

end OMA.mo_391668_c2_disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391668_c2.main) :=
  OMA.mo_391668_c2_disproof.disproof_aux
