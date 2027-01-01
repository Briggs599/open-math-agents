import OMAStatements.S_mo_34741_c2
import Mathlib

/-!
Own proof (MEDHARD6).
* In `Set X` complements are involutive, so every predicate is stable.
* For the hyperdoctrine part, the key identity is `∀_f (aᶜ) = (∃_f a)ᶜ`, from the two Galois
  connections and `f ≫ cᶜ = (f ≫ c)ᶜ` together with `x ≤ yᶜ ↔ y ≤ xᶜ`.
* `U Γ a := aᶜ ∈ member i Γ`. Pullback: `f ≫ (b ≫ i) = f ≫ aᶜ = (f ≫ a)ᶜ`. Bottom/top: `⊥ᶜ = ⊤`,
  `⊤ᶜ = ⊥`. Meets: `aᶜ ⊔ bᶜ` is a member, so by stability so is `(aᶜ ⊔ bᶜ)ᶜᶜ = (a ⊓ b)ᶜᶜᶜ = (a ⊓ b)ᶜ`.
  Unions: `(∃_f a)ᶜ = ∀_f (aᶜ)` is a member by closure under `∀_f`.
-/

namespace OMA.S_mo_34741_c2.MH6C

open CategoryTheory

theorem part1 (X : Type) (S : Set X → Prop) : Stable (Set X) S := by
  intro a h
  first
  | (rw [compl_compl]; exact h)
  | (simp only [compl_compl]; exact h)
  | (simpa using h)
  | (convert h using 1; exact compl_compl a)

theorem key {C : Type 1} [Category.{0} C] {P : C} [∀ Γ : C, HeytingAlgebra (Γ ⟶ P)]
    (q : Quantifiers P) {Δ Γ : C} (f : Δ ⟶ Γ) (a : Δ ⟶ P) :
    q.inter f aᶜ = (q.union f a)ᶜ := by
  apply le_antisymm
  · have h1 : f ≫ q.inter f aᶜ ≤ aᶜ := ((q.rightAdj f) (q.inter f aᶜ) aᶜ).mpr le_rfl
    have h2 : a ≤ (f ≫ q.inter f aᶜ)ᶜ := le_compl_comm.mp h1
    have h3 : a ≤ f ≫ (q.inter f aᶜ)ᶜ := by
      rw [q.neg f (q.inter f aᶜ)]
      exact h2
    have h4 : q.union f a ≤ (q.inter f aᶜ)ᶜ := ((q.leftAdj f) a (q.inter f aᶜ)ᶜ).mpr h3
    exact le_compl_comm.mp h4
  · have h2 : q.union f a ≤ (q.union f a)ᶜᶜ := le_compl_comm.mp le_rfl
    have h3 : a ≤ f ≫ (q.union f a)ᶜᶜ := ((q.leftAdj f) a (q.union f a)ᶜᶜ).mp h2
    have h4 : a ≤ (f ≫ (q.union f a)ᶜ)ᶜ := by
      rw [← q.neg f (q.union f a)ᶜ]
      exact h3
    have h5 : f ≫ (q.union f a)ᶜ ≤ aᶜ := le_compl_comm.mp h4
    exact ((q.rightAdj f) (q.union f a)ᶜ aᶜ).mp h5

theorem meet_eq {H : Type} [HeytingAlgebra H] (a b : H) : (aᶜ ⊔ bᶜ)ᶜᶜ = (a ⊓ b)ᶜ := by
  rw [compl_sup, ← compl_compl_inf_distrib, compl_compl_compl]

theorem part2 (C : Type 1) [Category.{0} C] (P F : C) [∀ Γ : C, HeytingAlgebra (Γ ⟶ P)]
    (q : Quantifiers P) (i : F ⟶ P) (hC : ClosedFamily q i)
    (hS : ∀ Γ, Stable (Γ ⟶ P) (member i Γ)) :
    InternalTopology q (fun Γ a => member i Γ aᶜ) := by
  obtain ⟨hbot, htop, hsup, hinter⟩ := hC
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Δ Γ f a ha
    obtain ⟨b, hb⟩ := ha
    refine ⟨f ≫ b, ?_⟩
    rw [Category.assoc, hb, q.neg]
  · intro Γ
    show member i Γ (⊥ : Γ ⟶ P)ᶜ
    rw [compl_bot]
    exact htop Γ
  · intro Γ
    show member i Γ (⊤ : Γ ⟶ P)ᶜ
    rw [compl_top]
    exact hbot Γ
  · intro Γ a b ha hb
    show member i Γ (a ⊓ b)ᶜ
    have hm : member i Γ (aᶜ ⊔ bᶜ) := hsup Γ aᶜ bᶜ ha hb
    have hs : member i Γ (aᶜ ⊔ bᶜ)ᶜᶜ := hS Γ _ hm
    rw [meet_eq] at hs
    exact hs
  · intro Δ Γ f a ha
    show member i Γ (q.union f a)ᶜ
    rw [← key q f a]
    exact hinter f aᶜ ha

theorem mainProof : type_of% @OMA.S_mo_34741_c2.main := by
  refine ⟨part1, ?_⟩
  intro C _ P F _ q i _ hC hS
  exact part2 C P F q i hC hS

end OMA.S_mo_34741_c2.MH6C

theorem OMA.solution : type_of% @OMA.S_mo_34741_c2.main :=
  OMA.S_mo_34741_c2.MH6C.mainProof
