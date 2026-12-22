import OMAStatements.S_mo_416850
import Mathlib

namespace D261M416850

def cctop : TopologicalSpace (Option ℝ) where
  IsOpen U := none ∈ U → (Uᶜ).Countable
  isOpen_univ := fun _ => by rw [Set.compl_univ]; exact Set.countable_empty
  isOpen_inter := fun U V hU hV h => by
    rw [Set.compl_inter]; exact (hU h.1).union (hV h.2)
  isOpen_sUnion := fun S hS h => by
    obtain ⟨U, hUS, hU⟩ := Set.mem_sUnion.mp h
    exact (hS U hUS hU).mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS))

theorem isOpen_iff (U : Set (Option ℝ)) :
    @IsOpen (Option ℝ) cctop U ↔ (none ∈ U → (Uᶜ).Countable) := Iff.rfl

theorem t2 : @T2Space (Option ℝ) cctop := by
  letI : TopologicalSpace (Option ℝ) := cctop
  refine ⟨fun x y hxy => ?_⟩
  have hsing : ∀ a : ℝ, IsOpen ({some a} : Set (Option ℝ)) := by
    intro a
    rw [isOpen_iff]
    intro h
    exact absurd (Set.mem_singleton_iff.mp h) (by intro h'; cases h')
  have hcsing : ∀ a : ℝ, IsOpen (({some a} : Set (Option ℝ))ᶜ) := by
    intro a
    rw [isOpen_iff]
    intro _
    rw [compl_compl]
    exact Set.countable_singleton _
  cases x with
  | none =>
    cases y with
    | none => exact absurd rfl hxy
    | some b =>
      refine ⟨({some b} : Set (Option ℝ))ᶜ, {some b}, hcsing b, hsing b, ?_, rfl, disjoint_compl_left⟩
      intro h
      cases Set.mem_singleton_iff.mp h
  | some a =>
    cases y with
    | none =>
      refine ⟨{some a}, ({some a} : Set (Option ℝ))ᶜ, hsing a, hcsing a, rfl, ?_, disjoint_compl_right⟩
      intro h
      cases Set.mem_singleton_iff.mp h
    | some b =>
      refine ⟨{some a}, {some b}, hsing a, hsing b, rfl, rfl, ?_⟩
      exact Set.disjoint_singleton.mpr hxy

theorem not_tight : ¬ @OMA.S_mo_416850.CountablyTight (Option ℝ) cctop := by
  letI : TopologicalSpace (Option ℝ) := cctop
  intro hct
  have hcl : (none : Option ℝ) ∈ closure (Set.range some) := by
    rw [mem_closure_iff]
    intro o ho hno
    rw [isOpen_iff] at ho
    by_contra hne
    have hsub : (Set.univ : Set ℝ) ⊆ some ⁻¹' oᶜ := by
      intro r _ hr
      exact hne ⟨some r, hr, r, rfl⟩
    exact Cardinal.not_countable_real (((ho hno).preimage (Option.some_injective ℝ)).mono hsub)
  obtain ⟨B, hBA, hBc, hB⟩ := hct _ none hcl
  have hnB : (none : Option ℝ) ∉ B := by
    intro h
    obtain ⟨r, hr⟩ := hBA h
    cases hr
  have hBo : IsOpen Bᶜ := by
    rw [isOpen_iff]
    intro _
    rw [compl_compl]
    exact hBc
  rw [mem_closure_iff] at hB
  obtain ⟨z, hz1, hz2⟩ := hB Bᶜ hBo hnB
  exact hz1 hz2

end D261M416850

theorem OMA.solution : type_of% @OMA.S_mo_416850.main := by
  by_cases hCH : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1
  · refine ⟨Unit, inferInstance, inferInstance, fun _ => ?_, fun h => absurd hCH h⟩
    intro A x _
    exact ⟨A, le_rfl, Set.to_countable A, by assumption⟩
  · exact ⟨Option ℝ, D261M416850.cctop, D261M416850.t2, fun h => absurd h hCH,
      fun _ => D261M416850.not_tight⟩
