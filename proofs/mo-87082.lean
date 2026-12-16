import OMAStatements.S_mo_87082
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87082.main := by
  intro U X _ _ _ _ π _ hπ F hF
  unfold OMA.S_mo_87082.NormalFamily at hF ⊢
  obtain ⟨hF1, hF2⟩ := hF
  refine And.intro ?_ ?_
  · rintro _ ⟨f, hf, rfl⟩
    exact hπ.comp (hF1 f hf)
  · intro u hu
    have hu' : ∀ n, ∃ g, g ∈ F ∧ π ∘ g = u n := fun n => hu n
    choose v hvF hv using hu'
    obtain ⟨s, f, hs, hfd, hconv⟩ := hF2 v hvF
    refine ⟨s, π ∘ f, hs, hπ.comp hfd, ?_⟩
    intro K hK
    have hfc : Continuous f := hfd.continuous
    have hπc : Continuous π := hπ.continuous
    haveI : LocallyCompactSpace OMA.S_mo_87082.unitDisk :=
      OMA.S_mo_87082.unitDisk.isOpen.locallyCompactSpace
    have hfK : IsCompact (f '' K) := hK.image hfc
    obtain ⟨L, hL, hKL⟩ := exists_compact_superset hfK
    obtain ⟨δ, hδ, hδL⟩ := hfK.exists_thickening_subset_open isOpen_interior hKL
    have hlim := hconv K hK
    have hev : ∀ᶠ n in Filter.atTop, ∀ x ∈ K, (v ∘ s) n x ∈ L := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with n hn x hx
      apply interior_subset
      apply hδL
      rw [Metric.mem_thickening_iff]
      exact ⟨f x, Set.mem_image_of_mem f hx, by rw [dist_comm]; exact hn x hx⟩
    have hfL : ∀ x ∈ K, f x ∈ L := fun x hx => interior_subset (hKL (Set.mem_image_of_mem f hx))
    have huc : UniformContinuousOn π L := hL.uniformContinuousOn_of_continuous hπc.continuousOn
    have key := huc.comp_tendstoUniformlyOn_eventually hev hfL hlim
    have heq : u ∘ s = fun n x => π ((v ∘ s) n x) := by
      funext n x
      exact (congrFun (hv (s n)) x).symm
    rw [heq]
    exact key
