import OMAStatements.S_mo_259009

namespace OMA.S_mo_259009.Y1Sol
open OMA.S_mo_259009
open scoped symmDiff

theorem key_bound (G : Type*) [Group G] [DecidableEq G] (A F : Finset G) (hF : F.Nonempty)
    (h : ∀ g ∈ A, (((F.image (g * ·)) ∆ F).card : ℝ) ≤ (1/2 : ℝ) * F.card) :
    A.card ≤ 2 * F.card := by
  classical
  -- I g = #{y ∈ F | g⁻¹ * y ∈ F}
  have hI : ∀ g ∈ A, F.card ≤ 2 * (F.filter (fun y => g⁻¹ * y ∈ F)).card := by
    intro g hg
    have hsub : F.filter (fun y => ¬ (g⁻¹ * y ∈ F)) ⊆ (F.image (g * ·)) ∆ F := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_symmDiff]
      right
      refine ⟨hy.1, ?_⟩
      intro hy2
      rw [Finset.mem_image] at hy2
      obtain ⟨x, hx, rfl⟩ := hy2
      apply hy.2
      simpa using hx
    have h1 := Finset.card_le_card hsub
    have h2 := h g hg
    have h3 : (F.filter (fun y => g⁻¹ * y ∈ F)).card + (F.filter (fun y => ¬ (g⁻¹ * y ∈ F))).card
        = F.card := by
      exact Finset.card_filter_add_card_filter_not _
    have h1' : (((F.filter (fun y => ¬ (g⁻¹ * y ∈ F))).card : ℕ) : ℝ)
        ≤ (((F.image (g * ·)) ∆ F).card : ℝ) := by exact_mod_cast h1
    have h3' : (((F.filter (fun y => g⁻¹ * y ∈ F)).card : ℕ) : ℝ)
        + (((F.filter (fun y => ¬ (g⁻¹ * y ∈ F))).card : ℕ) : ℝ) = (F.card : ℝ) := by
      exact_mod_cast h3
    have : (F.card : ℝ) ≤ 2 * ((F.filter (fun y => g⁻¹ * y ∈ F)).card : ℝ) := by linarith
    exact_mod_cast this
  have hsum : ∑ g ∈ A, (F.filter (fun y => g⁻¹ * y ∈ F)).card ≤ F.card * F.card := by
    have e : ∑ g ∈ A, (F.filter (fun y => g⁻¹ * y ∈ F)).card
        = ∑ y ∈ F, (A.filter (fun g => g⁻¹ * y ∈ F)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [e]
    have : ∀ y ∈ F, (A.filter (fun g => g⁻¹ * y ∈ F)).card ≤ F.card := by
      intro y _
      apply Finset.card_le_card_of_injOn (fun g => g⁻¹ * y)
      · intro g hg
        exact Finset.mem_coe.2 (Finset.mem_filter.1 hg).2
      · intro g _ g' _ hgg
        simpa using hgg
    calc ∑ y ∈ F, (A.filter (fun g => g⁻¹ * y ∈ F)).card ≤ ∑ _y ∈ F, F.card :=
          Finset.sum_le_sum this
      _ = F.card * F.card := by rw [Finset.sum_const, smul_eq_mul]
  have hA : A.card * F.card ≤ 2 * (F.card * F.card) := by
    calc A.card * F.card = ∑ _g ∈ A, F.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ g ∈ A, 2 * (F.filter (fun y => g⁻¹ * y ∈ F)).card := Finset.sum_le_sum hI
      _ = 2 * ∑ g ∈ A, (F.filter (fun y => g⁻¹ * y ∈ F)).card := by rw [Finset.mul_sum]
      _ ≤ 2 * (F.card * F.card) := Nat.mul_le_mul_left 2 hsum
  have hpos : 0 < F.card := Finset.card_pos.mpr hF
  have : A.card * F.card ≤ (2 * F.card) * F.card := by linarith
  exact Nat.le_of_mul_le_mul_right this hpos

theorem main' : ∀ (G : Type*) [Group G] [DecidableEq G] (f : ℝ → ℝ),
    (∀ ε > 0, 0 < f ε) → UniformBound G f → Finite G ∧ ∃ H : Subgroup G, H.FiniteIndex ∧ IsSolvable H := by
  intro G _ _ f _ hU
  unfold UniformBound at hU
  have hfin : Finite G := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq G (⌈2 * f (1/2)⌉₊ + 1)
    obtain ⟨F, hFne, hFc, hF⟩ := hU (1/2) (by norm_num) A
    have hk := key_bound G A F hFne hF
    have h1 : ((A.card : ℕ) : ℝ) ≤ 2 * (F.card : ℝ) := by exact_mod_cast hk
    have h2 : (2 * f (1/2) : ℝ) ≤ (⌈2 * f (1/2)⌉₊ : ℝ) := Nat.le_ceil _
    rw [hA] at h1
    push_cast at h1
    linarith
  refine ⟨hfin, ⊥, ?_, ?_⟩
  · first
    | infer_instance
    | exact Subgroup.finiteIndex_of_finite_quotient
  · first
    | exact (inferInstance : Group.IsSolvable (⊥ : Subgroup G))
    | exact (Group.isSolvable_of_subsingleton (⊥ : Subgroup G))
    | exact (isSolvable_of_subsingleton (⊥ : Subgroup G))

end OMA.S_mo_259009.Y1Sol

theorem OMA.solution : type_of% @OMA.S_mo_259009.main := OMA.S_mo_259009.Y1Sol.main'
