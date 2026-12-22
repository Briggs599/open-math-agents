import OMAStatements.S_arxiv_2105_11704

namespace OMA.S_arxiv_2105_11704

theorem d294_basis_mem_cone : hilbertBasis ⊆ conePoints := by
  intro v hv
  simp only [hilbertBasis, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [conePoints]

theorem d294_basis_c1 (v : ℤ × ℤ × ℤ) (hv : v ∈ hilbertBasis) : v.2.2 = 1 := by
  simp only [hilbertBasis, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem d294_cone_add {u w : ℤ × ℤ × ℤ} (hu : u ∈ conePoints) (hw : w ∈ conePoints) :
    u + w ∈ conePoints := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨a', b', c'⟩ := w
  change 0 ≤ a ∧ a ≤ 2 * b ∧ b ≤ 2 * c at hu
  change 0 ≤ a' ∧ a' ≤ 2 * b' ∧ b' ≤ 2 * c' at hw
  change 0 ≤ a + a' ∧ a + a' ≤ 2 * (b + b') ∧ b + b' ≤ 2 * (c + c')
  omega

def d294_coneSub : AddSubmonoid (ℤ × ℤ × ℤ) where
  carrier := conePoints
  add_mem' := fun hu hw => d294_cone_add hu hw
  zero_mem' := by
    change (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 2 * 0 ∧ (0 : ℤ) ≤ 2 * 0
    omega

theorem d294_mem_basis (a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ 2 * b) (h2 : b ≤ 2) :
    (a, b, (1 : ℤ)) ∈ hilbertBasis := by
  have hb0 : 0 ≤ b := by omega
  have ha4 : a ≤ 4 := by omega
  interval_cases b <;> interval_cases a <;> simp_all [hilbertBasis]

theorem d294_step (a b c : ℤ) (hv : 0 ≤ a ∧ a ≤ 2 * b ∧ b ≤ 2 * c) (hc : 1 ≤ c) :
    ∃ a1 b1 : ℤ, (a1, b1, (1 : ℤ)) ∈ hilbertBasis ∧
      (0 ≤ a - a1 ∧ a - a1 ≤ 2 * (b - b1) ∧ b - b1 ≤ 2 * (c - 1)) := by
  by_cases hb : b ≤ 2
  · exact ⟨a, b, d294_mem_basis a b (by omega) (by omega) hb, by omega⟩
  · by_cases ha : a ≤ 4
    · exact ⟨a, 2, d294_mem_basis a 2 (by omega) (by omega) (by norm_num), by omega⟩
    · exact ⟨4, 2, d294_mem_basis 4 2 (by norm_num) (by norm_num) (by norm_num), by omega⟩

theorem d294_cone_le : ∀ n : ℕ, ∀ a b c : ℤ, (0 ≤ a ∧ a ≤ 2 * b ∧ b ≤ 2 * c) → c ≤ n →
    ((a, b, c) : ℤ × ℤ × ℤ) ∈ AddSubmonoid.closure hilbertBasis
  | 0 => fun a b c hv hc => by
    have h : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact (AddSubmonoid.closure hilbertBasis).zero_mem
  | n + 1 => fun a b c hv hc => by
    by_cases hcn : c ≤ n
    · exact d294_cone_le n a b c hv hcn
    · obtain ⟨a1, b1, hg, hr⟩ := d294_step a b c hv (by omega)
      have e : ((a, b, c) : ℤ × ℤ × ℤ) = (a1, b1, 1) + (a - a1, b - b1, c - 1) := by
        simp only [Prod.mk_add_mk, Prod.mk.injEq]
        refine ⟨by ring, by ring, by ring⟩
      rw [e]
      exact add_mem (AddSubmonoid.subset_closure hg) (d294_cone_le n _ _ _ hr (by omega))

theorem d294_zero_of (x : ℤ × ℤ × ℤ) (hx : x ∈ conePoints) (h0 : x.2.2 = 0) : x = 0 := by
  obtain ⟨a, b, c⟩ := x
  change 0 ≤ a ∧ a ≤ 2 * b ∧ b ≤ 2 * c at hx
  change c = 0 at h0
  have h : a = 0 ∧ b = 0 := by omega
  obtain ⟨rfl, rfl⟩ := h
  subst h0
  rfl

theorem d294_irred (S : Set (ℤ × ℤ × ℤ)) (hS : S ⊆ conePoints) :
    ∀ x ∈ AddSubmonoid.closure S, x ∈ conePoints ∧ (x.2.2 = 1 → x ∈ S) := by
  intro x hx
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => exact ⟨hS hx, fun _ => hx⟩
  | zero =>
    refine ⟨d294_coneSub.zero_mem, fun h => ?_⟩
    simp at h
  | add x y _ _ ihx ihy =>
    refine ⟨d294_cone_add ihx.1 ihy.1, fun h1 => ?_⟩
    have hx1 := ihx.1
    have hy1 := ihy.1
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    change 0 ≤ a ∧ a ≤ 2 * b ∧ b ≤ 2 * c at hx1
    change 0 ≤ a' ∧ a' ≤ 2 * b' ∧ b' ≤ 2 * c' at hy1
    change c + c' = 1 at h1
    by_cases hc : c = 0
    · have hz : ((a, b, c) : ℤ × ℤ × ℤ) = 0 := d294_zero_of _ ihx.1 hc
      rw [hz, zero_add]
      exact ihy.2 (by change c' = 1; omega)
    · have hz : ((a', b', c') : ℤ × ℤ × ℤ) = 0 := d294_zero_of _ ihy.1 (by change c' = 0; omega)
      rw [hz, add_zero]
      exact ihx.2 (by change c = 1; omega)

theorem d294_main :
    (AddSubmonoid.closure hilbertBasis : Set (ℤ × ℤ × ℤ)) = conePoints ∧
    ∀ S : Set (ℤ × ℤ × ℤ), S ⊆ conePoints →
      (AddSubmonoid.closure S : Set (ℤ × ℤ × ℤ)) = conePoints → hilbertBasis ⊆ S := by
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · intro v hv
    have hle : AddSubmonoid.closure hilbertBasis ≤ d294_coneSub :=
      AddSubmonoid.closure_le.2 d294_basis_mem_cone
    exact hle hv
  · intro v hv
    obtain ⟨a, b, c⟩ := v
    change 0 ≤ a ∧ a ≤ 2 * b ∧ b ≤ 2 * c at hv
    exact d294_cone_le c.toNat a b c hv (Int.self_le_toNat c)
  · intro S hS hcl v hv
    have hmem : v ∈ (AddSubmonoid.closure S : Set (ℤ × ℤ × ℤ)) := by
      rw [hcl]
      exact d294_basis_mem_cone hv
    exact (d294_irred S hS v hmem).2 (d294_basis_c1 v hv)

end OMA.S_arxiv_2105_11704

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_11704.main := OMA.S_arxiv_2105_11704.d294_main
