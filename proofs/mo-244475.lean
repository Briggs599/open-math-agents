import OMAStatements.S_mo_244475

namespace P244475

open OMA.S_mo_244475

theorem B_apply (v w : LieCoordinates) : lieForm v w =
    2 * (v.2.1 * w.2.1 + v.2.2.1 * w.2.2.1 - v.2.2.2.1 * w.2.2.2.1)
      - v.1 * w.2.2.2.2 - v.2.2.2.2 * w.1 := by
  first | rfl | simp [lieForm]

theorem hB (c d : Cycle) : lieForm (lift c) (lift d) =
    -((c.1 - d.1) ^ 2 + (c.2.1 - d.2.1) ^ 2 - (c.2.2 - d.2.2) ^ 2) := by
  rw [B_apply]
  simp only [lift]
  ring

theorem contact_iff (c d : Cycle) : contact c d ↔ lieForm (lift c) (lift d) = 0 := by
  rw [hB, contact]
  constructor
  · intro h; linarith
  · intro h; linarith

theorem orth_iff (S : Submodule ℝ LieCoordinates) (v : LieCoordinates) :
    v ∈ lieForm.orthogonal S ↔ ∀ n ∈ S, lieForm n v = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]

theorem main' : type_of% @OMA.S_mo_244475.main := by
  intro c
  constructor
  · intro hli
    have hW : Module.finrank ℝ (Submodule.span ℝ (Set.range (lift ∘ c))) = 3 := by
      rw [finrank_span_eq_card hli]; simp
    have hV : Module.finrank ℝ LieCoordinates = 5 := by simp [LieCoordinates]
    have hrefl : lieForm.IsRefl := fun x y h => by
      rw [B_apply] at h ⊢
      linear_combination h
    have hbot : lieForm.orthogonal ⊤ = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [orth_iff] at hx
      obtain ⟨a, b, r, s, t⟩ := x
      have e1 := hx (1, 0, 0, 0, 0) Submodule.mem_top
      have e2 := hx (0, 1, 0, 0, 0) Submodule.mem_top
      have e3 := hx (0, 0, 1, 0, 0) Submodule.mem_top
      have e4 := hx (0, 0, 0, 1, 0) Submodule.mem_top
      have e5 := hx (0, 0, 0, 0, 1) Submodule.mem_top
      rw [B_apply] at e1 e2 e3 e4 e5
      dsimp only at e1 e2 e3 e4 e5
      have ht : t = 0 := by linarith
      have hb : b = 0 := by linarith
      have hr : r = 0 := by linarith
      have hs : s = 0 := by linarith
      have ha : a = 0 := by linarith
      subst ht hb hr hs ha
      exact Submodule.zero_mem _
    have key := LinearMap.BilinForm.finrank_add_finrank_orthogonal hrefl
      (Submodule.span ℝ (Set.range (lift ∘ c)))
    rw [hbot, inf_bot_eq, finrank_bot, hW, hV] at key
    unfold polarSpace
    omega
  · ext v
    constructor
    · rintro ⟨d, hd, rfl⟩
      refine ⟨rfl, by rw [hB]; ring, ?_⟩
      rw [polarSpace, orth_iff]
      intro n hn
      induction hn using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact (contact_iff _ _).mp (hd i)
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
    · rintro ⟨h1, h2, h3⟩
      rw [polarSpace, orth_iff] at h3
      obtain ⟨a, b, r, s, t⟩ := v
      dsimp only at h1
      subst h1
      have ht : t = b ^ 2 + r ^ 2 - s ^ 2 := by
        rw [B_apply] at h2
        dsimp only at h2
        linear_combination (-1 / 2 : ℝ) * h2
      have hv : lift (b, r, s) = (1, b, r, s, t) := by
        simp only [lift, ht]
      refine ⟨(b, r, s), fun i => ?_, hv⟩
      rw [contact_iff, hv]
      exact h3 (lift (c i)) (Submodule.subset_span ⟨i, rfl⟩)

end P244475

theorem OMA.solution : type_of% @OMA.S_mo_244475.main := P244475.main'
