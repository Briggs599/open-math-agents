import OMAStatements.S_mo_467570

open CategoryTheory
open OMA.S_mo_467570

theorem OMA.solution : type_of% @OMA.S_mo_467570.main := by
  intro A B _ _ i G _ q hq x y p₀ hgeom hex _ sx sy hx hy mx my
  have hid : ∀ {a : B}, q (𝟙 a) = 1 := by
    intro a
    have h := hq (𝟙 a) (𝟙 a)
    rw [Category.comp_id] at h
    exact mul_eq_left.mp h.symm
  have hinv : ∀ {a b : B} (f : a ⟶ b), q (inv f) = (q f)⁻¹ := by
    intro a b f
    have h := hq f (inv f)
    rw [IsIso.hom_inv_id, hid] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have key : ∀ t : i.obj x ⟶ i.obj y, q t = 1 → ∃ p : x ⟶ y, i.map p = t := by
    intro t ht
    obtain ⟨s, hs⟩ := hex (t ≫ inv (i.map p₀)) (by rw [hq, hinv, hgeom, ht]; simp)
    refine ⟨s ≫ p₀, ?_⟩
    rw [i.map_comp, hs]
    simp
  refine ⟨fun t => ⟨fun ⟨p, hp⟩ => hp ▸ hgeom p, key t⟩, ?_⟩
  have hq1 : ∀ (g : G) (p : x ⟶ y), q (inv (sx g) ≫ i.map p ≫ sy g) = 1 := by
    intro g p
    rw [hq, hq, hinv, hx, hy, hgeom]
    simp
  choose act hact using fun g p => key _ (hq1 g p)
  have sx1 : sx 1 = 𝟙 _ := by
    have h := mx 1 1
    rw [mul_one] at h
    rw [← cancel_epi (sx 1), Category.comp_id]
    exact h.symm
  have sy1 : sy 1 = 𝟙 _ := by
    have h := my 1 1
    rw [mul_one] at h
    rw [← cancel_epi (sy 1), Category.comp_id]
    exact h.symm
  refine ⟨act, ?_, ?_, hact⟩
  · intro p
    apply i.map_injective
    rw [hact, sx1, sy1]
    simp
  · intro g h p
    apply i.map_injective
    rw [hact, hact, hact, mx, my]
    simp
