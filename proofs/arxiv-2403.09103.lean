import OMAStatements.S_arxiv_2403_09103

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_09103.main := by
  intro k A _ _ _ _ _ grade _ trace s _hnd _hodd hss hgr htr hs hts
  have hom : ∀ (i j : ZMod 2) (x y : A), x ∈ grade i → y ∈ grade j →
      trace (x * y) = trace (s x * s y) := by
    intro i j x y hx hy
    have h1 := hs i j x y hx hy
    have h2 := htr j i (s y) (s x) (hgr j y hy) (hgr i x hx)
    have hsign : ((-1 : k) ^ (i.val * j.val)) * (-1) ^ (j.val * i.val) = 1 := by
      rw [mul_comm j.val i.val, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc trace (x * y) = trace (s (x * y)) := (hts _).symm
      _ = (-1 : k) ^ (i.val * j.val) * trace (s y * s x) := by rw [h1, map_smul, smul_eq_mul]
      _ = (-1 : k) ^ (i.val * j.val) * ((-1) ^ (j.val * i.val) * trace (s x * s y)) := by
        rw [h2]
      _ = trace (s x * s y) := by rw [← mul_assoc, hsign, one_mul]
  have part1 : ∀ x y, trace (x * y) = trace (s x * s y) := by
    intro x y
    induction x using DirectSum.Decomposition.inductionOn grade with
    | zero => simp
    | homogeneous mx =>
      induction y using DirectSum.Decomposition.inductionOn grade with
      | zero => simp
      | homogeneous my => exact hom _ _ _ _ mx.2 my.2
      | add a b ha hb => simp only [mul_add, map_add, ha, hb]
    | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  have part2 : ∀ x y, trace (s x * y) = trace (x * s y) := by
    intro x y
    rw [part1 (s x) y, hss]
  refine ⟨part1, part2, fun ι b d hbd => ?_⟩
  unfold OMA.S_arxiv_2403_09103.IsLeftDual at hbd ⊢
  intro i j
  rw [Module.Basis.map_apply, Module.Basis.map_apply, ← part1]
  exact hbd i j
