import OMAStatements.S_mo_428174

open scoped nonZeroDivisors NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_428174.main := by
  intro K _ _ m n v hv I b e d Z y
  let W : (Fin n × Fin d → ℤ) → Fin m → K := fun c => ∑ p, c p • ((b p.1 p.2 : K) • v p.1)
  have hcoe : ∀ i (g : Fin d → ℤ), ((∑ j, g j • b i j : ↥(I i : Submodule (𝓞 K) K)) : K) = ∑ j, g j • ((b i j : ↥(I i : Submodule (𝓞 K) K)) : K) := by
    intro i g
    first
    | simp [Submodule.coe_sum]
    | (push_cast [Submodule.coe_sum, Submodule.coe_smul]; rfl)
    | simp
    | (have := map_sum ((I i : Submodule (𝓞 K) K).subtype.toAddMonoidHom) (fun j => g j • b i j)
          Finset.univ
       simpa [map_zsmul] using this)
    | norm_cast
  have hW : ∀ c, W c = ∑ i, (∑ j, c (i, j) • ((b i j : ↥(I i : Submodule (𝓞 K) K)) : K)) • v i := by
    intro c
    show ∑ p, c p • ((b p.1 p.2 : K) • v p.1) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show c (i, j) • ((b i j : K) • v i) = (c (i, j) • (b i j : K)) • v i
    rw [smul_assoc]
  have hZ : ∀ (c : Fin n × Fin d → ℤ) (r : Fin m × Fin d),
      (Z.mulVec (fun p => (c p : ℚ))) r = e.repr (W c r.1) r.2 := by
    intro c r
    simp only [Z, W, Matrix.mulVec, dotProduct]
    rw [Finset.sum_apply, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    first
    | (rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]
       ring)
    | (simp only [Pi.smul_apply, smul_eq_mul, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]
       rw [show ((b p.1 p.2 : K) * v p.1 r.1 * (c p : K)) = c p • ((b p.1 p.2 : K) * v p.1 r.1) by
         rw [zsmul_eq_mul]; ring, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]
       ring)
  have hiff : ∀ c : Fin n × Fin d → ℤ, (∀ r : Fin m × Fin d,
      (Z.mulVec (fun p => (c p : ℚ))) r = e.repr (y r.1) r.2) ↔ W c = y := by
    intro c
    constructor
    · intro h
      funext i
      apply e.repr.injective
      ext j
      have := h (i, j)
      rw [hZ] at this
      exact this
    · intro h r
      rw [hZ, h]
  rw [existsUnique_congr hiff]
  have huniq : ∀ c c' : Fin n × Fin d → ℤ, W c = W c' → c = c' := by
    intro c c' hcc
    rw [hW, hW] at hcc
    have h0 : ∑ i, ((∑ j, c (i, j) • ((b i j : ↥(I i : Submodule (𝓞 K) K)) : K)) -
        (∑ j, c' (i, j) • ((b i j : ↥(I i : Submodule (𝓞 K) K)) : K))) • v i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hcc, sub_self]
    have h1 := Fintype.linearIndependent_iff.1 hv _ h0
    funext p
    have h2 : ((∑ j, (c (p.1, j) - c' (p.1, j)) • b p.1 j : ↥(I p.1 : Submodule (𝓞 K) K)) : K) = 0 := by
      rw [hcoe]
      have := h1 p.1
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact this
    have h3 : (∑ j, (c (p.1, j) - c' (p.1, j)) • b p.1 j : ↥(I p.1 : Submodule (𝓞 K) K)) = 0 := Subtype.ext h2
    have h4 := Fintype.linearIndependent_iff.1 (b p.1).linearIndependent _ h3 p.2
    exact sub_eq_zero.1 h4
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun p => (b p.1).repr (a p.1) p.2, ?_, fun c' hc' => ?_⟩
    · show W _ = y
      rw [hW, ← ha]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 1
      rw [← hcoe]
      exact congrArg Subtype.val ((b i).sum_repr (a i))
    · apply huniq
      rw [hc']
      show y = W _
      rw [hW, ← ha]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 1
      rw [← hcoe]
      exact (congrArg Subtype.val ((b i).sum_repr (a i))).symm
  · rintro ⟨c, hc, -⟩
    refine ⟨fun i => ⟨((∑ j, c (i, j) • b i j : ↥(I i : Submodule (𝓞 K) K)) : K),
      (∑ j, c (i, j) • b i j : ↥(I i : Submodule (𝓞 K) K)).2⟩, ?_⟩
    rw [← hc, hW]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show ((∑ j, c (i, j) • b i j : ↥(I i : Submodule (𝓞 K) K)) : K) • v i = _
    rw [hcoe]
