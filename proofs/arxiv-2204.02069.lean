import OMAStatements.S_arxiv_2204_02069

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_02069.main := by
  intro G S X _ _ φ _ a ha
  have hpow : ∀ m : ℤ, (a ^ m).right = a.right ^ m := fun m => by
    simpa only [SemidirectProduct.rightHom_eq_right] using map_zpow SemidirectProduct.rightHom a m
  have hinl : ∀ ν : G, φ a.right ν = ν → Commute (SemidirectProduct.inl ν : G ⋊[φ] S) a := by
    intro ν hν
    show SemidirectProduct.inl ν * a = a * SemidirectProduct.inl ν
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply, hν, mul_comm]
    · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        one_mul, mul_one]
  have claim1 : ∀ b : G ⋊[φ] S, Commute b a ↔
      ∃ (ν : G) (m : ℤ), φ a.right ν = ν ∧ b = SemidirectProduct.inl ν * a ^ m := by
    intro b
    constructor
    · intro hb
      have hr : Commute b.right a.right := by
        have h0 := congrArg SemidirectProduct.right (show b * a = a * b from hb)
        rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right] at h0
        exact h0
      obtain ⟨m, hm⟩ := ha _ hr
      have hcr : (b * (a ^ m)⁻¹).right = 1 := by
        rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hpow, hm, mul_inv_cancel]
      have hc : b * (a ^ m)⁻¹ = SemidirectProduct.inl (b * (a ^ m)⁻¹).left :=
        SemidirectProduct.ext (by rw [SemidirectProduct.left_inl])
          (by rw [SemidirectProduct.right_inl, hcr])
      have hcomm : Commute (b * (a ^ m)⁻¹) a := hb.mul_left ((Commute.refl a).zpow_left m).inv_left
      refine ⟨(b * (a ^ m)⁻¹).left, m, ?_, ?_⟩
      · rw [hc] at hcomm
        have h1 := congrArg SemidirectProduct.left
          (show SemidirectProduct.inl (b * (a ^ m)⁻¹).left * a =
            a * SemidirectProduct.inl (b * (a ^ m)⁻¹).left from hcomm)
        rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, map_one, MulAut.one_apply] at h1
        exact mul_left_cancel (h1.symm.trans (mul_comm _ _))
      · rw [← hc, inv_mul_cancel_right]
    · rintro ⟨ν, m, hν, rfl⟩
      exact (hinl ν hν).mul_left ((Commute.refl a).zpow_left m)
  refine ⟨claim1, fun x y hx => ⟨?_, ?_⟩⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨ν, m, hν, rfl⟩ := (claim1 b).mp hb
    refine ⟨ν, hν, ?_⟩
    have hzx : a ^ m • x = x :=
      MulAction.mem_stabilizer_iff.mp (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.mpr hx) m)
    rw [mul_smul, hzx]
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨SemidirectProduct.inl ν, hinl ν hν, rfl⟩
