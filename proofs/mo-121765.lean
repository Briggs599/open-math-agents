import OMAStatements.S_mo_121765

namespace OMA.S_mo_121765

theorem two_K : (2 : K) = 0 := by
  have h : (algebraMap (ZMod 2) K) 2 = 2 := map_ofNat _ 2
  rw [← h, (by decide : (2 : ZMod 2) = 0), map_zero]

theorem not_sq (b : K) : b ^ 2 ≠ RatFunc.X := by
  intro h
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h
    exact RatFunc.X_ne_zero h.symm
  have hd := congrArg RatFunc.intDegree h
  rw [sq, RatFunc.intDegree_mul hb hb, RatFunc.intDegree_X] at hd
  omega

theorem delta_ne {F : Type} [Field F] (h2 : (2 : F) = 0) (t : F) (ht : t ≠ 0) :
    (E t).Δ ≠ 0 := by
  have e : (E t).Δ = -t - 216 * 2 * t ^ 2 := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [e, h2, mul_zero, zero_mul, sub_zero]
  exact neg_ne_zero.mpr ht

theorem nonsing {F : Type} [Field F] (t y : F) (hy : y ^ 2 = t) (hy0 : y ≠ 0) :
    (E t).Nonsingular 0 y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inl ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    show y ^ 2 + 1 * 0 * y + 0 * y - (0 ^ 3 + 0 * 0 ^ 2 + 0 * 0 + t) = 0
    rw [hy]
    ring
  · show (1 : F) * y - (3 * 0 ^ 2 + 2 * 0 * 0 + 0) ≠ 0
    have e : (1 : F) * y - (3 * 0 ^ 2 + 2 * 0 * 0 + 0) = y := by ring
    rw [e]
    exact hy0

theorem mainProof : type_of% @main := by
  intro t
  refine ⟨delta_ne two_K t RatFunc.X_ne_zero, ?_⟩
  intro L _ _ _ _ a
  have h2L : (2 : L) = 0 := by
    rw [← map_ofNat (algebraMap K L) 2, two_K, map_zero]
  have hat : a t ≠ 0 := (map_ne_zero a).mpr RatFunc.X_ne_zero
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (a t) (n := 2) two_pos
  have hy0 : y ≠ 0 := by
    intro h
    apply hat
    rw [← hy, h, zero_pow two_ne_zero]
  have hns : (E (a t)).Nonsingular 0 y := nonsing (a t) y hy hy0
  refine ⟨delta_ne h2L (a t) hat, y, hns, ?_⟩
  intro P
  have hneg : y = (E (a t)).negY 0 y := by
    show y = -y - 1 * 0 - 0
    rw [mul_zero, sub_zero, sub_zero]
    exact eq_neg_of_add_eq_zero_left (by rw [← two_mul, h2L, zero_mul])
  have hPP : P + P = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq hneg
  have hnegP : -P = P := neg_eq_of_add_eq_zero_left hPP
  refine ⟨hy, WeierstrassCurve.Affine.Point.some_ne_zero hns, hPP, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨⟨{Q | Q = 0 ∨ Q = P}, ?_⟩, ?_⟩, ?_⟩, fun Q => Iff.rfl⟩
    · intro u v hu hv
      have hu' : u = 0 ∨ u = P := hu
      have hv' : v = 0 ∨ v = P := hv
      show u + v = 0 ∨ u + v = P
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact Or.inl (_root_.add_zero _)
      · exact Or.inr (_root_.zero_add _)
      · exact Or.inr (_root_.add_zero _)
      · exact Or.inl hPP
    · show (0 : (E (a t)).Point) = 0 ∨ (0 : (E (a t)).Point) = P
      exact Or.inl rfl
    · intro u hu
      have hu' : u = 0 ∨ u = P := hu
      show -u = 0 ∨ -u = P
      rcases hu' with rfl | rfl
      · exact Or.inl _root_.neg_zero
      · exact Or.inr hnegP
  · intro σ
    have hc : σ (a t) = a t := σ.commutes t
    have hs : σ y ^ 2 = y ^ 2 := by
      rw [← map_pow, hy]
      exact hc
    have hsq : (σ y - y) ^ 2 = 0 := by
      have e : (σ y - y) ^ 2 = σ y ^ 2 + y ^ 2 - 2 * (σ y * y) := by ring
      rw [e, hs, h2L, zero_mul, sub_zero, ← two_mul, h2L, zero_mul]
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)
  · intro I hI
    obtain ⟨g, hIg⟩ : ∃ g, I = Ideal.span {g} :=
      ⟨Submodule.IsPrincipal.generator I, (Ideal.span_singleton_generator I).symm⟩
    rw [hIg, Ideal.map_span, Set.image_singleton] at hI
    have hm1 : Polynomial.X - Polynomial.C y ∈ Ideal.span {(Polynomial.mapRingHom a) g} := by
      rw [hI]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hm2 : (Polynomial.mapRingHom a) g ∈ Ideal.span {Polynomial.X - Polynomial.C y} := by
      rw [← hI]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [Ideal.mem_span_singleton, Polynomial.coe_mapRingHom] at hm1 hm2
    have hm0 : Polynomial.map a g ≠ 0 := by
      intro h
      rw [h, zero_dvd_iff] at hm1
      exact Polynomial.X_sub_C_ne_zero y hm1
    have hdeg : (Polynomial.map a g).natDegree ≤ 1 :=
      (Polynomial.natDegree_le_of_dvd hm1 (Polynomial.X_sub_C_ne_zero y)).trans
        (Polynomial.natDegree_X_sub_C y).le
    rw [Polynomial.natDegree_map] at hdeg
    obtain ⟨c1, c0, hg⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
    have hroot := Polynomial.dvd_iff_isRoot.mp hm2
    rw [hg] at hroot hm0
    rw [Polynomial.IsRoot.def] at hroot
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hroot
    by_cases hc1 : c1 = 0
    · rw [hc1, map_zero, zero_mul, zero_add] at hroot
      have hc0 : c0 = 0 := (map_eq_zero a).mp hroot
      apply hm0
      rw [hc1, hc0]
      simp
    · have ha1 : a c1 ≠ 0 := (map_ne_zero a).mpr hc1
      have hy' : a c1 * y = -(a c0) := eq_neg_of_add_eq_zero_left hroot
      have hb : c1 * (-c0 * c1⁻¹) = -c0 := by
        rw [show c1 * (-c0 * c1⁻¹) = -c0 * (c1 * c1⁻¹) by ring, mul_inv_cancel₀ hc1, mul_one]
      have e : a c1 * a (-c0 * c1⁻¹) = a c1 * y := by
        rw [← map_mul, hb, map_neg, ← hy']
      have hab : a (-c0 * c1⁻¹) = y := mul_left_cancel₀ ha1 e
      have ht : (-c0 * c1⁻¹) ^ 2 = t := by
        apply sub_eq_zero.mp
        apply (map_eq_zero a).mp
        rw [map_sub, map_pow, hab, hy, sub_self]
      exact not_sq _ ht

end OMA.S_mo_121765

theorem OMA.solution : type_of% @OMA.S_mo_121765.main := OMA.S_mo_121765.mainProof
