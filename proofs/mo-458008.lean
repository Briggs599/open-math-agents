import OMAStatements.S_mo_458008

open MvPolynomial OMA.S_mo_458008 in
theorem OMA.solution : type_of% @OMA.S_mo_458008.main := by
  have hw : algebraMap B A z = 1 + a * b := by
    show algebraMap B A (1 + X false * X true) = _
    rw [map_add, map_one, map_mul]
    rfl
  have huniq : ∀ (T : Type) [CommRing T] [Algebra ℂ T] (q1 q2 : A →ₐ[ℂ] T),
      q1 a = q2 a → q1 b = q2 b → q1 = q2 := by
    intro T _ _ q1 q2 h1 h2
    apply IsLocalization.algHom_ext (Submonoid.powers z)
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · exact h1
    · exact h2
  have part1 : ∀ (T : Type) [CommRing T] [Algebra ℂ T] (x y : T),
      (fibre x y ↔ ∃! p : A →ₐ[ℂ] T, p a = x ∧ p b = y) ∧
      (∀ g : Tˣ, (g : T) * x * (↑g⁻¹ : T) = x ∧ (g : T) * y * (↑g⁻¹ : T) = y) := by
    intro T _ _ x y
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨h1, -, -⟩
      let φ : B →ₐ[ℂ] T := MvPolynomial.aeval (fun i : Bool => if i then y else x)
      have hφz : φ z = 1 + x * y := by
        show φ (1 + X false * X true) = _
        simp [φ]
      have hz : IsUnit (φ z) := by rw [hφz]; exact h1
      obtain ⟨p, hp⟩ : ∃ p : A →ₐ[ℂ] T, ∀ r : B, p (algebraMap B A r) = φ r :=
        ⟨IsLocalization.Away.liftAlgHom z hz, fun r => IsLocalization.Away.lift_eq z hz r⟩
      have hpa : p a = x := by
        show p (algebraMap B A (X false)) = x
        rw [hp]
        simp [φ]
      have hpb : p b = y := by
        show p (algebraMap B A (X true)) = y
        rw [hp]
        simp [φ]
      refine ⟨p, ⟨hpa, hpb⟩, ?_⟩
      rintro q ⟨hqa, hqb⟩
      exact huniq T q p (hqa.trans hpa.symm) (hqb.trans hpb.symm)
    · rintro ⟨p, ⟨hpa, hpb⟩, -⟩
      have hu : IsUnit (p (algebraMap B A z)) := (IsLocalization.Away.algebraMap_isUnit z).map p
      rw [hw, map_add, map_one, map_mul, hpa, hpb] at hu
      refine ⟨hu, ?_, ?_⟩
      · rw [mul_comm]; exact hu
      · rw [mul_comm]
    · intro g
      constructor
      · rw [mul_comm (g : T) x, mul_assoc, Units.mul_inv, mul_one]
      · rw [mul_comm (g : T) y, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨part1, ?_, ?_⟩
  · haveI : Algebra.Smooth ℂ B := {}
    haveI : Algebra.Smooth B A := Algebra.Smooth.of_isLocalization_Away z
    exact Algebra.Smooth.comp ℂ B A
  · rintro ⟨c, hc⟩
    have key : ∀ p : A →ₐ[ℂ] ℂ, c (algebraMap B A z) = p (algebraMap B A z) := by
      intro p
      obtain ⟨f, hf⟩ := hc p
      have hu : IsUnit (f (algebraMap B A z)) := (IsLocalization.Away.algebraMap_isUnit z).map f
      obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hu
      have e0 := (hf (algebraMap B A z)).1
      have e1 := (hf (algebraMap B A z)).2
      rw [← hr, Polynomial.eval_C] at e0 e1
      exact e0.symm.trans e1
    have f0 : fibre (0 : ℂ) 0 := by
      have h : (1 : ℂ) + 0 * 0 ≠ 0 := by norm_num
      exact ⟨h.isUnit, h.isUnit, rfl⟩
    have f1 : fibre (1 : ℂ) 1 := by
      have h : (1 : ℂ) + 1 * 1 ≠ 0 := by norm_num
      exact ⟨h.isUnit, h.isUnit, rfl⟩
    obtain ⟨p0, ⟨h0a, h0b⟩, -⟩ := ((part1 ℂ 0 0).1.mp f0)
    obtain ⟨p1, ⟨h1a, h1b⟩, -⟩ := ((part1 ℂ 1 1).1.mp f1)
    have k0 := key p0
    have k1 := key p1
    simp only [hw, map_add, map_one, map_mul, h0a, h0b] at k0
    simp only [hw, map_add, map_one, map_mul, h1a, h1b] at k1
    rw [k0] at k1
    norm_num at k1
