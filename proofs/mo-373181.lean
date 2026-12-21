import OMAStatements.S_mo_373181

namespace P373181B

open NumberField

theorem prim_map {R T : Type*} [CommRing R] [IsDomain R] [CommRing T] [IsDomain T] {n : ℕ}
    [NeZero n] [NeZero (n : T)] {ζ : R} (hζ : IsPrimitiveRoot ζ n) (f : R →+* T) :
    IsPrimitiveRoot (f ζ) n := by
  rw [← Polynomial.isRoot_cyclotomic_iff]
  have hr := (hζ.isRoot_cyclotomic (NeZero.pos n)).eq_zero
  show Polynomial.eval (f ζ) (Polynomial.cyclotomic n T) = 0
  rw [← Polynomial.map_cyclotomic n f, Polynomial.eval_map, Polynomial.eval₂_at_apply, hr,
    map_zero]

theorem exp_modEq {R T : Type*} [CommRing R] [IsDomain R] [CommRing T] [IsDomain T] {n : ℕ}
    [NeZero n] [NeZero (n : T)] {ζ : R} (hζ : IsPrimitiveRoot ζ n) (f : R →+* T) {a p : ℕ}
    (h : f ζ ^ a = f ζ ^ p) : a ≡ p [MOD n] := by
  have hpr := prim_map hζ f
  have hfin : IsOfFinOrder (f ζ) := hpr.isOfFinOrder (NeZero.ne n)
  have := hfin.pow_eq_pow_iff_modEq.1 h
  rwa [← hpr.eq_orderOf] at this

theorem keyF {K : Type*} [Field K] [CharZero K] {m : ℕ} [NeZero m] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (φ : K ≃ₐ[ℚ] K) (P : Ideal (𝓞 K)) [P.IsPrime] (r : ℕ)
    (hr : ¬ r ∣ m) (hP : P.under ℤ = Ideal.span {(r : ℤ)}) (hφ : IsArithFrobAt ℤ φ P) :
    ∃ a : ℕ, φ ζ = ζ ^ a ∧ a ≡ r [MOD m] := by
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = r := by
    rw [hP, Nat.card_congr (Int.quotientSpanNatEquivZMod r).toEquiv, Nat.card_zmod]
  have hz : IsPrimitiveRoot hζ.toInteger m := hζ.toInteger_isPrimitiveRoot
  have hfz : φ • hζ.toInteger - hζ.toInteger ^ r ∈ P := by
    have := hφ hζ.toInteger
    rw [hcard] at this
    exact this
  have hpow : (φ • hζ.toInteger) ^ m = 1 := by
    rw [← smul_pow', hz.pow_eq_one, smul_one]
  obtain ⟨a, -, ha⟩ := hz.eq_pow_of_pow_eq_one hpow
  refine ⟨a, ?_, ?_⟩
  · have h1 : ((φ • hζ.toInteger : 𝓞 K) : K) = φ ζ := rfl
    have h2 : ((hζ.toInteger ^ a : 𝓞 K) : K) = ζ ^ a := by
      first | rfl | simp | norm_cast
    rw [← h1, ← ha, h2]
  · haveI : NeZero ((m : ℕ) : 𝓞 K ⧸ P) := by
      refine ⟨fun h => hr ?_⟩
      have h2 : ((m : ℤ) : 𝓞 K) ∈ P := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa using h
      have h3 : (m : ℤ) ∈ P.under ℤ := Ideal.mem_comap.2 (by simpa using h2)
      rw [hP, Ideal.mem_span_singleton] at h3
      exact_mod_cast h3
    have h1 : Ideal.Quotient.mk P (φ • hζ.toInteger) = Ideal.Quotient.mk P (hζ.toInteger ^ r) :=
      Ideal.Quotient.eq.2 hfz
    rw [← ha, map_pow, map_pow] at h1
    exact exp_modEq hz (Ideal.Quotient.mk P) h1

end P373181B

open P373181B NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_373181.main := by
  intro m hm p q hp hq hpm hqm Q Q' hQ hQ' hQp hQq σ τ hσ hτ
  haveI : NeZero m := ⟨by omega⟩
  have hm0 : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast (NeZero.ne m)⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : CyclotomicField m ℚ, IsPrimitiveRoot ζ m := by
    letI alg : Algebra ℚ (CyclotomicField m ℚ) := CyclotomicField.algebra m ℚ
    haveI := CyclotomicField.isCyclotomicExtension m ℚ
    exact ⟨_, IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)⟩
  obtain ⟨a, ha, hap⟩ := keyF hζ σ Q p hpm hQp hσ
  obtain ⟨b, hb, hbq⟩ := keyF hζ τ Q' q hqm hQq hτ
  have hfin : IsOfFinOrder ζ := hζ.isOfFinOrder (NeZero.ne m)
  constructor
  · intro hst
    rw [hst] at ha
    have hab : ζ ^ a = ζ ^ b := ha.symm.trans hb
    have := hfin.pow_eq_pow_iff_modEq.1 hab
    rw [← hζ.eq_orderOf] at this
    exact hap.symm.trans (this.trans hbq)
  · intro hpq
    have hab' : a ≡ b [MOD m] := hap.trans (hpq.trans hbq.symm)
    have hab : ζ ^ a = ζ ^ b := by
      apply hfin.pow_eq_pow_iff_modEq.2
      rw [← hζ.eq_orderOf]
      exact hab'
    have hgen : σ ζ = τ ζ := by rw [ha, hb, hab]
    have key2 : ∀ x : CyclotomicField m ℚ, σ x = τ x := by
      letI alg : Algebra ℚ (CyclotomicField m ℚ) := CyclotomicField.algebra m ℚ
      haveI := CyclotomicField.isCyclotomicExtension m ℚ
      have htop : Algebra.adjoin ℚ ({ζ} : Set (CyclotomicField m ℚ)) = ⊤ :=
        IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) (n := m) hζ
      let s : CyclotomicField m ℚ →ₐ[ℚ] CyclotomicField m ℚ :=
        { σ.toRingEquiv.toRingHom with
          commutes' := fun r => by
            show σ (algebraMap ℚ (CyclotomicField m ℚ) r) = algebraMap ℚ (CyclotomicField m ℚ) r
            rw [eq_ratCast (algebraMap ℚ (CyclotomicField m ℚ)) r]
            exact map_ratCast σ r }
      let t : CyclotomicField m ℚ →ₐ[ℚ] CyclotomicField m ℚ :=
        { τ.toRingEquiv.toRingHom with
          commutes' := fun r => by
            show τ (algebraMap ℚ (CyclotomicField m ℚ) r) = algebraMap ℚ (CyclotomicField m ℚ) r
            rw [eq_ratCast (algebraMap ℚ (CyclotomicField m ℚ)) r]
            exact map_ratCast τ r }
      have hst : s = t := by
        apply AlgHom.ext_of_adjoin_eq_top htop
        intro x hx
        rw [Set.mem_singleton_iff.1 hx]
        exact hgen
      intro x
      exact AlgHom.congr_fun hst x
    exact AlgEquiv.ext key2
