import OMAStatements.S_mo_373181

namespace P373181

theorem prim_map {R T : Type*} [CommRing R] [IsDomain R] [Field T] {n : ℕ} [NeZero n] {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) (f : R →+* T) (hu : IsUnit (n : T)) :
    IsPrimitiveRoot (f ζ) n := by
  haveI : NeZero (n : T) := ⟨hu.ne_zero⟩
  rw [← Polynomial.isRoot_cyclotomic_iff]
  have hr := (hζ.isRoot_cyclotomic (NeZero.pos n)).eq_zero
  show Polynomial.eval (f ζ) (Polynomial.cyclotomic n T) = 0
  rw [← Polynomial.map_cyclotomic n f, Polynomial.eval_map, Polynomial.eval₂_at_apply, hr,
    map_zero]

theorem exp_modEq {R T : Type*} [CommRing R] [IsDomain R] [Field T] {n : ℕ} [NeZero n] {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) (f : R →+* T) (hu : IsUnit (n : T)) {a p : ℕ}
    (h : f ζ ^ a = f ζ ^ p) : a ≡ p [MOD n] := by
  have hpr := prim_map hζ f hu
  have hfin : IsOfFinOrder (f ζ) := hpr.isOfFinOrder (NeZero.ne n)
  have := hfin.pow_eq_pow_iff_modEq.1 h
  rwa [← hpr.eq_orderOf] at this

end P373181

open P373181 in
theorem OMA.solution : type_of% @OMA.S_mo_373181.main := by
  intro R L S U _ _ _ _ _ _ n p q _ _ ι redP redQ ζ zp zq σ τ hζ hιζ hnS hnU hp hq hinj hrp hrq hpq
  have hzp : zp ^ n = 1 := hinj (by rw [map_pow, hp, ← map_pow, hιζ.pow_eq_one]; simp)
  have hzq : zq ^ n = 1 := hinj (by rw [map_pow, hq, ← map_pow, hιζ.pow_eq_one]; simp)
  obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one hzp
  obtain ⟨b, -, hb⟩ := hζ.eq_pow_of_pow_eq_one hzq
  rw [← ha, map_pow] at hrp
  rw [← hb, map_pow] at hrq
  have hap : a ≡ p [MOD n] := exp_modEq hζ redP hnS hrp
  have hbq : b ≡ q [MOD n] := exp_modEq hζ redQ hnU hrq
  have hab' : a ≡ b [MOD n] := hap.trans (hpq.trans hbq.symm)
  have hfin : IsOfFinOrder ζ := hζ.isOfFinOrder (NeZero.ne n)
  have hab : ζ ^ a = ζ ^ b := by
    apply hfin.pow_eq_pow_iff_modEq.2
    rw [← hζ.eq_orderOf]
    exact hab'
  have hgen : σ (ι ζ) = τ (ι ζ) := by
    rw [← hp, ← hq, ← ha, ← hb, hab]
  have htop : Algebra.adjoin ℚ ({ι ζ} : Set L) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) (n := n) hιζ
  have hst : (σ : L →ₐ[ℚ] L) = (τ : L →ₐ[ℚ] L) := by
    apply AlgHom.ext_of_adjoin_eq_top htop
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact hgen
  exact AlgEquiv.ext fun x => AlgHom.congr_fun hst x
