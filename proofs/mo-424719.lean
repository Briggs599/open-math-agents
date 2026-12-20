import OMAStatements.S_mo_424719

open Polynomial OMA.S_mo_424719

namespace D254M424719

theorem regQ {B : Type*} [CommRing B] [IsDomain B] {t s : B} (ht : Prime t) (hs : ¬ t ∣ s) :
    RegularEquation (Ideal.Quotient.mk (Ideal.span ({s} : Set B)) t) := by
  intro g hg
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hg
  obtain ⟨h, hh⟩ := hg
  have hd : t ∣ s * h := ⟨g, hh.symm⟩
  rcases ht.dvd_or_dvd hd with h1 | ⟨h', rfl⟩
  · exact absurd h1 hs
  · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨h', ?_⟩
    apply mul_left_cancel₀ ht.ne_zero
    rw [hh]
    ring

theorem regDom {B : Type*} [CommRing B] [IsDomain B] {s : B} (hs : s ≠ 0) :
    RegularEquation s :=
  fun g hg => (mul_eq_zero.1 hg).resolve_left hs

theorem tfKey {M : Type*} [AddCommGroup M]
    (h : ∀ q : ℕ, q.Prime → ∀ x : M, q • x = 0 → x = 0) :
    ∀ n : ℕ, n ≠ 0 → ∀ y : M, n • y = 0 → y = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn y hy
    by_cases h1 : n = 1
    · subst h1
      simpa using hy
    · obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd h1
      have hm : m ≠ 0 := by
        rintro rfl
        simp at hn
      have hmy : m • y = 0 := by
        apply h q hq
        rw [smul_smul]
        exact hy
      have hlt : m < q * m := by
        have h2 := hq.two_le
        have h3 : 0 < m := Nat.pos_of_ne_zero hm
        nlinarith
      exact ih m hlt hm y hmy

theorem tfIff (M : Type*) [AddCommGroup M] [inst : Module ℤ M] :
    Module.Flat ℤ M ↔ ∀ q : ℕ, q.Prime → ∀ x : M, q • x = 0 → x = 0 := by
  obtain rfl : inst = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro h q hq x hx
    refine h x ((Submodule.mem_torsion_iff x).2
      ⟨⟨(q : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hq.ne_zero)⟩, ?_⟩)
    rw [Submonoid.smul_def]
    exact (Nat.cast_smul_eq_nsmul ℤ q x).trans hx
  · intro h x hx
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x).1 hx
    rw [Submonoid.smul_def] at hax
    have hax' : a • x = 0 := hax
    have hn : a.natAbs ≠ 0 := by simpa using nonZeroDivisors.ne_zero ha
    obtain ⟨k, hk⟩ : a ∣ (a.natAbs : ℤ) := Int.dvd_natAbs_self
    refine tfKey h _ hn x ?_
    rw [← Nat.cast_smul_eq_nsmul ℤ, hk, mul_comm, mul_smul]
    first
      | rw [hax', smul_zero]
      | simp [hax']

theorem flatIff {A : Type*} [CommRing A]
    (hA : ∀ q : ℕ, q.Prime → ∀ x : A, (q : A) * x = 0 → x = 0)
    (s : A) (hs : RegularEquation s) :
    Module.Flat ℤ (Cut s) ↔ RegularOnClosedFibers s := by
  rw [tfIff]
  have hsm : ∀ (q : ℕ) (g : A), q • (Ideal.Quotient.mk (Ideal.span ({s} : Set A)) g) =
      Ideal.Quotient.mk (Ideal.span ({s} : Set A)) ((q : A) * g) := by
    intro q g
    rw [← nsmul_eq_mul, map_nsmul]
  constructor
  · intro h q hq g' hg
    obtain ⟨hh, rfl⟩ := Ideal.Quotient.mk_surjective g'
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hg
    obtain ⟨g, hg⟩ := hg
    have h1 : Ideal.Quotient.mk (Ideal.span ({s} : Set A)) g = 0 := by
      apply h q hq
      refine (hsm q g).trans ?_
      rw [← hg, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right s hh
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
    obtain ⟨g2, rfl⟩ := h1
    have e : hh = (q : A) * g2 := by
      have := hs (hh - (q : A) * g2) (by rw [mul_sub, hg]; ring)
      exact sub_eq_zero.1 this
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, e]
    exact dvd_mul_right _ _
  · intro h q hq y hy
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hy2 := (hsm q g).symm.trans hy
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy2
    obtain ⟨hh, hgh⟩ := hy2
    have h2 := h q hq (Ideal.Quotient.mk _ hh) (by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← hgh]
      exact dvd_mul_right _ _)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
    obtain ⟨h3, rfl⟩ := h2
    have e : g = s * h3 := sub_eq_zero.1 (hA q hq _ (by rw [mul_sub, hgh]; ring))
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, e]
    exact dvd_mul_right _ _

theorem castPlane (q : ℕ) : ((q : ℕ) : Plane) = C (C (q : ℤ)) := by simp

theorem castLine (q : ℕ) : ((q : ℕ) : Line) = C (q : ℤ) := by simp

theorem coeffOne (p : ℕ) : (C (X : Line) * X - C (C (p : ℤ)) : Plane).coeff 1 = X := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  simp

theorem coeffZero (p : ℕ) : (C (X : Line) * X - C (C (p : ℤ)) : Plane).coeff 0 = - C (p : ℤ) := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_zero]
  simp

theorem primeQ (q : ℕ) (hq : q.Prime) : Prime ((q : ℕ) : Plane) := by
  rw [castPlane]
  exact Polynomial.prime_C_iff.2 (Polynomial.prime_C_iff.2 (Nat.prime_iff_prime_int.1 hq))

theorem ndvdQ (p q : ℕ) (hq : q.Prime) :
    ¬ ((q : ℕ) : Plane) ∣ (C (X : Line) * X - C (C (p : ℤ))) := by
  rw [castPlane, Polynomial.C_dvd_iff_dvd_coeff]
  intro h
  have h1 := h 1
  rw [coeffOne, Polynomial.C_dvd_iff_dvd_coeff] at h1
  have h2 := h1 1
  rw [Polynomial.coeff_X_one] at h2
  have h3 : q ∣ 1 := by exact_mod_cast h2
  exact hq.one_lt.ne' (Nat.dvd_one.1 h3)

theorem ndvdU (p : ℕ) (hp : p.Prime) :
    ¬ (C (X : Line) : Plane) ∣ (C (X : Line) * X - C (C (p : ℤ))) := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro h
  have h1 := h 0
  rw [coeffZero, Polynomial.X_dvd_iff, Polynomial.coeff_neg, Polynomial.coeff_C_zero] at h1
  have h0 := hp.pos
  omega

theorem ndvdV (p : ℕ) (hp : p.Prime) :
    ¬ (X : Plane) ∣ (C (X : Line) * X - C (C (p : ℤ))) := by
  rw [Polynomial.X_dvd_iff, coeffZero, neg_eq_zero, Polynomial.C_eq_zero]
  exact_mod_cast hp.ne_zero

theorem regLineX (q : ℕ) (hq : q.Prime) :
    RegularEquation (Ideal.Quotient.mk (Ideal.span ({((q : ℕ) : Line)} : Set Line)) (X : Line)) := by
  apply regQ Polynomial.prime_X
  rw [Polynomial.X_dvd_iff, Polynomial.natCast_coeff_zero]
  exact_mod_cast hq.ne_zero

theorem regOneQ {A : Type*} [CommRing A] : RegularOnClosedFibers (1 : A) := by
  intro q hq g hg
  rw [map_one, one_mul] at hg
  exact hg

end D254M424719

open D254M424719 in
theorem OMA.solution : type_of% @OMA.S_mo_424719.main := by
  intro p hp
  have hLine : ∀ q : ℕ, q.Prime → ∀ x : Line, (q : Line) * x = 0 → x = 0 := by
    intro q hq x hx
    exact (mul_eq_zero.1 hx).resolve_left (by exact_mod_cast hq.ne_zero)
  have hNode : ∀ q : ℕ, q.Prime → ∀ x : NodeChart p, (q : NodeChart p) * x = 0 → x = 0 := by
    intro q hq x hx
    have hr : RegularEquation (Ideal.Quotient.mk
        (Ideal.span ({C (X : Line) * X - C (C (p : ℤ))} : Set Plane)) ((q : ℕ) : Plane)) :=
      regQ (primeQ q hq) (ndvdQ p q hq)
    have e : (Ideal.Quotient.mk (Ideal.span ({C (X : Line) * X - C (C (p : ℤ))} : Set Plane))
        ((q : ℕ) : Plane)) = ((q : ℕ) : NodeChart p) :=
      map_natCast (Ideal.Quotient.mk
        (Ideal.span ({C (X : Line) * X - C (C (p : ℤ))} : Set Plane))) q
    apply hr x
    rw [e]
    exact hx
  have e1 : eqOnZero p 1 0 0 = 1 := by simp [eqOnZero]
  have e2 : eqOnZero p 0 1 0 = C (p : ℤ) * X ^ 2 := by simp [eqOnZero]
  have e3 : eqOnZero p 0 0 1 = X := by simp [eqOnZero]
  have t1 : eqOnTwo p 1 0 0 = Ideal.Quotient.mk _ (C (X : Line)) := by simp [eqOnTwo]
  have t2 : eqOnTwo p 0 1 0 = Ideal.Quotient.mk _ (X : Plane) := by simp [eqOnTwo]
  have t3 : eqOnTwo p 0 0 1 = 1 := by simp [eqOnTwo]
  have reg1 : RegularEquation (1 : Line) := fun g hg => (one_mul g).symm.trans hg
  have regT1 : RegularEquation (1 : NodeChart p) := fun g hg => (one_mul g).symm.trans hg
  have regC : RegularEquation (C (p : ℤ) * X ^ 2 : Line) :=
    regDom (mul_ne_zero (by simpa using hp.ne_zero) (pow_ne_zero _ X_ne_zero))
  have regX : RegularEquation (X : Line) := regDom X_ne_zero
  have regU : RegularEquation (Ideal.Quotient.mk
      (Ideal.span ({C (X : Line) * X - C (C (p : ℤ))} : Set Plane)) (C (X : Line))) :=
    regQ (Polynomial.prime_C_iff.2 Polynomial.prime_X) (ndvdU p hp)
  have regV : RegularEquation (Ideal.Quotient.mk
      (Ideal.span ({C (X : Line) * X - C (C (p : ℤ))} : Set Plane)) (X : Plane)) :=
    regQ Polynomial.prime_X (ndvdV p hp)
  have F0 : ∀ s : Line, RegularEquation s →
      (Module.Flat ℤ (Cut s) ↔ RegularOnClosedFibers s) := fun s hs => flatIff hLine s hs
  have F2 : ∀ s : NodeChart p, RegularEquation s →
      (Module.Flat ℤ (Cut s) ↔ RegularOnClosedFibers s) := fun s hs => flatIff hNode s hs
  have nf : ¬ Module.Flat ℤ (Cut (C (p : ℤ) * X ^ 2 : Line)) := by
    rw [F0 _ regC]
    intro h
    have h1 := h p hp 1 (by
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨X ^ 2, by simp⟩)
    rw [← map_one (Ideal.Quotient.mk (Ideal.span ({((p : ℕ) : Line)} : Set Line))),
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, castLine,
      Polynomial.C_dvd_iff_dvd_coeff] at h1
    have h2 := h1 0
    rw [Polynomial.coeff_one_zero] at h2
    have h3 : p ∣ 1 := by exact_mod_cast h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
  have fX : Module.Flat ℤ (Cut (X : Line)) :=
    (F0 _ regX).2 (fun q hq => regLineX q hq)
  have f1 : Module.Flat ℤ (Cut (1 : NodeChart p)) :=
    (F2 _ regT1).2 regOneQ
  unfold Effective FlatOverBase eqOnOne
  rw [e1, e2, e3, t1, t2, t3]
  refine ⟨⟨⟨reg1, regC, regU⟩, fun h => nf h.2.1⟩, ⟨⟨regC, reg1, regV⟩, fun h => nf h.1⟩,
    ⟨⟨regX, regX, regT1⟩, fX, fX, f1⟩, ?_⟩
  intro a b c h
  exact and_congr (F0 _ h.1) (and_congr (F0 _ h.2.1) (F2 _ h.2.2))
