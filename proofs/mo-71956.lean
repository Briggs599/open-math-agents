import OMAStatements.S_mo_71956
import Mathlib

namespace OMA.NormRF
open PowerSeries
open OMA.S_mo_71956

/-! ### evaluating a power series at a multiple of the inner variable -/

section Ev

variable {D : Type} [CommRing D]

/-- `∑ j, a j * c ^ j`, computed coefficientwise. -/
noncomputable def ser (c : PowerSeries D) (a : ℕ → PowerSeries D) : PowerSeries D :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff n (a j * c ^ j)

theorem eq_zero_of_all {f : PowerSeries D} (h : ∀ N : ℕ, (X : PowerSeries D) ^ N ∣ f) :
    f = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [map_zero]
  exact X_pow_dvd_iff.1 (h (n + 1)) n (Nat.lt_succ_self n)

theorem ser_spec {c : PowerSeries D} (hc : X ∣ c) (a : ℕ → PowerSeries D) (N : ℕ) :
    (X : PowerSeries D) ^ N ∣ ser c a - ∑ j ∈ Finset.range N, a j * c ^ j := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [map_sub, map_sum, sub_eq_zero]
  unfold ser
  rw [coeff_mk]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj => ?_
  have hmj : m < j := by
    by_contra h
    exact hj (Finset.mem_range.2 (by omega))
  have h1 : (X : PowerSeries D) ^ j ∣ a j * c ^ j :=
    Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hc j) _
  exact X_pow_dvd_iff.1 h1 m hmj

theorem ser_rec {c : PowerSeries D} (hc : X ∣ c) (a : ℕ → PowerSeries D) :
    ser c a = a 0 + c * ser c (fun j => a (j + 1)) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_all fun N => ?_
  have h1 := ser_spec hc a (N + 1)
  have h2 := ser_spec hc (fun j => a (j + 1)) N
  have hs : ∑ j ∈ Finset.range (N + 1), a j * c ^ j =
      a 0 + c * ∑ j ∈ Finset.range N, a (j + 1) * c ^ j := by
    rw [Finset.sum_range_succ', Finset.mul_sum, add_comm, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e : ser c a - (a 0 + c * ser c (fun j => a (j + 1))) =
      (ser c a - ∑ j ∈ Finset.range (N + 1), a j * c ^ j) -
        c * (ser c (fun j => a (j + 1)) - ∑ j ∈ Finset.range N, a (j + 1) * c ^ j) := by
    rw [hs]
    ring
  rw [e]
  exact dvd_sub ((pow_dvd_pow X (Nat.le_succ N)).trans h1) (Dvd.dvd.mul_left h2 c)

theorem ev_exists {c : PowerSeries D} (hc : X ∣ c) (f : PowerSeries (PowerSeries D)) :
    ∃ (s : PowerSeries D) (h : PowerSeries (PowerSeries D)), f = C s + (X - C c) * h := by
  refine ⟨ser c (fun j => coeff j f),
    PowerSeries.mk fun b => ser c (fun j => coeff (b + 1 + j) f), ?_⟩
  refine PowerSeries.ext fun b => ?_
  cases b with
  | zero =>
    have h : ser c (fun j => coeff j f) =
        coeff 0 f + c * ser c (fun j => coeff (j + 1) f) := ser_rec hc _
    have e : (fun j => coeff (0 + 1 + j) f) = fun j => coeff (j + 1) f :=
      funext fun j => by rw [show 0 + 1 + j = j + 1 by omega]
    rw [map_add, sub_mul, map_sub, coeff_zero_C, coeff_zero_X_mul, coeff_C_mul, coeff_mk, e, h]
    ring
  | succ b =>
    have h : ser c (fun j => coeff (b + 1 + j) f) =
        coeff (b + 1) f + c * ser c (fun j => coeff (b + 1 + (j + 1)) f) := ser_rec hc _
    have e : (fun j => coeff (b + 1 + 1 + j) f) = fun j => coeff (b + 1 + (j + 1)) f :=
      funext fun j => by rw [show b + 1 + 1 + j = b + 1 + (j + 1) by omega]
    rw [map_add, sub_mul, map_sub, coeff_succ_C, coeff_succ_X_mul, coeff_C_mul, coeff_mk,
      coeff_mk, e, h]
    ring

theorem ev_unique {c : PowerSeries D} (hc : X ∣ c) (s : PowerSeries D)
    (h : PowerSeries (PowerSeries D)) (e : C s = (X - C c) * h) : s = 0 := by
  have e0 : s = -(c * coeff 0 h) := by
    have h1 := congrArg (coeff 0) e
    rw [sub_mul, map_sub, coeff_zero_C, coeff_zero_X_mul, coeff_C_mul, zero_sub] at h1
    exact h1
  have e1 : ∀ b, coeff b h = c * coeff (b + 1) h := by
    intro b
    have h1 := congrArg (coeff (b + 1)) e
    rw [sub_mul, map_sub, coeff_succ_C, coeff_succ_X_mul, coeff_C_mul] at h1
    exact (sub_eq_zero.1 h1.symm)
  have h1 : ∀ n b, (X : PowerSeries D) ^ n ∣ coeff b h := by
    intro n
    induction n with
    | zero =>
      intro b
      rw [pow_zero]
      exact one_dvd _
    | succ n ih =>
      intro b
      rw [e1 b, pow_succ']
      exact mul_dvd_mul hc (ih (b + 1))
  have h2 : coeff 0 h = 0 := eq_zero_of_all fun n => h1 n 0
  rw [e0, h2, mul_zero, neg_zero]

theorem ev_bij {c : PowerSeries D} (hc : X ∣ c) :
    Function.Bijective ((Ideal.Quotient.mk
      (Ideal.span {(X - C c : PowerSeries (PowerSeries D))})).comp
        (C : PowerSeries D →+* PowerSeries (PowerSeries D))) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
    have h1 : (C s : PowerSeries (PowerSeries D)) ∈
        Ideal.span {(X - C c : PowerSeries (PowerSeries D))} := Ideal.Quotient.eq_zero_iff_mem.1 hs
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.1 h1
    exact ev_unique hc s h hh
  · intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨s, h, hf⟩ := ev_exists hc f
    refine ⟨s, ?_⟩
    show Ideal.Quotient.mk _ (C s) = Ideal.Quotient.mk _ f
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨-h, ?_⟩)
    rw [hf]
    ring

/-- Evaluation of the outer variable at `c`. -/
noncomputable def ev (c : PowerSeries D) (hc : X ∣ c) :
    PowerSeries (PowerSeries D) →+* PowerSeries D :=
  (RingEquiv.ofBijective _ (ev_bij hc)).symm.toRingHom.comp (Ideal.Quotient.mk _)

theorem ev_C (c : PowerSeries D) (hc : X ∣ c) (s : PowerSeries D) : ev c hc (C s) = s :=
  (RingEquiv.ofBijective _ (ev_bij hc)).symm_apply_apply s

theorem ev_X (c : PowerSeries D) (hc : X ∣ c) : ev c hc X = c := by
  have h : ev c hc (X - C c) = 0 := by
    have h1 : Ideal.Quotient.mk (Ideal.span {(X - C c : PowerSeries (PowerSeries D))}) (X - C c) =
        0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    show (RingEquiv.ofBijective _ (ev_bij hc)).symm (Ideal.Quotient.mk _ (X - C c)) = 0
    rw [h1, map_zero]
  rw [map_sub, ev_C] at h
  exact sub_eq_zero.1 h

/-! ### even and odd parts -/

/-- `p(X) ↦ p(X ^ 2)`. -/
noncomputable def dbl : PowerSeries D →+* PowerSeries D :=
  (expand 2 two_ne_zero : PowerSeries D →ₐ[D] PowerSeries D).toRingHom

theorem dbl_C (r : D) : dbl (C r : PowerSeries D) = C r := expand_C 2 two_ne_zero r

theorem dbl_X : dbl (X : PowerSeries D) = X ^ 2 := expand_X 2 two_ne_zero

theorem dbl_div (u d : D) (v : PowerSeries D) :
    dbl (C u + (X - C d) * v) = C u + (X ^ 2 - C d) * dbl v := by
  rw [RingHom.map_add, RingHom.map_mul, RingHom.map_sub, dbl_X, dbl_C, dbl_C]

theorem coeff_dbl_even (p : PowerSeries D) (m : ℕ) : coeff (2 * m) (dbl p) = coeff m p :=
  coeff_expand_mul 2 two_ne_zero p m

theorem coeff_dbl_odd (p : PowerSeries D) (m : ℕ) : coeff (2 * m + 1) (dbl p) = 0 :=
  coeff_expand_of_not_dvd 2 two_ne_zero p (by omega)

theorem coeff_Xdbl_even (p : PowerSeries D) (m : ℕ) : coeff (2 * m) (X * dbl p) = 0 := by
  cases m with
  | zero => exact coeff_zero_X_mul _
  | succ m =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, coeff_succ_X_mul]
    exact coeff_dbl_odd p m

theorem coeff_Xdbl_odd (p : PowerSeries D) (m : ℕ) :
    coeff (2 * m + 1) (X * dbl p) = coeff m p := by
  rw [coeff_succ_X_mul]
  exact coeff_dbl_even p m

theorem parity (f : PowerSeries D) : ∃ p q : PowerSeries D, f = dbl p + X * dbl q := by
  refine ⟨PowerSeries.mk fun n => coeff (2 * n) f, PowerSeries.mk fun n => coeff (2 * n + 1) f, ?_⟩
  refine PowerSeries.ext fun n => ?_
  obtain ⟨m, h | h⟩ := Nat.even_or_odd' n
  · rw [h, map_add, coeff_dbl_even, coeff_Xdbl_even, coeff_mk, add_zero]
  · rw [h, map_add, coeff_dbl_odd, coeff_Xdbl_odd, coeff_mk, zero_add]

end Ev

/-! ### the inner variable is prime -/

section CX

variable (k : Type) [Field k]

/-- The two-variable power series ring with inner variable `C X` and outer variable `X`. -/
abbrev S2 : Type := PowerSeries (PowerSeries k)

/-- the inner variable -/
noncomputable def inn : S2 k := C X

theorem inn_dvd_iff (f : S2 k) :
    inn k ∣ f ↔ PowerSeries.map (constantCoeff : PowerSeries k →+* k) f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    unfold inn
    rw [map_mul, map_C, constantCoeff_X, map_zero, zero_mul]
  · intro h
    have h1 : ∀ n, (X : PowerSeries k) ∣ coeff n f := by
      intro n
      refine X_dvd_iff.2 ?_
      have h2 := congrArg (coeff n) h
      rw [coeff_map, map_zero] at h2
      exact h2
    choose g hg using h1
    refine ⟨PowerSeries.mk g, PowerSeries.ext fun n => ?_⟩
    unfold inn
    rw [coeff_C_mul, coeff_mk]
    exact hg n

theorem inn_ne : inn k ≠ 0 := by
  intro h
  have h1 : (C (X : PowerSeries k) : S2 k) = C 0 := by
    rw [map_zero]
    exact h
  exact X_ne_zero (C_injective h1)

theorem inn_prime : Prime (inn k) := by
  refine ⟨inn_ne k, ?_, ?_⟩
  · intro h
    have h1 := h.map (PowerSeries.map (constantCoeff : PowerSeries k →+* k))
    rw [(inn_dvd_iff k (inn k)).1 dvd_rfl] at h1
    exact not_isUnit_zero h1
  · intro a b h
    rw [inn_dvd_iff, map_mul, mul_eq_zero] at h
    exact h.imp (inn_dvd_iff k a).2 (inn_dvd_iff k b).2

/-- `k[[T]][[U]] / (T) = k[[U]]`. -/
theorem inn_quot : Nonempty ((S2 k ⧸ Ideal.span {inn k}) ≃+* PowerSeries k) := by
  have hs : Function.Surjective (PowerSeries.map (constantCoeff : PowerSeries k →+* k)) :=
    PowerSeries.map_surjective _ constantCoeff_surj
  have hk : Ideal.span {inn k} =
      RingHom.ker (PowerSeries.map (constantCoeff : PowerSeries k →+* k)) := by
    ext f
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, inn_dvd_iff]
  exact ⟨(Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective hs)⟩

end CX

/-! ### integral closure in a localization -/

/-- `S` is closed under division by `t` of integral elements. -/
def DivClosed (S : Type) [CommRing S] (t : S) : Prop :=
  ∀ (L : Type) [CommRing L] [Algebra S L], Function.Injective (algebraMap S L) →
    IsUnit (algebraMap S L t) → ∀ z : L, IsIntegral S z →
      (∃ s, algebraMap S L t * z = algebraMap S L s) → ∃ s, algebraMap S L s = z

theorem divClosed_prime {S : Type} [CommRing S] [IsDomain S] {p : S} (hp : Prime p) :
    DivClosed S p := by
  intro L _ _ hinj hu z hz hs
  obtain ⟨s, hs⟩ := hs
  obtain ⟨f, hf, hfz⟩ := hz
  have h1 : Polynomial.eval₂ (algebraMap S L) (algebraMap S L p * z) (Polynomial.scaleRoots f p) =
      0 := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap S L) hfz
  rw [hs, Polynomial.eval₂_at_apply] at h1
  have h2 : (Polynomial.scaleRoots f p).eval s = 0 := hinj (by rw [h1, map_zero])
  rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ,
    Polynomial.coeff_scaleRoots_natDegree, hf.leadingCoeff, one_mul] at h2
  have h3 : p ∣ ∑ i ∈ Finset.range f.natDegree, (Polynomial.scaleRoots f p).coeff i * s ^ i := by
    refine Finset.dvd_sum fun i hi => ?_
    have hi' : i < f.natDegree := Finset.mem_range.1 hi
    rw [Polynomial.coeff_scaleRoots]
    have h4 : p ∣ p ^ (f.natDegree - i) := dvd_pow_self p (by omega)
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h4 _) _
  have h4 : p ∣ s ^ f.natDegree := by
    have h5 : s ^ f.natDegree =
        -∑ i ∈ Finset.range f.natDegree, (Polynomial.scaleRoots f p).coeff i * s ^ i := by
      linear_combination h2
    rw [h5]
    exact (dvd_neg).2 h3
  obtain ⟨s', rfl⟩ := hp.dvd_of_dvd_pow h4
  refine ⟨s', ?_⟩
  rw [map_mul] at hs
  exact (hu.mul_left_cancel hs).symm

theorem divClosed_mul {S : Type} [CommRing S] {x y : S} (hx : DivClosed S x)
    (hy : DivClosed S y) : DivClosed S (x * y) := by
  intro L _ _ hinj hu z hz hs
  obtain ⟨s, hs⟩ := hs
  rw [map_mul] at hu
  have hux : IsUnit (algebraMap S L x) := isUnit_of_mul_isUnit_left hu
  have huy : IsUnit (algebraMap S L y) := isUnit_of_mul_isUnit_right hu
  have hyz : IsIntegral S (algebraMap S L y * z) := isIntegral_algebraMap.mul hz
  obtain ⟨s1, h1⟩ := hx L hinj hux _ hyz ⟨s, by rw [← hs, map_mul, mul_assoc]⟩
  exact hy L hinj huy z hz ⟨s1, h1.symm⟩

theorem divClosed_pow {S : Type} [CommRing S] {t : S} (ht : DivClosed S t) (L : Type)
    [CommRing L] [Algebra S L] (hinj : Function.Injective (algebraMap S L))
    (hu : IsUnit (algebraMap S L t)) (n : ℕ) : ∀ z : L, IsIntegral S z →
      (∃ s, algebraMap S L t ^ n * z = algebraMap S L s) → ∃ s, algebraMap S L s = z := by
  induction n with
  | zero =>
    intro z _ hs
    obtain ⟨s, hs⟩ := hs
    exact ⟨s, by rw [← hs, pow_zero, one_mul]⟩
  | succ n ih =>
    intro z hz hs
    obtain ⟨s, hs⟩ := hs
    refine ih z hz ?_
    have h1 : IsIntegral S (algebraMap S L t ^ n * z) := (isIntegral_algebraMap.pow n).mul hz
    obtain ⟨s1, h2⟩ := ht L hinj hu _ h1 ⟨s, by rw [← hs]; ring⟩
    exact ⟨s1, h2.symm⟩

theorem norm_aux {A S L : Type} [CommRing A] [CommRing S] [IsDomain S] [CommRing L]
    [Algebra A S] [Algebra S L] [Algebra A L] [IsScalarTower A S L]
    (hi : Function.Injective (algebraMap A S)) (t : A) (ht : algebraMap A S t ≠ 0)
    [IsLocalization (Submonoid.powers (algebraMap A S t)) L]
    (hdiv : ∀ s, ∃ a, algebraMap A S a = algebraMap A S t * s)
    (hint : ∀ s : S, IsIntegral A s) (hcl : DivClosed S (algebraMap A S t)) :
    ∃ e : integralClosure A (Localization.Away t) ≃+* S,
      ∀ a, e (algebraMap A (integralClosure A (Localization.Away t)) a) = algebraMap A S a := by
  have hT : ∀ a, algebraMap A L a = algebraMap S L (algebraMap A S a) := fun a =>
    IsScalarTower.algebraMap_apply A S L a
  have hinj : Function.Injective (algebraMap S L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hu : IsUnit (algebraMap S L (algebraMap A S t)) :=
    IsLocalization.map_units L
      (⟨algebraMap A S t, Submonoid.mem_powers _⟩ : Submonoid.powers (algebraMap A S t))
  have hloc : IsLocalization (Submonoid.powers t) L := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      show IsUnit (algebraMap A L (t ^ n))
      rw [hT, map_pow, map_pow]
      exact hu.pow n
    · intro z
      obtain ⟨⟨s, ⟨_, n, rfl⟩⟩, hz⟩ :=
        IsLocalization.surj (Submonoid.powers (algebraMap A S t)) z
      obtain ⟨a, ha⟩ := hdiv s
      refine ⟨(a, ⟨t ^ (n + 1), n + 1, rfl⟩), ?_⟩
      show z * algebraMap A L (t ^ (n + 1)) = algebraMap A L a
      have hz' : z * algebraMap S L (algebraMap A S t ^ n) = algebraMap S L s := hz
      rw [hT, hT, ha, map_mul, ← hz', map_pow, pow_succ, map_mul]
      ring
    · intro x y hxy
      rw [hT, hT] at hxy
      exact ⟨1, by rw [hi (hinj hxy)]⟩
  have hIC : IsIntegralClosure S A L :=
    { algebraMap_injective := hinj
      isIntegral_iff := by
        intro x
        constructor
        · intro hx
          have hx' : IsIntegral S x := hx.tower_top
          obtain ⟨⟨s, ⟨_, n, rfl⟩⟩, hz⟩ :=
            IsLocalization.surj (Submonoid.powers (algebraMap A S t)) x
          have hz' : x * algebraMap S L (algebraMap A S t ^ n) = algebraMap S L s := hz
          refine divClosed_pow hcl L hinj hu n x hx' ⟨s, ?_⟩
          rw [← hz', map_pow]
          ring
        · rintro ⟨y, rfl⟩
          exact (hint y).algebraMap }
  let e1 : Localization.Away t ≃ₐ[A] L := IsLocalization.algEquiv (Submonoid.powers t) _ _
  let e2 : integralClosure A (Localization.Away t) ≃ₐ[A] integralClosure A L :=
    e1.mapIntegralClosure
  let e3 : S ≃ₐ[A] integralClosure A L := IsIntegralClosure.equiv A S L _
  refine ⟨(e2.trans e3.symm).toRingEquiv, fun a => ?_⟩
  exact (e2.trans e3.symm).commutes a

theorem norm_equiv {A S : Type} [CommRing A] [CommRing S] [IsDomain S] (i : A →+* S)
    (hi : Function.Injective i) (t : A) (ht : i t ≠ 0) (hdiv : ∀ s, ∃ a, i a = i t * s)
    (hint : ∀ s, i.IsIntegralElem s) (hcl : DivClosed S (i t)) :
    ∃ e : integralClosure A (Localization.Away t) ≃+* S,
      ∀ a, e (algebraMap A (integralClosure A (Localization.Away t)) a) = i a := by
  let _ : Algebra A S := i.toAlgebra
  exact norm_aux (L := Localization (Submonoid.powers (algebraMap A S t))) hi t ht hdiv hint hcl

/-- The special fibre, transported along an isomorphism. -/
theorem fibre_equiv {N S : Type} [CommRing N] [CommRing S] (e : N ≃+* S) (x : N) (y : S)
    (h : e x = y) : Nonempty ((N ⧸ Ideal.span {x}) ≃+* (S ⧸ Ideal.span {y})) := by
  refine ⟨Ideal.quotientEquiv _ _ e ?_⟩
  have h' : (e : N →+* S) x = y := h
  rw [Ideal.map_span, Set.image_singleton, h']

/-! ### the general criterion -/

section Crit

open IsLocalRing

variable {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

theorem quot_local {t : B} (ht : t ∈ maximalIdeal B) : IsLocalRing (B ⧸ Ideal.span {t}) := by
  have hle : Ideal.span {t} ≤ maximalIdeal B := (Ideal.span_singleton_le_iff_mem _).2 ht
  haveI : Nontrivial (B ⧸ Ideal.span {t}) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hle)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem quot_max {t : B} [IsLocalRing (B ⧸ Ideal.span {t})] :
    maximalIdeal (B ⧸ Ideal.span {t}) =
      (maximalIdeal B).map (Ideal.Quotient.mk (Ideal.span {t})) ∧
    (maximalIdeal (B ⧸ Ideal.span {t})).comap (Ideal.Quotient.mk (Ideal.span {t})) =
      maximalIdeal B := by
  have h1 : (maximalIdeal (B ⧸ Ideal.span {t})).comap (Ideal.Quotient.mk (Ideal.span {t})) =
      maximalIdeal B := by
    haveI := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (Ideal.span {t}))
      Ideal.Quotient.mk_surjective (K := maximalIdeal (B ⧸ Ideal.span {t}))
    exact IsLocalRing.eq_maximalIdeal this
  refine ⟨?_, h1⟩
  rw [← h1, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

/-- Lifting generators of the maximal ideal of the quotient. -/
theorem lift_gens {t : B} [IsLocalRing (B ⧸ Ideal.span {t})] :
    ∃ G : Finset B, G.card ≤ (maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank ∧
      maximalIdeal B = Ideal.span (G : Set B) ⊔ Ideal.span {t} := by
  classical
  have hfg : (maximalIdeal (B ⧸ Ideal.span {t})).FG := IsNoetherian.noetherian _
  obtain ⟨G, hG, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  obtain ⟨σ, hσ⟩ := (Ideal.Quotient.mk_surjective (I := Ideal.span {t})).hasRightInverse
  refine ⟨G.image σ, ?_, ?_⟩
  · rw [← hG]
    exact Finset.card_image_le
  · have h1 : (Ideal.span ((G.image σ : Finset B) : Set B)).map
        (Ideal.Quotient.mk (Ideal.span {t})) = maximalIdeal (B ⧸ Ideal.span {t}) := by
      rw [Ideal.map_span, Finset.coe_image, Set.image_image]
      have h2 : (fun x => Ideal.Quotient.mk (Ideal.span {t}) (σ x)) '' (G : Set _) = (G : Set _) := by
        have h3 : (fun x => Ideal.Quotient.mk (Ideal.span {t}) (σ x)) = id := funext hσ
        rw [h3, Set.image_id]
      rw [h2]
      exact hspan
    have h2 := (quot_max (t := t)).2
    rw [← h1, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at h2
    rw [← h2]
    congr 1
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

theorem rank_le_succ {t : B} [IsLocalRing (B ⧸ Ideal.span {t})] :
    (maximalIdeal B).spanFinrank ≤ (maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank + 1 := by
  classical
  obtain ⟨G, hG, hm⟩ := lift_gens (t := t)
  have h1 : maximalIdeal B = Submodule.span B ((insert t G : Finset B) : Set B) := by
    refine hm.trans ?_
    rw [Finset.coe_insert, Submodule.span_insert]
    exact sup_comm _ _
  rw [h1]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact (Finset.card_insert_le _ _).trans (by omega)

theorem rank_le_of_sq {t : B} [IsLocalRing (B ⧸ Ideal.span {t})]
    (ht : t ∈ maximalIdeal B ^ 2) :
    (maximalIdeal B).spanFinrank ≤ (maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank := by
  classical
  obtain ⟨G, hG, hm⟩ := lift_gens (t := t)
  have hfg : (maximalIdeal B).FG := IsNoetherian.noetherian _
  have h2 : maximalIdeal B ≤ Ideal.span (G : Set B) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal B) hfg
      (IsLocalRing.maximalIdeal_le_jacobson _) ?_
    have h3 : Ideal.span {t} ≤ maximalIdeal B • maximalIdeal B := by
      rw [Ideal.span_singleton_le_iff_mem, smul_eq_mul, ← pow_two]
      exact ht
    calc maximalIdeal B = Ideal.span (G : Set B) ⊔ Ideal.span {t} := hm
      _ ≤ _ := sup_le_sup_left h3 _
  have h3 : maximalIdeal B = Submodule.span B (G : Set B) :=
    le_antisymm h2 (by rw [hm]; exact le_sup_left)
  rw [h3]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact hG

theorem rank_succ_le {t : B} [IsLocalRing (B ⧸ Ideal.span {t})] (ht1 : t ∈ maximalIdeal B)
    (ht : t ∉ maximalIdeal B ^ 2) :
    (maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank + 1 ≤ (maximalIdeal B).spanFinrank := by
  classical
  have hfg : (maximalIdeal B).FG := IsNoetherian.noetherian _
  obtain ⟨G, hG, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  have hGm : ∀ g ∈ G, g ∈ maximalIdeal B := by
    intro g hg
    rw [← hspan]
    exact Submodule.subset_span hg
  have ht2 : t ∈ Submodule.span B (G : Set B) := by
    rw [hspan]
    exact ht1
  obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.1 ht2
  have hex : ∃ g ∈ G, IsUnit (r g) := by
    by_contra hcon
    apply ht
    rw [← hr]
    refine Ideal.sum_mem _ fun g hg => ?_
    have h1 : r g ∈ maximalIdeal B := (IsLocalRing.mem_maximalIdeal _).2 fun h =>
      hcon ⟨g, hg, h⟩
    rw [smul_eq_mul, pow_two]
    exact Ideal.mul_mem_mul h1 (hGm g hg)
  obtain ⟨g, hg, hu⟩ := hex
  have hgen : maximalIdeal (B ⧸ Ideal.span {t}) = Submodule.span (B ⧸ Ideal.span {t})
      (((G.erase g).image (Ideal.Quotient.mk (Ideal.span {t})) : Finset _) : Set _) := by
    have hmem : ∀ x ∈ G.erase g, Ideal.Quotient.mk (Ideal.span {t}) x ∈
        Ideal.span (((G.erase g).image (Ideal.Quotient.mk (Ideal.span {t})) : Finset _) :
          Set (B ⧸ Ideal.span {t})) := fun x hx =>
      Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    apply le_antisymm
    · rw [(quot_max (t := t)).1, Ideal.map_le_iff_le_comap, ← hspan]
      refine Submodule.span_le.2 fun x hx => ?_
      show Ideal.Quotient.mk (Ideal.span {t}) x ∈ Ideal.span _
      by_cases hxg : x = g
      · subst hxg
        obtain ⟨u, hu'⟩ := hu
        have e1 : t = r x * x + ∑ y ∈ G.erase x, r y * y := by
          rw [← hr]
          exact (Finset.add_sum_erase G (fun y => r y • y) hx).symm
        have e2 : Ideal.Quotient.mk (Ideal.span {t}) t = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self t)
        have e3 : Ideal.Quotient.mk (Ideal.span {t}) (r x * x) =
            -∑ y ∈ G.erase x, Ideal.Quotient.mk (Ideal.span {t}) (r y) *
              Ideal.Quotient.mk (Ideal.span {t}) y := by
          have e4 := congrArg (Ideal.Quotient.mk (Ideal.span {t})) e1
          rw [e2, map_add, map_sum] at e4
          simp only [map_mul] at e4 ⊢
          linear_combination -e4
        have e5 : x = (↑u⁻¹ : B) * (r x * x) := by
          rw [← hu', ← mul_assoc, Units.inv_mul, one_mul]
        have e6 : Ideal.Quotient.mk (Ideal.span {t}) x =
            Ideal.Quotient.mk (Ideal.span {t}) (↑u⁻¹ : B) *
              -∑ y ∈ G.erase x, Ideal.Quotient.mk (Ideal.span {t}) (r y) *
                Ideal.Quotient.mk (Ideal.span {t}) y := by
          rw [← e3, ← map_mul, ← e5]
        rw [e6]
        refine Ideal.mul_mem_left _ _ (neg_mem (Ideal.sum_mem _ fun y hy => ?_))
        exact Ideal.mul_mem_left _ _ (hmem y hy)
      · exact hmem x (Finset.mem_erase.2 ⟨hxg, hx⟩)
    · refine Submodule.span_le.2 fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      show Ideal.Quotient.mk (Ideal.span {t}) x ∈ maximalIdeal (B ⧸ Ideal.span {t})
      rw [(quot_max (t := t)).1]
      exact Ideal.mem_map_of_mem _ (hGm x (Finset.mem_of_mem_erase hx))
  rw [hgen, ← hG]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := B ⧸ Ideal.span {t})
    (Finset.finite_toSet ((G.erase g).image (Ideal.Quotient.mk (Ideal.span {t}))))
  rw [Set.ncard_coe_finset] at h1
  have h2 : ((G.erase g).image (Ideal.Quotient.mk (Ideal.span {t}))).card ≤ (G.erase g).card :=
    Finset.card_image_le
  have h3 := Finset.card_erase_add_one hg
  omega

theorem cast_step (d : WithBot ℕ∞) (n m : ℕ) (h : d + 1 = (n : WithBot ℕ∞)) (h2 : m + 1 ≤ n) :
    (m : WithBot ℕ∞) ≤ d := by
  induction d using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h.symm (WithBot.natCast_ne_bot n)
  | coe e =>
    have h' : ((e + 1 : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := h
    have h3 : e + 1 = (n : ℕ∞) := WithBot.coe_injective h'
    have h4 : (m : ℕ∞) ≤ e := by
      induction e using ENat.recTopCoe with
      | top => exact le_top
      | coe j =>
        have h5 : j + 1 = n := by exact_mod_cast h3
        exact_mod_cast (by omega : m ≤ j)
    have h5 : ((m : ℕ∞) : WithBot ℕ∞) ≤ (e : WithBot ℕ∞) := WithBot.coe_le_coe.2 h4
    exact h5

theorem criterion (t : B) (ht0 : t ∈ nonZeroDivisors B) (ht1 : t ∈ maximalIdeal B) :
    IsRegularLocalRing (B ⧸ Ideal.span {t}) ↔
      IsRegularLocalRing B ∧ t ∉ maximalIdeal B ^ 2 := by
  haveI := quot_local ht1
  have hdim : ringKrullDim (B ⧸ Ideal.span {t}) + 1 = ringKrullDim B :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors ht0 ht1
  constructor
  · intro h
    have h1 : ((maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (B ⧸ Ideal.span {t}) := h.spanFinrank_maximalIdeal
    refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le B ?_, fun hsq => ?_⟩
    · rw [← hdim, ← h1]
      exact_mod_cast rank_le_succ (t := t)
    · have h2 := rank_le_of_sq hsq
      have h3 : ringKrullDim B ≤ ((maximalIdeal B).spanFinrank : WithBot ℕ∞) :=
        ringKrullDim_le_spanFinrank_maximalIdeal B
      rw [← hdim, ← h1] at h3
      have h4 : (maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank + 1 ≤
          (maximalIdeal B).spanFinrank := by exact_mod_cast h3
      omega
  · rintro ⟨h, hsq⟩
    have h1 : ((maximalIdeal B).spanFinrank : WithBot ℕ∞) = ringKrullDim B :=
      h.spanFinrank_maximalIdeal
    have h2 := rank_succ_le ht1 hsq
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
    rw [← h1] at hdim
    exact cast_step _ _ _ hdim h2

end Crit

/-! ### the first example -/

section Ex1

variable (k : Type) [Field k]

/-- `Y ↦ T U` -/
noncomputable def cc : S2 k := inn k * X

theorem cc_dvd : (X : S2 k) ∣ cc k := Dvd.intro_left _ rfl

/-- `X ↦ U ^ 2`, `Y ↦ T U`. -/
noncomputable def phi : PowerSeries2 k →+* S2 k :=
  (ev (cc k) (cc_dvd k)).comp (PowerSeries.map (dbl : S2 k →+* S2 k))

theorem phi_C (p : S2 k) : phi k (C p) = dbl p := by
  show ev (cc k) (cc_dvd k) (PowerSeries.map (dbl : S2 k →+* S2 k) (C p)) = dbl p
  rw [map_C, ev_C]

theorem phi_X : phi k X = cc k := by
  show ev (cc k) (cc_dvd k) (PowerSeries.map (dbl : S2 k →+* S2 k) X) = cc k
  rw [map_X, ev_X]

theorem phi_t : phi k (unifT k) = inn k := by
  unfold unifT
  rw [phi_C]
  exact dbl_C _

/-- the relation -/
noncomputable def rel1 : PowerSeries2 k := varY k ^ 2 - unifT k ^ 2 * varX k

theorem phi_rel1 : phi k (rel1 k) = 0 := by
  unfold rel1
  rw [map_sub, map_mul, map_pow, map_pow, phi_t]
  unfold varX varY
  rw [phi_X, phi_C, dbl_X]
  unfold cc
  ring

theorem div1 (f : PowerSeries2 k) :
    ∃ (p q : S2 k) (h : PowerSeries2 k), f = C p + C q * X + rel1 k * h := by
  obtain ⟨E, Od, hf⟩ := parity f
  have hd : (X : S2 k) ∣ inn k ^ 2 * X := Dvd.intro_left _ rfl
  obtain ⟨p, h1, hE⟩ := ev_exists hd E
  obtain ⟨q, h2, hO⟩ := ev_exists hd Od
  refine ⟨p, q, dbl h1 + X * dbl h2, ?_⟩
  have hr : rel1 k = X ^ 2 - C (inn k ^ 2 * X) := by
    unfold rel1 varX varY unifT inn
    rw [map_mul, map_pow]
  rw [hf, hE, hO, dbl_div, dbl_div, hr]
  ring

theorem phi_ker (f : PowerSeries2 k) (hf : phi k f = 0) : f ∈ Ideal.span {rel1 k} := by
  obtain ⟨p, q, h, e⟩ := div1 k f
  have e1 : dbl p + inn k * (X * dbl q) = 0 := by
    rw [← hf, e, map_add, map_add, map_mul, map_mul, phi_C, phi_C, phi_X, phi_rel1]
    unfold cc
    ring
  have hp : p = 0 := by
    refine PowerSeries.ext fun m => ?_
    have h1 := congrArg (coeff (2 * m)) e1
    unfold inn at h1
    rw [map_add, coeff_C_mul, coeff_Xdbl_even, coeff_dbl_even, mul_zero, add_zero, map_zero] at h1
    rw [h1, map_zero]
  have hq : q = 0 := by
    refine PowerSeries.ext fun m => ?_
    have h1 := congrArg (coeff (2 * m + 1)) e1
    unfold inn at h1
    rw [map_add, coeff_C_mul, coeff_Xdbl_odd, coeff_dbl_odd, zero_add, map_zero] at h1
    rw [map_zero]
    exact (mul_eq_zero.1 h1).resolve_left X_ne_zero
  refine Ideal.mem_span_singleton.2 ⟨h, ?_⟩
  rw [e, hp, hq, map_zero, zero_mul, zero_add, zero_add]

/-- the embedding of `A₁` into its normalization -/
noncomputable def i1 : RingEx1 k →+* S2 k :=
  Ideal.Quotient.lift (Ideal.span {varY k ^ 2 - unifT k ^ 2 * varX k}) (phi k) (by
    intro a ha
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 ha
    have h : phi k (varY k ^ 2 - unifT k ^ 2 * varX k) = 0 := phi_rel1 k
    rw [map_mul, h, zero_mul])

theorem i1_mk (f : PowerSeries2 k) : i1 k (Ideal.Quotient.mk _ f) = phi k f := rfl

theorem i1_inj : Function.Injective (i1 k) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [i1_mk] at ha
  exact Ideal.Quotient.eq_zero_iff_mem.2 (phi_ker k f ha)

theorem i1_t : i1 k (t1 k) = inn k := phi_t k

theorem i1_div (s : S2 k) : ∃ a, i1 k a = i1 k (t1 k) * s := by
  obtain ⟨p, q, hs⟩ := parity s
  refine ⟨Ideal.Quotient.mk _ (unifT k * C p + C q * X), ?_⟩
  rw [i1_mk, i1_t, map_add, map_mul, map_mul, phi_t, phi_C, phi_C, phi_X, hs]
  unfold cc
  ring

theorem i1_int (s : S2 k) : (i1 k).IsIntegralElem s := by
  obtain ⟨p, q, hs⟩ := parity s
  have h1 : ∀ p : S2 k, (i1 k).IsIntegralElem (dbl p) := by
    intro p
    have h2 := (i1 k).isIntegralElem_map (x := Ideal.Quotient.mk _ (C p))
    rwa [i1_mk, phi_C] at h2
  have h3 : (i1 k).IsIntegralElem (X : S2 k) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (Ideal.Quotient.mk _ (varX k)),
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, i1_mk]
    unfold varX
    rw [phi_C, dbl_X, sub_self]
  rw [hs]
  exact RingHom.IsIntegralElem.add _ (h1 p) (RingHom.IsIntegralElem.mul _ h3 (h1 q))

theorem part2 : IsDiscreteValuationRing (BaseDVR k) ∧ IsDomain (RingEx1 k) ∧
    t1 k ∈ nonZeroDivisors (RingEx1 k) ∧ Nonempty (NormEx1 k ≃+* PowerSeries (BaseDVR k)) ∧
    IsRegularLocalRing (SpecialFiberEx1 k) ∧
    Nonempty (SpecialFiberEx1 k ≃+* PowerSeries k) := by
  have hdom : IsDomain (RingEx1 k) := (i1_inj k).isDomain (i1 k)
  have hne : i1 k (t1 k) ≠ 0 := by
    rw [i1_t]
    exact inn_ne k
  have ht : t1 k ≠ 0 := by
    intro h
    exact hne (by rw [h, map_zero])
  obtain ⟨e, he⟩ := norm_equiv (i1 k) (i1_inj k) (t1 k) hne (i1_div k) (i1_int k)
    (by rw [i1_t]; exact divClosed_prime (inn_prime k))
  obtain ⟨e2⟩ := fibre_equiv e (algebraMap (RingEx1 k) (NormEx1 k) (t1 k)) (inn k)
    ((he (t1 k)).trans (i1_t k))
  obtain ⟨e3⟩ := inn_quot k
  have e4 : SpecialFiberEx1 k ≃+* PowerSeries k := e2.trans e3
  refine ⟨inferInstance, hdom, mem_nonZeroDivisors_of_ne_zero ht, ⟨e⟩, ?_, ⟨e4⟩⟩
  exact IsRegularLocalRing.of_ringEquiv e4.symm

end Ex1

/-! ### the second example -/

section Ex2

variable (k : Type) [Field k]

/-- the relation -/
noncomputable def rel2 : PowerSeries2 k := varX k * varY k - unifT k

variable {k}

theorem rel2_mul (h : PowerSeries2 k) :
    rel2 k * h = C (X : S2 k) * (X * h) - C (C X : S2 k) * h := by
  unfold rel2 varX varY unifT
  ring

theorem r1 (h : PowerSeries2 k) (i a : ℕ) :
    coeff (i + 1) (coeff a (coeff 0 (rel2 k * h))) = -coeff i (coeff a (coeff 0 h)) := by
  rw [rel2_mul, map_sub, coeff_C_mul, coeff_C_mul, coeff_zero_X_mul, mul_zero, zero_sub, map_neg,
    coeff_C_mul, map_neg, coeff_succ_X_mul]

theorem r2 (h : PowerSeries2 k) (i b : ℕ) :
    coeff (i + 1) (coeff 0 (coeff (b + 1) (rel2 k * h))) =
      -coeff i (coeff 0 (coeff (b + 1) h)) := by
  rw [rel2_mul, map_sub, coeff_C_mul, coeff_C_mul, map_sub, coeff_zero_X_mul, zero_sub,
    coeff_C_mul, map_neg, coeff_succ_X_mul]

theorem r3 (h : PowerSeries2 k) (i a b : ℕ) :
    coeff (i + 1) (coeff (a + 1) (coeff (b + 1) (rel2 k * h))) =
      coeff (i + 1) (coeff a (coeff b h)) - coeff i (coeff (a + 1) (coeff (b + 1) h)) := by
  rw [rel2_mul, map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, map_sub, coeff_succ_X_mul,
    coeff_C_mul, map_sub, coeff_succ_X_mul]

theorem z1 (h : PowerSeries2 k) (a : ℕ) : coeff 0 (coeff a (coeff 0 (rel2 k * h))) = 0 := by
  rw [rel2_mul, map_sub, coeff_C_mul, coeff_C_mul, coeff_zero_X_mul, mul_zero, zero_sub, map_neg,
    coeff_C_mul, map_neg, coeff_zero_X_mul, neg_zero]

theorem z2 (h : PowerSeries2 k) (b : ℕ) :
    coeff 0 (coeff 0 (coeff (b + 1) (rel2 k * h))) = 0 := by
  rw [rel2_mul, map_sub, coeff_C_mul, coeff_C_mul, map_sub, coeff_zero_X_mul, zero_sub,
    coeff_C_mul, map_neg, coeff_zero_X_mul, neg_zero]

theorem z3 (h : PowerSeries2 k) (a b : ℕ) :
    coeff 0 (coeff (a + 1) (coeff (b + 1) (rel2 k * h))) = coeff 0 (coeff a (coeff b h)) := by
  rw [rel2_mul, map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, map_sub, coeff_succ_X_mul,
    coeff_C_mul, map_sub, coeff_zero_X_mul, sub_zero]

/-- the constant-in-`T` section -/
noncomputable def sec : S2 k →+* PowerSeries2 k :=
  PowerSeries.map (PowerSeries.map (C : k →+* PowerSeries k))

theorem sec_coeff (g : S2 k) (i a b : ℕ) :
    coeff i (coeff a (coeff b (sec g))) = if i = 0 then coeff a (coeff b g) else 0 := by
  unfold sec
  rw [coeff_map, coeff_map, coeff_C]

/-- the diagonal sums -/
def diag (F : ℕ → ℕ → ℕ → k) : ℕ → ℕ → ℕ → k
  | i, 0, b => F i 0 b
  | i, a + 1, 0 => F i (a + 1) 0
  | i, a + 1, b + 1 => F i (a + 1) (b + 1) + diag F (i + 1) a b

theorem diag_zero_left (F : ℕ → ℕ → ℕ → k) (i b : ℕ) : diag F i 0 b = F i 0 b := by
  simp only [diag]

theorem diag_zero_right (F : ℕ → ℕ → ℕ → k) (i a : ℕ) : diag F i a 0 = F i a 0 := by
  cases a <;> simp only [diag]

theorem diag_succ (F : ℕ → ℕ → ℕ → k) (i a b : ℕ) :
    diag F i (a + 1) (b + 1) = F i (a + 1) (b + 1) + diag F (i + 1) a b := by
  simp only [diag]

variable (k)

theorem theta_bij : Function.Bijective
    ((Ideal.Quotient.mk (Ideal.span {varX k * varY k - unifT k})).comp (sec (k := k))) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
    have h1 : sec g ∈ Ideal.span {varX k * varY k - unifT k} := Ideal.Quotient.eq_zero_iff_mem.1 hg
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.1 h1
    have hh' : sec g = rel2 k * h := hh
    have hs : ∀ i a b, coeff (i + 1) (coeff a (coeff b (rel2 k * h))) = 0 := by
      intro i a b
      rw [← hh', sec_coeff, if_neg (Nat.succ_ne_zero i)]
    have hz : ∀ a b i, coeff i (coeff a (coeff b h)) = 0 := by
      intro a
      induction a with
      | zero =>
        intro b i
        cases b with
        | zero =>
          have h2 := hs i 0 0
          rw [r1] at h2
          exact neg_eq_zero.1 h2
        | succ b =>
          have h2 := hs i 0 (b + 1)
          rw [r2] at h2
          exact neg_eq_zero.1 h2
      | succ a ih =>
        intro b i
        cases b with
        | zero =>
          have h2 := hs i (a + 1) 0
          rw [r1] at h2
          exact neg_eq_zero.1 h2
        | succ b =>
          have h2 := hs i (a + 1) (b + 1)
          rw [r3, ih b (i + 1), zero_sub] at h2
          exact neg_eq_zero.1 h2
    refine PowerSeries.ext fun b => PowerSeries.ext fun a => ?_
    have h2 : coeff a (coeff b g) = coeff 0 (coeff a (coeff b (rel2 k * h))) := by
      rw [← hh', sec_coeff, if_pos rfl]
    rw [h2, map_zero, map_zero]
    cases b with
    | zero => exact z1 h a
    | succ b =>
      cases a with
      | zero => exact z2 h b
      | succ a =>
        rw [z3]
        exact hz a b 0
  · intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    let F : ℕ → ℕ → ℕ → k := fun i a b => coeff i (coeff a (coeff b f))
    let g : S2 k := PowerSeries.mk fun b => PowerSeries.mk fun a => diag F 0 a b
    let h : PowerSeries2 k := PowerSeries.mk fun b => PowerSeries.mk fun a =>
      PowerSeries.mk fun i => diag F (i + 1) a b
    have hg : ∀ a b, coeff a (coeff b g) = diag F 0 a b := by
      intro a b
      show coeff a (coeff b (PowerSeries.mk fun b => PowerSeries.mk fun a => diag F 0 a b)) = _
      rw [coeff_mk, coeff_mk]
    have hh : ∀ i a b, coeff i (coeff a (coeff b h)) = diag F (i + 1) a b := by
      intro i a b
      show coeff i (coeff a (coeff b (PowerSeries.mk fun b => PowerSeries.mk fun a =>
        PowerSeries.mk fun i => diag F (i + 1) a b))) = _
      rw [coeff_mk, coeff_mk, coeff_mk]
    have key : sec g - f = rel2 k * h := by
      refine PowerSeries.ext fun b => PowerSeries.ext fun a => PowerSeries.ext fun i => ?_
      rw [map_sub, map_sub, map_sub, sec_coeff]
      have hF : coeff i (coeff a (coeff b f)) = F i a b := rfl
      rw [hF]
      cases i with
      | zero =>
        rw [if_pos rfl, hg]
        cases b with
        | zero => rw [z1, diag_zero_right, sub_self]
        | succ b =>
          cases a with
          | zero => rw [z2, diag_zero_left, sub_self]
          | succ a =>
            rw [z3, hh, diag_succ]
            ring
      | succ i =>
        rw [if_neg (Nat.succ_ne_zero i), zero_sub]
        cases b with
        | zero => rw [r1, hh, diag_zero_right]
        | succ b =>
          cases a with
          | zero => rw [r2, hh, diag_zero_left]
          | succ a =>
            rw [r3, hh, hh, diag_succ F (i + 1) a b]
            ring
    refine ⟨g, ?_⟩
    show Ideal.Quotient.mk _ (sec g) = Ideal.Quotient.mk _ f
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨h, key⟩)

/-- `k[[X]][[Y]]` is `A₂`. -/
noncomputable def theta : S2 k ≃+* RingEx2 k := RingEquiv.ofBijective _ (theta_bij k)

theorem theta_t : theta k (inn k * X) = t2 k := by
  show Ideal.Quotient.mk (Ideal.span {varX k * varY k - unifT k}) (sec (inn k * X)) =
    Ideal.Quotient.mk _ (unifT k)
  have e : sec (inn k * X) = varX k * varY k := by
    unfold sec inn varX varY
    rw [map_mul, map_C, map_X, map_X]
  rw [e]
  exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)

theorem part3 : IsDomain (RingEx2 k) ∧ t2 k ∈ nonZeroDivisors (RingEx2 k) ∧
    Nonempty (NormEx2 k ≃+* PowerSeries (PowerSeries k)) ∧ ¬ IsDomain (SpecialFiberEx2 k) ∧
    ¬ IsRegularLocalRing (SpecialFiberEx2 k) := by
  let i2 : RingEx2 k →+* S2 k := ((theta k).symm : RingEx2 k →+* S2 k)
  have hinj : Function.Injective i2 := (theta k).symm.injective
  have hsurj : Function.Surjective i2 := (theta k).symm.surjective
  have hdom : IsDomain (RingEx2 k) := hinj.isDomain i2
  have hit : i2 (t2 k) = inn k * X := by
    show (theta k).symm (t2 k) = inn k * X
    rw [← theta_t, RingEquiv.symm_apply_apply]
  have hXne : (X : S2 k) ≠ 0 := X_ne_zero
  have hne' : inn k * X ≠ 0 := mul_ne_zero (inn_ne k) hXne
  have hne : i2 (t2 k) ≠ 0 := by
    rw [hit]
    exact hne'
  have ht : t2 k ≠ 0 := by
    intro h
    exact hne (by rw [h, map_zero])
  obtain ⟨e, he⟩ := norm_equiv i2 hinj (t2 k) hne (fun s => hsurj _)
    (fun s => by
      obtain ⟨a, rfl⟩ := hsurj s
      exact i2.isIntegralElem_map)
    (by rw [hit]; exact divClosed_mul (divClosed_prime (inn_prime k)) (divClosed_prime X_prime))
  obtain ⟨e2⟩ := fibre_equiv e (algebraMap (RingEx2 k) (NormEx2 k) (t2 k)) (inn k * X)
    ((he (t2 k)).trans hit)
  have e3 : SpecialFiberEx2 k ≃+* (S2 k ⧸ Ideal.span {inn k * X}) := e2
  refine ⟨hdom, mem_nonZeroDivisors_of_ne_zero ht, ⟨e⟩, fun hD => ?_, fun hR => ?_⟩
  · have hD' : IsDomain (S2 k ⧸ Ideal.span {inn k * X}) :=
      e3.symm.injective.isDomain e3.symm
    have h1 : Ideal.Quotient.mk (Ideal.span {inn k * X}) (inn k) *
        Ideal.Quotient.mk (Ideal.span {inn k * X}) (X : S2 k) = 0 := by
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)
      have h3 : inn k * 1 = inn k * (X * u) := by
        rw [mul_one, ← mul_assoc]
        exact hu
      exact X_prime.not_isUnit (IsUnit.of_mul_eq_one u (mul_left_cancel₀ (inn_ne k) h3).symm)
    · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)
      have h3 : (X : S2 k) * 1 = X * (inn k * u) := by
        rw [mul_one]
        refine hu.trans ?_
        ring
      exact (inn_prime k).not_isUnit
        (IsUnit.of_mul_eq_one u (mul_left_cancel₀ hXne h3).symm)
  · haveI := hR
    have hR' : IsRegularLocalRing (S2 k ⧸ Ideal.span {inn k * X}) :=
      IsRegularLocalRing.of_ringEquiv (R := SpecialFiberEx2 k) e3
    have hm1 : inn k ∈ IsLocalRing.maximalIdeal (S2 k) :=
      (IsLocalRing.mem_maximalIdeal _).2 (inn_prime k).not_isUnit
    have hm2 : (X : S2 k) ∈ IsLocalRing.maximalIdeal (S2 k) :=
      (IsLocalRing.mem_maximalIdeal _).2 X_prime.not_isUnit
    have h1 := ((criterion (inn k * X) (mem_nonZeroDivisors_of_ne_zero hne')
      (Ideal.mul_mem_left _ _ hm2)).1 hR').2
    apply h1
    rw [pow_two]
    exact Ideal.mul_mem_mul hm1 hm2

end Ex2

end OMA.NormRF

theorem OMA.solution : type_of% @OMA.S_mo_71956.main :=
  ⟨fun _ _ _ _ t h0 h1 => OMA.NormRF.criterion t h0 h1, fun k _ => OMA.NormRF.part2 k,
    fun k _ => OMA.NormRF.part3 k⟩
