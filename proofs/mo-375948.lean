import OMAStatements.S_mo_375948

namespace D265S

open OMA.S_mo_375948 Polynomial

/-- The generic monic polynomial with prescribed lower coefficients. -/
noncomputable def gpo {S : Type*} [CommRing S] (n : ℕ) (c : Fin n → S) : S[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

theorem gp_monic {S : Type*} [CommRing S] (n : ℕ) (c : Fin n → S) : (gpo n c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt c)

theorem gp_natDegree {S : Type*} [CommRing S] [Nontrivial S] (n : ℕ) (c : Fin n → S) :
    (gpo n c).natDegree = n := by
  unfold gpo
  apply natDegree_eq_of_degree_eq_some
  rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt c

theorem gp_map {S S' : Type*} [CommRing S] [CommRing S'] (φ : S →+* S') (n : ℕ)
    (c : Fin n → S) : (gpo n c).map φ = gpo n (fun i => φ (c i)) := by
  unfold gpo
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]

theorem gp_coeff {S : Type*} [CommRing S] (n : ℕ) (c : Fin n → S) (k : ℕ) (hk : k < n) :
    (gpo n c).coeff k = c ⟨k, hk⟩ := by
  unfold gpo
  rw [coeff_add, coeff_X_pow, if_neg (show k ≠ n by omega), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · exact if_pos rfl
  · intro j _ hj
    exact if_neg (fun h => hj (Fin.ext h.symm))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem monic_eq_gpo {S : Type*} [CommRing S] (p : S[X]) (hp : p.Monic) (n : ℕ)
    (hn : p.natDegree = n) : p = gpo n (fun i => p.coeff i) := by
  conv_lhs => rw [hp.as_sum, hn]
  unfold gpo
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) n).symm

theorem univ_eq (R : Type) [CommRing R] (n : ℕ) :
    univSpecPoly R n = gpo n (fun i => MvPolynomial.X i) := rfl

theorem eval_eq {R : Type} [CommRing R] {n : ℕ} (s : Fin n → R) :
    evalSpecPoly s = gpo n s := rfl

theorem left_eq (R : Type) [CommRing R] (a b : ℕ) :
    leftFactorPoly R a b = gpo a (fun i => MvPolynomial.X (Sum.inl i)) := rfl

theorem right_eq (R : Type) [CommRing R] (a b : ℕ) :
    rightFactorPoly R a b = gpo b (fun j => MvPolynomial.X (Sum.inr j)) := rfl

theorem left_monic (R : Type) [CommRing R] (a b : ℕ) : (leftFactorPoly R a b).Monic := by
  rw [left_eq]; exact gp_monic _ _

theorem right_monic (R : Type) [CommRing R] (a b : ℕ) : (rightFactorPoly R a b).Monic := by
  rw [right_eq]; exact gp_monic _ _

theorem prod_monic (R : Type) [CommRing R] (a b : ℕ) :
    (leftFactorPoly R a b * rightFactorPoly R a b).Monic :=
  (left_monic R a b).mul (right_monic R a b)

theorem key_F (R : Type) [CommRing R] (a b : ℕ) :
    (univSpecPoly R (a + b)).map (factorRingHom R a b) =
      leftFactorPoly R a b * rightFactorPoly R a b := by
  nontriviality (MvPolynomial (Fin a ⊕ Fin b) R)
  have hdeg : (leftFactorPoly R a b * rightFactorPoly R a b).natDegree = a + b := by
    rw [(left_monic R a b).natDegree_mul (right_monic R a b), left_eq, right_eq, gp_natDegree,
      gp_natDegree]
  conv_rhs => rw [monic_eq_gpo _ (prod_monic R a b) (a + b) hdeg]
  rw [univ_eq, gp_map]
  congr 1
  funext k
  show (MvPolynomial.aeval (fun k : Fin (a + b) =>
    (leftFactorPoly R a b * rightFactorPoly R a b).coeff k.1)) (MvPolynomial.X k) = _
  exact MvPolynomial.aeval_X _ _

theorem key_E (R : Type) [CommRing R] {a b n : ℕ} (h : a + b = n) :
    (univSpecPoly R n).map (factorRingHomEq R h) =
      leftFactorPoly R a b * rightFactorPoly R a b := by
  subst h
  rw [← key_F R a b]
  unfold factorRingHomEq
  rw [← Polynomial.map_map]
  congr 1
  rw [univ_eq, gp_map]
  congr 1
  funext i
  exact MvPolynomial.rename_X _ _

theorem integral_of (R : Type) [CommRing R] (n a b : ℕ)
    (F : MvPolynomial (Fin n) R →+* MvPolynomial (Fin a ⊕ Fin b) R)
    (hC : ∀ r, F (MvPolynomial.C r) = MvPolynomial.C r)
    (hmap : (univSpecPoly R n).map F = leftFactorPoly R a b * rightFactorPoly R a b) :
    F.IsIntegral := by
  letI : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin a ⊕ Fin b) R) := F.toAlgebra
  have hu : (univSpecPoly R n).Monic := by rw [univ_eq]; exact gp_monic _ _
  have hX : ∀ v : Fin a ⊕ Fin b,
      IsIntegral (MvPolynomial (Fin n) R) (MvPolynomial.X v : MvPolynomial (Fin a ⊕ Fin b) R) := by
    rintro (i | j)
    · have h1 := Polynomial.isIntegral_coeff_of_dvd (univSpecPoly R n) (leftFactorPoly R a b)
        hu (left_monic R a b) (Dvd.intro _ hmap.symm) i
      rwa [left_eq, gp_coeff a _ i.1 i.isLt] at h1
    · have h1 := Polynomial.isIntegral_coeff_of_dvd (univSpecPoly R n) (rightFactorPoly R a b)
        hu (right_monic R a b) (Dvd.intro_left _ hmap.symm) j
      rwa [right_eq, gp_coeff b _ j.1 j.isLt] at h1
  intro x
  show IsIntegral (MvPolynomial (Fin n) R) x
  induction x using MvPolynomial.induction_on with
  | C r =>
    have h2 : IsIntegral (MvPolynomial (Fin n) R) (F (MvPolynomial.C r)) := isIntegral_algebraMap
    rwa [hC] at h2
  | add p q hp hq => exact hp.add hq
  | mul_X p v hp => exact hp.mul (hX v)

theorem factor_C (R : Type) [CommRing R] (a b : ℕ) (r : R) :
    factorRingHom R a b (MvPolynomial.C r) = MvPolynomial.C r := by
  show MvPolynomial.aeval _ (MvPolynomial.C r) = _
  exact MvPolynomial.aeval_C _ r

theorem factorEq_C (R : Type) [CommRing R] {a b n : ℕ} (h : a + b = n) (r : R) :
    factorRingHomEq R h (MvPolynomial.C r) = MvPolynomial.C r := by
  show factorRingHom R a b (MvPolynomial.rename _ (MvPolynomial.C r)) = _
  rw [MvPolynomial.rename_C, factor_C]

theorem intE (R : Type) [CommRing R] {a b n : ℕ} (h : a + b = n) :
    (factorRingHomEq R h).IsIntegral :=
  integral_of R n a b _ (factorEq_C R h) (key_E R h)

theorem part1 (R : Type) [CommRing R] (a b : ℕ) :
    (factorRingHom R a b).IsIntegral ∧ IsClosedMap (PrimeSpectrum.comap (factorRingHom R a b)) := by
  have hI := integral_of R (a + b) a b _ (factor_C R a b) (key_F R a b)
  exact ⟨hI, PrimeSpectrum.isClosedMap_comap_of_isIntegral _ hI⟩

theorem fin_idx (n : ℕ) : Finite { a : ℕ // 1 ≤ a ∧ a < n } :=
  Finite.of_injective (fun a : { a : ℕ // 1 ≤ a ∧ a < n } => (⟨a.1, a.2.2⟩ : Fin n)) (by
    intro x y hxy
    apply Subtype.ext
    have := congrArg Fin.val hxy
    exact this)

theorem part2 (R : Type) [CommRing R] (n : ℕ) :
    IsOpen (reducibleLocus R n)ᶜ ∧
      ∀ (B : Type) [CommRing B] (ψ : MvPolynomial (Fin n) R →+* B),
        IsOpen ((PrimeSpectrum.comap ψ) ⁻¹' (reducibleLocus R n)ᶜ) := by
  have hcl : IsClosed (reducibleLocus R n) := by
    haveI := fin_idx n
    unfold reducibleLocus
    exact isClosed_iUnion_of_finite fun a =>
      (PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (intE R _)).isClosed_range
  refine ⟨hcl.isOpen_compl, fun B _ ψ => ?_⟩
  exact (PrimeSpectrum.continuous_comap ψ).isOpen_preimage _ hcl.isOpen_compl

theorem part3a (R K : Type) [CommRing R] [Field K] (n : ℕ)
    (φ : MvPolynomial (Fin n) R →+* K) (f g : Polynomial K) (hf : f.Monic) (hg : g.Monic)
    (hf1 : 1 ≤ f.natDegree) (hg1 : 1 ≤ g.natDegree) (hfg : (univSpecPoly R n).map φ = f * g) :
    PrimeSpectrum.comap φ ⟨⊥, Ideal.isPrime_bot⟩ ∈ reducibleLocus R n := by
  have hdeg : f.natDegree + g.natDegree = n := by
    rw [← hf.natDegree_mul hg, ← hfg, univ_eq, gp_map, gp_natDegree]
  have ha : 1 ≤ f.natDegree ∧ f.natDegree < n := ⟨hf1, by omega⟩
  unfold reducibleLocus
  refine Set.mem_iUnion.mpr ⟨⟨f.natDegree, ha⟩, ?_⟩
  have h := Nat.add_sub_of_le (Nat.le_of_lt ha.2)
  let ψ : MvPolynomial (Fin f.natDegree ⊕ Fin (n - f.natDegree)) R →+* K :=
    MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C)
      (Sum.elim (fun i : Fin f.natDegree => f.coeff i) (fun j : Fin (n - f.natDegree) => g.coeff j))
  have hgd : g.natDegree = n - f.natDegree := by omega
  have hL : (leftFactorPoly R f.natDegree (n - f.natDegree)).map ψ = f := by
    rw [left_eq, gp_map]
    conv_rhs => rw [monic_eq_gpo f hf f.natDegree rfl]
    congr 1
    funext i
    exact MvPolynomial.eval₂Hom_X' (φ.comp MvPolynomial.C)
      (Sum.elim (fun i : Fin f.natDegree => f.coeff i) (fun j : Fin (n - f.natDegree) => g.coeff j))
      (Sum.inl i)
  have hR : (rightFactorPoly R f.natDegree (n - f.natDegree)).map ψ = g := by
    rw [right_eq, gp_map]
    conv_rhs => rw [monic_eq_gpo g hg (n - f.natDegree) hgd]
    congr 1
    funext j
    exact MvPolynomial.eval₂Hom_X' (φ.comp MvPolynomial.C)
      (Sum.elim (fun i : Fin f.natDegree => f.coeff i) (fun j : Fin (n - f.natDegree) => g.coeff j))
      (Sum.inr j)
  have hcomp : ψ.comp (factorRingHomEq R h) = φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, factorEq_C]
      exact MvPolynomial.eval₂Hom_C _ _ _
    · intro k
      rw [RingHom.comp_apply]
      have e1 : factorRingHomEq R h (MvPolynomial.X k) =
          ((univSpecPoly R n).map (factorRingHomEq R h)).coeff k := by
        rw [Polynomial.coeff_map, univ_eq, gp_coeff n _ k.1 k.isLt] <;> rfl
      rw [e1, key_E, ← Polynomial.coeff_map, Polynomial.map_mul, hL, hR, ← hfg,
        Polynomial.coeff_map, univ_eq, gp_coeff n _ k.1 k.isLt] <;> rfl
  refine ⟨PrimeSpectrum.comap ψ ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, hcomp]

theorem part3b (R : Type) [CommRing R] (n : ℕ) (x : PrimeSpectrum (MvPolynomial (Fin n) R))
    (hx : x ∈ reducibleLocus R n) :
    ∃ (a b : ℕ) (h : a + b = n) (y : PrimeSpectrum (MvPolynomial (Fin a ⊕ Fin b) R)),
      1 ≤ a ∧ 1 ≤ b ∧ PrimeSpectrum.comap (factorRingHomEq R h) y = x ∧
      (univSpecPoly R n).map (factorRingHomEq R h) =
        leftFactorPoly R a b * rightFactorPoly R a b := by
  unfold reducibleLocus at hx
  obtain ⟨⟨a, ha1, ha2⟩, y, hy⟩ := Set.mem_iUnion.mp hx
  exact ⟨a, n - a, _, y, ha1, by omega, hy, key_E R _⟩

theorem cover_integral (R : Type) [CommRing R] (n : ℕ) : (specCoverHom R n).IsIntegral := by
  have hu : (univSpecPoly R n).Monic := by rw [univ_eq]; exact gp_monic _ _
  first
  | (haveI := hu.finite_quotient
     exact algebraMap_isIntegral_iff.mpr inferInstance)
  | (intro x
     obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
     have hroot : (specCoverHom R n).IsIntegralElem
         (Ideal.Quotient.mk (Ideal.span ({univSpecPoly R n} : Set _))
           (X : (MvPolynomial (Fin n) R)[X])) := by
       refine ⟨univSpecPoly R n, hu, ?_⟩
       have e : (univSpecPoly R n).eval₂ (specCoverHom R n)
           (Ideal.Quotient.mk (Ideal.span ({univSpecPoly R n} : Set _)) X) =
           Ideal.Quotient.mk (Ideal.span ({univSpecPoly R n} : Set _)) (univSpecPoly R n) := by
         rw [show specCoverHom R n =
             (Ideal.Quotient.mk (Ideal.span ({univSpecPoly R n} : Set _))).comp
               (algebraMap (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)[X]) from rfl,
           Polynomial.algebraMap_eq, ← Polynomial.hom_eval₂, Polynomial.eval₂_C_X]
       rw [e, Ideal.Quotient.eq_zero_iff_mem]
       exact Ideal.subset_span (Set.mem_singleton _)
     induction q using Polynomial.induction_on with
     | C a => exact RingHom.isIntegralElem_map (specCoverHom R n) (x := a)
     | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add _ hp hq
     | monomial k a hk =>
       rw [pow_succ, ← mul_assoc, map_mul]
       exact RingHom.IsIntegralElem.mul _ hk hroot)

theorem gen_int {A Q : Type} [CommRing A] [CommRing Q] (f : A →+* Q) (g : A[X] →+* Q)
    (hg : ∀ a, g (C a) = f a) (hsurj : Function.Surjective g) (P : A[X]) (hP : P.Monic)
    (hr : P.eval₂ f (g X) = 0) : f.IsIntegral := by
  intro x
  obtain ⟨q, rfl⟩ := hsurj x
  induction q using Polynomial.induction_on with
  | C a => rw [hg]; exact RingHom.isIntegralElem_map f
  | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add _ hp hq
  | monomial k a hk =>
    rw [pow_succ, ← mul_assoc, map_mul]
    exact RingHom.IsIntegralElem.mul _ hk ⟨P, hP, hr⟩

theorem gen_closed {A Q : Type} [CommRing A] [CommRing Q] (f : A →+* Q) (g : A[X] →+* Q)
    (hg : ∀ a, g (C a) = f a) (hsurj : Function.Surjective g) (P : A[X]) (hP : P.Monic)
    (hr : P.eval₂ f (g X) = 0) : IsClosedMap (PrimeSpectrum.comap f) :=
  PrimeSpectrum.isClosedMap_comap_of_isIntegral f (gen_int f g hg hsurj P hP hr)

theorem part4 (R : Type) [CommRing R] (n : ℕ) :
    (specCoverHom R n).IsIntegral ∧
      IsClosedMap (PrimeSpectrum.comap (R := MvPolynomial (Fin n) R) (S := SpecCurveRing R n)
        (specCoverHom R n)) ∧
      (∀ (I : Ideal (SpecCurveRing R n)),
        IsOpen ((PrimeSpectrum.comap (R := MvPolynomial (Fin n) R) (S := SpecCurveRing R n)
          (specCoverHom R n)) '' PrimeSpectrum.zeroLocus (I : Set (SpecCurveRing R n)))ᶜ) ∧
      IsOpen ((PrimeSpectrum.comap (R := MvPolynomial (Fin n) R) (S := SpecCurveRing R n)
        (specCoverHom R n)) ''
        PrimeSpectrum.zeroLocus
          ({Ideal.Quotient.mk _ (Polynomial.derivative (univSpecPoly R n))} :
            Set (SpecCurveRing R n)))ᶜ := by
  have hI := cover_integral R n
  have hu : (univSpecPoly R n).Monic := by rw [univ_eq]; exact gp_monic _ _
  have hc0 := gen_closed (specCoverHom R n) (Ideal.Quotient.mk _) (fun a => rfl)
    Ideal.Quotient.mk_surjective (univSpecPoly R n) hu (by
      rw [show specCoverHom R n =
          (Ideal.Quotient.mk (Ideal.span ({univSpecPoly R n} : Set _))).comp
            (algebraMap (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)[X]) from rfl,
        Polynomial.algebraMap_eq, ← Polynomial.hom_eval₂, Polynomial.eval₂_C_X,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _))
  have hc : IsClosedMap (PrimeSpectrum.comap (R := MvPolynomial (Fin n) R)
      (S := SpecCurveRing R n) (specCoverHom R n)) := by
    first
    | exact hc0
    | convert hc0 using 2
  exact ⟨hI, hc, fun I => (hc _ (PrimeSpectrum.isClosed_zeroLocus _)).isOpen_compl,
    (hc _ (PrimeSpectrum.isClosed_zeroLocus _)).isOpen_compl⟩

theorem part5a (k : Type) [CommRing k] (n : ℕ) (s : Fin n → Polynomial k) (z₀ x₀ : k)
    (h : (evalSpecPoly (fun i => (s i).eval z₀)).eval x₀ = 0 →
      (Polynomial.derivative (evalSpecPoly (fun i => (s i).eval z₀))).eval x₀ ≠ 0) :
    isSmoothAt s z₀ x₀ := fun h0 => Or.inl (h h0)

theorem cyc_eq (k : Type) [Field k] (n : ℕ) (hn : 1 ≤ n) (c : k) :
    ∑ i : Fin n, C (if i.1 = 0 then c else 0) * (X : k[X]) ^ (i : ℕ) = C c := by
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
  · simp
  · intro j _ hj
    have : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem part5b (k : Type) [Field k] (n : ℕ) (hnchar : (n : k) ≠ 0) (s₀ : Polynomial k)
    (hs : ∀ z₀ : k, s₀.eval z₀ = 0 → (Polynomial.derivative s₀).eval z₀ ≠ 0) (z₀ x₀ : k) :
    isSmoothAt (fun i : Fin n => if i.1 = 0 then s₀ else 0) z₀ x₀ := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h => hnchar (by rw [h, Nat.cast_zero]))
  have hpoly : evalSpecPoly (fun i : Fin n => ((if i.1 = 0 then s₀ else 0 : k[X])).eval z₀) =
      X ^ n + C (s₀.eval z₀) := by
    rw [eval_eq]
    unfold gpo
    congr 1
    rw [← cyc_eq k n hn (s₀.eval z₀)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.1 = 0 <;> simp [h]
  unfold isSmoothAt
  rw [hpoly]
  intro h0
  rw [eval_add, eval_pow, eval_X, eval_C] at h0
  by_cases hx : x₀ = 0
  · right
    subst hx
    rw [zero_pow (show n ≠ 0 by omega), zero_add] at h0
    have hd := hs z₀ h0
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · simpa using hd
    · intro j _ hj
      have : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · left
    rw [derivative_add, derivative_X_pow, derivative_C, add_zero, eval_mul, eval_C, eval_pow,
      eval_X]
    exact mul_ne_zero hnchar (pow_ne_zero _ hx)

/-- Coordinate swap on bivariate polynomials. -/
noncomputable def sw (k : Type) [Field k] : (k[X])[X] →+* (k[X])[X] :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)

theorem sw_C (k : Type) [Field k] (a : k[X]) : sw k (C a) = a.map C :=
  Polynomial.eval₂_C _ _

theorem sw_X (k : Type) [Field k] : sw k X = C X :=
  Polynomial.eval₂_X _ _

theorem sw_map (k : Type) [Field k] (a : k[X]) : sw k (a.map C) = C a := by
  induction a using Polynomial.induction_on with
  | C r => rw [Polynomial.map_C, sw_C, Polynomial.map_C]
  | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, C_add]
  | monomial m r _ =>
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_mul,
      map_pow, sw_X, sw_C, Polynomial.map_C, ← C_pow, ← C_mul]

theorem sw_sw (k : Type) [Field k] (p : (k[X])[X]) : sw k (sw k p) = p := by
  have h : (sw k).comp (sw k) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, sw_C, sw_map, RingHom.id_apply]
    · simp only [RingHom.comp_apply, sw_X, sw_C, Polynomial.map_X, RingHom.id_apply]
  exact congrArg (fun F : (k[X])[X] →+* (k[X])[X] => F p) h

noncomputable def swE (k : Type) [Field k] : (k[X])[X] ≃+* (k[X])[X] where
  toFun := sw k
  invFun := sw k
  left_inv := sw_sw k
  right_inv := sw_sw k
  map_mul' := map_mul (sw k)
  map_add' := map_add (sw k)

theorem irr_t (k : Type) [Field k] (n : ℕ) :
    Irreducible (Polynomial.X ^ n - Polynomial.C (Polynomial.X : Polynomial k)) := by
  rw [← MulEquiv.irreducible_iff (swE k)]
  have e : swE k (Polynomial.X ^ n - Polynomial.C (Polynomial.X : Polynomial k)) =
      -(X - C ((X : k[X]) ^ n)) := by
    show sw k (X ^ n - C X) = _
    rw [map_sub, map_pow, sw_X, sw_C, Polynomial.map_X, ← C_pow, neg_sub]
  rw [e]
  exact ((Associated.refl (X - C ((X : k[X]) ^ n))).neg_right).irreducible (irreducible_X_sub_C _)

theorem not_irr (k : Type) [Field k] [IsAlgClosed k] (p : k[X]) (n : ℕ) (hn : 2 ≤ n)
    (hp : p.degree = n) : ¬ Irreducible p := by
  intro h
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible k h
  rw [hp] at h1
  have h3 : n = 1 := by exact_mod_cast h1
  omega

theorem part6 (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (hn : 2 ≤ n) :
    (∀ s : Fin n → k, ¬ Irreducible (evalSpecPoly s)) ∧
    Irreducible (Polynomial.X ^ n - Polynomial.C (Polynomial.X : Polynomial k)) ∧
    (∀ z₀ : k, ¬ Irreducible ((Polynomial.X : Polynomial k) ^ n - Polynomial.C z₀)) := by
  refine ⟨fun s => ?_, irr_t k n, fun z₀ => ?_⟩
  · refine not_irr k _ n hn ?_
    rw [eval_eq, degree_eq_natDegree (gp_monic n s).ne_zero, gp_natDegree]
  · exact not_irr k _ n hn (degree_X_pow_sub_C (by omega) z₀)

end D265S

theorem OMA.solution : type_of% @OMA.S_mo_375948.main := by
  refine ⟨fun R _ a b => D265S.part1 R a b, fun R _ n => D265S.part2 R n,
    fun R K _ _ n φ f g hf hg hf1 hg1 hfg => D265S.part3a R K n φ f g hf hg hf1 hg1 hfg,
    fun R _ n x hx => D265S.part3b R n x hx, fun R _ n => D265S.part4 R n,
    fun k _ n s z₀ x₀ h => D265S.part5a k n s z₀ x₀ h,
    fun k _ n hn s₀ hs z₀ x₀ => D265S.part5b k n hn s₀ hs z₀ x₀,
    fun k _ _ n hn => D265S.part6 k n hn⟩
