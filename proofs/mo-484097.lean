import OMAStatements.S_mo_484097
import Mathlib

/-!
# The answer is no: rational surfaces have Zariski-dense rational points

Take `K = ℚ`, `n = 2`, `d = 3` and the cone `X ⊆ ℙ⁴` over the twisted cubic, cut out by
the three quadrics `y₀y₂ - y₁²`, `y₁y₃ - y₂²`, `y₀y₃ - y₁y₂` (the coordinate `y₄` is free).
Over any algebraically closed field its affine cone is exactly the image of
`φ(u, v, w) = (u³, u²v, uv², v³, w)`. Pulling back along `φ` identifies the restrictions of
degree `j` forms with the span of the monomials `u^a v^(3i-a) w^(j-i)` (`i ≤ j`, `a ≤ 3i`),
so the Hilbert function is `Σ_{i ≤ j} (3i + 1) = (3/2) j² + (5/2) j + 1`: dimension `2`,
degree `3`. It is a projective variety (the pull-back of a product is a product in the domain
`L[u, v, w]`).

Given any finitely many proper subvarieties `Yᵢ`, pick for each a defining equation `fᵢ` that
does not vanish on `X`. Then `fᵢ ∘ φ` is a nonzero rational polynomial, so the nonzero
polynomial `w · Π (fᵢ ∘ φ)` has a rational non-root `s`, and `φ(s)` is a nonzero rational
point of `X` lying on none of the `Yᵢ`. So no bounds `M, N` exist.
-/

namespace OMA.mo_484097_proof

open MvPolynomial OMA.S_mo_484097

abbrev LQ : Type := AlgebraicClosure ℚ

/-- The parametrisation, as polynomials. -/
noncomputable def Φ (R : Type) [CommSemiring R] : Fin 5 → MvPolynomial (Fin 3) R :=
  ![X 0 ^ 3, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3, X 2]

/-- The parametrisation, as a map. -/
def phi {A : Type} [CommSemiring A] (t : Fin 3 → A) : Fin 5 → A :=
  ![t 0 ^ 3, t 0 ^ 2 * t 1, t 0 * t 1 ^ 2, t 1 ^ 3, t 2]

theorem Φ0 (R : Type) [CommSemiring R] : Φ R 0 = X 0 ^ 3 := rfl
theorem Φ1 (R : Type) [CommSemiring R] : Φ R 1 = X 0 ^ 2 * X 1 := rfl
theorem Φ2 (R : Type) [CommSemiring R] : Φ R 2 = X 0 * X 1 ^ 2 := rfl
theorem Φ3 (R : Type) [CommSemiring R] : Φ R 3 = X 1 ^ 3 := rfl
theorem Φ4 (R : Type) [CommSemiring R] : Φ R 4 = X 2 := rfl

theorem phi0 {A : Type} [CommSemiring A] (t : Fin 3 → A) : phi t 0 = t 0 ^ 3 := rfl
theorem phi1 {A : Type} [CommSemiring A] (t : Fin 3 → A) : phi t 1 = t 0 ^ 2 * t 1 := rfl
theorem phi2 {A : Type} [CommSemiring A] (t : Fin 3 → A) : phi t 2 = t 0 * t 1 ^ 2 := rfl
theorem phi3 {A : Type} [CommSemiring A] (t : Fin 3 → A) : phi t 3 = t 1 ^ 3 := rfl
theorem phi4 {A : Type} [CommSemiring A] (t : Fin 3 → A) : phi t 4 = t 2 := rfl

/-- Evaluating after substitution is evaluating at the image point. -/
theorem e2_comp {R A : Type} [CommSemiring R] [CommSemiring A] (σ : R →+* A)
    (t : Fin 3 → A) (p : MvPolynomial (Fin 5) R) :
    eval₂Hom σ (phi t) p = eval₂Hom σ t (bind₁ (Φ R) p) := by
  have hfun : (fun i => eval₂Hom σ t (Φ R i)) = phi t := by
    funext i
    fin_cases i <;> simp [Φ, phi, eval₂Hom_X']
  rw [eval₂Hom_bind₁, hfun]

theorem aeval_eq_e2 {A : Type} [CommSemiring A] {_i : Algebra ℚ A} (z : Fin 5 → A)
    (p : MvPolynomial (Fin 5) ℚ) : aeval z p = eval₂Hom (algebraMap ℚ A) z p := rfl

theorem e2_rat (σ : ℚ →+* ℚ) (s : Fin 3 → ℚ) (g : MvPolynomial (Fin 3) ℚ) :
    eval₂Hom σ s g = eval s g := by
  rw [Subsingleton.elim σ (RingHom.id ℚ)]
  rfl

/-! ### The variety -/

noncomputable def q0 : MvPolynomial (Fin 5) ℚ := X 0 * X 2 - X 1 ^ 2
noncomputable def q1 : MvPolynomial (Fin 5) ℚ := X 1 * X 3 - X 2 ^ 2
noncomputable def q2 : MvPolynomial (Fin 5) ℚ := X 0 * X 3 - X 1 * X 2

theorem q0_mem : q0 ∈ homogeneousSubmodule (Fin 5) ℚ (1 + 1) := by
  rw [mem_homogeneousSubmodule]
  exact ((isHomogeneous_X ℚ (0 : Fin 5)).mul (isHomogeneous_X ℚ (2 : Fin 5))).sub (isHomogeneous_X_pow (R := ℚ) (1 : Fin 5) 2)

theorem q1_mem : q1 ∈ homogeneousSubmodule (Fin 5) ℚ (1 + 1) := by
  rw [mem_homogeneousSubmodule]
  exact ((isHomogeneous_X ℚ (1 : Fin 5)).mul (isHomogeneous_X ℚ (3 : Fin 5))).sub (isHomogeneous_X_pow (R := ℚ) (2 : Fin 5) 2)

theorem q2_mem : q2 ∈ homogeneousSubmodule (Fin 5) ℚ (1 + 1) := by
  rw [mem_homogeneousSubmodule]
  exact ((isHomogeneous_X ℚ (0 : Fin 5)).mul (isHomogeneous_X ℚ (3 : Fin 5))).sub
    ((isHomogeneous_X ℚ (1 : Fin 5)).mul (isHomogeneous_X ℚ (2 : Fin 5)))

/-- The cone over the twisted cubic. -/
def E : Equations ℚ (Fin 5) :=
  {f | (f.2 : MvPolynomial (Fin 5) ℚ) = q0 ∨ (f.2 : MvPolynomial (Fin 5) ℚ) = q1 ∨
    (f.2 : MvPolynomial (Fin 5) ℚ) = q2}

theorem mem_cone {L : Type} [Field L] {_i : Algebra ℚ L} (x : Fin 5 → L) :
    x ∈ cone (L := L) E ↔
      x 0 * x 2 - x 1 ^ 2 = 0 ∧ x 1 * x 3 - x 2 ^ 2 = 0 ∧ x 0 * x 3 - x 1 * x 2 = 0 := by
  constructor
  · intro h
    have h' : ∀ f ∈ E, aeval x (f.2 : MvPolynomial (Fin 5) ℚ) = 0 := h
    have h0 : aeval x q0 = 0 := h' ⟨1, ⟨q0, q0_mem⟩⟩ (Or.inl rfl)
    have h1 : aeval x q1 = 0 := h' ⟨1, ⟨q1, q1_mem⟩⟩ (Or.inr (Or.inl rfl))
    have h2 : aeval x q2 = 0 := h' ⟨1, ⟨q2, q2_mem⟩⟩ (Or.inr (Or.inr rfl))
    simp only [q0, q1, q2, map_sub, map_mul, map_pow, aeval_X] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩ f hf
    rcases hf with hf | hf | hf <;> rw [hf] <;>
      simp only [q0, q1, q2, map_sub, map_mul, map_pow, aeval_X] <;> assumption

theorem phi_mem {L : Type} [Field L] {_i : Algebra ℚ L} (t : Fin 3 → L) :
    phi t ∈ cone (L := L) E := by
  rw [mem_cone, phi0, phi1, phi2, phi3]
  exact ⟨by ring, by ring, by ring⟩

theorem cone_param {L : Type} [Field L] [IsAlgClosed L] {_i : Algebra ℚ L} (x : Fin 5 → L)
    (hx : x ∈ cone (L := L) E) : ∃ t : Fin 3 → L, phi t = x := by
  rw [mem_cone] at hx
  obtain ⟨h0, h1, h2⟩ := hx
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 = 0 := by
      have h : x 1 ^ 2 = 0 := by linear_combination -h0 + x 2 * hx0
      exact (pow_eq_zero_iff two_ne_zero).1 h
    have hx2 : x 2 = 0 := by
      have h : x 2 ^ 2 = 0 := by linear_combination -h1 + x 3 * hx1
      exact (pow_eq_zero_iff two_ne_zero).1 h
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (x 3) (by norm_num : 0 < 3)
    refine ⟨![0, v, x 4], ?_⟩
    funext i
    fin_cases i <;> simp [phi, hx0, hx1, hx2, hv]
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (x 0) (by norm_num : 0 < 3)
    have hu0 : u ≠ 0 := by
      rintro rfl
      apply hx0
      rw [← hu]
      ring
    obtain ⟨v, hv'⟩ : ∃ v, v = x 1 / u ^ 2 := ⟨_, rfl⟩
    have hv : u ^ 2 * v = x 1 := by
      rw [hv']
      field_simp
    have hx2 : x 2 = u * v ^ 2 := by
      have h : u ^ 3 * (x 2 - u * v ^ 2) = 0 := by
        linear_combination h0 + x 2 * hu - (u ^ 2 * v + x 1) * hv
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h (pow_ne_zero 3 hu0)
      · linear_combination h
    have hx3 : x 3 = v ^ 3 := by
      have h : u ^ 3 * (x 3 - v ^ 3) = 0 := by
        linear_combination h2 + x 3 * hu + x 1 * hx2 - u * v ^ 2 * hv
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h (pow_ne_zero 3 hu0)
      · linear_combination h
    refine ⟨![u, v, x 4], ?_⟩
    funext i
    fin_cases i <;> simp [phi, hu, hv, ← hx2, ← hx3]

/-! ### Hilbert function -/

theorem eval_comp' (t : Fin 3 → LQ) (r : MvPolynomial (Fin 5) LQ) :
    eval t (bind₁ (Φ LQ) r) = eval (phi t) r :=
  (e2_comp (RingHom.id LQ) t r).symm

abbrev Idx (j : ℕ) := Σ i : Fin (j + 1), Fin (3 * i.val + 1)

noncomputable def bas (j : ℕ) (k : Idx j) : MvPolynomial (Fin 3) LQ :=
  X 0 ^ k.2.val * X 1 ^ (3 * k.1.val - k.2.val) * X 2 ^ (j - k.1.val)

noncomputable def ex (j : ℕ) (k : Idx j) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 k.2.val + Finsupp.single 1 (3 * k.1.val - k.2.val) +
    Finsupp.single 2 (j - k.1.val)

theorem bas_eq (j : ℕ) (k : Idx j) : bas j k = monomial (ex j k) 1 := by
  simp only [bas, ex, X_pow_eq_monomial, monomial_mul, mul_one]

theorem ex_inj (j : ℕ) : Function.Injective (ex j) := by
  rintro ⟨i, a⟩ ⟨i', a'⟩ h
  have h2 : j - i.val = j - i'.val := by simpa [ex] using DFunLike.congr_fun h 2
  have h0 : a.val = a'.val := by simpa [ex] using DFunLike.congr_fun h 0
  have hi : i = i' := by
    ext
    have := i.isLt
    have := i'.isLt
    omega
  subst hi
  have ha : a = a' := Fin.ext h0
  subst ha
  rfl

theorem bas_li (j : ℕ) : LinearIndependent LQ (bas j) := by
  have h : bas j = (basisMonomials (Fin 3) LQ) ∘ ex j := by
    funext k
    rw [Function.comp_apply, coe_basisMonomials]
    exact bas_eq j k
  rw [h]
  exact (basisMonomials (Fin 3) LQ).linearIndependent.comp _ (ex_inj j)

theorem T_monomial (d : Fin 5 →₀ ℕ) :
    bind₁ (Φ LQ) (monomial d (1 : LQ)) =
      X 0 ^ (3 * d 0 + 2 * d 1 + d 2) * X 1 ^ (d 1 + 2 * d 2 + 3 * d 3) * X 2 ^ (d 4) := by
  show aeval (Φ LQ) (monomial d (1 : LQ)) = _
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype]
  · simp only [Fin.prod_univ_five, Φ0, Φ1, Φ2, Φ3, Φ4]
    ring
  · intro i
    exact pow_zero _

theorem pre (j I A : ℕ) (hI : I ≤ j) (hA : A ≤ 3 * I) :
    ∃ p ∈ homogeneousSubmodule (Fin 5) LQ j,
      bind₁ (Φ LQ) p = X 0 ^ A * X 1 ^ (3 * I - A) * X 2 ^ (j - I) := by
  rcases (by omega : A % 3 = 0 ∨ A % 3 = 1 ∨ A % 3 = 2) with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, A = 3 * m := ⟨A / 3, by omega⟩
    refine ⟨X 0 ^ m * X 3 ^ (I - m) * X 4 ^ (j - I), ?_, ?_⟩
    · have hh := ((isHomogeneous_X_pow (R := LQ) (0 : Fin 5) m).mul
        (isHomogeneous_X_pow (R := LQ) (3 : Fin 5) (I - m))).mul
          (isHomogeneous_X_pow (R := LQ) (4 : Fin 5) (j - I))
      rw [show m + (I - m) + (j - I) = j by omega] at hh
      exact (mem_homogeneousSubmodule j _).2 hh
    · rw [show 3 * I - 3 * m = 3 * (I - m) by omega]
      simp only [map_mul, map_pow, bind₁_X_right, Φ0, Φ3, Φ4]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, A = 3 * m + 1 := ⟨A / 3, by omega⟩
    refine ⟨X 0 ^ m * X 2 * X 3 ^ (I - m - 1) * X 4 ^ (j - I), ?_, ?_⟩
    · have hh := (((isHomogeneous_X_pow (R := LQ) (0 : Fin 5) m).mul
        (isHomogeneous_X LQ (2 : Fin 5))).mul
          (isHomogeneous_X_pow (R := LQ) (3 : Fin 5) (I - m - 1))).mul
            (isHomogeneous_X_pow (R := LQ) (4 : Fin 5) (j - I))
      rw [show m + 1 + (I - m - 1) + (j - I) = j by omega] at hh
      exact (mem_homogeneousSubmodule j _).2 hh
    · rw [show 3 * I - (3 * m + 1) = 3 * (I - m - 1) + 2 by omega]
      simp only [map_mul, map_pow, bind₁_X_right, Φ0, Φ2, Φ3, Φ4]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, A = 3 * m + 2 := ⟨A / 3, by omega⟩
    refine ⟨X 0 ^ m * X 1 * X 3 ^ (I - m - 1) * X 4 ^ (j - I), ?_, ?_⟩
    · have hh := (((isHomogeneous_X_pow (R := LQ) (0 : Fin 5) m).mul
        (isHomogeneous_X LQ (1 : Fin 5))).mul
          (isHomogeneous_X_pow (R := LQ) (3 : Fin 5) (I - m - 1))).mul
            (isHomogeneous_X_pow (R := LQ) (4 : Fin 5) (j - I))
      rw [show m + 1 + (I - m - 1) + (j - I) = j by omega] at hh
      exact (mem_homogeneousSubmodule j _).2 hh
    · rw [show 3 * I - (3 * m + 2) = 3 * (I - m - 1) + 1 by omega]
      simp only [map_mul, map_pow, bind₁_X_right, Φ0, Φ1, Φ3, Φ4]
      ring

theorem mapT_eq (j : ℕ) :
    (homogeneousSubmodule (Fin 5) LQ j).map (bind₁ (Φ LQ)).toLinearMap =
      Submodule.span LQ (Set.range (bas j)) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro p hp
    rw [Submodule.mem_comap, AlgHom.toLinearMap_apply]
    have hp' : p.IsHomogeneous j := (mem_homogeneousSubmodule j p).1 hp
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdeg : d 0 + d 1 + d 2 + d 3 + d 4 = j := by
      have hw := hp' (mem_support_iff.1 hd)
      rw [Finsupp.weight_eq_sum, Fin.sum_univ_five] at hw
      simpa using hw
    rw [show monomial d (coeff d p) = coeff d p • monomial d (1 : LQ) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [T_monomial]
    refine Submodule.subset_span (Set.mem_range.2 ⟨⟨⟨j - d 4, by omega⟩, ⟨3 * d 0 + 2 * d 1 + d 2, by
      show 3 * d 0 + 2 * d 1 + d 2 < 3 * (j - d 4) + 1
      omega⟩⟩, ?_⟩)
    show X 0 ^ (3 * d 0 + 2 * d 1 + d 2) * X 1 ^ (3 * (j - d 4) - (3 * d 0 + 2 * d 1 + d 2)) *
      X 2 ^ (j - (j - d 4)) = _
    rw [show 3 * (j - d 4) - (3 * d 0 + 2 * d 1 + d 2) = d 1 + 2 * d 2 + 3 * d 3 by omega,
      show j - (j - d 4) = d 4 by omega]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨i, a⟩, rfl⟩
    have := i.isLt
    have := a.isLt
    obtain ⟨p, hp, hpe⟩ := pre j i.val a.val (by omega) (by omega)
    rw [SetLike.mem_coe, Submodule.mem_map]
    exact ⟨p, hp, hpe⟩

noncomputable def gmap (t : Fin 3 → LQ) : geometricCone E := ⟨phi t, phi_mem t⟩

theorem gmap_surj : Function.Surjective gmap := fun x => by
  obtain ⟨t, ht⟩ := cone_param x.1 x.2
  exact ⟨t, Subtype.ext ht⟩

noncomputable def Rp : (geometricCone E → LQ) →ₗ[LQ] ((Fin 3 → LQ) → LQ) :=
  LinearMap.funLeft LQ LQ gmap

theorem Rp_inj : Function.Injective Rp :=
  LinearMap.funLeft_injective_of_surjective (R := LQ) (M := LQ) gmap gmap_surj

noncomputable def E3 : MvPolynomial (Fin 3) LQ →ₗ[LQ] ((Fin 3 → LQ) → LQ) where
  toFun r t := eval t r
  map_add' r s := by
    funext t
    simp
  map_smul' c r := by
    funext t
    simp [smul_eval]

theorem E3_inj : Function.Injective E3 := fun r s h =>
  MvPolynomial.funext fun t => congrFun h t

theorem hcomp : Rp.comp (restriction (geometricCone E)) = E3.comp (bind₁ (Φ LQ)).toLinearMap := by
  apply LinearMap.ext
  intro r
  funext t
  exact e2_comp (RingHom.id LQ) t r

theorem hilbert_eq_card (j : ℕ) : hilbert E j = Fintype.card (Idx j) := by
  have h1 := (Submodule.equivMapOfInjective Rp Rp_inj
    ((homogeneousSubmodule (Fin 5) LQ j).map (restriction (geometricCone E)))).finrank_eq
  have h2 := (Submodule.equivMapOfInjective E3 E3_inj
    ((homogeneousSubmodule (Fin 5) LQ j).map (bind₁ (Φ LQ)).toLinearMap)).finrank_eq
  rw [← Submodule.map_comp, hcomp, Submodule.map_comp, ← h2, mapT_eq,
    finrank_span_eq_card (bas_li j)] at h1
  exact h1

theorem card_idx (j : ℕ) :
    ((Fintype.card (Idx j) : ℕ) : ℚ) = 3 / 2 * (j : ℚ) ^ 2 + 5 / 2 * (j : ℚ) + 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => 3 * i + 1) (j + 1)]
  push_cast
  induction j with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem hasDimDegree : HasDimDegree E 2 3 := by
  refine ⟨Polynomial.C (3 / 2) * Polynomial.X ^ 2 + Polynomial.C (5 / 2) * Polynomial.X +
    Polynomial.C 1, Polynomial.natDegree_quadratic (by norm_num), ?_, 0, fun j _ => ?_⟩
  · rw [Polynomial.leadingCoeff_quadratic (by norm_num)]
    norm_num [Nat.factorial_two]
  · rw [hilbert_eq_card, card_idx]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]

theorem isVariety : IsVariety E := by
  refine ⟨⟨phi ![1, 0, 0], phi_mem _, fun h0 => ?_⟩, fun a b p q hpq => ?_⟩
  · have h := congrFun h0 0
    simp [phi] at h
  · have hPQ : bind₁ (Φ LQ) p.1 * bind₁ (Φ LQ) q.1 = 0 := by
      apply MvPolynomial.funext
      intro t
      rw [map_zero, ← map_mul (bind₁ (Φ LQ)), eval_comp']
      exact hpq _ (phi_mem t)
    rcases mul_eq_zero.1 hPQ with h | h
    · left
      intro x hx
      obtain ⟨t, rfl⟩ := cone_param x hx
      rw [← eval_comp', h, map_zero]
    · right
      intro x hx
      obtain ⟨t, rfl⟩ := cone_param x hx
      rw [← eval_comp', h, map_zero]

/-! ### The disproof -/

theorem refute : ¬ (type_of% @OMA.S_mo_484097.main) := by
  intro h
  obtain ⟨M, N, -, -, hMN⟩ := h ℚ 2 3 (by norm_num) (by norm_num)
  obtain ⟨l, Y, -, hY, hcov⟩ := hMN (Fin 5) E isVariety hasDimDegree
  have hex : ∀ i, ∃ f ∈ Y i, bind₁ (Φ ℚ) (f.2 : MvPolynomial (Fin 5) ℚ) ≠ 0 := by
    intro i
    obtain ⟨-, hsub, -⟩ := hY i
    obtain ⟨z, hzE, hzY⟩ := Set.exists_of_ssubset hsub
    obtain ⟨t, rfl⟩ := cone_param z hzE
    by_contra hall
    push_neg at hall
    apply hzY
    intro f hf
    rw [aeval_eq_e2, e2_comp, hall f hf, map_zero]
  choose f hfY hf0 using hex
  obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℚ,
      eval s (X 2 * ∏ i, bind₁ (Φ ℚ) ((f i).2 : MvPolynomial (Fin 5) ℚ)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hz : X 2 * ∏ i, bind₁ (Φ ℚ) ((f i).2 : MvPolynomial (Fin 5) ℚ) = 0 :=
      MvPolynomial.funext fun s => by rw [hcon s, map_zero]
    exact mul_ne_zero (X_ne_zero 2) (Finset.prod_ne_zero_iff.2 fun i _ => hf0 i) hz
  rw [map_mul, eval_X, map_prod] at hs
  have hs2 : s 2 ≠ 0 := left_ne_zero_of_mul hs
  have hsP := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hs)
  obtain ⟨i, hi⟩ := hcov (phi s) (phi_mem s)
    (fun h0 => hs2 (by simpa [phi] using congrFun h0 4))
  have hfi := hi (f i) (hfY i)
  rw [aeval_eq_e2, e2_comp, e2_rat] at hfi
  exact hsP i (Finset.mem_univ i) hfi

end OMA.mo_484097_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484097.main) := OMA.mo_484097_proof.refute
