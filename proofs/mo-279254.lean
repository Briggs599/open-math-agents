import OMAStatements.S_mo_279254
import Mathlib

/-! Own proof of mo-279254 (lane D177).
Every element is built as `AlgEquiv.ofAlgHom` of two field maps obtained with
`IsFractionRing.liftAlgHom` from injective substitutions `aeval a`; equalities of such maps are
checked on the coordinates `x_i`. Polynomial automorphisms give translations `x_0 ↦ x_0 + c`
(injective in `c`) and de Jonquières maps `x_1 ↦ x_1 + f(x_0)` (an injective homomorphism from
`(k[X], +)`, `p`-torsion in characteristic `p`). The inversion `x_i ↦ x_i⁻¹` is injective on
polynomials by clearing denominators (`x^N p(1/x)` is the reversed polynomial). The monomial map
`x_0 ↦ x_0 x_1` has infinite order and does not commute with the swap `x_0 ↔ x_1`.
Countability: a Cremona map is determined by the images of the `x_i`, and the fraction field is
the image of pairs of polynomials. -/

namespace OMA.S_mo_279254.Proof

open OMA.S_mo_279254

abbrev Kf (k : Type*) [Field k] (d : ℕ) : Type _ := FractionRing (MvPolynomial (Fin d) k)

section Basic

variable {k : Type*} [Field k] {d : ℕ}

theorem aeval_coord (p : MvPolynomial (Fin d) k) :
    MvPolynomial.aeval (coordGen k) p =
      algebraMap (MvPolynomial (Fin d) k) (Kf k d) p := by
  have h : (MvPolynomial.aeval (coordGen k) : MvPolynomial (Fin d) k →ₐ[k] Kf k d) =
      IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) (Kf k d) :=
    MvPolynomial.algHom_ext (fun i => (MvPolynomial.aeval_X _ i).trans rfl)
  exact AlgHom.congr_fun h p

theorem coord_ne_zero (i : Fin d) : coordGen k i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin d) k) (Kf k d))).mpr
    (MvPolynomial.X_ne_zero i)

noncomputable def liftK (a : Fin d → Kf k d)
    (ha : Function.Injective (MvPolynomial.aeval a : MvPolynomial (Fin d) k →ₐ[k] Kf k d)) :
    Kf k d →ₐ[k] Kf k d :=
  IsFractionRing.liftAlgHom (K := Kf k d) ha

theorem liftK_alg (a : Fin d → Kf k d)
    (ha : Function.Injective (MvPolynomial.aeval a : MvPolynomial (Fin d) k →ₐ[k] Kf k d))
    (p : MvPolynomial (Fin d) k) :
    liftK a ha (algebraMap (MvPolynomial (Fin d) k) (Kf k d) p) = MvPolynomial.aeval a p :=
  IsFractionRing.lift_algebraMap ha p

theorem liftK_coord (a : Fin d → Kf k d)
    (ha : Function.Injective (MvPolynomial.aeval a : MvPolynomial (Fin d) k →ₐ[k] Kf k d))
    (i : Fin d) : liftK a ha (coordGen k i) = a i :=
  (liftK_alg a ha (MvPolynomial.X i)).trans (MvPolynomial.aeval_X a i)

theorem extK {f g : Kf k d →ₐ[k] Kf k d} (h : ∀ i, f (coordGen k i) = g (coordGen k i)) :
    f = g := by
  have h2 : f.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) (Kf k d)) =
      g.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) (Kf k d)) :=
    MvPolynomial.algHom_ext h
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin d) k)
  intro x
  exact AlgHom.congr_fun h2 x

theorem extE {σ τ : CremonaGroup k d} (h : ∀ i, σ (coordGen k i) = τ (coordGen k i)) :
    σ = τ :=
  AlgEquiv.coe_toAlgHom_injective (extK h)

theorem inj_of_lift (a b : Fin d → Kf k d)
    (ha : Function.Injective (MvPolynomial.aeval a : MvPolynomial (Fin d) k →ₐ[k] Kf k d))
    (hab : ∀ i, liftK a ha (b i) = coordGen k i) :
    Function.Injective (MvPolynomial.aeval b : MvPolynomial (Fin d) k →ₐ[k] Kf k d) := by
  have h1 : (liftK a ha).comp (MvPolynomial.aeval b) =
      MvPolynomial.aeval (coordGen k) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hab]
  have key : ∀ p, liftK a ha (MvPolynomial.aeval b p) =
      algebraMap (MvPolynomial (Fin d) k) (Kf k d) p :=
    fun p => (AlgHom.congr_fun h1 p).trans (aeval_coord p)
  intro p q hpq
  apply IsFractionRing.injective (MvPolynomial (Fin d) k) (Kf k d)
  rw [← key p, ← key q, hpq]

noncomputable def mkEquiv (a b : Fin d → Kf k d)
    (ha : Function.Injective (MvPolynomial.aeval a : MvPolynomial (Fin d) k →ₐ[k] Kf k d))
    (hb : Function.Injective (MvPolynomial.aeval b : MvPolynomial (Fin d) k →ₐ[k] Kf k d))
    (hab : ∀ i, liftK a ha (b i) = coordGen k i) (hba : ∀ i, liftK b hb (a i) = coordGen k i) :
    CremonaGroup k d :=
  AlgEquiv.ofAlgHom (liftK a ha) (liftK b hb)
    (extK (fun i => by rw [AlgHom.comp_apply, liftK_coord, hab, AlgHom.id_apply]))
    (extK (fun i => by rw [AlgHom.comp_apply, liftK_coord, hba, AlgHom.id_apply]))

theorem mkEquiv_apply (a b : Fin d → Kf k d)
    (ha : Function.Injective (MvPolynomial.aeval a : MvPolynomial (Fin d) k →ₐ[k] Kf k d))
    (hb : Function.Injective (MvPolynomial.aeval b : MvPolynomial (Fin d) k →ₐ[k] Kf k d))
    (hab : ∀ i, liftK a ha (b i) = coordGen k i) (hba : ∀ i, liftK b hb (a i) = coordGen k i)
    (x : Kf k d) : mkEquiv a b ha hb hab hba x = liftK a ha x := rfl

/-- Cremona maps induced by polynomial automorphisms. -/
noncomputable def polyA (e : MvPolynomial (Fin d) k ≃ₐ[k] MvPolynomial (Fin d) k) :
    Fin d → Kf k d :=
  fun i => algebraMap (MvPolynomial (Fin d) k) (Kf k d) (e (MvPolynomial.X i))

theorem aeval_polyA (e : MvPolynomial (Fin d) k ≃ₐ[k] MvPolynomial (Fin d) k)
    (p : MvPolynomial (Fin d) k) :
    MvPolynomial.aeval (polyA e) p = algebraMap (MvPolynomial (Fin d) k) (Kf k d) (e p) := by
  have h : (MvPolynomial.aeval (polyA e) : MvPolynomial (Fin d) k →ₐ[k] Kf k d) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) (Kf k d)).comp
        (e : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k) :=
    MvPolynomial.algHom_ext (fun i => (MvPolynomial.aeval_X _ i).trans rfl)
  exact AlgHom.congr_fun h p

theorem inj_polyA (e : MvPolynomial (Fin d) k ≃ₐ[k] MvPolynomial (Fin d) k) :
    Function.Injective (MvPolynomial.aeval (polyA e) : MvPolynomial (Fin d) k →ₐ[k] Kf k d) := by
  intro p q h
  rw [aeval_polyA, aeval_polyA] at h
  exact e.injective (IsFractionRing.injective (MvPolynomial (Fin d) k) (Kf k d) h)

noncomputable def ofPolyEquiv (e : MvPolynomial (Fin d) k ≃ₐ[k] MvPolynomial (Fin d) k) :
    CremonaGroup k d :=
  mkEquiv (polyA e) (polyA e.symm) (inj_polyA e) (inj_polyA e.symm)
    (fun i => by
      show liftK (polyA e) (inj_polyA e)
        (algebraMap (MvPolynomial (Fin d) k) (Kf k d) (e.symm (MvPolynomial.X i))) = coordGen k i
      rw [liftK_alg, aeval_polyA, AlgEquiv.apply_symm_apply])
    (fun i => by
      show liftK (polyA e.symm) (inj_polyA e.symm)
        (algebraMap (MvPolynomial (Fin d) k) (Kf k d) (e (MvPolynomial.X i))) = coordGen k i
      rw [liftK_alg, aeval_polyA, AlgEquiv.symm_apply_apply])

theorem ofPoly_alg (e : MvPolynomial (Fin d) k ≃ₐ[k] MvPolynomial (Fin d) k)
    (p : MvPolynomial (Fin d) k) :
    ofPolyEquiv e (algebraMap (MvPolynomial (Fin d) k) (Kf k d) p) =
      algebraMap (MvPolynomial (Fin d) k) (Kf k d) (e p) :=
  (liftK_alg (polyA e) (inj_polyA e) p).trans (aeval_polyA e p)

/-- Elementary substitutions `x_j ↦ x_j + q`. -/
noncomputable def elemH (j : Fin d) (q : MvPolynomial (Fin d) k) :
    MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
  MvPolynomial.aeval (fun i => if i = j then MvPolynomial.X i + q else MvPolynomial.X i)

theorem elemH_X (j : Fin d) (q : MvPolynomial (Fin d) k) (i : Fin d) :
    elemH j q (MvPolynomial.X i) = if i = j then MvPolynomial.X i + q else MvPolynomial.X i :=
  MvPolynomial.aeval_X _ i

theorem elemH_comp (j : Fin d) (q q' : MvPolynomial (Fin d) k) (hq' : elemH j q q' = q') :
    (elemH j q).comp (elemH j q') = elemH j (q + q') := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, elemH_X, elemH_X]
  split_ifs with h
  · rw [map_add, elemH_X, if_pos h, hq', add_assoc]
  · rw [elemH_X, if_neg h]

theorem elemH_zero (j : Fin d) : elemH j (0 : MvPolynomial (Fin d) k) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [elemH_X, AlgHom.id_apply]
  split_ifs <;> simp

noncomputable def elemE (j : Fin d) (q : MvPolynomial (Fin d) k)
    (hfix : ∀ s, elemH j s q = q) : MvPolynomial (Fin d) k ≃ₐ[k] MvPolynomial (Fin d) k :=
  AlgEquiv.ofAlgHom (elemH j q) (elemH j (-q))
    (by rw [elemH_comp j q (-q) (by rw [map_neg, hfix]), add_neg_cancel, elemH_zero])
    (by rw [elemH_comp j (-q) q (hfix (-q)), neg_add_cancel, elemH_zero])

theorem elemE_apply (j : Fin d) (q : MvPolynomial (Fin d) k) (hfix : ∀ s, elemH j s q = q)
    (p : MvPolynomial (Fin d) k) : elemE j q hfix p = elemH j q p := rfl

theorem fixC (j : Fin d) (c : k) (s : MvPolynomial (Fin d) k) :
    elemH j s (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [elemH, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

theorem fixJ (i0 i1 : Fin d) (h01 : i0 ≠ i1) (f : Polynomial k) (s : MvPolynomial (Fin d) k) :
    elemH i1 s (Polynomial.aeval (MvPolynomial.X i0) f) = Polynomial.aeval (MvPolynomial.X i0) f := by
  rw [← Polynomial.aeval_algHom_apply, elemH_X, if_neg h01]

end Basic


section Inversion

variable {k : Type*} [Field k] {d : ℕ}

noncomputable def invA (k : Type*) [Field k] (d : ℕ) (i : Fin d) : Kf k d := (coordGen k i)⁻¹

theorem invA_apply (i : Fin d) : invA k d i = (coordGen k i)⁻¹ := rfl

theorem inj_inv :
    Function.Injective (MvPolynomial.aeval (invA k d) :
      MvPolynomial (Fin d) k →ₐ[k] Kf k d) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨D, hD⟩ : ∃ D, D = p.totalDegree := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Fin d →₀ ℕ, ∀ i, N i = D :=
    ⟨Finsupp.equivFunOnFinite.symm (fun _ => D), fun _ => rfl⟩
  have hle : ∀ m ∈ p.support, ∀ i, m i ≤ D := by
    intro m hm i
    have h1 := MvPolynomial.le_totalDegree hm
    have h2 : m i ≤ m.sum (fun _ e => e) := by
      by_cases hi : i ∈ m.support
      · exact Finset.single_le_sum (f := fun j => m j) (fun j _ => Nat.zero_le _) hi
      · have h0 : m i = 0 := by
          by_contra h
          exact hi (Finsupp.mem_support_iff.mpr h)
        rw [h0]
        exact Nat.zero_le _
    omega
  obtain ⟨q, hqdef⟩ : ∃ q : MvPolynomial (Fin d) k,
      q = ∑ m ∈ p.support, MvPolynomial.monomial (N - m) (p.coeff m) := ⟨_, rfl⟩
  have key1 : ∀ m : Fin d →₀ ℕ,
      MvPolynomial.aeval (coordGen k) (MvPolynomial.monomial m (1 : k)) *
        MvPolynomial.aeval (invA k d) (MvPolynomial.monomial m (1 : k)) = 1 := by
    intro m
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, one_mul,
      ← Finsupp.prod_mul]
    apply Finset.prod_eq_one
    intro i _
    show coordGen k i ^ m i * invA k d i ^ m i = 1
    rw [invA_apply, ← mul_pow, mul_inv_cancel₀ (coord_ne_zero i), one_pow]
  have hterm : ∀ m ∈ p.support,
      algebraMap (MvPolynomial (Fin d) k) (Kf k d) (MvPolynomial.monomial (N - m) (p.coeff m)) =
        algebraMap (MvPolynomial (Fin d) k) (Kf k d) (MvPolynomial.monomial N 1) *
          MvPolynomial.aeval (invA k d) (MvPolynomial.monomial m (p.coeff m)) := by
    intro m hm
    have hmN : m ≤ N := (Finsupp.le_iff m N).2 (fun i _ => by rw [hN i]; exact hle m hm i)
    have e1 : MvPolynomial.monomial N (1 : k) =
        MvPolynomial.monomial (N - m) 1 * MvPolynomial.monomial m 1 := by
      rw [MvPolynomial.monomial_mul, one_mul, tsub_add_cancel_of_le hmN]
    have e2 : ∀ (s : Fin d →₀ ℕ) (c : k),
        MvPolynomial.monomial s c = MvPolynomial.C c * MvPolynomial.monomial s 1 := by
      intro s c
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [e2 (N - m), e2 m, e1, map_mul, map_mul, map_mul, MvPolynomial.aeval_C]
    have hC : algebraMap (MvPolynomial (Fin d) k) (Kf k d) (MvPolynomial.C (p.coeff m)) =
        algebraMap k (Kf k d) (p.coeff m) :=
      (IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) (Kf k d) (p.coeff m)).symm
    rw [hC]
    have hk := key1 m
    rw [aeval_coord] at hk
    linear_combination (-(algebraMap k (Kf k d) (p.coeff m) *
      algebraMap (MvPolynomial (Fin d) k) (Kf k d) (MvPolynomial.monomial (N - m) 1))) * hk
  have hsum : algebraMap (MvPolynomial (Fin d) k) (Kf k d) q =
      algebraMap (MvPolynomial (Fin d) k) (Kf k d) (MvPolynomial.monomial N 1) *
        MvPolynomial.aeval (invA k d) p := by
    rw [hqdef, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum p, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  rw [hp, mul_zero] at hsum
  have hq0 : q = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin d) k) (Kf k d) (by rw [hsum, map_zero])
  ext m
  rw [MvPolynomial.coeff_zero]
  by_contra hm
  have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hm
  have hc : q.coeff (N - m) = p.coeff m := by
    rw [hqdef, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
    · intro m' hm' hne
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      apply hne
      ext i
      have h1 := congrArg (fun f : Fin d →₀ ℕ => f i) heq
      simp only [Finsupp.tsub_apply] at h1
      have h2 := hle m' hm' i
      have h3 := hle m hmem i
      have h4 := hN i
      omega
    · intro h
      exact absurd hmem h
  rw [hq0, MvPolynomial.coeff_zero] at hc
  exact hm hc.symm

theorem inv_ab (i : Fin d) : liftK (invA k d) inj_inv (invA k d i) = coordGen k i := by
  rw [invA_apply, map_inv₀, liftK_coord, invA_apply, inv_inv]

noncomputable def invE (k : Type*) [Field k] (d : ℕ) : CremonaGroup k d :=
  mkEquiv (invA k d) (invA k d) inj_inv inj_inv inv_ab inv_ab

theorem invE_coord (i : Fin d) : invE k d (coordGen k i) = (coordGen k i)⁻¹ :=
  liftK_coord (invA k d) inj_inv i

end Inversion

section Monomial

variable {k : Type*} [Field k] {d : ℕ}

theorem coord_eq (i : Fin d) :
    coordGen k i = algebraMap (MvPolynomial (Fin d) k) (Kf k d) (MvPolynomial.X i) := rfl

noncomputable def monA (i0 i1 i : Fin d) : Kf k d :=
  if i = i0 then coordGen k i0 * coordGen k i1 else coordGen k i

noncomputable def monB (i0 i1 i : Fin d) : Kf k d :=
  if i = i0 then coordGen k i0 * (coordGen k i1)⁻¹ else coordGen k i

noncomputable def monP (i0 i1 i : Fin d) : MvPolynomial (Fin d) k :=
  if i = i0 then MvPolynomial.X i0 * MvPolynomial.X i1 else MvPolynomial.X i

theorem monA_self (i0 i1 : Fin d) : monA (k := k) i0 i1 i0 = coordGen k i0 * coordGen k i1 := by
  unfold monA
  exact if_pos rfl

theorem monA_ne (i0 i1 i : Fin d) (h : i ≠ i0) : monA (k := k) i0 i1 i = coordGen k i := by
  unfold monA
  exact if_neg h

theorem monB_self (i0 i1 : Fin d) :
    monB (k := k) i0 i1 i0 = coordGen k i0 * (coordGen k i1)⁻¹ := by
  unfold monB
  exact if_pos rfl

theorem monB_ne (i0 i1 i : Fin d) (h : i ≠ i0) : monB (k := k) i0 i1 i = coordGen k i := by
  unfold monB
  exact if_neg h

theorem inj_monA (i0 i1 : Fin d) (h01 : i0 ≠ i1) :
    Function.Injective (MvPolynomial.aeval (monA (k := k) i0 i1) :
      MvPolynomial (Fin d) k →ₐ[k] Kf k d) := by
  have hP : (MvPolynomial.aeval (monA (k := k) i0 i1) : MvPolynomial (Fin d) k →ₐ[k] Kf k d) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) (Kf k d)).comp
        (MvPolynomial.aeval (monP (k := k) i0 i1)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    by_cases h : i = i0
    · rw [h, monA_self]
      unfold monP
      rw [if_pos rfl]
      exact (map_mul _ _ _).symm
    · rw [monA_ne i0 i1 i h]
      unfold monP
      rw [if_neg h]
      rfl
  have hB : (MvPolynomial.aeval (monB (k := k) i0 i1)).comp
      (MvPolynomial.aeval (monP (k := k) i0 i1)) = MvPolynomial.aeval (coordGen k) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    by_cases h : i = i0
    · rw [h]
      unfold monP
      rw [if_pos rfl, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, monB_self,
        monB_ne i0 i1 i1 (Ne.symm h01), mul_assoc, inv_mul_cancel₀ (coord_ne_zero i1), mul_one]
    · unfold monP
      rw [if_neg h, MvPolynomial.aeval_X, monB_ne i0 i1 i h]
  intro p q hpq
  rw [hP, AlgHom.comp_apply, AlgHom.comp_apply] at hpq
  have hpq' := IsFractionRing.injective (MvPolynomial (Fin d) k) (Kf k d) hpq
  have h2 := congrArg (MvPolynomial.aeval (monB (k := k) i0 i1)) hpq'
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hB, aeval_coord, aeval_coord] at h2
  exact IsFractionRing.injective (MvPolynomial (Fin d) k) (Kf k d) h2

theorem monA_ab (i0 i1 : Fin d) (h01 : i0 ≠ i1) (i : Fin d) :
    liftK (monA i0 i1) (inj_monA i0 i1 h01) (monB i0 i1 i) = coordGen k i := by
  by_cases h : i = i0
  · rw [h, monB_self, map_mul, map_inv₀, liftK_coord, liftK_coord, monA_self,
      monA_ne i0 i1 i1 (Ne.symm h01), mul_assoc, mul_inv_cancel₀ (coord_ne_zero i1), mul_one]
  · rw [monB_ne i0 i1 i h, liftK_coord, monA_ne i0 i1 i h]

theorem monA_ba (i0 i1 : Fin d) (h01 : i0 ≠ i1) (i : Fin d) :
    liftK (monB i0 i1) (inj_of_lift _ _ (inj_monA i0 i1 h01) (monA_ab i0 i1 h01))
      (monA i0 i1 i) = coordGen k i := by
  by_cases h : i = i0
  · rw [h, monA_self, map_mul, liftK_coord, liftK_coord, monB_self,
      monB_ne i0 i1 i1 (Ne.symm h01), mul_assoc, inv_mul_cancel₀ (coord_ne_zero i1), mul_one]
  · rw [monA_ne i0 i1 i h, liftK_coord, monB_ne i0 i1 i h]

noncomputable def monE (i0 i1 : Fin d) (h01 : i0 ≠ i1) : CremonaGroup k d :=
  mkEquiv (monA i0 i1) (monB i0 i1) (inj_monA i0 i1 h01)
    (inj_of_lift _ _ (inj_monA i0 i1 h01) (monA_ab i0 i1 h01))
    (monA_ab i0 i1 h01) (monA_ba i0 i1 h01)

theorem monE_coord (i0 i1 : Fin d) (h01 : i0 ≠ i1) (i : Fin d) :
    monE (k := k) i0 i1 h01 (coordGen k i) = monA i0 i1 i :=
  liftK_coord (monA i0 i1) (inj_monA i0 i1 h01) i

theorem monE_pow (i0 i1 : Fin d) (h01 : i0 ≠ i1) (m : ℕ) :
    (monE (k := k) i0 i1 h01 ^ m) (coordGen k i0) = coordGen k i0 * coordGen k i1 ^ m ∧
      (monE (k := k) i0 i1 h01 ^ m) (coordGen k i1) = coordGen k i1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (monE (k := k) i0 i1 h01) m, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      monE_coord i0 i1 h01 i0, monE_coord i0 i1 h01 i1, monA_self,
      monA_ne i0 i1 i1 (Ne.symm h01), map_mul, ih.1, ih.2, pow_succ (coordGen k i1) m]
    exact ⟨by ring, rfl⟩

end Monomial

section Parts

variable {k : Type*} [Field k] {d : ℕ}

theorem X_mul_X_ne_one (i : Fin d) :
    (MvPolynomial.X i * MvPolynomial.X i : MvPolynomial (Fin d) k) ≠ 1 := by
  intro h
  have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : k))) h
  simp at h2

theorem X_ne_one (i : Fin d) : (MvPolynomial.X i : MvPolynomial (Fin d) k) ≠ 1 := by
  intro h
  have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : k))) h
  simp at h2

theorem coord_ne_one (i : Fin d) : coordGen k i ≠ 1 := by
  intro h
  rw [coord_eq, ← map_one (algebraMap (MvPolynomial (Fin d) k) (Kf k d))] at h
  exact X_ne_one i (IsFractionRing.injective (MvPolynomial (Fin d) k) (Kf k d) h)

theorem part1_core (hd : 1 ≤ d) :
    ∃ σ : CremonaGroup k d,
      σ ≠ 1 ∧ σ * σ = 1 ∧ ∀ i : Fin d, σ (coordGen k i) = (coordGen k i)⁻¹ := by
  refine ⟨invE k d, ?_, ?_, fun i => invE_coord i⟩
  · intro h
    let i0 : Fin d := ⟨0, by omega⟩
    have h1 := congrArg (fun τ : CremonaGroup k d => τ (coordGen k i0)) h
    rw [invE_coord, AlgEquiv.one_apply] at h1
    have h2 := mul_inv_cancel₀ (coord_ne_zero (k := k) i0)
    rw [h1, coord_eq, ← map_mul, ← map_one (algebraMap (MvPolynomial (Fin d) k) (Kf k d))] at h2
    exact X_mul_X_ne_one i0 (IsFractionRing.injective (MvPolynomial (Fin d) k) (Kf k d) h2)
  · apply extE
    intro i
    rw [AlgEquiv.mul_apply, invE_coord, map_inv₀, invE_coord, inv_inv, AlgEquiv.one_apply]

/-- The de Jonquières maps. -/
noncomputable def jonq (i0 i1 : Fin d) (h01 : i0 ≠ i1) (f : Polynomial k) : CremonaGroup k d :=
  ofPolyEquiv (elemE i1 (Polynomial.aeval (MvPolynomial.X i0) f) (fixJ i0 i1 h01 f))

theorem jonq_alg (i0 i1 : Fin d) (h01 : i0 ≠ i1) (f : Polynomial k)
    (p : MvPolynomial (Fin d) k) :
    jonq i0 i1 h01 f (algebraMap (MvPolynomial (Fin d) k) (Kf k d) p) =
      algebraMap (MvPolynomial (Fin d) k) (Kf k d)
        (elemH i1 (Polynomial.aeval (MvPolynomial.X i0) f) p) :=
  ofPoly_alg _ p

theorem jonq_add (i0 i1 : Fin d) (h01 : i0 ≠ i1) (f g : Polynomial k) :
    jonq i0 i1 h01 (f + g) = jonq i0 i1 h01 f * jonq i0 i1 h01 g := by
  apply extE
  intro i
  rw [AlgEquiv.mul_apply, coord_eq, jonq_alg, jonq_alg, jonq_alg, map_add,
    ← elemH_comp i1 _ _ (fixJ i0 i1 h01 g _), AlgHom.comp_apply]

theorem jonq_zero (i0 i1 : Fin d) (h01 : i0 ≠ i1) : jonq (k := k) i0 i1 h01 0 = 1 := by
  apply extE
  intro i
  rw [AlgEquiv.one_apply, coord_eq, jonq_alg, map_zero, elemH_zero, AlgHom.id_apply]

theorem jonq_inj (i0 i1 : Fin d) (h01 : i0 ≠ i1) :
    Function.Injective (jonq (k := k) i0 i1 h01) := by
  intro f g h
  have h1 := congrArg (fun τ : CremonaGroup k d => τ (coordGen k i1)) h
  rw [coord_eq, jonq_alg, jonq_alg, elemH_X, elemH_X, if_pos rfl, if_pos rfl] at h1
  have h2 := IsFractionRing.injective (MvPolynomial (Fin d) k) (Kf k d) h1
  have h3 := add_left_cancel h2
  have h4 := congrArg (MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial k))) h3
  rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X,
    Polynomial.aeval_X_left_apply, Polynomial.aeval_X_left_apply] at h4
  exact h4

noncomputable def phiHom (i0 i1 : Fin d) (h01 : i0 ≠ i1) :
    Multiplicative (Polynomial k) →* CremonaGroup k d where
  toFun f := jonq i0 i1 h01 (Multiplicative.toAdd f)
  map_one' := jonq_zero i0 i1 h01
  map_mul' f g := jonq_add i0 i1 h01 (Multiplicative.toAdd f) (Multiplicative.toAdd g)

theorem phiHom_inj (i0 i1 : Fin d) (h01 : i0 ≠ i1) :
    Function.Injective (phiHom (k := k) i0 i1 h01) := by
  intro f g h
  exact Multiplicative.toAdd.injective (jonq_inj i0 i1 h01 h)

noncomputable def swapE (i0 i1 : Fin d) : CremonaGroup k d :=
  ofPolyEquiv (MvPolynomial.renameEquiv k (Equiv.swap i0 i1))

theorem swapE_coord (i0 i1 i : Fin d) :
    swapE (k := k) i0 i1 (coordGen k i) = coordGen k (Equiv.swap i0 i1 i) := by
  rw [swapE, coord_eq, ofPoly_alg, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]

theorem part2_core (hd : 2 ≤ d) :
    (∃ φ : Multiplicative (Polynomial k) →* CremonaGroup k d,
        Function.Injective φ ∧
        (∀ p : ℕ, CharP k p → ∀ f : Multiplicative (Polynomial k), φ f ^ p = 1) ∧
        (CharZero k →
          ∀ f : Multiplicative (Polynomial k), f ≠ 1 → ∀ m : ℕ, m ≠ 0 → φ f ^ m ≠ 1)) ∧
      Infinite (CremonaGroup k d) ∧
      ∃ α β : CremonaGroup k d,
        (∀ m : ℕ, m ≠ 0 → α ^ m ≠ 1) ∧ α * β ≠ β * α := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by show (0 : ℕ) ≠ 1; decide)
  refine ⟨⟨phiHom i0 i1 h01, phiHom_inj i0 i1 h01, ?_, ?_⟩,
    Infinite.of_injective _ (phiHom_inj i0 i1 h01), monE i0 i1 h01, swapE i0 i1, ?_, ?_⟩
  · intro p hp f
    haveI := hp
    rw [← map_pow]
    have hf : f ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← map_natCast (Polynomial.C : k →+* Polynomial k),
        CharP.cast_eq_zero, map_zero, zero_mul]
    rw [hf, map_one]
  · intro hc f hf m hm
    haveI := hc
    rw [← map_pow, ← map_one (phiHom (k := k) i0 i1 h01)]
    intro h
    have h2 := phiHom_inj i0 i1 h01 h
    have h3 := congrArg Multiplicative.toAdd h2
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at h3
    have hf' : Multiplicative.toAdd f ≠ 0 := by
      intro h0
      apply hf
      apply Multiplicative.toAdd.injective
      rw [h0, toAdd_one]
    have hm' : (m : Polynomial k) ≠ 0 := by
      rw [← map_natCast (Polynomial.C : k →+* Polynomial k)]
      exact Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hm)
    exact mul_ne_zero hm' hf' h3
  · intro m hm h
    have h1 := (monE_pow (k := k) i0 i1 h01 m).1
    rw [h, AlgEquiv.one_apply] at h1
    have h2 : coordGen k i0 * coordGen k i1 ^ m = coordGen k i0 * 1 := by rw [← h1, mul_one]
    have h3 := mul_left_cancel₀ (coord_ne_zero i0) h2
    rw [coord_eq, ← map_pow, ← map_one (algebraMap (MvPolynomial (Fin d) k) (Kf k d))] at h3
    have h4 := IsFractionRing.injective (MvPolynomial (Fin d) k) (Kf k d) h3
    have h5 := congrArg (MvPolynomial.eval (fun _ => (0 : k))) h4
    simp [hm] at h5
  · intro h
    have h1 := congrArg (fun τ : CremonaGroup k d => τ (coordGen k i0)) h
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, swapE_coord i0 i1 i0, Equiv.swap_apply_left,
      monE_coord i0 i1 h01 i1, monA_ne i0 i1 i1 (Ne.symm h01), monE_coord i0 i1 h01 i0,
      monA_self, map_mul, swapE_coord i0 i1 i0, swapE_coord i0 i1 i1, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at h1
    have h2 : coordGen k i1 * 1 = coordGen k i1 * coordGen k i0 := (mul_one _).trans h1
    have h3 := mul_left_cancel₀ (coord_ne_zero i1) h2
    exact coord_ne_one i0 h3.symm

theorem part3_core :
    (Countable k → Countable (CremonaGroup k d)) ∧
      (1 ≤ d → ∃ ι : k → CremonaGroup k d, Function.Injective ι) ∧
      (1 ≤ d → ¬ Countable k → ¬ Countable (CremonaGroup k d)) := by
  have hinj : 1 ≤ d → ∃ ι : k → CremonaGroup k d, Function.Injective ι := by
    intro hd
    let i0 : Fin d := ⟨0, by omega⟩
    refine ⟨fun c => ofPolyEquiv (elemE i0 (MvPolynomial.C c) (fun s => fixC i0 c s)), ?_⟩
    intro c c' h
    have h1 := congrArg (fun τ : CremonaGroup k d => τ (coordGen k i0)) h
    rw [coord_eq, ofPoly_alg, ofPoly_alg, elemE_apply, elemE_apply, elemH_X, elemH_X,
      if_pos rfl, if_pos rfl] at h1
    have h2 := IsFractionRing.injective (MvPolynomial (Fin d) k) (Kf k d) h1
    exact MvPolynomial.C_injective (Fin d) k (add_left_cancel h2)
  refine ⟨?_, hinj, ?_⟩
  · intro hk
    haveI : Countable (MvPolynomial (Fin d) k) :=
      Countable.of_equiv _ AddMonoidAlgebra.coeffEquiv.symm
    haveI : Countable (Kf k d) := by
      apply Function.Surjective.countable
        (f := fun xy : MvPolynomial (Fin d) k × MvPolynomial (Fin d) k =>
          algebraMap (MvPolynomial (Fin d) k) (Kf k d) xy.1 /
            algebraMap (MvPolynomial (Fin d) k) (Kf k d) xy.2)
      intro z
      obtain ⟨x, y, _, hxy⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin d) k) z
      exact ⟨(x, y), hxy⟩
    apply Function.Injective.countable (f := fun σ : CremonaGroup k d => fun i => σ (coordGen k i))
    intro σ τ h
    exact extE (fun i => congrFun h i)
  · intro hd hk hc
    obtain ⟨ι, hι⟩ := hinj hd
    exact hk hι.countable

end Parts

end OMA.S_mo_279254.Proof

open OMA.S_mo_279254.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_279254.main :=
  ⟨fun k _ d hd => part1_core hd, fun k _ d hd => part2_core hd, fun k _ d => part3_core⟩
