import OMAStatements.S_mo_17846
import Mathlib

namespace OMA.mo_17846_proof

open Polynomial

/-! ## Arithmetic of the admissible degrees -/

open Classical in
/-- The factor added at step `k + 1` of the chain of admissible degrees. -/
noncomputable def eN (P : ℕ → Prop) (k : ℕ) : ℕ := if P (k + 1) then k + 1 else 1

/-- Product of all admissible numbers in `1, …, k`. -/
noncomputable def chainN (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chainN P k * eN P k

lemma chainN_zero (P : ℕ → Prop) : chainN P 0 = 1 := rfl

lemma chainN_succ (P : ℕ → Prop) (k : ℕ) : chainN P (k + 1) = chainN P k * eN P k := rfl

lemma eN_P {P : ℕ → Prop} (hP1 : P 1) (k : ℕ) : P (eN P k) := by
  unfold eN
  split_ifs with h
  · exact h
  · exact hP1

lemma chainN_P {P : ℕ → Prop} (hP1 : P 1) (hPmul : ∀ a b, P a → P b → P (a * b)) (k : ℕ) :
    P (chainN P k) := by
  induction k with
  | zero => rw [chainN_zero]; exact hP1
  | succ k ih => rw [chainN_succ]; exact hPmul _ _ ih (eN_P hP1 k)

lemma dvd_chainN {P : ℕ → Prop} {n : ℕ} (hpos : 0 < n) (hn : P n) : n ∣ chainN P n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [chainN_succ]
  have h : eN P m = m + 1 := by
    unfold eN
    rw [if_pos hn]
  rw [h]
  exact dvd_mul_left _ _

/-! ## A compatible sequence of roots -/

/-- A sequence of roots `y k` with `y k ^ N k = c` and `y (k+1) ^ e k = y k`. -/
noncomputable def rootSeq {M : Type*} [Monoid M] (N e : ℕ → ℕ) (c : M) (h0 : c ^ N 0 = c)
    (step : ∀ k (y : M), y ^ N k = c → ∃ z : M, z ^ N (k + 1) = c ∧ z ^ e k = y) :
    (k : ℕ) → {y : M // y ^ N k = c}
  | 0 => ⟨c, h0⟩
  | k + 1 => ⟨Classical.choose (step k _ (rootSeq N e c h0 step k).2),
      (Classical.choose_spec (step k _ (rootSeq N e c h0 step k).2)).1⟩

lemma rootSeq_succ {M : Type*} [Monoid M] (N e : ℕ → ℕ) (c : M) (h0 : c ^ N 0 = c)
    (step : ∀ k (y : M), y ^ N k = c → ∃ z : M, z ^ N (k + 1) = c ∧ z ^ e k = y) (k : ℕ) :
    (rootSeq N e c h0 step (k + 1)).1 ^ e k = (rootSeq N e c h0 step k).1 := by
  first
  | exact (Classical.choose_spec (step k _ (rootSeq N e c h0 step k).2)).2
  | (rw [rootSeq]; exact (Classical.choose_spec (step k _ (rootSeq N e c h0 step k).2)).2)
  | (simp only [rootSeq]; exact (Classical.choose_spec (step k _ (rootSeq N e c h0 step k).2)).2)

/-! ## Eisenstein -/

lemma irred_X_pow_sub {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {ϖ : R} (hϖ : Irreducible ϖ) {n : ℕ}
    (hn : 0 < n) : Irreducible (X ^ n - C (algebraMap R F ϖ) : F[X]) := by
  have hmon : (X ^ n - C ϖ : R[X]).Monic := monic_X_pow_sub_C ϖ hn.ne'
  have hdeg : (X ^ n - C ϖ : R[X]).natDegree = n := natDegree_X_pow_sub_C
  have hmem : ϖ ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal ϖ).mpr (mem_nonunits_iff.mpr hϖ.not_isUnit)
  have hmax : (IsLocalRing.maximalIdeal R).IsMaximal := inferInstance
  have hE : (X ^ n - C ϖ : R[X]).IsEisensteinAt (IsLocalRing.maximalIdeal R) := by
    refine hmon.isEisensteinAt_of_mem_of_notMem hmax.ne_top ?_ ?_
    · intro k hk
      rw [hdeg] at hk
      rw [coeff_sub, coeff_X_pow, coeff_C, if_neg hk.ne]
      by_cases hk0 : k = 0
      · rw [if_pos hk0, zero_sub]
        exact neg_mem hmem
      · rw [if_neg hk0, sub_zero]
        exact Ideal.zero_mem _
    · rw [coeff_sub, coeff_X_pow, coeff_C, if_neg hn.ne, if_pos rfl, zero_sub, Ideal.neg_mem_iff,
        hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨d, hd⟩
      apply hϖ.not_isUnit
      have h2 : ϖ * (ϖ * d) = ϖ * 1 := by
        rw [mul_one, ← mul_assoc, ← pow_two, ← hd]
      have h3 : ϖ * d = 1 := mul_left_cancel₀ hϖ.ne_zero h2
      exact ⟨⟨ϖ, d, h3, by rw [mul_comm]; exact h3⟩, rfl⟩
  have hirr : Irreducible (X ^ n - C ϖ : R[X]) :=
    hE.irreducible hmax.isPrime hmon.isPrimitive (by rw [hdeg]; exact hn)
  have hmap : Irreducible ((X ^ n - C ϖ : R[X]).map (algebraMap R F)) := by
    first
    | exact (hmon.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hirr
    | exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hmon).mp hirr
    | exact (hmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hirr
  simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    using hmap

/-! ## Galois-theoretic helpers -/

section galois

variable {K T : Type} [Field K] [Field T] [Algebra K T]

lemma mem_adjoin_of_mem {S : Set T} {y : T} (h : y ∈ S) : y ∈ IntermediateField.adjoin K S := by
  first
  | exact IntermediateField.subset_adjoin K S h
  | exact IntermediateField.subset_adjoin (F := K) (S := S) h
  | exact IntermediateField.subset_adjoin _ _ h

lemma fix_mem_fixedField {τ : T ≃ₐ[K] T} {t : T} (h : τ t = t) :
    t ∈ IntermediateField.fixedField (Subgroup.zpowers τ) := by
  rw [IntermediateField.mem_fixedField_iff]
  intro f hf
  have hs : τ ∈ MulAction.stabilizer (T ≃ₐ[K] T) t := by
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
    exact h
  have hle : Subgroup.zpowers τ ≤ MulAction.stabilizer (T ≃ₐ[K] T) t :=
    Subgroup.zpowers_le.mpr hs
  have hf' := hle hf
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hf'
  exact hf'

lemma eval_closed [Algebra.IsIntegral K T] (a b : T) :
    IsClosed {τ : T ≃ₐ[K] T | τ a = b} := by
  by_cases h : ∃ τ1 : T ≃ₐ[K] T, τ1 a = b
  · obtain ⟨τ1, h1⟩ := h
    have hS : IsClosed (MulAction.stabilizer (T ≃ₐ[K] T) a : Set (T ≃ₐ[K] T)) :=
      Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral a)
    have heq : {τ : T ≃ₐ[K] T | τ a = b} =
        (fun τ => τ1⁻¹ * τ) ⁻¹' (MulAction.stabilizer (T ≃ₐ[K] T) a : Set (T ≃ₐ[K] T)) := by
      ext τ
      constructor
      · intro hτ
        have hτ0 : τ a = b := hτ
        show (τ1⁻¹ * τ) ∈ MulAction.stabilizer (T ≃ₐ[K] T) a
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
          AlgEquiv.symm_apply_eq]
        exact hτ0.trans h1.symm
      · intro hτ
        have hτ' : (τ1⁻¹ * τ) ∈ MulAction.stabilizer (T ≃ₐ[K] T) a := hτ
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
          AlgEquiv.symm_apply_eq] at hτ'
        show τ a = b
        exact hτ'.trans h1
    rw [heq]
    exact hS.preimage (continuous_const.mul continuous_id)
  · have hempty : {τ : T ≃ₐ[K] T | τ a = b} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro τ hτ
      exact h ⟨τ, hτ⟩
    rw [hempty]
    exact isClosed_empty

lemma fd_le_adjoin_finset (E : IntermediateField K T) [hE : FiniteDimensional K E] :
    ∃ t : Finset T, E ≤ IntermediateField.adjoin K (t : Set T) := by
  classical
  first
  | (have hfg : E.FG := by
       apply IntermediateField.fg_of_fg_toSubalgebra
       apply Subalgebra.fg_of_fg_toSubmodule
       exact Module.Finite.iff_fg.mp hE
     obtain ⟨t, htf, hte⟩ := IntermediateField.fg_def.mp hfg
     refine ⟨htf.toFinset, ?_⟩
     simp only [Set.Finite.coe_toFinset, hte, le_refl])
  | (let b := Module.finBasis K E
     refine ⟨Finset.univ.image (fun i => (b i : T)), ?_⟩
     intro e he
     have h1 := congrArg (fun y : E => (y : T)) (b.sum_repr ⟨e, he⟩)
     simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h1
     rw [← h1]
     exact sum_mem fun i _ => IntermediateField.smul_mem _ (mem_adjoin_of_mem (by simp)))

end galois

/-! ## The core argument -/

theorem core {K T : Type} [Field K] [Field T] [Algebra K T] [IsGalois K T]
    (U : IntermediateField K T) [IsGalois K U]
    (P : ℕ → Prop) (hP1 : P 1) (hPmul : ∀ a b, P a → P b → P (a * b))
    (hPpos : ∀ n, P n → 0 < n)
    (c : K) (hc : c ≠ 0)
    (hirr : ∀ n, 0 < n → Irreducible (X ^ n - C (algebraMap K U c)))
    (hsplit : ∀ n, P n → (X ^ n - C (algebraMap K T c)).Splits)
    (hunity : ∀ (x : T) (n : ℕ), P n → x ^ n = 1 → x ∈ U)
    (hgen : U ⊔ IntermediateField.adjoin K
      {x : T | ∃ n, P n ∧ x ^ n = algebraMap K T c} = ⊤) :
    ∃ s : (U ≃ₐ[K] U) →* (T ≃ₐ[K] T), Continuous s ∧
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := T) U).comp s = MonoidHom.id _ := by
  classical
  haveI hGUT : IsGalois U T := by
    first
    | exact inferInstance
    | exact IsGalois.tower_top_of_isGalois K U T
  haveI hNUT : Normal U T := by
    first
    | exact inferInstance
    | exact hGUT.to_normal
  haveI hIT : Algebra.IsIntegral K T := by
    first
    | exact inferInstance
    | exact ⟨fun x => IsGalois.integral K x⟩
    | exact ⟨fun x => IsGalois.integral x⟩
  have hintU : ∀ u : U, IsIntegral K u := by
    intro u
    first
    | exact IsGalois.integral K u
    | exact IsGalois.integral u
    | exact Algebra.IsIntegral.isIntegral u
  haveI hcpt : CompactSpace (T ≃ₐ[K] T) := by
    first
    | exact inferInstance
    | exact (InfiniteGalois.continuousMulEquivToLimit K T).symm.toHomeomorph.compactSpace
    | exact Homeomorph.compactSpace (InfiniteGalois.continuousMulEquivToLimit K T).symm.toHomeomorph
  -- basic facts about `c`
  have hcT : algebraMap K T c = algebraMap U T (algebraMap K U c) :=
    IsScalarTower.algebraMap_apply K U T c
  have hcT0 : algebraMap K T c ≠ 0 := by
    intro h
    apply hc
    have h' : algebraMap K T c = algebraMap K T 0 := by rw [h, map_zero]
    exact (algebraMap K T).injective h'
  -- conjugacy of roots over `U`
  have hmin : ∀ n, 0 < n → ∀ y : T, y ^ n = algebraMap K T c →
      minpoly U y = X ^ n - C (algebraMap K U c) := by
    intro n hn y hy
    refine (minpoly.eq_of_irreducible_of_monic (hirr n hn) ?_
      (monic_X_pow_sub_C _ hn.ne')).symm
    rw [map_sub, map_pow, aeval_X, aeval_C, hy, hcT, sub_self]
  have hconj : ∀ n, 0 < n → ∀ y z : T, y ^ n = algebraMap K T c → z ^ n = algebraMap K T c →
      ∃ ρ : T ≃ₐ[U] T, ρ y = z := by
    intro n hn y z hy hz
    have h1 : minpoly U z = minpoly U y := by rw [hmin n hn y hy, hmin n hn z hz]
    have horb : z ∈ MulAction.orbit (T ≃ₐ[U] T) y := by
      first
      | exact Normal.minpoly_eq_iff_mem_orbit.mp h1
      | exact (Normal.minpoly_eq_iff_mem_orbit U).mp h1
      | exact (Normal.minpoly_eq_iff_mem_orbit (F := U)).mp h1
      | exact (Normal.minpoly_eq_iff_mem_orbit _).mp h1
    obtain ⟨ρ, hρ⟩ := MulAction.mem_orbit_iff.mp horb
    refine ⟨ρ, ?_⟩
    rw [← AlgEquiv.smul_def]
    exact hρ
  -- the chain of degrees
  have hNP : ∀ k, P (chainN P k) := chainN_P hP1 hPmul
  have hNpos : ∀ k, 0 < chainN P k := fun k => hPpos _ (hNP k)
  have step : ∀ k (y : T), y ^ chainN P k = algebraMap K T c →
      ∃ z : T, z ^ chainN P (k + 1) = algebraMap K T c ∧ z ^ eN P k = y := by
    intro k y hy
    have hP' := hNP (k + 1)
    have hdeg : (X ^ chainN P (k + 1) - C (algebraMap K T c)).degree ≠ 0 := by
      rw [degree_X_pow_sub_C (hPpos _ hP')]
      first
      | exact_mod_cast (hPpos _ hP').ne'
      | exact Nat.cast_ne_zero.mpr (hPpos _ hP').ne'
      | simp [(hPpos _ hP').ne']
    obtain ⟨w, hw⟩ := (hsplit _ hP').exists_eval_eq_zero hdeg
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hw
    have hw' : (w ^ eN P k) ^ chainN P k = algebraMap K T c := by
      rw [← pow_mul, mul_comm, ← chainN_succ]
      exact hw
    obtain ⟨ρ, hρ⟩ := hconj _ (hNpos k) _ _ hw' hy
    refine ⟨ρ w, ?_, ?_⟩
    · rw [← map_pow, hw, hcT, AlgEquiv.commutes]
    · rw [← map_pow, hρ]
  have h0 : algebraMap K T c ^ chainN P 0 = algebraMap K T c := by rw [chainN_zero, pow_one]
  let x : ℕ → T := fun k => (rootSeq (chainN P) (eN P) (algebraMap K T c) h0 step k).1
  have hx : ∀ k, x k ^ chainN P k = algebraMap K T c := fun k =>
    (rootSeq (chainN P) (eN P) (algebraMap K T c) h0 step k).2
  have hxs : ∀ k, x (k + 1) ^ eN P k = x k := fun k =>
    rootSeq_succ (chainN P) (eN P) (algebraMap K T c) h0 step k
  -- `U` and the roots generate `T`
  have hgenL : ∀ L : IntermediateField K T, (∀ u : T, u ∈ U → u ∈ L) → (∀ k, x k ∈ L) →
      ∀ t : T, t ∈ L := by
    intro L hUL hxL t
    have hroots : IntermediateField.adjoin K {w : T | ∃ n, P n ∧ w ^ n = algebraMap K T c} ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨n, hn, hy⟩
      have hdvd := dvd_chainN (hPpos n hn) hn
      have hzn : (x n ^ (chainN P n / n)) ^ n = algebraMap K T c := by
        rw [← pow_mul, Nat.div_mul_cancel hdvd, hx]
      have hz0 : x n ^ (chainN P n / n) ≠ 0 := by
        intro h0'
        rw [h0', zero_pow (hPpos n hn).ne'] at hzn
        exact hcT0 hzn.symm
      have hyz : (y / x n ^ (chainN P n / n)) ^ n = 1 := by
        rw [div_pow, hy, hzn, div_self hcT0]
      have hm1 : y / x n ^ (chainN P n / n) ∈ L := hUL _ (hunity _ n hn hyz)
      have hm2 : x n ^ (chainN P n / n) ∈ L := pow_mem (hxL n) _
      have hyeq : y = y / x n ^ (chainN P n / n) * x n ^ (chainN P n / n) := by
        rw [div_mul_cancel₀ y hz0]
      rw [hyeq]
      exact mul_mem hm1 hm2
    have hUle : U ≤ L := fun u hu => hUL u hu
    have htop : (⊤ : IntermediateField K T) ≤ L := by
      rw [← hgen]
      exact sup_le hUle hroots
    exact htop IntermediateField.mem_top
  -- an automorphism fixing `U` and all roots is trivial
  have huniq1 : ∀ τ : T ≃ₐ[K] T, (∀ u : T, u ∈ U → τ u = u) → (∀ k, τ (x k) = x k) → τ = 1 := by
    intro τ hτU hτx
    have h := hgenL (IntermediateField.fixedField (Subgroup.zpowers τ))
      (fun u hu => fix_mem_fixedField (hτU u hu)) (fun k => fix_mem_fixedField (hτx k))
    refine AlgEquiv.ext fun t => ?_
    have ht := h t
    rw [IntermediateField.mem_fixedField_iff] at ht
    rw [AlgEquiv.one_apply]
    exact ht τ (Subgroup.mem_zpowers τ)
  -- existence of a lift fixing all roots, by compactness
  have hexists : ∀ σ : U ≃ₐ[K] U, ∃ τ : T ≃ₐ[K] T,
      (∀ u : U, τ (u : T) = (σ u : T)) ∧ ∀ k, τ (x k) = x k := by
    intro σ
    obtain ⟨τ0, hτ0⟩ : ∃ τ0 : T ≃ₐ[K] T,
        (AlgEquiv.restrictNormalHom (F := K) (K₁ := T) U) τ0 = σ := by
      first
      | exact AlgEquiv.restrictNormalHom_surjective U σ
      | exact (AlgEquiv.restrictNormalHom_surjective (E := U)) σ
      | exact (AlgEquiv.restrictNormalHom_surjective _) σ
    have hτ0u : ∀ u : U, τ0 (u : T) = (σ u : T) := by
      intro u
      rw [← hτ0]
      first
      | rw [AlgEquiv.restrictNormalHom_apply]
      | exact (AlgEquiv.restrictNormal_commutes τ0 U u).symm
    obtain ⟨Cs, hCs⟩ : ∃ Cs : ℕ → Set (T ≃ₐ[K] T), ∀ k, Cs k =
        (⋂ u : U, {τ : T ≃ₐ[K] T | τ (u : T) = (σ u : T)}) ∩ {τ : T ≃ₐ[K] T | τ (x k) = x k} :=
      ⟨_, fun k => rfl⟩
    have hCne : ∀ k, (Cs k).Nonempty := by
      intro k
      have h1 : (τ0 (x k)) ^ chainN P k = algebraMap K T c := by
        rw [← map_pow, hx, AlgEquiv.commutes]
      obtain ⟨ρ, hρ⟩ := hconj _ (hNpos k) _ _ h1 (hx k)
      refine ⟨(ρ.restrictScalars K) * τ0, ?_⟩
      rw [hCs]
      refine Set.mem_inter ?_ ?_
      · rw [Set.mem_iInter]
        intro u
        show ((ρ.restrictScalars K) * τ0) (u : T) = (σ u : T)
        rw [AlgEquiv.mul_apply, hτ0u, AlgEquiv.restrictScalars_apply]
        have hc' := ρ.commutes (σ u)
        first
        | exact hc'
        | (rw [IntermediateField.algebraMap_apply] at hc'; exact hc')
      · show ((ρ.restrictScalars K) * τ0) (x k) = x k
        rw [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, hρ]
    have hCdec : ∀ k, Cs (k + 1) ⊆ Cs k := by
      intro k τ hτ
      rw [hCs] at hτ ⊢
      refine Set.mem_inter (Set.mem_of_mem_inter_left hτ) ?_
      have h2' : τ (x (k + 1)) = x (k + 1) :=
        (Set.mem_of_mem_inter_right hτ : τ ∈ {τ : T ≃ₐ[K] T | τ (x (k + 1)) = x (k + 1)})
      show τ (x k) = x k
      rw [← hxs k, map_pow, h2']
    have hCcl : ∀ k, IsClosed (Cs k) := by
      intro k
      rw [hCs]
      exact (isClosed_iInter fun u => eval_closed _ _).inter (eval_closed _ _)
    obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Cs hCdec
      hCne (hCcl 0).isCompact hCcl
    have hk : ∀ k, τ ∈ Cs k := Set.mem_iInter.mp hτ
    refine ⟨τ, fun u => ?_, fun k => ?_⟩
    · have h0' := hk 0
      rw [hCs] at h0'
      exact Set.mem_iInter.mp (Set.mem_of_mem_inter_left h0') u
    · have hk' := hk k
      rw [hCs] at hk'
      exact (Set.mem_of_mem_inter_right hk' : τ ∈ {τ : T ≃ₐ[K] T | τ (x k) = x k})
  choose sec hsecU hsecx using hexists
  have huniq : ∀ σ : U ≃ₐ[K] U, ∀ τ : T ≃ₐ[K] T, (∀ u : U, τ (u : T) = (σ u : T)) →
      (∀ k, τ (x k) = x k) → sec σ = τ := by
    intro σ τ hτU hτx
    have h1 : (sec σ)⁻¹ * τ = 1 := by
      apply huniq1
      · intro t ht
        rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
        have e1 := hτU ⟨t, ht⟩
        have e2 := hsecU σ ⟨t, ht⟩
        exact e1.trans e2.symm
      · intro k
        rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hτx, hsecx]
    exact inv_mul_eq_one.mp h1
  let s : (U ≃ₐ[K] U) →* (T ≃ₐ[K] T) :=
    { toFun := sec
      map_one' := by
        show sec 1 = 1
        apply huniq
        · intro u
          rfl
        · intro k
          rfl
      map_mul' := by
        intro σ1 σ2
        show sec (σ1 * σ2) = sec σ1 * sec σ2
        apply huniq
        · intro u
          first
          | simp only [AlgEquiv.mul_apply, hsecU]
          | (rw [AlgEquiv.mul_apply (sec σ1), hsecU σ2 u, hsecU σ1 (σ2 u)]; rfl)
        · intro k
          first
          | simp only [AlgEquiv.mul_apply, hsecx]
          | rw [AlgEquiv.mul_apply, hsecx σ2 k, hsecx σ1 k] }
  refine ⟨s, ?_, ?_⟩
  · -- continuity
    apply continuous_of_continuousAt_one s
    rw [ContinuousAt, map_one, Filter.tendsto_def]
    intro A hA
    obtain ⟨E, hEfin, hEA⟩ := (krullTopology_mem_nhds_one_iff K T A).mp hA
    obtain ⟨t, htE⟩ := fd_le_adjoin_finset E
    have hall : ∀ y : T, y ∈ IntermediateField.adjoin K ((U : Set T) ∪ Set.range x) :=
      hgenL _ (fun u hu => mem_adjoin_of_mem (Or.inl hu))
        (fun k => mem_adjoin_of_mem (Or.inr ⟨k, rfl⟩))
    choose F hFS hFmem using fun y : T => IntermediateField.exists_finset_of_mem_adjoin (hall y)
    let G : Finset T := t.biUnion F
    let V : Set U := {u : U | (u : T) ∈ G}
    have hVfin : V.Finite :=
      Set.Finite.preimage (Subtype.val_injective.injOn) G.finite_toSet
    haveI : Finite V := hVfin.to_subtype
    haveI hE'fin : FiniteDimensional K (IntermediateField.adjoin K V) :=
      IntermediateField.finiteDimensional_adjoin (fun u _ => hintU u)
    refine (krullTopology_mem_nhds_one_iff K U _).mpr ⟨IntermediateField.adjoin K V, hE'fin, ?_⟩
    intro σ hσ
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ
    show s σ ∈ A
    apply hEA
    have hfixG : ∀ g ∈ G, (s σ) g = g := by
      intro g hg
      obtain ⟨y, hy, hgy⟩ := Finset.mem_biUnion.mp hg
      rcases hFS y hgy with hgU | ⟨k, rfl⟩
      · have h1 : sec σ g = (σ ⟨g, hgU⟩ : T) := hsecU σ ⟨g, hgU⟩
        have hgV : (⟨g, hgU⟩ : U) ∈ V := hg
        have h2 : σ ⟨g, hgU⟩ = ⟨g, hgU⟩ := hσ _ (mem_adjoin_of_mem hgV)
        rw [h2] at h1
        exact h1
      · exact hsecx σ k
    have hle : IntermediateField.adjoin K (G : Set T) ≤
        IntermediateField.fixedField (Subgroup.zpowers (s σ)) := by
      rw [IntermediateField.adjoin_le_iff]
      intro g hg
      exact fix_mem_fixedField (hfixG g hg)
    have hEle : E ≤ IntermediateField.adjoin K (G : Set T) := by
      refine le_trans htE ?_
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      have hsub : IntermediateField.adjoin K (F y : Set T) ≤ IntermediateField.adjoin K (G : Set T) := by
        rw [IntermediateField.adjoin_le_iff]
        intro g hg
        exact mem_adjoin_of_mem (Finset.mem_biUnion.mpr ⟨y, hy, hg⟩)
      exact hsub (hFmem y)
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hy' := (le_trans hEle hle) hy
    rw [IntermediateField.mem_fixedField_iff] at hy'
    exact hy' _ (Subgroup.mem_zpowers _)
  · -- section property
    apply MonoidHom.ext
    intro σ
    apply AlgEquiv.ext
    intro u
    apply Subtype.ext
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    first
    | (rw [AlgEquiv.restrictNormalHom_apply]; exact hsecU σ u)
    | exact (AlgEquiv.restrictNormal_commutes (s σ) U u).trans (hsecU σ u)

/-! ## Tame degrees -/

lemma tame_one {p : ℕ} (hp : p.Prime ∨ p = 0) : OMA.S_mo_17846.TameDegree p 1 := by
  unfold OMA.S_mo_17846.TameDegree
  refine ⟨Nat.one_pos, fun h => ?_⟩
  have h1 : p = 1 := Nat.dvd_one.mp h
  rcases hp with hp | hp
  · exact hp.ne_one h1
  · omega

lemma tame_mul {p : ℕ} (hp : p.Prime ∨ p = 0) {a b : ℕ}
    (ha : OMA.S_mo_17846.TameDegree p a) (hb : OMA.S_mo_17846.TameDegree p b) :
    OMA.S_mo_17846.TameDegree p (a * b) := by
  unfold OMA.S_mo_17846.TameDegree at *
  refine ⟨Nat.mul_pos ha.1 hb.1, fun h => ?_⟩
  rcases hp with hp | hp
  · rcases (Nat.Prime.dvd_mul hp).1 h with h' | h'
    · exact ha.2 h'
    · exact hb.2 h'
  · subst hp
    rw [zero_dvd_iff] at h
    exact (Nat.mul_pos ha.1 hb.1).ne' h

lemma tame_pos {p n : ℕ} (h : OMA.S_mo_17846.TameDegree p n) : 0 < n := by
  unfold OMA.S_mo_17846.TameDegree at h
  exact h.1

end OMA.mo_17846_proof

theorem OMA.solution : type_of% @OMA.S_mo_17846.main := by
  intro K T R _ _ _ _ U _ _ _ _ _ _ π ϖ hϖ hπ hsplit hunity hgen
  have hp : (ringChar (IsLocalRing.ResidueField R)).Prime ∨
      ringChar (IsLocalRing.ResidueField R) = 0 := by
    first
    | exact CharP.char_is_prime_or_zero (IsLocalRing.ResidueField R) _
    | exact CharP.char_is_prime_or_zero _
    | exact CharP.char_is_prime_or_zero (R := IsLocalRing.ResidueField R) _
  have hinj : Function.Injective (algebraMap R U) := by
    first
    | exact IsFractionRing.injective R U
    | exact IsFractionRing.injective (R := R) (K := U)
    | exact IsFractionRing.injective _ _
  have hc : π ≠ 0 := by
    intro h0
    apply hϖ.ne_zero
    have h1 : algebraMap R U ϖ = algebraMap R U 0 := by rw [hπ, h0, map_zero, map_zero]
    exact hinj h1
  exact OMA.mo_17846_proof.core U
    (OMA.S_mo_17846.TameDegree (ringChar (IsLocalRing.ResidueField R))) (OMA.mo_17846_proof.tame_one hp)
    (fun a b ha hb => OMA.mo_17846_proof.tame_mul hp ha hb)
    (fun n h => OMA.mo_17846_proof.tame_pos h) π hc
    (fun n hn => by rw [← hπ]; exact OMA.mo_17846_proof.irred_X_pow_sub hϖ hn)
    hsplit hunity hgen
