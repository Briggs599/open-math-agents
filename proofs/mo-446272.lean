import OMAStatements.S_mo_446272

/-! Own disproof, in the case `m = 1` (the statement keeps all `m`). Let `G = {1, g₀}` with
`g₀ = -1 ∈ U(1)`. It is finite and acts freely away from `0` (`-v = v` forces `v = 0`), and
`det g₀ = -1 ≠ 1`. The invariant algebra is `ℂ[X²]`: writing any polynomial as `e + X o` with
`e, o ∈ ℂ[X²]` (induction), invariance under `X ↦ -X` forces `2 X o = 0`, so `o = 0`. Since `X²`
is transcendental, `ℂ[X²] ≅ MvPolynomial (Fin 1) ℂ`, which is smooth; so the quotient has a
crepant resolution by the first alternative of `hasCrepantResolution`. -/

namespace OMA.D268_446272

open OMA.S_mo_446272 MvPolynomial

/-- The element `-1` of `U(1)`. -/
def g0 : Matrix.unitaryGroup (Fin 1) ℂ :=
  ⟨-1, by rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul_neg, mul_one]⟩

theorem g0_sq : g0 * g0 = 1 :=
  Subtype.ext (by
    show (-1 : Matrix (Fin 1) (Fin 1) ℂ) * -1 = 1
    rw [neg_mul_neg, mul_one])

/-- The group `{1, g₀}`. -/
def G : Subgroup (Matrix.unitaryGroup (Fin 1) ℂ) := Subgroup.zpowers g0

theorem mem_G (g : Matrix.unitaryGroup (Fin 1) ℂ) (hg : g ∈ G) : g = 1 ∨ g = g0 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · left
    rw [zpow_mul, zpow_two, g0_sq, one_zpow]
  · right
    rw [zpow_add, zpow_mul, zpow_two, g0_sq, one_zpow, one_mul, zpow_one]

theorem g0_mem : g0 ∈ G := Subgroup.mem_zpowers g0

theorem finG : Finite G := by
  have hsub : (G : Set (Matrix.unitaryGroup (Fin 1) ℂ)) ⊆ {1, g0} := fun g hg => by
    rcases mem_G g hg with rfl | rfl <;> simp
  exact (Set.Finite.subset (Set.toFinite _) hsub).to_subtype

theorem fixG : ∀ g ∈ G, ∀ v : Fin 1 → ℂ, v ≠ 0 → g.val.mulVec v = v → g = 1 := by
  intro g hg v hv hgv
  rcases mem_G g hg with rfl | rfl
  · rfl
  · exfalso
    apply hv
    change (-1 : Matrix (Fin 1) (Fin 1) ℂ).mulVec v = v at hgv
    rw [Matrix.neg_mulVec, Matrix.one_mulVec] at hgv
    have h2 : (2 : ℂ) • v = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hgv]
      exact neg_add_cancel v
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem tau_X : pullbackPoly g0 (X 0) = -X 0 := by
  show MvPolynomial.aeval (fun i => ∑ j, C (g0.val i j) * X j) (X 0) = -X 0
  rw [MvPolynomial.aeval_X, Fin.sum_univ_one]
  show C ((-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) * X 0 = -X 0
  rw [Matrix.neg_apply, Matrix.one_apply_eq, map_neg, map_one, neg_one_mul]

theorem pullback_one (p : MvPolynomial (Fin 1) ℂ) : pullbackPoly 1 p = p := by
  have h : pullbackPoly (1 : Matrix.unitaryGroup (Fin 1) ℂ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    show MvPolynomial.aeval (fun i => ∑ j, C ((1 : Matrix.unitaryGroup (Fin 1) ℂ).val i j) * X j)
      (X 0) = X 0
    rw [MvPolynomial.aeval_X, Fin.sum_univ_one]
    show C ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) * X 0 = X 0
    rw [Matrix.one_apply_eq, map_one, one_mul]
  rw [h, AlgHom.id_apply]

theorem memS (p : MvPolynomial (Fin 1) ℂ) : p ∈ quotientAlgebra G ↔ pullbackPoly g0 p = p := by
  constructor
  · intro h
    have h' : ∀ g ∈ G, pullbackPoly g p = p := h
    exact h' g0 g0_mem
  · intro h
    show ∀ g ∈ G, pullbackPoly g p = p
    intro g hg
    rcases mem_G g hg with rfl | rfl
    · exact pullback_one p
    · exact h

/-- `ℂ[X²]`. -/
noncomputable abbrev A : Subalgebra ℂ (MvPolynomial (Fin 1) ℂ) :=
  Algebra.adjoin ℂ {(X 0 : MvPolynomial (Fin 1) ℂ) ^ 2}

theorem A_fix (a : MvPolynomial (Fin 1) ℂ) (ha : a ∈ A) : pullbackPoly g0 a = a := by
  have hle : A ≤ AlgHom.equalizer (pullbackPoly g0) (AlgHom.id ℂ _) := Algebra.adjoin_le (by
    rintro _ rfl
    show pullbackPoly g0 (X 0 ^ 2) = (AlgHom.id ℂ _) (X 0 ^ 2)
    rw [map_pow, tau_X, neg_sq, AlgHom.id_apply])
  exact hle ha

theorem decomp (p : MvPolynomial (Fin 1) ℂ) : ∃ e ∈ A, ∃ o ∈ A, p = e + X 0 * o := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a, ?_, 0, A.zero_mem, by rw [mul_zero, add_zero]⟩
    rw [← MvPolynomial.algebraMap_eq]
    exact A.algebraMap_mem a
  | add p q hp hq =>
    obtain ⟨e1, he1, o1, ho1, rfl⟩ := hp
    obtain ⟨e2, he2, o2, ho2, rfl⟩ := hq
    exact ⟨e1 + e2, A.add_mem he1 he2, o1 + o2, A.add_mem ho1 ho2, by ring⟩
  | mul_X p i hp =>
    obtain ⟨e, he, o, ho, rfl⟩ := hp
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact ⟨X 0 ^ 2 * o, A.mul_mem (Algebra.subset_adjoin (Set.mem_singleton _)) ho, e, he,
      by ring⟩

theorem invariant_mem_A (p : MvPolynomial (Fin 1) ℂ) (hp : pullbackPoly g0 p = p) : p ∈ A := by
  obtain ⟨e, he, o, ho, rfl⟩ := decomp p
  have h1 : pullbackPoly g0 (e + X 0 * o) = e - X 0 * o := by
    rw [map_add, map_mul, A_fix e he, A_fix o ho, tau_X]
    ring
  rw [h1] at hp
  have h2 : (2 * X 0 : MvPolynomial (Fin 1) ℂ) * o = 0 := by linear_combination -hp
  have h3 : o = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (mul_ne_zero two_ne_zero (X_ne_zero 0))
    · exact h
  rw [h3, mul_zero, add_zero]
  exact he

/-- The substitution `X ↦ X²`. -/
noncomputable def x2 : Fin 1 → MvPolynomial (Fin 1) ℂ := fun _ => X 0 ^ 2

theorem range_eq : (MvPolynomial.aeval (R := ℂ) x2).range = quotientAlgebra G := by
  have hA : A = (MvPolynomial.aeval (R := ℂ) x2).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    show Algebra.adjoin ℂ {(X 0 : MvPolynomial (Fin 1) ℂ) ^ 2} = Algebra.adjoin ℂ (Set.range x2)
    rw [show Set.range x2 = {(X 0 : MvPolynomial (Fin 1) ℂ) ^ 2} from
      Set.range_const (ι := Fin 1) (c := (X 0 : MvPolynomial (Fin 1) ℂ) ^ 2)]
  rw [← hA]
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ rfl
    exact (memS _).mpr (by rw [map_pow, tau_X, neg_sq])
  · intro p hp
    exact invariant_mem_A p ((memS p).mp hp)

theorem inj : Function.Injective (MvPolynomial.aeval (R := ℂ) x2) := by
  have ht : Transcendental ℂ (x2 default) :=
    (MvPolynomial.transcendental_X (R := ℂ) (0 : Fin 1)).pow (by norm_num)
  exact algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_unique_type_iff.mpr ht)

theorem smooth : Algebra.Smooth ℂ (quotientAlgebra G) := by
  haveI : Algebra.Smooth ℂ (MvPolynomial (Fin 1) ℂ) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_equiv
    ((AlgEquiv.ofInjective (MvPolynomial.aeval (R := ℂ) x2) inj).trans (Subalgebra.equivOfEq _ _ range_eq))

end OMA.D268_446272

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446272.main) := by
  intro h
  have hd := h 1 OMA.D268_446272.G OMA.D268_446272.finG OMA.D268_446272.fixG
    (Or.inl OMA.D268_446272.smooth) OMA.D268_446272.g0 OMA.D268_446272.g0_mem
  rw [Matrix.det_unique] at hd
  change (-1 : Matrix (Fin 1) (Fin 1) ℂ) default default = 1 at hd
  rw [Matrix.neg_apply, Matrix.one_apply_eq] at hd
  norm_num at hd
