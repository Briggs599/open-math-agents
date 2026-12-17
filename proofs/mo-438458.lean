import OMAStatements.S_mo_438458
import Mathlib

/-!
# Proof of mo-438458

1. The adele ring is reduced (a product of a product of fields with a restricted product of
   fields). Conjugating the unipotent `(n₁, n₂)` by `γ` gives a unipotent `p`; its
   restriction to `L` is again unipotent, so `1 - p|_L` is nilpotent. Over a reduced ring the
   characteristic polynomial of a nilpotent endomorphism of a finite free module is `X ^ r`;
   evaluating at `1` gives `det (p|_L) = 1`, hence `modulus (det) = modulus 1 = 1`.
2. The section law with `ω 1 = 1` gives `f (γ (n₁,n₂) x) = f ((γ (n₁,n₂) γ⁻¹) (γ x)) = f (γ x)`.
3. Using 2 inside the integrand, the section factor is constant in `n`; pull it out and split
   the product integral with `integral_prod_mul`.
-/

open MeasureTheory

namespace OMA.mo_438458_proof

open OMA.S_mo_438458

theorem infinite_reduced (k : Type) [Field k] :
    IsReduced (NumberField.InfiniteAdeleRing k) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hx
  funext v
  refine IsReduced.eq_zero (x v) ⟨n, ?_⟩
  have h := congrFun hn v
  first
    | exact h
    | simpa using h

theorem finite_reduced (k : Type) [Field k] [NumberField k] :
    IsReduced (IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers k) k) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hx
  have hv : ∀ v, x v = (0 : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers k) k) v := by
    intro v
    refine IsReduced.eq_zero (x v) ⟨n, ?_⟩
    have h := congrArg
      (fun y : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers k) k => y v) hn
    first
      | exact h
      | simpa [RestrictedProduct.pow_apply] using h
  first
    | exact IsDedekindDomain.FiniteAdeleRing.ext (h := hv)
    | exact Subtype.ext (funext hv)
    | exact RestrictedProduct.ext hv

theorem adeles_reduced (k : Type) [Field k] [NumberField k] : IsReduced (Adeles k) := by
  haveI := infinite_reduced k
  haveI := finite_reduced k
  exact inferInstanceAs
    (IsReduced (NumberField.InfiniteAdeleRing k ×
      IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers k) k))

theorem det_eq_one_of_nil {R W : Type} [CommRing R] [IsReduced R] [AddCommGroup W]
    [Module R W] [Module.Free R W] [Module.Finite R W]
    (φ : Module.End R W) (h : IsNilpotent (φ - 1)) : LinearMap.det φ = 1 := by
  haveI : IsReduced (Polynomial R) := by
    first
      | exact inferInstance
      | exact ⟨fun p hp => Polynomial.ext fun i => by simpa using IsReduced.eq_zero _ ((Polynomial.isNilpotent_iff.mp hp) i)⟩
  have hN : IsNilpotent (1 - φ) := by
    have h' := h.neg
    rwa [neg_sub] at h'
  have hc : (1 - φ).charpoly = Polynomial.X ^ Fintype.card (Module.Free.ChooseBasisIndex R W) := by
    rw [← sub_eq_zero]
    apply IsNilpotent.eq_zero
    rw [LinearMap.charpoly_def]
    exact Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
      (hN.map (LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis R W)))
  have he := LinearMap.eval_charpoly (1 - φ) 1
  rw [hc, Polynomial.eval_pow, Polynomial.eval_X, one_pow, map_one, sub_sub_cancel] at he
  exact he.symm

theorem nil_restrict {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (L : Submodule R W) (p : W ≃ₗ[R] W) (hp : ∀ v ∈ L, p v ∈ L)
    (h : IsNilpotent (p.toLinearMap - 1)) :
    IsNilpotent ((p.toLinearMap.restrict hp) - 1) := by
  obtain ⟨m, hm⟩ := h
  have key : ∀ (j : ℕ) (l : L), ((((p.toLinearMap.restrict hp) - 1) ^ j) l : W) =
      ((p.toLinearMap - 1) ^ j) (l : W) := by
    intro j
    induction j with
    | zero => intro l; simp
    | succ j ih =>
      intro l
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      simp
  refine ⟨m, LinearMap.ext fun l => Subtype.ext ?_⟩
  rw [key, hm]
  simp

theorem nil_conj {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (g e : W ≃ₗ[R] W) (h : IsNilpotent (e.toLinearMap - 1)) :
    IsNilpotent ((g * e * g⁻¹).toLinearMap - 1) := by
  obtain ⟨m, hm⟩ := h
  have key : ∀ (j : ℕ) (w : W), (((g * e * g⁻¹).toLinearMap - 1) ^ j) w =
      g (((e.toLinearMap - 1) ^ j) (g.symm w)) := by
    intro j
    induction j with
    | zero => intro w; simp
    | succ j ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      simp
  refine ⟨m, LinearMap.ext fun w => ?_⟩
  rw [key, hm]
  simp

theorem nil_prod {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (a b : V ≃ₗ[R] V) (ha : IsNilpotent (a.toLinearMap - 1))
    (hb : IsNilpotent (b.toLinearMap - 1)) :
    IsNilpotent ((LinearEquiv.prodCongr a b).toLinearMap - 1) := by
  obtain ⟨ma, hma⟩ := ha
  obtain ⟨mb, hmb⟩ := hb
  have key : ∀ (j : ℕ) (x : V × V), (((LinearEquiv.prodCongr a b).toLinearMap - 1) ^ j) x =
      (((a.toLinearMap - 1) ^ j) x.1, ((b.toLinearMap - 1) ^ j) x.2) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, pow_succ',
        Module.End.mul_apply]
      simp
  refine ⟨ma + mb, LinearMap.ext fun x => ?_⟩
  rw [key, pow_eq_zero_of_le (Nat.le_add_right ma mb) hma,
    pow_eq_zero_of_le (Nat.le_add_left mb ma) hmb]
  simp

theorem detOn_eq_one {R W : Type} [CommRing R] [IsReduced R] [AddCommGroup W] [Module R W]
    (L : Submodule R W) [Module.Free R L] [Module.Finite R L]
    (p : W ≃ₗ[R] W) (hp : ∀ v ∈ L, p v ∈ L) (h : IsNilpotent (p.toLinearMap - 1)) :
    detOn L p hp = 1 :=
  det_eq_one_of_nil _ (nil_restrict L p hp h)

end OMA.mo_438458_proof

open OMA.mo_438458_proof in
theorem OMA.solution : type_of% @OMA.S_mo_438458.main := by
  intro k _ _ V _ _ G H embed hEmbed L _ _ γ N₁ N₂ M N₁k N₂k Mk h₁ h₂ hStab modulus hModulus
    ω hω f hSection φ₁ φ₂ g₁ g₂ _ _ _ μ₁ μ₂ μM _ _
  haveI := adeles_reduced k
  have part1 : ∀ (n₁ : N₁) (n₂ : N₂),
      modulus (OMA.S_mo_438458.detOn L (γ * embed (n₁.val, n₂.val) * γ⁻¹).val
        (hStab n₁ n₂)) = 1 := by
    intro n₁ n₂
    have hnil : IsNilpotent ((γ * embed (n₁.val, n₂.val) * γ⁻¹).val.toLinearMap - 1) := by
      have e : (γ * embed (n₁.val, n₂.val) * γ⁻¹).val =
          γ.val * LinearEquiv.prodCongr n₁.val.val n₂.val.val * γ.val⁻¹ := by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hEmbed]
      rw [e]
      exact nil_conj _ _ (nil_prod _ _ (h₁ n₁) (h₂ n₂))
    rw [detOn_eq_one L _ (hStab n₁ n₂) hnil, hModulus]
  have part2 : ∀ (n₁ : N₁) (n₂ : N₂) (x : H),
      f (γ * embed (n₁.val, n₂.val) * x) = f (γ * x) := by
    intro n₁ n₂ x
    have h := hSection (γ * embed (n₁.val, n₂.val) * γ⁻¹) (γ * x) (hStab n₁ n₂)
    rw [part1 n₁ n₂, hω, one_mul] at h
    rw [← h]
    congr 1
    simp only [mul_assoc, inv_mul_cancel_left]
  refine ⟨part1, part2, ?_⟩
  have hf : ∀ (n : OMA.S_mo_438458.LeftQuot N₁k × OMA.S_mo_438458.LeftQuot N₂k)
      (m : OMA.S_mo_438458.LeftQuot Mk),
      f (γ * embed (n.1.out.val, n.2.out.val) * embed m.out.val * embed (g₁, g₂)) =
        f (γ * embed m.out.val * embed (g₁, g₂)) := by
    intro n m
    have h := part2 n.1.out n.2.out (embed m.out.val * embed (g₁, g₂))
    simpa only [mul_assoc] using h
  simp_rw [hf]
  congr 1
  funext m
  rw [integral_const_mul]
  congr 1
  exact integral_prod_mul (fun n₁ : OMA.S_mo_438458.LeftQuot N₁k => φ₁ (n₁.out.val * m.out.val.1 * g₁))
    (fun n₂ : OMA.S_mo_438458.LeftQuot N₂k => φ₂ (n₂.out.val * m.out.val.2 * g₂))
