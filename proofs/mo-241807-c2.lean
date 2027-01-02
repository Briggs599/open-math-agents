import OMAStatements.S_mo_241807_c2
import Mathlib

/-! The determinant line of a space with `card I` coordinates has dimension one. A permutation of the
coordinates acts on it by the sign of the permutation: evaluate on a wedge of the standard basis
vectors, where it reorders the factors. The swap of two blocks of size `n` is a product of `n`
transpositions, so it acts by `(-1) ^ n = (-1) ^ (n * n)`. The flip of the tensor square of a line is
the identity. So every linear isomorphism between the two lines satisfies the relation. -/

namespace DetLineSwap

open scoped TensorProduct

theorem unit_smul {V : Type} [AddCommGroup V] [Module ℂ V] (u : ℤˣ) (x : V) :
    u • x = (((u : ℤˣ) : ℤ) : ℂ) • x := by
  rcases Int.units_eq_one_or u with h | h
  · rw [h]; simp
  · rw [h]; simp

/-- A permutation of the coordinates acts on the top exterior power by its sign. -/
theorem top_perm {I : Type} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I)
    (x : ⋀[ℂ]^(Fintype.card I) (I → ℂ)) :
    exteriorPower.map (Fintype.card I) (LinearMap.funLeft ℂ ℂ σ) x =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • x := by
  have h : exteriorPower.map (Fintype.card I) (LinearMap.funLeft ℂ ℂ σ) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) •
        (LinearMap.id : (⋀[ℂ]^(Fintype.card I) (I → ℂ)) →ₗ[ℂ] _) := by
    apply exteriorPower.linearMap_ext
    refine Module.Basis.ext_alternating (Pi.basisFun ℂ I) (fun v hv => ?_)
    have hb : Function.Bijective v :=
      (Fintype.bijective_iff_injective_and_card v).2 ⟨hv, Fintype.card_fin _⟩
    obtain ⟨ρ, hρ, hs⟩ : ∃ ρ : Equiv.Perm (Fin (Fintype.card I)),
        (∀ i, v (ρ i) = σ.symm (v i)) ∧ Equiv.Perm.sign ρ = Equiv.Perm.sign σ := by
      refine ⟨((Equiv.ofBijective v hb).trans σ.symm).trans (Equiv.ofBijective v hb).symm,
        fun i => (Equiv.ofBijective v hb).apply_symm_apply (σ.symm (v i)), ?_⟩
      exact (Equiv.Perm.sign_trans_trans_symm σ.symm (Equiv.ofBijective v hb)).trans
        (Equiv.Perm.sign_symm σ)
    have hf : (⇑(LinearMap.funLeft ℂ ℂ σ) ∘ fun i => Pi.basisFun ℂ I (v i)) =
        (fun i => Pi.basisFun ℂ I (v i)) ∘ ρ := by
      funext i j
      show (Pi.basisFun ℂ I (v i)) (σ j) = (Pi.basisFun ℂ I (v (ρ i))) j
      rw [hρ, Pi.basisFun_apply, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
      by_cases hj : σ j = v i
      · rw [if_pos hj, if_pos ((Equiv.eq_symm_apply σ).2 hj)]
      · rw [if_neg hj, if_neg (fun h' => hj ((Equiv.eq_symm_apply σ).1 h'))]
    rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
      LinearMap.smul_apply, LinearMap.id_apply, exteriorPower.map_apply_ιMulti, hf,
      AlternatingMap.map_perm, hs]
    exact unit_smul _ _
  rw [h, LinearMap.smul_apply, LinearMap.id_apply]

/-- The determinant line has dimension one. -/
theorem line_rank (I : Type) [Fintype I] :
    Module.finrank ℂ (⋀[ℂ]^(Fintype.card I) (I → ℂ)) = 1 := by
  rw [exteriorPower.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.choose_self]

/-- On the tensor square of a line the flip is the identity. -/
theorem flip_line {V : Type} [AddCommGroup V] [Module ℂ V] (h : Module.finrank ℂ V = 1)
    (x y : V) : x ⊗ₜ[ℂ] y = y ⊗ₜ[ℂ] x := by
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨a, rfl⟩ := hv x
  obtain ⟨b, rfl⟩ := hv y
  rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, mul_comm]

theorem sign_swap_blocks (n : ℕ) :
    Equiv.Perm.sign (OMA.S_mo_241807_c2.swapComponents n) = (-1) ^ n := by
  have h2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  unfold OMA.S_mo_241807_c2.swapComponents
  rw [Equiv.Perm.sign_prodCongrLeft]
  simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem cast_sign (n : ℕ) :
    (((Equiv.Perm.sign (OMA.S_mo_241807_c2.swapComponents n) : ℤˣ) : ℤ) : ℂ) = (-1) ^ n := by
  rw [sign_swap_blocks]
  simp

theorem sq_sign (n : ℕ) : (-1 : ℂ) ^ (n * n) = (-1) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [(h.mul_left n).neg_one_pow, h.neg_one_pow]
  · rw [(h.mul h).neg_one_pow, h.neg_one_pow]

end DetLineSwap

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_241807_c2.main := by
  intro n
  have hr : Module.finrank ℂ (OMA.S_mo_241807_c2.DetLine (Fin n) ⊗[ℂ]
      OMA.S_mo_241807_c2.DetLine (Fin n)) =
      Module.finrank ℂ (OMA.S_mo_241807_c2.DetLine (Fin 2 × Fin n)) := by
    have h1 : Module.finrank ℂ (OMA.S_mo_241807_c2.DetLine (Fin n)) = 1 :=
      DetLineSwap.line_rank (Fin n)
    have h2 : Module.finrank ℂ (OMA.S_mo_241807_c2.DetLine (Fin 2 × Fin n)) = 1 :=
      DetLineSwap.line_rank (Fin 2 × Fin n)
    exact Module.finrank_tensorProduct.trans (by rw [h1, h2, one_mul])
  refine ⟨LinearEquiv.ofFinrankEq _ _ hr, fun x y => ?_⟩
  have hx : x ⊗ₜ[ℂ] y = y ⊗ₜ[ℂ] x :=
    DetLineSwap.flip_line (DetLineSwap.line_rank (Fin n)) x y
  rw [hx, DetLineSwap.sq_sign, ← DetLineSwap.cast_sign n]
  exact DetLineSwap.top_perm (OMA.S_mo_241807_c2.swapComponents n) _
