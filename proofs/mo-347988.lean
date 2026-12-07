import OMAStatements.S_mo_347988

namespace OMA.S_mo_347988
open MvPolynomial Matrix

theorem main' : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (d : ℕ) (_ : 2 ≤ d) (b : Module.Basis (Fin d) ℚ F),
    ¬ Function.Surjective (algebraMap (MvPolynomial (Fin d) ℚ)
      (Localization.Away (normForm F b))) := by
  intro F _ _ _ d hd b hsurj
  have h0 : MvPolynomial.eval (0 : Fin d → ℚ) (normForm F b) = 0 := by
    unfold normForm
    refine (RingHom.map_det (MvPolynomial.eval (0 : Fin d → ℚ))
      (Matrix.of fun i j => ∑ k, C (b.repr (b k * b j) i) * X k :
          Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) ℚ))).trans ?_
    have : (RingHom.mapMatrix (MvPolynomial.eval (0 : Fin d → ℚ)))
        (Matrix.of fun i j => ∑ k, C (b.repr (b k * b j) i) * X k :
          Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) ℚ)) = 0 := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
      simp
    rw [this]
    haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact Matrix.det_zero
  have h1 : MvPolynomial.eval (fun k => b.repr 1 k) (normForm F b) = 1 := by
    unfold normForm
    refine (RingHom.map_det (MvPolynomial.eval (fun k => b.repr 1 k))
      (Matrix.of fun i j => ∑ k, C (b.repr (b k * b j) i) * X k :
          Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) ℚ))).trans ?_
    have : (RingHom.mapMatrix (MvPolynomial.eval (fun k => b.repr 1 k)))
        (Matrix.of fun i j => ∑ k, C (b.repr (b k * b j) i) * X k :
          Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) ℚ)) = 1 := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have key : ∑ k, b.repr (b k * b j) i * b.repr 1 k
          = b.repr (∑ k, b.repr 1 k • (b k * b j)) i := by
        rw [map_sum, Finsupp.finset_sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      rw [key]
      have hs : ∑ k, b.repr 1 k • (b k * b j) = b j := by
        simp_rw [← smul_mul_assoc]
        rw [← Finset.sum_mul, b.sum_repr, one_mul]
      rw [hs, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [this, Matrix.det_one]
  have hne : normForm F b ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  obtain ⟨p, hp⟩ := hsurj (IsLocalization.Away.invSelf (normForm F b))
  have hinj := IsLocalization.injective (Localization.Away (normForm F b))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  have hnp : normForm F b * p = 1 :=
    hinj (by rw [map_mul, hp, IsLocalization.Away.mul_invSelf, map_one])
  have := congrArg (MvPolynomial.eval (0 : Fin d → ℚ)) hnp
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this
end OMA.S_mo_347988

theorem OMA.solution : type_of% @OMA.S_mo_347988.main := OMA.S_mo_347988.main'
