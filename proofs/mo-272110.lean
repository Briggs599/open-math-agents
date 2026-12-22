import OMAStatements.S_mo_272110

namespace D265C

open Polynomial LaurentPolynomial

theorem clear (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ[T;T⁻¹]) :
    ∃ (N : ℕ) (M' : Matrix (Fin n) (Fin n) ℂ[X]),
      M'.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) = (T N : ℂ[T;T⁻¹]) • M := by
  choose e f hf using fun i j => LaurentPolynomial.exists_T_pow (M i j)
  refine ⟨∑ i, ∑ j, e i j, Matrix.of fun i j => f i j * X ^ (∑ i, ∑ j, e i j - e i j), ?_⟩
  ext i j
  have hle : e i j ≤ ∑ i, ∑ j, e i j :=
    (Finset.single_le_sum (f := fun j => e i j) (fun j _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, e i j) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ i))
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hf,
    Polynomial.toLaurent_X_pow]
  rw [mul_assoc, ← T_add, mul_comm]
  congr 2
  rw [Nat.cast_sub hle]
  ring

theorem det_dvd (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ[T;T⁻¹]) (hM : IsUnit M) (N : ℕ)
    (M' : Matrix (Fin n) (Fin n) ℂ[X])
    (h : M'.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) = (T N : ℂ[T;T⁻¹]) • M) :
    ∃ m : ℕ, M'.det ∣ X ^ m := by
  have hu : IsUnit (toLaurent M'.det : ℂ[T;T⁻¹]) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h, Matrix.det_smul]
    exact ((isUnit_T _).pow _).mul ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  obtain ⟨m, q', hq'⟩ := LaurentPolynomial.exists_T_pow (↑hu.unit⁻¹ : ℂ[T;T⁻¹])
  refine ⟨m, q', Polynomial.toLaurent_injective ?_⟩
  rw [Polynomial.toLaurent_X_pow, map_mul, hq', ← mul_assoc, hu.mul_val_inv, one_mul]

theorem snf (n : ℕ) (M' : Matrix (Fin n) (Fin n) ℂ[X]) (hdet : M'.det ≠ 0) :
    ∃ (U C : Matrix (Fin n) (Fin n) ℂ[X]) (a : Fin n → ℂ[X]), IsUnit U ∧ IsUnit C ∧
      M' = U * Matrix.diagonal a * C := by
  let b := Pi.basisFun ℂ[X] (Fin n)
  let f := M'.mulVecLin
  have hinj : Function.Injective f := fun v w hvw => by
    have h0 : Matrix.mulVec M' (v - w) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hvw
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)
  have hrk : Module.finrank ℂ[X] (LinearMap.range f) = Module.finrank ℂ[X] (Fin n → ℂ[X]) :=
    LinearMap.finrank_range_of_inj hinj
  obtain ⟨b', a, ab', hab⟩ := Submodule.exists_smith_normal_form_of_rank_eq b hrk
  let w : Module.Basis (Fin n) ℂ[X] (LinearMap.range f) := b.map (LinearEquiv.ofInjective f hinj)
  refine ⟨b.toMatrix b', ab'.toMatrix w, a, ?_, ?_, ?_⟩
  · letI := Module.Basis.invertibleToMatrix b b'
    exact isUnit_of_invertible _
  · letI := Module.Basis.invertibleToMatrix ab' w
    exact isUnit_of_invertible _
  · refine Matrix.ext fun k j => ?_
    have e1 : ((w j : LinearMap.range f) : Fin n → ℂ[X]) = f (b j) := by
      rw [Module.Basis.map_apply, LinearEquiv.ofInjective_apply]
    have key : (f (b j) : Fin n → ℂ[X]) = ∑ i, (ab'.repr (w j) i) • (a i • b' i) := by
      rw [← e1]
      conv_lhs => rw [← ab'.sum_repr (w j)]
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, hab]
    have e2 : M' k j = (f (b j)) k := by
      simp [f, b, Matrix.mulVec_single]
    calc M' k j = (f (b j)) k := e2
      _ = (∑ i, (ab'.repr (w j) i) • (a i • b' i)) k := by rw [key]
      _ = ∑ i, ((ab'.repr (w j) i) • (a i • b' i)) k := Finset.sum_apply _ _ _
      _ = ∑ i, b.toMatrix b' k i * a i * ab'.toMatrix w i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [b, Pi.smul_apply, smul_eq_mul, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
          ring
      _ = (b.toMatrix b' * Matrix.diagonal a * ab'.toMatrix w) k j := by
          rw [Matrix.mul_apply]
          simp only [Matrix.mul_diagonal]

end D265C

open Polynomial LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_272110.main := by
  intro n M hM
  obtain ⟨N, M', hM'⟩ := D265C.clear n M
  obtain ⟨m, hm⟩ := D265C.det_dvd n M hM N M' hM'
  have hdet : M'.det ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff] at hm
    exact pow_ne_zero m Polynomial.X_ne_zero hm
  obtain ⟨U, C, a, hU, hC, hfac⟩ := D265C.snf n M' hdet
  have hdiv : ∀ i, a i ∣ X ^ m := by
    intro i
    refine dvd_trans ?_ hm
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) _) _
  choose jj hjj hass using fun i => (dvd_prime_pow Polynomial.prime_X m).mp (hdiv i)
  let u : Fin n → (Polynomial ℂ)ˣ := fun i => Classical.choose (hass i)
  have hu : ∀ i, a i * ((u i : (Polynomial ℂ)ˣ) : Polynomial ℂ) = X ^ jj i :=
    fun i => Classical.choose_spec (hass i)
  let lam0 : Fin n → ℤ := fun i => (jj i : ℤ) - N
  let σ := Tuple.sort (fun i => -lam0 i)
  have hmono := Tuple.monotone_sort (fun i => -lam0 i)
  let B0 := Matrix.diagonal (fun i => ((u i)⁻¹ : (Polynomial ℂ)ˣ).val) * C
  have hB0 : IsUnit B0 := by
    refine IsUnit.mul ?_ hC
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun i => Units.isUnit _
  have hM'fac : M' = U * Matrix.diagonal (fun i => X ^ jj i) * B0 := by
    have hd : Matrix.diagonal a = Matrix.diagonal (fun i => X ^ jj i) *
        Matrix.diagonal (fun i => ((u i)⁻¹ : (Polynomial ℂ)ˣ).val) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      show a i = X ^ jj i * (((u i)⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ)
      rw [← hu i, mul_assoc, Units.mul_inv, mul_one]
    rw [hfac, hd]
    simp only [B0, Matrix.mul_assoc]
  have hMM : M = (T (-(N : ℤ)) : ℂ[T;T⁻¹]) • M'.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) := by
    rw [hM', smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  refine ⟨lam0 ∘ σ, U.submatrix id σ, B0.submatrix σ id, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact neg_le_neg_iff.mp (hmono hxy)
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_permute']
    exact ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom _)).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_permute]
    exact ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom _)).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hB0)
  · have hd : ((T (-(N : ℤ)) : ℂ[T;T⁻¹]) • fun i => (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) (X ^ jj i)) =
        (fun i => T (lam0 i)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Polynomial.toLaurent_X_pow]
      rw [← T_add]
      congr 1
      show -(N : ℤ) + (jj i : ℤ) = (jj i : ℤ) - N
      ring
    have hdg : Matrix.diagonal (fun i => (T ((lam0 ∘ σ) i) : ℂ[T;T⁻¹])) =
        (Matrix.diagonal (fun i => (T (lam0 i) : ℂ[T;T⁻¹]))).submatrix σ σ := by
      rw [Matrix.submatrix_diagonal_equiv]
      try rfl
    have hR : (U.submatrix id σ).map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) *
        Matrix.diagonal (fun i => (T ((lam0 ∘ σ) i) : ℂ[T;T⁻¹])) *
        (B0.submatrix σ id).map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) =
        U.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) * Matrix.diagonal (fun i => T (lam0 i)) *
        B0.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) := by
      rw [← Matrix.submatrix_map, ← Matrix.submatrix_map, hdg, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    have hL : (T (-(N : ℤ)) : ℂ[T;T⁻¹]) •
        (U * Matrix.diagonal (fun i => X ^ jj i) * B0).map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) =
        U.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) * Matrix.diagonal (fun i => T (lam0 i)) *
        B0.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero _), ← Matrix.smul_mul,
        ← Matrix.mul_smul, ← Matrix.diagonal_smul, hd]
    rw [hMM, hM'fac, hL]
    exact hR.symm
