import OMAStatements.S_mo_232380
import Mathlib

namespace D266mo232380
open OMA.S_mo_232380

section lin
variable {K : Type*} [CommRing K] {n : ℕ}

theorem linePoly_C (A X : Matrix (Fin n) (Fin n) K) (a : K) :
    linePoly A X (MvPolynomial.C a) = Polynomial.C a := by
  unfold linePoly
  rw [MvPolynomial.eval₂_C]

theorem linePoly_add (A X : Matrix (Fin n) (Fin n) K) (p q : MvPolynomial (Fin n × Fin n) K) :
    linePoly A X (p + q) = linePoly A X p + linePoly A X q := by
  unfold linePoly
  rw [MvPolynomial.eval₂_add]

theorem linePoly_mul (A X : Matrix (Fin n) (Fin n) K) (p q : MvPolynomial (Fin n × Fin n) K) :
    linePoly A X (p * q) = linePoly A X p * linePoly A X q := by
  unfold linePoly
  rw [MvPolynomial.eval₂_mul]

theorem linePoly_X (A X : Matrix (Fin n) (Fin n) K) (ij : Fin n × Fin n) :
    linePoly A X (MvPolynomial.X ij) =
      Polynomial.C (A ij.1 ij.2) + Polynomial.C (X ij.1 ij.2) * Polynomial.X := by
  unfold linePoly
  rw [MvPolynomial.eval₂_X]

theorem coeff1_mul_line (f : Polynomial K) (a b : K) :
    (f * (Polynomial.C a + Polynomial.C b * Polynomial.X)).coeff 1 =
      f.coeff 1 * a + f.coeff 0 * b := by
  rw [mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]

theorem coeff0_mul_line (f : Polynomial K) (a b : K) :
    (f * (Polynomial.C a + Polynomial.C b * Polynomial.X)).coeff 0 = f.coeff 0 * a := by
  rw [Polynomial.mul_coeff_zero]
  simp

theorem coeff0_line (A X Y : Matrix (Fin n) (Fin n) K) (p : MvPolynomial (Fin n × Fin n) K) :
    (linePoly A X p).coeff 0 = (linePoly A Y p).coeff 0 := by
  induction p using MvPolynomial.induction_on
  · rename_i a
    rw [linePoly_C, linePoly_C]
  · rename_i p q hp hq
    rw [linePoly_add, linePoly_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]
  · rename_i p ij hp
    rw [linePoly_mul, linePoly_mul, linePoly_X, linePoly_X, coeff0_mul_line, coeff0_mul_line, hp]

theorem coeff1_lin (A X Y : Matrix (Fin n) (Fin n) K) (a b : K)
    (p : MvPolynomial (Fin n × Fin n) K) :
    (linePoly A (a • X + b • Y) p).coeff 1 =
      a * (linePoly A X p).coeff 1 + b * (linePoly A Y p).coeff 1 := by
  induction p using MvPolynomial.induction_on
  · rename_i c
    rw [linePoly_C, linePoly_C, linePoly_C, Polynomial.coeff_C]
    simp
  · rename_i p q hp hq
    rw [linePoly_add, linePoly_add, linePoly_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_add, hp, hq]
    ring
  · rename_i p ij hp
    rw [linePoly_mul, linePoly_mul, linePoly_mul, linePoly_X, linePoly_X, linePoly_X,
      coeff1_mul_line, coeff1_mul_line, coeff1_mul_line, hp,
      coeff0_line A (a • X + b • Y) X p, coeff0_line A Y X p]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

theorem diffRep_add {d : ℕ} (ρ : PolyGLRep K n d) (X Y : Matrix (Fin n) (Fin n) K) :
    diffRep ρ (X + Y) = diffRep ρ X + diffRep ρ Y := by
  funext r c
  have h := coeff1_lin 1 X Y 1 1 (ρ.poly r c)
  simp only [one_smul, one_mul] at h
  show (linePoly 1 (X + Y) (ρ.poly r c)).coeff 1 =
    (linePoly 1 X (ρ.poly r c)).coeff 1 + (linePoly 1 Y (ρ.poly r c)).coeff 1
  exact h

theorem diffRep_smul {d : ℕ} (ρ : PolyGLRep K n d) (a : K) (X : Matrix (Fin n) (Fin n) K) :
    diffRep ρ (a • X) = a • diffRep ρ X := by
  funext r c
  have h := coeff1_lin 1 X X a 0 (ρ.poly r c)
  simp only [zero_smul, add_zero, zero_mul] at h
  show (linePoly 1 (a • X) (ρ.poly r c)).coeff 1 = a * (linePoly 1 X (ρ.poly r c)).coeff 1
  exact h

theorem linePoly_eval (A X : Matrix (Fin n) (Fin n) K) (t : K)
    (p : MvPolynomial (Fin n × Fin n) K) :
    (linePoly A X p).eval t = MvPolynomial.eval (fun ij : Fin n × Fin n =>
      (A + t • X) ij.1 ij.2) p := by
  induction p using MvPolynomial.induction_on
  · rename_i a
    rw [linePoly_C, Polynomial.eval_C, MvPolynomial.eval_C]
  · rename_i p q hp hq
    rw [linePoly_add, Polynomial.eval_add, hp, hq, map_add]
  · rename_i p ij hp
    rw [linePoly_mul, Polynomial.eval_mul, hp, map_mul, linePoly_X, MvPolynomial.eval_X]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

end lin

section field
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The line `1 + t X` is invertible for infinitely many `t`. -/
theorem infinite_invertible (X : Matrix (Fin n) (Fin n) K) :
    Set.Infinite {t : K | IsInvertible (1 + t • X)} := by
  classical
  let P : Polynomial K := Matrix.det (1 + (Polynomial.X : Polynomial K) • X.map Polynomial.C)
  have hev : ∀ t : K, P.eval t = Matrix.det (1 + t • X) := by
    intro t
    show Polynomial.eval t (Matrix.det (1 + (Polynomial.X : Polynomial K) • X.map Polynomial.C)) = _
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases h : i = j
    · subst h
      simp [Matrix.one_apply_eq] <;> ring
    · simp [Matrix.one_apply_ne h] <;> ring
  have hP : P ≠ 0 := by
    intro h
    have := hev 0
    rw [h, Polynomial.eval_zero, zero_smul, add_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hfin : Set.Finite {t : K | P.eval t = 0} := by
    have := (P.roots.toFinset).finite_toSet
    refine this.subset ?_
    intro t ht
    simp only [Set.mem_setOf_eq] at ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP).2 ht
  have hinf : Set.Infinite {t : K | P.eval t ≠ 0} := by
    have h1 : {t : K | P.eval t ≠ 0} = {t : K | P.eval t = 0}ᶜ := by
      ext t; simp
    rw [h1]
    exact hfin.infinite_compl
  refine hinf.mono ?_
  intro t ht
  simp only [Set.mem_setOf_eq] at ht ⊢
  rw [hev] at ht
  have hu : IsUnit (1 + t • X).det := isUnit_iff_ne_zero.mpr ht
  exact ⟨(1 + t • X)⁻¹, Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

theorem gl_to_lie {d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (hT : IsGLEquivariant ρV ρW T) :
    IsLieEquivariant ρV ρW T := by
  intro X
  funext r c
  let Q : Polynomial K :=
    (∑ k, linePoly 1 X (ρW.poly r k) * Polynomial.C (T k c)) -
      ∑ k, Polynomial.C (T r k) * linePoly 1 X (ρV.poly k c)
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (infinite_invertible X).mono ?_
    intro t ht
    simp only [Set.mem_setOf_eq] at ht ⊢
    have h := congrFun (congrFun (hT _ ht) r) c
    simp only [PolyGLRep.act, evalMat, Matrix.mul_apply] at h
    show Polynomial.eval t Q = 0
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, linePoly_eval]
    rw [sub_eq_zero]
    exact h
  have h1 := congrArg (fun q => Polynomial.coeff q 1) hQ
  simp only [Q, Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_mul_C,
    Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h1
  simp only [Matrix.mul_apply, diffRep]
  rw [sub_eq_zero] at h1
  exact h1


instance instInfK : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective

theorem coeff0_eval (A X : Matrix (Fin n) (Fin n) K) (p : MvPolynomial (Fin n × Fin n) K) :
    (linePoly A X p).coeff 0 = MvPolynomial.eval (fun kl : Fin n × Fin n => A kl.1 kl.2) p := by
  rw [Polynomial.coeff_zero_eq_eval_zero, linePoly_eval, zero_smul, add_zero]

theorem pderivX_eval' (A : Matrix (Fin n) (Fin n) K) (kl ij : Fin n × Fin n) :
    MvPolynomial.eval (fun kl : Fin n × Fin n => A kl.1 kl.2)
      (MvPolynomial.pderiv kl (MvPolynomial.X ij : MvPolynomial (Fin n × Fin n) K)) =
      if kl = ij then 1 else 0 := by
  by_cases h : kl = ij
  · subst h
    rw [MvPolynomial.pderiv_X_self, map_one, if_pos rfl]
  · rw [if_neg h]
    first
    | rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h), map_zero]
    | rw [MvPolynomial.pderiv_X_of_ne h, map_zero]
    | simp [MvPolynomial.pderiv_X, Pi.single_apply, h, Ne.symm h]

theorem coeff1_pderiv (A Z : Matrix (Fin n) (Fin n) K) (p : MvPolynomial (Fin n × Fin n) K) :
    (linePoly A Z p).coeff 1 = ∑ ij : Fin n × Fin n, Z ij.1 ij.2 *
      MvPolynomial.eval (fun kl : Fin n × Fin n => A kl.1 kl.2) (MvPolynomial.pderiv ij p) := by
  induction p using MvPolynomial.induction_on
  · rename_i a
    rw [linePoly_C, Polynomial.coeff_C]
    simp [MvPolynomial.pderiv_C]
  · rename_i p q hp hq
    rw [linePoly_add, Polynomial.coeff_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [map_add, map_add, mul_add]
  · rename_i p ij hp
    rw [linePoly_mul, linePoly_X, coeff1_mul_line, hp, coeff0_eval]
    have expand : ∀ kl : Fin n × Fin n, Z kl.1 kl.2 *
        MvPolynomial.eval (fun kl : Fin n × Fin n => A kl.1 kl.2)
          (MvPolynomial.pderiv kl (p * MvPolynomial.X ij)) =
        A ij.1 ij.2 * (Z kl.1 kl.2 * MvPolynomial.eval (fun kl : Fin n × Fin n => A kl.1 kl.2)
          (MvPolynomial.pderiv kl p)) +
        MvPolynomial.eval (fun kl : Fin n × Fin n => A kl.1 kl.2) p *
          (Z kl.1 kl.2 * (if kl = ij then 1 else 0)) := by
      intro kl
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        pderivX_eval' A kl ij, MvPolynomial.eval_X]
      ring
    rw [Finset.sum_congr rfl (fun kl _ => expand kl), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hs : ∑ kl : Fin n × Fin n, Z kl.1 kl.2 * (if kl = ij then (1 : K) else 0) =
        Z ij.1 ij.2 := by
      simp [mul_ite, Finset.sum_ite_eq']
    rw [hs]
    ring

theorem line_right {d : ℕ} (ρ : PolyGLRep K n d) (X B : Matrix (Fin n) (Fin n) K)
    (r c : Fin d) : linePoly B (X * B) (ρ.poly r c) =
      ∑ k, linePoly 1 X (ρ.poly r k) * Polynomial.C (ρ.act B k c) := by
  apply Polynomial.funext
  intro t
  rw [linePoly_eval, Polynomial.eval_finset_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, linePoly_eval]
  have h := congrFun (congrFun (ρ.eval_mul (1 + t • X) B) r) c
  have e : B + t • (X * B) = (1 + t • X) * B := by
    rw [add_mul, one_mul, smul_mul_assoc]
  rw [e]
  simpa [evalMat, Matrix.mul_apply, PolyGLRep.act] using h

theorem line_left {d : ℕ} (ρ : PolyGLRep K n d) (X B : Matrix (Fin n) (Fin n) K)
    (r c : Fin d) : linePoly B (B * X) (ρ.poly r c) =
      ∑ k, Polynomial.C (ρ.act B r k) * linePoly 1 X (ρ.poly k c) := by
  apply Polynomial.funext
  intro t
  rw [linePoly_eval, Polynomial.eval_finset_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, linePoly_eval]
  have h := congrFun (congrFun (ρ.eval_mul B (1 + t • X)) r) c
  have e : B + t • (B * X) = B * (1 + t • X) := by
    rw [mul_add, mul_one, mul_smul_comm]
  rw [e]
  simpa [evalMat, Matrix.mul_apply, PolyGLRep.act] using h

theorem dir_right {d : ℕ} (ρ : PolyGLRep K n d) (X B : Matrix (Fin n) (Fin n) K) (r c : Fin d) :
    (linePoly B (X * B) (ρ.poly r c)).coeff 1 = ∑ k, diffRep ρ X r k * ρ.act B k c := by
  rw [line_right, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_mul_C]
  rfl

theorem dir_left {d : ℕ} (ρ : PolyGLRep K n d) (X B : Matrix (Fin n) (Fin n) K) (r c : Fin d) :
    (linePoly B (B * X) (ρ.poly r c)).coeff 1 = ∑ k, ρ.act B r k * diffRep ρ X k c := by
  rw [line_left, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul]
  rfl

theorem bracket {d : ℕ} (ρ : PolyGLRep K n d) (X Y : Matrix (Fin n) (Fin n) K) :
    diffRep ρ (matBracket X Y) = matBracket (diffRep ρ X) (diffRep ρ Y) := by
  funext r c
  set Z := matBracket X Y with hZdef
  set q : Polynomial K := ∑ ij : Fin n × Fin n, Polynomial.C (Z ij.1 ij.2) *
      linePoly 1 Y (MvPolynomial.pderiv ij (ρ.poly r c)) with hqdef
  have hq : ∀ s : K, q.eval s = (linePoly (1 + s • Y) Z (ρ.poly r c)).coeff 1 := by
    intro s
    rw [coeff1_pderiv, hqdef]
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, linePoly_eval]
  have key : Polynomial.X * q =
      (∑ k, Polynomial.C (diffRep ρ X r k) * linePoly 1 Y (ρ.poly k c)) -
        ∑ k, linePoly 1 Y (ρ.poly r k) * Polynomial.C (diffRep ρ X k c) := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_mul, Polynomial.eval_X, hq]
    simp only [Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, linePoly_eval]
    have hF2 := dir_right ρ X (1 + s • Y) r c
    have hF1 := dir_left ρ X (1 + s • Y) r c
    have e2 : X * (1 + s • Y) = (1 : K) • X + s • (X * Y) := by
      rw [mul_add, mul_one, mul_smul_comm, one_smul]
    have e1 : (1 + s • Y) * X = (1 : K) • X + s • (Y * X) := by
      rw [add_mul, one_mul, smul_mul_assoc, one_smul]
    rw [e2, coeff1_lin] at hF2
    rw [e1, coeff1_lin] at hF1
    have hZ : (linePoly (1 + s • Y) Z (ρ.poly r c)).coeff 1 =
        (linePoly (1 + s • Y) (X * Y) (ρ.poly r c)).coeff 1 -
          (linePoly (1 + s • Y) (Y * X) (ρ.poly r c)).coeff 1 := by
      have h := coeff1_lin (1 + s • Y) (X * Y) (Y * X) 1 (-1) (ρ.poly r c)
      have eZ : (1 : K) • (X * Y) + (-1 : K) • (Y * X) = Z := by
        rw [hZdef, one_smul, neg_one_smul, ← sub_eq_add_neg]
        rfl
      rw [eZ] at h
      rw [h]
      ring
    rw [hZ]
    have hfin : s * ((linePoly (1 + s • Y) (X * Y) (ρ.poly r c)).coeff 1 -
          (linePoly (1 + s • Y) (Y * X) (ρ.poly r c)).coeff 1) =
        (∑ k, diffRep ρ X r k * ρ.act (1 + s • Y) k c) -
          ∑ k, ρ.act (1 + s • Y) r k * diffRep ρ X k c := by
      rw [← hF2, ← hF1]
      ring
    exact hfin
  have h1 := congrArg (fun p => Polynomial.coeff p 1) key
  simp only [Polynomial.coeff_X_mul, Polynomial.coeff_sub, Polynomial.finset_sum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_mul_C] at h1
  rw [Polynomial.coeff_zero_eq_eval_zero, hq, zero_smul, add_zero] at h1
  show (linePoly 1 Z (ρ.poly r c)).coeff 1 =
    (diffRep ρ X * diffRep ρ Y - diffRep ρ Y * diffRep ρ X) r c
  rw [h1, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  rfl

theorem hw_part {d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (ν : Fin n → K) (v₀ : Fin d₁ → K) (hv : IsHighestWeightVector ρV ν v₀)
    (hspan : ∀ v : Fin d₁ → K, InLowerSpan ρV v₀ v) :
    (∀ T : Matrix (Fin d₂) (Fin d₁) K, IsGLEquivariant ρV ρW T →
      IsHighestWeightVector ρW ν (Matrix.mulVec T v₀)) ∧
    (∀ T₁ T₂ : Matrix (Fin d₂) (Fin d₁) K, IsGLEquivariant ρV ρW T₁ →
      IsGLEquivariant ρV ρW T₂ → Matrix.mulVec T₁ v₀ = Matrix.mulVec T₂ v₀ → T₁ = T₂) := by
  constructor
  · intro T hT
    have hL := gl_to_lie ρV ρW T hT
    constructor
    · intro k
      rw [Matrix.mulVec_mulVec, hL (matUnit k k), ← Matrix.mulVec_mulVec, hv.1 k,
        Matrix.mulVec_smul]
    · intro k hk
      rw [Matrix.mulVec_mulVec, hL _, ← Matrix.mulVec_mulVec, hv.2 k hk, Matrix.mulVec_zero]
  · intro T₁ T₂ h₁ h₂ h0
    have hL₁ := gl_to_lie ρV ρW T₁ h₁
    have hL₂ := gl_to_lie ρV ρW T₂ h₂
    have hall : ∀ v, InLowerSpan ρV v₀ v → Matrix.mulVec T₁ v = Matrix.mulVec T₂ v := by
      intro v hv'
      induction hv' with
      | gen => exact h0
      | add _ _ ihu ihw => rw [Matrix.mulVec_add, Matrix.mulVec_add, ihu, ihw]
      | smul c _ ih => rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ih]
      | lower k hk hu ih =>
        rename_i u
        set E := matUnit (K := K) (⟨k + 1, hk⟩ : Fin n) ⟨k, Nat.lt_of_succ_lt hk⟩
        calc Matrix.mulVec T₁ (Matrix.mulVec (diffRep ρV E) u)
            = Matrix.mulVec (T₁ * diffRep ρV E) u := by rw [Matrix.mulVec_mulVec]
          _ = Matrix.mulVec (diffRep ρW E * T₁) u := by rw [hL₁ E]
          _ = Matrix.mulVec (diffRep ρW E) (Matrix.mulVec T₁ u) := by rw [Matrix.mulVec_mulVec]
          _ = Matrix.mulVec (diffRep ρW E) (Matrix.mulVec T₂ u) := by rw [ih]
          _ = Matrix.mulVec (diffRep ρW E * T₂) u := by rw [Matrix.mulVec_mulVec]
          _ = Matrix.mulVec (T₂ * diffRep ρV E) u := by rw [hL₂ E]
          _ = Matrix.mulVec T₂ (Matrix.mulVec (diffRep ρV E) u) := by rw [Matrix.mulVec_mulVec]
    ext i j
    have h := congrFun (hall (Pi.single j 1) (hspan _)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-! ## Chevalley generation -/

theorem mu_mul_mu (i j l : Fin n) :
    (matUnit i j * matUnit j l : Matrix (Fin n) (Fin n) K) = matUnit i l := by
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases h1 : r = i <;> by_cases h2 : c = l <;> simp [matUnit, h1, h2]
  · intro m _ hm
    simp [matUnit, hm]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem mu_mul_mu_zero (i j k l : Fin n) (h : j ≠ k) :
    (matUnit i j * matUnit k l : Matrix (Fin n) (Fin n) K) = 0 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : m = j
  · subst hm
    simp [matUnit, h]
  · simp [matUnit, hm]

theorem mu_bracket (a m b : Fin n) (h : b ≠ a) :
    matBracket (matUnit a m) (matUnit m b) = (matUnit a b : Matrix (Fin n) (Fin n) K) := by
  unfold matBracket
  rw [mu_mul_mu, mu_mul_mu_zero m b a m h, sub_zero]

theorem diffRep_decomp {d : ℕ} (ρ : PolyGLRep K n d) (X : Matrix (Fin n) (Fin n) K) :
    diffRep ρ X = ∑ ab : Fin n × Fin n, X ab.1 ab.2 • diffRep ρ (matUnit ab.1 ab.2) := by
  funext r c
  rw [Matrix.sum_apply]
  show (linePoly 1 X (ρ.poly r c)).coeff 1 = _
  rw [coeff1_pderiv]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  show _ = X ab.1 ab.2 * (linePoly 1 (matUnit ab.1 ab.2) (ρ.poly r c)).coeff 1
  rw [coeff1_pderiv, Finset.sum_eq_single ab]
  · simp [matUnit]
  · intro ij _ hij
    have hne : ¬ (ij.1 = ab.1 ∧ ij.2 = ab.2) := fun h => hij (Prod.ext h.1 h.2)
    simp [matUnit, hne]
  · intro h
    exact absurd (Finset.mem_univ ab) h

theorem chev_to_lie {d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (hC : IsChevalleyEquivariant ρV ρW T) :
    IsLieEquivariant ρV ρW T := by
  obtain ⟨hD, hU, hLo⟩ := hC
  have hbr : ∀ X Y : Matrix (Fin n) (Fin n) K,
      diffRep ρW X * T = T * diffRep ρV X → diffRep ρW Y * T = T * diffRep ρV Y →
      diffRep ρW (matBracket X Y) * T = T * diffRep ρV (matBracket X Y) := by
    intro X Y hX hY
    rw [bracket, bracket]
    unfold matBracket
    calc (diffRep ρW X * diffRep ρW Y - diffRep ρW Y * diffRep ρW X) * T
        = diffRep ρW X * (diffRep ρW Y * T) - diffRep ρW Y * (diffRep ρW X * T) := by
          simp only [Matrix.sub_mul, Matrix.mul_assoc]
      _ = diffRep ρW X * (T * diffRep ρV Y) - diffRep ρW Y * (T * diffRep ρV X) := by
          rw [hY, hX]
      _ = (diffRep ρW X * T) * diffRep ρV Y - (diffRep ρW Y * T) * diffRep ρV X := by
          simp only [Matrix.mul_assoc]
      _ = (T * diffRep ρV X) * diffRep ρV Y - (T * diffRep ρV Y) * diffRep ρV X := by
          rw [hX, hY]
      _ = T * (diffRep ρV X * diffRep ρV Y - diffRep ρV Y * diffRep ρV X) := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]
  have hup : ∀ g : ℕ, ∀ a b : Fin n, b.val = a.val + g + 1 →
      diffRep ρW (matUnit a b) * T = T * diffRep ρV (matUnit a b) := by
    intro g
    induction g with
    | zero =>
      intro a b hab
      have hk : a.val + 1 < n := by omega
      have h := hU a.val hk
      have ha : (⟨a.val, Nat.lt_of_succ_lt hk⟩ : Fin n) = a := Fin.ext rfl
      have hb : (⟨a.val + 1, hk⟩ : Fin n) = b := Fin.ext (by show a.val + 1 = b.val; omega)
      rw [ha, hb] at h
      exact h
    | succ g ih =>
      intro a b hab
      have hm : a.val + g + 1 < n := by omega
      let m : Fin n := ⟨a.val + g + 1, hm⟩
      have h1 := ih a m rfl
      have hk : m.val + 1 < n := by show a.val + g + 1 + 1 < n; omega
      have h2 := hU m.val hk
      have hm' : (⟨m.val, Nat.lt_of_succ_lt hk⟩ : Fin n) = m := Fin.ext rfl
      have hb : (⟨m.val + 1, hk⟩ : Fin n) = b := Fin.ext (by show a.val + g + 1 + 1 = b.val; omega)
      rw [hm', hb] at h2
      have hne : b ≠ a := by intro h; rw [h] at hab; omega
      rw [← mu_bracket a m b hne]
      exact hbr _ _ h1 h2
  have hlow : ∀ g : ℕ, ∀ a b : Fin n, a.val = b.val + g + 1 →
      diffRep ρW (matUnit a b) * T = T * diffRep ρV (matUnit a b) := by
    intro g
    induction g with
    | zero =>
      intro a b hab
      have hk : b.val + 1 < n := by omega
      have h := hLo b.val hk
      have ha : (⟨b.val + 1, hk⟩ : Fin n) = a := Fin.ext (by show b.val + 1 = a.val; omega)
      have hb : (⟨b.val, Nat.lt_of_succ_lt hk⟩ : Fin n) = b := Fin.ext rfl
      rw [ha, hb] at h
      exact h
    | succ g ih =>
      intro a b hab
      have hm : b.val + g + 1 < n := by omega
      let m : Fin n := ⟨b.val + g + 1, hm⟩
      have h2 := ih m b rfl
      have hk : m.val + 1 < n := by show b.val + g + 1 + 1 < n; omega
      have h1 := hLo m.val hk
      have hm' : (⟨m.val, Nat.lt_of_succ_lt hk⟩ : Fin n) = m := Fin.ext rfl
      have ha : (⟨m.val + 1, hk⟩ : Fin n) = a := Fin.ext (by show b.val + g + 1 + 1 = a.val; omega)
      rw [hm', ha] at h1
      have hne : b ≠ a := by intro h; rw [h] at hab; omega
      rw [← mu_bracket a m b hne]
      exact hbr _ _ h1 h2
  have hall : ∀ a b : Fin n,
      diffRep ρW (matUnit a b) * T = T * diffRep ρV (matUnit a b) := by
    intro a b
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact hup (b.val - a.val - 1) a b (by omega)
    · have : a = b := Fin.ext h
      subst this
      exact hD a
    · exact hlow (a.val - b.val - 1) a b (by omega)
  intro X
  rw [diffRep_decomp ρW X, diffRep_decomp ρV X, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, hall ab.1 ab.2]

/-! ## From the Lie algebra to the group -/

theorem linePoly_comp (A X : Matrix (Fin n) (Fin n) K) (s : K)
    (p : MvPolynomial (Fin n × Fin n) K) :
    (linePoly A X p).comp (Polynomial.X + Polynomial.C s) = linePoly (A + s • X) X p := by
  induction p using MvPolynomial.induction_on
  · rename_i a
    rw [linePoly_C, linePoly_C, Polynomial.C_comp]
  · rename_i p q hp hq
    rw [linePoly_add, linePoly_add, Polynomial.add_comp, hp, hq]
  · rename_i p ij hp
    rw [linePoly_mul, linePoly_mul, Polynomial.mul_comp, hp, linePoly_X, linePoly_X]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.C_add, Polynomial.C_mul]
    ring

theorem deriv_eval (A X : Matrix (Fin n) (Fin n) K) (s : K)
    (p : MvPolynomial (Fin n × Fin n) K) :
    (linePoly A X p).derivative.eval s = (linePoly (A + s • X) X p).coeff 1 := by
  rw [← linePoly_comp, ← Polynomial.taylor_apply, Polynomial.taylor_coeff_one]

/-- matrix of line polynomials -/
noncomputable def LM {d : ℕ} (ρ : PolyGLRep K n d) (A X : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin d) (Fin d) (Polynomial K) := fun a b => linePoly A X (ρ.poly a b)

noncomputable def cf {a b : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial K)) (j : ℕ) :
    Matrix (Fin a) (Fin b) K := fun r c => (M r c).coeff j

theorem cf_mul_C {a b e : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial K))
    (N : Matrix (Fin b) (Fin e) K) (j : ℕ) :
    cf (M * N.map Polynomial.C) j = cf M j * N := by
  ext r c
  simp only [cf, Matrix.mul_apply, Matrix.map_apply, Polynomial.finset_sum_coeff,
    Polynomial.coeff_mul_C]

theorem cf_C_mul {a b e : ℕ} (N : Matrix (Fin a) (Fin b) K)
    (M : Matrix (Fin b) (Fin e) (Polynomial K)) (j : ℕ) :
    cf (N.map Polynomial.C * M) j = N * cf M j := by
  ext r c
  simp only [cf, Matrix.mul_apply, Matrix.map_apply, Polynomial.finset_sum_coeff,
    Polynomial.coeff_C_mul]

theorem cf_sub {a b : ℕ} (M N : Matrix (Fin a) (Fin b) (Polynomial K)) (j : ℕ) :
    cf (M - N) j = cf M j - cf N j := by
  ext r c
  simp only [cf, Matrix.sub_apply, Polynomial.coeff_sub]

theorem cf_der {a b : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial K)) (j : ℕ) :
    cf (M.map Polynomial.derivative) j = ((j : K) + 1) • cf M (j + 1) := by
  ext r c
  simp only [cf, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_derivative]
  ring

theorem cf_euler {a b : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial K)) (j : ℕ) :
    cf (M.map fun p => Polynomial.X * Polynomial.derivative p) j = (j : K) • cf M j := by
  ext r c
  simp only [cf, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  cases j with
  | zero => simp
  | succ j =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

theorem der_mul_C {a b e : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial K))
    (N : Matrix (Fin b) (Fin e) K) :
    (M * N.map Polynomial.C).map Polynomial.derivative =
      M.map Polynomial.derivative * N.map Polynomial.C := by
  ext r c
  simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero]

theorem der_C_mul {a b e : ℕ} (N : Matrix (Fin a) (Fin b) K)
    (M : Matrix (Fin b) (Fin e) (Polynomial K)) :
    (N.map Polynomial.C * M).map Polynomial.derivative =
      N.map Polynomial.C * M.map Polynomial.derivative := by
  ext r c
  simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]

theorem der_sub {a b : ℕ} (M N : Matrix (Fin a) (Fin b) (Polynomial K)) :
    (M - N).map Polynomial.derivative = M.map Polynomial.derivative - N.map Polynomial.derivative := by
  ext r c
  simp only [Matrix.map_apply, Matrix.sub_apply, Polynomial.derivative_sub]

theorem eul_mul_C {a b e : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial K))
    (N : Matrix (Fin b) (Fin e) K) :
    (M * N.map Polynomial.C).map (fun p => Polynomial.X * Polynomial.derivative p) =
      M.map (fun p => Polynomial.X * Polynomial.derivative p) * N.map Polynomial.C := by
  refine Matrix.ext fun r c => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [Polynomial.derivative_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C]
  ring

theorem eul_C_mul {a b e : ℕ} (N : Matrix (Fin a) (Fin b) K)
    (M : Matrix (Fin b) (Fin e) (Polynomial K)) :
    (N.map Polynomial.C * M).map (fun p => Polynomial.X * Polynomial.derivative p) =
      N.map Polynomial.C * M.map (fun p => Polynomial.X * Polynomial.derivative p) := by
  refine Matrix.ext fun r c => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [Polynomial.derivative_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C]
  ring

theorem eul_sub {a b : ℕ} (M N : Matrix (Fin a) (Fin b) (Polynomial K)) :
    (M - N).map (fun p => Polynomial.X * Polynomial.derivative p) =
      M.map (fun p => Polynomial.X * Polynomial.derivative p) -
        N.map (fun p => Polynomial.X * Polynomial.derivative p) := by
  ext r c
  simp only [Matrix.map_apply, Matrix.sub_apply, Polynomial.derivative_sub, mul_sub]

theorem mat_ext_cf {a b : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial K))
    (h : ∀ j, cf M j = 0) : M = 0 := by
  refine Matrix.ext fun r c => ?_
  apply Polynomial.ext
  intro j
  have := congrFun (congrFun (h j) r) c
  simpa [cf] using this

theorem cf_LM_zero {d : ℕ} (ρ : PolyGLRep K n d) (X : Matrix (Fin n) (Fin n) K) :
    cf (LM ρ 1 X) 0 = 1 := by
  ext a b
  have h := congrFun (congrFun ρ.eval_one a) b
  simp only [cf, LM, coeff0_eval]
  simpa [evalMat] using h

theorem LM_eval {d : ℕ} (ρ : PolyGLRep K n d) (A X : Matrix (Fin n) (Fin n) K) (t : K) :
    (LM ρ A X).map (Polynomial.eval t) = ρ.act (A + t • X) := by
  ext a b
  simp only [Matrix.map_apply, LM, linePoly_eval]
  rfl

theorem transvec_ode {d : ℕ} (ρ : PolyGLRep K n d) (E : Matrix (Fin n) (Fin n) K)
    (hE : E * E = 0) :
    (LM ρ 1 E).map Polynomial.derivative = LM ρ 1 E * (diffRep ρ E).map Polynomial.C := by
  refine Matrix.ext fun a b => ?_
  apply Polynomial.funext
  intro s
  simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, LM]
  rw [deriv_eval]
  have e : (1 + s • E) * E = E := by
    rw [add_mul, one_mul, smul_mul_assoc, hE, smul_zero, add_zero]
  have h := dir_left ρ E (1 + s • E) a b
  rw [e] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [linePoly_eval]
  rfl

theorem ode_zero {a b : ℕ} (R : Matrix (Fin a) (Fin b) (Polynomial K)) (N : Matrix (Fin b) (Fin b) K)
    (hR : R.map Polynomial.derivative = R * N.map Polynomial.C) (h0 : cf R 0 = 0) : R = 0 := by
  apply mat_ext_cf
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    have h := congrArg (fun M => cf M j) hR
    simp only [cf_der, cf_mul_C, ih, Matrix.zero_mul] at h
    have hj : ((j : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    exact (smul_eq_zero.mp h).resolve_left hj

theorem transvec_equiv {d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (E : Matrix (Fin n) (Fin n) K) (hE : E * E = 0)
    (hT : diffRep ρW E * T = T * diffRep ρV E) (t : K) :
    ρW.act (1 + t • E) * T = T * ρV.act (1 + t • E) := by
  set R := LM ρW 1 E * T.map Polynomial.C - T.map Polynomial.C * LM ρV 1 E with hRdef
  have hR : R.map Polynomial.derivative = R * (diffRep ρV E).map Polynomial.C := by
    rw [hRdef, der_sub, der_mul_C, der_C_mul, transvec_ode ρW E hE, transvec_ode ρV E hE,
      Matrix.mul_assoc, ← Matrix.map_mul, hT, Matrix.map_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc]
  have h0 : cf R 0 = 0 := by
    rw [hRdef, cf_sub, cf_mul_C, cf_C_mul, cf_LM_zero, cf_LM_zero, Matrix.one_mul,
      Matrix.mul_one, sub_self]
  have hz := ode_zero R _ hR h0
  have hev := congrArg (fun M => M.map (Polynomial.eval t)) hz
  simp only [hRdef] at hev
  have e1 : ((LM ρW 1 E * T.map Polynomial.C - T.map Polynomial.C * LM ρV 1 E).map
      (Polynomial.eval t)) = ρW.act (1 + t • E) * T - T * ρV.act (1 + t • E) := by
    rw [← LM_eval, ← LM_eval]
    ext a b
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Polynomial.eval_sub,
      Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [e1] at hev
  have : ρW.act (1 + t • E) * T - T * ρV.act (1 + t • E) = 0 := by
    rw [hev]; ext a b; simp
  exact sub_eq_zero.mp this

theorem euler_ode {d : ℕ} (ρ : PolyGLRep K n d) (E : Matrix (Fin n) (Fin n) K)
    (hEE : E * E = E) :
    (LM ρ (1 - E) E).map (fun p => Polynomial.X * Polynomial.derivative p) =
        LM ρ (1 - E) E * (diffRep ρ E).map Polynomial.C ∧
    (LM ρ (1 - E) E).map (fun p => Polynomial.X * Polynomial.derivative p) =
        (diffRep ρ E).map Polynomial.C * LM ρ (1 - E) E := by
  have hB1 : ∀ s : K, (1 - E + s • E) * E = s • E := by
    intro s
    rw [add_mul, sub_mul, one_mul, hEE, sub_self, zero_add, smul_mul_assoc, hEE]
  have hB2 : ∀ s : K, E * (1 - E + s • E) = s • E := by
    intro s
    rw [mul_add, mul_sub, mul_one, hEE, sub_self, zero_add, mul_smul_comm, hEE]
  have hs : ∀ (s : K) (a b : Fin d), s * (linePoly (1 - E + s • E) E (ρ.poly a b)).coeff 1 =
      (linePoly (1 - E + s • E) (s • E) (ρ.poly a b)).coeff 1 := by
    intro s a b
    have h := coeff1_lin (1 - E + s • E) E E s 0 (ρ.poly a b)
    rw [zero_smul, add_zero, zero_mul, add_zero] at h
    exact h.symm
  constructor
  · refine Matrix.ext fun a b => ?_
    apply Polynomial.funext
    intro s
    simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, LM]
    rw [deriv_eval, hs, show linePoly (1 - E + s • E) (s • E) (ρ.poly a b) =
      linePoly (1 - E + s • E) ((1 - E + s • E) * E) (ρ.poly a b) by rw [hB1 s], dir_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [linePoly_eval]
    rfl
  · refine Matrix.ext fun a b => ?_
    apply Polynomial.funext
    intro s
    simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, LM]
    rw [deriv_eval, hs, show linePoly (1 - E + s • E) (s • E) (ρ.poly a b) =
      linePoly (1 - E + s • E) (E * (1 - E + s • E)) (ρ.poly a b) by rw [hB2 s], dir_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [linePoly_eval]
    rfl

theorem eval_one_monomial {a b : ℕ} (Q : Matrix (Fin a) (Fin b) (Polynomial K)) (k : ℕ)
    (h : ∀ j, j ≠ k → cf Q j = 0) : Q.map (Polynomial.eval 1) = cf Q k := by
  ext r c
  have hq : Q r c = Polynomial.monomial k ((Q r c).coeff k) := by
    apply Polynomial.ext
    intro j
    rw [Polynomial.coeff_monomial]
    split_ifs with hj
    · rw [hj]
    · have := congrFun (congrFun (h j (Ne.symm hj)) r) c
      simpa [cf] using this
  simp only [Matrix.map_apply, cf]
  rw [hq, Polynomial.eval_monomial, one_pow, mul_one, Polynomial.coeff_monomial, if_pos rfl]

theorem diag_equiv {d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (E : Matrix (Fin n) (Fin n) K) (hEE : E * E = E)
    (hT : diffRep ρW E * T = T * diffRep ρV E) (t : K) :
    ρW.act (1 - E + t • E) * T = T * ρV.act (1 - E + t • E) := by
  obtain ⟨hV1, hV2⟩ := euler_ode ρV E hEE
  obtain ⟨hW1, -⟩ := euler_ode ρW E hEE
  set N := diffRep ρV E with hN
  set P := LM ρV (1 - E) E with hP
  set R := LM ρW (1 - E) E * T.map Polynomial.C - T.map Polynomial.C * P with hRdef
  have hR : R.map (fun p => Polynomial.X * Polynomial.derivative p) = R * N.map Polynomial.C := by
    rw [hRdef, eul_sub, eul_mul_C, eul_C_mul, hW1, hV1, Matrix.mul_assoc, ← Matrix.map_mul, hT,
      Matrix.map_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have eR : ∀ j : ℕ, (j : K) • cf R j = cf R j * N := by
    intro j
    have h := congrArg (fun M => cf M j) hR
    simp only [cf_euler, cf_mul_C] at h
    exact h
  have eP1 : ∀ j : ℕ, (j : K) • cf P j = cf P j * N := by
    intro j
    have h := congrArg (fun M => cf M j) hV1
    simp only [cf_euler, cf_mul_C] at h
    exact h
  have eP2 : ∀ j : ℕ, (j : K) • cf P j = N * cf P j := by
    intro j
    have h := congrArg (fun M => cf M j) hV2
    simp only [cf_euler, cf_C_mul] at h
    exact h
  have orth : ∀ j k : ℕ, j ≠ k → cf R j * cf P k = 0 := by
    intro j k hjk
    have h1 : (j : K) • (cf R j * cf P k) = (k : K) • (cf R j * cf P k) := by
      calc (j : K) • (cf R j * cf P k) = ((j : K) • cf R j) * cf P k := by rw [Matrix.smul_mul]
        _ = (cf R j * N) * cf P k := by rw [eR j]
        _ = cf R j * (N * cf P k) := Matrix.mul_assoc _ _ _
        _ = cf R j * ((k : K) • cf P k) := by rw [eP2 k]
        _ = (k : K) • (cf R j * cf P k) := by rw [Matrix.mul_smul]
    have h2 : ((j : K) - k) • (cf R j * cf P k) = 0 := by
      rw [sub_smul, h1, sub_self]
    have hne : ((j : K) - k) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hjk
    exact (smul_eq_zero.mp h2).resolve_left hne
  have hP1 : P.map (Polynomial.eval 1) = 1 := by
    rw [hP, LM_eval, one_smul, sub_add_cancel]
    ext a b
    have h := congrFun (congrFun ρV.eval_one a) b
    exact h
  have hR1 : R.map (Polynomial.eval 1) = 0 := by
    have e1 : R.map (Polynomial.eval 1) =
        (LM ρW (1 - E) E).map (Polynomial.eval 1) * T - T * P.map (Polynomial.eval 1) := by
      rw [hRdef]
      ext a b
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Polynomial.eval_sub,
        Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [e1, hP1, LM_eval, one_smul, sub_add_cancel]
    have h := ρW.eval_one
    have h' : ρW.act 1 = 1 := h
    rw [h', Matrix.one_mul, Matrix.mul_one, sub_self]
  have hRk : ∀ k, cf R k = 0 := by
    intro k
    -- R_k = R_k * P_k
    have hA : cf R k = cf R k * cf P k := by
      have hq := eval_one_monomial ((cf R k).map Polynomial.C * P) k (by
        intro j hj
        rw [cf_C_mul]
        exact orth k j (Ne.symm hj))
      have e2 : ((cf R k).map Polynomial.C * P).map (Polynomial.eval 1) =
          cf R k * P.map (Polynomial.eval 1) := by
        ext a b
        simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.eval_finset_sum,
          Polynomial.eval_mul, Polynomial.eval_C]
      rw [e2, hP1, Matrix.mul_one, cf_C_mul] at hq
      exact hq
    have hB : cf R k * cf P k = 0 := by
      have hq := eval_one_monomial (R * (cf P k).map Polynomial.C) k (by
        intro j hj
        rw [cf_mul_C]
        exact orth j k hj)
      have e2 : (R * (cf P k).map Polynomial.C).map (Polynomial.eval 1) =
          R.map (Polynomial.eval 1) * cf P k := by
        ext a b
        simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.eval_finset_sum,
          Polynomial.eval_mul, Polynomial.eval_C]
      rw [e2, hR1, Matrix.zero_mul, cf_mul_C] at hq
      exact hq.symm
    rw [hA, hB]
  have hz := mat_ext_cf R hRk
  have e1 : R.map (Polynomial.eval t) =
      ρW.act (1 - E + t • E) * T - T * ρV.act (1 - E + t • E) := by
    rw [← LM_eval, ← LM_eval, hRdef, hP]
    ext a b
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Polynomial.eval_sub,
      Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
  have h0 : ρW.act (1 - E + t • E) * T - T * ρV.act (1 - E + t • E) = 0 := by
    rw [← e1, hz]
    ext a b
    simp
  exact sub_eq_zero.mp h0

theorem act_mul {d : ℕ} (ρ : PolyGLRep K n d) (A B : Matrix (Fin n) (Fin n) K) :
    ρ.act (A * B) = ρ.act A * ρ.act B := ρ.eval_mul A B

theorem act_one {d : ℕ} (ρ : PolyGLRep K n d) : ρ.act 1 = 1 := ρ.eval_one

theorem lie_to_all {d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (hL : IsLieEquivariant ρV ρW T)
    (M : Matrix (Fin n) (Fin n) K) : ρW.act M * T = T * ρV.act M := by
  classical
  let S : Matrix (Fin n) (Fin n) K → Prop := fun M => ρW.act M * T = T * ρV.act M
  have hmul : ∀ A B, S A → S B → S (A * B) := by
    intro A B hA hB
    show ρW.act (A * B) * T = T * ρV.act (A * B)
    rw [act_mul, act_mul, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have hone : S 1 := by
    show ρW.act 1 * T = T * ρV.act 1
    rw [act_one, act_one, Matrix.one_mul, Matrix.mul_one]
  have hlist : ∀ L : List (Matrix (Fin n) (Fin n) K), (∀ A ∈ L, S A) → S L.prod := by
    intro L
    induction L with
    | nil => intro _; exact hone
    | cons A L ih =>
      intro h
      rw [List.prod_cons]
      exact hmul _ _ (h A (by simp)) (ih fun B hB => h B (by simp [hB]))
  have htv : ∀ τ : Matrix.TransvectionStruct (Fin n) K, S τ.toMatrix := by
    intro τ
    have e : τ.toMatrix = 1 + τ.c • (matUnit τ.i τ.j : Matrix (Fin n) (Fin n) K) := by
      ext a b
      first
      | (simp only [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_apply,
          Matrix.smul_apply, matUnit, smul_eq_mul, Matrix.stdBasisMatrix, Matrix.of_apply]
         split_ifs <;> simp_all)
      | (simp only [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_apply,
          Matrix.smul_apply, matUnit, smul_eq_mul, Matrix.single, Matrix.of_apply]
         split_ifs <;> simp_all)
      | (by_cases h1 : a = τ.i <;> by_cases h2 : b = τ.j <;>
          simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, matUnit, h1, h2])
    rw [e]
    have hE : (matUnit τ.i τ.j : Matrix (Fin n) (Fin n) K) * matUnit τ.i τ.j = 0 :=
      mu_mul_mu_zero τ.i τ.j τ.i τ.j (Ne.symm τ.hij)
    exact transvec_equiv ρV ρW T _ hE (hL _) τ.c
  have hdiag1 : ∀ (k : Fin n) (t : K), S (Matrix.diagonal fun i => if i = k then t else 1) := by
    intro k t
    have e : (Matrix.diagonal fun i => if i = k then t else 1) =
        1 - matUnit k k + t • (matUnit k k : Matrix (Fin n) (Fin n) K) := by
      ext a b
      by_cases h1 : a = b
      · subst h1
        by_cases h2 : a = k
        · subst h2
          simp [Matrix.diagonal_apply, matUnit]
        · simp [Matrix.diagonal_apply, matUnit, h2]
      · have hn : ¬ (a = k ∧ b = k) := fun h => h1 (h.1.trans h.2.symm)
        simp [Matrix.diagonal_apply, matUnit, h1, hn, Matrix.one_apply_ne h1]
    rw [e]
    exact diag_equiv ρV ρW T _ (mu_mul_mu k k k) (hL _) t
  have hdiag : ∀ D : Fin n → K, S (Matrix.diagonal D) := by
    intro D
    have key : ∀ s : Finset (Fin n), S (Matrix.diagonal fun i => if i ∈ s then D i else 1) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · have e : (Matrix.diagonal fun i : Fin n => if i ∈ (∅ : Finset (Fin n)) then D i else 1) = 1 := by
          ext a b
          simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [e]
        exact hone
      · intro a s ha ih
        have e : (Matrix.diagonal fun i => if i ∈ insert a s then D i else 1) =
            (Matrix.diagonal fun i => if i ∈ s then D i else 1) *
              Matrix.diagonal (fun i => if i = a then D a else 1) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          funext i
          by_cases h : i = a
          · subst h
            simp [ha]
          · simp [h, Finset.mem_insert]
        rw [e]
        exact hmul _ _ ih (hdiag1 a (D a))
    have e : Matrix.diagonal D = Matrix.diagonal fun i => if i ∈ (Finset.univ : Finset (Fin n)) then D i else 1 := by
      congr 1
      funext i
      simp
    rw [e]
    exact key Finset.univ
  obtain ⟨L, L', D, hM⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  rw [hM]
  refine hmul _ _ (hmul _ _ ?_ (hdiag D)) ?_
  · exact hlist _ (fun A hA => by
      rw [List.mem_map] at hA
      obtain ⟨τ, _, rfl⟩ := hA
      exact htv τ)
  · exact hlist _ (fun A hA => by
      rw [List.mem_map] at hA
      obtain ⟨τ, _, rfl⟩ := hA
      exact htv τ)

end field

end D266mo232380

open D266mo232380 in
theorem OMA.solution : type_of% @OMA.S_mo_232380.main := by
  intro K _ _ n d₁ d₂ ρV ρW
  refine ⟨fun X Y => diffRep_add ρV X Y, fun c X => diffRep_smul ρV c X, ?_, ?_, ?_, ?_⟩
  · intro X Y
    exact bracket ρV X Y
  · intro T
    exact ⟨gl_to_lie ρV ρW T, fun hL g _ => lie_to_all ρV ρW T hL g⟩
  · intro T
    constructor
    · intro hT
      have hL := gl_to_lie ρV ρW T hT
      exact ⟨fun k => hL _, fun k hk => hL _, fun k hk => hL _⟩
    · intro hC g _
      exact lie_to_all ρV ρW T (chev_to_lie ρV ρW T hC) g
  · intro ν v₀ hv hspan
    exact hw_part ρV ρW ν v₀ hv hspan
