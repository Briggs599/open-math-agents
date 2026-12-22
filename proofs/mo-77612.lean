import OMAStatements.S_mo_77612
import Mathlib

open OMA.S_mo_77612

namespace P77612

section General

variable {K : Type} [Field K]

theorem mulSupp {X Y Z : Type} [Fintype Y] {A : Matrix X Y K} {B : Matrix Y Z K}
    {RA : X → Y → Prop} {RB : Y → Z → Prop} {R : X → Z → Prop}
    (hA : ∀ i m, A i m ≠ 0 → RA i m) (hB : ∀ m j, B m j ≠ 0 → RB m j)
    (h : ∀ i m j, RA i m → RB m j → R i j) : ∀ i j, (A * B) i j ≠ 0 → R i j := by
  intro i j hij
  by_contra hR
  apply hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases h1 : A i m = 0
  · rw [h1, zero_mul]
  · by_cases h2 : B m j = 0
    · rw [h2, mul_zero]
    · exact absurd (h i m j (hA i m h1) (hB m j h2)) hR

theorem subMulSub {ι : Type} [Fintype ι] {P Q R : ι → Prop} [DecidablePred P]
    [DecidablePred Q] [DecidablePred R]
    (A B : Matrix ι ι K) (h : ∀ i j, P i → ¬ Q j → A i j = 0) :
    (A.submatrix (Subtype.val : {i // P i} → ι) (Subtype.val : {j // Q j} → ι)) *
      (B.submatrix (Subtype.val : {j // Q j} → ι) (Subtype.val : {k // R k} → ι)) =
      (A * B).submatrix Subtype.val Subtype.val := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype Q (fun x => A i.1 x * B x k.1)]
  have h0 : ∑ x : {x // ¬ Q x}, A i.1 x.1 * B x.1 k.1 = 0 :=
    Finset.sum_eq_zero (fun x _ => by rw [h _ _ i.2 x.2, zero_mul])
  rw [h0, add_zero]

theorem detOneAddNil {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X K)
    (hM : IsNilpotent M) : (1 + M).det = 1 := by
  have hu := Matrix.isUnit_charpolyRev_of_isNilpotent (M := -M) hM.neg
  rw [Polynomial.isUnit_iff] at hu
  obtain ⟨c, -, hc⟩ := hu
  have h0 : Polynomial.eval 0 (Matrix.charpolyRev (-M)) = 1 := by simp
  have h1 : Polynomial.eval 1 (Matrix.charpolyRev (-M)) = (1 + M).det := by
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply, hij]
  rw [← hc, Polynomial.eval_C] at h0 h1
  rw [← h1, h0]

theorem nilOfRaise {X : Type} [Fintype X] [DecidableEq X] (deg : X → ℕ) (N : ℕ)
    (hdeg : ∀ x, deg x ≤ N) (M : Matrix X X K) (hM : ∀ i j, M i j ≠ 0 → deg j < deg i) :
    IsNilpotent M := by
  have key : ∀ k : ℕ, ∀ i j, (M ^ k) i j ≠ 0 → deg j + k ≤ deg i := by
    intro k
    induction k with
    | zero =>
      intro i j h
      by_cases hij : i = j
      · subst hij
        omega
      · exfalso
        apply h
        rw [pow_zero, Matrix.one_apply, if_neg hij]
    | succ k ih =>
      intro i j h
      rw [pow_succ] at h
      exact mulSupp (RA := fun i m => deg m + k ≤ deg i) (RB := fun m j => deg j < deg m)
        (R := fun i j => deg j + (k + 1) ≤ deg i) ih hM
        (by intro i m j h1 h2; (try dsimp only at h1 h2 ⊢); omega) i j h
  refine ⟨N + 1, ?_⟩
  ext i j
  rw [Matrix.zero_apply]
  by_contra h
  have h1 := key (N + 1) i j h
  have h2 := hdeg i
  omega

end General

section Complex

variable {K : Type} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}

theorem dSupp (C : FramedComplex K r) : ∀ p q, C.d p q ≠ 0 → q.1.1 = p.1.1 + 1 := by
  intro p q h
  by_contra hc
  exact h (C.deg_d p q hc)

theorem sSupp {C : FramedComplex K r} (S : StrictContraction C) :
    ∀ p q, S.s p q ≠ 0 → p.1.1 = q.1.1 + 1 := by
  intro p q h
  by_contra hc
  exact h (S.deg_s p q hc)

theorem uSupp (C : FramedComplex K r) (S : StrictContraction C) :
    ∀ p q, (C.d + S.s) p q ≠ 0 → (q.1.1 = p.1.1 + 1 ∨ p.1.1 = q.1.1 + 1) := by
  intro p q h
  by_contra hc
  push_neg at hc
  apply h
  rw [Matrix.add_apply, C.deg_d p q hc.1, S.deg_s p q hc.2, add_zero]

theorem flipOE (C : FramedComplex K r) (S : StrictContraction C) :
    ∀ i j : TotalIdx r, i.1.1 % 2 = 1 → ¬ (j.1.1 % 2 = 0) → (C.d + S.s) i j = 0 := by
  intro i j hi hj
  by_contra h
  rcases uSupp C S i j h with h' | h' <;> omega

theorem flipEO (C : FramedComplex K r) (S : StrictContraction C) :
    ∀ i j : TotalIdx r, i.1.1 % 2 = 0 → ¬ (j.1.1 % 2 = 1) → (C.d + S.s) i j = 0 := by
  intro i j hi hj
  by_contra h
  rcases uSupp C S i j h with h' | h' <;> omega

theorem oeEq (C : FramedComplex K r) (S : StrictContraction C) :
    oddToEven C S = (C.d + S.s).submatrix Subtype.val Subtype.val := rfl

theorem eoEq (C : FramedComplex K r) (S : StrictContraction C) :
    evenToOdd C S = (C.d + S.s).submatrix Subtype.val Subtype.val := rfl

theorem uSq (C : FramedComplex K r) (S : StrictContraction C) :
    (C.d + S.s) * (C.d + S.s) = 1 := by
  rw [add_mul, mul_add, mul_add, C.d_sq, S.s_sq, zero_add, add_zero, S.homotopy]

theorem eoMulOe (C : FramedComplex K r) (S : StrictContraction C) :
    evenToOdd C S * oddToEven C S = 1 := by
  rw [eoEq, oeEq, subMulSub (R := fun p : TotalIdx r => p.1.1 % 2 = 1) _ _ (flipOE C S),
    uSq, Matrix.submatrix_one _ Subtype.val_injective]

theorem oeMulEo (C : FramedComplex K r) (S : StrictContraction C) :
    oddToEven C S * evenToOdd C S = 1 := by
  rw [eoEq, oeEq, subMulSub (R := fun p : TotalIdx r => p.1.1 % 2 = 0) _ _ (flipEO C S),
    uSq, Matrix.submatrix_one _ Subtype.val_injective]

theorem cardEq (C : FramedComplex K r) (S : StrictContraction C) :
    Fintype.card (EvenIdx r) = Fintype.card (OddIdx r) := by
  have f := Matrix.toLin'OfInv (eoMulOe C S) (oeMulEo C S)
  have h := f.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  omega

theorem torsionMul (e : EvenIdx r ≃ OddIdx r) (C : FramedComplex K r)
    (S : StrictContraction C) (B : Matrix (OddIdx r) (EvenIdx r) K) :
    (B.submatrix e id).det * torsion e C S = (B * oddToEven C S).det := by
  rw [torsion, ← Matrix.det_mul, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.det_submatrix_equiv_self]

theorem torsionNe (e : EvenIdx r ≃ OddIdx r) (C : FramedComplex K r)
    (S : StrictContraction C) : torsion e C S ≠ 0 := by
  intro h
  have := torsionMul e C S (evenToOdd C S)
  rw [h, mul_zero, eoMulOe, Matrix.det_one] at this
  exact zero_ne_one this

theorem dsd (C : FramedComplex K r) (S : StrictContraction C) : C.d * S.s * C.d = C.d := by
  have h : C.d * S.s = 1 - S.s * C.d := eq_sub_of_add_eq S.homotopy
  rw [h, sub_mul, one_mul, mul_assoc, C.d_sq, mul_zero, sub_zero]

theorem uMul (C : FramedComplex K r) (S₁ S₂ : StrictContraction C) :
    (C.d + S₁.s) * (C.d + S₂.s) = 1 + (S₁.s - S₂.s) * C.d + S₁.s * S₂.s := by
  have h2 : C.d * S₂.s = 1 - S₂.s * C.d := eq_sub_of_add_eq S₂.homotopy
  rw [add_mul, mul_add, mul_add, C.d_sq, h2, sub_mul]
  abel

theorem aSq (C : FramedComplex K r) (S₁ S₂ : StrictContraction C) :
    (S₁.s - S₂.s) * C.d * ((S₁.s - S₂.s) * C.d) = 0 := by
  have h : C.d * (S₁.s - S₂.s) * C.d = 0 := by
    rw [mul_sub, sub_mul, dsd C S₁, dsd C S₂, sub_self]
  calc (S₁.s - S₂.s) * C.d * ((S₁.s - S₂.s) * C.d)
      = (S₁.s - S₂.s) * (C.d * (S₁.s - S₂.s) * C.d) := by simp only [mul_assoc]
    _ = 0 := by rw [h, mul_zero]

theorem deltaSupp {C : FramedComplex K r} (S₁ S₂ : StrictContraction C) :
    ∀ p q, (S₁.s - S₂.s) p q ≠ 0 → p.1.1 = q.1.1 + 1 := by
  intro p q h
  by_contra hc
  apply h
  rw [Matrix.sub_apply, S₁.deg_s p q hc, S₂.deg_s p q hc, sub_zero]

theorem aSupp (C : FramedComplex K r) (S₁ S₂ : StrictContraction C) :
    ∀ p q, ((S₁.s - S₂.s) * C.d) p q ≠ 0 → p.1.1 = q.1.1 :=
  mulSupp (deltaSupp S₁ S₂) (dSupp C) (by intro i m j h1 h2; omega)

theorem bSupp {C : FramedComplex K r} (S₁ S₂ : StrictContraction C) :
    ∀ p q, (S₁.s * S₂.s) p q ≠ 0 → p.1.1 = q.1.1 + 2 :=
  mulSupp (sSupp S₁) (sSupp S₂) (by intro i m j h1 h2; omega)

theorem detP (C : FramedComplex K r) (S₁ S₂ : StrictContraction C) :
    (evenToOdd C S₁ * oddToEven C S₂).det = 1 := by
  have hflip : ∀ i j : TotalIdx r, i.1.1 % 2 = 1 → ¬ (j.1.1 % 2 = 0) →
      (C.d + S₁.s) i j = 0 := flipOE C S₁
  rw [eoEq, oeEq, subMulSub (R := fun p : TotalIdx r => p.1.1 % 2 = 1) _ _ hflip, uMul]
  have hsplit : ((1 : Matrix (TotalIdx r) (TotalIdx r) K) + (S₁.s - S₂.s) * C.d +
      S₁.s * S₂.s).submatrix (Subtype.val : OddIdx r → TotalIdx r)
        (Subtype.val : OddIdx r → TotalIdx r) =
      (1 : Matrix (TotalIdx r) (TotalIdx r) K).submatrix (Subtype.val : OddIdx r → TotalIdx r)
        (Subtype.val : OddIdx r → TotalIdx r) +
      ((S₁.s - S₂.s) * C.d).submatrix (Subtype.val : OddIdx r → TotalIdx r)
        (Subtype.val : OddIdx r → TotalIdx r) +
      (S₁.s * S₂.s).submatrix (Subtype.val : OddIdx r → TotalIdx r)
        (Subtype.val : OddIdx r → TotalIdx r) := rfl
  rw [hsplit, Matrix.submatrix_one _ Subtype.val_injective]
  set a := (S₁.s - S₂.s) * C.d with ha
  set ao : Matrix (OddIdx r) (OddIdx r) K := a.submatrix Subtype.val Subtype.val with hao
  set bo : Matrix (OddIdx r) (OddIdx r) K :=
    (S₁.s * S₂.s).submatrix Subtype.val Subtype.val with hbo
  have haa : ao * ao = 0 := by
    have hz : ∀ i j : TotalIdx r, i.1.1 % 2 = 1 → ¬ (j.1.1 % 2 = 1) → a i j = 0 := by
      intro i j hi hj
      by_contra h
      have := aSupp C S₁ S₂ i j h
      omega
    rw [hao, subMulSub (R := fun p : TotalIdx r => p.1.1 % 2 = 1) _ _ hz, ha, aSq]
    ext i j
    simp
  have e1 : (1 + ao) * (1 - ao) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, haa, sub_zero, sub_add_cancel]
  have hfac : 1 + ao + bo = (1 + ao) * (1 + (1 - ao) * bo) := by
    rw [mul_add, mul_one, ← mul_assoc (1 + ao), e1, one_mul]
  have hnil1 : IsNilpotent ao := ⟨2, by rw [pow_two, haa]⟩
  have hsupp1 : ∀ i m : OddIdx r, (1 - ao) i m ≠ 0 → i.1.1.1 = m.1.1.1 := by
    intro i m h
    by_cases him : i = m
    · rw [him]
    · by_contra hc
      apply h
      rw [Matrix.sub_apply, Matrix.one_apply, if_neg him, zero_sub, neg_eq_zero, hao, Matrix.submatrix_apply]
      by_contra h'
      exact hc (aSupp C S₁ S₂ i.1 m.1 h')
  have hsupp2 : ∀ m j : OddIdx r, bo m j ≠ 0 → m.1.1.1 = j.1.1.1 + 2 := by
    intro m j h
    rw [hbo, Matrix.submatrix_apply] at h
    exact bSupp S₁ S₂ m.1 j.1 h
  have hnil2 : IsNilpotent ((1 - ao) * bo) := by
    apply nilOfRaise (fun p : OddIdx r => p.1.1.1) n (fun p => Nat.lt_succ_iff.mp p.1.1.2)
    exact mulSupp hsupp1 hsupp2 (by intro i m j h1 h2; (try dsimp only at h1 h2 ⊢); omega)
  rw [hfac, Matrix.det_mul, detOneAddNil ao hnil1, detOneAddNil _ hnil2, mul_one]

theorem part2 (e : EvenIdx r ≃ OddIdx r) (C : FramedComplex K r)
    (S₁ S₂ : StrictContraction C) : torsion e C S₁ = torsion e C S₂ := by
  have h1 := torsionMul e C S₁ (evenToOdd C S₁)
  have h2 := torsionMul e C S₂ (evenToOdd C S₁)
  rw [eoMulOe, Matrix.det_one] at h1
  rw [detP] at h2
  have hne : ((evenToOdd C S₁).submatrix e id).det ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

end Complex

section Gauge

variable {K : Type} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}

theorem blockSupp (g : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K) :
    ∀ p q : TotalIdx r, blockDiagMatrix g p q ≠ 0 → p.1 = q.1 := by
  intro p q h
  by_contra hc
  apply h
  simp only [blockDiagMatrix, dif_neg hc]

theorem blockSame (g : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K)
    (k : Fin (n + 1)) (i j : Fin (r k)) : blockDiagMatrix g ⟨k, i⟩ ⟨k, j⟩ = g k i j := by
  simp [blockDiagMatrix]

theorem blockDet (Q : Fin (n + 1) → Prop) [DecidablePred Q]
    (g : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K) :
    ((blockDiagMatrix g).submatrix (Subtype.val : {p : TotalIdx r // Q p.1} → TotalIdx r)
      Subtype.val).det = ∏ k : {k // Q k}, (g k.1).det := by
  set M := (blockDiagMatrix g).submatrix
    (Subtype.val : {p : TotalIdx r // Q p.1} → TotalIdx r) Subtype.val with hM
  let b : {p : TotalIdx r // Q p.1} → {k // Q k} := fun p => ⟨p.1.1, p.2⟩
  have hbt : M.BlockTriangular b := by
    intro i j hij
    rw [hM, Matrix.submatrix_apply]
    by_contra h
    have h1 := blockSupp g i.1 j.1 h
    have h2 : b i = b j := Subtype.ext h1
    exact absurd h2 (ne_of_gt hij)
  rw [hbt.det]
  have hblk : ∀ k ∈ Finset.univ.image b, (M.toSquareBlock b k).det = (g k.1).det := by
    intro k _
    let τ : Fin (r k.1) ≃ {p : {p : TotalIdx r // Q p.1} // b p = k} :=
      { toFun := fun i => ⟨⟨⟨k.1, i⟩, k.2⟩, rfl⟩
        invFun := fun p => Fin.cast (congrArg (fun k : {k // Q k} => r k.1) p.2) p.1.1.2
        left_inv := fun i => rfl
        right_inv := by
          rintro ⟨⟨⟨k', i⟩, hk'⟩, hp⟩
          subst hp
          rfl }
    rw [← Matrix.det_submatrix_equiv_self τ]
    congr 1
    ext i j
    exact blockSame g k.1 i j
  rw [Finset.prod_congr rfl hblk]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro k _ hnk
  have h0 : r k.1 = 0 := by
    by_contra h
    exact hnk (Finset.mem_image.mpr
      ⟨⟨⟨k.1, ⟨0, Nat.pos_of_ne_zero h⟩⟩, k.2⟩, Finset.mem_univ _, rfl⟩)
  have : IsEmpty (Fin (r k.1)) := by rw [h0]; infer_instance
  exact Matrix.det_isEmpty

theorem part3 (e : EvenIdx r ≃ OddIdx r)
    (C : FramedComplex K r) (S : StrictContraction C)
    (g g_inv : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K)
    (hg : ∀ k : Fin (n + 1), g k * g_inv k = 1)
    (C' : FramedComplex K r) (S' : StrictContraction C')
    (hd : C'.d = blockDiagMatrix g * C.d * blockDiagMatrix g_inv)
    (hs : S'.s = blockDiagMatrix g * S.s * blockDiagMatrix g_inv) :
    torsion e C' S' =
      (∏ k : EvenDeg n, (g k.1).det) * (∏ k : OddDeg n, (g k.1).det)⁻¹ * torsion e C S := by
  have hu : C'.d + S'.s = blockDiagMatrix g * ((C.d + S.s) * blockDiagMatrix g_inv) := by
    rw [hd, hs, ← add_mul, ← mul_add, mul_assoc]
  have hGz : ∀ i j : TotalIdx r, i.1.1 % 2 = 0 → ¬ (j.1.1 % 2 = 0) →
      blockDiagMatrix g i j = 0 := by
    intro i j hi hj
    by_contra h
    have := blockSupp g i j h
    rw [this] at hi
    exact hj hi
  have huz : ∀ i j : TotalIdx r, i.1.1 % 2 = 0 → ¬ (j.1.1 % 2 = 1) → (C.d + S.s) i j = 0 :=
    flipEO C S
  have hA : oddToEven C' S' =
      Matrix.submatrix (blockDiagMatrix g) (Subtype.val : EvenIdx r → TotalIdx r)
        (Subtype.val : EvenIdx r → TotalIdx r) * oddToEven C S *
      Matrix.submatrix (blockDiagMatrix g_inv) (Subtype.val : OddIdx r → TotalIdx r)
        (Subtype.val : OddIdx r → TotalIdx r) := by
    rw [oeEq, oeEq, hu, Matrix.mul_assoc,
      ← subMulSub (Q := fun p : TotalIdx r => p.1.1 % 2 = 0) _ _ hGz,
      ← subMulSub (Q := fun p : TotalIdx r => p.1.1 % 2 = 1) _ _ huz]
  have hGE : (Matrix.submatrix (blockDiagMatrix g) (Subtype.val : EvenIdx r → TotalIdx r)
      (Subtype.val : EvenIdx r → TotalIdx r)).det = ∏ k : EvenDeg n, (g k.1).det :=
    blockDet (fun k : Fin (n + 1) => k.1 % 2 = 0) g
  have hGO : (Matrix.submatrix (blockDiagMatrix g_inv) (Subtype.val : OddIdx r → TotalIdx r)
      (Subtype.val : OddIdx r → TotalIdx r)).det = ∏ k : OddDeg n, (g_inv k.1).det :=
    blockDet (fun k : Fin (n + 1) => k.1 % 2 = 1) g_inv
  have hinv : ∀ k : Fin (n + 1), (g_inv k).det = ((g k).det)⁻¹ := by
    intro k
    have h := congrArg Matrix.det (hg k)
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have hGO' : (Matrix.submatrix (blockDiagMatrix g_inv) (Subtype.val : OddIdx r → TotalIdx r)
      (Subtype.val : OddIdx r → TotalIdx r)).det =
      (∏ k : OddDeg n, (g k.1).det)⁻¹ := by
    rw [hGO, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl (fun k _ => hinv k.1)
  rw [torsion, torsion, hA, Matrix.submatrix_mul _ _ _ _ _ e.bijective,
    Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.det_mul, Matrix.det_mul, Matrix.submatrix_id_id,
    Matrix.det_submatrix_equiv_self, hGE, hGO']
  ring

end Gauge

section Family

variable {K : Type} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}

theorem part4 (X : Type) [TopologicalSpace X] [TopologicalSpace K] [IsTopologicalRing K]
    (e : EvenIdx r ≃ OddIdx r)
    (C : X → FramedComplex K r) (S : ∀ x : X, StrictContraction (C x))
    (hd : ∀ p q : TotalIdx r, Continuous (fun x => (C x).d p q))
    (hs : ∀ p q : TotalIdx r, Continuous (fun x => (S x).s p q)) :
    Continuous (fun x => torsion e (C x) (S x)) := by
  unfold torsion
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.submatrix_apply, oddToEven, id_eq, Matrix.add_apply]
  exact (hd _ _).add (hs _ _)

end Family

section Witness

variable {K : Type} [Field K]

abbrev R3 : Fin 3 → ℕ := ![1, 2, 1]

def x0 : TotalIdx R3 := ⟨0, ⟨0, by decide⟩⟩
def x1 : TotalIdx R3 := ⟨1, ⟨0, by decide⟩⟩
def x2 : TotalIdx R3 := ⟨1, ⟨1, by decide⟩⟩
def x3 : TotalIdx R3 := ⟨2, ⟨0, by decide⟩⟩

theorem allCases (P : TotalIdx R3 → Prop) (h0 : P x0) (h1 : P x1) (h2 : P x2) (h3 : P x3) :
    ∀ p, P p := by
  rintro ⟨⟨k, hk⟩, i, hi⟩
  interval_cases k
  · change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact h0
  · change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact h1
    · exact h2
  · change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact h3

theorem sum4 (f : TotalIdx R3 → K) : ∑ p, f p = f x0 + f x1 + f x2 + f x3 := by
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
  have a0 : ∑ b : Fin (R3 0), f ⟨0, b⟩ = f x0 := Fin.sum_univ_one _
  have a1 : ∑ b : Fin (R3 1), f ⟨1, b⟩ = f x1 + f x2 := Fin.sum_univ_two _
  have a2 : ∑ b : Fin (R3 2), f ⟨2, b⟩ = f x3 := Fin.sum_univ_one _
  rw [a0, a1, a2]
  ring

/-- Code of an index: 0, 1, 2, 3 for x0, x1, x2, x3. -/
def code (p : TotalIdx R3) : ℕ := p.1.1 + p.1.1 / 2 + p.2.1

theorem code0 : code x0 = 0 := rfl
theorem code1 : code x1 = 1 := rfl
theorem code2 : code x2 = 2 := rfl
theorem code3 : code x3 = 3 := rfl

/-- d(x3) = x1, d(x2) = t x0. -/
def dW (t : K) : Matrix (TotalIdx R3) (TotalIdx R3) K := fun p q =>
  if code p = 1 ∧ code q = 3 then 1 else if code p = 0 ∧ code q = 2 then t else 0

/-- s(x1) = x3, s(x0) = t⁻¹ x2. -/
def sW (t : K) : Matrix (TotalIdx R3) (TotalIdx R3) K := fun p q =>
  if code p = 3 ∧ code q = 1 then 1 else if code p = 2 ∧ code q = 0 then t⁻¹ else 0

theorem degCode (p : TotalIdx R3) :
    (code p = 0 → p.1.1 = 0) ∧ (code p = 1 → p.1.1 = 1) ∧ (code p = 2 → p.1.1 = 1) ∧
      (code p = 3 → p.1.1 = 2) := by
  revert p
  apply allCases <;> decide

theorem dWdeg (t : K) : ∀ p q : TotalIdx R3, q.1.1 ≠ p.1.1 + 1 → dW t p q = 0 := by
  intro p q h
  have hp := degCode p
  have hq := degCode q
  simp only [dW]
  split_ifs with h1 h2
  · exfalso; apply h; rw [hp.2.1 h1.1, hq.2.2.2 h1.2]
  · exfalso; apply h; rw [hp.1 h2.1, hq.2.2.1 h2.2]
  · rfl

theorem sWdeg (t : K) : ∀ p q : TotalIdx R3, p.1.1 ≠ q.1.1 + 1 → sW t p q = 0 := by
  intro p q h
  have hp := degCode p
  have hq := degCode q
  simp only [sW]
  split_ifs with h1 h2
  · exfalso; apply h; rw [hp.2.2.2 h1.1, hq.2.1 h1.2]
  · exfalso; apply h; rw [hp.2.2.1 h2.1, hq.1 h2.2]
  · rfl

theorem dWsq (t : K) : dW t * dW t = 0 := by
  ext p q
  rw [Matrix.zero_apply]
  by_contra h
  have := mulSupp (RA := fun i m => (code i = 1 ∧ code m = 3) ∨ (code i = 0 ∧ code m = 2))
    (RB := fun i m => (code i = 1 ∧ code m = 3) ∨ (code i = 0 ∧ code m = 2))
    (R := fun _ _ => False)
    (A := dW t) (B := dW t)
    (by intro i m hh; simp only [dW] at hh; split_ifs at hh with h1 h2
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd rfl hh)
    (by intro i m hh; simp only [dW] at hh; split_ifs at hh with h1 h2
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd rfl hh)
    (by intro i m j h1 h2; (try dsimp only at h1 h2 ⊢); omega) p q h
  exact this

theorem sWsq (t : K) : sW t * sW t = 0 := by
  ext p q
  rw [Matrix.zero_apply]
  by_contra h
  have := mulSupp (RA := fun i m => (code i = 3 ∧ code m = 1) ∨ (code i = 2 ∧ code m = 0))
    (RB := fun i m => (code i = 3 ∧ code m = 1) ∨ (code i = 2 ∧ code m = 0))
    (R := fun _ _ => False)
    (A := sW t) (B := sW t)
    (by intro i m hh; simp only [sW] at hh; split_ifs at hh with h1 h2
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd rfl hh)
    (by intro i m hh; simp only [sW] at hh; split_ifs at hh with h1 h2
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd rfl hh)
    (by intro i m j h1 h2; (try dsimp only at h1 h2 ⊢); omega) p q h
  exact this

theorem codeInj : ∀ p q : TotalIdx R3, code p = code q → p = q := by
  apply allCases <;> apply allCases <;> intro h <;> first | rfl | exact absurd h (by decide)

theorem oneW (p q : TotalIdx R3) :
    (1 : Matrix (TotalIdx R3) (TotalIdx R3) K) p q = if code p = code q then 1 else 0 := by
  by_cases h : code p = code q
  · rw [if_pos h, codeInj p q h, Matrix.one_apply_eq]
  · rw [if_neg h, Matrix.one_apply_ne (fun e => h (congrArg code e))]

theorem hW (t : K) (ht : t ≠ 0) : dW t * sW t + sW t * dW t = 1 := by
  ext p q
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, sum4, sum4, oneW]
  revert p q
  apply allCases <;> apply allCases <;>
    simp [dW, sW, code0, code1, code2, code3, ht]

def CW (t : {t : K // t ≠ 0}) : FramedComplex K R3 where
  d := dW t.1
  deg_d := dWdeg t.1
  d_sq := dWsq t.1

def SW (t : {t : K // t ≠ 0}) : StrictContraction (CW t) where
  s := sW t.1
  deg_s := sWdeg t.1
  s_sq := sWsq t.1
  homotopy := hW t.1 t.2

def y0 : EvenIdx R3 := ⟨x0, rfl⟩
def y3 : EvenIdx R3 := ⟨x3, rfl⟩
def z1 : OddIdx R3 := ⟨x1, rfl⟩
def z2 : OddIdx R3 := ⟨x2, rfl⟩

theorem evenCases (P : EvenIdx R3 → Prop) (h0 : P y0) (h3 : P y3) : ∀ p, P p := by
  rintro ⟨p, hp⟩
  revert p
  apply allCases
  · intro hp; exact h0
  · intro hp; exact absurd hp (by decide)
  · intro hp; exact absurd hp (by decide)
  · intro hp; exact h3

theorem oddCases (P : OddIdx R3 → Prop) (h1 : P z1) (h2 : P z2) : ∀ p, P p := by
  rintro ⟨p, hp⟩
  revert p
  apply allCases
  · intro hp; exact absurd hp (by decide)
  · intro hp; exact h1
  · intro hp; exact h2
  · intro hp; exact absurd hp (by decide)

def σE : Fin 2 ≃ EvenIdx R3 where
  toFun i := if i = 0 then y0 else y3
  invFun p := if code p.1 = 0 then 0 else 1
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by apply evenCases <;> rfl

def σO : Fin 2 ≃ OddIdx R3 where
  toFun i := if i = 0 then z2 else z1
  invFun p := if code p.1 = 2 then 0 else 1
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by apply oddCases <;> rfl

theorem σE0 : σE 0 = y0 := rfl
theorem σE1 : σE 1 = y3 := rfl
theorem σO0 : σO 0 = z2 := rfl
theorem σO1 : σO 1 = z1 := rfl

theorem part5 : ∃ (e : EvenIdx R3 ≃ OddIdx R3)
    (C : { t : K // t ≠ 0 } → FramedComplex K R3)
    (S : ∀ t : { t : K // t ≠ 0 }, StrictContraction (C t)),
    ∀ t : { t : K // t ≠ 0 }, torsion e (C t) (S t) = t.1 := by
  refine ⟨σE.symm.trans σO, CW, SW, ?_⟩
  intro t
  rw [torsion, ← Matrix.det_submatrix_equiv_self σE, Matrix.det_fin_two]
  show (dW t.1 x0 x2 + sW t.1 x0 x2) * (dW t.1 x3 x1 + sW t.1 x3 x1) -
      (dW t.1 x0 x1 + sW t.1 x0 x1) * (dW t.1 x3 x2 + sW t.1 x3 x2) = t.1
  simp [dW, sW, code0, code1, code2, code3]

end Witness

end P77612

theorem OMA.solution : type_of% @OMA.S_mo_77612.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ n r C S
    exact ⟨P77612.eoMulOe C S, P77612.oeMulEo C S, P77612.cardEq C S,
      fun e => P77612.torsionNe e C S⟩
  · intro K _ n r e C S₁ S₂
    exact P77612.part2 e C S₁ S₂
  · intro K _ n r e C S g g_inv hg _ C' S' hd hs
    exact P77612.part3 e C S g g_inv hg C' S' hd hs
  · intro X _ K _ _ _ n r e C S hd hs
    exact ⟨P77612.part4 X e C S hd hs, fun x => P77612.torsionNe e (C x) (S x)⟩
  · intro K _
    exact P77612.part5
