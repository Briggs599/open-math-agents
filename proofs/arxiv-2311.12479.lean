import OMAStatements.S_arxiv_2311_12479
import Mathlib

/-! Own proof. `sumFin` agrees with `Finset.sum`, so `matMul` is matrix multiplication.
Super skew-symmetry and the super Jacobi identity follow from associativity and
bilinearity of the product, by cases on the parities. For closure of `osp` under the
superbracket we write the defining condition as `Aᵀ J = -(D_p (J A))` with the diagonal sign
matrix `D_p`; homogeneity gives `Bᵀ D_p = ε(p,q) • (D_p Bᵀ)`, and the claim becomes an identity in
a ring. The Cartan elements are diagonal, the form pairs indices whose Cartan entries are
opposite, and the statements on weights are direct computations. -/

namespace OMA.P_arxiv_2311_12479
open OMA.S_arxiv_2311_12479
open scoped Matrix

theorem sumFin_eq {N : Nat} (f : Fin N → Int) : sumFin f = ∑ i, f i := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih]
    rfl

/-- View an integer supermatrix as a Mathlib matrix. -/
abbrev toM {N : Nat} (A : SMat N) : Matrix (Fin N) (Fin N) ℤ := Matrix.of A

theorem matMul_apply {N : Nat} (A B : SMat N) (i j : Fin N) :
    matMul A B i j = (toM A * toM B) i j := by
  simp only [toM, matMul, sumFin_eq, Matrix.mul_apply, Matrix.of_apply]

theorem toM_trans {N : Nat} (A : SMat N) : toM (matTrans A) = (toM A)ᵀ := by
  ext i j
  rfl

theorem matMul_assoc {N : Nat} (A B C : SMat N) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul, sumFin_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem matMul_add_right {N : Nat} (A X Y : SMat N) :
    matMul A (matAdd X Y) = matAdd (matMul A X) (matMul A Y) := by
  funext i j
  simp only [matMul, matAdd, sumFin_eq, mul_add, Finset.sum_add_distrib]

theorem matMul_add_left {N : Nat} (A X Y : SMat N) :
    matMul (matAdd X Y) A = matAdd (matMul X A) (matMul Y A) := by
  funext i j
  simp only [matMul, matAdd, sumFin_eq, add_mul, Finset.sum_add_distrib]

theorem matMul_scale_right {N : Nat} (c : Int) (A X : SMat N) :
    matMul A (matScale c X) = matScale c (matMul A X) := by
  funext i j
  simp only [matMul, matScale, sumFin_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem matMul_scale_left {N : Nat} (c : Int) (A X : SMat N) :
    matMul (matScale c X) A = matScale c (matMul X A) := by
  funext i j
  simp only [matMul, matScale, sumFin_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem sign_xor (p a b : Bool) : superSign p (xor a b) = superSign p a * superSign p b := by
  cases p <;> cases a <;> cases b <;> decide

theorem sign_sq (p a : Bool) : superSign p a * superSign p a = 1 := by
  cases p <;> cases a <;> decide

theorem sign_mul (p q a : Bool) : superSign p a * superSign q a = superSign (xor p q) a := by
  cases p <;> cases q <;> cases a <;> decide

theorem sign_comm (p q : Bool) : superSign q p = superSign p q := by
  cases p <;> cases q <;> decide

theorem ss_tt : superSign true true = -1 := rfl
theorem ss_tf : superSign true false = 1 := rfl
theorem ss_ft : superSign false true = 1 := rfl
theorem ss_ff : superSign false false = 1 := rfl

theorem xor_chain (a b c : Bool) : xor a c = xor (xor a b) (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem part1 : ∀ (N : Nat) (p q r : Bool) (A B C : SMat N),
    superBracket q p B A = matScale (-superSign p q) (superBracket p q A B) ∧
      matAdd
        (matAdd
          (matScale (superSign p r) (superBracket p (xor q r) A (superBracket q r B C)))
          (matScale (superSign q p) (superBracket q (xor r p) B (superBracket r p C A))))
        (matScale (superSign r q) (superBracket r (xor p q) C (superBracket p q A B))) =
        matZero := by
  intro N p q r A B C
  constructor
  · funext i j
    simp only [superBracket, matAdd, matScale]
    cases p <;> cases q <;>
      first
      | (simp only [ss_tt, ss_tf, ss_ft, ss_ff] <;> ring)
      | (simp [superSign, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring)
  · simp only [superBracket, matMul_add_right, matMul_add_left, matMul_scale_right,
      matMul_scale_left, matMul_assoc]
    funext i j
    simp only [matAdd, matScale, matZero]
    cases p <;> cases q <;> cases r <;>
      first
      | (simp only [ss_tt, ss_tf, ss_ft, ss_ff, Bool.xor_false, Bool.false_xor, Bool.xor_true,
          Bool.true_xor, Bool.not_true, Bool.not_false] <;> ring)
      | (simp [superSign, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring)

/-- The ring identity behind closure of `osp` under the superbracket. -/
theorem alg {R : Type*} [Ring R] (A B J X Y Dp Dq D : R) (s : ℤ) (hs : s * s = 1)
    (hX : A * J = -(Dp * (J * X))) (hY : B * J = -(Dq * (J * Y)))
    (cY : B * Dp = s • (Dp * B)) (cX : A * Dq = s • (Dq * A))
    (d1 : Dp * Dq = D) (d2 : Dq * Dp = D) :
    (B * A + (-s) • (A * B)) * J = -(D * (J * (X * Y + (-s) • (Y * X)))) := by
  have h1 : B * A * J = -((B * Dp) * (J * X)) := by
    rw [mul_assoc B A J, hX]
    noncomm_ring
  have h2 : (B * Dp) * (J * X) = s • (Dp * (B * J) * X) := by
    rw [cY, smul_mul_assoc]
    congr 1
    noncomm_ring
  have h3 : Dp * (B * J) * X = -(D * (J * (Y * X))) := by
    rw [hY, ← d1]
    noncomm_ring
  have g1 : A * B * J = -((A * Dq) * (J * Y)) := by
    rw [mul_assoc A B J, hY]
    noncomm_ring
  have g2 : (A * Dq) * (J * Y) = s • (Dq * (A * J) * Y) := by
    rw [cX, smul_mul_assoc]
    congr 1
    noncomm_ring
  have g3 : Dq * (A * J) * Y = -(D * (J * (X * Y))) := by
    rw [hX, ← d2]
    noncomm_ring
  calc (B * A + (-s) • (A * B)) * J = B * A * J + (-s) • (A * B * J) := by
        rw [add_mul, smul_mul_assoc]
    _ = -(s • -(D * (J * (Y * X)))) + (-s) • -(s • -(D * (J * (X * Y)))) := by
        rw [h1, h2, h3, g1, g2, g3]
    _ = -(D * (J * (X * Y + (-s) • (Y * X)))) := by
        rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm]
        simp only [smul_neg, neg_neg, neg_smul, smul_smul, neg_mul, hs, one_smul]
        abel

theorem form_matrix (n m : Nat) (p : Bool) (A : SMat (ospDim n m))
    (hA : ∀ i j, matMul (matTrans A) (ospForm n m) i j +
      superSign p (ospParity n m i) * matMul (ospForm n m) A i j = 0) :
    (toM A)ᵀ * toM (ospForm n m) =
      -(Matrix.diagonal (fun i => superSign p (ospParity n m i)) * (toM (ospForm n m) * toM A)) := by
  ext i j
  have h := hA i j
  rw [matMul_apply, matMul_apply, toM_trans] at h
  simp only [Matrix.neg_apply, Matrix.diagonal_mul]
  linarith

theorem comm_lemma (n m : Nat) (p q : Bool) (Y : SMat (ospDim n m)) (hY : IsHomog n m q Y) :
    (toM Y)ᵀ * Matrix.diagonal (fun i => superSign p (ospParity n m i)) =
      superSign p q • (Matrix.diagonal (fun i => superSign p (ospParity n m i)) * (toM Y)ᵀ) := by
  ext i k
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.transpose_apply, smul_eq_mul, toM, Matrix.of_apply]
  by_cases h : Y k i = 0
  · rw [h]
    ring
  · have e : xor (ospParity n m k) (ospParity n m i) = q := by
      by_contra h'
      exact h (hY k i h')
    rw [← e, sign_xor]
    have hb := sign_sq p (ospParity n m i)
    linear_combination (-(Y k i * superSign p (ospParity n m k))) * hb

theorem diag_mul (n m : Nat) (p q : Bool) :
    (Matrix.diagonal (fun i => superSign p (ospParity n m i)) :
        Matrix (Fin (ospDim n m)) (Fin (ospDim n m)) ℤ) *
        Matrix.diagonal (fun i => superSign q (ospParity n m i)) =
      Matrix.diagonal (fun i => superSign (xor p q) (ospParity n m i)) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact sign_mul _ _ _

theorem homog_bracket (n m : Nat) (p q : Bool) (X Y : SMat (ospDim n m))
    (hX : IsHomog n m p X) (hY : IsHomog n m q Y) :
    IsHomog n m (xor p q) (superBracket p q X Y) := by
  intro i j hij
  simp only [superBracket, matAdd, matScale, matMul, sumFin_eq]
  have t1 : ∑ k, X i k * Y k j = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : X i k = 0
    · simp [h1]
    by_cases h2 : Y k j = 0
    · simp [h2]
    exfalso
    apply hij
    have e1 : xor (ospParity n m i) (ospParity n m k) = p := by
      by_contra h
      exact h1 (hX i k h)
    have e2 : xor (ospParity n m k) (ospParity n m j) = q := by
      by_contra h
      exact h2 (hY k j h)
    rw [← e1, ← e2]
    exact xor_chain _ _ _
  have t2 : ∑ k, Y i k * X k j = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : Y i k = 0
    · simp [h1]
    by_cases h2 : X k j = 0
    · simp [h2]
    exfalso
    apply hij
    have e1 : xor (ospParity n m i) (ospParity n m k) = q := by
      by_contra h
      exact h1 (hY i k h)
    have e2 : xor (ospParity n m k) (ospParity n m j) = p := by
      by_contra h
      exact h2 (hX k j h)
    rw [Bool.xor_comm p q, ← e1, ← e2]
    exact xor_chain _ _ _
  rw [t1, t2]
  ring

theorem part2 : ∀ (n m : Nat) (p q : Bool) (X Y : SMat (ospDim n m)),
    IsOsp n m p X → IsOsp n m q Y → IsOsp n m (xor p q) (superBracket p q X Y) := by
  intro n m p q X Y hX hY
  obtain ⟨hXh, hXf⟩ := hX
  obtain ⟨hYh, hYf⟩ := hY
  refine ⟨homog_bracket n m p q X Y hXh hYh, ?_⟩
  have hXm := form_matrix n m p X hXf
  have hYm := form_matrix n m q Y hYf
  have cY := comm_lemma n m p q Y hYh
  have cX := comm_lemma n m q p X hXh
  rw [sign_comm p q] at cX
  have d1 := diag_mul n m p q
  have d2 := diag_mul n m q p
  rw [Bool.xor_comm q p] at d2
  have hZ := alg ((toM X)ᵀ) ((toM Y)ᵀ) (toM (ospForm n m)) (toM X) (toM Y)
    (Matrix.diagonal (fun i => superSign p (ospParity n m i)))
    (Matrix.diagonal (fun i => superSign q (ospParity n m i)))
    (Matrix.diagonal (fun i => superSign (xor p q) (ospParity n m i)))
    (superSign p q) (sign_sq p q) hXm hYm cY cX d1 d2
  have hMZ : toM (superBracket p q X Y) = toM X * toM Y + (-superSign p q) • (toM Y * toM X) := by
    ext i j
    simp only [superBracket, matAdd, matScale, toM, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, matMul, sumFin_eq]
  have hfin : (toM (superBracket p q X Y))ᵀ * toM (ospForm n m) =
      -(Matrix.diagonal (fun i => superSign (xor p q) (ospParity n m i)) *
        (toM (ospForm n m) * toM (superBracket p q X Y))) := by
    rw [hMZ, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_mul]
    exact hZ
  intro i j
  have h := congrArg (fun M : Matrix (Fin (ospDim n m)) (Fin (ospDim n m)) ℤ => M i j) hfin
  simp only [Matrix.neg_apply, Matrix.diagonal_mul] at h
  rw [matMul_apply, matMul_apply, toM_trans]
  linarith

/-- The diagonal entries of the Cartan element. -/
def cdiag (n m : Nat) (h : Fin n → Int) (d : Fin m → Int) (i : Fin (ospDim n m)) : Int :=
  ospCartan n m h d i i

theorem cartan_diag (n m : Nat) (h : Fin n → Int) (d : Fin m → Int) :
    toM (ospCartan n m h d) = Matrix.diagonal (cdiag n m h d) := by
  ext i j
  rw [Matrix.diagonal_apply]
  show ospCartan n m h d i j = _
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    rfl
  · rw [if_neg hij]
    show (if i = j then _ else 0) = 0
    rw [if_neg hij]

theorem form_cases (n m : Nat) (i j : Fin (ospDim n m)) (hJ : ospForm n m i j ≠ 0) :
    (i.val < 2 * n + 1 ∧ j.val < 2 * n + 1 ∧ i.val + j.val = 2 * n) ∨
      (2 * n + 1 ≤ i.val ∧ 2 * n + 1 ≤ j.val ∧ (j.val = i.val + m ∨ i.val = j.val + m)) := by
  unfold ospForm at hJ
  split_ifs at hJ with h1 h2 h3 h4 h5 <;> first | exact absurd rfl hJ | omega

theorem form_pair (n m : Nat) (h : Fin n → Int) (d : Fin m → Int) (i j : Fin (ospDim n m))
    (hJ : ospForm n m i j ≠ 0) : cdiag n m h d i + cdiag n m h d j = 0 := by
  have hi : i.val < 2 * n + 1 + 2 * m := i.isLt
  have hj : j.val < 2 * n + 1 + 2 * m := j.isLt
  rcases form_cases n m i j hJ with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3 | a3⟩
  · rcases lt_trichotomy i.val n with b | b | b
    · have e : h ⟨2 * n - j.val, by omega⟩ = h ⟨i.val, b⟩ :=
        congrArg h (Fin.ext (show 2 * n - j.val = i.val by omega))
      simp only [cdiag, ospCartan, if_true, b, (show ¬ j.val < n by omega),
        (show ¬ j.val = n by omega), (show j.val < 2 * n + 1 by omega), dite_true, dite_false, eq_self_iff_true, ↓reduceIte, ↓reduceDIte]
      linarith
    · have bj : j.val = n := by omega
      simp only [cdiag, ospCartan, if_true, b, bj, lt_self_iff_false, dite_true, dite_false,
        eq_self_iff_true, ↓reduceIte, ↓reduceDIte] <;> simp
    · have e : h ⟨2 * n - i.val, by omega⟩ = h ⟨j.val, by omega⟩ :=
        congrArg h (Fin.ext (show 2 * n - i.val = j.val by omega))
      simp only [cdiag, ospCartan, if_true, (show ¬ i.val < n by omega),
        (show ¬ i.val = n by omega), (show i.val < 2 * n + 1 by omega),
        (show j.val < n by omega), dite_true, dite_false, eq_self_iff_true, ↓reduceIte, ↓reduceDIte]
      linarith
  · have e : d ⟨j.val - (2 * n + 1 + m), by omega⟩ = d ⟨i.val - (2 * n + 1), by omega⟩ :=
      congrArg d (Fin.ext (show j.val - (2 * n + 1 + m) = i.val - (2 * n + 1) by omega))
    simp only [cdiag, ospCartan, if_true, (show ¬ i.val < n by omega),
      (show ¬ i.val = n by omega), (show ¬ i.val < 2 * n + 1 by omega),
      (show i.val < 2 * n + 1 + m by omega), (show ¬ j.val < n by omega),
      (show ¬ j.val = n by omega), (show ¬ j.val < 2 * n + 1 by omega),
      (show ¬ j.val < 2 * n + 1 + m by omega), dite_true, dite_false, eq_self_iff_true, ↓reduceIte, ↓reduceDIte]
    linarith
  · have e : d ⟨i.val - (2 * n + 1 + m), by omega⟩ = d ⟨j.val - (2 * n + 1), by omega⟩ :=
      congrArg d (Fin.ext (show i.val - (2 * n + 1 + m) = j.val - (2 * n + 1) by omega))
    simp only [cdiag, ospCartan, if_true, (show ¬ i.val < n by omega),
      (show ¬ i.val = n by omega), (show ¬ i.val < 2 * n + 1 by omega),
      (show ¬ i.val < 2 * n + 1 + m by omega), (show ¬ j.val < n by omega),
      (show ¬ j.val = n by omega), (show ¬ j.val < 2 * n + 1 by omega),
      (show j.val < 2 * n + 1 + m by omega), dite_true, dite_false, eq_self_iff_true, ↓reduceIte, ↓reduceDIte]
    linarith

theorem part3 : ∀ (n m : Nat) (h₁ h₂ : Fin n → Int) (d₁ d₂ : Fin m → Int),
    IsOsp n m false (ospCartan n m h₁ d₁) ∧
      superBracket false false (ospCartan n m h₁ d₁) (ospCartan n m h₂ d₂) = matZero := by
  intro n m h₁ h₂ d₁ d₂
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    show (if i = j then _ else 0) = 0
    by_cases e : i = j
    · subst e
      exact absurd (Bool.xor_self _) hij
    · rw [if_neg e]
  · intro i j
    rw [matMul_apply, matMul_apply, toM_trans, cartan_diag]
    simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal, toM,
      Matrix.of_apply]
    have hs : superSign false (ospParity n m i) = 1 := by
      first
      | rfl
      | simp [superSign]
    rw [hs]
    by_cases hJ : ospForm n m i j = 0
    · rw [hJ]
      ring
    · have := form_pair n m h₁ d₁ i j hJ
      have e : cdiag n m h₁ d₁ i = -cdiag n m h₁ d₁ j := by linarith
      rw [e]
      ring
  · funext i j
    show matMul (ospCartan n m h₁ d₁) (ospCartan n m h₂ d₂) i j +
      -superSign false false * matMul (ospCartan n m h₂ d₂) (ospCartan n m h₁ d₁) i j = 0
    rw [matMul_apply, matMul_apply, cartan_diag, cartan_diag, ss_ff]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> ring

theorem sq_ind_sum {k : Nat} (a : Fin k) (v : Int) (hv : v * v = 1) :
    ∑ i : Fin k, (if i = a then v else 0) * (if i = a then v else 0) = 1 := by
  rw [Finset.sum_eq_single a]
  · simp [hv]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem part4 : ∀ (n m : Nat) (a : Fin n) (c : Fin m),
    ospPairing n m (oddRoot n m a c) (oddRoot n m a c) = 0 := by
  intro n m a c
  simp only [ospPairing, oddRoot, sumFin_eq]
  rw [sq_ind_sum a (-1) (by norm_num), sq_ind_sum c 1 (by norm_num)]
  norm_num

theorem pairing_add_left (n m : Nat) (u v w : Weight n m) :
    ospPairing n m (wAdd u v) w = ospPairing n m u w + ospPairing n m v w := by
  simp only [ospPairing, wAdd, sumFin_eq, add_mul, Finset.sum_add_distrib]
  ring

theorem pairing_neg_right (n m : Nat) (u w : Weight n m) :
    ospPairing n m u (wNeg w) = -ospPairing n m u w := by
  simp only [ospPairing, wNeg, sumFin_eq, mul_neg, Finset.sum_neg_distrib]
  ring

theorem wAdd_wNeg (n m : Nat) (w a : Weight n m) : wAdd (wAdd w a) (wNeg a) = w := by
  obtain ⟨w1, w2⟩ := w
  simp only [wAdd, wNeg, add_neg_cancel_right]

theorem part5 : ∀ (n m : Nat) (α w : Weight n m),
    ospPairing n m α α = 0 →
      ospPairing n m (oddReflect n m α w) α = ospPairing n m w α ∧
        oddReflect n m (wNeg α) (oddReflect n m α w) = w := by
  intro n m α w hα
  by_cases h0 : ospPairing n m w α = 0
  · have r1 : oddReflect n m α w = w := by
      unfold oddReflect
      rw [if_pos h0]
    rw [r1]
    refine ⟨rfl, ?_⟩
    have hc : ospPairing n m w (wNeg α) = 0 := by rw [pairing_neg_right, h0, neg_zero]
    unfold oddReflect
    rw [if_pos hc]
  · have r1 : oddReflect n m α w = wAdd w α := by
      unfold oddReflect
      rw [if_neg h0]
    rw [r1]
    refine ⟨by rw [pairing_add_left, hα, add_zero], ?_⟩
    have hc : ¬ ospPairing n m (wAdd w α) (wNeg α) = 0 := by
      rw [pairing_neg_right, pairing_add_left, hα, add_zero, neg_eq_zero]
      exact h0
    unfold oddReflect
    rw [if_neg hc]
    exact wAdd_wNeg n m w α

theorem part6 : ∀ (m : Nat) (c : Fin m) (w : Weight 1 m),
    let z0 : Fin 1 := ⟨0, by decide⟩
    let α := oddRoot 1 m z0 c
    ospPairing 1 m w α = -(w.1 z0 + w.2 c) ∧
      (oddReflect 1 m α w).1 z0 + (oddReflect 1 m α w).2 c = w.1 z0 + w.2 c ∧
      (w.1 z0 + w.2 c = 0 ↔ oddReflect 1 m α w = w) := by
  intro m c w z0 α
  have key : ospPairing 1 m w α = -(w.1 z0 + w.2 c) := by
    have e1 : ∑ i : Fin 1, w.1 i * (if i = z0 then (-1 : Int) else 0) = -w.1 z0 := by
      rw [Finset.sum_eq_single z0]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_univ z0) h
    have e2 : ∑ j : Fin m, w.2 j * (if j = c then (1 : Int) else 0) = w.2 c := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_univ c) h
    show sumFin (fun a => w.1 a * (oddRoot 1 m z0 c).1 a) -
      sumFin (fun c' => w.2 c' * (oddRoot 1 m z0 c).2 c') = _
    simp only [oddRoot, sumFin_eq]
    rw [e1, e2]
    ring
  refine ⟨key, ?_, ?_⟩
  · by_cases h0 : ospPairing 1 m w α = 0
    · have r1 : oddReflect 1 m α w = w := by
        unfold oddReflect
        rw [if_pos h0]
      rw [r1]
    · have r1 : oddReflect 1 m α w = wAdd w α := by
        unfold oddReflect
        rw [if_neg h0]
      rw [r1]
      simp [wAdd, α, oddRoot] <;> ring
  · constructor
    · intro hs
      have hc : ospPairing 1 m w α = 0 := by rw [key, hs, neg_zero]
      unfold oddReflect
      rw [if_pos hc]
    · intro hr
      by_contra hs
      have h0 : ospPairing 1 m w α ≠ 0 := by
        rw [key]
        intro h'
        exact hs (by linarith)
      have r1 : oddReflect 1 m α w = wAdd w α := by
        unfold oddReflect
        rw [if_neg h0]
      rw [r1] at hr
      have := congrArg (fun x : Weight 1 m => x.2 c) hr
      simp [wAdd, α, oddRoot] at this <;> linarith

end OMA.P_arxiv_2311_12479

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_12479.main :=
  ⟨OMA.P_arxiv_2311_12479.part1, OMA.P_arxiv_2311_12479.part2, OMA.P_arxiv_2311_12479.part3,
    OMA.P_arxiv_2311_12479.part4, OMA.P_arxiv_2311_12479.part5, OMA.P_arxiv_2311_12479.part6⟩
