import OMAStatements.S_mo_490440
import Mathlib

namespace OMA.SKQ
open OMA.S_mo_490440 Matrix

/-! ### Part 1 -/

section P1
variable {n : ℕ} (D : SpecialKahlerData n)

theorem ent (i j k : Fin (2 * n)) :
    D.A (Pi.single k 1) i j = D.A (Pi.single j 1) i k := by
  have h := congrFun (D.A_symm_arg (Pi.single k 1) (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  exact h

theorem symE (x : Fin (2 * n) → ℝ) (i j : Fin (2 * n)) : D.A x i j = D.A x j i := by
  have h := congrFun (congrFun (D.A_symm_mat x) j) i
  rw [Matrix.transpose_apply] at h
  exact h

theorem tr0 (x : Fin (2 * n) → ℝ) : (D.A x).trace = 0 := by
  have h1 : (D.A x * D.I * D.I).trace = -(D.A x).trace := by
    rw [mul_assoc, D.I_sq, mul_neg, mul_one, Matrix.trace_neg]
  have h2 : (D.I * D.A x * D.I).trace = -(D.A x).trace := by
    rw [Matrix.trace_mul_cycle, D.I_sq, neg_mul, one_mul, Matrix.trace_neg]
  have h3 : (D.A x * D.I * D.I).trace = -(D.I * D.A x * D.I).trace := by
    rw [D.A_anti_I, neg_mul, Matrix.trace_neg]
  rw [h1, h2] at h3
  linarith

theorem sum0 :
    ∑ k : Fin (2 * n), (D.A (Pi.single k 1)).mulVec (Pi.single k 1) = 0 := by
  funext i
  rw [Finset.sum_apply]
  have h : ∀ k : Fin (2 * n), (D.A (Pi.single k 1)).mulVec (Pi.single k 1) i
      = D.A (Pi.single i 1) k k := by
    intro k
    rw [Matrix.mulVec_single_one]
    show D.A (Pi.single k 1) i k = _
    rw [symE D _ i k]
    exact ent D k i k
  rw [Finset.sum_congr rfl fun k _ => h k]
  exact tr0 D _

theorem curvSkew (x y : Fin (2 * n) → ℝ) : (skCurv D x y)ᵀ = -(skCurv D x y) := by
  unfold skCurv
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, D.A_symm_mat,
    D.A_symm_mat, neg_sub]

theorem prodI (x y : Fin (2 * n) → ℝ) : D.A y * D.A x * D.I = D.I * (D.A y * D.A x) := by
  rw [mul_assoc, D.A_anti_I, mul_neg, ← mul_assoc, D.A_anti_I, neg_mul, neg_neg, mul_assoc]

theorem curvI (x y : Fin (2 * n) → ℝ) : skCurv D x y * D.I = D.I * skCurv D x y := by
  unfold skCurv
  rw [sub_mul, mul_sub, prodI, prodI]

theorem curvV (x y z : Fin (2 * n) → ℝ) : (skCurv D x y).mulVec z =
    (D.A y).mulVec ((D.A x).mulVec z) - (D.A x).mulVec ((D.A y).mulVec z) := by
  unfold skCurv
  rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem bianchi (x y z : Fin (2 * n) → ℝ) : (skCurv D x y).mulVec z +
    (skCurv D y z).mulVec x + (skCurv D z x).mulVec y = 0 := by
  rw [curvV, curvV, curvV, D.A_symm_arg z x, D.A_symm_arg y x, D.A_symm_arg z y]
  abel

theorem ricF (x : Fin (2 * n) → ℝ) :
    skRic D x = ∑ k : Fin (2 * n), ∑ i : Fin (2 * n), (D.A x i k) ^ 2 := by
  have h : ∀ k : Fin (2 * n), (skCurv D (Pi.single k 1) x).mulVec x ⬝ᵥ Pi.single k 1 =
      (∑ i : Fin (2 * n), (D.A x i k) ^ 2) - D.A ((D.A x).mulVec x) k k := by
    intro k
    rw [dotProduct_single_one, curvV, Pi.sub_apply, D.A_symm_arg (Pi.single k 1) x,
      D.A_symm_arg (Pi.single k 1) ((D.A x).mulVec x), Matrix.mulVec_single_one,
      Matrix.mulVec_single_one]
    have e1 : (D.A x).mulVec ((D.A x).col k) k = ∑ i : Fin (2 * n), (D.A x i k) ^ 2 := by
      show ∑ i : Fin (2 * n), D.A x k i * D.A x i k = _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [symE D x k i, sq]
    rw [e1]
    rfl
  unfold skRic
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_sub_distrib]
  have t : ∑ k : Fin (2 * n), D.A ((D.A x).mulVec x) k k = 0 := tr0 D _
  rw [t, sub_zero]

theorem ricNN (x : Fin (2 * n) → ℝ) : 0 ≤ skRic D x := by
  rw [ricF]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _

theorem ricZ (x : Fin (2 * n) → ℝ) : skRic D x = 0 ↔ D.A x = 0 := by
  constructor
  · intro h
    rw [ricF] at h
    ext i k
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      Finset.sum_nonneg fun i _ => sq_nonneg (D.A x i k))).1 h k (Finset.mem_univ k)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      sq_nonneg (D.A x i k))).1 h1 i (Finset.mem_univ i)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  · intro h
    rw [ricF, h]
    simp

theorem scalNN : 0 ≤ skScal D := Finset.sum_nonneg fun j _ => ricNN D _

theorem scalZ : skScal D = 0 ↔ ∀ x, D.A x = 0 := by
  constructor
  · intro h
    have h1 : ∀ j : Fin (2 * n), D.A (Pi.single j 1) = 0 := fun j =>
      (ricZ D _).1 ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => ricNN D (Pi.single j 1))).1 h j (Finset.mem_univ j))
    have h2 : D.A = 0 := by
      refine (Pi.basisFun ℝ (Fin (2 * n))).ext fun j => ?_
      rw [Pi.basisFun_apply, h1 j]
      rfl
    intro x
    rw [h2]
    rfl
  · intro h
    refine Finset.sum_eq_zero fun j _ => ?_
    exact (ricZ D _).2 (h _)

theorem hol (x : Fin (2 * n) → ℝ) :
    (skCurv D x (D.I.mulVec x)).mulVec (D.I.mulVec x) ⬝ᵥ x =
      2 * ((D.A x).mulVec x ⬝ᵥ (D.A x).mulVec x) := by
  have anti : ∀ y z : Fin (2 * n) → ℝ,
      (D.A y).mulVec (D.I.mulVec z) = -(D.I.mulVec ((D.A y).mulVec z)) := by
    intro y z
    rw [Matrix.mulVec_mulVec, D.A_anti_I, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  have II : ∀ z : Fin (2 * n) → ℝ, D.I.mulVec (D.I.mulVec z) = -z := by
    intro z
    rw [Matrix.mulVec_mulVec, D.I_sq, Matrix.neg_mulVec, Matrix.one_mulVec]
  have aw : ∀ y : Fin (2 * n) → ℝ,
      (D.A (D.I.mulVec x)).mulVec y = -(D.I.mulVec ((D.A x).mulVec y)) := by
    intro y
    rw [D.A_symm_arg, anti, D.A_symm_arg y x]
  have hR : (skCurv D x (D.I.mulVec x)).mulVec (D.I.mulVec x) =
      (D.A x).mulVec ((D.A x).mulVec x) + (D.A x).mulVec ((D.A x).mulVec x) := by
    rw [curvV, aw, aw, anti x x, Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_neg,
      Matrix.mulVec_neg, anti, II, Matrix.mulVec_neg, II]
    simp only [neg_neg, sub_neg_eq_add]
  have hs : (D.A x).mulVec ((D.A x).mulVec x) ⬝ᵥ x =
      (D.A x).mulVec x ⬝ᵥ (D.A x).mulVec x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, D.A_symm_mat]
  rw [hR, add_dotProduct, hs]
  exact (two_mul _).symm

theorem dpNN {m : ℕ} (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem holNN (x : Fin (2 * n) → ℝ) :
    0 ≤ (skCurv D x (D.I.mulVec x)).mulVec (D.I.mulVec x) ⬝ᵥ x := by
  rw [hol]
  have := dpNN ((D.A x).mulVec x)
  linarith

end P1

theorem part1 : Part1 := by
  intro n D
  refine ⟨tr0 D, sum0 D, fun x y => ⟨curvSkew D x y, curvI D x y⟩, bianchi D,
    fun x => ⟨ricF D x, ricNN D x, ricZ D x⟩, ⟨scalNN D, scalZ D, ?_⟩,
    fun x => ⟨hol D x, holNN D x⟩⟩
  intro h x y
  unfold skCurv
  rw [h x, h y]
  simp

/-! ### Part 2 -/

theorem gHerm (n : ℕ) (u v : (Fin n → ℂ) × (Fin n → ℂ)) :
    stdGamma n v u = star (stdGamma n u v) := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  unfold stdGamma stdOmega
  rw [star_mul', star_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hI]
  simp only [Prod.fst_star, Prod.snd_star, Pi.star_apply, star_sub, star_mul', star_star]
  ring

theorem gEig (n : ℕ) (x : Fin n → ℂ) (c : ℂ) (hc : star c = -c) :
    stdGamma n (x, c • x) (x, c • x) =
      (-2 * Complex.I * c) * ((∑ j, Complex.normSq (x j) : ℝ) : ℂ) := by
  unfold stdGamma stdOmega
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : x j * star (x j) = (Complex.normSq (x j) : ℂ) := Complex.mul_conj (x j)
  simp only [Prod.fst_star, Prod.snd_star, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    star_mul', hc]
  linear_combination (-2 * Complex.I * c) * h

theorem nsPos {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) : 0 < ∑ j, Complex.normSq (x j) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ j, Complex.normSq_pos.2 hj⟩

theorem omegaDP (n : ℕ) (u v : (Fin n → ℂ) × (Fin n → ℂ)) :
    stdOmega n u v = u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1 := by
  unfold stdOmega
  rw [Finset.sum_sub_distrib]
  rfl

theorem lagr (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ) :
    (∀ u v : Fin n → ℂ, stdOmega n (u, H.mulVec u) (v, H.mulVec v) = 0) ↔ Hᵀ = H := by
  constructor
  · intro h
    ext i j
    have h1 := h (Pi.single j 1) (Pi.single i 1)
    rw [omegaDP] at h1
    dsimp only at h1
    rw [single_one_dotProduct, dotProduct_single_one, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h1
    rw [Matrix.transpose_apply]
    exact sub_eq_zero.1 h1
  · intro h u v
    rw [omegaDP]
    dsimp only
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, sub_self]

/-- The real quadratic form attached to the imaginary part. -/
def Q {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * (H i j).im * x j

theorem Q0 {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Q H (fun _ => 0) = 0 := by
  unfold Q
  simp

theorem gQ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ) (hH : Hᵀ = H) (v : Fin n → ℂ) :
    (stdGamma n (v, H.mulVec v) (v, H.mulVec v)).re =
      2 * (Q H (fun i => (v i).re) + Q H (fun i => (v i).im)) := by
  have sy : ∀ i j, H i j = H j i := fun i j => (congrFun (congrFun hH i) j).symm
  have cross : ∑ i : Fin n, ∑ j : Fin n, (v i).re * (H i j).re * (v j).im =
      ∑ i : Fin n, ∑ j : Fin n, (v i).im * (H i j).re * (v j).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sy j i]
    ring
  have e1 : (stdGamma n (v, H.mulVec v) (v, H.mulVec v)).re =
      ∑ i : Fin n, 2 * ((v i).re * (H.mulVec v i).im - (v i).im * (H.mulVec v i).re) := by
    unfold stdGamma stdOmega
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Prod.fst_star, Prod.snd_star, Pi.star_apply, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]
    ring
  have e2 : ∀ i, (H.mulVec v i).im =
      ∑ j : Fin n, ((H i j).re * (v j).im + (H i j).im * (v j).re) := by
    intro i
    show (∑ j : Fin n, H i j * v j).im = _
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => Complex.mul_im _ _
  have e3 : ∀ i, (H.mulVec v i).re =
      ∑ j : Fin n, ((H i j).re * (v j).re - (H i j).im * (v j).im) := by
    intro i
    show (∑ j : Fin n, H i j * v j).re = _
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => Complex.mul_re _ _
  have e4 : ∑ i : Fin n, 2 * ((v i).re * (H.mulVec v i).im - (v i).im * (H.mulVec v i).re) =
      2 * ((∑ i : Fin n, ∑ j : Fin n, (v i).re * (H i j).re * (v j).im)
        + Q H (fun i => (v i).re)
        - (∑ i : Fin n, ∑ j : Fin n, (v i).im * (H i j).re * (v j).re)
        + Q H (fun i => (v i).im)) := by
    unfold Q
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i, e3 i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1, e4, cross]
  ring

theorem posIff (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ) (hH : Hᵀ = H) :
    (∀ v : Fin n → ℂ, v ≠ 0 →
        0 < (stdGamma n (v, H.mulVec v) (v, H.mulVec v)).re) ↔
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < Q H x) := by
  constructor
  · intro h x hx
    have hv : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      refine hx (funext fun i => ?_)
      have := congrFun h0 i
      exact Complex.ofReal_eq_zero.1 this
    have h1 := h _ hv
    rw [gQ n H hH] at h1
    simp only [Complex.ofReal_re, Complex.ofReal_im] at h1
    rw [Q0] at h1
    have h2 : Q H (fun i => x i) = Q H x := rfl
    rw [h2] at h1
    linarith
  · intro h v hv
    rw [gQ n H hH]
    have nn : ∀ x : Fin n → ℝ, 0 ≤ Q H x := by
      intro x
      by_cases hx : x = 0
      · rw [hx]
        exact le_of_eq (Q0 H).symm
      · exact (h x hx).le
    by_cases hr : (fun i => (v i).re) = (0 : Fin n → ℝ)
    · have hi : (fun i => (v i).im) ≠ (0 : Fin n → ℝ) := by
        intro hi
        refine hv (funext fun i => ?_)
        exact Complex.ext (congrFun hr i) (congrFun hi i)
      have h1 := h _ hi
      have h2 := nn (fun i => (v i).re)
      linarith
    · have h1 := h _ hr
      have h2 := nn (fun i => (v i).im)
      linarith

theorem part2 : Part2 := by
  intro n
  refine ⟨fun u v => gHerm n u v, ?_, lagr n, ?_⟩
  · intro x hx
    have hp := nsPos hx
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    have hI' : star (-Complex.I) = -(-Complex.I) := by rw [star_neg, hI]
    constructor
    · rw [gEig n x Complex.I hI]
      have e : -2 * Complex.I * Complex.I = ((2 : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.I_mul_I]
        push_cast
        ring
      rw [e, ← Complex.ofReal_mul, Complex.ofReal_re]
      linarith
    · rw [gEig n x (-Complex.I) hI']
      have e : -2 * Complex.I * -Complex.I = ((-2 : ℝ) : ℂ) := by
        rw [mul_neg, mul_assoc, Complex.I_mul_I]
        push_cast
        ring
      rw [e, ← Complex.ofReal_mul, Complex.ofReal_re]
      linarith
  · intro H hH
    exact posIff n H hH

/-! ### Part 3 -/

/-- Liouville for entire functions with positive imaginary part. -/
theorem liou {n : ℕ} (f : (Fin n → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (hp : ∀ z, 0 < (f z).im) (z w : Fin n → ℂ) : f z = f w := by
  have him : ∀ z, 1 ≤ (f z + Complex.I).im := by
    intro z
    rw [Complex.add_im, Complex.I_im]
    have := hp z
    linarith
  have hne : ∀ z, f z + Complex.I ≠ 0 := by
    intro z h
    have h1 := him z
    rw [h, Complex.zero_im] at h1
    linarith
  have hd : Differentiable ℂ (fun z => (f z + Complex.I)⁻¹) := by
    intro z
    exact ((hf z).add_const Complex.I).inv (hne z)
  have hb : Bornology.IsBounded (Set.range fun z => (f z + Complex.I)⁻¹) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff]
    show ‖(f z + Complex.I)⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ ((him z).trans (Complex.im_le_norm _))
  have h := hd.apply_eq_apply_of_bounded hb z w
  have h' : (f z + Complex.I)⁻¹ = (f w + Complex.I)⁻¹ := h
  exact add_right_cancel (inv_injective h')

/-- The complex quadratic value of `H` at a real vector. -/
def S {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, (x i : ℂ) * H i j * (x j : ℂ)

theorem Sim {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) : (S H x).im = Q H x := by
  unfold S Q
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.im_ofReal_mul]
  ring

theorem S1 {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    S H (Pi.single i 1) = H i i := by
  unfold S
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb]
    simp
  · intro h
    exact absurd (Finset.mem_univ i) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.single_eq_of_ne hb]
    simp
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem Sadd {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    S H (Pi.single i 1 + Pi.single j 1) = H i i + H i j + H j i + H j j := by
  have key : ∀ a b : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (((Pi.single a 1 : Fin n → ℝ) k : ℝ) : ℂ) * H k l *
        (((Pi.single b 1 : Fin n → ℝ) l : ℝ) : ℂ) = H a b := by
    intro a b
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      rw [Pi.single_eq_of_ne hc]
      simp
    · intro h
      exact absurd (Finset.mem_univ b) h
    · intro c _ hc
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Pi.single_eq_of_ne hc]
      simp
    · intro h
      exact absurd (Finset.mem_univ a) h
  rw [← key i i, ← key i j, ← key j i, ← key j j]
  unfold S
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.add_apply, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_add]
  ring

theorem part3 : Part3 := by
  intro n _ H hd hs hp z w
  have hS : ∀ x : Fin n → ℝ, S (H z) x = S (H w) x := by
    intro x
    by_cases hx : x = 0
    · rw [hx]
      unfold S
      simp
    · refine liou (fun u => S (H u) x) ?_ ?_ z w
      · unfold S
        refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => ?_
        exact ((hd i j).const_mul _).mul_const _
      · intro u
        show 0 < (S (H u) x).im
        rw [Sim]
        exact hp u x hx
  have sy : ∀ u i j, H u i j = H u j i := fun u i j => (congrFun (congrFun (hs u) i) j).symm
  ext i j
  have h1 := hS (Pi.single i 1)
  have h2 := hS (Pi.single j 1)
  have h3 := hS (Pi.single i 1 + Pi.single j 1)
  rw [S1, S1] at h1 h2
  rw [Sadd, Sadd, sy z j i, sy w j i] at h3
  linear_combination (1 / 2 : ℂ) * h3 - (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2

/-! ### Part 4 -/

theorem part4a : Part4a := by
  refine ⟨fun z => ⟨?_, ?_⟩, ⟨Complex.I, 2 * Complex.I, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h := (hasDerivAt_pow 3 z).div_const 6
    refine h.congr_deriv ?_
    norm_num <;> ring
  · have h := (hasDerivAt_pow 2 z).div_const 2
    refine h.congr_deriv ?_
    norm_num
  · simp
  · simp
  · intro h
    have := congrArg Complex.im h
    simp at this
  · intro y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [one_div]
      exact Real.hasDerivAt_log hy.ne'
    · simp only [one_div]
      exact hasDerivAt_inv hy.ne'
    · have := hy.ne'
      field_simp
    · positivity
  · intro a _
    have e : ∀ t : ℝ, Real.sqrt t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow
    simp only [e]
    rw [integral_rpow (Or.inl (by norm_num))]
    have h2 : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
    rw [h2, Real.zero_rpow (by norm_num)]
    ring

theorem part4b : Part4b := by
  intro r hr hr1
  have hL : Real.log r < 0 := Real.log_neg hr hr1
  have hL0 : Real.log r ≠ 0 := hL.ne
  have hr0 : r ≠ 0 := hr.ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := hpi.ne'
  have hm : 0 < logMetric r := div_pos (neg_pos.2 hL) (by linarith)
  have hlog := Real.hasDerivAt_log hr0
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt logMetric (-r⁻¹ / (2 * Real.pi)) r :=
      (hlog.neg).div_const (2 * Real.pi)
    have h2 := h1.log hm.ne'
    refine h2.congr_deriv ?_
    unfold logMetric
    field_simp
  · have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log r + r * r⁻¹) r :=
      (hasDerivAt_id' r).mul hlog
    have h2 : HasDerivAt (fun t : ℝ => (t * Real.log t)⁻¹)
        (-(1 * Real.log r + r * r⁻¹) / (r * Real.log r) ^ 2) r :=
      h1.inv (mul_ne_zero hr0 hL0)
    have h3 : HasDerivAt (fun t : ℝ => t * (t * Real.log t)⁻¹)
        (1 * (r * Real.log r)⁻¹ +
          r * (-(1 * Real.log r + r * r⁻¹) / (r * Real.log r) ^ 2)) r :=
      (hasDerivAt_id' r).mul h2
    have e : (fun t : ℝ => t * (1 / (t * Real.log t))) =
        fun t : ℝ => t * (t * Real.log t)⁻¹ := by
      funext t
      rw [one_div]
    rw [e]
    refine h3.congr_deriv ?_
    field_simp
    ring
  · unfold logMetric
    field_simp
  · have : 0 < -Real.log r := neg_pos.2 hL
    positivity

theorem jE (M : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    (Mᵀ * sympJ2 * M) i j = M 0 i * M 1 j - M 1 i * M 0 j := by
  have e00 : sympJ2 0 0 = 0 := rfl
  have e01 : sympJ2 0 1 = 1 := rfl
  have e10 : sympJ2 1 0 = -1 := rfl
  have e11 : sympJ2 1 1 = 0 := rfl
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, e00, e01, e10, e11]
  ring

theorem jInv (M : Matrix (Fin 2) (Fin 2) ℤ) (h : M.det = 1) :
    Mᵀ * sympJ2 * M = sympJ2 := by
  rw [Matrix.det_fin_two] at h
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
  · rw [jE]
    show _ = (0 : ℤ)
    ring
  · rw [jE]
    show _ = (1 : ℤ)
    linarith
  · rw [jE]
    show _ = (-1 : ℤ)
    linarith
  · rw [jE]
    show _ = (0 : ℤ)
    ring

theorem mob (M : Matrix (Fin 2) (Fin 2) ℤ) (h : M.det = 1) (τ : ℂ) (hτ : 0 < τ.im) :
    (M 1 0 : ℂ) * τ + (M 1 1 : ℂ) ≠ 0 ∧
      (((M 0 0 : ℂ) * τ + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * τ + (M 1 1 : ℂ))).im =
        τ.im / ‖(M 1 0 : ℂ) * τ + (M 1 1 : ℂ)‖ ^ 2 := by
  rw [Matrix.det_fin_two] at h
  have hR : (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast h
  have re1 : ((M 1 0 : ℂ) * τ + (M 1 1 : ℂ)).re = M 1 0 * τ.re + M 1 1 := by
    simp [Complex.mul_re]
  have im1 : ((M 1 0 : ℂ) * τ + (M 1 1 : ℂ)).im = M 1 0 * τ.im := by
    simp [Complex.mul_im]
  have re0 : ((M 0 0 : ℂ) * τ + (M 0 1 : ℂ)).re = M 0 0 * τ.re + M 0 1 := by
    simp [Complex.mul_re]
  have im0 : ((M 0 0 : ℂ) * τ + (M 0 1 : ℂ)).im = M 0 0 * τ.im := by
    simp [Complex.mul_im]
  constructor
  · intro h0
    rw [h0, Complex.zero_im] at im1
    rw [h0, Complex.zero_re] at re1
    have c0 : (M 1 0 : ℝ) = 0 := by
      rcases mul_eq_zero.1 im1.symm with h1 | h1
      · exact h1
      · exact absurd h1 hτ.ne'
    rw [c0, zero_mul, zero_add] at re1
    rw [c0, ← re1] at hR
    norm_num at hR
  · rw [Complex.div_im, Complex.sq_norm, re1, im1, re0, im0, ← sub_div]
    congr 1
    linear_combination τ.im * hR

theorem part4c : Part4c := by
  have hd : monodromyLog.det = 1 := by
    rw [Matrix.det_fin_two]
    rfl
  refine ⟨⟨hd, jInv _ hd⟩, fun M hM => ⟨jInv M hM, fun τ hτ => ?_⟩⟩
  obtain ⟨h1, h2⟩ := mob M hM τ hτ
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  exact div_pos hτ (pow_pos (norm_pos_iff.2 h1) 2)

end OMA.SKQ

theorem OMA.solution : type_of% @OMA.S_mo_490440.main :=
  ⟨OMA.SKQ.part1, OMA.SKQ.part2, OMA.SKQ.part3, OMA.SKQ.part4a, OMA.SKQ.part4b,
    OMA.SKQ.part4c⟩
