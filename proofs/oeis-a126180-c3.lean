import OMAStatements.S_oeis_a126180_c3
import Mathlib

/-! Weighted sums over the trees with n edges, split at the root, give equations for the series T of
the trees, B of the vertices with two children and A of the branches. With Q = 1 - 3X - 2X²T this is
the generating function; the recurrence is the coefficient form of a second order linear differential
equation for A (θ = X d/dX). -/

namespace RR3A126180

open PowerSeries OMA.S_oeis_a126180_c3
noncomputable section

/-! ### Sums over the trees with a given number of edges -/

theorem fin_le : ∀ n : ℕ, {t : HexTree | t.edges ≤ n}.Finite
  | 0 => by
    refine Set.Finite.subset (Set.finite_singleton HexTree.leaf) ?_
    intro t ht
    cases t with
    | leaf => exact rfl
    | one d t =>
      have h : t.edges + 1 ≤ 0 := ht
      omega
    | two l r =>
      have h : l.edges + r.edges + 2 ≤ 0 := ht
      omega
  | n + 1 => by
    have h1 : (Set.image2 HexTree.one (Set.univ : Set (Fin 3)) {t : HexTree | t.edges ≤ n}).Finite :=
      Set.finite_univ.image2 _ (fin_le n)
    have h2 : (Set.image2 HexTree.two {t : HexTree | t.edges ≤ n} {t : HexTree | t.edges ≤ n}).Finite :=
      (fin_le n).image2 _ (fin_le n)
    refine Set.Finite.subset ((h1.union h2).insert HexTree.leaf) ?_
    intro t ht
    cases t with
    | leaf => exact Set.mem_insert _ _
    | one d t =>
      have h : t.edges + 1 ≤ n + 1 := ht
      refine Set.mem_insert_of_mem _ (Or.inl (Set.mem_image2_of_mem (Set.mem_univ d) ?_))
      show t.edges ≤ n
      omega
    | two l r =>
      have h : l.edges + r.edges + 2 ≤ n + 1 := ht
      refine Set.mem_insert_of_mem _ (Or.inr (Set.mem_image2_of_mem ?_ ?_))
      · show l.edges ≤ n
        omega
      · show r.edges ≤ n
        omega

theorem fin_eq (n : ℕ) : {t : HexTree | t.edges = n}.Finite :=
  (fin_le n).subset fun _ h => le_of_eq h

/-- The trees with `n` edges. -/
def T (n : ℕ) : Finset HexTree := (fin_eq n).toFinset

theorem mem_T (n : ℕ) (t : HexTree) : t ∈ T n ↔ t.edges = n := by
  unfold T
  rw [Set.Finite.mem_toFinset]
  exact Iff.rfl

/-- The series of a weight on the trees. -/
def W (w : HexTree → ℚ) : ℚ⟦X⟧ := PowerSeries.mk fun n => ∑ t ∈ T n, w t

/-- The series of a weight on the pairs of trees. -/
def W2 (g : HexTree → HexTree → ℚ) : ℚ⟦X⟧ := PowerSeries.mk fun n =>
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ l ∈ T p.1, ∑ r ∈ T p.2, g l r

theorem coeff_W (n : ℕ) (w : HexTree → ℚ) : coeff n (W w) = ∑ t ∈ T n, w t := coeff_mk _ _

theorem coeff_W2 (n : ℕ) (g : HexTree → HexTree → ℚ) : coeff n (W2 g) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ l ∈ T p.1, ∑ r ∈ T p.2, g l r := coeff_mk _ _

theorem W_congr {f g : HexTree → ℚ} (h : ∀ t, f t = g t) : W f = W g := by
  have e : f = g := funext h
  rw [e]

theorem W2_congr {f g : HexTree → HexTree → ℚ} (h : ∀ l r, f l r = g l r) : W2 f = W2 g := by
  have e : f = g := funext fun l => funext fun r => h l r
  rw [e]

theorem cnat (k n : ℕ) (F : ℚ⟦X⟧) : coeff n ((k : ℚ⟦X⟧) * F) = k * coeff n F := by
  rw [← map_natCast (PowerSeries.C (R := ℚ)) k, coeff_C_mul]

theorem W_add (f g : HexTree → ℚ) : W (fun t => f t + g t) = W f + W g := by
  ext n
  rw [map_add, coeff_W, coeff_W, coeff_W, Finset.sum_add_distrib]

theorem W_smul (c : ℕ) (f : HexTree → ℚ) : W (fun t => (c : ℚ) * f t) = (c : ℚ⟦X⟧) * W f := by
  ext n
  rw [cnat, coeff_W, coeff_W, Finset.mul_sum]

theorem W2_add (f g : HexTree → HexTree → ℚ) :
    W2 (fun l r => f l r + g l r) = W2 f + W2 g := by
  ext n
  rw [map_add, coeff_W2, coeff_W2, coeff_W2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]

theorem W2_smul (c : ℕ) (f : HexTree → HexTree → ℚ) :
    W2 (fun l r => (c : ℚ) * f l r) = (c : ℚ⟦X⟧) * W2 f := by
  ext n
  rw [cnat, coeff_W2, coeff_W2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]

theorem W2_mul (u v : HexTree → ℚ) : W2 (fun l r => u l * v r) = W u * W v := by
  ext n
  rw [coeff_mul, coeff_W2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_W, coeff_W, Finset.sum_mul_sum]

/-- The root has two children. -/
def isTwo : HexTree → Prop
  | HexTree.leaf => False
  | HexTree.one _ _ => False
  | HexTree.two _ _ => True

theorem T_zero : T 0 = {HexTree.leaf} := by
  ext t
  rw [mem_T, Finset.mem_singleton]
  constructor
  · intro ht
    cases t with
    | leaf => rfl
    | one d t =>
      have h : t.edges + 1 = 0 := ht
      omega
    | two l r =>
      have h : l.edges + r.edges + 2 = 0 := ht
      omega
  · intro h
    rw [h]
    rfl

theorem sum_one (n : ℕ) (w : HexTree → ℚ) (A : Finset HexTree)
    (hA : ∀ t, t ∈ A ↔ t.edges = n + 1 ∧ ¬ isTwo t) :
    ∑ t ∈ A, w t = ∑ t ∈ T n, ∑ d : Fin 3, w (HexTree.one d t) := by
  rw [← Finset.sum_product' (T n) Finset.univ (fun t d => w (HexTree.one d t))]
  symm
  refine Finset.sum_bij (fun x _ => HexTree.one x.2 x.1) ?_ ?_ ?_ ?_
  · rintro ⟨t, d⟩ hx
    have h1 := (mem_T n t).1 (Finset.mem_product.1 hx).1
    refine (hA _).2 ⟨?_, fun h => h⟩
    show t.edges + 1 = n + 1
    rw [h1]
  · rintro ⟨t, d⟩ _ ⟨t', d'⟩ _ h
    have h1 : HexTree.one d t = HexTree.one d' t' := h
    injection h1 with h2 h3
    rw [h2, h3]
  · intro t ht
    obtain ⟨h1, h2⟩ := (hA t).1 ht
    cases t with
    | leaf =>
      have h : 0 = n + 1 := h1
      omega
    | one d t =>
      have h : t.edges + 1 = n + 1 := h1
      exact ⟨(t, d), Finset.mem_product.2 ⟨(mem_T n t).2 (by omega), Finset.mem_univ d⟩, rfl⟩
    | two l r => exact absurd trivial h2
  · intro x _
    rfl

theorem sum_two (n : ℕ) (w : HexTree → ℚ) (A : Finset HexTree)
    (hA : ∀ t, t ∈ A ↔ t.edges = n + 2 ∧ isTwo t) :
    ∑ t ∈ A, w t = coeff n (W2 fun l r => w (HexTree.two l r)) := by
  have e : coeff n (W2 fun l r => w (HexTree.two l r)) =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).sigma (fun p => T p.1 ×ˢ T p.2),
        w (HexTree.two x.2.1 x.2.2) := by
    rw [coeff_W2, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun p _ =>
      (Finset.sum_product' (T p.1) (T p.2) (fun l r => w (HexTree.two l r))).symm
  rw [e]
  symm
  refine Finset.sum_bij (fun x _ => HexTree.two x.2.1 x.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨l, r⟩⟩ hx
    rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
      mem_T, mem_T] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    simp only at h1 h2 h3
    refine (hA _).2 ⟨?_, trivial⟩
    show l.edges + r.edges + 2 = n + 2
    omega
  · rintro ⟨⟨i, j⟩, ⟨l, r⟩⟩ hx ⟨⟨i', j'⟩, ⟨l', r'⟩⟩ hy h
    rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
      mem_T, mem_T] at hx hy
    obtain ⟨_, h2, h3⟩ := hx
    obtain ⟨_, k2, k3⟩ := hy
    simp only at h2 h3 k2 k3
    have h1 : HexTree.two l r = HexTree.two l' r' := h
    injection h1 with e1 e2
    subst e1 e2 h2 h3 k2 k3
    rfl
  · intro t ht
    obtain ⟨h1, h2⟩ := (hA t).1 ht
    cases t with
    | leaf => exact h2.elim
    | one d t => exact h2.elim
    | two l r =>
      have h : l.edges + r.edges + 2 = n + 2 := h1
      refine ⟨⟨(l.edges, r.edges), (l, r)⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
        mem_T, mem_T]
      refine ⟨?_, rfl, rfl⟩
      show l.edges + r.edges = n
      omega
  · intro x _
    rfl

/-- Split at the root. -/
theorem W_split (w : HexTree → ℚ) : W w = PowerSeries.C (w HexTree.leaf) +
    X * W (fun t => ∑ d : Fin 3, w (HexTree.one d t)) +
    X ^ 2 * W2 (fun l r => w (HexTree.two l r)) := by
  classical
  ext n
  rw [map_add, map_add, coeff_X_pow_mul']
  cases n with
  | zero =>
    rw [coeff_W, T_zero, Finset.sum_singleton, if_neg (by omega), coeff_zero_X_mul, coeff_C,
      if_pos rfl, add_zero, add_zero]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_C, if_neg (Nat.succ_ne_zero n), zero_add, coeff_W, coeff_W,
      ← Finset.sum_filter_add_sum_filter_not (T (n + 1)) isTwo w]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) (sum_one n w _ ?_) ?_)
    · intro t
      rw [Finset.mem_filter, mem_T]
    cases n with
    | zero =>
      rw [if_neg (by omega)]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [Finset.mem_filter, mem_T] at ht
      obtain ⟨h2, h3⟩ := ht
      cases t with
      | leaf => exact h3.elim
      | one d t => exact h3.elim
      | two l r =>
        have h : l.edges + r.edges + 2 = 0 + 1 := h2
        omega
    | succ n =>
      rw [if_pos (by omega), show n + 1 + 1 - 2 = n by omega]
      refine sum_two n w _ ?_
      intro t
      rw [Finset.mem_filter, mem_T]

theorem W_eq {w u : HexTree → ℚ} {g : HexTree → HexTree → ℚ} {c : ℚ} (h1 : w HexTree.leaf = c)
    (h2 : ∀ t, ∑ d : Fin 3, w (HexTree.one d t) = u t)
    (h3 : ∀ l r, w (HexTree.two l r) = g l r) :
    W w = PowerSeries.C c + X * W u + X ^ 2 * W2 g := by
  rw [W_split, h1, W_congr h2, W2_congr h3]

theorem sum3 {f : Fin 3 → ℚ} {c : ℚ} (h : ∀ d, f d = c) : ∑ d : Fin 3, f d = ((3 : ℕ) : ℚ) * c := by
  rw [Finset.sum_congr rfl (fun d _ => h d), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-! ### The three series -/

/-- The weight one. -/
def J (_ : HexTree) : ℚ := 1
/-- The number of vertices with two children. -/
def b (t : HexTree) : ℚ := (t.binCount : ℚ)
/-- The number of branches. -/
def br (t : HexTree) : ℚ := (t.branches : ℚ)

theorem eqT : W J = 1 + 3 * X * W J + X ^ 2 * W J ^ 2 := by
  have h : W J = PowerSeries.C 1 + X * W (fun t => ((3 : ℕ) : ℚ) * J t) +
      X ^ 2 * W2 (fun l r => J l * J r) := by
    refine W_eq rfl (fun t => sum3 fun d => rfl) (fun l r => ?_)
    show (1 : ℚ) = 1 * 1
    norm_num
  rw [W_smul 3 J, W2_mul J J, map_one] at h
  generalize W J = t at h ⊢
  push_cast at h
  linear_combination h

theorem eqB : W b = 3 * X * W b + X ^ 2 * (2 * W J * W b + W J ^ 2) := by
  have h : W b = PowerSeries.C 0 + X * W (fun t => ((3 : ℕ) : ℚ) * b t) +
      X ^ 2 * W2 (fun l r => (b l * J r + J l * b r) + J l * J r) := by
    refine W_eq Nat.cast_zero (fun t => sum3 fun d => rfl) (fun l r => ?_)
    show ((l.binCount + r.binCount + 1 : ℕ) : ℚ) =
      ((l.binCount : ℚ) * 1 + 1 * (r.binCount : ℚ)) + 1 * 1
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    ring
  rw [W_smul 3 b, W2_add (fun l r => b l * J r + J l * b r) (fun l r => J l * J r),
    W2_add (fun l r => b l * J r) (fun l r => J l * b r), W2_mul b J, W2_mul J b, W2_mul J J,
    map_zero] at h
  generalize W J = t at h ⊢
  generalize W b = s at h ⊢
  push_cast at h
  linear_combination h

theorem eqA : W br = 3 * X * (W J + 2 * W b) + X ^ 2 * (2 * W J ^ 2 + 4 * W J * W b) := by
  have h : W br = PowerSeries.C 0 + X * W (fun t => ((3 : ℕ) : ℚ) * (J t + ((2 : ℕ) : ℚ) * b t)) +
      X ^ 2 * W2 (fun l r => ((2 : ℕ) : ℚ) * ((J l * J r + b l * J r) + J l * b r)) := by
    refine W_eq Nat.cast_zero (fun t => sum3 fun d => ?_) (fun l r => ?_)
    · show ((1 + 2 * t.binCount : ℕ) : ℚ) = 1 + ((2 : ℕ) : ℚ) * (t.binCount : ℚ)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    · show ((2 + 2 * l.binCount + 2 * r.binCount : ℕ) : ℚ) =
        ((2 : ℕ) : ℚ) * ((1 * 1 + (l.binCount : ℚ) * 1) + 1 * (r.binCount : ℚ))
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      ring
  rw [W_smul 3 (fun t => J t + ((2 : ℕ) : ℚ) * b t), W_add J (fun t => ((2 : ℕ) : ℚ) * b t),
    W_smul 2 b, W2_smul 2 (fun l r => (J l * J r + b l * J r) + J l * b r),
    W2_add (fun l r => J l * J r + b l * J r) (fun l r => J l * b r),
    W2_add (fun l r => J l * J r) (fun l r => b l * J r), W2_mul b J, W2_mul J b, W2_mul J J,
    map_zero] at h
  generalize W J = t at h ⊢
  generalize W b = s at h ⊢
  generalize W br = a at h ⊢
  push_cast at h
  linear_combination h

theorem a_eq (n : ℕ) : (a n : ℚ) = coeff n (W br) := by
  have h : a n = ∑ t ∈ T n, t.branches := finsum_mem_eq_finite_toFinset_sum _ (fin_eq n)
  rw [h, Nat.cast_sum, coeff_W]
  exact Finset.sum_congr rfl fun t _ => rfl

theorem mk_a : PowerSeries.mk (fun n => (a n : ℚ)) = W br := by
  ext n
  rw [coeff_mk, a_eq]

/-! ### The square root -/

/-- The square root of `1 - 6X + 5X²`. -/
def R : ℚ⟦X⟧ := 1 - 3 * X - 2 * X ^ 2 * W J

theorem R_sq : R ^ 2 = 1 - 6 * X + 5 * X ^ 2 := by
  unfold R
  linear_combination (-4 * X ^ 2) * eqT

theorem R_cc : constantCoeff R = 1 := by
  simp [R]

theorem ne0 {F : ℚ⟦X⟧} (h : constantCoeff F ≠ 0) : F ≠ 0 := by
  intro h0
  rw [h0, map_zero] at h
  exact h rfl

theorem sq_unique {P Q : ℚ⟦X⟧} (h : P ^ 2 = Q ^ 2) (hP : constantCoeff P = 1)
    (hQ : constantCoeff Q = 1) : P = Q := by
  have e : (P - Q) * (P + Q) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h | h
  · exact sub_eq_zero.1 h
  · refine absurd h (ne0 ?_)
    rw [map_add, hP, hQ]
    norm_num

theorem gfA : 2 * X ^ 2 * R * W br =
    (1 - 3 * X) * (2 - 9 * X + 5 * X ^ 2 - (2 - 3 * X) * R) := by
  have h1 := eqT
  have h2 := eqB
  have h3 := eqA
  unfold R
  generalize W J = t at *
  generalize W b = s at *
  generalize W br = a at *
  linear_combination (2 * X ^ 2 * (1 - 3 * X - 2 * X ^ 2 * t)) * h3
    + (2 * X ^ 2 * (6 * X + 4 * X ^ 2 * t)) * h2 + (4 * X ^ 2 * (3 * X - 1)) * h1

/-! ### The operator X d/dX -/

/-- `X d/dX`. -/
def th (F : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun n => (n : ℚ) * coeff n F

theorem coeff_th (n : ℕ) (F : ℚ⟦X⟧) : coeff n (th F) = n * coeff n F := coeff_mk _ _

theorem th_add (F H : ℚ⟦X⟧) : th (F + H) = th F + th H := by
  ext n
  rw [map_add, coeff_th, coeff_th, coeff_th, map_add, mul_add]

theorem th_sub (F H : ℚ⟦X⟧) : th (F - H) = th F - th H := by
  ext n
  rw [map_sub, coeff_th, coeff_th, coeff_th, map_sub, mul_sub]

theorem th_neg (F : ℚ⟦X⟧) : th (-F) = -th F := by
  ext n
  rw [map_neg, coeff_th, coeff_th, map_neg, mul_neg]

theorem th_mul (F H : ℚ⟦X⟧) : th (F * H) = th F * H + F * th H := by
  ext n
  rw [map_add, coeff_th, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_th, coeff_th, ← hp, Nat.cast_add]
  ring

theorem th_X : th X = X := by
  ext n
  rw [coeff_th, coeff_X]
  by_cases h : n = 1
  · subst h
    simp
  · simp [h]

theorem th_nat (c : ℕ) : th (c : ℚ⟦X⟧) = 0 := by
  ext n
  rw [coeff_th, ← map_natCast (PowerSeries.C (R := ℚ)) c, coeff_C, map_zero]
  by_cases h : n = 0
  · subst h
    simp
  · simp [h]

/-! ### The differential equation -/

theorem ode {K : Type} [CommRing K] (x A A1 A2 Q q1 q2 : K)
    (e0 : (10*x^4 - 12*x^3 + 2*x^2) * A = (-15*x^3 + 32*x^2 - 15*x + 2) * Q - (45*x^4 - 99*x^3 + 73*x^2 - 21*x + 2))
    (e1 : (40*x^4 - 36*x^3 + 4*x^2) * A + (10*x^4 - 12*x^3 + 2*x^2) * A1 = (-45*x^3 + 64*x^2 - 15*x) * Q + (-15*x^3 + 32*x^2 - 15*x + 2) * q1 - (180*x^4 - 297*x^3 + 146*x^2 - 21*x))
    (e2 : (160*x^4 - 108*x^3 + 8*x^2) * A + (80*x^4 - 72*x^3 + 8*x^2) * A1 + (10*x^4 - 12*x^3 + 2*x^2) * A2 = (-135*x^3 + 128*x^2 - 15*x) * Q + (-90*x^3 + 128*x^2 - 30*x) * q1 + (-15*x^3 + 32*x^2 - 15*x + 2) * q2 - (720*x^4 - 891*x^3 + 292*x^2 - 21*x))
    (g0 : 2 * (5*x^2 - 6*x + 1) * q1 = (10*x^2 - 6*x) * Q)
    (g1 : 2 * (10*x^2 - 6*x) * q1 + 2 * (5*x^2 - 6*x + 1) * q2 = (20*x^2 - 6*x) * Q + (10*x^2 - 6*x) * q1) :
    (4 * x ^ 2 * (1 - 6 * x + 5 * x ^ 2) ^ 3) *
      (((5008 * A + 1548 * A1 + -478 * A2) + x ^ 1 * (-28455 * A + -11697 * A1 + 4620 * A2) + x ^ 2 * (24587 * A + 25068 * A1 + -12902 * A2) + x ^ 3 * (0 * A + -7275 * A1 + 8760 * A2)) - (18234 * x ^ 1 + -38484 * x ^ 2)) = 0 := by
  linear_combination (2 * (2*(x - 1)^3*(5*x - 1)^3*(876*x - 239))) * e2 + (2 * (-(x - 1)^2*(5*x - 1)^2*(77355*x^3 - 107260*x^2 + 35913*x - 3460))) * e1 + (2 * (x*(x - 1)*(5*x - 1)*(846300*x^4 - 1909455*x^3 + 1412505*x^2 - 370469*x + 31311))) * e0 + (-2*(x - 1)^2*(3*x - 1)*(5*x - 1)^2*(876*x - 239)*(5*x^2 - 9*x + 2)) * g1 + ((x - 1)*(5*x - 1)*(503325*x^6 - 2196810*x^5 + 3198866*x^4 - 2121384*x^3 + 700953*x^2 - 112254*x + 6920)) * g0

theorem ode_ps {A Q : ℚ⟦X⟧} (hQ : Q ^ 2 = 1 - 6 * X + 5 * X ^ 2)
    (hA : 2 * X ^ 2 * Q * A = (1 - 3 * X) * (2 - 9 * X + 5 * X ^ 2 - (2 - 3 * X) * Q)) :
    (((5008 : ℤ) : ℚ⟦X⟧) * A + ((1548 : ℤ) : ℚ⟦X⟧) * th A + ((-478 : ℤ) : ℚ⟦X⟧) * th (th A)) + X ^ 1 * (((-28455 : ℤ) : ℚ⟦X⟧) * A + ((-11697 : ℤ) : ℚ⟦X⟧) * th A + ((4620 : ℤ) : ℚ⟦X⟧) * th (th A)) + X ^ 2 * (((24587 : ℤ) : ℚ⟦X⟧) * A + ((25068 : ℤ) : ℚ⟦X⟧) * th A + ((-12902 : ℤ) : ℚ⟦X⟧) * th (th A)) + X ^ 3 * (((0 : ℤ) : ℚ⟦X⟧) * A + ((-7275 : ℤ) : ℚ⟦X⟧) * th A + ((8760 : ℤ) : ℚ⟦X⟧) * th (th A)) =
      ((18234 : ℤ) : ℚ⟦X⟧) * X ^ 1 + ((-38484 : ℤ) : ℚ⟦X⟧) * X ^ 2 := by
  have hQ' : Q * Q = ((1 : ℕ) : ℚ⟦X⟧) - ((6 : ℕ) : ℚ⟦X⟧) * X + ((5 : ℕ) : ℚ⟦X⟧) * (X * X) := by
    push_cast
    linear_combination hQ
  have e0 : (10*X^4 - 12*X^3 + 2*X^2) * A = (-15*X^3 + 32*X^2 - 15*X + 2) * Q - (45*X^4 - 99*X^3 + 73*X^2 - 21*X + 2) := by
    linear_combination Q * hA - (2 * X ^ 2 * A + (1 - 3 * X) * (2 - 3 * X)) * hQ
  have e0' : ((2 : ℕ) : ℚ⟦X⟧) * (X * X) * (((1 : ℕ) : ℚ⟦X⟧) - ((6 : ℕ) : ℚ⟦X⟧) * X + ((5 : ℕ) : ℚ⟦X⟧) * (X * X)) * A =
      (((1 : ℕ) : ℚ⟦X⟧) - ((3 : ℕ) : ℚ⟦X⟧) * X) * (((2 : ℕ) : ℚ⟦X⟧) - ((9 : ℕ) : ℚ⟦X⟧) * X + ((5 : ℕ) : ℚ⟦X⟧) * (X * X)) * Q -
      (((1 : ℕ) : ℚ⟦X⟧) - ((3 : ℕ) : ℚ⟦X⟧) * X) * (((2 : ℕ) : ℚ⟦X⟧) - ((3 : ℕ) : ℚ⟦X⟧) * X) * (((1 : ℕ) : ℚ⟦X⟧) - ((6 : ℕ) : ℚ⟦X⟧) * X + ((5 : ℕ) : ℚ⟦X⟧) * (X * X)) := by
    push_cast
    linear_combination e0
  have r1 := congrArg th e0'
  simp only [th_add, th_sub, th_neg, th_mul, th_X, th_nat, zero_mul, zero_add, mul_zero, add_zero, sub_zero, zero_sub] at r1
  have e1 : (40*X^4 - 36*X^3 + 4*X^2) * A + (10*X^4 - 12*X^3 + 2*X^2) * th A = (-45*X^3 + 64*X^2 - 15*X) * Q + (-15*X^3 + 32*X^2 - 15*X + 2) * th Q - (180*X^4 - 297*X^3 + 146*X^2 - 21*X) := by
    push_cast at r1
    linear_combination r1
  have r2 := congrArg th r1
  simp only [th_add, th_sub, th_neg, th_mul, th_X, th_nat, zero_mul, zero_add, mul_zero, add_zero, sub_zero, zero_sub] at r2
  have e2 : (160*X^4 - 108*X^3 + 8*X^2) * A + (80*X^4 - 72*X^3 + 8*X^2) * th A + (10*X^4 - 12*X^3 + 2*X^2) * th (th A) = (-135*X^3 + 128*X^2 - 15*X) * Q + (-90*X^3 + 128*X^2 - 30*X) * th Q + (-15*X^3 + 32*X^2 - 15*X + 2) * th (th Q) - (720*X^4 - 891*X^3 + 292*X^2 - 21*X) := by
    push_cast at r2
    linear_combination r2
  have s1 := congrArg th hQ'
  simp only [th_add, th_sub, th_neg, th_mul, th_X, th_nat, zero_mul, zero_add, mul_zero, add_zero, sub_zero, zero_sub] at s1
  have g0 : 2 * (5*X^2 - 6*X + 1) * th Q = (10*X^2 - 6*X) * Q := by
    push_cast at s1
    linear_combination Q * s1 - 2 * th Q * hQ
  have s2 := congrArg th s1
  simp only [th_add, th_sub, th_neg, th_mul, th_X, th_nat, zero_mul, zero_add, mul_zero,
    add_zero, sub_zero, zero_sub] at s2
  have g1 : 2 * (10*X^2 - 6*X) * th Q + 2 * (5*X^2 - 6*X + 1) * th (th Q) = (20*X^2 - 6*X) * Q + (10*X^2 - 6*X) * th Q := by
    push_cast at s1 s2
    linear_combination Q * s2 - th Q * s1 - 2 * th (th Q) * hQ
  have h := ode X A (th A) (th (th A)) Q (th Q) (th (th Q)) e0 e1 e2 g0 g1
  have hne : (4 * X ^ 2 * (1 - 6 * X + 5 * X ^ 2) ^ 3 : ℚ⟦X⟧) ≠ 0 := by
    have h4 : (4 : ℚ⟦X⟧) ≠ 0 := by
      intro h6
      have k : constantCoeff (4 : ℚ⟦X⟧) = constantCoeff (0 : ℚ⟦X⟧) := congrArg _ h6
      have k4 : constantCoeff (4 : ℚ⟦X⟧) = 4 := map_ofNat _ 4
      rw [k4, map_zero] at k
      norm_num at k
    have hX : (X : ℚ⟦X⟧) ≠ 0 := PowerSeries.X_ne_zero
    have hD : (1 - 6 * X + 5 * X ^ 2 : ℚ⟦X⟧) ≠ 0 := ne0 (by simp)
    exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hX)) (pow_ne_zero 3 hD)
  have h5 := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hne)
  push_cast
  linear_combination h5

/-! ### Coefficients -/

theorem cint (k : ℤ) (n : ℕ) (F : ℚ⟦X⟧) : coeff n ((k : ℚ⟦X⟧) * F) = k * coeff n F := by
  rw [← map_intCast (PowerSeries.C (R := ℚ)) k, coeff_C_mul]

theorem cx (n j : ℕ) (h : j ≤ n) (F : ℚ⟦X⟧) : coeff n (X ^ j * F) = coeff (n - j) F := by
  rw [coeff_X_pow_mul', if_pos h]

theorem cz (n j : ℕ) (h : j < n) : coeff n (X ^ j : ℚ⟦X⟧) = 0 := by
  rw [coeff_X_pow, if_neg (by omega)]

theorem recur {A Q : ℚ⟦X⟧} (hQ : Q ^ 2 = 1 - 6 * X + 5 * X ^ 2)
    (hA : 2 * X ^ 2 * Q * A = (1 - 3 * X) * (2 - 9 * X + 5 * X ^ 2 - (2 - 3 * X) * Q))
    (n : ℕ) (hn : 3 ≤ n) :
    (-2 * ((n : ℚ) + 2) * (239 * n - 1252)) * coeff n A
      + 21 * (220 * (n : ℚ) ^ 2 - 997 * n - 578) * coeff (n - 1) A
      + (-12902 * (n : ℚ) ^ 2 + 76676 * n - 77157) * coeff (n - 2) A
      + 15 * ((n : ℚ) - 3) * (584 * n - 2237) * coeff (n - 3) A = 0 := by
  have h := congrArg (fun F : ℚ⟦X⟧ => coeff n F) (ode_ps hQ hA)
  simp only [map_add, cx n 1 (by omega), cx n 2 (by omega), cx n 3 (by omega), cint,
    cz n 1 (by omega), cz n 2 (by omega), coeff_th] at h
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega)] at h
  push_cast at h
  linear_combination h

end

end RR3A126180

theorem OMA.solution : type_of% @OMA.S_oeis_a126180_c3.main := by
  refine ⟨⟨RR3A126180.R, ⟨RR3A126180.R_sq, RR3A126180.R_cc⟩, ?_⟩, ?_, ?_⟩
  · rintro Q ⟨h1, h2⟩
    exact RR3A126180.sq_unique (h1.trans RR3A126180.R_sq.symm) h2 RR3A126180.R_cc
  · intro Q h1 h2
    have e := RR3A126180.sq_unique (h1.trans RR3A126180.R_sq.symm) h2 RR3A126180.R_cc
    rw [e, RR3A126180.mk_a]
    exact RR3A126180.gfA
  · intro n hn
    simp only [RR3A126180.a_eq]
    exact RR3A126180.recur RR3A126180.R_sq RR3A126180.gfA n hn
