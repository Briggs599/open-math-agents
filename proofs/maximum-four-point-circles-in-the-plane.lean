import OMAStatements.S_maximum_four_point_circles_in_the_plane
import Mathlib

/-! Lower bound `53 ≤ a 13`: an explicit set of 13 points in the plane with 53 four-point circles.

Each point is `(A + B √3, (C + E √3) u)` with integers `A, B, C, E` and `u = √(156 + 208 √3)`.
Four points are concyclic exactly when a `4 × 4` determinant vanishes; for these points the
determinant equals `u` times an element of `ℤ[√3]`, which is computed on integer pairs by kernel
evaluation. An element `x + y √3` of `ℤ[√3]` with `x ^ 2 ≠ 3 y ^ 2` is nonzero. -/

namespace OMA.P_maximum_four_point_circles_in_the_plane

open OMA.S_maximum_four_point_circles_in_the_plane EuclideanGeometry

/-! ### Integer pairs as elements of `ℤ[√3]` -/

/-- Product in `ℤ[√3]`. -/
def zm (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 + 3 * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)

/-- Sum in `ℤ[√3]`. -/
def za (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)

/-- Difference in `ℤ[√3]`. -/
def zs (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)

/-- `u ^ 2 = 156 + 208 √3`. -/
def U2 : ℤ × ℤ := (156, 208)

/-- Squared norm `X ^ 2 + Y ^ 2 u ^ 2` of the point `(X, Y u)`. -/
def zw (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ := za (zm p.1 p.1) (zm U2 (zm p.2 p.2))

/-- Orientation determinant of three points, divided by `u`. -/
def ztri (p q r : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ :=
  za (zs (zm p.1 (zs q.2 r.2)) (zm q.1 (zs p.2 r.2))) (zm r.1 (zs p.2 q.2))

/-- The concyclicity determinant of four points, divided by `u`. -/
def zD4 (a b c d : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ :=
  zs (za (zs (zm (zw a) (ztri b c d)) (zm (zw b) (ztri a c d))) (zm (zw c) (ztri a b d)))
    (zm (zw d) (ztri a b c))

/-- `true` when `x.1 ^ 2 = 3 * x.2 ^ 2`, the only way `x.1 + x.2 √3` can vanish. -/
def bad (x : ℤ × ℤ) : Bool := x.1 * x.1 == 3 * (x.2 * x.2)

/-- The 13 points `((A, B), (C, E))`. -/
def pd (i : Fin 13) : (ℤ × ℤ) × (ℤ × ℤ) :=
  match i.val with
  | 0 => ((390, 208), (25, -16))
  | 1 => ((572, 0), (0, 0))
  | 2 => ((442, 26), (23, -9))
  | 3 => ((0, 286), (44, -11))
  | 4 => ((0, 572), (88, -22))
  | 5 => ((1144, 286), (44, -11))
  | 6 => ((1144, 0), (0, 0))
  | 7 => ((-572, -286), (44, -11))
  | 8 => ((0, 0), (0, 0))
  | 9 => ((858, 286), (-11, -33))
  | 10 => ((1144, -286), (-44, 11))
  | 11 => ((208, 156), (20, -18))
  | 12 => ((468, -78), (10, -9))
  | _ => ((0, 0), (0, 0))

/-- The 53 circles, each listed as four point indices. -/
def CL : List (Fin 13 × Fin 13 × Fin 13 × Fin 13) := [(0, 1, 4, 6), (0, 1, 8, 9), (0, 1, 10, 12), (0, 2, 3, 6), (0, 2, 4, 5), (0, 2, 7, 9), (0, 2, 8, 10), (0, 2, 11, 12), (0, 3, 7, 10), (0, 3, 8, 11), (0, 4, 7, 11), (0, 4, 8, 12), (0, 5, 7, 12), (0, 5, 9, 10), (0, 6, 7, 8), (0, 6, 9, 11), (1, 2, 3, 5), (1, 2, 7, 10), (1, 2, 8, 11), (1, 3, 7, 11), (1, 3, 8, 12), (1, 4, 7, 12), (1, 4, 9, 10), (1, 5, 7, 8), (1, 5, 9, 11), (1, 6, 9, 12), (1, 6, 10, 11), (2, 3, 7, 12), (2, 3, 9, 10), (2, 4, 7, 8), (2, 4, 9, 11), (2, 5, 9, 12), (2, 5, 10, 11), (2, 6, 8, 9), (2, 6, 10, 12), (3, 4, 5, 6), (3, 4, 9, 12), (3, 4, 10, 11), (3, 5, 8, 9), (3, 5, 10, 12), (3, 6, 7, 9), (3, 6, 8, 10), (3, 6, 11, 12), (4, 5, 7, 9), (4, 5, 8, 10), (4, 5, 11, 12), (4, 6, 7, 10), (4, 6, 8, 11), (5, 6, 7, 11), (5, 6, 8, 12), (7, 8, 9, 10), (7, 9, 11, 12), (8, 10, 11, 12)]

/-- The first three points of a listed circle are not collinear. -/
def triOK : Fin 13 × Fin 13 × Fin 13 × Fin 13 → Bool
  | (a, b, e, _) => !(bad (ztri (pd a) (pd b) (pd e)))

/-- The fourth point of a listed circle lies on the circle through the first three. -/
def onOK : Fin 13 × Fin 13 × Fin 13 × Fin 13 → Bool
  | (a, b, e, d) => zD4 (pd d) (pd a) (pd b) (pd e) == (0, 0)

/-- No other point lies on the circle through the first three points. -/
def offOK : Fin 13 × Fin 13 × Fin 13 × Fin 13 → Bool
  | (a, b, e, d) => (List.finRange 13).all fun j =>
      (j == a) || ((j == b) || ((j == e) || ((j == d) ||
        !(bad (zD4 (pd j) (pd a) (pd b) (pd e))))))

/-- The point with index `i` differs from every other point. -/
def distOK (i : Fin 13) : Bool :=
  (List.finRange 13).all fun j =>
    (i == j) || !(bad (zs (pd i).1 (pd j).1) && bad (zs (pd i).2 (pd j).2))

theorem triOK_all : ∀ c ∈ CL, triOK c = true := by
  intro c hc
  simp only [CL, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem onOK_all : ∀ c ∈ CL, onOK c = true := by
  intro c hc
  simp only [CL, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem offOK_all : ∀ c ∈ CL, offOK c = true := by
  intro c hc
  simp only [CL, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem distOK_all : ∀ i : Fin 13, distOK i = true := by
  intro i
  fin_cases i
  all_goals decide +kernel

theorem chk_tri' (a b e d : Fin 13) (h : (a, b, e, d) ∈ CL) :
    bad (ztri (pd a) (pd b) (pd e)) = false := by
  have h1 := triOK_all (a, b, e, d) h
  simp only [triOK] at h1
  simpa using h1

theorem chk_on' (a b e d : Fin 13) (h : (a, b, e, d) ∈ CL) :
    zD4 (pd d) (pd a) (pd b) (pd e) = (0, 0) := by
  have h1 := onOK_all (a, b, e, d) h
  simp only [onOK] at h1
  simpa using h1

theorem chk_off' (a b e d : Fin 13) (h : (a, b, e, d) ∈ CL) (j : Fin 13) (h1 : j ≠ a) (h2 : j ≠ b)
    (h3 : j ≠ e) (h4 : j ≠ d) : bad (zD4 (pd j) (pd a) (pd b) (pd e)) = false := by
  have h0 : ((List.finRange 13).all fun j =>
      (j == a) || ((j == b) || ((j == e) || ((j == d) ||
        !(bad (zD4 (pd j) (pd a) (pd b) (pd e))))))) = true := offOK_all _ h
  have h5 := List.all_eq_true.1 h0 j (List.mem_finRange j)
  simpa [h1, h2, h3, h4] using h5

/-- The four indices of a listed circle as a finset. -/
def toF : Fin 13 × Fin 13 × Fin 13 × Fin 13 → Finset (Fin 13)
  | (a, b, c, d) => {a, b, c, d}

theorem chk_card4 : ∀ c ∈ CL, (toF c).card = 4 := by
  intro c hc
  simp only [CL, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- The circles as a finset of index sets. -/
def CF : Finset (Finset (Fin 13)) := (CL.map toF).toFinset

theorem CF_card : CF.card = 53 := by decide +kernel

/-! ### Real numbers -/

/-- `√3`. -/
noncomputable def s : ℝ := Real.sqrt 3

/-- `u = √(156 + 208 √3)`. -/
noncomputable def u : ℝ := Real.sqrt (156 + 208 * s)

theorem s_nonneg : 0 ≤ s := by
  show 0 ≤ Real.sqrt 3
  exact Real.sqrt_nonneg _

theorem hs : s ^ 2 = 3 := by
  show Real.sqrt 3 ^ 2 = 3
  exact Real.sq_sqrt (by norm_num)

theorem hu : u ^ 2 = 156 + 208 * s := by
  show Real.sqrt (156 + 208 * s) ^ 2 = 156 + 208 * s
  exact Real.sq_sqrt (by have := s_nonneg; linarith)

theorem u_pos : 0 < u := by
  show 0 < Real.sqrt (156 + 208 * s)
  exact Real.sqrt_pos.2 (by have := s_nonneg; linarith)

/-- The real number `x.1 + x.2 √3`. -/
noncomputable def φ (x : ℤ × ℤ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * s

theorem φ_zm (x y : ℤ × ℤ) : φ (zm x y) = φ x * φ y := by
  simp only [φ, zm]
  push_cast
  linear_combination (-((x.2 : ℝ) * (y.2 : ℝ))) * hs

theorem φ_za (x y : ℤ × ℤ) : φ (za x y) = φ x + φ y := by
  first
    | (simp only [φ, za]; push_cast; ring)
    | (simp [φ, za]; ring)
    | simp [φ, za]

theorem φ_zs (x y : ℤ × ℤ) : φ (zs x y) = φ x - φ y := by
  first
    | (simp only [φ, zs]; push_cast; ring)
    | (simp [φ, zs]; ring)
    | simp [φ, zs]

theorem φ_U2 : φ U2 = u ^ 2 := by
  rw [hu]
  first
    | (simp only [φ, U2]; push_cast; ring)
    | (simp [φ, U2]; done)
    | (norm_num [φ, U2])

theorem bad_of_φ (x : ℤ × ℤ) (h : φ x = 0) : bad x = true := by
  have h1 : (x.1 : ℝ) = -((x.2 : ℝ) * s) := by
    simp only [φ] at h
    linarith
  have h2 : ((x.1 * x.1 : ℤ) : ℝ) = ((3 * (x.2 * x.2) : ℤ) : ℝ) := by
    push_cast
    rw [h1]
    linear_combination ((x.2 : ℝ) ^ 2) * hs
  have h3 : x.1 * x.1 = 3 * (x.2 * x.2) := by exact_mod_cast h2
  simp [bad, h3]

theorem φ_ne (x : ℤ × ℤ) (h : bad x = false) : φ x ≠ 0 := by
  intro h0
  have := bad_of_φ x h0
  rw [h] at this
  exact Bool.false_ne_true this

/-! ### Points -/

/-- The point with index `i`. -/
noncomputable def pt (i : Fin 13) : Plane := !₂[φ (pd i).1, φ (pd i).2 * u]

theorem pt0 (i : Fin 13) : pt i 0 = φ (pd i).1 := by simp [pt]

theorem pt1 (i : Fin 13) : pt i 1 = φ (pd i).2 * u := by simp [pt]

theorem pt_inj : Function.Injective pt := by
  intro i j hij
  by_contra hne
  have h0 : pt i 0 = pt j 0 := by rw [hij]
  have h1 : pt i 1 = pt j 1 := by rw [hij]
  rw [pt0, pt0] at h0
  rw [pt1, pt1] at h1
  have e0 : φ (zs (pd i).1 (pd j).1) = 0 := by rw [φ_zs, h0, sub_self]
  have e1 : φ (zs (pd i).2 (pd j).2) = 0 := by
    rw [φ_zs]
    have hu0 : u ≠ 0 := ne_of_gt u_pos
    have : (φ (pd i).2 - φ (pd j).2) * u = 0 := by rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hu0
  have h5 := List.all_eq_true.1 (distOK_all i) j (List.mem_finRange j)
  simp [hne, bad_of_φ _ e0, bad_of_φ _ e1] at h5

/-! ### Determinants -/

/-- Orientation determinant. -/
def tri (p0 p1 q0 q1 r0 r1 : ℝ) : ℝ := p0 * (q1 - r1) - q0 * (p1 - r1) + r0 * (p1 - q1)

/-- Squared norm. -/
def wr (p0 p1 : ℝ) : ℝ := p0 ^ 2 + p1 ^ 2

/-- The concyclicity determinant of four points. -/
def D4 (a0 a1 b0 b1 c0 c1 d0 d1 : ℝ) : ℝ :=
  wr a0 a1 * tri b0 b1 c0 c1 d0 d1 - wr b0 b1 * tri a0 a1 c0 c1 d0 d1 +
    wr c0 c1 * tri a0 a1 b0 b1 d0 d1 - wr d0 d1 * tri a0 a1 b0 b1 c0 c1

/-- Orientation determinant of three points of the plane. -/
noncomputable def TP (a b c : Plane) : ℝ := tri (a 0) (a 1) (b 0) (b 1) (c 0) (c 1)

/-- Concyclicity determinant of four points of the plane. -/
noncomputable def DP (a b c d : Plane) : ℝ :=
  D4 (a 0) (a 1) (b 0) (b 1) (c 0) (c 1) (d 0) (d 1)

theorem TP_pt (i j k : Fin 13) : TP (pt i) (pt j) (pt k) = u * φ (ztri (pd i) (pd j) (pd k)) := by
  simp only [TP, tri, pt0, pt1, ztri, φ_za, φ_zs, φ_zm]
  ring

theorem DP_pt (i j k l : Fin 13) :
    DP (pt i) (pt j) (pt k) (pt l) = u * φ (zD4 (pd i) (pd j) (pd k) (pd l)) := by
  simp only [DP, D4, wr, tri, pt0, pt1, zD4, zw, ztri, φ_za, φ_zs, φ_zm, φ_U2]
  ring

theorem dist_sq' (p q : Plane) : dist q p ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Four points on a circle have vanishing concyclicity determinant. -/
theorem DP_zero {a b c d : Plane} {z : Plane} {r : ℝ} (ha : dist a z = r) (hb : dist b z = r)
    (hc : dist c z = r) (hd : dist d z = r) : DP a b c d = 0 := by
  have ea : (a 0 - z 0) ^ 2 + (a 1 - z 1) ^ 2 = r ^ 2 := by rw [← dist_sq' z a, ha]
  have eb : (b 0 - z 0) ^ 2 + (b 1 - z 1) ^ 2 = r ^ 2 := by rw [← dist_sq' z b, hb]
  have ec : (c 0 - z 0) ^ 2 + (c 1 - z 1) ^ 2 = r ^ 2 := by rw [← dist_sq' z c, hc]
  have ed : (d 0 - z 0) ^ 2 + (d 1 - z 1) ^ 2 = r ^ 2 := by rw [← dist_sq' z d, hd]
  unfold DP D4 wr tri
  linear_combination (b 0 * (c 1 - d 1) - c 0 * (b 1 - d 1) + d 0 * (b 1 - c 1)) * ea -
    (a 0 * (c 1 - d 1) - c 0 * (a 1 - d 1) + d 0 * (a 1 - c 1)) * eb +
    (a 0 * (b 1 - d 1) - b 0 * (a 1 - d 1) + d 0 * (a 1 - b 1)) * ec -
    (a 0 * (b 1 - c 1) - b 0 * (a 1 - c 1) + c 0 * (a 1 - b 1)) * ed

/-- First numerator of the circumcentre. -/
noncomputable def cN0 (a b c : Plane) : ℝ :=
  (wr (b 0) (b 1) - wr (a 0) (a 1)) * (c 1 - a 1) - (wr (c 0) (c 1) - wr (a 0) (a 1)) * (b 1 - a 1)

/-- Second numerator of the circumcentre. -/
noncomputable def cN1 (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (wr (c 0) (c 1) - wr (a 0) (a 1)) - (c 0 - a 0) * (wr (b 0) (b 1) - wr (a 0) (a 1))

/-- The circumcentre of three points with nonzero orientation determinant. -/
noncomputable def ctr (a b c : Plane) : Plane :=
  !₂[cN0 a b c / (2 * TP a b c), cN1 a b c / (2 * TP a b c)]

theorem ctr_key (a b c q : Plane) (hT : TP a b c ≠ 0) :
    TP a b c * (dist q (ctr a b c) ^ 2 - dist a (ctr a b c) ^ 2) = DP q a b c := by
  have e0 : ctr a b c 0 = cN0 a b c / (2 * TP a b c) := by simp [ctr]
  have e1 : ctr a b c 1 = cN1 a b c / (2 * TP a b c) := by simp [ctr]
  have h2T : (2 : ℝ) * TP a b c ≠ 0 := mul_ne_zero two_ne_zero hT
  have h0 : 2 * TP a b c * ctr a b c 0 = cN0 a b c := by
    rw [e0]
    first
      | exact mul_div_cancel₀ (cN0 a b c) h2T
      | (field_simp; done)
      | (field_simp; ring)
  have h1 : 2 * TP a b c * ctr a b c 1 = cN1 a b c := by
    rw [e1]
    first
      | exact mul_div_cancel₀ (cN1 a b c) h2T
      | (field_simp; done)
      | (field_simp; ring)
  rw [dist_sq', dist_sq']
  simp only [DP, D4, TP, cN0, cN1, wr, tri] at *
  linear_combination (-(q 0 - a 0)) * h0 + (-(q 1 - a 1)) * h1

theorem cosph_of (a b c d : Plane) (hT : TP a b c ≠ 0) (hD : DP d a b c = 0) :
    ∀ q, q = a ∨ q = b ∨ q = c ∨ q = d → dist q (ctr a b c) = dist a (ctr a b c) := by
  have key : ∀ q, DP q a b c = 0 → dist q (ctr a b c) = dist a (ctr a b c) := by
    intro q hq
    have h := ctr_key a b c q hT
    rw [hq] at h
    have h2 : dist q (ctr a b c) ^ 2 = dist a (ctr a b c) ^ 2 := by
      rcases mul_eq_zero.1 h with h3 | h3
      · exact absurd h3 hT
      · linarith
    have hA : 0 ≤ dist q (ctr a b c) := dist_nonneg
    have hB : 0 ≤ dist a (ctr a b c) := dist_nonneg
    first
      | exact (pow_left_inj₀ hA hB two_ne_zero).1 h2
      | exact (sq_eq_sq₀ hA hB).1 h2
      | nlinarith [sq_nonneg (dist q (ctr a b c) - dist a (ctr a b c)),
          sq_nonneg (dist q (ctr a b c) + dist a (ctr a b c)), mul_nonneg hA hB]
  rintro q (rfl | rfl | rfl | rfl)
  · rfl
  · exact key _ (by unfold DP D4 tri wr; ring)
  · exact key _ (by unfold DP D4 tri wr; ring)
  · exact key _ hD

/-! ### The configuration -/

/-- The 13-point set. -/
noncomputable def Pt : Finset Plane := Finset.univ.image pt

theorem Pt_card : Pt.card = 13 := by
  rw [Pt, Finset.card_image_of_injective _ pt_inj]
  simp

theorem mem_circle (c : Fin 13 × Fin 13 × Fin 13 × Fin 13) (hc : c ∈ CL) :
    (toF c).image pt ∈ fourPointCircles Pt := by
  classical
  obtain ⟨a, b, e, d⟩ := c
  have hT : TP (pt a) (pt b) (pt e) ≠ 0 := by
    rw [TP_pt]
    exact mul_ne_zero (ne_of_gt u_pos) (φ_ne _ (chk_tri' a b e d hc))
  have hD : DP (pt d) (pt a) (pt b) (pt e) = 0 := by
    rw [DP_pt, chk_on' a b e d hc]
    simp [φ]
  unfold fourPointCircles
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact Finset.image_subset_image (Finset.subset_univ _)
  · rw [Finset.card_image_of_injective _ pt_inj]
    exact chk_card4 _ hc
  · show ∃ center radius, ∀ p ∈ (((toF (a, b, e, d)).image pt : Finset Plane) : Set Plane),
      dist p center = radius
    refine ⟨ctr (pt a) (pt b) (pt e), dist (pt a) (ctr (pt a) (pt b) (pt e)), ?_⟩
    intro p hp
    rw [Finset.mem_coe, Finset.mem_image] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    apply cosph_of _ _ _ _ hT hD
    simp only [toF, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · intro p hp hpS hcos
    rw [Pt, Finset.mem_image] at hp
    obtain ⟨j, -, rfl⟩ := hp
    have hmem : ∀ k ∈ toF (a, b, e, d), pt k ∈ (insert (pt j) ((toF (a, b, e, d)).image pt) : Finset Plane) :=
      fun k hk => Finset.mem_insert_of_mem (Finset.mem_image_of_mem pt hk)
    have hne : ∀ k ∈ toF (a, b, e, d), j ≠ k := by
      intro k hk hjk
      subst hjk
      exact hpS (Finset.mem_image_of_mem pt hk)
    have ha : a ∈ toF (a, b, e, d) := by simp [toF]
    have hb : b ∈ toF (a, b, e, d) := by simp [toF]
    have he : e ∈ toF (a, b, e, d) := by simp [toF]
    have hd : d ∈ toF (a, b, e, d) := by simp [toF]
    obtain ⟨z, r, hz⟩ : ∃ center radius, ∀ p ∈
        ((insert (pt j) ((toF (a, b, e, d)).image pt) : Finset Plane) : Set Plane),
        dist p center = radius := hcos
    have h0 : DP (pt j) (pt a) (pt b) (pt e) = 0 :=
      DP_zero (hz _ (Finset.mem_coe.2 (Finset.mem_insert_self _ _)))
        (hz _ (Finset.mem_coe.2 (hmem a ha))) (hz _ (Finset.mem_coe.2 (hmem b hb)))
        (hz _ (Finset.mem_coe.2 (hmem e he)))
    rw [DP_pt] at h0
    have hoff := chk_off' a b e d hc j (hne a ha) (hne b hb) (hne e he) (hne d hd)
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (ne_of_gt u_pos)
    · exact φ_ne _ hoff h

theorem inj_image : Set.InjOn (fun F : Finset (Fin 13) => F.image pt) (CF : Set (Finset (Fin 13))) := by
  intro F _ G _ hFG0
  have hFG : F.image pt = G.image pt := hFG0
  ext j
  constructor
  · intro hj
    have : pt j ∈ G.image pt := by
      rw [← hFG]
      exact Finset.mem_image_of_mem pt hj
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 this
    rw [← pt_inj hkj]
    exact hk
  · intro hj
    have : pt j ∈ F.image pt := by
      rw [hFG]
      exact Finset.mem_image_of_mem pt hj
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 this
    rw [← pt_inj hkj]
    exact hk

theorem card53 : 53 ≤ (fourPointCircles Pt).card := by
  have hsub : CF.image (fun F : Finset (Fin 13) => F.image pt) ⊆ fourPointCircles Pt := by
    intro S hS
    rw [Finset.mem_image] at hS
    obtain ⟨F, hF, rfl⟩ := hS
    rw [CF, List.mem_toFinset, List.mem_map] at hF
    obtain ⟨c, hc, rfl⟩ := hF
    exact mem_circle c hc
  calc 53 = CF.card := CF_card.symm
    _ = (CF.image (fun F : Finset (Fin 13) => F.image pt)).card :=
      (Finset.card_image_of_injOn inj_image).symm
    _ ≤ (fourPointCircles Pt).card := Finset.card_le_card hsub

end OMA.P_maximum_four_point_circles_in_the_plane

open OMA.S_maximum_four_point_circles_in_the_plane in
theorem OMA.solution : type_of% @OMA.S_maximum_four_point_circles_in_the_plane.main := by
  classical
  show 53 ≤ a 13
  unfold a
  have hbdd : BddAbove {k : ℕ | ∃ P : Finset Plane, P.card = 13 ∧ (fourPointCircles P).card = k} := by
    refine ⟨Nat.choose 13 4, fun k hk => ?_⟩
    obtain ⟨P, hP, rfl⟩ := hk
    calc (fourPointCircles P).card ≤ (P.powersetCard 4).card := by
          unfold fourPointCircles
          exact Finset.card_filter_le _ _
      _ = Nat.choose 13 4 := by rw [Finset.card_powersetCard, hP]
  exact le_trans OMA.P_maximum_four_point_circles_in_the_plane.card53
    (le_csSup hbdd (by
      show ∃ P : Finset Plane, P.card = 13 ∧ (fourPointCircles P).card = _
      exact ⟨OMA.P_maximum_four_point_circles_in_the_plane.Pt,
        OMA.P_maximum_four_point_circles_in_the_plane.Pt_card, rfl⟩))
