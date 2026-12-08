import OMAStatements.S_mo_359838
import Mathlib

namespace OMA.mo_359838_proof
open OMA.S_mo_359838

lemma inner2 (u v : Space 2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma norm2 (v : Space 2) : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

lemma unit2 (v : Space 2) (h : ‖v‖ = 1) : v 0 ^ 2 + v 1 ^ 2 = 1 := by
  have h2 := real_inner_self_eq_norm_sq v
  rw [h, inner2] at h2; nlinarith

lemma sqrt_le_of (x y : ℝ) (hy : 0 ≤ y) (h : x ≤ y ^ 2) : Real.sqrt x ≤ y := by
  rw [show y = Real.sqrt (y ^ 2) from (Real.sqrt_sq hy).symm]; exact Real.sqrt_le_sqrt h

lemma arccos_neg_eq (g : ℝ) : Real.arccos (-g) = Real.pi / 2 + Real.arcsin g := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg]; ring

lemma self_le_arcsin (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1) : x ≤ Real.arcsin x := by
  have hp : 0 < Real.arcsin x := Real.arcsin_pos.2 h0
  have := Real.sin_lt hp
  rw [Real.sin_arcsin (by linarith) h1] at this; linarith

lemma arcsin_le_two_mul (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1 / 2) : Real.arcsin x ≤ 2 * x := by
  have hpi := Real.pi_gt_three
  rw [Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
  have := Real.sin_gt_sub_cube (x := 2 * x) (by linarith)
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have : x ≤ 2 * x - (2 * x) ^ 3 / 6 := by nlinarith [mul_nonneg h0.le (by linarith : (0:ℝ) ≤ 3 / 4 - x ^ 2)]
  linarith

lemma arcsin_half_le : Real.arcsin (1 / 2) ≤ 3 / 5 := by
  have hpi := Real.pi_gt_three
  rw [Real.arcsin_le_iff_le_sin ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩]
  have := Real.sin_gt_sub_cube (x := 3 / 5) (by norm_num)
  linarith

/-- the angle lemma for the pyramid -/
lemma arcsin_small (d g : ℝ) (hd : 1 ≤ d) (hg : g ≤ 1 / (16 * d ^ 2)) :
    Real.arcsin g < Real.arcsin (1 / d) / 3 := by
  have hdpos : 0 < d := by linarith
  have h1d : 0 < 1 / d := by positivity
  have h1d' : 1 / d ≤ 1 := by rw [div_le_one hdpos]; exact hd
  have ha := self_le_arcsin (1 / d) h1d h1d'
  rcases le_or_gt g 0 with h | h
  · have := Real.arcsin_nonpos.2 h; linarith
  · have hg2 : g ≤ 1 / 2 := by
      calc g ≤ 1 / (16 * d ^ 2) := hg
        _ ≤ 1 / 16 := by gcongr; nlinarith
        _ ≤ 1 / 2 := by norm_num
    have := arcsin_le_two_mul g h hg2
    have key : 2 * g < 1 / d / 3 := by
      have : 2 * g ≤ 2 / (16 * d ^ 2) := by
        calc 2 * g ≤ 2 * (1 / (16 * d ^ 2)) := by linarith
          _ = 2 / (16 * d ^ 2) := by ring
      have : 2 / (16 * d ^ 2) < 1 / d / 3 := by
        rw [div_lt_iff₀ (by positivity)]; field_simp; nlinarith
      linarith
    linarith

lemma adj_small (g : ℝ) (h : Real.arccos (-g) < (Real.pi + Real.arccos (-(1 / (2 : ℝ)))) / 3) :
    g < 1 / 5 := by
  by_contra hc; push_neg at hc
  rw [arccos_neg_eq, arccos_neg_eq] at h
  have h1 : Real.arcsin (1 / 5) ≤ Real.arcsin g := Real.arcsin_le_arcsin hc
  have h2 := self_le_arcsin (1 / 5) (by norm_num) (by norm_num)
  have h3 := arcsin_half_le
  linarith

/-- Delsarte-type bound: five unit vectors in the plane cannot have pairwise inner products
below `1/5`. -/
lemma delsarte (a b : Fin 5 → ℝ) (hu : ∀ i, a i ^ 2 + b i ^ 2 = 1)
    (hg : ∀ i j, i ≠ j → a i * a j + b i * b j < 1 / 5) : False := by
  set g : Fin 5 → Fin 5 → ℝ := fun i j => a i * a j + b i * b j with hgdef
  set h : Fin 5 → Fin 5 → ℝ := fun i j => b i * a j - a i * b j with hhdef
  have hgh : ∀ i j, g i j ^ 2 + h i j ^ 2 = 1 := by
    intro i j
    have e : g i j ^ 2 + h i j ^ 2 = (a i ^ 2 + b i ^ 2) * (a j ^ 2 + b j ^ 2) := by
      simp only [hgdef, hhdef]; ring
    rw [e, hu i, hu j]; ring
  let p : ℝ → ℝ := fun x => (x - 1 / 5) * (x + 4 / 5) ^ 2
  have hdiag : ∀ i, g i i = 1 := fun i => by simp only [hgdef]; nlinarith [hu i]
  have hle : ∀ i j, p (g i j) ≤ if i = j then 324 / 125 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij; rw [hdiag]; norm_num [p]
    · have := hg i j hij
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hrepr : ∀ i j, p (g i j) = 143 / 250 + 107 / 100 * g i j
      + 7 / 10 * (g i j ^ 2 - h i j ^ 2) + 1 / 4 * (g i j ^ 3 - 3 * g i j * h i j ^ 2) := by
    intro i j
    simp only [p]
    linear_combination (7 / 10 + 3 / 4 * g i j) * hgh i j
  have hsum : ∑ i, ∑ j, p (g i j) ≤ ∑ i : Fin 5, ∑ j : Fin 5, (if i = j then (324 / 125 : ℝ) else 0) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
  have hrhs : ∑ i : Fin 5, ∑ j : Fin 5, (if i = j then (324 / 125 : ℝ) else 0) = 5 * (324 / 125) := by
    simp [Finset.sum_ite_eq]
  have hid : ∑ i, ∑ j, p (g i j) = 25 * (143 / 250)
      + 107 / 100 * ((∑ i, a i) ^ 2 + (∑ i, b i) ^ 2)
      + 7 / 10 * ((∑ i, (a i ^ 2 - b i ^ 2)) ^ 2 + (∑ i, 2 * a i * b i) ^ 2)
      + 1 / 4 * ((∑ i, (a i ^ 3 - 3 * a i * b i ^ 2)) ^ 2
          + (∑ i, (3 * a i ^ 2 * b i - b i ^ 3)) ^ 2) := by
    simp only [hrepr]
    simp only [Fin.sum_univ_five, hgdef, hhdef]
    ring
  rw [hid, hrhs] at hsum
  nlinarith [sq_nonneg (∑ i, a i), sq_nonneg (∑ i, b i), sq_nonneg (∑ i, (a i ^ 2 - b i ^ 2)),
    sq_nonneg (∑ i, 2 * a i * b i), sq_nonneg (∑ i, (a i ^ 3 - 3 * a i * b i ^ 2)),
    sq_nonneg (∑ i, (3 * a i ^ 2 * b i - b i ^ 3))]

/-- three lines through a point with mutually strict witnesses cannot exist in the plane -/
lemma no_three_coords (c0 d0 e0 f0 c1 d1 e1 f1 c2 d2 e2 f2 : ℝ)
    (u0 : c0 ^ 2 + d0 ^ 2 = 1) (u1 : c1 ^ 2 + d1 ^ 2 = 1) (u2 : c2 ^ 2 + d2 ^ 2 = 1)
    (o0 : c0 * e0 + d0 * f0 = 0) (o1 : c1 * e1 + d1 * f1 = 0) (o2 : c2 * e2 + d2 * f2 = 0)
    (s01 : c1 * e0 + d1 * f0 < 0) (s02 : c2 * e0 + d2 * f0 < 0)
    (s10 : c0 * e1 + d0 * f1 < 0) (s12 : c2 * e1 + d2 * f1 < 0)
    (s20 : c0 * e2 + d0 * f2 < 0) (s21 : c1 * e2 + d1 * f2 < 0) : False := by
  have r01 : c1 * e0 + d1 * f0 = (f0 * c0 - e0 * d0) * (c0 * d1 - d0 * c1) := by
    linear_combination (c0 * c1 + d0 * d1) * o0 - (c1 * e0 + d1 * f0) * u0
  have r02 : c2 * e0 + d2 * f0 = (f0 * c0 - e0 * d0) * (c0 * d2 - d0 * c2) := by
    linear_combination (c0 * c2 + d0 * d2) * o0 - (c2 * e0 + d2 * f0) * u0
  have r10 : c0 * e1 + d0 * f1 = -((f1 * c1 - e1 * d1) * (c0 * d1 - d0 * c1)) := by
    linear_combination (c1 * c0 + d1 * d0) * o1 - (c0 * e1 + d0 * f1) * u1
  have r12 : c2 * e1 + d2 * f1 = (f1 * c1 - e1 * d1) * (c1 * d2 - d1 * c2) := by
    linear_combination (c1 * c2 + d1 * d2) * o1 - (c2 * e1 + d2 * f1) * u1
  have r20 : c0 * e2 + d0 * f2 = -((f2 * c2 - e2 * d2) * (c0 * d2 - d0 * c2)) := by
    linear_combination (c2 * c0 + d2 * d0) * o2 - (c0 * e2 + d0 * f2) * u2
  have r21 : c1 * e2 + d1 * f2 = -((f2 * c2 - e2 * d2) * (c1 * d2 - d1 * c2)) := by
    linear_combination (c2 * c1 + d2 * d1) * o2 - (c1 * e2 + d1 * f2) * u2
  rw [r01] at s01; rw [r02] at s02; rw [r10] at s10; rw [r12] at s12
  rw [r20] at s20; rw [r21] at s21
  generalize f0 * c0 - e0 * d0 = l0 at s01 s02
  generalize f1 * c1 - e1 * d1 = l1 at s10 s12
  generalize f2 * c2 - e2 * d2 = l2 at s20 s21
  generalize c0 * d1 - d0 * c1 = D01 at s01 s10
  generalize c0 * d2 - d0 * c2 = D02 at s02 s20
  generalize c1 * d2 - d1 * c2 = D12 at s12 s21
  have p01 : l0 * l1 < 0 := by
    have hm := mul_neg_of_neg_of_pos s01 (by linarith : 0 < l1 * D01)
    have e : (l0 * D01) * (l1 * D01) = (l0 * l1) * D01 ^ 2 := by ring
    by_contra hc; push_neg at hc
    have := mul_nonneg hc (sq_nonneg D01); linarith
  have p02 : l0 * l2 < 0 := by
    have hm := mul_neg_of_neg_of_pos s02 (by linarith : 0 < l2 * D02)
    have e : (l0 * D02) * (l2 * D02) = (l0 * l2) * D02 ^ 2 := by ring
    by_contra hc; push_neg at hc
    have := mul_nonneg hc (sq_nonneg D02); linarith
  have p12 : l1 * l2 < 0 := by
    have hm := mul_neg_of_neg_of_pos s12 (by linarith : 0 < l2 * D12)
    have e : (l1 * D12) * (l2 * D12) = (l1 * l2) * D12 ^ 2 := by ring
    by_contra hc; push_neg at hc
    have := mul_nonneg hc (sq_nonneg D12); linarith
  have h3 : 0 < (l0 * l1) * (l0 * l2) := mul_pos_of_neg_of_neg p01 p02
  have h4 := mul_neg_of_pos_of_neg h3 p12
  have e : (l0 * l1) * (l0 * l2) * (l1 * l2) = (l0 * l1 * l2) ^ 2 := by ring
  have := sq_nonneg (l0 * l1 * l2)
  linarith

/-- polytopes whose facets are all at distance 1 from the origin -/
def mkPoly (d m : ℕ) (N : Fin m → Space d) (hunit : ∀ i, ‖N i‖ = 1)
    (hbdd : Bornology.IsBounded {x : Space d | ∀ i, inner ℝ (N i) x ≤ 1})
    (hlt : ∀ i j, i ≠ j → inner ℝ (N i) (N j) < 1) : Polytope d where
  m := m
  normal := N
  offset := fun _ => 1
  unit_normal := hunit
  bounded := hbdd
  has_interior := ⟨0, fun i => by simp⟩
  irredundant := fun i => ⟨N i, by rw [real_inner_self_eq_norm_sq, hunit]; norm_num,
    fun j hj => hlt j i hj⟩

lemma normal_inj {d : ℕ} (P : Polytope d) {i j : Fin P.m} (h : P.normal i = P.normal j) : i = j := by
  by_contra hij
  obtain ⟨x, hx1, hx2⟩ := P.irredundant i
  obtain ⟨y, hy1, hy2⟩ := P.irredundant j
  have a := hx2 j (Ne.symm hij)
  have b := hy2 i hij
  rw [h] at hx1; rw [h] at b
  linarith

lemma poly1_card (Q : Polytope 1) : Q.m ≤ 2 := by
  have hval : ∀ i, Q.normal i 0 = 1 ∨ Q.normal i 0 = -1 := by
    intro i
    have h := Q.unit_normal i
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h
    have h2 : Q.normal i 0 ^ 2 = 1 := by
      have := Real.sq_sqrt (sq_nonneg (Q.normal i 0)); rw [h] at this; linarith
    have : (Q.normal i 0 - 1) * (Q.normal i 0 + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have hinj : Function.Injective (fun i => Q.normal i 0) := by
    intro i j hij
    apply normal_inj Q
    ext k; fin_cases k; exact hij
  have := Finset.card_le_card_of_injOn (fun i => Q.normal i 0) (s := Finset.univ)
    (t := ({1, -1} : Finset ℝ)) (fun i _ => by
      rcases hval i with h | h <;> simp [h]) (fun i _ j _ h => hinj h)
  simp at this
  have h2 : ({1, -1} : Finset ℝ).card ≤ 2 := Finset.card_le_two
  omega

lemma prism_card {d : ℕ} (P : Polytope d) (h : P.IsPrism) : ∃ Q : Polytope (d - 1), P.m = Q.m + 2 := by
  obtain ⟨Q, e, -⟩ := h
  refine ⟨Q, ?_⟩
  have := Fintype.card_congr e
  simpa using this

/-! The pentagon -/

noncomputable def pentN : Fin 5 → Space 2 :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![7 / 25, 24 / 25], WithLp.toLp 2 ![-4 / 5, 3 / 5],
    WithLp.toLp 2 ![-4 / 5, -3 / 5], WithLp.toLp 2 ![7 / 25, -24 / 25]]

lemma pent_inner (i j : Fin 5) (h : i ≠ j) : inner ℝ (pentN i) (pentN j) < 1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp [pentN, inner2] at h ⊢ <;> norm_num

lemma pent_unit (i : Fin 5) : ‖pentN i‖ = 1 := by
  rw [norm2]
  have : pentN i 0 ^ 2 + pentN i 1 ^ 2 = 1 := by
    fin_cases i <;> simp [pentN] <;> norm_num
  rw [this, Real.sqrt_one]

lemma pent_bdd : Bornology.IsBounded {x : Space 2 | ∀ i, inner ℝ (pentN i) x ≤ 1} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨3, fun x hx => ?_⟩
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
  simp [pentN, inner2] at h0 h1 h2 h3 h4
  rw [Metric.mem_closedBall, dist_zero_right, norm2]
  apply sqrt_le_of _ _ (by norm_num)
  have a1 : x 0 ≤ 2 := by linarith
  have a2 : -2 ≤ x 0 := by linarith
  have a3 : x 1 ≤ 2 := by linarith
  have a4 : -2 ≤ x 1 := by linarith
  nlinarith

noncomputable def pentagon : Polytope 2 :=
  mkPoly 2 5 pentN pent_unit pent_bdd (fun i j h => by linarith [pent_inner i j h])

lemma part1_two : ∃ P : Polytope 2, ¬ P.IsSimplex ∧ ¬ P.IsPrism ∧
    ∀ i j, P.Adjacent i j → P.dihedralAngle i j < Real.arccos (-(1 / ((2 : ℕ) : ℝ))) := by
  refine ⟨pentagon, ?_, ?_, ?_⟩
  · simp [Polytope.IsSimplex, pentagon, mkPoly]
  · intro hP
    obtain ⟨Q, hQ⟩ := prism_card pentagon hP
    have := poly1_card Q
    simp [pentagon, mkPoly] at hQ
    omega
  · intro i j hij
    have hi := pent_inner i j hij.1
    simp only [Polytope.dihedralAngle, pentagon, mkPoly] at hi ⊢
    apply Real.arccos_lt_arccos (by norm_num) (by push_cast; linarith)
    have := abs_real_inner_le_norm (pentN i) (pentN j)
    have u1 := pent_unit i
    have u2 := pent_unit j
    rw [u1, u2, one_mul] at this
    have := (abs_le.1 this).1
    push_cast; linarith


/-! Planar polygons -/

lemma lin_diff (c x y : Space 2) :
    c 0 * (x 0 - y 0) + c 1 * (x 1 - y 1) = inner ℝ c x - inner ℝ c y := by
  rw [inner2, inner2]; ring

lemma carrier_iff {d : ℕ} (P : Polytope d) (x : Space d) :
    x ∈ P.carrier ↔ ∀ k, inner ℝ (P.normal k) x ≤ P.offset k := Iff.rfl

lemma no_three (P : Polytope 2) {i j k : Fin P.m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : Space 2) (hi : inner ℝ (P.normal i) p = P.offset i)
    (hj : inner ℝ (P.normal j) p = P.offset j) (hk : inner ℝ (P.normal k) p = P.offset k) :
    False := by
  obtain ⟨yi, hyi, syi⟩ := P.irredundant i
  obtain ⟨yj, hyj, syj⟩ := P.irredundant j
  obtain ⟨yk, hyk, syk⟩ := P.irredundant k
  have ui := unit2 _ (P.unit_normal i)
  have uj := unit2 _ (P.unit_normal j)
  have uk := unit2 _ (P.unit_normal k)
  have a1 := syi j (Ne.symm hij)
  have a2 := syi k (Ne.symm hik)
  have a3 := syj i hij
  have a4 := syj k (Ne.symm hjk)
  have a5 := syk i hik
  have a6 := syk j hjk
  apply no_three_coords (P.normal i 0) (P.normal i 1) (yi 0 - p 0) (yi 1 - p 1)
    (P.normal j 0) (P.normal j 1) (yj 0 - p 0) (yj 1 - p 1)
    (P.normal k 0) (P.normal k 1) (yk 0 - p 0) (yk 1 - p 1) ui uj uk
  all_goals (rw [lin_diff]; linarith)

lemma adj_symm {d : ℕ} (P : Polytope d) {i j : Fin P.m} (h : P.Adjacent i j) : P.Adjacent j i := by
  obtain ⟨hij, x, h1, h2, h3⟩ := h
  exact ⟨Ne.symm hij, x, h2, h1, fun k hk1 hk2 => h3 k hk2 hk1⟩

lemma meet_adj (P : Polytope 2) {i j : Fin P.m} (hij : i ≠ j) (x : Space 2) (hx : x ∈ P.carrier)
    (hi : inner ℝ (P.normal i) x = P.offset i) (hj : inner ℝ (P.normal j) x = P.offset j) :
    P.Adjacent i j := by
  rw [carrier_iff] at hx
  exact ⟨hij, x, hi, hj, fun k hki hkj => lt_of_le_of_ne (hx k) (fun hk =>
    no_three P hij (Ne.symm hki) (Ne.symm hkj) x hi hj hk)⟩

lemma witness_pt {d : ℕ} (P : Polytope d) (i : Fin P.m) : ∃ x ∈ P.carrier, x ∈ P.facet i := by
  obtain ⟨x, hxi, hxs⟩ := P.irredundant i
  have hx : x ∈ P.carrier := by
    rw [carrier_iff]; intro k
    by_cases hk : k = i
    · subst hk; exact hxi.le
    · exact (hxs k hk).le
  exact ⟨x, hx, hx, hxi⟩

lemma adj_pt {d : ℕ} (P : Polytope d) {i j : Fin P.m} (h : P.Adjacent i j) :
    ∃ x ∈ P.carrier, x ∈ P.facet i ∧ x ∈ P.facet j := by
  obtain ⟨hij, x, h1, h2, h3⟩ := h
  have hx : x ∈ P.carrier := by
    rw [carrier_iff]; intro k
    by_cases hki : k = i
    · subst hki; exact h1.le
    by_cases hkj : k = j
    · subst hkj; exact h2.le
    exact (h3 k hki hkj).le
  exact ⟨x, hx, ⟨hx, h1⟩, ⟨hx, h2⟩⟩

lemma affine3 (s1 s2 s3 A1 B1 A2 B2 A3 B3 : ℝ)
    (h12 : A1 + B1 * s2 < A1 + B1 * s1) (h13 : A1 + B1 * s3 < A1 + B1 * s1)
    (h21 : A2 + B2 * s1 < A2 + B2 * s2) (h23 : A2 + B2 * s3 < A2 + B2 * s2)
    (h31 : A3 + B3 * s1 < A3 + B3 * s3) (h32 : A3 + B3 * s2 < A3 + B3 * s3) : False := by
  have key : ∀ (B x y : ℝ), B * x < 0 → B * y < 0 → 0 < x * y := by
    intro B x y hx hy
    have hm := mul_pos_of_neg_of_neg hx hy
    have e : (B * x) * (B * y) = B ^ 2 * (x * y) := by ring
    by_contra hc; push_neg at hc
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg B) hc
    linarith
  have q1 := key B1 (s2 - s1) (s3 - s1) (by linarith) (by linarith)
  have q2 := key B2 (s1 - s2) (s3 - s2) (by linarith) (by linarith)
  have q3 := key B3 (s1 - s3) (s2 - s3) (by linarith) (by linarith)
  have h := mul_pos (mul_pos q1 q2) q3
  have e : (s2 - s1) * (s3 - s1) * ((s1 - s2) * (s3 - s2)) * ((s1 - s3) * (s2 - s3))
      = -((s2 - s1) * (s3 - s1) * (s3 - s2)) ^ 2 := by ring
  have := sq_nonneg ((s2 - s1) * (s3 - s1) * (s3 - s2))
  linarith

lemma on_line (n c p : Space 2) (b : ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 = 1) (hp : inner ℝ n p = b) :
    inner ℝ c p = inner ℝ c n * b + (c 1 * n 0 - c 0 * n 1) * (n 0 * p 1 - n 1 * p 0) := by
  rw [inner2] at hp ⊢; rw [inner2]
  linear_combination (-(c 0 * p 0 + c 1 * p 1)) * hn + (c 0 * n 0 + c 1 * n 1) * hp

lemma le_two_nbrs (P : Polytope 2) {i j k l : Fin P.m} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hj : P.Adjacent i j) (hk : P.Adjacent i k) (hl : P.Adjacent i l) : False := by
  obtain ⟨hij, pj, pji, pjj, pjs⟩ := hj
  obtain ⟨hik, pk, pki, pkk, pks⟩ := hk
  obtain ⟨hil, pl, pli, pll, pls⟩ := hl
  have hn := unit2 _ (P.unit_normal i)
  have e : ∀ (c : Fin P.m) (p : Space 2), inner ℝ (P.normal i) p = P.offset i →
      inner ℝ (P.normal c) p = inner ℝ (P.normal c) (P.normal i) * P.offset i +
        (P.normal c 1 * P.normal i 0 - P.normal c 0 * P.normal i 1) *
          (P.normal i 0 * p 1 - P.normal i 1 * p 0) :=
    fun c p hp => on_line _ _ p _ hn hp
  apply affine3 (P.normal i 0 * pj 1 - P.normal i 1 * pj 0) (P.normal i 0 * pk 1 - P.normal i 1 * pk 0)
    (P.normal i 0 * pl 1 - P.normal i 1 * pl 0)
    (inner ℝ (P.normal j) (P.normal i) * P.offset i)
    (P.normal j 1 * P.normal i 0 - P.normal j 0 * P.normal i 1)
    (inner ℝ (P.normal k) (P.normal i) * P.offset i)
    (P.normal k 1 * P.normal i 0 - P.normal k 0 * P.normal i 1)
    (inner ℝ (P.normal l) (P.normal i) * P.offset i)
    (P.normal l 1 * P.normal i 0 - P.normal l 0 * P.normal i 1)
  · rw [← e j pk pki, ← e j pj pji]; linarith [pks j (Ne.symm hij) hjk]
  · rw [← e j pl pli, ← e j pj pji]; linarith [pls j (Ne.symm hij) hjl]
  · rw [← e k pj pji, ← e k pk pki]; linarith [pjs k (Ne.symm hik) (Ne.symm hjk)]
  · rw [← e k pl pli, ← e k pk pki]; linarith [pls k (Ne.symm hik) hkl]
  · rw [← e l pj pji, ← e l pl pli]; linarith [pjs l (Ne.symm hil) (Ne.symm hjl)]
  · rw [← e l pk pki, ← e l pl pli]; linarith [pks l (Ne.symm hil) (Ne.symm hkl)]

lemma unbdd {d : ℕ} (P : Polytope d) (x v : Space d) (hx : x ∈ P.carrier) (hv : v ≠ 0)
    (h : ∀ j, inner ℝ (P.normal j) v ≤ 0) : False := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 P.bounded
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hR0 : 0 ≤ R := by
    have := hR hx; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith [norm_nonneg x]
  set s := (R + ‖x‖ + 1) / ‖v‖ with hs
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  rw [carrier_iff] at hx
  have hmem : x + s • v ∈ P.carrier := by
    rw [carrier_iff]; intro j
    rw [inner_add_right, inner_smul_right]
    have := hx j
    have := mul_nonpos_of_nonneg_of_nonpos hs0 (h j)
    linarith
  have h1 := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  have h2 : ‖s • v‖ ≤ ‖x + s • v‖ + ‖x‖ := by
    calc ‖s • v‖ = ‖(x + s • v) - x‖ := by simp
      _ ≤ ‖x + s • v‖ + ‖x‖ := norm_sub_le _ _
  have h3 : ‖s • v‖ = R + ‖x‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs0, hs, div_mul_cancel₀ _ hvpos.ne']
  linarith

lemma ray_nbr (P : Polytope 2) (i : Fin P.m) (v : Space 2) (hv0 : v ≠ 0)
    (hv : inner ℝ (P.normal i) v = 0) : ∃ j, 0 < inner ℝ (P.normal j) v ∧ P.Adjacent i j := by
  classical
  obtain ⟨x, hxc, hxf⟩ := witness_pt P i
  have hxi : inner ℝ (P.normal i) x = P.offset i := hxf.2
  have hx' : ∀ k, inner ℝ (P.normal k) x ≤ P.offset k := hxc
  set S := Finset.univ.filter (fun j => 0 < inner ℝ (P.normal j) v) with hS
  have hne : S.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    apply unbdd P x v hxc hv0
    intro j; by_contra hj; push_neg at hj
    have : j ∈ S := by simp [hS, hj]
    rw [hc] at this; simp at this
  obtain ⟨j, hjS, hjmin⟩ := S.exists_min_image
    (fun j => (P.offset j - inner ℝ (P.normal j) x) / inner ℝ (P.normal j) v) hne
  have hjpos : 0 < inner ℝ (P.normal j) v := by simpa [hS] using hjS
  have hr0 : 0 ≤ (P.offset j - inner ℝ (P.normal j) x) / inner ℝ (P.normal j) v :=
    div_nonneg (by linarith [hx' j]) hjpos.le
  have hji : j ≠ i := by rintro rfl; rw [hv] at hjpos; exact lt_irrefl _ hjpos
  refine ⟨j, hjpos, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (P.offset j - inner ℝ (P.normal j) x) / inner ℝ (P.normal j) v :=
    ⟨_, rfl⟩
  rw [← hr] at hr0
  have hp : ∀ k, inner ℝ (P.normal k) (x + r • v) =
      inner ℝ (P.normal k) x + r * inner ℝ (P.normal k) v := by
    intro k; rw [inner_add_right, inner_smul_right]
  apply meet_adj P (Ne.symm hji) (x + r • v)
  · rw [carrier_iff]; intro k
    rw [hp]
    by_cases hk : k ∈ S
    · have hkpos : 0 < inner ℝ (P.normal k) v := by simpa [hS] using hk
      have hle : r ≤ (P.offset k - inner ℝ (P.normal k) x) / inner ℝ (P.normal k) v := by
        rw [hr]; exact hjmin k hk
      have e : (P.offset k - inner ℝ (P.normal k) x) / inner ℝ (P.normal k) v *
          inner ℝ (P.normal k) v = P.offset k - inner ℝ (P.normal k) x :=
        div_mul_cancel₀ _ hkpos.ne'
      have := mul_le_mul_of_nonneg_right hle hkpos.le
      linarith
    · have : inner ℝ (P.normal k) v ≤ 0 := by
        by_contra h; push_neg at h; exact hk (by simp [hS, h])
      have := mul_nonpos_of_nonneg_of_nonpos hr0 this
      linarith [hx' k]
  · rw [hp, hv, mul_zero, add_zero]; exact hxi
  · rw [hp, hr, div_mul_cancel₀ _ hjpos.ne']; ring

lemma two_nbrs (P : Polytope 2) (i : Fin P.m) :
    ∃ j k, j ≠ k ∧ P.Adjacent i j ∧ P.Adjacent i k := by
  have hn := unit2 _ (P.unit_normal i)
  set t : Space 2 := WithLp.toLp 2 ![-(P.normal i 1), P.normal i 0] with ht
  have t0 : t 0 = -(P.normal i 1) := by simp [ht]
  have t1 : t 1 = P.normal i 0 := by simp [ht]
  have ht0 : t ≠ 0 := by
    intro h
    have a0 : t 0 = 0 := by rw [h]; simp
    have a1 : t 1 = 0 := by rw [h]; simp
    rw [t0] at a0; rw [t1] at a1
    nlinarith
  have hti : inner ℝ (P.normal i) t = 0 := by rw [inner2, t0, t1]; ring
  obtain ⟨j, hj, hadj⟩ := ray_nbr P i t ht0 hti
  obtain ⟨k, hk, hadk⟩ := ray_nbr P i (-t) (neg_ne_zero.2 ht0)
    (by rw [inner_neg_right, hti, neg_zero])
  refine ⟨j, k, ?_, hadj, hadk⟩
  rintro rfl
  rw [inner_neg_right] at hk; linarith

/-! the segment, and quadrilaterals are prisms -/

noncomputable def segN : Fin 2 → Space 1 := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]

lemma inner1 (u v : Space 1) : inner ℝ u v = u 0 * v 0 := by
  simp [PiLp.inner_apply] <;> ring

lemma seg_unit (i : Fin 2) : ‖segN i‖ = 1 := by
  fin_cases i <;> simp [segN, EuclideanSpace.norm_eq]

lemma seg_bdd : Bornology.IsBounded {x : Space 1 | ∀ i, inner ℝ (segN i) x ≤ 1} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun x hx => ?_⟩
  have h0 := hx 0; have h1 := hx 1
  simp [segN, inner1] at h0 h1
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le]
  constructor <;> linarith

lemma seg_lt (i j : Fin 2) (h : i ≠ j) : inner ℝ (segN i) (segN j) < 1 := by
  fin_cases i <;> fin_cases j <;> simp [segN, inner1] at h ⊢

noncomputable def segQ : Polytope 1 := mkPoly 1 2 segN seg_unit seg_bdd seg_lt

lemma seg_iff (Pr : Fin 2 → Prop) :
    (∃ y ∈ segQ.carrier, ∀ j : Fin 2, Pr j → y ∈ segQ.facet j) ↔ ¬ (Pr 0 ∧ Pr 1) := by
  constructor
  · rintro ⟨y, -, hy⟩ ⟨p0, p1⟩
    have a := (hy 0 p0).2
    have b := (hy 1 p1).2
    simp [segQ, mkPoly, segN, inner1] at a b
    linarith
  · intro hn
    have hc : ∀ r : ℝ, r ≤ 1 → -r ≤ 1 → (WithLp.toLp 2 ![r] : Space 1) ∈ segQ.carrier := by
      intro r h1 h2
      rw [carrier_iff]; intro k
      fin_cases k <;> simp [segQ, mkPoly, segN, inner1] <;> linarith
    by_cases p0 : Pr 0
    · refine ⟨WithLp.toLp 2 ![1], hc 1 (by norm_num) (by norm_num), fun j hj => ?_⟩
      fin_cases j
      · refine ⟨hc 1 (by norm_num) (by norm_num), ?_⟩
        show inner ℝ (segN 0) (WithLp.toLp 2 ![1]) = 1
        rw [inner1]; simp [segN]
      · exact absurd ⟨p0, hj⟩ hn
    · refine ⟨WithLp.toLp 2 ![-1], hc (-1) (by norm_num) (by norm_num), fun j hj => ?_⟩
      fin_cases j
      · exact absurd hj p0
      · refine ⟨hc (-1) (by norm_num) (by norm_num), ?_⟩
        show inner ℝ (segN 1) (WithLp.toLp 2 ![-1]) = 1
        rw [inner1]; simp [segN]

lemma meet_facets (P : Polytope 2) {i j : Fin P.m} (hij : i ≠ j) (x : Space 2)
    (hi : x ∈ P.facet i) (hj : x ∈ P.facet j) : P.Adjacent i j :=
  meet_adj P hij x hi.1 hi.2 hj.2

lemma prism4 (P : Polytope 2) (hm : P.m = 4) : P.IsPrism := by
  classical
  obtain ⟨f⟩ : Nonempty (Fin P.m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, b, hab, ha, hb⟩ := two_nbrs P f
  have hfa : f ≠ a := ha.1
  have hfb : f ≠ b := hb.1
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ({f, a, b} : Finset (Fin P.m)) := by
    by_contra hcon; push_neg at hcon
    have hsub : (Finset.univ : Finset (Fin P.m)) ⊆ {f, a, b} := fun x _ => hcon x
    have h1 := Finset.card_le_card hsub
    have h2 : ({f, a, b} : Finset (Fin P.m)).card ≤ 3 := Finset.card_le_three
    rw [Finset.card_univ, Fintype.card_fin] at h1; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  obtain ⟨hcf, hca, hcb⟩ := hc
  have hall : ∀ x : Fin P.m, x = f ∨ x = a ∨ x = b ∨ x = c := by
    by_contra hcon; push_neg at hcon
    obtain ⟨x, hxf, hxa, hxb, hxc⟩ := hcon
    have h5 : ({f, a, b, c, x} : Finset (Fin P.m)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hfa, hfb, Ne.symm hcf, Ne.symm hxf]),
        Finset.card_insert_of_notMem (by simp [hab, Ne.symm hca, Ne.symm hxa]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hcb, Ne.symm hxb]),
        Finset.card_pair (Ne.symm hxc)]
    have := Finset.card_le_univ ({f, a, b, c, x} : Finset (Fin P.m))
    simp only [Fintype.card_fin] at this; omega
  obtain ⟨u, v, huv, hu, hv⟩ := two_nbrs P c
  have notf : ∀ w, P.Adjacent c w → w ≠ f := by
    rintro w hw rfl
    exact le_two_nbrs P hab (Ne.symm hca) (Ne.symm hcb) ha hb (adj_symm P hw)
  have hu' : u = a ∨ u = b := by
    rcases hall u with h | h | h | h
    · exact absurd h (notf u hu)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h.symm hu.1
  have hv' : v = a ∨ v = b := by
    rcases hall v with h | h | h | h
    · exact absurd h (notf v hv)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h.symm hv.1
  have hcadj : P.Adjacent c a ∧ P.Adjacent c b := by
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact absurd rfl huv
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
    · exact absurd rfl huv
  obtain ⟨hca', hcb'⟩ := hcadj
  have nab : ¬ P.Adjacent a b := fun h =>
    le_two_nbrs P (Ne.symm hcf) hfb hcb (adj_symm P ha) (adj_symm P hca') h
  have nfc : ¬ P.Adjacent f c := fun h =>
    le_two_nbrs P hab (Ne.symm hca) (Ne.symm hcb) ha hb h
  let G : Fin 2 ⊕ Bool → Fin P.m := fun z =>
    Sum.elim (fun j : Fin 2 => if j = 0 then a else b) (fun t : Bool => if t then c else f) z
  let F : Fin P.m → Fin 2 ⊕ Bool := fun x =>
    if x = a then Sum.inl 0 else if x = b then Sum.inl 1 else if x = f then Sum.inr false
    else Sum.inr true
  have hFG : Function.LeftInverse F G := by
    intro z
    rcases z with j | t
    · fin_cases j
      · simp [F, G]
      · simp [F, G, Ne.symm hab]
    · cases t
      · simp [F, G, hfa, hfb]
      · simp [F, G, hca, hcb, hcf]
  have hbij : Function.Bijective G := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hFG.injective, by simp [hm]⟩
  let e : Fin P.m ≃ Fin 2 ⊕ Bool := (Equiv.ofBijective G hbij).symm
  refine ⟨segQ, e, fun S => ?_⟩
  have key := seg_iff (fun j : Fin 2 => G (Sum.inl j) ∈ S)
  have G0 : G (Sum.inl 0) = a := by simp [G]
  have G1 : G (Sum.inl 1) = b := by simp [G]
  beta_reduce at key
  rw [G0, G1] at key
  show (∃ x ∈ P.carrier, ∀ i ∈ S, x ∈ P.facet i) ↔ ¬(f ∈ S ∧ c ∈ S) ∧
    ∃ y ∈ segQ.carrier, ∀ j : Fin 2, G (Sum.inl j) ∈ S → y ∈ segQ.facet j
  constructor
  · rintro ⟨x, hx, hS⟩
    refine ⟨fun ⟨h1, h2⟩ => nfc (meet_facets P (Ne.symm hcf) x (hS f h1) (hS c h2)), ?_⟩
    exact key.2 (fun ⟨h1, h2⟩ => nab (meet_facets P hab x (hS a h1) (hS b h2)))
  · rintro ⟨hfc, hy⟩
    have hnab := key.1 hy
    by_cases hcS : c ∈ S <;> by_cases hbS : b ∈ S
    · obtain ⟨x, hx, hx1, hx2⟩ := adj_pt P hcb'
      refine ⟨x, hx, fun i hi => ?_⟩
      rcases hall i with rfl | rfl | rfl | rfl
      · exact absurd ⟨hi, hcS⟩ hfc
      · exact absurd ⟨hi, hbS⟩ hnab
      · exact hx2
      · exact hx1
    · obtain ⟨x, hx, hx1, hx2⟩ := adj_pt P hca'
      refine ⟨x, hx, fun i hi => ?_⟩
      rcases hall i with rfl | rfl | rfl | rfl
      · exact absurd ⟨hi, hcS⟩ hfc
      · exact hx2
      · exact absurd hi hbS
      · exact hx1
    · obtain ⟨x, hx, hx1, hx2⟩ := adj_pt P hb
      refine ⟨x, hx, fun i hi => ?_⟩
      rcases hall i with rfl | rfl | rfl | rfl
      · exact hx1
      · exact absurd ⟨hi, hbS⟩ hnab
      · exact hx2
      · exact absurd hi hcS
    · obtain ⟨x, hx, hx1, hx2⟩ := adj_pt P ha
      refine ⟨x, hx, fun i hi => ?_⟩
      rcases hall i with rfl | rfl | rfl | rfl
      · exact hx1
      · exact hx2
      · exact absurd hi hbS
      · exact absurd hi hcS

/-! five or more sides -/

lemma maxpair_adj (P : Polytope 2) (i j : Fin P.m) (hij : i ≠ j)
    (hmaxf : ∀ k l, k ≠ l → inner ℝ (P.normal k) (P.normal l) ≤ inner ℝ (P.normal i) (P.normal j))
    (hg : 1 / 5 ≤ inner ℝ (P.normal i) (P.normal j))
    (hD : 0 < P.normal i 0 * P.normal j 1 - P.normal i 1 * P.normal j 0) : P.Adjacent i j := by
  have ui := unit2 _ (P.unit_normal i)
  have uj := unit2 _ (P.unit_normal j)
  have hg2 : inner ℝ (P.normal i) (P.normal j) =
      P.normal i 0 * P.normal j 0 + P.normal i 1 * P.normal j 1 := inner2 _ _
  obtain ⟨D, hDdef⟩ : ∃ D, D = P.normal i 0 * P.normal j 1 - P.normal i 1 * P.normal j 0 := ⟨_, rfl⟩
  rw [← hDdef] at hD
  have hgD : inner ℝ (P.normal i) (P.normal j) ^ 2 + D ^ 2 = 1 := by
    rw [hg2, hDdef]
    linear_combination (P.normal j 0 ^ 2 + P.normal j 1 ^ 2) * ui + uj
  have hg1 : inner ℝ (P.normal i) (P.normal j) < 1 := by nlinarith
  obtain ⟨yi, hyi, syi⟩ := P.irredundant i
  obtain ⟨yj, hyj, syj⟩ := P.irredundant j
  have hD0 : D ≠ 0 := hD.ne'
  have hdiv : ∀ z : ℝ, D * (z / D) = z := fun z => by field_simp
  have hdiv2 : ∀ z : ℝ, z * D / D = z := fun z => by field_simp
  obtain ⟨p, hp⟩ : ∃ p : Space 2, p = WithLp.toLp 2
    ![(P.offset i * P.normal j 1 - P.offset j * P.normal i 1) / D,
      (P.normal i 0 * P.offset j - P.normal j 0 * P.offset i) / D] := ⟨_, rfl⟩
  have p0 : p 0 = (P.offset i * P.normal j 1 - P.offset j * P.normal i 1) / D := by simp [hp]
  have p1 : p 1 = (P.normal i 0 * P.offset j - P.normal j 0 * P.offset i) / D := by simp [hp]
  have hpc : ∀ c : Space 2, inner ℝ c p = (c 0 * (P.offset i * P.normal j 1 - P.offset j * P.normal i 1)
      + c 1 * (P.normal i 0 * P.offset j - P.normal j 0 * P.offset i)) / D := by
    intro c; rw [inner2, p0, p1]; ring
  refine ⟨hij, p, ?_, ?_, fun k hki hkj => ?_⟩
  · rw [hpc]
    rw [show P.normal i 0 * (P.offset i * P.normal j 1 - P.offset j * P.normal i 1)
      + P.normal i 1 * (P.normal i 0 * P.offset j - P.normal j 0 * P.offset i)
      = P.offset i * D by rw [hDdef]; ring]
    exact hdiv2 _
  · rw [hpc]
    rw [show P.normal j 0 * (P.offset i * P.normal j 1 - P.offset j * P.normal i 1)
      + P.normal j 1 * (P.normal i 0 * P.offset j - P.normal j 0 * P.offset i)
      = P.offset j * D by rw [hDdef]; ring]
    exact hdiv2 _
  · have uk := unit2 _ (P.unit_normal k)
    obtain ⟨α, hα⟩ : ∃ α, α = P.normal k 0 * P.normal j 1 - P.normal k 1 * P.normal j 0 := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = P.normal i 0 * P.normal k 1 - P.normal i 1 * P.normal k 0 := ⟨_, rfl⟩
    have hDp : D * inner ℝ (P.normal k) p = α * P.offset i + β * P.offset j := by
      rw [hpc, hdiv, hα, hβ]; ring
    have hDy : ∀ y : Space 2, D * inner ℝ (P.normal k) y =
        α * inner ℝ (P.normal i) y + β * inner ℝ (P.normal j) y := by
      intro y; rw [inner2, inner2, inner2, hα, hβ, hDdef]; ring
    by_cases ha : α ≤ 0
    · have h1 := hDy yj
      rw [hyj] at h1
      have h2 := syj i hij
      have h3 := syj k hkj
      have h4 := mul_le_mul_of_nonpos_left h2.le ha
      have h6 := mul_lt_mul_of_pos_left h3 hD
      have h5 : D * inner ℝ (P.normal k) p < D * P.offset k := by linarith
      exact lt_of_mul_lt_mul_left h5 hD.le
    by_cases hb : β ≤ 0
    · have h1 := hDy yi
      rw [hyi] at h1
      have h2 := syi j (Ne.symm hij)
      have h3 := syi k hki
      have h4 := mul_le_mul_of_nonpos_left h2.le hb
      have h6 := mul_lt_mul_of_pos_left h3 hD
      have h5 : D * inner ℝ (P.normal k) p < D * P.offset k := by linarith
      exact lt_of_mul_lt_mul_left h5 hD.le
    push_neg at ha hb
    exfalso
    have hki' := hmaxf k i hki
    have hkj' := hmaxf k j hkj
    have e1 := hDy (P.normal i)
    have e2 := hDy (P.normal j)
    have nii : inner ℝ (P.normal i) (P.normal i) = 1 := by rw [inner2]; linarith
    have njj : inner ℝ (P.normal j) (P.normal j) = 1 := by rw [inner2]; linarith
    have nji : inner ℝ (P.normal j) (P.normal i) = inner ℝ (P.normal i) (P.normal j) :=
      real_inner_comm _ _
    rw [nii, nji] at e1
    rw [njj] at e2
    have c0 : D * P.normal k 0 = α * P.normal i 0 + β * P.normal j 0 := by
      rw [hα, hβ, hDdef]; ring
    have c1 : D * P.normal k 1 = α * P.normal i 1 + β * P.normal j 1 := by
      rw [hα, hβ, hDdef]; ring
    have hk1 : D ^ 2 = α ^ 2 + β ^ 2 + 2 * α * β * inner ℝ (P.normal i) (P.normal j) := by
      have h := (show D ^ 2 * (P.normal k 0 ^ 2 + P.normal k 1 ^ 2) =
        (D * P.normal k 0) ^ 2 + (D * P.normal k 1) ^ 2 by ring)
      rw [uk, c0, c1] at h
      rw [hg2]; linear_combination h + α ^ 2 * ui + β ^ 2 * uj
    have s1 : (α + β) * (1 + inner ℝ (P.normal i) (P.normal j)) ≤
        2 * inner ℝ (P.normal i) (P.normal j) * D := by
      have := mul_le_mul_of_nonneg_left hki' hD.le
      have := mul_le_mul_of_nonneg_left hkj' hD.le
      linarith
    have s2 : D ≤ α + β := by
      by_contra hcon; push_neg at hcon
      have h7 : (α + β) * (α + β) < D * D := mul_self_lt_mul_self (le_of_lt (add_pos ha hb)) hcon
      have h8 := mul_le_mul_of_nonneg_left hg1.le (le_of_lt (mul_pos ha hb))
      linarith
    have h9 := mul_le_mul_of_nonneg_left s2 (by linarith : (0:ℝ) ≤ 2 * inner ℝ (P.normal i) (P.normal j))
    have h10 := mul_pos (add_pos ha hb) (by linarith : (0:ℝ) < 1 - inner ℝ (P.normal i) (P.normal j))
    linarith

lemma big_case (P : Polytope 2) (hm : 5 ≤ P.m)
    (hs : ∀ i j, P.Adjacent i j → inner ℝ (P.normal i) (P.normal j) < 1 / 5) : False := by
  classical
  let T := (Finset.univ : Finset (Fin P.m × Fin P.m)).filter (fun q => q.1 ≠ q.2)
  have hne : T.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [T]⟩
  obtain ⟨⟨i, j⟩, hT, hmax⟩ := T.exists_max_image
    (fun q => inner ℝ (P.normal q.1) (P.normal q.2)) hne
  have hij : i ≠ j := by simpa [T] using hT
  have hmaxf : ∀ k l, k ≠ l → inner ℝ (P.normal k) (P.normal l) ≤
      inner ℝ (P.normal i) (P.normal j) := fun k l hkl => hmax (k, l) (by simp [T, hkl])
  have hg5 : 1 / 5 ≤ inner ℝ (P.normal i) (P.normal j) := by
    by_contra hlt; push_neg at hlt
    apply delsarte (fun k => P.normal (Fin.castLE hm k) 0) (fun k => P.normal (Fin.castLE hm k) 1)
    · intro k; exact unit2 _ (P.unit_normal _)
    · intro k l hkl
      have := hmaxf (Fin.castLE hm k) (Fin.castLE hm l)
        (fun h => hkl (Fin.castLE_injective hm h))
      show P.normal _ 0 * P.normal _ 0 + P.normal _ 1 * P.normal _ 1 < 1 / 5
      rw [← inner2]; linarith
  have ui := unit2 _ (P.unit_normal i)
  have uj := unit2 _ (P.unit_normal j)
  have hg2 : inner ℝ (P.normal i) (P.normal j) =
      P.normal i 0 * P.normal j 0 + P.normal i 1 * P.normal j 1 := inner2 _ _
  rcases lt_trichotomy (P.normal i 0 * P.normal j 1 - P.normal i 1 * P.normal j 0) 0 with hD | hD | hD
  · have hmaxf' : ∀ k l, k ≠ l → inner ℝ (P.normal k) (P.normal l) ≤
        inner ℝ (P.normal j) (P.normal i) := by
      intro k l hkl; rw [real_inner_comm (P.normal i) (P.normal j)]; exact hmaxf k l hkl
    have hadj := maxpair_adj P j i (Ne.symm hij) hmaxf'
      (by rw [real_inner_comm (P.normal i) (P.normal j)]; exact hg5) (by linarith)
    have := hs j i hadj
    rw [real_inner_comm (P.normal i) (P.normal j)] at this; linarith
  · exfalso
    have hgD : (P.normal i 0 * P.normal j 0 + P.normal i 1 * P.normal j 1) ^ 2
        + (P.normal i 0 * P.normal j 1 - P.normal i 1 * P.normal j 0) ^ 2 = 1 := by
      linear_combination (P.normal j 0 ^ 2 + P.normal j 1 ^ 2) * ui + uj
    rw [hD, ← hg2] at hgD
    have hg1 : inner ℝ (P.normal i) (P.normal j) = 1 := by nlinarith
    rw [hg2] at hg1
    have hsq : (P.normal i 0 - P.normal j 0) ^ 2 + (P.normal i 1 - P.normal j 1) ^ 2 = 0 := by
      linear_combination ui + uj - 2 * hg1
    have q0 : (P.normal i 0 - P.normal j 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (P.normal i 0 - P.normal j 0), sq_nonneg (P.normal i 1 - P.normal j 1)]
    have q1 : (P.normal i 1 - P.normal j 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (P.normal i 0 - P.normal j 0), sq_nonneg (P.normal i 1 - P.normal j 1)]
    have e0 : P.normal i 0 = P.normal j 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 q0; linarith
    have e1 : P.normal i 1 = P.normal j 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 q1; linarith
    apply hij
    apply normal_inj P
    ext k; fin_cases k
    · exact e0
    · exact e1
  · have := hs i j (maxpair_adj P i j hij hmaxf hg5 hD)
    linarith

lemma no_poly2 (P : Polytope 2) (h1 : ¬ P.IsSimplex) (h2 : ¬ P.IsPrism)
    (h3 : ∀ i j, P.Adjacent i j →
      P.dihedralAngle i j < (Real.pi + Real.arccos (-(1 / ((2 : ℕ) : ℝ)))) / 3) : False := by
  have hs : ∀ i j, P.Adjacent i j → inner ℝ (P.normal i) (P.normal j) < 1 / 5 := by
    intro i j h
    have := h3 i j h
    unfold Polytope.dihedralAngle at this
    push_cast at this
    exact adj_small _ this
  rcases Nat.lt_or_ge P.m 1 with hm | hm
  · apply unbdd P 0 (WithLp.toLp 2 ![1, 0])
    · rw [carrier_iff]; intro k; exact absurd k.2 (by omega)
    · intro h
      have := congrArg (fun z : Space 2 => z 0) h
      simp at this
    · intro k; exact absurd k.2 (by omega)
  obtain ⟨f⟩ : Nonempty (Fin P.m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, b, hab, ha, hb⟩ := two_nbrs P f
  have h3' : 3 ≤ P.m := by
    have hc : ({f, a, b} : Finset (Fin P.m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ha.1, hb.1]), Finset.card_pair hab]
    have := Finset.card_le_univ ({f, a, b} : Finset (Fin P.m))
    simp only [Fintype.card_fin] at this; omega
  rcases Nat.lt_or_ge P.m 5 with h5 | h5
  · rcases (by omega : P.m = 3 ∨ P.m = 4) with hm' | hm'
    · exact h1 (by simp [Polytope.IsSimplex, hm'])
    · exact h2 (prism4 P hm')
  · exact big_case P h5 hs

/-! The pyramid over a cube, `d = n + 1 ≥ 3` -/

lemma innerL {d : ℕ} (u v : Fin d → ℝ) :
    inner ℝ (WithLp.toLp 2 u : Space d) (WithLp.toLp 2 v) = ∑ k, u k * v k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [mul_comm]

noncomputable def pb (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ) + 1))
noncomputable def pa (n : ℕ) : ℝ := Real.sqrt (1 - pb n ^ 2)
def sg (s : Bool) (r : ℝ) : ℝ := if s then r else -r

lemma pb_pos (n : ℕ) : 0 < pb n := by unfold pb; positivity
lemma pb_le (n : ℕ) : pb n ≤ 1 / 4 := by
  unfold pb
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith
lemma pa_sq (n : ℕ) : pa n ^ 2 = 1 - pb n ^ 2 := by
  unfold pa
  rw [Real.sq_sqrt]
  have := pb_le n; have := pb_pos n; nlinarith
lemma pa_pos (n : ℕ) : 0 < pa n := by
  unfold pa; apply Real.sqrt_pos.2
  have := pb_le n; have := pb_pos n; nlinarith
lemma sg_mul (s t : Bool) (r : ℝ) : sg s r * sg t r = if s = t then r ^ 2 else -r ^ 2 := by
  cases s <;> cases t <;> simp [sg] <;> ring

noncomputable def Nc (n : ℕ) : Option (Fin n × Bool) → Fin (n + 1) → ℝ
  | none => fun k => Fin.lastCases (-1) (fun _ => 0) k
  | some (i, s) => fun k => Fin.lastCases (pb n) (fun k' => if k' = i then sg s (pa n) else 0) k

lemma Nc_inner (n : ℕ) (x : Option (Fin n × Bool)) (w : Fin (n + 1) → ℝ) :
    inner ℝ (WithLp.toLp 2 (Nc n x) : Space (n + 1)) (WithLp.toLp 2 w) =
      match x with
      | none => -w (Fin.last n)
      | some (i, s) => sg s (pa n) * w (Fin.castSucc i) + pb n * w (Fin.last n) := by
  rw [innerL, Fin.sum_univ_castSucc]
  rcases x with _ | ⟨i, s⟩
  · simp [Nc]
  · simp [Nc, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]

lemma Nc_pair (n : ℕ) (x y : Option (Fin n × Bool)) (hxy : x ≠ y) :
    inner ℝ (WithLp.toLp 2 (Nc n x) : Space (n + 1)) (WithLp.toLp 2 (Nc n y)) ≤ pb n ^ 2 := by
  rw [Nc_inner]
  have hb := pb_pos n
  have ha := pa_sq n
  rcases x with _ | ⟨i, s⟩ <;> rcases y with _ | ⟨j, t⟩
  · exact absurd rfl hxy
  · simp [Nc]; nlinarith
  · simp [Nc]; nlinarith
  · simp only [Nc, Fin.lastCases_castSucc, Fin.lastCases_last]
    by_cases hij : i = j
    · subst hij
      have hst : s ≠ t := by rintro rfl; exact hxy rfl
      rw [if_pos rfl, sg_mul, if_neg hst]
      have := pb_le n
      nlinarith
    · rw [if_neg hij]
      nlinarith

lemma Nc_self (n : ℕ) (x : Option (Fin n × Bool)) :
    inner ℝ (WithLp.toLp 2 (Nc n x) : Space (n + 1)) (WithLp.toLp 2 (Nc n x)) = 1 := by
  rw [Nc_inner]
  rcases x with _ | ⟨i, s⟩
  · simp [Nc]
  · simp only [Nc, Fin.lastCases_castSucc, Fin.lastCases_last, ↓reduceIte]
    rw [sg_mul, if_pos rfl, pa_sq]; ring

lemma unit_of_inner {d : ℕ} (v : Space d) (h : inner ℝ v v = 1) : ‖v‖ = 1 := by
  have h2 := real_inner_self_eq_norm_sq v
  rw [h] at h2
  rw [← Real.sqrt_sq (norm_nonneg v), ← h2, Real.sqrt_one]

/-- point of the carrier where a lateral pair / the base are active -/
noncomputable def apex (n : ℕ) : Fin (n + 1) → ℝ := fun k => Fin.lastCases (1 / pb n) (fun _ => 0) k
noncomputable def basev (n : ℕ) (s : Bool) : Fin (n + 1) → ℝ :=
  fun k => Fin.lastCases (-1) (fun _ => sg s ((1 + pb n) / pa n)) k

lemma Nc_apex (n : ℕ) (x : Option (Fin n × Bool)) :
    inner ℝ (WithLp.toLp 2 (Nc n x) : Space (n + 1)) (WithLp.toLp 2 (apex n)) =
      match x with | none => -(1 / pb n) | some _ => 1 := by
  rw [Nc_inner]
  have := pb_pos n
  rcases x with _ | ⟨i, s⟩
  · simp [apex]
  · have := (pb_pos n).ne'
    simp only [apex, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, zero_add]
    field_simp

lemma Nc_basev (n : ℕ) (s : Bool) (x : Option (Fin n × Bool)) :
    inner ℝ (WithLp.toLp 2 (Nc n x) : Space (n + 1)) (WithLp.toLp 2 (basev n s)) =
      match x with | none => 1 | some (_, t) => if t = s then 1 else -1 - 2 * pb n := by
  rw [Nc_inner]
  have hb := pb_pos n
  have ha := pa_pos n
  have ha' := ha.ne'
  rcases x with _ | ⟨i, t⟩
  · simp [basev]
  · simp only [basev, Fin.lastCases_castSucc, Fin.lastCases_last]
    have e : sg t (pa n) * sg s ((1 + pb n) / pa n) = if t = s then 1 + pb n else -(1 + pb n) := by
      cases t <;> cases s <;> simp [sg] <;> field_simp <;> ring
    rw [e]
    split_ifs <;> ring

section pyr
variable (n : ℕ)

abbrev Iy (n : ℕ) := Option (Fin n × Bool)

noncomputable def eqv (n : ℕ) : Iy n ≃ Fin (Fintype.card (Iy n)) := Fintype.equivFin _

noncomputable def pyrN (n : ℕ) : Fin (Fintype.card (Iy n)) → Space (n + 1) :=
  fun k => WithLp.toLp 2 (Nc n ((eqv n).symm k))

lemma pyr_unit (k) : ‖pyrN n k‖ = 1 := unit_of_inner _ (Nc_self n _)

lemma pyr_lt (k l) (h : k ≠ l) : inner ℝ (pyrN n k) (pyrN n l) ≤ pb n ^ 2 :=
  Nc_pair n _ _ (fun e => h ((eqv n).symm.injective e))

lemma pyr_bdd (hn : 1 ≤ n) :
    Bornology.IsBounded {x : Space (n + 1) | ∀ i, inner ℝ (pyrN n i) x ≤ 1} := by
  have hb := pb_pos n
  have ha := pa_pos n
  have hb4 := pb_le n
  set K := 1 / pb n + (1 + pb n) / pa n + 1 with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨((n : ℝ) + 1) * K, fun x hx => ?_⟩
  have hx' : ∀ y : Iy n, inner ℝ (WithLp.toLp 2 (Nc n y) : Space (n + 1)) x ≤ 1 := by
    intro y
    have := hx (eqv n y)
    simpa [pyrN] using this
  have hxw : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
  have hin0 : inner ℝ (WithLp.toLp 2 (Nc n none) : Space (n + 1)) x = -x (Fin.last n) := by
    rw [hxw, Nc_inner]
  have hin : ∀ i s, inner ℝ (WithLp.toLp 2 (Nc n (some (i, s))) : Space (n + 1)) x =
      sg s (pa n) * x (Fin.castSucc i) + pb n * x (Fin.last n) := by
    intro i s; rw [hxw, Nc_inner]
  have hlast1 : -1 ≤ x (Fin.last n) := by have := hx' none; rw [hin0] at this; linarith
  have i0 : Fin n := ⟨0, by omega⟩
  have hlast2 : x (Fin.last n) ≤ 1 / pb n := by
    have h1 := hx' (some (i0, true)); have h2 := hx' (some (i0, false))
    rw [hin] at h1 h2; simp [sg] at h1 h2
    rw [le_div_iff₀ hb]; linarith
  have hcoord : ∀ k, |x k| ≤ K := by
    intro k
    induction k using Fin.lastCases with
    | last =>
      rw [abs_le]; constructor
      · have : (0:ℝ) ≤ (1 + pb n) / pa n := by positivity
        have : 1 ≤ 1 / pb n := by rw [le_div_iff₀ hb]; linarith
        linarith
      · have : (0:ℝ) ≤ (1 + pb n) / pa n := by positivity
        linarith
    | cast i =>
      have h1 := hx' (some (i, true)); have h2 := hx' (some (i, false))
      rw [hin] at h1 h2; simp [sg] at h1 h2
      have hm : 0 ≤ pb n * (x (Fin.last n) + 1) := mul_nonneg hb.le (by linarith)
      have u1 : pa n * x (Fin.castSucc i) ≤ 1 + pb n := by nlinarith
      have u2 : -(pa n * x (Fin.castSucc i)) ≤ 1 + pb n := by nlinarith
      have v1 : x (Fin.castSucc i) ≤ (1 + pb n) / pa n := by rw [le_div_iff₀ ha]; linarith
      have v2' : -x (Fin.castSucc i) ≤ (1 + pb n) / pa n := by rw [le_div_iff₀ ha]; linarith
      have v2 : -((1 + pb n) / pa n) ≤ x (Fin.castSucc i) := by linarith
      have : (0:ℝ) ≤ 1 / pb n := by positivity
      rw [abs_le]; constructor <;> linarith
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply sqrt_le_of _ _ (by positivity)
  calc ∑ k, ‖x k‖ ^ 2 ≤ ∑ _k : Fin (n + 1), K ^ 2 := by
        apply Finset.sum_le_sum; intro k _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
    _ = ((n : ℝ) + 1) * K ^ 2 := by simp
    _ ≤ (((n : ℝ) + 1) * K) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [sq_nonneg K]

noncomputable def pyramid (n : ℕ) (hn : 1 ≤ n) : Polytope (n + 1) :=
  mkPoly (n + 1) (Fintype.card (Iy n)) (pyrN n) (pyr_unit n) (pyr_bdd n hn)
    (fun k l h => by
      have := pyr_lt n k l h
      have := pb_le n; have := pb_pos n
      nlinarith)

lemma pyr_meet (hn : 1 ≤ n) (k l : Fin (pyramid n hn).m) :
    ∃ x ∈ (pyramid n hn).carrier, x ∈ (pyramid n hn).facet k ∧ x ∈ (pyramid n hn).facet l := by
  have hb := pb_pos n
  have hcar : ∀ x : Space (n + 1), (∀ y : Iy n, inner ℝ (WithLp.toLp 2 (Nc n y) : Space (n + 1)) x ≤ 1)
      → x ∈ (pyramid n hn).carrier := by
    intro x hx; rw [carrier_iff]; intro k; exact hx _
  have hfac : ∀ (x : Space (n + 1)) (k : Fin (pyramid n hn).m), x ∈ (pyramid n hn).carrier →
      inner ℝ (WithLp.toLp 2 (Nc n ((eqv n).symm k)) : Space (n + 1)) x = 1 →
      x ∈ (pyramid n hn).facet k := fun x k h1 h2 => ⟨h1, h2⟩
  have capex : (WithLp.toLp 2 (apex n) : Space (n + 1)) ∈ (pyramid n hn).carrier := by
    apply hcar; intro y; rw [Nc_apex]
    rcases y with _ | _
    · have : 0 < 1 / pb n := by positivity
      simp only; linarith
    · simp
  have cbase : ∀ s, (WithLp.toLp 2 (basev n s) : Space (n + 1)) ∈ (pyramid n hn).carrier := by
    intro s; apply hcar; intro y; rw [Nc_basev]
    rcases y with _ | ⟨_, t⟩
    · simp
    · simp only; split_ifs <;> linarith
  rcases hk : (eqv n).symm k with _ | ⟨i, s⟩ <;> rcases hl : (eqv n).symm l with _ | ⟨j, t⟩
  · refine ⟨_, cbase true, hfac _ k (cbase true) ?_, hfac _ l (cbase true) ?_⟩
    · rw [hk, Nc_basev]
    · rw [hl, Nc_basev]
  · refine ⟨_, cbase t, hfac _ k (cbase t) ?_, hfac _ l (cbase t) ?_⟩
    · rw [hk, Nc_basev]
    · rw [hl, Nc_basev]; simp
  · refine ⟨_, cbase s, hfac _ k (cbase s) ?_, hfac _ l (cbase s) ?_⟩
    · rw [hk, Nc_basev]; simp
    · rw [hl, Nc_basev]
  · refine ⟨_, capex, hfac _ k capex ?_, hfac _ l capex ?_⟩
    · rw [hk, Nc_apex]
    · rw [hl, Nc_apex]

lemma pyr_not_prism (hn : 1 ≤ n) : ¬ (pyramid n hn).IsPrism := by
  rintro ⟨Q, e, h⟩
  obtain ⟨x, hx, h1, h2⟩ := pyr_meet n hn (e.symm (Sum.inr false)) (e.symm (Sum.inr true))
  have := (h {e.symm (Sum.inr false), e.symm (Sum.inr true)}).1 ⟨x, hx, fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact h1
    · exact h2⟩
  exact this.1 ⟨by simp, by simp⟩

lemma pyr_not_simplex (hn : 2 ≤ n) : ¬ (pyramid n (by omega)).IsSimplex := by
  show ¬ (Fintype.card (Iy n) = n + 1 + 1)
  simp only [Iy, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

lemma pyr_angle (hn : 1 ≤ n) (k l : Fin (pyramid n hn).m) (hkl : k ≠ l) :
    (pyramid n hn).dihedralAngle k l < (Real.pi + Real.arccos (-(1 / ((n + 1 : ℕ) : ℝ)))) / 3 := by
  unfold Polytope.dihedralAngle
  rw [arccos_neg_eq, arccos_neg_eq]
  have hg : inner ℝ ((pyramid n hn).normal k) ((pyramid n hn).normal l) ≤
      1 / (16 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have := pyr_lt n k l hkl
    have e : pb n ^ 2 = 1 / (16 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      unfold pb; rw [div_pow, one_pow]; push_cast; ring
    rw [← e]; exact this
  have := arcsin_small ((n + 1 : ℕ) : ℝ) _ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) hg
  linarith

lemma pyr_angle1 (hn : 1 ≤ n) (k l : Fin (pyramid n hn).m) (hkl : k ≠ l) :
    (pyramid n hn).dihedralAngle k l < Real.arccos (-(1 / ((n + 1 : ℕ) : ℝ))) := by
  have h := pyr_angle n hn k l hkl
  have hpos : 0 < Real.arcsin (1 / ((n + 1 : ℕ) : ℝ)) := Real.arcsin_pos.2 (by positivity)
  rw [arccos_neg_eq] at h ⊢
  linarith

end pyr

lemma main_proof :
    (∀ d : ℕ, 2 ≤ d →
      ∃ P : Polytope d, ¬ P.IsSimplex ∧ ¬ P.IsPrism ∧
        ∀ i j, P.Adjacent i j → P.dihedralAngle i j < Real.arccos (-(1 / (d : ℝ)))) ∧
    (∀ d : ℕ, 2 ≤ d →
      ((∃ P : Polytope d, ¬ P.IsSimplex ∧ ¬ P.IsPrism ∧
        ∀ i j, P.Adjacent i j →
          P.dihedralAngle i j < (Real.pi + Real.arccos (-(1 / (d : ℝ)))) / 3) ↔ 3 ≤ d)) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · rcases (by omega : d = 2 ∨ 3 ≤ d) with rfl | h3
    · exact part1_two
    · obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
      exact ⟨pyramid n (by omega), pyr_not_simplex n (by omega), pyr_not_prism n (by omega),
        fun i j hij => pyr_angle1 n (by omega) i j hij.1⟩
  · constructor
    · rintro ⟨P, h1, h2, h3⟩
      by_contra hlt
      have : d = 2 := by omega
      subst this
      exact no_poly2 P h1 h2 h3
    · intro h3
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
      exact ⟨pyramid n (by omega), pyr_not_simplex n (by omega), pyr_not_prism n (by omega),
        fun i j hij => pyr_angle n (by omega) i j hij.1⟩

end OMA.mo_359838_proof

theorem OMA.solution : type_of% @OMA.S_mo_359838.main := OMA.mo_359838_proof.main_proof
