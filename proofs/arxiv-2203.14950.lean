import OMAStatements.S_arxiv_2203_14950

/-! Part 1: swap the two indices. Part 2: each term for the interpolated exponent is the
weighted geometric mean of the two terms, then a two-function Holder inequality (proved
from weighted AM-GM). Part 3: b lies between a and 2 - a, so parts 1 and 2 apply. -/

open OMA.S_arxiv_2203_14950

namespace B22

theorem gap_pos (p : ℤ → ℝ) (hp : StrictMono p) (i : ℤ) : 0 < gap p i := by
  unfold gap
  have h1 := hp (show i - 1 < i by omega)
  have h2 := hp (show i < i + 1 by omega)
  exact lt_min (by linarith) (by linarith)

theorem term_def {n : ℕ} (p : ℤ → ℝ) (t : Fin n → ℝ) (a : ℝ) (i j : Fin n) :
    term p t a (i, j) = if i = j then 0 else
      (gap p ((i.val : ℤ) + 1)) ^ (2 - a) * (gap p ((j.val : ℤ) + 1)) ^ a *
        (t i * t j / (p ((i.val : ℤ) + 1) - p ((j.val : ℤ) + 1)) ^ 2) := rfl

theorem term_nonneg {n : ℕ} (p : ℤ → ℝ) (hp : StrictMono p) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    (a : ℝ) (ij : Fin n × Fin n) : 0 ≤ term p t a ij := by
  obtain ⟨i, j⟩ := ij
  rw [term_def]
  split_ifs with h
  · exact le_refl _
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (gap_pos p hp _).le _)
      (Real.rpow_nonneg (gap_pos p hp _).le _))
      (div_nonneg (mul_nonneg (ht _) (ht _)) (sq_nonneg _))

theorem term_swap {n : ℕ} (p : ℤ → ℝ) (t : Fin n → ℝ) (a : ℝ) (ij : Fin n × Fin n) :
    term p t (2 - a) ij = term p t a ((Equiv.prodComm (Fin n) (Fin n)) ij) := by
  obtain ⟨i, j⟩ := ij
  show term p t (2 - a) (i, j) = term p t a (j, i)
  rw [term_def, term_def]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun e => h e.symm), sub_sub_cancel]
    have e : (p ((i.val : ℤ) + 1) - p ((j.val : ℤ) + 1)) ^ 2 =
        (p ((j.val : ℤ) + 1) - p ((i.val : ℤ) + 1)) ^ 2 := by ring
    rw [e]
    ring

theorem sum_swap {n : ℕ} (p : ℤ → ℝ) (t : Fin n → ℝ) (a : ℝ) :
    ∑ ij, term p t (2 - a) ij = ∑ ij, term p t a ij :=
  Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ (fun ij => term_swap p t a ij)

theorem term_interp {n : ℕ} (p : ℤ → ℝ) (hp : StrictMono p) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    (a b θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (ij : Fin n × Fin n) :
    term p t (θ * a + (1 - θ) * b) ij = term p t a ij ^ θ * term p t b ij ^ (1 - θ) := by
  obtain ⟨i, j⟩ := ij
  rw [term_def, term_def, term_def]
  by_cases h : i = j
  · rw [if_pos h, if_pos h, if_pos h, Real.zero_rpow h0.ne', zero_mul]
  · rw [if_neg h, if_neg h, if_neg h]
    have hX := gap_pos p hp ((i.val : ℤ) + 1)
    have hY := gap_pos p hp ((j.val : ℤ) + 1)
    have hK : 0 ≤ t i * t j / (p ((i.val : ℤ) + 1) - p ((j.val : ℤ) + 1)) ^ 2 :=
      div_nonneg (mul_nonneg (ht _) (ht _)) (sq_nonneg _)
    set X := gap p ((i.val : ℤ) + 1)
    set Y := gap p ((j.val : ℤ) + 1)
    set K := t i * t j / (p ((i.val : ℤ) + 1) - p ((j.val : ℤ) + 1)) ^ 2
    have e1 : X ^ (2 - (θ * a + (1 - θ) * b)) = X ^ ((2 - a) * θ) * X ^ ((2 - b) * (1 - θ)) := by
      rw [← Real.rpow_add hX]; congr 1; ring
    have e2 : Y ^ (θ * a + (1 - θ) * b) = Y ^ (a * θ) * Y ^ (b * (1 - θ)) := by
      rw [← Real.rpow_add hY]; congr 1; ring
    have e3 : K ^ θ * K ^ (1 - θ) = K := by
      have hs : θ + (1 - θ) = 1 := by ring
      rw [← Real.rpow_add_of_nonneg hK h0.le (by linarith), hs, Real.rpow_one]
    have r1 : (X ^ (2 - a) * Y ^ a * K) ^ θ = X ^ ((2 - a) * θ) * Y ^ (a * θ) * K ^ θ := by
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hX.le _) (Real.rpow_nonneg hY.le _)) hK,
        Real.mul_rpow (Real.rpow_nonneg hX.le _) (Real.rpow_nonneg hY.le _),
        ← Real.rpow_mul hX.le, ← Real.rpow_mul hY.le]
    have r2 : (X ^ (2 - b) * Y ^ b * K) ^ (1 - θ) =
        X ^ ((2 - b) * (1 - θ)) * Y ^ (b * (1 - θ)) * K ^ (1 - θ) := by
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hX.le _) (Real.rpow_nonneg hY.le _)) hK,
        Real.mul_rpow (Real.rpow_nonneg hX.le _) (Real.rpow_nonneg hY.le _),
        ← Real.rpow_mul hX.le, ← Real.rpow_mul hY.le]
    rw [r1, r2, e1, e2]
    linear_combination (-(X ^ ((2 - a) * θ) * X ^ ((2 - b) * (1 - θ)) * Y ^ (a * θ) *
      Y ^ (b * (1 - θ)))) * e3

theorem holder2 {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (A B : ℝ) (hA : ∑ i ∈ s, x i ≤ A)
    (hB : ∑ i ∈ s, y i ≤ B) :
    ∑ i ∈ s, x i ^ θ * y i ^ (1 - θ) ≤ A ^ θ * B ^ (1 - θ) := by
  have hA0 : 0 ≤ A := le_trans (Finset.sum_nonneg fun i _ => hx i) hA
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun i _ => hy i) hB
  have hR : 0 ≤ A ^ θ * B ^ (1 - θ) :=
    mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _)
  rcases hA0.eq_or_lt with hA' | hA'
  · have hz : ∀ i ∈ s, x i = 0 := by
      intro i hi
      have h := Finset.single_le_sum (fun j _ => hx j) hi
      linarith [hx i]
    have e : ∑ i ∈ s, x i ^ θ * y i ^ (1 - θ) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hz i hi, Real.zero_rpow h0.ne', zero_mul]
    rw [e]; exact hR
  rcases hB0.eq_or_lt with hB' | hB'
  · have hz : ∀ i ∈ s, y i = 0 := by
      intro i hi
      have h := Finset.single_le_sum (fun j _ => hy j) hi
      linarith [hy i]
    have e : ∑ i ∈ s, x i ^ θ * y i ^ (1 - θ) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hz i hi, Real.zero_rpow (sub_pos.mpr h1).ne', mul_zero]
    rw [e]; exact hR
  have hAθ : 0 < A ^ θ := Real.rpow_pos_of_pos hA' _
  have hBθ : 0 < B ^ (1 - θ) := Real.rpow_pos_of_pos hB' _
  have key : ∀ i ∈ s, x i ^ θ * y i ^ (1 - θ) ≤
      A ^ θ * B ^ (1 - θ) * (θ * (x i / A) + (1 - θ) * (y i / B)) := by
    intro i _
    have hw := Real.geom_mean_le_arith_mean2_weighted h0.le (sub_nonneg.mpr h1.le)
      (div_nonneg (hx i) hA'.le) (div_nonneg (hy i) hB'.le) (by ring)
    rw [Real.div_rpow (hx i) hA'.le, Real.div_rpow (hy i) hB'.le] at hw
    have h2 := mul_le_mul_of_nonneg_left hw hR
    have e : A ^ θ * B ^ (1 - θ) * (x i ^ θ / A ^ θ * (y i ^ (1 - θ) / B ^ (1 - θ))) =
        x i ^ θ * y i ^ (1 - θ) := by
      field_simp
    rw [e] at h2
    exact h2
  have ha : (∑ i ∈ s, x i) / A ≤ 1 := (div_le_one hA').mpr hA
  have hb : (∑ i ∈ s, y i) / B ≤ 1 := (div_le_one hB').mpr hB
  calc ∑ i ∈ s, x i ^ θ * y i ^ (1 - θ)
      ≤ ∑ i ∈ s, A ^ θ * B ^ (1 - θ) * (θ * (x i / A) + (1 - θ) * (y i / B)) :=
        Finset.sum_le_sum key
    _ = A ^ θ * B ^ (1 - θ) * (θ * ((∑ i ∈ s, x i) / A) + (1 - θ) * ((∑ i ∈ s, y i) / B)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_div, Finset.sum_div]
    _ ≤ A ^ θ * B ^ (1 - θ) * (θ * 1 + (1 - θ) * 1) := by
        apply mul_le_mul_of_nonneg_left _ hR
        have u1 := mul_le_mul_of_nonneg_left ha h0.le
        have u2 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h1.le)
        linarith
    _ = A ^ θ * B ^ (1 - θ) := by ring

theorem part1 (n : ℕ) (a C : ℝ) : bound n a C ↔ bound n (2 - a) C := by
  constructor
  · intro h p hp t ht
    rw [sum_swap]; exact h p hp t ht
  · intro h p hp t ht
    rw [← sum_swap]; exact h p hp t ht

theorem part2 (n : ℕ) (a b θ C D : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : bound n a C) (hb : bound n b D) :
    bound n (θ * a + (1 - θ) * b) (C ^ θ * D ^ (1 - θ)) := by
  intro p hp t ht
  have hT : 0 ≤ ∑ i, (t i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := holder2 Finset.univ (fun ij => term p t a ij) (fun ij => term p t b ij)
    (term_nonneg p hp t ht a) (term_nonneg p hp t ht b) θ h0 h1 _ _ (ha p hp t ht) (hb p hp t ht)
  have e : ∑ ij, term p t (θ * a + (1 - θ) * b) ij =
      ∑ ij, term p t a ij ^ θ * term p t b ij ^ (1 - θ) :=
    Finset.sum_congr rfl fun ij _ => term_interp p hp t ht a b θ h0 h1 ij
  rw [e]
  refine h.trans (le_of_eq ?_)
  have hs : θ + (1 - θ) = 1 := by ring
  have eT : (∑ i, (t i) ^ 2) ^ θ * (∑ i, (t i) ^ 2) ^ (1 - θ) = ∑ i, (t i) ^ 2 := by
    rw [← Real.rpow_add_of_nonneg hT h0.le (by linarith), hs, Real.rpow_one]
  rw [Real.mul_rpow hC hT, Real.mul_rpow hD hT]
  linear_combination (C ^ θ * D ^ (1 - θ)) * eT

theorem part3 (n : ℕ) (a b C : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hC : 0 ≤ C)
    (h : bound n a C) : bound n b C := by
  rcases hab.eq_or_lt with e | hlt
  · rw [← e]; exact h
  have ha1 : a < 1 := lt_of_lt_of_le hlt hb1
  have hden : 0 < 2 - 2 * a := by linarith
  have h0 : 0 < (2 - a - b) / (2 - 2 * a) := div_pos (by linarith) hden
  have h1 : (2 - a - b) / (2 - 2 * a) < 1 := by rw [div_lt_one hden]; linarith
  have h2 := part2 n a (2 - a) ((2 - a - b) / (2 - 2 * a)) C C h0 h1 hC hC h ((part1 n a C).mp h)
  have e1 : (2 - a - b) / (2 - 2 * a) * a + (1 - (2 - a - b) / (2 - 2 * a)) * (2 - a) = b := by
    have hθ : (2 - a - b) / (2 - 2 * a) * (2 - 2 * a) = 2 - a - b :=
      div_mul_cancel₀ _ hden.ne'
    linear_combination (-1 : ℝ) * hθ
  have hs : (2 - a - b) / (2 - 2 * a) + (1 - (2 - a - b) / (2 - 2 * a)) = 1 := by ring
  have e2 : C ^ ((2 - a - b) / (2 - 2 * a)) * C ^ (1 - (2 - a - b) / (2 - 2 * a)) = C := by
    rw [← Real.rpow_add_of_nonneg hC h0.le (by linarith), hs, Real.rpow_one]
  rw [e1, e2] at h2
  exact h2

end B22

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_14950.main := by
  intro n
  exact ⟨fun a C => B22.part1 n a C,
    fun a b θ C D h0 h1 hC hD ha hb => B22.part2 n a b θ C D h0 h1 hC hD ha hb,
    fun a b C ha0 hab hb1 hC h => B22.part3 n a b C ha0 hab hb1 hC h⟩
