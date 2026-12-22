import OMAStatements.S_mo_158286
import Mathlib


namespace OMA.S_mo_158286.Proof

open OMA.S_mo_158286 MvPolynomial

/-! Own proof of mo-158286 (lane D143). -/

section Gen
variable {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)

/-- The exponent vector with entries `p, q` at positions `i, i+1`. -/
noncomputable def upd (d : Fin n →₀ ℕ) (p q : ℕ) : Fin n →₀ ℕ :=
  (d.update i p).update ⟨i.val + 1, hi⟩ q

theorem ij_ne : i ≠ ⟨i.val + 1, hi⟩ := by
  intro h
  have := congrArg Fin.val h
  simp at this

theorem upd_apply (d : Fin n →₀ ℕ) (p q : ℕ) (k : Fin n) :
    upd i hi d p q k = if k = ⟨i.val + 1, hi⟩ then q else if k = i then p else d k := by
  unfold upd
  rw [Finsupp.update_apply, Finsupp.update_apply]

theorem upd_self (d : Fin n →₀ ℕ) : upd i hi d (d i) (d ⟨i.val + 1, hi⟩) = d := by
  ext k
  rw [upd_apply]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rfl

theorem X_i_mul (d : Fin n →₀ ℕ) (p q : ℕ) :
    X i * monomial (upd i hi d p q) (1 : ℤ) = monomial (upd i hi d (p + 1) q) 1 := by
  have he : Finsupp.single i 1 + upd i hi d p q = upd i hi d (p + 1) q := by
    ext k
    rw [Finsupp.add_apply, upd_apply, upd_apply, Finsupp.single_apply]
    by_cases h1 : k = ⟨i.val + 1, hi⟩
    · have h2 : i ≠ k := by rw [h1]; exact ij_ne i hi
      simp only [if_pos h1, if_neg h2] <;> omega
    · by_cases h3 : k = i
      · simp only [if_neg h1, if_pos h3, if_pos h3.symm] <;> omega
      · have h4 : i ≠ k := fun h => h3 h.symm
        simp only [if_neg h1, if_neg h3, if_neg h4] <;> omega
  rw [X, monomial_mul, one_mul, he]

theorem X_j_mul (d : Fin n →₀ ℕ) (p q : ℕ) :
    X ⟨i.val + 1, hi⟩ * monomial (upd i hi d p q) (1 : ℤ) = monomial (upd i hi d p (q + 1)) 1 := by
  have he : Finsupp.single ⟨i.val + 1, hi⟩ 1 + upd i hi d p q = upd i hi d p (q + 1) := by
    ext k
    rw [Finsupp.add_apply, upd_apply, upd_apply, Finsupp.single_apply]
    by_cases h1 : k = ⟨i.val + 1, hi⟩
    · simp only [if_pos h1, if_pos h1.symm] <;> omega
    · have h2 : (⟨i.val + 1, hi⟩ : Fin n) ≠ k := fun h => h1 h.symm
      by_cases h3 : k = i
      · simp only [if_neg h1, if_pos h3, if_neg h2] <;> omega
      · simp only [if_neg h1, if_neg h3, if_neg h2] <;> omega
  rw [X, monomial_mul, one_mul, he]

theorem rename_mono (d : Fin n →₀ ℕ) :
    actAdj i hi (monomial d (1 : ℤ)) = monomial (upd i hi d (d ⟨i.val + 1, hi⟩) (d i)) 1 := by
  unfold actAdj
  rw [rename_monomial]
  have he : Finsupp.mapDomain (swapAdj i hi) d = upd i hi d (d ⟨i.val + 1, hi⟩) (d i) := by
    ext k
    have hk : (d.mapDomain (swapAdj i hi)) k = d (swapAdj i hi k) := by
      have h := Finsupp.mapDomain_apply (swapAdj i hi).injective d (swapAdj i hi k)
      rw [show (swapAdj i hi) ((swapAdj i hi) k) = k from Equiv.swap_apply_self _ _ _] at h
      exact h
    rw [hk, upd_apply]
    unfold swapAdj
    split_ifs with h1 h2
    · rw [h1, Equiv.swap_apply_right]
    · rw [h2, Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
  rw [he]

theorem fund_mono (d : Fin n →₀ ℕ) :
    (X i - X ⟨i.val + 1, hi⟩) * dividedDiffMonomial i hi d =
      monomial d (1 : ℤ) - actAdj i hi (monomial d 1) := by
  rw [rename_mono]
  have e1 : monomial d (1 : ℤ) = monomial (upd i hi d (d i) (d ⟨i.val + 1, hi⟩)) 1 := by
    rw [upd_self]
  rw [e1]
  generalize ha : d i = a
  generalize hb : d ⟨i.val + 1, hi⟩ = b
  have hdm : dividedDiffMonomial i hi d =
      if b < a then ∑ r ∈ Finset.range (a - b), monomial (upd i hi d (a - 1 - r) (b + r)) (1 : ℤ)
      else if a < b then - ∑ r ∈ Finset.range (b - a),
        monomial (upd i hi d (a + r) (b - 1 - r)) (1 : ℤ)
      else 0 := by
    unfold dividedDiffMonomial upd
    simp only [ha, hb]
  rw [hdm]
  split_ifs with h1 h2
  · rw [Finset.mul_sum]
    have hs : ∀ r ∈ Finset.range (a - b),
        (X i - X ⟨i.val + 1, hi⟩) * monomial (upd i hi d (a - 1 - r) (b + r)) (1 : ℤ) =
          monomial (upd i hi d (a - r) (b + r)) 1 - monomial (upd i hi d (a - (r + 1)) (b + (r + 1))) 1 := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [sub_mul, X_i_mul, X_j_mul, show a - 1 - r + 1 = a - r by omega,
        show a - 1 - r = a - (r + 1) by omega, show b + r + 1 = b + (r + 1) by omega]
    rw [Finset.sum_congr rfl hs, Finset.sum_range_sub' (fun r => monomial (upd i hi d (a - r) (b + r)) (1 : ℤ))]
    simp only [Nat.sub_zero, Nat.add_zero]
    rw [show a - (a - b) = b by omega, show b + (a - b) = a by omega]
  · rw [mul_neg, Finset.mul_sum]
    have hs : ∀ r ∈ Finset.range (b - a),
        (X i - X ⟨i.val + 1, hi⟩) * monomial (upd i hi d (a + r) (b - 1 - r)) (1 : ℤ) =
          monomial (upd i hi d (a + (r + 1)) (b - (r + 1))) 1 - monomial (upd i hi d (a + r) (b - r)) 1 := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [sub_mul, X_i_mul, X_j_mul, show b - 1 - r + 1 = b - r by omega,
        show a + r + 1 = a + (r + 1) by omega, show b - 1 - r = b - (r + 1) by omega]
    rw [Finset.sum_congr rfl hs, Finset.sum_range_sub (fun r => monomial (upd i hi d (a + r) (b - r)) (1 : ℤ))]
    simp only [Nat.sub_zero, Nat.add_zero, neg_sub]
    rw [show a + (b - a) = b by omega, show b - (b - a) = a by omega]
  · have hab : a = b := by omega
    subst hab
    rw [mul_zero, sub_self]

theorem fund (f : MvPolynomial (Fin n) ℤ) :
    (X i - X ⟨i.val + 1, hi⟩) * dividedDiff i hi f = f - actAdj i hi f := by
  unfold dividedDiff
  conv_rhs => rw [← support_sum_monomial_coeff f]
  rw [Finset.mul_sum]
  unfold actAdj
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  have e : ∀ c : ℤ, (C c : MvPolynomial (Fin n) ℤ) * rename (swapAdj i hi) (monomial d 1) =
      rename (swapAdj i hi) (monomial d c) := by
    intro c
    rw [rename_monomial, rename_monomial, C_mul_monomial, mul_one]
  rw [mul_left_comm, fund_mono, mul_sub]
  unfold actAdj
  rw [e, C_mul_monomial, mul_one]

theorem D_ne : (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  exact ij_ne i hi (X_injective h)

theorem dd_char (f P : MvPolynomial (Fin n) ℤ)
    (h : (X i - X ⟨i.val + 1, hi⟩) * P = f - actAdj i hi f) : dividedDiff i hi f = P := by
  apply mul_left_cancel₀ (D_ne i hi)
  rw [fund, h]

theorem act_act (f : MvPolynomial (Fin n) ℤ) : actAdj i hi (actAdj i hi f) = f := by
  unfold actAdj
  rw [rename_rename]
  have : (swapAdj i hi) ∘ (swapAdj i hi) = id := by
    funext k
    exact Equiv.swap_apply_self _ _ _
  rw [this, rename_id_apply]

theorem act_D : actAdj i hi (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) =
    X ⟨i.val + 1, hi⟩ - X i := by
  unfold actAdj swapAdj
  rw [map_sub, rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem act_mul (f g : MvPolynomial (Fin n) ℤ) : actAdj i hi (f * g) = actAdj i hi f * actAdj i hi g := by
  unfold actAdj
  rw [map_mul]

theorem act_sub (f g : MvPolynomial (Fin n) ℤ) : actAdj i hi (f - g) = actAdj i hi f - actAdj i hi g := by
  unfold actAdj
  rw [map_sub]

theorem act_dd (f : MvPolynomial (Fin n) ℤ) : actAdj i hi (dividedDiff i hi f) = dividedDiff i hi f := by
  apply mul_left_cancel₀ (D_ne i hi)
  have h1 := congrArg (actAdj i hi) (fund i hi f)
  rw [act_mul, act_D, act_sub, act_act] at h1
  rw [fund]
  linear_combination -h1

end Gen

section Rel
variable {n : ℕ}

theorem kernel (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi f = 0 ↔ actAdj i hi f = f := by
  constructor
  · intro h
    have h1 := fund i hi f
    rw [h, mul_zero] at h1
    exact (sub_eq_zero.mp h1.symm).symm
  · intro h
    apply mul_left_cancel₀ (D_ne i hi)
    rw [fund, h, sub_self, mul_zero]

theorem nil (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi (dividedDiff i hi f) = 0 :=
  (kernel i hi _).mpr (act_dd i hi f)

theorem leib (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi (f * g) =
      dividedDiff i hi f * g + actAdj i hi f * dividedDiff i hi g := by
  apply mul_left_cancel₀ (D_ne i hi)
  rw [fund, act_mul]
  have h1 := fund i hi f
  have h2 := fund i hi g
  linear_combination (-g) * h1 + (-(actAdj i hi f)) * h2

theorem pull (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ) (h : actAdj i hi f = f) :
    dividedDiff i hi (f * g) = f * dividedDiff i hi g := by
  rw [leib, (kernel i hi f).mpr h, h, zero_mul, zero_add]

theorem act_X (i : Fin n) (hi : i.val + 1 < n) (k : Fin n) :
    actAdj i hi (X k) = X (swapAdj i hi k) := by
  unfold actAdj
  rw [rename_X]

theorem swap_far (i k : Fin n) (hi : i.val + 1 < n) (h1 : k.val ≠ i.val) (h2 : k.val ≠ i.val + 1) :
    swapAdj i hi k = k := by
  unfold swapAdj
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; exact h1 (congrArg Fin.val h)
  · intro h; exact h2 (congrArg Fin.val h)

theorem sw_val (i : Fin n) (hi : i.val + 1 < n) (x : Fin n) :
    (swapAdj i hi x).val =
      if x.val = i.val then i.val + 1 else if x.val = i.val + 1 then i.val else x.val := by
  unfold swapAdj
  by_cases h1 : x = i
  · subst h1
    rw [Equiv.swap_apply_left]
    simp
  · by_cases h2 : x = ⟨i.val + 1, hi⟩
    · subst h2
      rw [Equiv.swap_apply_right]
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have h1' : x.val ≠ i.val := fun h => h1 (Fin.ext h)
      have h2' : x.val ≠ i.val + 1 := fun h => h2 (Fin.ext h)
      simp [h1', h2']

theorem act_comm (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n) (hij : i.val + 1 < j.val)
    (f : MvPolynomial (Fin n) ℤ) : actAdj i hi (actAdj j hj f) = actAdj j hj (actAdj i hi f) := by
  unfold actAdj
  simp only [rename_rename]
  refine congrArg (fun g => rename g f) ?_
  funext x
  apply Fin.ext
  simp only [Function.comp_apply, sw_val]
  split_ifs <;> omega

theorem act_braid (i : Fin n) (hi1 : i.val + 1 < n) (hi2 : i.val + 2 < n) (f : MvPolynomial (Fin n) ℤ) :
    actAdj i hi1 (actAdj ⟨i.val + 1, hi1⟩ hi2 (actAdj i hi1 f)) =
      actAdj ⟨i.val + 1, hi1⟩ hi2 (actAdj i hi1 (actAdj ⟨i.val + 1, hi1⟩ hi2 f)) := by
  unfold actAdj
  simp only [rename_rename]
  refine congrArg (fun g => rename g f) ?_
  funext x
  apply Fin.ext
  simp only [Function.comp_apply, sw_val, Fin.val_mk]
  split_ifs <;> omega

theorem far_comm (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n) (hij : i.val + 1 < j.val)
    (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi (dividedDiff j hj f) = dividedDiff j hj (dividedDiff i hi f) := by
  have hDj : actAdj i hi (X j - X ⟨j.val + 1, hj⟩ : MvPolynomial (Fin n) ℤ) =
      X j - X ⟨j.val + 1, hj⟩ := by
    rw [act_sub, act_X, act_X, swap_far i j hi (by first | omega | (simp only [Fin.val_mk]; omega) | simp) (by first | omega | (simp only [Fin.val_mk]; omega) | simp),
      swap_far i ⟨j.val + 1, hj⟩ hi (by first | omega | (simp only [Fin.val_mk]; omega) | simp) (by first | omega | (simp only [Fin.val_mk]; omega) | simp)]
  have hDi : actAdj j hj (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) =
      X i - X ⟨i.val + 1, hi⟩ := by
    rw [act_sub, act_X, act_X, swap_far j i hj (by first | omega | (simp only [Fin.val_mk]; omega) | simp) (by first | omega | (simp only [Fin.val_mk]; omega) | simp),
      swap_far j ⟨i.val + 1, hi⟩ hj (by first | omega | (simp only [Fin.val_mk]; omega) | simp) (by first | omega | (simp only [Fin.val_mk]; omega) | simp)]
  have e4 : actAdj i hi (dividedDiff j hj f) = dividedDiff j hj (actAdj i hi f) := by
    apply mul_left_cancel₀ (D_ne j hj)
    have h := congrArg (actAdj i hi) (fund j hj f)
    rw [act_mul, hDj, act_sub, act_comm i j hi hj hij] at h
    rw [h, fund]
  have e8 : actAdj j hj (dividedDiff i hi f) = dividedDiff i hi (actAdj j hj f) := by
    apply mul_left_cancel₀ (D_ne i hi)
    have h := congrArg (actAdj j hj) (fund i hi f)
    rw [act_mul, hDi, act_sub, ← act_comm i j hi hj hij] at h
    rw [h, fund]
  apply mul_left_cancel₀ (mul_ne_zero (D_ne i hi) (D_ne j hj))
  have e1 := fund i hi (dividedDiff j hj f)
  have e2 := fund j hj f
  have e3 := fund j hj (actAdj i hi f)
  have e5 := fund j hj (dividedDiff i hi f)
  have e6 := fund i hi f
  have e7 := fund i hi (actAdj j hj f)
  have e9 := act_comm i j hi hj hij f
  linear_combination (X j - X ⟨j.val + 1, hj⟩) * e1 + e2 - (X j - X ⟨j.val + 1, hj⟩) * e4 - e3 -
    (X i - X ⟨i.val + 1, hi⟩) * e5 - e6 + (X i - X ⟨i.val + 1, hi⟩) * e8 + e7 - e9



theorem braid (i : Fin n) (hi1 : i.val + 1 < n) (hi2 : i.val + 2 < n) (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi1 (dividedDiff ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1 f)) =
      dividedDiff ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1
        (dividedDiff ⟨i.val + 1, hi1⟩ hi2 f)) := by
  have sj1 : swapAdj i hi1 ⟨i.val + 1, hi1⟩ = i := Equiv.swap_apply_right _ _
  have si1 : swapAdj i hi1 i = ⟨i.val + 1, hi1⟩ := Equiv.swap_apply_left _ _
  have sk1 : swapAdj i hi1 ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩ =
      ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩ :=
    swap_far i _ hi1 (by first | omega | (simp only [Fin.val_mk]; omega) | simp) (by first | omega | (simp only [Fin.val_mk]; omega) | simp)
  have sj2 : swapAdj ⟨i.val + 1, hi1⟩ hi2 ⟨i.val + 1, hi1⟩ =
      ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩ := Equiv.swap_apply_left _ _
  have sk2 : swapAdj ⟨i.val + 1, hi1⟩ hi2 ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩ =
      ⟨i.val + 1, hi1⟩ := Equiv.swap_apply_right _ _
  have si2 : swapAdj ⟨i.val + 1, hi1⟩ hi2 i = i :=
    swap_far _ i hi2 (by first | omega | (simp only [Fin.val_mk]; omega) | simp) (by first | omega | (simp only [Fin.val_mk]; omega) | simp)
  have aB : actAdj i hi1 (X ⟨i.val + 1, hi1⟩ - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩ :
      MvPolynomial (Fin n) ℤ) = X i - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩ := by
    rw [act_sub, act_X, act_X, sj1, sk1]
  have aC : actAdj i hi1 (X i - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩ :
      MvPolynomial (Fin n) ℤ) = X ⟨i.val + 1, hi1⟩ - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩ := by
    rw [act_sub, act_X, act_X, si1, sk1]
  have bA : actAdj ⟨i.val + 1, hi1⟩ hi2 (X i - X ⟨i.val + 1, hi1⟩ :
      MvPolynomial (Fin n) ℤ) = X i - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩ := by
    rw [act_sub, act_X, act_X, si2, sj2]
  have bC : actAdj ⟨i.val + 1, hi1⟩ hi2 (X i - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩ :
      MvPolynomial (Fin n) ℤ) = X i - X ⟨i.val + 1, hi1⟩ := by
    rw [act_sub, act_X, act_X, si2, sk2]
  have hA := D_ne i hi1
  have hB := D_ne ⟨i.val + 1, hi1⟩ hi2
  have hC : (X i - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩ : MvPolynomial (Fin n) ℤ) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have h2 := congrArg Fin.val (X_injective h)
    have h3 : i.val = i.val + 1 + 1 := h2
    omega
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hA hC) hB)
  -- left side
  have E1 := fund i hi1 (dividedDiff ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1 f))
  have E2 := fund ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1 f)
  have E3 := fund i hi1 f
  have E4 := congrArg (actAdj i hi1) E2
  rw [act_mul, aB, act_sub] at E4
  have E5 := act_dd i hi1 f
  have E6 := congrArg (actAdj ⟨i.val + 1, hi1⟩ hi2) E3
  rw [act_mul, bA, act_sub] at E6
  have E7 := congrArg (actAdj i hi1) E6
  rw [act_mul, aC, act_sub] at E7
  -- right side
  have F1 := fund ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1 (dividedDiff ⟨i.val + 1, hi1⟩ hi2 f))
  have F2 := fund i hi1 (dividedDiff ⟨i.val + 1, hi1⟩ hi2 f)
  have F3 := fund ⟨i.val + 1, hi1⟩ hi2 f
  have F4 := congrArg (actAdj ⟨i.val + 1, hi1⟩ hi2) F2
  rw [act_mul, bA, act_sub] at F4
  have F5 := act_dd ⟨i.val + 1, hi1⟩ hi2 f
  have F6 := congrArg (actAdj i hi1) F3
  rw [act_mul, aB, act_sub] at F6
  have F7 := congrArg (actAdj ⟨i.val + 1, hi1⟩ hi2) F6
  rw [act_mul, bC, act_sub] at F7
  have P := act_braid i hi1 hi2 f
  linear_combination
    ((X i - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩) *
        (X ⟨i.val + 1, hi1⟩ - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩)) * E1 +
      (X i - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩) * E2 -
      (X ⟨i.val + 1, hi1⟩ - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩) * E4 -
      (X ⟨i.val + 1, hi1⟩ - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩) * E5 + E3 - E6 + E7 -
      (((X i - X ⟨i.val + 1, hi1⟩) * (X i - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩)) * F1 +
        (X i - X ⟨(⟨i.val + 1, hi1⟩ : Fin n).val + 1, hi2⟩) * F2 -
        (X i - X ⟨i.val + 1, hi1⟩) * F4 - (X i - X ⟨i.val + 1, hi1⟩) * F5 + F3 - F6 + F7) - P

end Rel

section Conc

def t40 (x : Fin 4) : Fin 4 := if x = 0 then 1 else if x = 1 then 0 else x
def t41 (x : Fin 4) : Fin 4 := if x = 1 then 2 else if x = 2 then 1 else x
def t42 (x : Fin 4) : Fin 4 := if x = 2 then 3 else if x = 3 then 2 else x
def t30 (x : Fin 3) : Fin 3 := if x = 0 then 1 else if x = 1 then 0 else x
def t31 (x : Fin 3) : Fin 3 := if x = 1 then 2 else if x = 2 then 1 else x
theorem t40_0 : t40 0 = 1 := by decide
theorem t40_1 : t40 1 = 0 := by decide
theorem t40_2 : t40 2 = 2 := by decide
theorem t40_3 : t40 3 = 3 := by decide
theorem t41_0 : t41 0 = 0 := by decide
theorem t41_1 : t41 1 = 2 := by decide
theorem t41_2 : t41 2 = 1 := by decide
theorem t41_3 : t41 3 = 3 := by decide
theorem t42_0 : t42 0 = 0 := by decide
theorem t42_1 : t42 1 = 1 := by decide
theorem t42_2 : t42 2 = 3 := by decide
theorem t42_3 : t42 3 = 2 := by decide
theorem t30_0 : t30 0 = 1 := by decide
theorem t30_1 : t30 1 = 0 := by decide
theorem t30_2 : t30 2 = 2 := by decide
theorem t31_0 : t31 0 = 0 := by decide
theorem t31_1 : t31 1 = 2 := by decide
theorem t31_2 : t31 2 = 1 := by decide

theorem sw (m : ℕ) (i : Fin m) (hi : i.val + 1 < m) (x : Fin m) :
    swapAdj i hi x = if x = i then ⟨i.val + 1, hi⟩ else if x = ⟨i.val + 1, hi⟩ then i else x := by
  unfold swapAdj
  rw [Equiv.swap_apply_def]

theorem dd40 (f P : MvPolynomial (Fin 4) ℤ)
    (h : (X 0 - X 1) * P = f - rename t40 f) : d4_0 f = P := by
  unfold d4_0
  apply dd_char
  have e : (⇑(swapAdj (0 : Fin 4) (by decide)) : Fin 4 → Fin 4) = t40 := by
    funext x
    first | (rw [sw]; rfl) | (revert x; decide)
  unfold actAdj
  rw [e]
  exact h

theorem dd41 (f P : MvPolynomial (Fin 4) ℤ)
    (h : (X 1 - X 2) * P = f - rename t41 f) : d4_1 f = P := by
  unfold d4_1
  apply dd_char
  have e : (⇑(swapAdj (1 : Fin 4) (by decide)) : Fin 4 → Fin 4) = t41 := by
    funext x
    first | (rw [sw]; rfl) | (revert x; decide)
  unfold actAdj
  rw [e]
  exact h

theorem dd42 (f P : MvPolynomial (Fin 4) ℤ)
    (h : (X 2 - X 3) * P = f - rename t42 f) : d4_2 f = P := by
  unfold d4_2
  apply dd_char
  have e : (⇑(swapAdj (2 : Fin 4) (by decide)) : Fin 4 → Fin 4) = t42 := by
    funext x
    first | (rw [sw]; rfl) | (revert x; decide)
  unfold actAdj
  rw [e]
  exact h

theorem dd30 (f P : MvPolynomial (Fin 3) ℤ)
    (h : (X 0 - X 1) * P = f - rename t30 f) : d3_0 f = P := by
  unfold d3_0
  apply dd_char
  have e : (⇑(swapAdj (0 : Fin 3) (by decide)) : Fin 3 → Fin 3) = t30 := by
    funext x
    first | (rw [sw]; rfl) | (revert x; decide)
  unfold actAdj
  rw [e]
  exact h

theorem dd31 (f P : MvPolynomial (Fin 3) ℤ)
    (h : (X 1 - X 2) * P = f - rename t31 f) : d3_1 f = P := by
  unfold d3_1
  apply dd_char
  have e : (⇑(swapAdj (1 : Fin 3) (by decide)) : Fin 3 → Fin 3) = t31 := by
    funext x
    first | (rw [sw]; rfl) | (revert x; decide)
  unfold actAdj
  rw [e]
  exact h

theorem vA : d4_0 staircase4 = X 0 ^ 2 * X 1 ^ 2 * X 2 := by
  apply dd40; unfold staircase4; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t40_0, t40_1, t40_2, t40_3]; ring
theorem vB : d4_1 staircase4 = X 0 ^ 3 * X 1 * X 2 := by
  apply dd41; unfold staircase4; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t41_0, t41_1, t41_2, t41_3]; ring
theorem v3241 : S4_3241 = X 0 ^ 2 * X 1 * X 2 := by
  unfold S4_3241; rw [vA]; apply dd41; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t41_0, t41_1, t41_2, t41_3]; ring
theorem v3412 : S4_3412 = X 0 ^ 2 * X 1 ^ 2 := by
  unfold S4_3412; rw [vA]; apply dd42; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t42_0, t42_1, t42_2, t42_3]; ring
theorem v4213 : S4_4213 = X 0 ^ 3 * X 1 := by
  unfold S4_4213; rw [vB]; apply dd42; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t42_0, t42_1, t42_2, t42_3]; ring
theorem v3214 : S4_3214 = X 0 ^ 2 * X 1 := by
  unfold S4_3214; rw [v3241]; apply dd42; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t42_0, t42_1, t42_2, t42_3]; ring
theorem v2341 : S4_2341 = X 0 * X 1 * X 2 := by
  unfold S4_2341; rw [v3241]; apply dd40; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t40_0, t40_1, t40_2, t40_3]; ring
theorem vC : d4_0 (d4_1 staircase4) = X 0 ^ 2 * X 1 * X 2 + X 0 * X 1 ^ 2 * X 2 := by
  rw [vB]; apply dd40; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t40_0, t40_1, t40_2, t40_3]; ring
theorem v2413 : S4_2413 = X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 := by
  unfold S4_2413; rw [vC]; apply dd42; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t42_0, t42_1, t42_2, t42_3]; ring
theorem v3142 : S4_3142 = X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 := by
  unfold S4_3142; rw [v3412]; apply dd41; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t41_0, t41_1, t41_2, t41_3]; ring
theorem v4123 : S4_4123 = X 0 ^ 3 := by
  unfold S4_4123; rw [v4213]; apply dd41; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t41_0, t41_1, t41_2, t41_3]; ring
theorem v2314 : S4_2314 = X 0 * X 1 := by
  unfold S4_2314; rw [v3214]; apply dd40; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t40_0, t40_1, t40_2, t40_3]; ring
theorem v3124 : S4_3124 = X 0 ^ 2 := by
  unfold S4_3124; rw [v3214]; apply dd41; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t41_0, t41_1, t41_2, t41_3]; ring
theorem v1423 : S4_1423 = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 := by
  unfold S4_1423; rw [v4123]; apply dd40; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t40_0, t40_1, t40_2, t40_3]; ring
theorem v2143 : S4_2143 = X 0 ^ 2 + X 0 * X 1 + X 0 * X 2 := by
  unfold S4_2143; rw [v2413]; apply dd41; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t41_0, t41_1, t41_2, t41_3]; ring
theorem v1324 : S4_1324 = X 0 + X 1 := by
  unfold S4_1324; rw [v3124]; apply dd40; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t40_0, t40_1, t40_2, t40_3]; ring
theorem v2134 : S4_2134 = X 0 := by
  unfold S4_2134; rw [v2314]; apply dd41; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t41_0, t41_1, t41_2, t41_3]; ring

theorem w231 : S3_231 = X 0 * X 1 := by
  unfold S3_231 S3_321 staircase3; apply dd30; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t30_0, t30_1, t30_2]; ring
theorem w312 : S3_312 = X 0 ^ 2 := by
  unfold S3_312 S3_321 staircase3; apply dd31; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t31_0, t31_1, t31_2]; ring
theorem w213 : S3_213 = X 0 := by
  unfold S3_213; rw [w231]; apply dd31; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t31_0, t31_1, t31_2]; ring
theorem w132 : S3_132 = X 0 + X 1 := by
  unfold S3_132; rw [w312]; apply dd30; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t30_0, t30_1, t30_2]; ring
theorem w123 : S3_123 = 1 := by
  unfold S3_123; rw [w213]; apply dd30; simp only [map_mul, map_pow, map_add, map_sub, map_one, rename_X, t30_0, t30_1, t30_2]; ring

theorem part2 :
    (S4_2134 * S4_1324 = S4_2314 + S4_3124 ∧
     S4_1324 * S4_1324 = S4_1423 + S4_2314 ∧
     S4_1324 * S4_2143 = S4_2341 + S4_2413 + S4_3142 + S4_4123 ∧
     S4_2143 * S4_2314 = S4_3241 + S4_3412 + S4_4213) := by
  rw [v2134, v1324, v2314, v3124, v1423, v2143, v2341, v2413, v3142, v4123, v3241, v3412, v4213]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem part3 : ∀ c₁ c₂ c₃ c₄ c₅ c₆ : ℤ,
      MvPolynomial.C c₁ * S3_123 + MvPolynomial.C c₂ * S3_213 +
      MvPolynomial.C c₃ * S3_132 + MvPolynomial.C c₄ * S3_231 +
      MvPolynomial.C c₅ * S3_312 + MvPolynomial.C c₆ * S3_321 = 0 →
      c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 ∧ c₆ = 0 := by
  intro c₁ c₂ c₃ c₄ c₅ c₆ h
  rw [w123, w213, w132, w231, w312] at h
  unfold S3_321 staircase3 at h
  have e1 := congrArg (eval ![(0 : ℤ), 0, 0]) h
  have e2 := congrArg (eval ![(1 : ℤ), 0, 0]) h
  have e3 := congrArg (eval ![(-1 : ℤ), 0, 0]) h
  have e4 := congrArg (eval ![(0 : ℤ), 1, 0]) h
  have e5 := congrArg (eval ![(1 : ℤ), 1, 0]) h
  have e6 := congrArg (eval ![(-1 : ℤ), 1, 0]) h
  simp only [map_add, map_mul, map_pow, map_one, map_zero, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at e1 e2 e3 e4 e5 e6
  have f1 : c₁ = 0 := by linear_combination e1
  have f2 : c₁ + c₂ + c₃ + c₅ = 0 := by linear_combination e2
  have f3 : c₁ - c₂ - c₃ + c₅ = 0 := by linear_combination e3
  have f4 : c₁ + c₃ = 0 := by linear_combination e4
  have f5 : c₁ + c₂ + 2 * c₃ + c₄ + c₅ + c₆ = 0 := by linear_combination e5
  have f6 : c₁ - c₂ - c₄ + c₅ + c₆ = 0 := by linear_combination e6
  omega

end Conc

theorem part1 :
    ((∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ),
        (MvPolynomial.X i - MvPolynomial.X ⟨i.val + 1, hi⟩) * dividedDiff i hi f =
          f - actAdj i hi f) ∧
     (∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ),
        dividedDiff i hi f = 0 ↔ actAdj i hi f = f) ∧
     (∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ),
        dividedDiff i hi (dividedDiff i hi f) = 0) ∧
     (∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ),
        dividedDiff i hi (f * g) =
          dividedDiff i hi f * g + actAdj i hi f * dividedDiff i hi g) ∧
     (∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ),
        actAdj i hi f = f → dividedDiff i hi (f * g) = f * dividedDiff i hi g) ∧
     (∀ (n : ℕ) (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n),
        i.val + 1 < j.val →
        ∀ f : MvPolynomial (Fin n) ℤ,
          dividedDiff i hi (dividedDiff j hj f) = dividedDiff j hj (dividedDiff i hi f)) ∧
     (∀ (n : ℕ) (i : Fin n) (hi1 : i.val + 1 < n) (hi2 : i.val + 2 < n)
        (f : MvPolynomial (Fin n) ℤ),
        dividedDiff i hi1 (dividedDiff ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1 f)) =
          dividedDiff ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1
            (dividedDiff ⟨i.val + 1, hi1⟩ hi2 f)))) :=
  ⟨fun _ i hi f => fund i hi f, fun _ i hi f => kernel i hi f, fun _ i hi f => nil i hi f,
    fun _ i hi f g => leib i hi f g, fun _ i hi f g h => pull i hi f g h,
    fun _ i j hi hj hij f => far_comm i j hi hj hij f, fun _ i hi1 hi2 f => braid i hi1 hi2 f⟩

end OMA.S_mo_158286.Proof

theorem OMA.solution : type_of% @OMA.S_mo_158286.main :=
  ⟨OMA.S_mo_158286.Proof.part1, OMA.S_mo_158286.Proof.part2, OMA.S_mo_158286.Proof.part3⟩
