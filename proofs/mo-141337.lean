import OMAStatements.S_mo_141337
import Mathlib

/-!
# Proof of mo-141337 (own work, lane D110)

* Divided differences: everything follows from the characterizing identity
  `(Xᵢ - Xᵢ₊₁) ∂ᵢ P = P - sᵢ P` (a telescoping sum on monomials) by cancelling the
  non-zero-divisor `Xᵢ - Xᵢ₊₁` in the domain `ℤ[x]` (nilpotence, Leibniz rule, far
  commutation, braid relation, Dynkin equivariance).
* Lengths: inversion counting with the reversal bijection; an ascent raises the length by one.
* Schubert polynomials: `∂ᵢ` lowers degrees by one and kills constants, so `∂_{w₀}` of a
  homogeneous product of degree `≠ n(n-1)/2` has zero constant term.
* `S₅`: the reversed reduced word of `w₀` is reached by 20 braid/commutation moves; the
  count `74199` is a convolution of the Mahonian numbers `1,4,9,15,20,22,20,15,9,4,1`.
-/

namespace OMA.S_mo_141337.Proof

open MvPolynomial

section Slots

variable {n : ℕ}

/-- Clear the two slots `i0, i1` of an exponent vector. -/
noncomputable def er (i0 i1 : Fin n) (d : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.update (Finsupp.update d i0 0) i1 0

theorem upd_eq (i0 i1 : Fin n) (h : i0 ≠ i1) (d : Fin n →₀ ℕ) (x y : ℕ) :
    Finsupp.update (Finsupp.update d i0 x) i1 y =
      er i0 i1 d + Finsupp.single i0 x + Finsupp.single i1 y := by
  ext j
  simp only [er, Finsupp.add_apply, Finsupp.update_apply, Finsupp.single_apply]
  by_cases h1 : j = i1
  · subst h1
    simp [h, Ne.symm h]
  · by_cases h0 : j = i0
    · subst h0
      simp [h1, Ne.symm h1]
    · simp [h1, h0, Ne.symm h1, Ne.symm h0]

theorem d_split (i0 i1 : Fin n) (h : i0 ≠ i1) (d : Fin n →₀ ℕ) :
    d = er i0 i1 d + Finsupp.single i0 (d i0) + Finsupp.single i1 (d i1) := by
  ext j
  simp only [er, Finsupp.add_apply, Finsupp.update_apply, Finsupp.single_apply]
  by_cases h1 : j = i1
  · subst h1
    simp [h, Ne.symm h]
  · by_cases h0 : j = i0
    · subst h0
      simp [h1, Ne.symm h1]
    · simp [h1, h0, Ne.symm h1, Ne.symm h0]

theorem mon_eq (e : Fin n →₀ ℕ) (i0 i1 : Fin n) (x y : ℕ) :
    (monomial (e + Finsupp.single i0 x + Finsupp.single i1 y) (1 : ℤ) :
        MvPolynomial (Fin n) ℤ) =
      monomial e 1 * X i0 ^ x * X i1 ^ y := by
  rw [monomial_add_single, monomial_add_single]

theorem er_zero (i0 i1 : Fin n) (d : Fin n →₀ ℕ) (k : Fin n) (hk : k = i0 ∨ k = i1) :
    er i0 i1 d k = 0 := by
  rcases hk with rfl | rfl
  · simp [er, Finsupp.update_apply]
  · simp [er, Finsupp.update_apply]

theorem rename_er (i0 i1 : Fin n) (d : Fin n →₀ ℕ) :
    rename (⇑(Equiv.swap i0 i1)) (monomial (er i0 i1 d) (1 : ℤ)) =
      monomial (er i0 i1 d) 1 := by
  have hmd : Finsupp.mapDomain (⇑(Equiv.swap i0 i1)) (er i0 i1 d) = er i0 i1 d := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    ext j
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]
    by_cases hj : j = i0 ∨ j = i1
    · rw [er_zero i0 i1 d j hj]
      apply er_zero
      rcases hj with rfl | rfl
      · right; exact Equiv.swap_apply_left _ _
      · left; exact Equiv.swap_apply_right _ _
    · push_neg at hj
      rw [Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]
  rw [rename_monomial, hmd]

theorem deg_split (i0 i1 : Fin n) (h : i0 ≠ i1) (d : Fin n →₀ ℕ) :
    d.degree = (er i0 i1 d).degree + d i0 + d i1 := by
  conv_lhs => rw [d_split i0 i1 h d]
  rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]

theorem deg_upd (i0 i1 : Fin n) (h : i0 ≠ i1) (d : Fin n →₀ ℕ) (x y : ℕ) :
    (Finsupp.update (Finsupp.update d i0 x) i1 y).degree = (er i0 i1 d).degree + x + y := by
  rw [upd_eq i0 i1 h, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- The divided difference of a monomial, in the two slots `i0, i1`. -/
noncomputable def body (i0 i1 : Fin n) (d : Fin n →₀ ℕ) : MvPolynomial (Fin n) ℤ :=
  if d i1 < d i0 then
    (Finset.range (d i0 - d i1)).sum fun k =>
      monomial (Finsupp.update (Finsupp.update d i0 (d i0 - 1 - k)) i1 (d i1 + k)) 1
  else if d i0 < d i1 then
    -((Finset.range (d i1 - d i0)).sum fun k =>
      monomial (Finsupp.update (Finsupp.update d i0 (d i1 - 1 - k)) i1 (d i0 + k)) 1)
  else
    0

theorem body_mul (i0 i1 : Fin n) (h : i0 ≠ i1) (d : Fin n →₀ ℕ) :
    (X i0 - X i1 : MvPolynomial (Fin n) ℤ) * body i0 i1 d =
      monomial d 1 - rename (⇑(Equiv.swap i0 i1)) (monomial d 1) := by
  have hd : (monomial d (1 : ℤ) : MvPolynomial (Fin n) ℤ) =
      monomial (er i0 i1 d) 1 * X i0 ^ (d i0) * X i1 ^ (d i1) := by
    conv_lhs => rw [d_split i0 i1 h d]
    exact mon_eq _ _ _ _ _
  have hs : rename (⇑(Equiv.swap i0 i1)) (monomial d (1 : ℤ)) =
      monomial (er i0 i1 d) 1 * X i0 ^ (d i1) * X i1 ^ (d i0) := by
    rw [hd, map_mul, map_mul, map_pow, map_pow, rename_X, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right, rename_er]
    ring
  rw [hs, hd]
  unfold body
  split_ifs with h1 h2
  · rw [Finset.mul_sum]
    have key : ∀ k ∈ Finset.range (d i0 - d i1),
        (X i0 - X i1 : MvPolynomial (Fin n) ℤ) *
            monomial (Finsupp.update (Finsupp.update d i0 (d i0 - 1 - k)) i1 (d i1 + k)) 1 =
          monomial (er i0 i1 d) 1 * X i0 ^ (d i0 - k) * X i1 ^ (d i1 + k) -
            monomial (er i0 i1 d) 1 * X i0 ^ (d i0 - (k + 1)) * X i1 ^ (d i1 + (k + 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [upd_eq i0 i1 h, mon_eq, show d i0 - k = (d i0 - 1 - k) + 1 by omega,
        show d i0 - (k + 1) = d i0 - 1 - k by omega,
        show d i1 + (k + 1) = (d i1 + k) + 1 by omega]
      ring
    rw [Finset.sum_congr rfl key,
      Finset.sum_range_sub' (fun k => monomial (er i0 i1 d) (1 : ℤ) * X i0 ^ (d i0 - k) *
        X i1 ^ (d i1 + k)) (d i0 - d i1)]
    have e1 : d i0 - (d i0 - d i1) = d i1 := by omega
    have e2 : d i1 + (d i0 - d i1) = d i0 := by omega
    simp only [e1, e2, Nat.sub_zero, Nat.add_zero]
  · rw [mul_neg, Finset.mul_sum]
    have key : ∀ k ∈ Finset.range (d i1 - d i0),
        (X i0 - X i1 : MvPolynomial (Fin n) ℤ) *
            monomial (Finsupp.update (Finsupp.update d i0 (d i1 - 1 - k)) i1 (d i0 + k)) 1 =
          monomial (er i0 i1 d) 1 * X i0 ^ (d i1 - k) * X i1 ^ (d i0 + k) -
            monomial (er i0 i1 d) 1 * X i0 ^ (d i1 - (k + 1)) * X i1 ^ (d i0 + (k + 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [upd_eq i0 i1 h, mon_eq, show d i1 - k = (d i1 - 1 - k) + 1 by omega,
        show d i1 - (k + 1) = d i1 - 1 - k by omega,
        show d i0 + (k + 1) = (d i0 + k) + 1 by omega]
      ring
    rw [Finset.sum_congr rfl key,
      Finset.sum_range_sub' (fun k => monomial (er i0 i1 d) (1 : ℤ) * X i0 ^ (d i1 - k) *
        X i1 ^ (d i0 + k)) (d i1 - d i0)]
    have e1 : d i1 - (d i1 - d i0) = d i0 := by omega
    have e2 : d i0 + (d i1 - d i0) = d i1 := by omega
    simp only [e1, e2, Nat.sub_zero, Nat.add_zero]
    ring
  · have e : d i0 = d i1 := by omega
    rw [mul_zero, e, sub_self]

theorem body_hom (i0 i1 : Fin n) (h : i0 ≠ i1) (d : Fin n →₀ ℕ) :
    (body i0 i1 d).IsHomogeneous (d.degree - 1) := by
  have hd := deg_split i0 i1 h d
  unfold body
  split_ifs with h1 h2
  · apply IsHomogeneous.sum
    intro k hk
    rw [Finset.mem_range] at hk
    apply isHomogeneous_monomial
    rw [deg_upd i0 i1 h]
    omega
  · apply IsHomogeneous.neg
    apply IsHomogeneous.sum
    intro k hk
    rw [Finset.mem_range] at hk
    apply isHomogeneous_monomial
    rw [deg_upd i0 i1 h]
    omega
  · apply isHomogeneous_zero

theorem body_zero (i0 i1 : Fin n) (d : Fin n →₀ ℕ) (h0 : d i0 = 0) (h1 : d i1 = 0) :
    body i0 i1 d = 0 := by
  unfold body
  simp [h0, h1]

end Slots

section DD

variable {n : ℕ}

def j0 (i : Fin (n - 1)) : Fin n := ⟨i.val, by have := i.isLt; omega⟩

def j1 (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩

theorem j_ne (i : Fin (n - 1)) : j0 i ≠ j1 i := by
  intro h
  have := congrArg Fin.val h
  (simp only [j0, j1] at this) <;> omega

theorem st_eq (i : Fin (n - 1)) : simpleTransp i = Equiv.swap (j0 i) (j1 i) := rfl

theorem pa_eq (w : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) ℤ) :
    permAction w P = rename (⇑w) P := rfl

theorem ddm_eq (i : Fin (n - 1)) (d : Fin n →₀ ℕ) :
    divDiffMonomial i d = body (j0 i) (j1 i) d := rfl

/-- The characterizing identity. -/
theorem ci (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    (X (j0 i) - X (j1 i)) * divDiff i P = P - permAction (simpleTransp i) P := by
  have hm : ∀ d : Fin n →₀ ℕ, (X (j0 i) - X (j1 i) : MvPolynomial (Fin n) ℤ) *
      divDiffMonomial i d = monomial d 1 - permAction (simpleTransp i) (monomial d 1) := by
    intro d
    rw [ddm_eq, body_mul (j0 i) (j1 i) (j_ne i) d, pa_eq, st_eq]
  calc (X (j0 i) - X (j1 i)) * divDiff i P
      = ∑ d ∈ P.support, (monomial d (coeff d P) -
          permAction (simpleTransp i) (monomial d (coeff d P))) := by
        unfold divDiff
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [mul_left_comm, hm d, mul_sub]
        simp only [pa_eq, rename_monomial, C_mul_monomial, mul_one]
    _ = P - permAction (simpleTransp i) P := by
        rw [Finset.sum_sub_distrib, ← map_sum (permAction (simpleTransp i)), ← P.as_sum]

theorem D_ne (i : Fin (n - 1)) : (X (j0 i) - X (j1 i) : MvPolynomial (Fin n) ℤ) ≠ 0 :=
  sub_ne_zero.mpr (fun h => j_ne i (X_injective h))

theorem canc (i : Fin (n - 1)) {A B : MvPolynomial (Fin n) ℤ}
    (h : (X (j0 i) - X (j1 i)) * A = (X (j0 i) - X (j1 i)) * B) : A = B :=
  mul_left_cancel₀ (D_ne i) h

theorem sD (i : Fin (n - 1)) :
    permAction (simpleTransp i) (X (j0 i) - X (j1 i) : MvPolynomial (Fin n) ℤ) =
      -(X (j0 i) - X (j1 i)) := by
  rw [pa_eq, st_eq, map_sub, rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

theorem ss (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    permAction (simpleTransp i) (permAction (simpleTransp i) P) = P := by
  have h : ((rename ⇑(simpleTransp i)).comp (rename ⇑(simpleTransp i)) :
      MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ) = AlgHom.id ℤ _ := by
    apply MvPolynomial.algHom_ext
    intro x
    simp only [AlgHom.comp_apply, rename_X, AlgHom.id_apply, st_eq, Equiv.swap_apply_self]
  exact AlgHom.congr_fun h P

theorem s_dd (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    permAction (simpleTransp i) (divDiff i P) = divDiff i P := by
  have h1 := congrArg (permAction (simpleTransp i)) (ci i P)
  rw [map_mul, sD, map_sub, ss] at h1
  apply canc i
  rw [ci i P]
  linear_combination -h1

theorem dd2 (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    divDiff i (divDiff i P) = 0 := by
  apply canc i
  rw [ci, s_dd, sub_self, mul_zero]

theorem leib (i : Fin (n - 1)) (P Q : MvPolynomial (Fin n) ℤ) :
    divDiff i (P * Q) = divDiff i P * Q + permAction (simpleTransp i) P * divDiff i Q := by
  apply canc i
  have hP := ci i P
  have hQ := ci i Q
  rw [ci i (P * Q), map_mul]
  linear_combination (-Q) * hP + (-(permAction (simpleTransp i) P)) * hQ

theorem dd_sym (i : Fin (n - 1)) (f P : MvPolynomial (Fin n) ℤ)
    (hf : permAction (simpleTransp i) f = f) : divDiff i (f * P) = f * divDiff i P := by
  have h0 : divDiff i f = 0 := by
    apply canc i
    rw [ci, hf, sub_self, mul_zero]
  rw [leib, h0, zero_mul, zero_add, hf]

theorem tauX (k : Fin n) : dynkinAut n (X k) = -X (Fin.rev k) := by
  simp only [dynkinAut, aeval_X]

theorem rev_j0 (i : Fin (n - 1)) : Fin.rev (j0 i) = j1 (Fin.rev i) := by
  apply Fin.ext
  have := i.isLt
  (simp only [j0, j1, Fin.val_rev]) <;> omega

theorem rev_j1 (i : Fin (n - 1)) : Fin.rev (j1 i) = j0 (Fin.rev i) := by
  apply Fin.ext
  have := i.isLt
  (simp only [j0, j1, Fin.val_rev]) <;> omega

theorem rev_swap (i : Fin (n - 1)) (x : Fin n) :
    Fin.rev (Equiv.swap (j0 i) (j1 i) x) =
      Equiv.swap (j0 (Fin.rev i)) (j1 (Fin.rev i)) (Fin.rev x) := by
  rw [← rev_j0, ← rev_j1, Equiv.swap_comm,
    Function.Injective.swap_apply Fin.rev_injective]

theorem tau_s (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    dynkinAut n (permAction (simpleTransp i) P) =
      permAction (simpleTransp (Fin.rev i)) (dynkinAut n P) := by
  have h : (dynkinAut n).comp (rename ⇑(simpleTransp i)) =
      (rename ⇑(simpleTransp (Fin.rev i))).comp (dynkinAut n) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp only [AlgHom.comp_apply, rename_X, tauX, map_neg, st_eq, rev_swap]
  exact AlgHom.congr_fun h P

theorem tau_D (i : Fin (n - 1)) :
    dynkinAut n (X (j0 i) - X (j1 i) : MvPolynomial (Fin n) ℤ) =
      X (j0 (Fin.rev i)) - X (j1 (Fin.rev i)) := by
  rw [map_sub, tauX, tauX, rev_j0, rev_j1]
  ring

theorem dynk (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    dynkinAut n (divDiff i P) = divDiff (Fin.rev i) (dynkinAut n P) := by
  apply canc (Fin.rev i)
  have h := congrArg (dynkinAut n) (ci i P)
  rw [map_mul, tau_D, map_sub, tau_s] at h
  rw [ci]
  exact h

/-! ### Far commutation -/

theorem swap_comm_fun (a b c d : Fin n) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (x : Fin n) :
    Equiv.swap a b (Equiv.swap c d x) = Equiv.swap c d (Equiv.swap a b x) := by
  by_cases h1 : x = a
  · subst h1
    simp [Equiv.swap_apply_of_ne_of_ne, hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]
  · by_cases h2 : x = b
    · subst h2
      simp [Equiv.swap_apply_of_ne_of_ne, hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]
    · by_cases h3 : x = c
      · subst h3
        simp [Equiv.swap_apply_of_ne_of_ne, hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]
      · by_cases h4 : x = d
        · subst h4
          simp [Equiv.swap_apply_of_ne_of_ne, hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]

theorem far_D (i j : Fin (n - 1)) (hd : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    permAction (simpleTransp i) (X (j0 j) - X (j1 j) : MvPolynomial (Fin n) ℤ) =
      X (j0 j) - X (j1 j) := by
  have a1 : j0 j ≠ j0 i := by
    intro hh; have := congrArg Fin.val hh; (simp only [j0, j1] at this) <;> omega
  have a2 : j0 j ≠ j1 i := by
    intro hh; have := congrArg Fin.val hh; (simp only [j0, j1] at this) <;> omega
  have a3 : j1 j ≠ j0 i := by
    intro hh; have := congrArg Fin.val hh; (simp only [j0, j1] at this) <;> omega
  have a4 : j1 j ≠ j1 i := by
    intro hh; have := congrArg Fin.val hh; (simp only [j0, j1] at this) <;> omega
  rw [pa_eq, st_eq, map_sub, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne a1 a2,
    Equiv.swap_apply_of_ne_of_ne a3 a4]

theorem far_ss (i j : Fin (n - 1)) (hd : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    (P : MvPolynomial (Fin n) ℤ) :
    permAction (simpleTransp i) (permAction (simpleTransp j) P) =
      permAction (simpleTransp j) (permAction (simpleTransp i) P) := by
  have a1 : j0 i ≠ j0 j := by
    intro hh; have := congrArg Fin.val hh; (simp only [j0, j1] at this) <;> omega
  have a2 : j0 i ≠ j1 j := by
    intro hh; have := congrArg Fin.val hh; (simp only [j0, j1] at this) <;> omega
  have a3 : j1 i ≠ j0 j := by
    intro hh; have := congrArg Fin.val hh; (simp only [j0, j1] at this) <;> omega
  have a4 : j1 i ≠ j1 j := by
    intro hh; have := congrArg Fin.val hh; (simp only [j0, j1] at this) <;> omega
  have h : ((rename ⇑(simpleTransp i)).comp (rename ⇑(simpleTransp j)) :
      MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ) =
      (rename ⇑(simpleTransp j)).comp (rename ⇑(simpleTransp i)) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp only [AlgHom.comp_apply, rename_X, st_eq]
    exact congrArg X (swap_comm_fun _ _ _ _ a1 a2 a3 a4 x)
  exact AlgHom.congr_fun h P

theorem far_sdd (i j : Fin (n - 1)) (hd : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    (P : MvPolynomial (Fin n) ℤ) :
    permAction (simpleTransp i) (divDiff j P) = divDiff j (permAction (simpleTransp i) P) := by
  apply canc j
  have h1 := congrArg (permAction (simpleTransp i)) (ci j P)
  rw [map_mul, far_D i j hd, map_sub, far_ss i j hd] at h1
  rw [ci j]
  exact h1

theorem far (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) (P : MvPolynomial (Fin n) ℤ) :
    divDiff i (divDiff j P) = divDiff j (divDiff i P) := by
  have hd : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val := Or.inl h
  have hd' : j.val + 2 ≤ i.val ∨ i.val + 2 ≤ j.val := Or.inr h
  apply canc i
  apply canc j
  have h1 := ci i (divDiff j P)
  have h2 := far_sdd i j hd P
  have h3 := ci j P
  have h4 := ci j (permAction (simpleTransp i) P)
  have h5 := ci j (divDiff i P)
  have h6 := far_sdd j i hd' P
  have h7 := ci i P
  have h8 := ci i (permAction (simpleTransp j) P)
  have h9 := far_ss i j hd P
  linear_combination (X (j0 j) - X (j1 j)) * h1 - (X (j0 j) - X (j1 j)) * h2 + h3 - h4
    - (X (j0 i) - X (j1 i)) * h5 + (X (j0 i) - X (j1 i)) * h6 - h7 + h8 - h9

/-! ### Braid relation -/

theorem braid_fun (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (x : Fin n) :
    Equiv.swap a b (Equiv.swap b c (Equiv.swap a b x)) =
      Equiv.swap b c (Equiv.swap a b (Equiv.swap b c x)) := by
  by_cases h1 : x = a
  · subst h1
    simp [Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm, hac.symm]
  · by_cases h2 : x = b
    · subst h2
      simp [Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm, hac.symm]
    · by_cases h3 : x = c
      · subst h3
        simp [Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm, hac.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3]

theorem braid' (p q : Fin (n - 1)) (hpq : q.val = p.val + 1) (P : MvPolynomial (Fin n) ℤ) :
    divDiff p (divDiff q (divDiff p P)) = divDiff q (divDiff p (divDiff q P)) := by
  have hb : j0 q = j1 p := by
    apply Fin.ext; (simp only [j0, j1]) <;> omega
  have hab : j0 p ≠ j1 p := j_ne p
  have hbc : j1 p ≠ j1 q := by
    intro hh; have := congrArg Fin.val hh; (simp only [j0, j1] at this) <;> omega
  have hac : j0 p ≠ j1 q := by
    intro hh; have := congrArg Fin.val hh; (simp only [j0, j1] at this) <;> omega
  have hst : simpleTransp q = Equiv.swap (j1 p) (j1 q) := by rw [st_eq, hb]
  have cp : ∀ Q : MvPolynomial (Fin n) ℤ,
      (X (j0 p) - X (j1 p)) * divDiff p Q = Q - permAction (simpleTransp p) Q := ci p
  have cq : ∀ Q : MvPolynomial (Fin n) ℤ,
      (X (j1 p) - X (j1 q)) * divDiff q Q = Q - permAction (simpleTransp q) Q := by
    intro Q; have := ci q Q; rwa [hb] at this
  have SDq : permAction (simpleTransp p) (X (j1 p) - X (j1 q) : MvPolynomial (Fin n) ℤ) =
      X (j0 p) - X (j1 q) := by
    rw [pa_eq, st_eq, map_sub, rename_X, rename_X, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have TDp : permAction (simpleTransp q) (X (j0 p) - X (j1 p) : MvPolynomial (Fin n) ℤ) =
      X (j0 p) - X (j1 q) := by
    rw [pa_eq, hst, map_sub, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne hab hac,
      Equiv.swap_apply_left]
  have SE : permAction (simpleTransp p) (X (j0 p) - X (j1 q) : MvPolynomial (Fin n) ℤ) =
      X (j1 p) - X (j1 q) := by
    rw [pa_eq, st_eq, map_sub, rename_X, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have TE : permAction (simpleTransp q) (X (j0 p) - X (j1 q) : MvPolynomial (Fin n) ℤ) =
      X (j0 p) - X (j1 p) := by
    rw [pa_eq, hst, map_sub, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne hab hac,
      Equiv.swap_apply_right]
  have Br : permAction (simpleTransp p) (permAction (simpleTransp q)
      (permAction (simpleTransp p) P)) = permAction (simpleTransp q)
      (permAction (simpleTransp p) (permAction (simpleTransp q) P)) := by
    have h : ((rename ⇑(simpleTransp p)).comp ((rename ⇑(simpleTransp q)).comp
        (rename ⇑(simpleTransp p))) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ) =
        (rename ⇑(simpleTransp q)).comp ((rename ⇑(simpleTransp p)).comp
          (rename ⇑(simpleTransp q))) := by
      apply MvPolynomial.algHom_ext
      intro x
      simp only [AlgHom.comp_apply, rename_X]
      rw [hst, st_eq p]
      exact congrArg X (braid_fun (j0 p) (j1 p) (j1 q) hab hbc hac x)
    exact AlgHom.congr_fun h P
  have A1 := cp P
  have A2 := cq (divDiff p P)
  have A3 := cp (divDiff q (divDiff p P))
  have A4 := s_dd p P
  have A5 : (X (j0 p) - X (j1 q)) * permAction (simpleTransp p) (divDiff q (divDiff p P)) =
      permAction (simpleTransp p) (divDiff p P) -
        permAction (simpleTransp p) (permAction (simpleTransp q) (divDiff p P)) := by
    have := congrArg (permAction (simpleTransp p)) A2
    rwa [map_mul, SDq, map_sub] at this
  have A6 : (X (j0 p) - X (j1 q)) * permAction (simpleTransp q) (divDiff p P) =
      permAction (simpleTransp q) P -
        permAction (simpleTransp q) (permAction (simpleTransp p) P) := by
    have := congrArg (permAction (simpleTransp q)) A1
    rwa [map_mul, TDp, map_sub] at this
  have A7 : (X (j1 p) - X (j1 q)) *
      permAction (simpleTransp p) (permAction (simpleTransp q) (divDiff p P)) =
      permAction (simpleTransp p) (permAction (simpleTransp q) P) -
        permAction (simpleTransp p) (permAction (simpleTransp q)
          (permAction (simpleTransp p) P)) := by
    have := congrArg (permAction (simpleTransp p)) (congrArg (permAction (simpleTransp q)) A1)
    rwa [map_mul, TDp, map_mul, SE, map_sub, map_sub] at this
  have B1 := cq P
  have B2 := cp (divDiff q P)
  have B3 := cq (divDiff p (divDiff q P))
  have B4 := s_dd q P
  have B5 : (X (j0 p) - X (j1 q)) * permAction (simpleTransp q) (divDiff p (divDiff q P)) =
      permAction (simpleTransp q) (divDiff q P) -
        permAction (simpleTransp q) (permAction (simpleTransp p) (divDiff q P)) := by
    have := congrArg (permAction (simpleTransp q)) B2
    rwa [map_mul, TDp, map_sub] at this
  have B6 : (X (j0 p) - X (j1 q)) * permAction (simpleTransp p) (divDiff q P) =
      permAction (simpleTransp p) P -
        permAction (simpleTransp p) (permAction (simpleTransp q) P) := by
    have := congrArg (permAction (simpleTransp p)) B1
    rwa [map_mul, SDq, map_sub] at this
  have B7 : (X (j0 p) - X (j1 p)) *
      permAction (simpleTransp q) (permAction (simpleTransp p) (divDiff q P)) =
      permAction (simpleTransp q) (permAction (simpleTransp p) P) -
        permAction (simpleTransp q) (permAction (simpleTransp p)
          (permAction (simpleTransp q) P)) := by
    have := congrArg (permAction (simpleTransp q)) (congrArg (permAction (simpleTransp p)) B1)
    rwa [map_mul, SDq, map_mul, TE, map_sub, map_sub] at this
  have hDq : (X (j1 p) - X (j1 q) : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hbc (X_injective h))
  have hE : (X (j0 p) - X (j1 q) : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hac (X_injective h))
  have hV : (X (j0 p) - X (j1 p)) * (X (j1 p) - X (j1 q)) * (X (j0 p) - X (j1 q)) ≠
      (0 : MvPolynomial (Fin n) ℤ) := mul_ne_zero (mul_ne_zero (D_ne p) hDq) hE
  apply mul_left_cancel₀ hV
  linear_combination ((X (j1 p) - X (j1 q)) * (X (j0 p) - X (j1 q))) * A3
    + (X (j0 p) - X (j1 q)) * A2 - (X (j1 p) - X (j1 q)) * A5
    - (X (j1 p) - X (j1 q)) * A4 - A6 + A7 + A1
    - (((X (j0 p) - X (j1 p)) * (X (j0 p) - X (j1 q))) * B3
      + (X (j0 p) - X (j1 q)) * B2 - (X (j0 p) - X (j1 p)) * B5
      - (X (j0 p) - X (j1 p)) * B4 - B6 + B7 + B1) - Br

theorem braid (i : ℕ) (hi : i + 2 < n) (P : MvPolynomial (Fin n) ℤ) :
    divDiff (⟨i, by omega⟩ : Fin (n - 1)) (divDiff ⟨i + 1, by omega⟩
      (divDiff ⟨i, by omega⟩ P)) =
    divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) (divDiff ⟨i, by omega⟩
      (divDiff ⟨i + 1, by omega⟩ P)) :=
  braid' ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl P

end DD

section Len

variable {n : ℕ}

theorem sum_rev (n : ℕ) : ∑ k : Fin n, (n - 1 - (k : ℕ)) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => n - 1 - j) n,
    Finset.sum_range_reflect (fun j => j) n, Finset.sum_range_id]

theorem NP_eq (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) / 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ a : Fin n, (∑ b : Fin n, if a < b then 1 else 0) = n - 1 - (a : ℕ) := by
    intro a
    rw [← Finset.card_filter, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  simp only [h]
  exact sum_rev n

theorem w0_sq (n : ℕ) : longestElem n * longestElem n = 1 :=
  Equiv.ext fun x => Fin.rev_rev x

theorem len_w0 (n : ℕ) : coxeterLength (longestElem n) = n * (n - 1) / 2 := by
  rw [← NP_eq n]
  unfold coxeterLength
  congr 1
  apply Finset.filter_congr
  intro p _
  show (p.1 < p.2 ∧ Fin.rev p.2 < Fin.rev p.1) ↔ p.1 < p.2
  rw [Fin.rev_lt_rev, and_self]

theorem len_le (w : Equiv.Perm (Fin n)) : coxeterLength w ≤ n * (n - 1) / 2 := by
  rw [← NP_eq n]
  unfold coxeterLength
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.1

theorem len_w0_mul (w : Equiv.Perm (Fin n)) :
    coxeterLength (longestElem n * w) = n * (n - 1) / 2 - coxeterLength w := by
  have key : coxeterLength w +
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ w p.2 < w p.1)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
    unfold coxeterLength
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h1 : x.1 < x.2 <;> by_cases h2 : w x.2 < w x.1 <;> simp [h1, h2]
  have e1 : coxeterLength (longestElem n * w) =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ w p.2 < w p.1)).card := by
    unfold coxeterLength
    congr 1
    apply Finset.filter_congr
    intro p _
    show (p.1 < p.2 ∧ Fin.rev (w p.2) < Fin.rev (w p.1)) ↔ _
    rw [Fin.rev_lt_rev]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, not_lt.2 h2.le⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, lt_of_le_of_ne (not_lt.1 h2) ?_⟩
      intro he
      exact absurd (w.injective he) (ne_of_lt h1)
  rw [NP_eq] at key
  rw [e1]
  omega

/-- The flip `(p, q) ↦ (rev q, rev p)`. -/
def flipE (n : ℕ) : Fin n × Fin n ≃ Fin n × Fin n where
  toFun p := (Fin.rev p.2, Fin.rev p.1)
  invFun p := (Fin.rev p.2, Fin.rev p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem len_conj (w : Equiv.Perm (Fin n)) :
    coxeterLength (longestElem n * w * longestElem n) = coxeterLength w := by
  unfold coxeterLength
  apply Finset.card_equiv (flipE n)
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  show (p.1 < p.2 ∧ Fin.rev (w (Fin.rev p.2)) < Fin.rev (w (Fin.rev p.1))) ↔
    (Fin.rev p.2 < Fin.rev p.1 ∧ w (Fin.rev p.1) < w (Fin.rev p.2))
  rw [Fin.rev_lt_rev, Fin.rev_lt_rev]

/-- Climbing an ascent raises the length by one. -/
theorem asc (w : Equiv.Perm (Fin n)) (k : Fin (n - 1)) (h : w (j0 k) < w (j1 k)) :
    coxeterLength (w * simpleTransp k) = coxeterLength w + 1 := by
  have hab : j0 k ≠ j1 k := j_ne k
  have hv : (j1 k).val = (j0 k).val + 1 := rfl
  have ord : ∀ p q : Fin n, p < q → ¬ (p = j0 k ∧ q = j1 k) →
      Equiv.swap (j0 k) (j1 k) p < Equiv.swap (j0 k) (j1 k) q := by
    intro p q hpq hne
    rw [Fin.lt_def] at hpq ⊢
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> simp only [Fin.ext_iff] at * <;> omega
  have sw : ∀ x : Fin n, Equiv.swap (j0 k) (j1 k) (Equiv.swap (j0 k) (j1 k) x) = x :=
    fun x => Equiv.swap_apply_self _ _ _
  unfold coxeterLength
  have mem : (j0 k, j1 k) ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (w * simpleTransp k) p.2 < (w * simpleTransp k) p.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [Fin.lt_def, hv]; omega
    · show w (Equiv.swap (j0 k) (j1 k) (j1 k)) < w (Equiv.swap (j0 k) (j1 k) (j0 k))
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact h
  rw [← Finset.card_erase_add_one mem]
  congr 1
  apply Finset.card_nbij' (fun p => (Equiv.swap (j0 k) (j1 k) p.1, Equiv.swap (j0 k) (j1 k) p.2))
    (fun p => (Equiv.swap (j0 k) (j1 k) p.1, Equiv.swap (j0 k) (j1 k) p.2))
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hp
    rw [Finset.mem_coe, Finset.mem_filter]
    obtain ⟨hne, -, h1, h2⟩ := hp
    refine ⟨Finset.mem_univ _, ord p.1 p.2 h1 ?_, h2⟩
    rintro ⟨e1, e2⟩
    exact hne (Prod.ext e1 e2)
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter]
    obtain ⟨-, h1, h2⟩ := hp
    have hn : ¬ (p.1 = j0 k ∧ p.2 = j1 k) := by
      rintro ⟨e1, e2⟩
      rw [e1, e2] at h2
      exact absurd h (not_lt.2 h2.le)
    refine ⟨?_, Finset.mem_univ _, ord p.1 p.2 h1 hn, ?_⟩
    · intro he
      have e1 := congrArg Prod.fst he
      have e2 := congrArg Prod.snd he
      simp only at e1 e2
      have f1 : p.1 = j1 k := by
        rw [← sw p.1, e1, Equiv.swap_apply_left]
      have f2 : p.2 = j0 k := by
        rw [← sw p.2, e2, Equiv.swap_apply_right]
      rw [Fin.lt_def, f1, f2, hv] at h1
      omega
    · show w (Equiv.swap (j0 k) (j1 k) (Equiv.swap (j0 k) (j1 k) p.2)) <
        w (Equiv.swap (j0 k) (j1 k) (Equiv.swap (j0 k) (j1 k) p.1))
      rw [sw, sw]
      exact h2
  · intro p _
    simp only [sw, Prod.mk.eta]
  · intro p _
    simp only [sw, Prod.mk.eta]

theorem find_asc (w : Equiv.Perm (Fin n)) {i : Fin (n - 1)} (h : firstAscent w = some i) :
    w (j0 i) < w (j1 i) := by
  have := List.find?_some h
  exact of_decide_eq_true this

theorem noasc (w : Equiv.Perm (Fin n)) (h : firstAscent w = none) :
    coxeterLength w = n * (n - 1) / 2 := by
  have h1 : ∀ k : Fin (n - 1), ¬ w (j0 k) < w (j1 k) := by
    intro k hk
    have := List.find?_eq_none.1 h k (List.mem_finRange k)
    exact this (decide_eq_true hk)
  have step : ∀ a b : Fin n, b.val = a.val + 1 → w b < w a := by
    intro a b hab
    have hk := h1 ⟨a.val, by have := b.isLt; omega⟩
    have e0 : j0 (⟨a.val, by have := b.isLt; omega⟩ : Fin (n - 1)) = a := Fin.ext rfl
    have e1 : j1 (⟨a.val, by have := b.isLt; omega⟩ : Fin (n - 1)) = b := Fin.ext hab.symm
    rw [e0, e1, not_lt] at hk
    refine lt_of_le_of_ne hk ?_
    intro he
    have := w.injective he
    rw [this] at hab
    omega
  have desc : ∀ m : ℕ, ∀ a b : Fin n, b.val = a.val + m + 1 → w b < w a := by
    intro m
    induction m with
    | zero => intro a b hb; exact step a b hb
    | succ m ih =>
      intro a b hb
      have hc : a.val + m + 1 < n := by have := b.isLt; omega
      exact lt_trans (step ⟨a.val + m + 1, hc⟩ b (by show b.val = a.val + m + 1 + 1; omega))
        (ih a ⟨a.val + m + 1, hc⟩ rfl)
  rw [← NP_eq n]
  unfold coxeterLength
  congr 1
  apply Finset.filter_congr
  intro p _
  constructor
  · exact fun hp => hp.1
  · intro hp
    exact ⟨hp, desc (p.2.val - p.1.val - 1) p.1 p.2 (by have := Fin.lt_def.1 hp; omega)⟩

theorem wlen (k : ℕ) (w : Equiv.Perm (Fin n)) (hk : n * (n - 1) / 2 ≤ coxeterLength w + k) :
    (wordToW0Aux k w).length = n * (n - 1) / 2 - coxeterLength w := by
  induction k generalizing w with
  | zero =>
    have := len_le w
    simp only [wordToW0Aux, List.length_nil]
    omega
  | succ k ih =>
    cases hf : firstAscent w with
    | none =>
      have := noasc w hf
      simp only [wordToW0Aux, hf, List.length_nil]
      omega
    | some i =>
      have ha := asc w i (find_asc w hf)
      have hle := len_le (w * simpleTransp i)
      simp only [wordToW0Aux, hf, List.length_cons]
      rw [ih (w * simpleTransp i) (by omega)]
      omega

end Len

/-! ### Homogeneity -/

section Hom

variable {n : ℕ}

theorem dd_hom (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) (m : ℕ)
    (hP : P.IsHomogeneous m) : (divDiff i P).IsHomogeneous (m - 1) := by
  unfold divDiff
  apply IsHomogeneous.sum
  intro d hd
  have hm : d.degree = m := (hP.degree_eq_sum_deg_support hd).symm
  have := body_hom (j0 i) (j1 i) (j_ne i) d
  rw [hm, ← ddm_eq] at this
  exact this.C_mul _

theorem dd_zero (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) (hP : P.IsHomogeneous 0) :
    divDiff i P = 0 := by
  unfold divDiff
  apply Finset.sum_eq_zero
  intro d hd
  have hm : d.degree = 0 := (hP.degree_eq_sum_deg_support hd).symm
  have hs := deg_split (j0 i) (j1 i) (j_ne i) d
  rw [ddm_eq, body_zero (j0 i) (j1 i) d (by omega) (by omega), mul_zero]

theorem dd_of_zero (i : Fin (n - 1)) : divDiff i (0 : MvPolynomial (Fin n) ℤ) = 0 := by
  simp [divDiff]

theorem aw_cons (x : Fin (n - 1)) (L : List (Fin (n - 1))) (P : MvPolynomial (Fin n) ℤ) :
    applyWord (x :: L) P = divDiff x (applyWord L P) := rfl

theorem aw_hom (L : List (Fin (n - 1))) (P : MvPolynomial (Fin n) ℤ) (m : ℕ)
    (hP : P.IsHomogeneous m) :
    (applyWord L P).IsHomogeneous (m - L.length) ∧ (m < L.length → applyWord L P = 0) := by
  induction L with
  | nil =>
    refine ⟨?_, fun h => absurd h (by simp)⟩
    simpa [applyWord] using hP
  | cons x L ih =>
    rw [aw_cons]
    refine ⟨?_, fun hlt => ?_⟩
    · have := dd_hom x _ _ ih.1
      rwa [List.length_cons, show m - (L.length + 1) = m - L.length - 1 by omega]
    · rw [List.length_cons] at hlt
      by_cases hm : m < L.length
      · rw [ih.2 hm, dd_of_zero]
      · have h0 : m - L.length = 0 := by omega
        have := ih.1
        rw [h0] at this
        exact dd_zero x _ this

theorem stair_hom (n : ℕ) : (staircasePoly n).IsHomogeneous (n * (n - 1) / 2) := by
  unfold staircasePoly
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum, Finsupp.coe_equivFunOnFinite_symm]
  exact sum_rev n

theorem schub_hom (w : Equiv.Perm (Fin n)) :
    (schubertPoly w).IsHomogeneous (coxeterLength w) := by
  have h1 := (aw_hom (wordToW0 w) (staircasePoly n) _ (stair_hom n)).1
  have h2 : (wordToW0 w).length = n * (n - 1) / 2 - coxeterLength w :=
    wlen (n * (n - 1) / 2) w (Nat.le_add_left _ _)
  have h3 := len_le w
  rw [h2, show n * (n - 1) / 2 - (n * (n - 1) / 2 - coxeterLength w) = coxeterLength w by
    omega] at h1
  exact h1

theorem len_w0Word (n : ℕ) : (w0Word n).length = n * (n - 1) / 2 := by
  have h : ∀ k : ℕ, ∑ j ∈ Finset.range k, (j + 1) = (k + 1) * k / 2 := by
    intro k
    have := Finset.sum_range_succ' (fun j => j) k
    simp only [add_zero] at this
    rw [← this, Finset.sum_range_id, Nat.add_sub_cancel]
  unfold w0Word
  rw [List.length_flatMap]
  simp only [List.length_pmap, List.length_reverse, List.length_range]
  rw [← Fin.sum_univ_def (fun m : Fin (n - 1) => m.val + 1),
    Fin.sum_univ_eq_sum_range (fun j => j + 1) (n - 1), h]
  rcases n with _ | m
  · rfl
  · simp only [Nat.add_sub_cancel]

theorem vanish (w₁ w₂ w₃ : Equiv.Perm (Fin n))
    (h : coxeterLength w₁ + coxeterLength w₂ + coxeterLength w₃ ≠ n * (n - 1) / 2) :
    schubertTriple w₁ w₂ w₃ = 0 := by
  have hh := ((schub_hom w₁).mul (schub_hom w₂)).mul (schub_hom w₃)
  have hw := aw_hom (w0Word n) _ _ hh
  rw [len_w0Word] at hw
  unfold schubertTriple
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · rw [hw.2 hlt, map_zero]
  · rw [constantCoeff_eq]
    apply hw.1.coeff_eq_zero
    rw [map_zero]
    omega

end Hom

/-! ### Words: braid moves and the Dynkin involution -/

section Words

variable {n : ℕ}

theorem aw_append (u v : List (Fin (n - 1))) (P : MvPolynomial (Fin n) ℤ) :
    applyWord (u ++ v) P = applyWord u (applyWord v P) := by
  simp only [applyWord, List.foldr_append]

theorem mvB (L L' u v : List (Fin (n - 1))) (x y : Fin (n - 1))
    (hL : L = u ++ x :: y :: x :: v) (hL' : L' = u ++ y :: x :: y :: v)
    (h : x.val + 1 = y.val ∨ y.val + 1 = x.val) (P : MvPolynomial (Fin n) ℤ) :
    applyWord L P = applyWord L' P := by
  subst hL hL'
  rw [aw_append, aw_append, aw_cons, aw_cons, aw_cons, aw_cons, aw_cons, aw_cons]
  have hx := x.isLt
  have hy := y.isLt
  rcases h with h | h
  · have hx2 : x.val + 2 < n := by omega
    have e : y = ⟨x.val + 1, by omega⟩ := Fin.ext h.symm
    rw [e]
    exact congrArg (applyWord u) (braid x.val hx2 _)
  · have hy2 : y.val + 2 < n := by omega
    have e : x = ⟨y.val + 1, by omega⟩ := Fin.ext h.symm
    rw [e]
    exact congrArg (applyWord u) (braid y.val hy2 _).symm

theorem mvC (L L' u v : List (Fin (n - 1))) (x y : Fin (n - 1))
    (hL : L = u ++ x :: y :: v) (hL' : L' = u ++ y :: x :: v)
    (h : x.val + 2 ≤ y.val ∨ y.val + 2 ≤ x.val) (P : MvPolynomial (Fin n) ℤ) :
    applyWord L P = applyWord L' P := by
  subst hL hL'
  rw [aw_append, aw_append, aw_cons, aw_cons, aw_cons, aw_cons]
  rcases h with h | h
  · exact congrArg (applyWord u) (far x y h _)
  · exact congrArg (applyWord u) (far y x h _).symm

theorem aw_tau (L : List (Fin (n - 1))) (P : MvPolynomial (Fin n) ℤ) :
    dynkinAut n (applyWord L P) = applyWord (L.map Fin.rev) (dynkinAut n P) := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [aw_cons, dynk, ih, List.map_cons, aw_cons]

theorem cc_tau (Q : MvPolynomial (Fin n) ℤ) :
    constantCoeff (dynkinAut n Q) = constantCoeff Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [dynkinAut, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k _ => simp only [map_mul, tauX, map_neg, constantCoeff_X, neg_zero, mul_zero]

end Words

/-- Letters of `S₅` words. -/
def f4 (k : ℕ) : Fin (5 - 1) := ⟨k % 4, Nat.mod_lt _ (by decide)⟩

/-- A word of `S₅` from a list of numbers. -/
def L5 (l : List ℕ) : List (Fin (5 - 1)) := l.map f4

theorem w0_chain (P : MvPolynomial (Fin 5) ℤ) :
    applyWord (w0Word 5) P = applyWord ((w0Word 5).map Fin.rev) P := by
  have h0 : w0Word 5 = L5 [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] := by decide +kernel
  have h1 : (w0Word 5).map Fin.rev = L5 [3, 2, 3, 1, 2, 3, 0, 1, 2, 3] := by decide +kernel
  rw [h1, h0]
  refine (mvB (L5 [0, 1, 0, 2, 1, 0, 3, 2, 1, 0]) (L5 [1, 0, 1, 2, 1, 0, 3, 2, 1, 0]) (L5 []) (L5 [2, 1, 0, 3, 2, 1, 0]) (f4 0) (f4 1)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvB (L5 [1, 0, 1, 2, 1, 0, 3, 2, 1, 0]) (L5 [1, 0, 2, 1, 2, 0, 3, 2, 1, 0]) (L5 [1, 0]) (L5 [0, 3, 2, 1, 0]) (f4 1) (f4 2)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvC (L5 [1, 0, 2, 1, 2, 0, 3, 2, 1, 0]) (L5 [1, 2, 0, 1, 2, 0, 3, 2, 1, 0]) (L5 [1]) (L5 [1, 2, 0, 3, 2, 1, 0]) (f4 0) (f4 2)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvC (L5 [1, 2, 0, 1, 2, 0, 3, 2, 1, 0]) (L5 [1, 2, 0, 1, 0, 2, 3, 2, 1, 0]) (L5 [1, 2, 0, 1]) (L5 [3, 2, 1, 0]) (f4 2) (f4 0)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvB (L5 [1, 2, 0, 1, 0, 2, 3, 2, 1, 0]) (L5 [1, 2, 1, 0, 1, 2, 3, 2, 1, 0]) (L5 [1, 2]) (L5 [2, 3, 2, 1, 0]) (f4 0) (f4 1)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvB (L5 [1, 2, 1, 0, 1, 2, 3, 2, 1, 0]) (L5 [2, 1, 2, 0, 1, 2, 3, 2, 1, 0]) (L5 []) (L5 [0, 1, 2, 3, 2, 1, 0]) (f4 1) (f4 2)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvB (L5 [2, 1, 2, 0, 1, 2, 3, 2, 1, 0]) (L5 [2, 1, 2, 0, 1, 3, 2, 3, 1, 0]) (L5 [2, 1, 2, 0, 1]) (L5 [1, 0]) (f4 2) (f4 3)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvC (L5 [2, 1, 2, 0, 1, 3, 2, 3, 1, 0]) (L5 [2, 1, 2, 0, 3, 1, 2, 3, 1, 0]) (L5 [2, 1, 2, 0]) (L5 [2, 3, 1, 0]) (f4 1) (f4 3)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvC (L5 [2, 1, 2, 0, 3, 1, 2, 3, 1, 0]) (L5 [2, 1, 2, 3, 0, 1, 2, 3, 1, 0]) (L5 [2, 1, 2]) (L5 [1, 2, 3, 1, 0]) (f4 0) (f4 3)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvC (L5 [2, 1, 2, 3, 0, 1, 2, 3, 1, 0]) (L5 [2, 1, 2, 3, 0, 1, 2, 1, 3, 0]) (L5 [2, 1, 2, 3, 0, 1, 2]) (L5 [0]) (f4 3) (f4 1)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvC (L5 [2, 1, 2, 3, 0, 1, 2, 1, 3, 0]) (L5 [2, 1, 2, 3, 0, 1, 2, 1, 0, 3]) (L5 [2, 1, 2, 3, 0, 1, 2, 1]) (L5 []) (f4 3) (f4 0)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvB (L5 [2, 1, 2, 3, 0, 1, 2, 1, 0, 3]) (L5 [2, 1, 2, 3, 0, 2, 1, 2, 0, 3]) (L5 [2, 1, 2, 3, 0]) (L5 [0, 3]) (f4 1) (f4 2)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvC (L5 [2, 1, 2, 3, 0, 2, 1, 2, 0, 3]) (L5 [2, 1, 2, 3, 2, 0, 1, 2, 0, 3]) (L5 [2, 1, 2, 3]) (L5 [1, 2, 0, 3]) (f4 0) (f4 2)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvC (L5 [2, 1, 2, 3, 2, 0, 1, 2, 0, 3]) (L5 [2, 1, 2, 3, 2, 0, 1, 0, 2, 3]) (L5 [2, 1, 2, 3, 2, 0, 1]) (L5 [3]) (f4 2) (f4 0)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvB (L5 [2, 1, 2, 3, 2, 0, 1, 0, 2, 3]) (L5 [2, 1, 3, 2, 3, 0, 1, 0, 2, 3]) (L5 [2, 1]) (L5 [0, 1, 0, 2, 3]) (f4 2) (f4 3)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvC (L5 [2, 1, 3, 2, 3, 0, 1, 0, 2, 3]) (L5 [2, 3, 1, 2, 3, 0, 1, 0, 2, 3]) (L5 [2]) (L5 [2, 3, 0, 1, 0, 2, 3]) (f4 1) (f4 3)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvB (L5 [2, 3, 1, 2, 3, 0, 1, 0, 2, 3]) (L5 [2, 3, 1, 2, 3, 1, 0, 1, 2, 3]) (L5 [2, 3, 1, 2, 3]) (L5 [2, 3]) (f4 0) (f4 1)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvC (L5 [2, 3, 1, 2, 3, 1, 0, 1, 2, 3]) (L5 [2, 3, 1, 2, 1, 3, 0, 1, 2, 3]) (L5 [2, 3, 1, 2]) (L5 [0, 1, 2, 3]) (f4 3) (f4 1)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvB (L5 [2, 3, 1, 2, 1, 3, 0, 1, 2, 3]) (L5 [2, 3, 2, 1, 2, 3, 0, 1, 2, 3]) (L5 [2, 3]) (L5 [3, 0, 1, 2, 3]) (f4 1) (f4 2)
    (by decide) (by decide) (by decide) P).trans ?_
  refine (mvB (L5 [2, 3, 2, 1, 2, 3, 0, 1, 2, 3]) (L5 [3, 2, 3, 1, 2, 3, 0, 1, 2, 3]) (L5 []) (L5 [1, 2, 3, 0, 1, 2, 3]) (f4 2) (f4 3)
    (by decide) (by decide) (by decide) P).trans ?_
  rfl

theorem part6 (P : MvPolynomial (Fin 5) ℤ) :
    applyWord (w0Word 5) (dynkinAut 5 P) = dynkinAut 5 (applyWord (w0Word 5) P) ∧
      constantCoeff (applyWord (w0Word 5) (dynkinAut 5 P)) =
        constantCoeff (applyWord (w0Word 5) P) := by
  have h : applyWord (w0Word 5) (dynkinAut 5 P) = dynkinAut 5 (applyWord (w0Word 5) P) := by
    rw [aw_tau, w0_chain]
  exact ⟨h, by rw [h, cc_tau]⟩

/-! ### Counting in `S₅` -/

/-- Mahonian numbers for `S₅`. -/
def tbl (a : ℕ) : ℕ := [1, 4, 9, 15, 20, 22, 20, 15, 9, 4, 1].getD a 0

theorem cnt5 : ∀ a ∈ Finset.range 11,
    (Finset.univ.filter (fun w : Equiv.Perm (Fin 5) => coxeterLength w = a)).card = tbl a := by
  decide +kernel

theorem fib (F : ℕ → ℕ) :
    ∑ w : Equiv.Perm (Fin 5), F (coxeterLength w) = ∑ a ∈ Finset.range 11, tbl a * F a := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 11)
    (g := coxeterLength) (fun w _ => by
      have := len_le w
      rw [Finset.mem_range]
      omega)]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  calc ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin 5) => coxeterLength w = a),
        F (coxeterLength w)
      = ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin 5) => coxeterLength w = a), F a :=
        Finset.sum_congr rfl (fun w hw => congrArg F (Finset.mem_filter.1 hw).2)
    _ = tbl a * F a := by rw [Finset.sum_const, smul_eq_mul, cnt5 a ha]

theorem count5 : ((Finset.univ : Finset (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 5) ×
    Equiv.Perm (Fin 5))).filter (fun t => coxeterLength t.1 + coxeterLength t.2.1 +
      coxeterLength t.2.2 = 10)).card = 74199 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have e3 : ∀ x y : Equiv.Perm (Fin 5),
      (∑ z : Equiv.Perm (Fin 5),
        if coxeterLength x + coxeterLength y + coxeterLength z = 10 then 1 else 0) =
      ∑ c ∈ Finset.range 11,
        tbl c * (if coxeterLength x + coxeterLength y + c = 10 then 1 else 0) :=
    fun x y => fib (fun c => if coxeterLength x + coxeterLength y + c = 10 then 1 else 0)
  simp only [e3]
  have e2 : ∀ x : Equiv.Perm (Fin 5),
      (∑ y : Equiv.Perm (Fin 5), ∑ c ∈ Finset.range 11,
        tbl c * (if coxeterLength x + coxeterLength y + c = 10 then 1 else 0)) =
      ∑ b ∈ Finset.range 11, tbl b * ∑ c ∈ Finset.range 11,
        tbl c * (if coxeterLength x + b + c = 10 then 1 else 0) :=
    fun x => fib (fun b => ∑ c ∈ Finset.range 11,
      tbl c * (if coxeterLength x + b + c = 10 then 1 else 0))
  simp only [e2]
  rw [fib (fun a => ∑ b ∈ Finset.range 11, tbl b * ∑ c ∈ Finset.range 11,
    tbl c * (if a + b + c = 10 then 1 else 0))]
  decide +kernel

theorem main_proof : type_of% @OMA.S_mo_141337.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i P Q f
    exact ⟨ci i P, dd2 i P, leib i P Q, dd_sym i f P, dynk i P⟩
  · intro n i j P h
    exact far i j h P
  · intro n i hi P
    exact braid i hi P
  · intro n w
    exact ⟨w0_sq n, len_w0 n, len_conj w, len_w0_mul w⟩
  · intro n w₁ w₂ w₃
    refine ⟨schub_hom w₁, ?_, ?_, vanish w₁ w₂ w₃⟩
    · unfold schubertTriple
      rw [mul_comm (schubertPoly w₁) (schubertPoly w₂)]
    · unfold schubertTriple
      rw [mul_right_comm]
  · refine ⟨part6, ?_, count5⟩
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl

end OMA.S_mo_141337.Proof

theorem OMA.solution : type_of% @OMA.S_mo_141337.main :=
  OMA.S_mo_141337.Proof.main_proof
