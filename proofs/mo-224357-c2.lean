import OMAStatements.S_mo_224357_c2
import Mathlib

/-! Write `chi x u` as a product of signs. It is additive in each argument, so the shift `y = x + a`
turns the transform of a correlation into a product. A nontrivial character changes sign under one
coordinate shift, so it sums to zero, which gives the inversion formula. The maximum at shift zero is
`2 s t ≤ s ^ 2 + t ^ 2` summed up, and the last part is the rearrangement inequality. -/

namespace WalshShift

open OMA.S_mo_224357_c2

theorem aux_pow (a b : ℕ) (h : a % 2 = b % 2) : (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · rw [ha.neg_one_pow, hb.neg_one_pow]
  · exfalso
    rw [Nat.even_iff] at ha
    rw [Nat.odd_iff] at hb
    omega
  · exfalso
    rw [Nat.odd_iff] at ha
    rw [Nat.even_iff] at hb
    omega
  · rw [ha.neg_one_pow, hb.neg_one_pow]

theorem aux_z (p q r : ZMod 2) :
    ((p + q).val * r.val) % 2 = (p.val * r.val + q.val * r.val) % 2 := by
  revert p q r
  decide

theorem chi_prod {m : ℕ} (x u : Fin m → ZMod 2) :
    chi x u = ∏ i : Fin m, (-1 : ℝ) ^ ((x i).val * (u i).val) := by
  unfold chi dot2
  rw [Finset.prod_pow_eq_pow_sum]

theorem chi_add {m : ℕ} (x y u : Fin m → ZMod 2) :
    chi (x + y) u = chi x u * chi y u := by
  rw [chi_prod, chi_prod, chi_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← pow_add]
  exact aux_pow _ _ (aux_z (x i) (y i) (u i))

theorem chi_comm {m : ℕ} (x u : Fin m → ZMod 2) : chi x u = chi u x := by
  rw [chi_prod, chi_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Nat.mul_comm]

theorem chi_zero {m : ℕ} (u : Fin m → ZMod 2) : chi 0 u = 1 := by
  rw [chi_prod]
  refine Finset.prod_eq_one (fun i _ => ?_)
  simp

theorem aux_self (p q : ZMod 2) : p + (p + q) = q := by
  revert p q
  decide

theorem aux_eq (p q : ZMod 2) (h : p + q = 0) : q = p := by
  revert p q
  decide

theorem aux_dbl (p : ZMod 2) : p + p = 0 := by
  revert p
  decide

theorem aux_one (p : ZMod 2) (h : p ≠ 0) : p.val * (1 : ZMod 2).val = 1 := by
  revert p
  decide

theorem add_self_vec {m : ℕ} (x : Fin m → ZMod 2) : x + x = 0 :=
  funext (fun i => aux_dbl (x i))

theorem chi_single {m : ℕ} (z : Fin m → ZMod 2) (i : Fin m) (hi : z i ≠ 0) :
    chi z (Pi.single i 1) = -1 := by
  rw [chi_prod, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, aux_one (z i) hi, pow_one]
  · intro j _ hj
    have h0 : (Pi.single i 1 : Fin m → ZMod 2) j = 0 := by simp [Pi.single_apply, hj]
    rw [h0]
    simp
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem sum_shift {m : ℕ} (x : Fin m → ZMod 2) (F : (Fin m → ZMod 2) → ℝ) :
    ∑ a : Fin m → ZMod 2, F (x + a) = ∑ a : Fin m → ZMod 2, F a :=
  Equiv.sum_comp (Equiv.addLeft x) F

theorem chi_sum {m : ℕ} (z : Fin m → ZMod 2) (hz : z ≠ 0) :
    ∑ u : Fin m → ZMod 2, chi z u = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra hcon
    apply hz
    funext i
    by_contra hi
    exact hcon ⟨i, hi⟩
  have h1 := sum_shift (Pi.single i 1 : Fin m → ZMod 2) (fun u => chi z u)
  have h2 : ∀ u : Fin m → ZMod 2,
      chi z ((Pi.single i 1 : Fin m → ZMod 2) + u) = -chi z u := by
    intro u
    rw [chi_comm z (Pi.single i 1 + u), chi_add, chi_comm (Pi.single i 1) z, chi_comm u z, chi_single z i hi, neg_one_mul]
  have h3 : ∑ u : Fin m → ZMod 2, chi z ((Pi.single i 1 : Fin m → ZMod 2) + u)
      = -∑ u : Fin m → ZMod 2, chi z u := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun u _ => h2 u)
  have h4 : ∑ u : Fin m → ZMod 2, chi z ((Pi.single i 1 : Fin m → ZMod 2) + u)
      = ∑ u : Fin m → ZMod 2, chi z u := h1
  linarith

theorem chi_sum_zero {m : ℕ} :
    ∑ u : Fin m → ZMod 2, chi (0 : Fin m → ZMod 2) u = (2 : ℝ) ^ m := by
  have h : ∑ u : Fin m → ZMod 2, chi (0 : Fin m → ZMod 2) u
      = ∑ _u : Fin m → ZMod 2, (1 : ℝ) :=
    Finset.sum_congr rfl (fun u _ => chi_zero u)
  rw [h]
  simp [ZMod.card]

theorem wht_corr {m : ℕ} (f g : (Fin m → ZMod 2) → ℝ) (u : Fin m → ZMod 2) :
    wht (corr2 f g) u = wht f u * wht g u := by
  have h1 : wht (corr2 f g) u = ∑ a : Fin m → ZMod 2, ∑ x : Fin m → ZMod 2,
      chi a u * (f x * g (x + a)) := by
    unfold wht corr2
    exact Finset.sum_congr rfl (fun a _ => Finset.mul_sum _ _ _)
  have h2 : ∀ x : Fin m → ZMod 2, ∑ a : Fin m → ZMod 2, chi a u * (f x * g (x + a))
      = chi x u * f x * wht g u := by
    intro x
    have h3 : ∀ a : Fin m → ZMod 2, chi a u * (f x * g (x + a))
        = chi x u * f x * (chi (x + a) u * g (x + a)) := by
      intro a
      have h4 : x + (x + a) = a := funext (fun i => aux_self (x i) (a i))
      have h5 : chi a u = chi x u * chi (x + a) u := by
        rw [← chi_add, h4]
      rw [h5]
      ring
    rw [Finset.sum_congr rfl (fun a _ => h3 a), ← Finset.mul_sum]
    have h6 := sum_shift x (fun y => chi y u * g y)
    have h7 : ∑ a : Fin m → ZMod 2, chi (x + a) u * g (x + a) = wht g u := h6
    rw [h7]
  rw [h1, Finset.sum_comm, Finset.sum_congr rfl (fun x _ => h2 x), ← Finset.sum_mul]
  rfl

theorem wht_inv {m : ℕ} (c : (Fin m → ZMod 2) → ℝ) (a : Fin m → ZMod 2) :
    ∑ u : Fin m → ZMod 2, chi a u * wht c u = (2 : ℝ) ^ m * c a := by
  have h1 : ∑ u : Fin m → ZMod 2, chi a u * wht c u
      = ∑ u : Fin m → ZMod 2, ∑ b : Fin m → ZMod 2, chi (a + b) u * c b := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    unfold wht
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [chi_add]
    ring
  rw [h1, Finset.sum_comm, Finset.sum_eq_single a]
  · rw [← Finset.sum_mul, add_self_vec, chi_sum_zero]
  · intro b _ hb
    have hz : a + b ≠ 0 := by
      intro h
      apply hb
      funext i
      exact aux_eq (a i) (b i) (congrFun h i)
    rw [← Finset.sum_mul, chi_sum _ hz, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem corr_max {m : ℕ} (f : (Fin m → ZMod 2) → ℝ) (a : Fin m → ZMod 2) :
    corr2 f f a ≤ corr2 f f 0 := by
  have h0 : corr2 f f 0 = ∑ x : Fin m → ZMod 2, f x ^ 2 := by
    unfold corr2
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [add_zero]
    ring
  have h1 : ∑ x : Fin m → ZMod 2, f (x + a) ^ 2 = ∑ x : Fin m → ZMod 2, f x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight a) (fun y => f y ^ 2)
  have h2 : ∑ x : Fin m → ZMod 2, f x * f (x + a)
      ≤ ∑ x : Fin m → ZMod 2, (f x ^ 2 / 2 + f (x + a) ^ 2 / 2) := by
    refine Finset.sum_le_sum (fun x _ => ?_)
    nlinarith [sq_nonneg (f x - f (x + a))]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, h1] at h2
  rw [h0]
  unfold corr2
  linarith

end WalshShift

open WalshShift OMA.S_mo_224357_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_224357_c2.main := by
  refine ⟨fun m f g u => wht_corr f g u, ?_, fun m f a => corr_max f a, ?_⟩
  · intro m f g a
    have h1 := wht_inv (corr2 f g) a
    have h2 : ∑ u : Fin m → ZMod 2, chi a u * wht f u * wht g u
        = ∑ u : Fin m → ZMod 2, chi a u * wht (corr2 f g) u := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [wht_corr, mul_assoc]
    have h3 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    rw [h2, h1, ← mul_assoc, one_div, inv_mul_cancel₀ h3, one_mul]
  · intro n a b ha hb σ
    exact (ha.monovary hb).sum_mul_comp_perm_le_sum_mul
