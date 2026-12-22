import OMAStatements.S_mo_334171

namespace OMA.HZ
open OMA.S_mo_334171

theorem ext2 {R : Type} {f g : Fin 2 → Fin 2 → R} (a : f 0 0 = g 0 0) (b : f 0 1 = g 0 1)
    (c : f 1 0 = g 1 0) (d : f 1 1 = g 1 1) : f = g := by
  funext i j
  match i, j with
  | 0, 0 => exact a
  | 0, 1 => exact b
  | 1, 0 => exact c
  | 1, 1 => exact d

section
variable {R : Type} [CommRing R]

theorem k1 {z y : R} (h : z * y = 1) : z * z * (y * y) = 1 := by
  rw [mul_assoc, ← mul_assoc z y y, h, one_mul, h]

theorem k2 {z y : R} (h : z * y = 1) (s : R) : z * z * (s * y) = s * z := by
  rw [mul_comm s y, ← mul_assoc, mul_assoc z z y, h, mul_one, mul_comm]

theorem k3 {z y : R} (h : z * y = 1) (a : R) : z * (a * y) = a := by
  rw [mul_comm a y, ← mul_assoc, h, one_mul]

theorem pw {t u : R} (h : t * u = 1) (k : ℕ) : t ^ k * u ^ k = 1 := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mul]
  | succ n i => rw [pow_succ, pow_succ, mul_comm (u ^ n) u, mul_assoc, ← mul_assoc t u, h, one_mul, i]

theorem sz (a : R) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zs (a : R) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]

theorem p1 (z y s : R) (h : z * y = 1) :
    matDet (bundleTrans z s) = z * z ∧
      matMul (bundleTrans z s) (bundleTransInv y s) = matOne ∧
      matMul (bundleTransInv y s) (bundleTrans z s) = matOne ∧
      bundleTrans z 0 = matDiag (z * z) 1 := by
  have h' : y * z = 1 := by rw [mul_comm, h]
  refine ⟨?_, ext2 ?_ ?_ ?_ ?_, ext2 ?_ ?_ ?_ ?_, ext2 rfl ?_ rfl rfl⟩
  · show z * z * 1 - s * z * 0 = z * z
    rw [mul_one, mul_zero, sz]
  · show z * z * (y * y) + s * z * 0 = 1
    rw [k1 h, mul_zero, add_zero]
  · show z * z * -(s * y) + s * z * 1 = 0
    rw [mul_neg, k2 h, mul_one, neg_add_cancel]
  · show (0 : R) * (y * y) + 1 * 0 = 0
    rw [zero_mul, mul_zero, add_zero]
  · show (0 : R) * -(s * y) + 1 * 1 = 1
    rw [zero_mul, mul_one, zero_add]
  · show y * y * (z * z) + -(s * y) * 0 = 1
    rw [k1 h', mul_zero, add_zero]
  · show y * y * (s * z) + -(s * y) * 1 = 0
    rw [k2 h', mul_one, add_neg_cancel]
  · show (0 : R) * (z * z) + 1 * 0 = 0
    rw [zero_mul, mul_zero, add_zero]
  · show (0 : R) * (s * z) + 1 * 1 = 1
    rw [zero_mul, mul_one, zero_add]
  · show (0 : R) * z = 0
    rw [zero_mul]

theorem p2 (z y w v : R) (h : z * y = 1) (g : w * v = 1) :
    matDet (gaugeInf y w) = -w ∧
      matMul (gaugeInf y w) (gaugeInfInv y v) = matOne ∧
      matDet (gaugeZero z v) = -v ∧
      matMul (gaugeZero z v) (gaugeZeroInv z w) = matOne ∧
      matMul (matMul (gaugeInf y w) (bundleTrans z w)) (gaugeZero z v) = matDiag z z := by
  have h' : y * z = 1 := by rw [mul_comm, h]
  have g' : v * w = 1 := by rw [mul_comm, g]
  have e00 : 1 * (z * z) + 0 * (0 : R) = z * z := by rw [one_mul, zero_mul, add_zero]
  have e01 : 1 * (w * z) + 0 * (1 : R) = w * z := by rw [one_mul, zero_mul, add_zero]
  have e10 : y * (z * z) + -w * 0 = z := by rw [k3 h', mul_zero, add_zero]
  have e11 : y * (w * z) + -w * 1 = 0 := by rw [k3 h', mul_one, add_neg_cancel]
  have e : w * z * v = z := by rw [mul_comm w z, mul_assoc, g, mul_one]
  refine ⟨?_, ext2 ?_ ?_ ?_ ?_, ?_, ext2 ?_ ?_ ?_ ?_, ext2 ?_ ?_ ?_ ?_⟩
  · show 1 * -w - 0 * y = -w
    rw [one_mul, zero_mul, sz]
  · show (1 : R) * 1 + 0 * (v * y) = 1
    rw [one_mul, zero_mul, add_zero]
  · show (1 : R) * 0 + 0 * -v = 0
    rw [mul_zero, zero_mul, add_zero]
  · show y * 1 + -w * (v * y) = 0
    rw [mul_one, neg_mul, ← mul_assoc, g, one_mul, add_neg_cancel]
  · show y * 0 + -w * -v = 1
    rw [mul_zero, zero_add, neg_mul, mul_neg, neg_neg, g]
  · show 0 * -(v * z) - 1 * v = -v
    rw [zero_mul, one_mul, zs]
  · show 0 * z + 1 * (1 : R) = 1
    rw [zero_mul, one_mul, zero_add]
  · show 0 * w + 1 * (0 : R) = 0
    rw [zero_mul, mul_zero, add_zero]
  · show v * z + -(v * z) * 1 = 0
    rw [mul_one, add_neg_cancel]
  · show v * w + -(v * z) * 0 = 1
    rw [mul_zero, add_zero, g']
  · show (1 * (z * z) + 0 * 0) * 0 + (1 * (w * z) + 0 * 1) * v = z
    rw [e01, e, mul_zero, zero_add]
  · show (1 * (z * z) + 0 * 0) * 1 + (1 * (w * z) + 0 * 1) * -(v * z) = 0
    rw [e00, e01, mul_neg, ← mul_assoc, e, mul_one, add_neg_cancel]
  · show (y * (z * z) + -w * 0) * 0 + (y * (w * z) + -w * 1) * v = 0
    rw [e11, mul_zero, zero_mul, add_zero]
  · show (y * (z * z) + -w * 0) * 1 + (y * (w * z) + -w * 1) * -(v * z) = z
    rw [e10, e11, zero_mul, mul_one, add_zero]

/-- The second column of `B(0)` vanishes, so `B(0)` cannot be invertible. -/
theorem p3 {a b c d p q r s : R} (n : (0 : R) ≠ 1) (hb : 0 = b) (hd : 0 = d)
    (h : matMul (fun i j => if i = 0 ∧ j = 0 then a else if i = 0 ∧ j = 1 then b
          else if i = 1 ∧ j = 0 then c else d)
          (fun i j => if i = 0 ∧ j = 0 then p else if i = 0 ∧ j = 1 then q
          else if i = 1 ∧ j = 0 then r else s) = matOne) : False := by
  subst hb; subst hd
  have h00 : a * p + 0 * r = 1 := congrFun (congrFun h 0) 0
  have h01 : a * q + 0 * s = 0 := congrFun (congrFun h 0) 1
  have h11 : c * q + 0 * s = 1 := congrFun (congrFun h 1) 1
  rw [zero_mul, add_zero] at h00 h01 h11
  apply n
  calc (0 : R) = a * q * (p * c) := by rw [h01, zero_mul]
    _ = a * p * (c * q) := by
      rw [mul_assoc, mul_assoc, mul_comm c q, ← mul_assoc q p c, mul_comm q p, mul_assoc p q c]
    _ = 1 := by rw [h00, h11, one_mul]
end
end OMA.HZ

open OMA.HZ OMA.S_mo_334171 in
theorem OMA.solution : type_of% @OMA.S_mo_334171.main :=
  ⟨fun z y s h => p1 z y s h, fun k z y _ _ h g => p2 z y _ _ h (pw g k),
    fun n ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h01, _, h11, h⟩ =>
      p3 n (congrFun h01 1) (congrFun h11 1) h⟩
