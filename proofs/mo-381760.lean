import OMAStatements.S_mo_381760
import Mathlib

/-! Own proof of mo-381760 (lane D261): Gordon-Wilson normal modifications, Levi-Civita shift,
curvature invariance, semidirect products and the spiral Heintze example. -/

namespace D261M381

open OMA.S_mo_381760

section AddHom

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem ah_sub (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) (x y : A) :
    f (x - y) = f x - f y := by
  have h1 := hf (x - y) y
  rw [sub_add_cancel] at h1
  rw [h1]
  abel

theorem ah_zero (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h1 := ah_sub f hf 0 0
  rw [sub_self, sub_self] at h1
  exact h1

theorem ah_neg (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x := by
  have h1 := ah_sub f hf 0 x
  rw [zero_sub, ah_zero f hf, zero_sub] at h1
  exact h1

end AddHom

section Gen

variable {K : Type*} [CommRing K] {m : ℕ}

theorem bl_add_l {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (h : isBilinearOp B)
    (X Y Z : Fin m → K) : B (X + Y) Z = B X Z + B Y Z := (h.2 Z).1 X Y

theorem bl_add_r {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (h : isBilinearOp B)
    (X Y Z : Fin m → K) : B X (Y + Z) = B X Y + B X Z := (h.1 X).1 Y Z

theorem bl_sub_l {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (h : isBilinearOp B)
    (X Y Z : Fin m → K) : B (X - Y) Z = B X Z - B Y Z :=
  ah_sub (fun X => B X Z) (h.2 Z).1 X Y

theorem bl_sub_r {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (h : isBilinearOp B)
    (X Y Z : Fin m → K) : B X (Y - Z) = B X Y - B X Z :=
  ah_sub (fun Y => B X Y) (h.1 X).1 Y Z

theorem bl_neg_l {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (h : isBilinearOp B)
    (X Z : Fin m → K) : B (-X) Z = -B X Z :=
  ah_neg (fun X => B X Z) (h.2 Z).1 X

theorem bl_neg_r {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (h : isBilinearOp B)
    (X Y : Fin m → K) : B X (-Y) = -B X Y :=
  ah_neg (fun Y => B X Y) (h.1 X).1 Y

theorem bl_smul_l {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (h : isBilinearOp B)
    (c : K) (X Y : Fin m → K) : B (c • X) Y = c • B X Y := (h.2 Y).2 c X

theorem bl_smul_r {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (h : isBilinearOp B)
    (c : K) (X Y : Fin m → K) : B X (c • Y) = c • B X Y := (h.1 X).2 c Y

theorem anti {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (h : isLieAlgebra B)
    (X Y : Fin m → K) : B X Y = -B Y X := by
  have h1 := h.2.1 (X + Y)
  rw [bl_add_l h.1, bl_add_r h.1, bl_add_r h.1, h.2.1 X, h.2.1 Y] at h1
  linear_combination h1

theorem der {B φ : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hN : isNormalMod B φ)
    (A Y Z : Fin m → K) : φ A (B Y Z) = B (φ A Y) Z + B Y (φ A Z) := (hN.2.1 A).2 Y Z

theorem p1_kill {B φ : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hN : isNormalMod B φ)
    (X Y Z : Fin m → K) : φ (modBracket B φ X Y) Z = 0 := by
  simp only [modBracket, bl_sub_l hN.1, bl_add_l hN.1, hN.2.2.1, hN.2.2.2.1, add_zero, sub_zero]

theorem p1_lie {B φ : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hL : isLieAlgebra B)
    (hN : isNormalMod B φ) : isLieAlgebra (modBracket B φ) := by
  have hb := hL.1
  have hp := hN.1
  refine ⟨⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩,
    fun X => ?_, fun X Y Z => ?_⟩
  · simp only [modBracket, bl_add_r hb, bl_add_r hp, bl_add_l hp]
    abel
  · simp only [modBracket, bl_smul_r hb, bl_smul_r hp, bl_smul_l hp, smul_add, smul_sub]
  · simp only [modBracket, bl_add_l hb, bl_add_l hp, bl_add_r hp]
    abel
  · simp only [modBracket, bl_smul_l hb, bl_smul_l hp, bl_smul_r hp, smul_add, smul_sub]
  · simp only [modBracket, hL.2.1 X, zero_add, sub_self]
  · have hφbr := hN.2.2.1
    have hφφ := hN.2.2.2.1
    have hcm := hN.2.2.2.2
    simp only [modBracket, bl_add_l hb, bl_sub_l hb, bl_add_l hp, bl_sub_l hp, bl_add_r hp,
      bl_sub_r hp, hφbr, hφφ, der hN]
    linear_combination hL.2.2 X Y Z - anti hL X (φ Z Y) - anti hL Y (φ X Z) - anti hL Z (φ Y X)
      - hcm Z X Y + hcm Z Y X - hcm X Y Z

theorem dot_add_l (u v w : Fin m → K) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_add_r (u v w : Fin m → K) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_sub_l (u v w : Fin m → K) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_sub_r (u v w : Fin m → K) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_neg_l (u w : Fin m → K) : dot (-u) w = -dot u w := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem dot_neg_r (u w : Fin m → K) : dot u (-w) = -dot u w := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem dot_zero_l (w : Fin m → K) : dot 0 w = 0 := by
  simp [dot]

theorem dot_zero_r (w : Fin m → K) : dot w 0 = 0 := by
  simp [dot]

theorem dot_smul_l (c : K) (u w : Fin m → K) : dot (c • u) w = c * dot u w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem dot_comm' (u v : Fin m → K) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dot_std (u : Fin m → K) (i : Fin m) : dot u (stdBasis i) = u i := by
  simp [dot, stdBasis]

theorem skw {P : (Fin m → K) → (Fin m → K)} (hs : isSkewSymm P) (A C : Fin m → K) :
    dot (P A) C = -dot (P C) A := by
  have h1 := hs A C
  rw [dot_comm' A] at h1
  linear_combination h1

theorem vec_eq (w : Fin m → K) : w = ∑ i, w i • stdBasis i := by
  funext j
  simp [stdBasis, Finset.sum_apply]

theorem lm_sum {L : (Fin m → K) → (Fin m → K)} (h : isLinearMap L) (s : Finset (Fin m))
    (f : Fin m → Fin m → K) : L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ah_zero L h.1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.1, ih]

theorem dot_sum_l (s : Finset (Fin m)) (f : Fin m → Fin m → K) (w : Fin m → K) :
    dot (∑ i ∈ s, f i) w = ∑ i ∈ s, dot (f i) w := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact dot_zero_l w
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_l, ih]

theorem lin_dot {L : (Fin m → K) → (Fin m → K)} (h : isLinearMap L) (w Y : Fin m → K) :
    dot (L w) Y = ∑ i, w i * dot (L (stdBasis i)) Y := by
  conv_lhs => rw [vec_eq w]
  rw [lm_sum h, dot_sum_l]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [h.2, dot_smul_l]

end Gen

section Field

variable {K : Type*} [Field K] {m : ℕ}

theorem dot_lc {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hb : isBilinearOp B)
    (Y Z w : Fin m → K) :
    dot (leviCivita B Y Z) w =
      (1 / 2 : K) * (dot (B Y Z) w - dot (B Z w) Y + dot (B w Y) Z) := by
  have e1 : dot (B Z w) Y = ∑ i, w i * dot (B Z (stdBasis i)) Y := lin_dot (hb.1 Z) w Y
  have e2 : dot (B w Y) Z = ∑ i, w i * dot (B (stdBasis i) Y) Z := lin_dot (hb.2 Y) w Z
  have e0 : dot (B Y Z) w = ∑ i, w i * dot (B Y Z) (stdBasis i) := by
    simp only [dot_std]
    unfold dot
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [e0, e1, e2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  show ∑ i, (1 / 2 : K) * (dot (B Y Z) (stdBasis i) - dot (B Z (stdBasis i)) Y
      + dot (B (stdBasis i) Y) Z) * w i = _
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem lc_add_r {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hb : isBilinearOp B)
    (X A C : Fin m → K) :
    leviCivita B X (A + C) = leviCivita B X A + leviCivita B X C := by
  funext i
  simp only [leviCivita, Pi.add_apply, bl_add_r hb, bl_add_l hb, dot_add_l, dot_add_r]
  ring

theorem lc_add_l {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hb : isBilinearOp B)
    (A C Z : Fin m → K) :
    leviCivita B (A + C) Z = leviCivita B A Z + leviCivita B C Z := by
  funext i
  simp only [leviCivita, Pi.add_apply, bl_add_r hb, bl_add_l hb, dot_add_l, dot_add_r]
  ring

theorem lc_sub_l {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hb : isBilinearOp B)
    (A C Z : Fin m → K) :
    leviCivita B (A - C) Z = leviCivita B A Z - leviCivita B C Z := by
  funext i
  simp only [leviCivita, Pi.sub_apply, bl_sub_r hb, bl_sub_l hb, dot_sub_l, dot_sub_r]
  ring

theorem lc_der {B : (Fin m → K) → (Fin m → K) → (Fin m → K)} {P : (Fin m → K) → (Fin m → K)}
    (hb : isBilinearOp B) (hd : ∀ Y Z, P (B Y Z) = B (P Y) Z + B Y (P Z))
    (hs : isSkewSymm P) (Y Z : Fin m → K) :
    P (leviCivita B Y Z) = leviCivita B (P Y) Z + leviCivita B Y (P Z) := by
  funext i
  have h0 : P (leviCivita B Y Z) i = -dot (leviCivita B Y Z) (P (stdBasis i)) := by
    have h := hs (leviCivita B Y Z) (stdBasis i)
    rw [dot_std] at h
    linear_combination h
  have h1 := dot_lc hb Y Z (P (stdBasis i))
  have t1 : dot (P (B Y Z)) (stdBasis i) =
      dot (B (P Y) Z) (stdBasis i) + dot (B Y (P Z)) (stdBasis i) := by
    rw [hd, dot_add_l]
  have s1 := hs (B Y Z) (stdBasis i)
  have t3 : dot (P (B Z (stdBasis i))) Y =
      dot (B (P Z) (stdBasis i)) Y + dot (B Z (P (stdBasis i))) Y := by
    rw [hd, dot_add_l]
  have s3 := hs (B Z (stdBasis i)) Y
  have t4 : dot (P (B (stdBasis i) Y)) Z =
      dot (B (P (stdBasis i)) Y) Z + dot (B (stdBasis i) (P Y)) Z := by
    rw [hd, dot_add_l]
  have s4 := hs (B (stdBasis i) Y) Z
  rw [Pi.add_apply]
  conv_rhs => simp only [leviCivita]
  linear_combination h0 - h1 - (1 / 2 : K) * s1 + (1 / 2 : K) * t1 - (1 / 2 : K) * t3
    + (1 / 2 : K) * s3 - (1 / 2 : K) * s4 + (1 / 2 : K) * t4

theorem p2_lc [CharZero K] {B φ : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hs : ∀ X, isSkewSymm (φ X))
    (X Y : Fin m → K) :
    leviCivita (modBracket B φ) X Y = leviCivita B X Y + φ X Y := by
  funext i
  have k1 := skw (hs Y) X (stdBasis i)
  have k2 := skw (hs (stdBasis i)) Y X
  have k3 := skw (hs X) (stdBasis i) Y
  have st := dot_std (φ X Y) i
  simp only [leviCivita, modBracket, Pi.add_apply, dot_add_l, dot_sub_l]
  linear_combination (-1 / 2 : K) * k1 + (1 / 2 : K) * k2 - (1 / 2 : K) * k3 + st

theorem p2_curv [CharZero K] {B φ : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hL : isLieAlgebra B)
    (hN : isNormalMod B φ) (hs : ∀ X, isSkewSymm (φ X)) (X Y Z : Fin m → K) :
    riemannCurv (modBracket B φ) X Y Z = riemannCurv B X Y Z := by
  have hb := hL.1
  have hp := hN.1
  have hLC := p2_lc (B := B) hs
  have dX := lc_der (P := φ X) hb (der hN X) (hs X) Y Z
  have dY := lc_der (P := φ Y) hb (der hN Y) (hs Y) X Z
  have cm := hN.2.2.2.2 X Y Z
  have k := p1_kill hN X Y Z
  simp only [riemannCurv, hLC, k]
  simp only [lc_add_r hb, bl_add_r hp, modBracket, lc_add_l hb, lc_sub_l hb, add_zero]
  linear_combination dX - dY + cm

end Field

section SDP

variable {K : Type*} [CommRing K] {k n : ℕ}

def pA (X : Fin (k + n) → K) : Fin k → K := fun i => X ⟨i.val, by omega⟩

def pN (X : Fin (k + n) → K) : Fin n → K := fun j => X ⟨k + j.val, by omega⟩

theorem pA_add (X Y : Fin (k + n) → K) : pA (X + Y) = pA X + pA Y := rfl
theorem pN_add (X Y : Fin (k + n) → K) : pN (X + Y) = pN X + pN Y := rfl
theorem pA_sub (X Y : Fin (k + n) → K) : pA (X - Y) = pA X - pA Y := rfl
theorem pN_sub (X Y : Fin (k + n) → K) : pN (X - Y) = pN X - pN Y := rfl
theorem pA_smul (c : K) (X : Fin (k + n) → K) : pA (c • X) = c • pA X := rfl
theorem pN_smul (c : K) (X : Fin (k + n) → K) : pN (c • X) = c • pN X := rfl
theorem pA_zero : pA (0 : Fin (k + n) → K) = 0 := rfl
theorem pN_zero : pN (0 : Fin (k + n) → K) = 0 := rfl

theorem ext_AN {X Y : Fin (k + n) → K} (h1 : pA X = pA Y) (h2 : pN X = pN Y) : X = Y := by
  funext r
  obtain ⟨r, hr⟩ := r
  by_cases h : r < k
  · exact congrFun h1 ⟨r, h⟩
  · have e : X ⟨k + (r - k), by omega⟩ = Y ⟨k + (r - k), by omega⟩ :=
      congrFun h2 ⟨r - k, by omega⟩
    have q : (⟨k + (r - k), by omega⟩ : Fin (k + n)) = ⟨r, hr⟩ :=
      Fin.ext (show k + (r - k) = r by omega)
    exact (congrArg X q).symm.trans (e.trans (congrArg Y q))

theorem sdp_A (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K)) (X Y : Fin (k + n) → K) :
    pA (sdpBracket brN D X Y) = 0 := by
  funext i
  simp [sdpBracket, pA]

theorem sdp_N (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K)) (X Y : Fin (k + n) → K) :
    pN (sdpBracket brN D X Y) = brN (pN X) (pN Y) + D (pA X) (pN Y) - D (pA Y) (pN X) := by
  funext j
  have h : ¬ (k + j.val < k) := by omega
  simp only [sdpBracket, pN, pA, Pi.add_apply, Pi.sub_apply, h, ↓reduceDIte,
    Nat.add_sub_cancel_left, Fin.eta]
  try rfl

theorem smm_A (Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)) (X Y : Fin (k + n) → K) :
    pA (sdpModMap Kact X Y) = 0 := by
  funext i
  simp [sdpModMap, pA]

theorem smm_N (Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)) (X Y : Fin (k + n) → K) :
    pN (sdpModMap Kact X Y) = -(Kact (pA X) (pN Y)) := by
  funext j
  have h : ¬ (k + j.val < k) := by omega
  simp only [sdpModMap, pN, pA, Pi.neg_apply, h, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta,
    zero_sub]
  try rfl

theorem dot_split (U W : Fin (k + n) → K) :
    dot U W = dot (pA U) (pA W) + dot (pN U) (pN W) := by
  simp only [dot]
  rw [Fin.sum_univ_add (fun i => U i * W i)]
  rfl

theorem sdp_lie (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K)) (hL : isLieAlgebra brN)
    (hDa : ∀ a b u, D (a + b) u = D a u + D b u) (hDs : ∀ (c : K) a u, D (c • a) u = c • D a u)
    (hDd : ∀ a, isDerivation brN (D a)) (hDc : ∀ a b u, D a (D b u) = D b (D a u)) :
    isLieAlgebra (sdpBracket brN D) := by
  have hb := hL.1
  have Dar : ∀ a u v, D a (u + v) = D a u + D a v := fun a => (hDd a).1.1
  have Dsr : ∀ a (c : K) u, D a (c • u) = c • D a u := fun a => (hDd a).1.2
  have Dsub : ∀ a u v, D a (u - v) = D a u - D a v := fun a => ah_sub (D a) (Dar a)
  have D0 : ∀ u, D 0 u = 0 := fun u => ah_zero (fun a => D a u) (fun a b => hDa a b u)
  have Dder : ∀ a u v, D a (brN u v) = brN (D a u) v + brN u (D a v) := fun a => (hDd a).2
  refine ⟨⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩,
    fun X => ?_, fun X Y Z => ?_⟩
  · apply ext_AN
    · simp only [sdp_A, pA_add, add_zero]
    · simp only [sdp_N, pN_add, pA_add, bl_add_r hb, Dar, hDa]
      abel
  · apply ext_AN
    · simp only [sdp_A, pA_smul, smul_zero]
    · simp only [sdp_N, pN_smul, pA_smul, bl_smul_r hb, Dsr, hDs, smul_add, smul_sub]
  · apply ext_AN
    · simp only [sdp_A, pA_add, add_zero]
    · simp only [sdp_N, pN_add, pA_add, bl_add_l hb, Dar, hDa]
      abel
  · apply ext_AN
    · simp only [sdp_A, pA_smul, smul_zero]
    · simp only [sdp_N, pN_smul, pA_smul, bl_smul_l hb, Dsr, hDs, smul_add, smul_sub]
  · apply ext_AN
    · simp only [sdp_A, pA_zero]
    · simp only [sdp_N, pN_zero, hL.2.1, zero_add, sub_self]
  · apply ext_AN
    · simp only [pA_add, sdp_A, add_zero, pA_zero]
    · simp only [pN_add, pN_zero, sdp_N, sdp_A, D0, bl_add_l hb, bl_sub_l hb, Dar, Dsub, Dder]
      linear_combination hL.2.2 (pN X) (pN Y) (pN Z) - anti hL (pN X) (D (pA Z) (pN Y))
        - anti hL (pN Y) (D (pA X) (pN Z)) - anti hL (pN Z) (D (pA Y) (pN X))
        - hDc (pA Z) (pA X) (pN Y) + hDc (pA Z) (pA Y) (pN X) - hDc (pA X) (pA Y) (pN Z)

theorem sdp_normal (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (S Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)) (hL : isLieAlgebra brN)
    (hSa : ∀ a b u, S (a + b) u = S a u + S b u)
    (hSd : ∀ a, isDerivation brN (S a))
    (hKa : ∀ a b u, Kact (a + b) u = Kact a u + Kact b u)
    (hKs : ∀ (c : K) a u, Kact (c • a) u = c • Kact a u)
    (hKd : ∀ a, isDerivation brN (Kact a))
    (hKK : ∀ a b u, Kact a (Kact b u) = Kact b (Kact a u))
    (hSK : ∀ a b u, S a (Kact b u) = Kact b (S a u)) :
    isNormalMod (sdpBracket brN (fun a u => S a u + Kact a u)) (sdpModMap Kact) := by
  have hb := hL.1
  have Kar : ∀ a u v, Kact a (u + v) = Kact a u + Kact a v := fun a => (hKd a).1.1
  have Ksr : ∀ a (c : K) u, Kact a (c • u) = c • Kact a u := fun a => (hKd a).1.2
  have Ksub : ∀ a u v, Kact a (u - v) = Kact a u - Kact a v := fun a => ah_sub (Kact a) (Kar a)
  have Kneg : ∀ a u, Kact a (-u) = -Kact a u := fun a => ah_neg (Kact a) (Kar a)
  have K0 : ∀ u, Kact 0 u = 0 := fun u => ah_zero (fun a => Kact a u) (fun a b => hKa a b u)
  have Kder : ∀ a u v, Kact a (brN u v) = brN (Kact a u) v + brN u (Kact a v) :=
    fun a => (hKd a).2
  have Sar : ∀ a u v, S a (u + v) = S a u + S a v := fun a => (hSd a).1.1
  have Sneg : ∀ a u, S a (-u) = -S a u := fun a => ah_neg (S a) (Sar a)
  have S0 : ∀ u, S 0 u = 0 := fun u => ah_zero (fun a => S a u) (fun a b => hSa a b u)
  have hφb : isBilinearOp (sdpModMap Kact) := by
    refine ⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩
    · apply ext_AN
      · simp only [smm_A, pA_add, add_zero]
      · simp only [smm_N, pN_add, Kar, neg_add]
    · apply ext_AN
      · simp only [smm_A, pA_smul, smul_zero]
      · simp only [smm_N, pN_smul, Ksr, smul_neg]
    · apply ext_AN
      · simp only [smm_A, pA_add, add_zero]
      · simp only [smm_N, pN_add, pA_add, hKa, neg_add]
    · apply ext_AN
      · simp only [smm_A, pA_smul, smul_zero]
      · simp only [smm_N, pN_smul, pA_smul, hKs, smul_neg]
  refine ⟨hφb, fun X => ⟨hφb.1 X, fun Y Z => ?_⟩, fun X Y Z => ?_, fun X Y Z => ?_,
    fun X Y Z => ?_⟩
  · apply ext_AN
    · simp only [smm_A, pA_add, sdp_A, add_zero]
    · simp only [smm_N, pN_add, sdp_N, smm_A, S0, K0, add_zero, Kar, Ksub, Kder, Sneg, Kneg,
        bl_neg_l hb, bl_neg_r hb, sub_zero]
      linear_combination hSK (pA Y) (pA X) (pN Z) - hKK (pA X) (pA Y) (pN Z)
        - hSK (pA Z) (pA X) (pN Y) + hKK (pA X) (pA Z) (pN Y)
  · apply ext_AN
    · simp only [smm_A, pA_zero]
    · simp only [smm_N, sdp_A, K0, neg_zero, pN_zero]
  · apply ext_AN
    · simp only [smm_A, pA_zero]
    · simp only [smm_N, smm_A, K0, neg_zero, pN_zero]
  · apply ext_AN
    · simp only [smm_A]
    · simp only [smm_N, Kneg, neg_neg]
      exact hKK (pA X) (pA Y) (pN Z)

theorem sdp_skew (Kact : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (hKsk : ∀ a, isSkewSymm (Kact a)) (X : Fin (k + n) → K) :
    isSkewSymm (sdpModMap Kact X) := by
  intro Y Z
  rw [dot_split (sdpModMap Kact X Y) Z, dot_split Y (sdpModMap Kact X Z)]
  simp only [smm_A, smm_N, dot_zero_l, dot_zero_r, dot_neg_l, dot_neg_r]
  linear_combination (-1 : K) * hKsk (pA X) (pN Y) (pN Z)

theorem sdp_mod_eq (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (S Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)) :
    modBracket (sdpBracket brN (fun a u => S a u + Kact a u)) (sdpModMap Kact) =
      sdpBracket brN S := by
  funext X Y
  apply ext_AN
  · simp only [modBracket, pA_add, pA_sub, sdp_A, smm_A, add_zero, sub_zero]
  · simp only [modBracket, pN_add, pN_sub, sdp_N, smm_N]
    abel

end SDP

theorem part4a {K : Type*} [Field K] [CharZero K] {k n : ℕ} (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (S Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)) (hL : isLieAlgebra brN)
    (hSa : ∀ a b u, S (a + b) u = S a u + S b u)
    (hSs : ∀ (c : K) a u, S (c • a) u = c • S a u)
    (hSd : ∀ a, isDerivation brN (S a))
    (hKa : ∀ a b u, Kact (a + b) u = Kact a u + Kact b u)
    (hKs : ∀ (c : K) a u, Kact (c • a) u = c • Kact a u)
    (hKd : ∀ a, isDerivation brN (Kact a))
    (hKsk : ∀ a, isSkewSymm (Kact a))
    (hSS : ∀ a b u, S a (S b u) = S b (S a u))
    (hKK : ∀ a b u, Kact a (Kact b u) = Kact b (Kact a u))
    (hSK : ∀ a b u, S a (Kact b u) = Kact b (S a u)) :
    isLieAlgebra (sdpBracket brN (fun a u => S a u + Kact a u)) ∧
    isNormalMod (sdpBracket brN (fun a u => S a u + Kact a u)) (sdpModMap Kact) ∧
    (∀ X, isSkewSymm (sdpModMap Kact X)) ∧
    modBracket (sdpBracket brN (fun a u => S a u + Kact a u)) (sdpModMap Kact) =
      sdpBracket brN S ∧
    (∀ X Y Z, riemannCurv (sdpBracket brN S) X Y Z =
      riemannCurv (sdpBracket brN (fun a u => S a u + Kact a u)) X Y Z) := by
  have hDa : ∀ a b u, (fun a u => S a u + Kact a u) (a + b) u =
      (fun a u => S a u + Kact a u) a u + (fun a u => S a u + Kact a u) b u := by
    intro a b u
    show S (a + b) u + Kact (a + b) u = (S a u + Kact a u) + (S b u + Kact b u)
    rw [hSa, hKa]
    abel
  have hDs : ∀ (c : K) a u, (fun a u => S a u + Kact a u) (c • a) u =
      c • (fun a u => S a u + Kact a u) a u := by
    intro c a u
    show S (c • a) u + Kact (c • a) u = c • (S a u + Kact a u)
    rw [hSs, hKs, smul_add]
  have hDd : ∀ a, isDerivation brN ((fun a u => S a u + Kact a u) a) := by
    intro a
    refine ⟨⟨fun X Y => ?_, fun c X => ?_⟩, fun X Y => ?_⟩
    · show S a (X + Y) + Kact a (X + Y) = (S a X + Kact a X) + (S a Y + Kact a Y)
      rw [(hSd a).1.1, (hKd a).1.1]
      abel
    · show S a (c • X) + Kact a (c • X) = c • (S a X + Kact a X)
      rw [(hSd a).1.2, (hKd a).1.2, smul_add]
    · show S a (brN X Y) + Kact a (brN X Y) =
        brN (S a X + Kact a X) Y + brN X (S a Y + Kact a Y)
      rw [(hSd a).2, (hKd a).2, bl_add_l hL.1, bl_add_r hL.1]
      abel
  have hDc : ∀ a b u, (fun a u => S a u + Kact a u) a ((fun a u => S a u + Kact a u) b u) =
      (fun a u => S a u + Kact a u) b ((fun a u => S a u + Kact a u) a u) := by
    intro a b u
    show S a (S b u + Kact b u) + Kact a (S b u + Kact b u) =
      S b (S a u + Kact a u) + Kact b (S a u + Kact a u)
    rw [(hSd a).1.1, (hKd a).1.1, (hSd b).1.1, (hKd b).1.1]
    linear_combination hSS a b u + hSK a b u - hSK b a u + hKK a b u
  have hDlie := sdp_lie brN (fun a u => S a u + Kact a u) hL hDa hDs hDd hDc
  have hN := sdp_normal brN S Kact hL hSa hSd hKa hKs hKd hKK hSK
  have hsk := sdp_skew Kact hKsk
  have hmod := sdp_mod_eq brN S Kact
  refine ⟨hDlie, hN, hsk, hmod, fun X Y Z => ?_⟩
  rw [← hmod]
  exact p2_curv hDlie hN hsk X Y Z

theorem part3 {A N D : Type*} [AddCommGroup A] [Group N] (σ κ : A → N → N)
    (d : (A × N) → (A × N) → D) (hσ : isGroupActionByAut σ) (hκ : isGroupActionByAut κ)
    (hc : ∀ a b v, σ a (κ b v) = κ b (σ a v))
    (h1 : ∀ p q r, d (sdpMul (fun a v => σ a (κ a v)) p q)
      (sdpMul (fun a v => σ a (κ a v)) p r) = d q r)
    (h2 : ∀ c q r, d (q.1, κ c q.2) (r.1, κ c r.2) = d q r) :
    isGroupActionByAut (fun a v => σ a (κ a v)) ∧
      (∀ p q r, sdpMul σ (sdpMul σ p q) r = sdpMul σ p (sdpMul σ q r)) ∧
      (∀ p, sdpMul σ (0, 1) p = p ∧ sdpMul σ p (0, 1) = p) ∧
      (∀ p, ∃ q, sdpMul σ p q = (0, 1) ∧ sdpMul σ q p = (0, 1)) ∧
      (∀ p q r, d (sdpMul σ p q) (sdpMul σ p r) = d q r) := by
  have σ1 : ∀ a, σ a 1 = 1 := by
    intro a
    have h := hσ.2.2 a 1 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  refine ⟨⟨fun v => ?_, fun a b v => ?_, fun a u v => ?_⟩, fun p q r => ?_,
    fun p => ⟨?_, ?_⟩, fun p => ⟨(-p.1, σ (-p.1) p.2⁻¹), ?_, ?_⟩, fun p q r => ?_⟩
  · show σ 0 (κ 0 v) = v
    rw [hκ.1, hσ.1]
  · show σ (a + b) (κ (a + b) v) = σ a (κ a (σ b (κ b v)))
    rw [hσ.2.1, hκ.2.1, ← hc b a (κ b v)]
  · show σ a (κ a (u * v)) = σ a (κ a u) * σ a (κ a v)
    rw [hκ.2.2, hσ.2.2]
  · refine Prod.ext ?_ ?_
    · show p.1 + q.1 + r.1 = p.1 + (q.1 + r.1)
      exact add_assoc _ _ _
    · show p.2 * σ p.1 q.2 * σ (p.1 + q.1) r.2 = p.2 * σ p.1 (q.2 * σ q.1 r.2)
      rw [hσ.2.2, hσ.2.1, mul_assoc]
  · refine Prod.ext ?_ ?_
    · show 0 + p.1 = p.1
      exact zero_add _
    · show 1 * σ 0 p.2 = p.2
      rw [one_mul, hσ.1]
  · refine Prod.ext ?_ ?_
    · show p.1 + 0 = p.1
      exact add_zero _
    · show p.2 * σ p.1 1 = p.2
      rw [σ1, mul_one]
  · refine Prod.ext ?_ ?_
    · show p.1 + -p.1 = 0
      simp
    · show p.2 * σ p.1 (σ (-p.1) p.2⁻¹) = 1
      rw [← hσ.2.1]
      simp [hσ.1]
  · refine Prod.ext ?_ ?_
    · show -p.1 + p.1 = 0
      simp
    · show σ (-p.1) p.2⁻¹ * σ (-p.1) p.2 = 1
      rw [← hσ.2.2]
      simp [σ1]
  · have e : ∀ x : A × N, sdpMul σ p x =
        sdpMul (fun a v => σ a (κ a v)) p (x.1, κ (-p.1) x.2) := by
      intro x
      refine Prod.ext rfl ?_
      show p.2 * σ p.1 x.2 = p.2 * σ p.1 (κ p.1 (κ (-p.1) x.2))
      rw [← hκ.2.1]
      simp [hκ.1]
    rw [e q, e r, h1]
    exact h2 (-p.1) q r

section Spiral

variable {K : Type*} [CommRing K]

theorem sp0 (α β : K) (X Y : Fin 3 → K) : spiralHeintzeBracket α β X Y 0 = 0 := by
  first
  | rfl
  | simp [spiralHeintzeBracket]

theorem sp1 (α β : K) (X Y : Fin 3 → K) :
    spiralHeintzeBracket α β X Y 1 = X 0 * (α * Y 1 - β * Y 2) - Y 0 * (α * X 1 - β * X 2) := by
  first
  | rfl
  | simp [spiralHeintzeBracket]

theorem sp2 (α β : K) (X Y : Fin 3 → K) :
    spiralHeintzeBracket α β X Y 2 = X 0 * (β * Y 1 + α * Y 2) - Y 0 * (β * X 1 + α * X 2) := by
  first
  | rfl
  | simp [spiralHeintzeBracket]

theorem sm0 (β : K) (X Y : Fin 3 → K) : spiralModMap β X Y 0 = 0 := by
  first
  | rfl
  | simp [spiralModMap]

theorem sm1 (β : K) (X Y : Fin 3 → K) : spiralModMap β X Y 1 = X 0 * (β * Y 2) := by
  first
  | rfl
  | simp [spiralModMap]

theorem sm2 (β : K) (X Y : Fin 3 → K) : spiralModMap β X Y 2 = -(X 0 * (β * Y 1)) := by
  first
  | rfl
  | simp [spiralModMap]

theorem ext3 {X Y : Fin 3 → K} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) (h2 : X 2 = Y 2) : X = Y := by
  funext r
  fin_cases r
  · exact h0
  · exact h1
  · exact h2

theorem dot3 (u v : Fin 3 → K) : dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [dot, Fin.sum_univ_three]

theorem s00 : (stdBasis (0 : Fin 3) : Fin 3 → K) 0 = 1 := by
  show (if (0 : Fin 3) = 0 then (1 : K) else 0) = 1
  exact if_pos rfl
theorem s01 : (stdBasis (0 : Fin 3) : Fin 3 → K) 1 = 0 := by
  show (if (1 : Fin 3) = 0 then (1 : K) else 0) = 0
  exact if_neg (by decide)
theorem s02 : (stdBasis (0 : Fin 3) : Fin 3 → K) 2 = 0 := by
  show (if (2 : Fin 3) = 0 then (1 : K) else 0) = 0
  exact if_neg (by decide)
theorem s10 : (stdBasis (1 : Fin 3) : Fin 3 → K) 0 = 0 := by
  show (if (0 : Fin 3) = 1 then (1 : K) else 0) = 0
  exact if_neg (by decide)
theorem s11 : (stdBasis (1 : Fin 3) : Fin 3 → K) 1 = 1 := by
  show (if (1 : Fin 3) = 1 then (1 : K) else 0) = 1
  exact if_pos rfl
theorem s12 : (stdBasis (1 : Fin 3) : Fin 3 → K) 2 = 0 := by
  show (if (2 : Fin 3) = 1 then (1 : K) else 0) = 0
  exact if_neg (by decide)
theorem s20 : (stdBasis (2 : Fin 3) : Fin 3 → K) 0 = 0 := by
  show (if (0 : Fin 3) = 2 then (1 : K) else 0) = 0
  exact if_neg (by decide)
theorem s21 : (stdBasis (2 : Fin 3) : Fin 3 → K) 1 = 0 := by
  show (if (1 : Fin 3) = 2 then (1 : K) else 0) = 0
  exact if_neg (by decide)
theorem s22 : (stdBasis (2 : Fin 3) : Fin 3 → K) 2 = 1 := by
  show (if (2 : Fin 3) = 2 then (1 : K) else 0) = 1
  exact if_pos rfl

end Spiral

section SpiralField

variable {K : Type*} [Field K] [CharZero K]

theorem lcS0 (α : K) (X Y : Fin 3 → K) :
    leviCivita (spiralHeintzeBracket α 0) X Y 0 = α * (X 1 * Y 1 + X 2 * Y 2) := by
  simp only [leviCivita, dot3, sp0, sp1, sp2, s00, s01, s02, s10, s11, s12, s20, s21, s22]
  ring

theorem lcS1 (α : K) (X Y : Fin 3 → K) :
    leviCivita (spiralHeintzeBracket α 0) X Y 1 = -(α * X 1 * Y 0) := by
  simp only [leviCivita, dot3, sp0, sp1, sp2, s00, s01, s02, s10, s11, s12, s20, s21, s22]
  ring

theorem lcS2 (α : K) (X Y : Fin 3 → K) :
    leviCivita (spiralHeintzeBracket α 0) X Y 2 = -(α * X 2 * Y 0) := by
  simp only [leviCivita, dot3, sp0, sp1, sp2, s00, s01, s02, s10, s11, s12, s20, s21, s22]
  ring

theorem curv0 (α : K) (X Y : Fin 3 → K) :
    dot (riemannCurv (spiralHeintzeBracket α 0) X Y Y) X =
      -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
  simp only [riemannCurv, dot3, Pi.sub_apply, lcS0, lcS1, lcS2, sp0, sp1, sp2]
  ring

theorem spiral_lie (α γ : K) : isLieAlgebra (spiralHeintzeBracket α γ) := by
  refine ⟨⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩,
    fun X => ?_, fun X Y Z => ?_⟩ <;>
  (apply ext3 <;> (simp only [sp0, sp1, sp2, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] <;> ring))

theorem spiral_normal (α β : K) :
    isNormalMod (spiralHeintzeBracket α β) (spiralModMap β) := by
  have hφb : isBilinearOp (spiralModMap β) := by
    refine ⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩ <;>
    (apply ext3 <;> (simp only [sm0, sm1, sm2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring))
  refine ⟨hφb, fun X => ⟨hφb.1 X, fun Y Z => ?_⟩, fun X Y Z => ?_, fun X Y Z => ?_,
    fun X Y Z => ?_⟩ <;>
  (apply ext3 <;> (simp only [sp0, sp1, sp2, sm0, sm1, sm2, Pi.add_apply, Pi.zero_apply] <;> ring))

theorem spiral_skew (β : K) (X : Fin 3 → K) : isSkewSymm (spiralModMap β X) := by
  intro Y Z
  simp only [dot3, sm0, sm1, sm2]
  ring

theorem spiral_mod (α β : K) :
    modBracket (spiralHeintzeBracket α β) (spiralModMap β) = spiralHeintzeBracket α 0 := by
  funext X Y
  apply ext3 <;>
  (simp only [modBracket, Pi.add_apply, Pi.sub_apply, sp0, sp1, sp2, sm0, sm1, sm2] <;> ring)

end SpiralField

theorem part4b {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (α β : K) :
    isLieAlgebra (spiralHeintzeBracket α β) ∧
      isNormalMod (spiralHeintzeBracket α β) (spiralModMap β) ∧
      (∀ X, isSkewSymm (spiralModMap β X)) ∧
      modBracket (spiralHeintzeBracket α β) (spiralModMap β) = spiralHeintzeBracket α 0 ∧
      (β ≠ 0 → ∀ (lam : K) (v : Fin 3 → K),
        v 0 = 0 → (v 1 ≠ 0 ∨ v 2 ≠ 0) →
        spiralHeintzeBracket α β (stdBasis 0) v ≠ lam • v) ∧
      (∀ (X v : Fin 3 → K), v 0 = 0 →
        spiralHeintzeBracket α 0 X v = (α * X 0) • v) ∧
      (∀ X Y,
        dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X =
          -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
        dot (riemannCurv (spiralHeintzeBracket α 0) X Y Y) X =
          -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
        dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X ≤ 0) := by
  have hN := spiral_normal α β
  have hsk := spiral_skew β
  have hmod := spiral_mod α β
  have hcb : ∀ X Y : Fin 3 → K, dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X =
      -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
    intro X Y
    rw [← p2_curv (spiral_lie α β) hN hsk X Y Y, hmod]
    exact curv0 α X Y
  refine ⟨spiral_lie α β, hN, hsk, hmod, ?_, ?_, fun X Y => ⟨hcb X Y, curv0 α X Y, ?_⟩⟩
  · intro hβ lam v hv0 hv h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [sp1, sp2, Pi.smul_apply, smul_eq_mul, s00, s01, s02, hv0] at h1 h2
    have e1 : ((α - lam) ^ 2 + β ^ 2) * v 1 = 0 := by
      linear_combination (α - lam) * h1 + β * h2
    have e2 : ((α - lam) ^ 2 + β ^ 2) * v 2 = 0 := by
      linear_combination (-β) * h1 + (α - lam) * h2
    have hb2 : 0 < β ^ 2 := lt_of_le_of_ne (sq_nonneg β) (Ne.symm (pow_ne_zero 2 hβ))
    have hpos : 0 < (α - lam) ^ 2 + β ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) hb2
    have hv1 : v 1 = 0 := (mul_eq_zero.mp e1).resolve_left hpos.ne'
    have hv2 : v 2 = 0 := (mul_eq_zero.mp e2).resolve_left hpos.ne'
    rcases hv with h' | h'
    · exact h' hv1
    · exact h' hv2
  · intro X v hv0
    apply ext3 <;> (simp only [sp0, sp1, sp2, Pi.smul_apply, smul_eq_mul, hv0] <;> ring)
  · have hS : 0 ≤ dot X X * dot Y Y - dot X Y * dot X Y := by
      have e : dot X X * dot Y Y - dot X Y * dot X Y = (X 0 * Y 1 - X 1 * Y 0) ^ 2
          + (X 0 * Y 2 - X 2 * Y 0) ^ 2 + (X 1 * Y 2 - X 2 * Y 1) ^ 2 := by
        simp only [dot3]
        ring
      rw [e]
      positivity
    rw [hcb X Y]
    nlinarith [mul_nonneg (mul_self_nonneg α) hS]

end D261M381

theorem OMA.solution : type_of% @OMA.S_mo_381760.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ m br φ hL hN
    exact ⟨D261M381.p1_lie hL hN, D261M381.p1_kill hN⟩
  · intro K _ _ _ m br φ hL hN hs
    exact ⟨D261M381.p2_lc hs, D261M381.p2_curv hL hN hs,
      fun X Y => by rw [D261M381.p2_curv hL hN hs]⟩
  · intro A N D _ _ σ κ d hσ hκ hc hd1 hd2
    exact D261M381.part3 σ κ d hσ hκ hc hd1 hd2
  · intro K _ _ _ k n brN S Kact hL hSa hSs hSd hKa hKs hKd hKsk hSS hKK hSK Dfull
    exact D261M381.part4a brN S Kact hL hSa hSs hSd hKa hKs hKd hKsk hSS hKK hSK
  · intro K _ _ _ α β
    exact D261M381.part4b α β
