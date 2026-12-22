import OMAStatements.S_mo_473025
import Mathlib

namespace OMA.S_mo_473025

theorem d_ext {A : Type} {M N : Mat2 A} (h1 : M.a = N.a) (h2 : M.b = N.b) (h3 : M.c = N.c)
    (h4 : M.d = N.d) : M = N := by
  cases M
  cases N
  rw [Mat2.mk.injEq]
  exact ⟨h1, h2, h3, h4⟩

theorem d_mul_assoc {A : Type} [CommRing A] (M N Q : Mat2 A) :
    (M.mul N).mul Q = M.mul (N.mul Q) := by
  apply d_ext <;> simp only [Mat2.mul] <;> ring

theorem d_det_mul {A : Type} [CommRing A] (M N : Mat2 A) :
    (M.mul N).det = M.det * N.det := by
  simp only [Mat2.mul, Mat2.det]
  ring

theorem d_one_mul {A : Type} [CommRing A] (M : Mat2 A) : (Mat2.one : Mat2 A).mul M = M := by
  apply d_ext <;> simp only [Mat2.mul, Mat2.one] <;> ring

theorem d_inv_mat {A : Type} [CommRing A] (P : GL2 A) :
    P.inv.mat = ⟨P.detUnit.inv * P.mat.d, -(P.detUnit.inv * P.mat.b),
      -(P.detUnit.inv * P.mat.c), P.detUnit.inv * P.mat.a⟩ := rfl

theorem d_mul_inv {A : Type} [CommRing A] (P : GL2 A) : P.mat.mul P.inv.mat = Mat2.one := by
  have hdet : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
  have hinv : P.detUnit.inv * P.detUnit.1 = 1 := P.detUnit.inv_val
  rw [d_inv_mat]
  apply d_ext <;> simp only [Mat2.mul, Mat2.one]
  · linear_combination P.detUnit.inv * hdet + hinv
  · ring
  · ring
  · linear_combination P.detUnit.inv * hdet + hinv

theorem d_inv_mul {A : Type} [CommRing A] (P : GL2 A) : P.inv.mat.mul P.mat = Mat2.one := by
  have hdet : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
  have hinv : P.detUnit.inv * P.detUnit.1 = 1 := P.detUnit.inv_val
  rw [d_inv_mat]
  apply d_ext <;> simp only [Mat2.mul, Mat2.one]
  · linear_combination P.detUnit.inv * hdet + hinv
  · ring
  · ring
  · linear_combination P.detUnit.inv * hdet + hinv

theorem d_conj {A : Type} [CommRing A] (P : GL2 A) (R : Mat2 A) :
    P.mat.mul ((P.inv.mat.mul R).mul P.mat) = R.mul P.mat := by
  rw [← d_mul_assoc, ← d_mul_assoc, d_mul_inv, d_one_mul]

theorem d_det_conj {A : Type} [CommRing A] (P : GL2 A) (R : Mat2 A) :
    ((P.inv.mat.mul R).mul P.mat).det = R.det := by
  rw [d_det_mul, d_det_mul]
  have hone := congrArg Mat2.det (d_inv_mul P)
  rw [d_det_mul] at hone
  have h1' : (Mat2.one : Mat2 A).det = 1 := by
    simp only [Mat2.det, Mat2.one]
    ring
  rw [h1'] at hone
  linear_combination R.det * hone

theorem d_facts {A : Type} [CommRing A] (P : GL2 A) (R : Mat2 A) (x : A)
    (h1 : ((P.inv.mat.mul R).mul P.mat).a = x) (h2 : ((P.inv.mat.mul R).mul P.mat).c = 0)
    (h3 : ((P.inv.mat.mul R).mul P.mat).d = 1) :
    R.a * P.mat.a + R.b * P.mat.c = x * P.mat.a ∧
      R.c * P.mat.a + R.d * P.mat.c = x * P.mat.c ∧ R.a * R.d - R.b * R.c = x := by
  have E := d_conj P R
  have hdM := d_det_conj P R
  generalize (P.inv.mat.mul R).mul P.mat = M at E h1 h2 h3 hdM
  have Ea := congrArg Mat2.a E
  have Ec := congrArg Mat2.c E
  simp only [Mat2.mul] at Ea Ec
  have hdM' : M.a * M.d - M.b * M.c = R.a * R.d - R.b * R.c := hdM
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -Ea + P.mat.a * h1 + P.mat.b * h2
  · linear_combination -Ec + P.mat.c * h1 + P.mat.d * h2
  · linear_combination -hdM' + M.d * h1 + x * h3 - M.b * h2

theorem d_ord_of_col {A : Type} [CommRing A] (R : Mat2 A) (P : GL2 A) (x : A) (hx : IsUnit x)
    (hRa : R.a * P.mat.a + R.b * P.mat.c = x * P.mat.a)
    (hRc : R.c * P.mat.a + R.d * P.mat.c = x * P.mat.c)
    (hdet : R.a * R.d - R.b * R.c = x) :
    ((P.inv.mat.mul R).mul P.mat).a = x ∧ ((P.inv.mat.mul R).mul P.mat).c = 0 ∧
      ((P.inv.mat.mul R).mul P.mat).d = 1 := by
  have hdet0 : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
  have hinv : P.detUnit.inv * P.detUnit.1 = 1 := P.detUnit.inv_val
  have hdM := d_det_conj P R
  have ha : ((P.inv.mat.mul R).mul P.mat).a = x := by
    rw [d_mul_assoc]
    simp only [Mat2.mul, d_inv_mat]
    linear_combination (P.detUnit.inv * P.mat.d) * hRa - (P.detUnit.inv * P.mat.b) * hRc +
      x * P.detUnit.inv * hdet0 + x * hinv
  have hc : ((P.inv.mat.mul R).mul P.mat).c = 0 := by
    rw [d_mul_assoc]
    simp only [Mat2.mul, d_inv_mat]
    linear_combination (-(P.detUnit.inv * P.mat.c)) * hRa + (P.detUnit.inv * P.mat.a) * hRc
  refine ⟨ha, hc, ?_⟩
  generalize (P.inv.mat.mul R).mul P.mat = M at ha hc hdM ⊢
  have key : M.a * M.d - M.b * M.c = x := by
    have h' : M.a * M.d - M.b * M.c = R.a * R.d - R.b * R.c := hdM
    rw [h', hdet]
  apply hx.mul_left_cancel
  linear_combination key - M.d * ha + M.b * hc

theorem d_local_add {A : Type} [CommRing A] (hA : IsLocalCommRing A) (x y : A)
    (hx : IsUnit x) (hy : ¬ IsUnit y) : IsUnit (x + y) := by
  obtain ⟨-, hloc⟩ := hA
  by_contra hxy
  have h1 : IsUnit ((x + y) + -y) := by
    rw [add_neg_cancel_right]
    exact hx
  rcases hloc _ _ h1 with h | h
  · exact hxy h
  · apply hy
    have := h.neg
    rwa [neg_neg] at this

/-- The explicit matrix diag(1 + n ε, 1 - n ε). -/
def d_R (k : Type) [CommRing k] (n : ℤ) : Mat2 (DualNum k) :=
  ⟨⟨1, (n : k)⟩, 0, 0, ⟨1, -(n : k)⟩⟩

theorem dn_ext {k : Type} {x y : DualNum k} (h1 : x.re = y.re) (h2 : x.eps = y.eps) : x = y := by
  cases x
  cases y
  rw [DualNum.mk.injEq]
  exact ⟨h1, h2⟩

theorem dn_add_re {k : Type} [CommRing k] (x y : DualNum k) : (x + y).re = x.re + y.re := rfl
theorem dn_add_eps {k : Type} [CommRing k] (x y : DualNum k) : (x + y).eps = x.eps + y.eps := rfl
theorem dn_mul_re {k : Type} [CommRing k] (x y : DualNum k) : (x * y).re = x.re * y.re := rfl
theorem dn_mul_eps {k : Type} [CommRing k] (x y : DualNum k) :
    (x * y).eps = x.re * y.eps + x.eps * y.re := rfl
theorem dn_neg_re {k : Type} [CommRing k] (x : DualNum k) : (-x).re = -x.re := rfl
theorem dn_neg_eps {k : Type} [CommRing k] (x : DualNum k) : (-x).eps = -x.eps := rfl
theorem dn_zero_re {k : Type} [CommRing k] : (0 : DualNum k).re = 0 := rfl
theorem dn_zero_eps {k : Type} [CommRing k] : (0 : DualNum k).eps = 0 := rfl
theorem dn_one_re {k : Type} [CommRing k] : (1 : DualNum k).re = 1 := rfl
theorem dn_one_eps {k : Type} [CommRing k] : (1 : DualNum k).eps = 0 := rfl
theorem dn_sub_re {k : Type} [CommRing k] (x y : DualNum k) : (x - y).re = x.re - y.re := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl
theorem dn_sub_eps {k : Type} [CommRing k] (x y : DualNum k) : (x - y).eps = x.eps - y.eps := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl

theorem d_R_det (k : Type) [CommRing k] (n : ℤ) :
    (d_R k n).det = ((1 : (DualNum k)ˣ) : DualNum k) := by
  rw [Units.val_one]
  apply dn_ext
  · simp only [d_R, Mat2.det, dn_sub_re, dn_mul_re, dn_zero_re, dn_one_re]
    ring
  · simp only [d_R, Mat2.det, dn_sub_eps, dn_mul_eps, dn_zero_re, dn_zero_eps, dn_one_eps]
    ring

/-- The representation n ↦ diag(1 + n ε, 1 - n ε) of ℤ. -/
def d_rho (k : Type) [CommRing k] : Rep2 ZGroup (DualNum k) where
  toFun g := ⟨d_R k g.val, 1, d_R_det k g.val⟩
  map_one := by
    show d_R k 0 = Mat2.one
    apply d_ext
    · apply dn_ext
      · rfl
      · show ((0 : ℤ) : k) = 0
        exact Int.cast_zero
    · rfl
    · rfl
    · apply dn_ext
      · rfl
      · show -((0 : ℤ) : k) = 0
        rw [Int.cast_zero, neg_zero]
  map_mul := by
    intro g h
    show d_R k (g.val + h.val) = (d_R k g.val).mul (d_R k h.val)
    apply d_ext <;> apply dn_ext <;>
      (simp only [d_R, Mat2.mul, dn_add_re, dn_add_eps, dn_mul_re, dn_mul_eps, dn_zero_re,
        dn_zero_eps, Int.cast_add]; try ring)

end OMA.S_mo_473025

open OMA.S_mo_473025 in
theorem OMA.solution : type_of% @OMA.S_mo_473025.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- part 1
    intro I _ A _ hA ρ χ
    constructor
    · rintro ⟨P, hP⟩
      have hdet0 : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
      have hunim : IsUnimodular (P.mat.a, P.mat.c) := by
        have hsum : IsUnit (P.mat.a * P.mat.d + -(P.mat.b * P.mat.c)) := by
          rw [← sub_eq_add_neg, hdet0]
          exact P.detUnit.isUnit
        obtain ⟨-, hloc⟩ := hA
        rcases hloc _ _ hsum with h | h
        · exact Or.inl (isUnit_of_mul_isUnit_left h)
        · right
          have h' := h.neg
          rw [neg_neg] at h'
          exact isUnit_of_mul_isUnit_right h'
      refine ⟨(P.mat.a, P.mat.c), hunim, fun g => ?_⟩
      have hg : ((P.inv.mat.mul (ρ.toFun g).mat).mul P.mat).a = (χ g).1 ∧
          ((P.inv.mat.mul (ρ.toFun g).mat).mul P.mat).c = 0 ∧
          ((P.inv.mat.mul (ρ.toFun g).mat).mul P.mat).d = 1 := hP g
      obtain ⟨Ea, Ec, Dt⟩ := d_facts P _ _ hg.1 hg.2.1 hg.2.2
      refine ⟨?_, Dt⟩
      show ((ρ.toFun g).mat.a * P.mat.a + (ρ.toFun g).mat.b * P.mat.c,
          (ρ.toFun g).mat.c * P.mat.a + (ρ.toFun g).mat.d * P.mat.c) =
        ((χ g).1 * P.mat.a, (χ g).1 * P.mat.c)
      rw [Ea, Ec]
    · rintro ⟨v, hv1, hv⟩
      have key : ∀ P : GL2 A, P.mat.a = v.1 → P.mat.c = v.2 → IsOrdinary ρ χ := by
        intro P hPa hPc
        refine ⟨P, fun g => ?_⟩
        have hRa : (ρ.toFun g).mat.a * P.mat.a + (ρ.toFun g).mat.b * P.mat.c =
            (χ g).1 * P.mat.a := by
          rw [hPa, hPc]
          exact congrArg Prod.fst (hv g).1
        have hRc : (ρ.toFun g).mat.c * P.mat.a + (ρ.toFun g).mat.d * P.mat.c =
            (χ g).1 * P.mat.c := by
          rw [hPa, hPc]
          exact congrArg Prod.snd (hv g).1
        exact d_ord_of_col _ P _ (χ g).isUnit hRa hRc (hv g).2
      rcases hv1 with hu | hu
      · obtain ⟨U, hU⟩ := hu
        exact key ⟨⟨v.1, 0, v.2, 1⟩, U, by
          show v.1 * 1 - 0 * v.2 = (U : A)
          rw [hU]
          ring⟩ rfl rfl
      · obtain ⟨U, hU⟩ := hu
        exact key ⟨⟨v.1, -1, v.2, 0⟩, U, by
          show v.1 * 0 - (-1) * v.2 = (U : A)
          rw [hU]
          ring⟩ rfl rfl
  · -- part 2
    intro I _ A _ ρ χ P hP hg0 w hw
    obtain ⟨g₀, h0⟩ := hg0
    have hg : ((P.inv.mat.mul (ρ.toFun g₀).mat).mul P.mat).a = (χ g₀).1 ∧
        ((P.inv.mat.mul (ρ.toFun g₀).mat).mul P.mat).c = 0 ∧
        ((P.inv.mat.mul (ρ.toFun g₀).mat).mul P.mat).d = 1 := hP g₀
    obtain ⟨Ea, Ec, Dt⟩ := d_facts P _ _ hg.1 hg.2.1 hg.2.2
    have Wa : (ρ.toFun g₀).mat.a * w.1 + (ρ.toFun g₀).mat.b * w.2 = (χ g₀).1 * w.1 :=
      congrArg Prod.fst (hw g₀)
    have Wc : (ρ.toFun g₀).mat.c * w.1 + (ρ.toFun g₀).mat.d * w.2 = (χ g₀).1 * w.2 :=
      congrArg Prod.snd (hw g₀)
    have hT : (χ g₀).1 * ((χ g₀).1 - 1) * (P.mat.a * w.2 - P.mat.c * w.1) = 0 := by
      linear_combination (P.mat.a * w.2 - P.mat.c * w.1) * Dt
        - ((ρ.toFun g₀).mat.a * P.mat.a + (ρ.toFun g₀).mat.b * P.mat.c) * Wc
        - ((χ g₀).1 * w.2) * Ea
        + ((ρ.toFun g₀).mat.c * P.mat.a + (ρ.toFun g₀).mat.d * P.mat.c) * Wa
        + ((χ g₀).1 * w.1) * Ec
    have hU : IsUnit ((χ g₀).1 * ((χ g₀).1 - 1)) := (χ g₀).isUnit.mul h0
    have hz : P.mat.a * w.2 - P.mat.c * w.1 = 0 := by
      apply hU.mul_left_cancel
      rw [mul_zero]
      exact hT
    have hdet0 : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
    have hinv : P.detUnit.inv * P.detUnit.1 = 1 := P.detUnit.inv_val
    refine ⟨P.detUnit.inv * (P.mat.d * w.1 - P.mat.b * w.2), Prod.ext ?_ ?_⟩
    · show w.1 = P.detUnit.inv * (P.mat.d * w.1 - P.mat.b * w.2) * P.mat.a
      linear_combination (-w.1) * hinv - (P.detUnit.inv * w.1) * hdet0 +
        (P.detUnit.inv * P.mat.b) * hz
    · show w.2 = P.detUnit.inv * (P.mat.d * w.1 - P.mat.b * w.2) * P.mat.c
      linear_combination (-w.2) * hinv - (P.detUnit.inv * w.2) * hdet0 +
        (P.detUnit.inv * P.mat.d) * hz
  · -- part 3
    intro A _ hA M χ₀ hdet htr ha hd hc
    have hdet' : M.mat.a * M.mat.d - M.mat.b * M.mat.c = χ₀.1 := hdet
    have htr' : M.mat.a + M.mat.d = χ₀.1 + 1 := htr
    have hX : IsUnit ((χ₀.1 - M.mat.d) * (M.mat.a - 1)) := hd.mul ha
    have hY : ¬ IsUnit (M.mat.b * M.mat.c) := fun h => hc (isUnit_of_mul_isUnit_right h)
    have hD := d_local_add hA _ _ hX hY
    have hD' : IsUnit ((χ₀.1 - M.mat.d) * (M.mat.a - 1) - (-M.mat.b) * M.mat.c) := by
      have e : (χ₀.1 - M.mat.d) * (M.mat.a - 1) - (-M.mat.b) * M.mat.c =
          (χ₀.1 - M.mat.d) * (M.mat.a - 1) + M.mat.b * M.mat.c := by ring
      rw [e]
      exact hD
    obtain ⟨U, hU⟩ := hD'
    let P : GL2 A := ⟨⟨χ₀.1 - M.mat.d, -M.mat.b, M.mat.c, M.mat.a - 1⟩, U, by
      show (χ₀.1 - M.mat.d) * (M.mat.a - 1) - (-M.mat.b) * M.mat.c = (U : A)
      exact hU.symm⟩
    refine ⟨P, ?_⟩
    have hRa : M.mat.a * P.mat.a + M.mat.b * P.mat.c = χ₀.1 * P.mat.a := by
      show M.mat.a * (χ₀.1 - M.mat.d) + M.mat.b * M.mat.c = χ₀.1 * (χ₀.1 - M.mat.d)
      linear_combination χ₀.1 * htr' - hdet'
    have hRc : M.mat.c * P.mat.a + M.mat.d * P.mat.c = χ₀.1 * P.mat.c := by
      show M.mat.c * (χ₀.1 - M.mat.d) + M.mat.d * M.mat.c = χ₀.1 * M.mat.c
      ring
    obtain ⟨e1, e2, e3⟩ := d_ord_of_col M.mat P χ₀.1 χ₀.isUnit hRa hRc hdet'
    have e4 : ((P.inv.mat.mul M.mat).mul P.mat).b = 0 := by
      rw [d_mul_assoc]
      simp only [Mat2.mul, d_inv_mat]
      show U.inv * (M.mat.a - 1) * (M.mat.a * -M.mat.b + M.mat.b * (M.mat.a - 1)) +
          -(U.inv * -M.mat.b) * (M.mat.c * -M.mat.b + M.mat.d * (M.mat.a - 1)) = 0
      linear_combination (U.inv * M.mat.b) * hdet' - (U.inv * M.mat.b) * htr'
    exact d_ext e1 e4 e2 e3
  · -- part 4
    intro k _ h10
    refine ⟨d_rho k, fun g => ?_, fun g => d_R_det k g.val, ?_⟩
    · show matRed (d_R k g.val) = Mat2.one
      rfl
    · rintro ⟨P, hP⟩
      have hg : ((P.inv.mat.mul (d_R k 1)).mul P.mat).a = 1 ∧
          ((P.inv.mat.mul (d_R k 1)).mul P.mat).c = 0 ∧
          ((P.inv.mat.mul (d_R k 1)).mul P.mat).d = 1 := hP ⟨1⟩
      obtain ⟨Ea, Ec, -⟩ := d_facts P _ _ hg.1 hg.2.1 hg.2.2
      have Ea' := congrArg DualNum.eps Ea
      have Ec' := congrArg DualNum.eps Ec
      simp only [d_R, dn_add_eps, dn_mul_eps, dn_zero_re, dn_zero_eps, dn_one_re, dn_one_eps,
        Int.cast_one] at Ea' Ec'
      have hPa : P.mat.a.re = 0 := by linear_combination Ea'
      have hPc : P.mat.c.re = 0 := by linear_combination -Ec'
      have hdet0 : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
      have h1 := congrArg DualNum.re hdet0
      simp only [dn_sub_re, dn_mul_re, hPa, hPc] at h1
      have h2 := congrArg DualNum.re P.detUnit.val_inv
      simp only [dn_mul_re, dn_one_re, ← h1] at h2
      apply h10
      rw [← h2]
      ring
