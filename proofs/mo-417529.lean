import OMAStatements.S_mo_417529
import Mathlib

/-!
# Proof of mo-417529 (own work, lane D110)

All claims are explicit `3 × 3` algebra. Bilinearity/equivariance are polynomial identities
(with `q q⁻¹ = 1`); uniqueness expands a bilinear `B` in the basis, kills the
weight-incompatible structure constants with the `K`-action and pins the remaining seven
with the `E`/`F`-actions. Kernel statements use an explicit rank-two argument
(`WedgeZero`) and the adjugate of `ad_x`.
-/

namespace OMA.S_mo_417529.Proof

open OMA.S_mo_417529

section
variable {K : Type} [Field K]

theorem ePlus_1 : (ePlus : Vec3 K).1 = 1 := rfl
theorem ePlus_2 : (ePlus : Vec3 K).2.1 = 0 := rfl
theorem ePlus_3 : (ePlus : Vec3 K).2.2 = 0 := rfl
theorem eCartan_1 : (eCartan : Vec3 K).1 = 0 := rfl
theorem eCartan_2 : (eCartan : Vec3 K).2.1 = 1 := rfl
theorem eCartan_3 : (eCartan : Vec3 K).2.2 = 0 := rfl
theorem eMinus_1 : (eMinus : Vec3 K).1 = 0 := rfl
theorem eMinus_2 : (eMinus : Vec3 K).2.1 = 0 := rfl
theorem eMinus_3 : (eMinus : Vec3 K).2.2 = 1 := rfl

theorem vzero_iff (v : Vec3 K) : v = vZero ↔ v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact Prod.ext h1 (Prod.ext h2 h3)

theorem br_zero_iff (q : K) (x v : Vec3 K) : qBracket q x v = vZero ↔
    ((q ^ 2 + 1) * x.2.1 * v.1 - q ^ 2 * (q ^ 2 + 1) * x.1 * v.2.1 = 0 ∧
     q ^ 3 * x.2.2 * v.1 + (1 - q ^ 4) * x.2.1 * v.2.1 - q ^ 3 * x.1 * v.2.2 = 0 ∧
     (q ^ 2 + 1) * x.2.2 * v.2.1 - q ^ 2 * (q ^ 2 + 1) * x.2.1 * v.2.2 = 0) := by
  rw [vzero_iff]
  exact Iff.rfl

theorem smul_iff (t : K) (v w : Vec3 K) :
    v = vSmul t w ↔ v.1 = t * w.1 ∧ v.2.1 = t * w.2.1 ∧ v.2.2 = t * w.2.2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact Prod.ext h1 (Prod.ext h2 h3)

theorem cancel' {a w : K} (ha : a ≠ 0) (h : a * w = 0) : w = 0 :=
  (mul_eq_zero.mp h).resolve_left ha

theorem nz_cases (v : Vec3 K) (hv : v ≠ vZero) : v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0 := by
  by_contra hc
  push_neg at hc
  exact hv ((vzero_iff v).mpr hc)

theorem wedge_of_ker (q : K) (hq : q ≠ 0) (hq1 : q ^ 2 + 1 ≠ 0) (x u v : Vec3 K)
    (hx : x ≠ vZero) (hu : qBracket q x u = vZero) (hv : qBracket q x v = vZero) :
    WedgeZero u v := by
  rw [br_zero_iff] at hu hv
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨hv1, hv2, hv3⟩ := hv
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  unfold WedgeZero
  rcases nz_cases x hx with ha | hb | hc
  · have h12 : u.1 * v.2.1 - u.2.1 * v.1 = 0 :=
      cancel' (mul_ne_zero (mul_ne_zero hq2 hq1) ha)
        (by linear_combination v.1 * hu1 - u.1 * hv1)
    have h13 : u.1 * v.2.2 - u.2.2 * v.1 = 0 :=
      cancel' (mul_ne_zero hq3 ha)
        (by linear_combination (1 - q ^ 4) * x.2.1 * h12 - u.1 * hv2 + v.1 * hu2)
    have h23 : u.2.1 * v.2.2 - u.2.2 * v.2.1 = 0 :=
      cancel' (mul_ne_zero hq3 ha)
        (by linear_combination (-q ^ 3) * x.2.2 * h12 - u.2.1 * hv2 + v.2.1 * hu2)
    exact ⟨h12, h13, h23⟩
  · have h12 : u.1 * v.2.1 - u.2.1 * v.1 = 0 :=
      cancel' (mul_ne_zero hq1 hb) (by linear_combination v.2.1 * hu1 - u.2.1 * hv1)
    have h23 : u.2.1 * v.2.2 - u.2.2 * v.2.1 = 0 :=
      cancel' (mul_ne_zero (mul_ne_zero hq2 hq1) hb)
        (by linear_combination v.2.1 * hu3 - u.2.1 * hv3)
    have h13 : u.1 * v.2.2 - u.2.2 * v.1 = 0 :=
      cancel' (mul_ne_zero hq1 hb)
        (by linear_combination v.2.2 * hu1 - u.2.2 * hv1 + q ^ 2 * (q ^ 2 + 1) * x.1 * h23)
    exact ⟨h12, h13, h23⟩
  · have h23 : u.2.1 * v.2.2 - u.2.2 * v.2.1 = 0 :=
      cancel' (mul_ne_zero hq1 hc) (by linear_combination v.2.2 * hu3 - u.2.2 * hv3)
    have h12 : u.1 * v.2.1 - u.2.1 * v.1 = 0 :=
      cancel' (mul_ne_zero hq3 hc)
        (by linear_combination v.2.1 * hu2 - u.2.1 * hv2 - q ^ 3 * x.1 * h23)
    have h13 : u.1 * v.2.2 - u.2.2 * v.1 = 0 :=
      cancel' (mul_ne_zero hq3 hc)
        (by linear_combination v.2.2 * hu2 - u.2.2 * hv2 - (1 - q ^ 4) * x.2.1 * h23)
    exact ⟨h12, h13, h23⟩

theorem wedge_smul (u w : Vec3 K) (hw : w ≠ vZero) (h : WedgeZero u w) :
    ∃ t : K, u = vSmul t w := by
  obtain ⟨h12, h13, h23⟩ := h
  rcases nz_cases w hw with h1 | h2 | h3
  · refine ⟨u.1 / w.1, (smul_iff _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [div_mul_cancel₀ _ h1]
    · rw [div_mul_eq_mul_div, eq_div_iff h1]
      linear_combination -h12
    · rw [div_mul_eq_mul_div, eq_div_iff h1]
      linear_combination -h13
  · refine ⟨u.2.1 / w.2.1, (smul_iff _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [div_mul_eq_mul_div, eq_div_iff h2]
      linear_combination h12
    · rw [div_mul_cancel₀ _ h2]
    · rw [div_mul_eq_mul_div, eq_div_iff h2]
      linear_combination -h23
  · refine ⟨u.2.2 / w.2.2, (smul_iff _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [div_mul_eq_mul_div, eq_div_iff h3]
      linear_combination h13
    · rw [div_mul_eq_mul_div, eq_div_iff h3]
      linear_combination h23
    · rw [div_mul_cancel₀ _ h3]

theorem self_br (q : K) (x : Vec3 K) : qBracket q x x = vSmul (-(q ^ 4 - 1) * x.2.1) x := by
  simp only [qBracket, vSmul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem br_smul (q t : K) (x v : Vec3 K) :
    qBracket q x (vSmul t v) = vSmul t (qBracket q x v) := by
  simp only [qBracket, vSmul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem smul_vzero (t : K) : vSmul t (vZero : Vec3 K) = vZero := by
  simp only [vSmul, vZero, mul_zero]

theorem ker_tk (q : K) (x : Vec3 K) (h : x.1 * x.2.2 * q = x.2.1 ^ 2) :
    qBracket q x (twistedKerGen q x) = vZero := by
  rw [br_zero_iff]
  simp only [twistedKerGen]
  refine ⟨by ring, by linear_combination (q ^ 4 - 1) * q ^ 2 * h, by ring⟩

end

theorem p1a : ∀ (K : Type) [Field K] (q : K), q ≠ 0 →
      IsBilinear (qBracket q) ∧ IsUqEquivariant q (qBracket q) := by
  intro K _ q hq
  have hinv : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro u₁ u₂ v
    simp only [qBracket, vAdd, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro c u v
    simp only [qBracket, vSmul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro u v₁ v₂
    simp only [qBracket, vAdd, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro c u v
    simp only [qBracket, vSmul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro x y
    simp only [qBracket, actK, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination
    · linear_combination (-q^4*q⁻¹*x.1*y.2.2 + q^4*q⁻¹*x.2.2*y.1 - q^3*x.1*y.2.2 + q^3*x.2.2*y.1) * hinv
    · linear_combination
  · intro x y
    simp only [qBracket, actK, actE, vAdd, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (q^2*x.1*y.2.2 - q^2*x.2.2*y.1) * hinv
    · linear_combination (-q^3*q⁻¹*x.2.1*y.2.2 - q^2*q⁻¹^2*x.2.1*y.2.2 - q^2*x.2.1*y.2.2 + q^2*x.2.2*y.2.1 - q*q⁻¹*x.2.1*y.2.2 - x.2.1*y.2.2) * hinv
    · linear_combination (-q^3*q⁻¹*x.2.2*y.2.2 - q^2*x.2.2*y.2.2 - q*q⁻¹*x.2.2*y.2.2 - x.2.2*y.2.2) * hinv
  · intro x y
    simp only [qBracket, actKInv, actF, vAdd, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-q^3*q⁻¹*x.1*y.1 - q^2*x.1*y.1 - q*q⁻¹*x.1*y.1 - x.1*y.1) * hinv
    · linear_combination (-q^3*q⁻¹*x.1*y.2.1 - q^2*q⁻¹^2*x.1*y.2.1 - q^2*x.1*y.2.1 + q^2*x.2.1*y.1 - q*q⁻¹*x.1*y.2.1 - x.1*y.2.1) * hinv
    · linear_combination (q^2*x.1*y.2.2 - q^2*x.2.2*y.1) * hinv

theorem p1b : ∀ (K : Type) [Field K] (q : K) (B : Vec3 K → Vec3 K → Vec3 K),
      q ≠ 0 → q ^ 2 + 1 ≠ 0 → q ^ 2 ≠ 1 → q ^ 4 ≠ 1 → q ^ 4 + q ^ 2 + 1 ≠ 0 →
      IsBilinear B → IsUqEquivariant q B →
        ∃ lam : K, ∀ x y, B x y = vSmul lam (qBracket q x y) := by
  intro K _ q B hq d1 hq2 hq4 d3 hbil heq
  obtain ⟨hadd1, hsm1, hadd2, hsm2⟩ := hbil
  obtain ⟨hK, hE, hF⟩ := heq
  have hinv : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  have hs : (q ^ 2 + 1) * (q ^ 2 + 1)⁻¹ = 1 := mul_inv_cancel₀ d1
  have d2 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq2
  have hdec : ∀ x : Vec3 K,
      x = vAdd (vAdd (vSmul x.1 ePlus) (vSmul x.2.1 eCartan)) (vSmul x.2.2 eMinus) := by
    intro x
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [vAdd, vSmul, ePlus_1, ePlus_2, ePlus_3, eCartan_1, eCartan_2, eCartan_3,
        eMinus_1, eMinus_2, eMinus_3] <;> ring
  have hexp : ∀ x y : Vec3 K, B x y =
      vAdd (vAdd
        (vSmul x.1 (vAdd (vAdd (vSmul y.1 (B ePlus ePlus)) (vSmul y.2.1 (B ePlus eCartan)))
          (vSmul y.2.2 (B ePlus eMinus))))
        (vSmul x.2.1 (vAdd (vAdd (vSmul y.1 (B eCartan ePlus)) (vSmul y.2.1 (B eCartan eCartan)))
          (vSmul y.2.2 (B eCartan eMinus)))))
        (vSmul x.2.2 (vAdd (vAdd (vSmul y.1 (B eMinus ePlus)) (vSmul y.2.1 (B eMinus eCartan)))
          (vSmul y.2.2 (B eMinus eMinus)))) := by
    intro x y
    rw [congrArg₂ B (hdec x) (hdec y)]
    simp only [hadd1, hsm1, hadd2, hsm2]
  have hE02 := hE ePlus eMinus
  rw [hexp (actE q ePlus) (actK q eMinus), hexp ePlus (actE q eMinus)] at hE02
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hE02
  obtain ⟨hE02_0, hE02_1, hE02_2⟩ := hE02
  have hE11 := hE eCartan eCartan
  rw [hexp (actE q eCartan) (actK q eCartan), hexp eCartan (actE q eCartan)] at hE11
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hE11
  obtain ⟨hE11_0, hE11_1, hE11_2⟩ := hE11
  have hE20 := hE eMinus ePlus
  rw [hexp (actE q eMinus) (actK q ePlus), hexp eMinus (actE q ePlus)] at hE20
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hE20
  obtain ⟨hE20_0, hE20_1, hE20_2⟩ := hE20
  have hE22 := hE eMinus eMinus
  rw [hexp (actE q eMinus) (actK q eMinus), hexp eMinus (actE q eMinus)] at hE22
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hE22
  obtain ⟨hE22_0, hE22_1, hE22_2⟩ := hE22
  have hF00 := hF ePlus ePlus
  rw [hexp (actF q ePlus) ePlus, hexp (actKInv q ePlus) (actF q ePlus)] at hF00
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hF00
  obtain ⟨hF00_0, hF00_1, hF00_2⟩ := hF00
  have hF20 := hF eMinus ePlus
  rw [hexp (actF q eMinus) ePlus, hexp (actKInv q eMinus) (actF q ePlus)] at hF20
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hF20
  obtain ⟨hF20_0, hF20_1, hF20_2⟩ := hF20
  have hK00 := hK ePlus ePlus
  rw [hexp (actK q ePlus) (actK q ePlus)] at hK00
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hK00
  obtain ⟨hK00_0, hK00_1, hK00_2⟩ := hK00
  have hK01 := hK ePlus eCartan
  rw [hexp (actK q ePlus) (actK q eCartan)] at hK01
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hK01
  obtain ⟨hK01_0, hK01_1, hK01_2⟩ := hK01
  have hK02 := hK ePlus eMinus
  rw [hexp (actK q ePlus) (actK q eMinus)] at hK02
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hK02
  obtain ⟨hK02_0, hK02_1, hK02_2⟩ := hK02
  have hK10 := hK eCartan ePlus
  rw [hexp (actK q eCartan) (actK q ePlus)] at hK10
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hK10
  obtain ⟨hK10_0, hK10_1, hK10_2⟩ := hK10
  have hK11 := hK eCartan eCartan
  rw [hexp (actK q eCartan) (actK q eCartan)] at hK11
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hK11
  obtain ⟨hK11_0, hK11_1, hK11_2⟩ := hK11
  have hK12 := hK eCartan eMinus
  rw [hexp (actK q eCartan) (actK q eMinus)] at hK12
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hK12
  obtain ⟨hK12_0, hK12_1, hK12_2⟩ := hK12
  have hK20 := hK eMinus ePlus
  rw [hexp (actK q eMinus) (actK q ePlus)] at hK20
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hK20
  obtain ⟨hK20_0, hK20_1, hK20_2⟩ := hK20
  have hK21 := hK eMinus eCartan
  rw [hexp (actK q eMinus) (actK q eCartan)] at hK21
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hK21
  obtain ⟨hK21_0, hK21_1, hK21_2⟩ := hK21
  have hK22 := hK eMinus eMinus
  rw [hexp (actK q eMinus) (actK q eMinus)] at hK22
  simp only [vAdd, vSmul, actK, actE, actF, actKInv, ePlus_1, ePlus_2, ePlus_3, eCartan_1,
    eCartan_2, eCartan_3, eMinus_1, eMinus_2, eMinus_3, Prod.mk.injEq] at hK22
  obtain ⟨hK22_0, hK22_1, hK22_2⟩ := hK22
  have z000 : (B ePlus ePlus).1 = 0 := by
    have h : (q ^ 6 * (q ^ 2 - 1) * 1) * (B ePlus ePlus).1 = 0 := by
      linear_combination (q^4) * hK00_0 + (0) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) one_ne_zero)
  have z001 : (B ePlus ePlus).2.1 = 0 := by
    have h : (q ^ 4 * (q ^ 2 - 1) * (q ^ 2 + 1)) * (B ePlus ePlus).2.1 = 0 := by
      linear_combination (q^4) * hK00_1 + (0) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) d1)
  have z002 : (B ePlus ePlus).2.2 = 0 := by
    have h : (q ^ 2 * (q ^ 2 - 1) * (q ^ 4 + q ^ 2 + 1)) * (B ePlus ePlus).2.2 = 0 := by
      linear_combination (q^4) * hK00_2 + ((B ePlus ePlus).2.2*q^3*q⁻¹ + (B ePlus ePlus).2.2*q^2) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) d3)
  have z011 : (B ePlus eCartan).2.1 = 0 := by
    have h : (q ^ 4 * (q ^ 2 - 1) * 1) * (B ePlus eCartan).2.1 = 0 := by
      linear_combination (q^4) * hK01_1 + (0) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) one_ne_zero)
  have z012 : (B ePlus eCartan).2.2 = 0 := by
    have h : (q ^ 2 * (q ^ 2 - 1) * (q ^ 2 + 1)) * (B ePlus eCartan).2.2 = 0 := by
      linear_combination (q^4) * hK01_2 + ((B ePlus eCartan).2.2*q^3*q⁻¹ + (B ePlus eCartan).2.2*q^2) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) d1)
  have z020 : (B ePlus eMinus).1 = 0 := by
    have h : (q ^ 4 * (q ^ 2 - 1) * 1) * (B ePlus eMinus).1 = 0 := by
      linear_combination (-q^4) * hK02_0 + ((B ePlus eMinus).1*q^5*q⁻¹ + (B ePlus eMinus).1*q^4) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) one_ne_zero)
  have z022 : (B ePlus eMinus).2.2 = 0 := by
    have h : (q ^ 2 * (q ^ 2 - 1) * 1) * (B ePlus eMinus).2.2 = 0 := by
      linear_combination (q^4) * hK02_2 + (-(B ePlus eMinus).2.2*q^5*q⁻¹ - (B ePlus eMinus).2.2*q^4 + (B ePlus eMinus).2.2*q^3*q⁻¹ + (B ePlus eMinus).2.2*q^2) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) one_ne_zero)
  have z101 : (B eCartan ePlus).2.1 = 0 := by
    have h : (q ^ 4 * (q ^ 2 - 1) * 1) * (B eCartan ePlus).2.1 = 0 := by
      linear_combination (q^4) * hK10_1 + (0) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) one_ne_zero)
  have z102 : (B eCartan ePlus).2.2 = 0 := by
    have h : (q ^ 2 * (q ^ 2 - 1) * (q ^ 2 + 1)) * (B eCartan ePlus).2.2 = 0 := by
      linear_combination (q^4) * hK10_2 + ((B eCartan ePlus).2.2*q^3*q⁻¹ + (B eCartan ePlus).2.2*q^2) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) d1)
  have z110 : (B eCartan eCartan).1 = 0 := by
    have h : (q ^ 4 * (q ^ 2 - 1) * 1) * (B eCartan eCartan).1 = 0 := by
      linear_combination (-q^4) * hK11_0 + (0) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) one_ne_zero)
  have z112 : (B eCartan eCartan).2.2 = 0 := by
    have h : (q ^ 2 * (q ^ 2 - 1) * 1) * (B eCartan eCartan).2.2 = 0 := by
      linear_combination (q^4) * hK11_2 + ((B eCartan eCartan).2.2*q^3*q⁻¹ + (B eCartan eCartan).2.2*q^2) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) one_ne_zero)
  have z120 : (B eCartan eMinus).1 = 0 := by
    have h : (q ^ 2 * (q ^ 2 - 1) * (q ^ 2 + 1)) * (B eCartan eMinus).1 = 0 := by
      linear_combination (-q^4) * hK12_0 + ((B eCartan eMinus).1*q^3*q⁻¹ + (B eCartan eMinus).1*q^2) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) d1)
  have z121 : (B eCartan eMinus).2.1 = 0 := by
    have h : (q ^ 2 * (q ^ 2 - 1) * 1) * (B eCartan eMinus).2.1 = 0 := by
      linear_combination (-q^4) * hK12_1 + ((B eCartan eMinus).2.1*q^3*q⁻¹ + (B eCartan eMinus).2.1*q^2) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) one_ne_zero)
  have z200 : (B eMinus ePlus).1 = 0 := by
    have h : (q ^ 4 * (q ^ 2 - 1) * 1) * (B eMinus ePlus).1 = 0 := by
      linear_combination (-q^4) * hK20_0 + ((B eMinus ePlus).1*q^5*q⁻¹ + (B eMinus ePlus).1*q^4) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) one_ne_zero)
  have z202 : (B eMinus ePlus).2.2 = 0 := by
    have h : (q ^ 2 * (q ^ 2 - 1) * 1) * (B eMinus ePlus).2.2 = 0 := by
      linear_combination (q^4) * hK20_2 + (-(B eMinus ePlus).2.2*q^5*q⁻¹ - (B eMinus ePlus).2.2*q^4 + (B eMinus ePlus).2.2*q^3*q⁻¹ + (B eMinus ePlus).2.2*q^2) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) one_ne_zero)
  have z210 : (B eMinus eCartan).1 = 0 := by
    have h : (q ^ 2 * (q ^ 2 - 1) * (q ^ 2 + 1)) * (B eMinus eCartan).1 = 0 := by
      linear_combination (-q^4) * hK21_0 + ((B eMinus eCartan).1*q^3*q⁻¹ + (B eMinus eCartan).1*q^2) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) d1)
  have z211 : (B eMinus eCartan).2.1 = 0 := by
    have h : (q ^ 2 * (q ^ 2 - 1) * 1) * (B eMinus eCartan).2.1 = 0 := by
      linear_combination (-q^4) * hK21_1 + ((B eMinus eCartan).2.1*q^3*q⁻¹ + (B eMinus eCartan).2.1*q^2) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) one_ne_zero)
  have z220 : (B eMinus eMinus).1 = 0 := by
    have h : (q ^ 0 * (q ^ 2 - 1) * (q ^ 4 + q ^ 2 + 1)) * (B eMinus eMinus).1 = 0 := by
      linear_combination (-q^4) * hK22_0 + ((B eMinus eMinus).1*q^3*q⁻¹^3 + (B eMinus eMinus).1*q^2*q⁻¹^2 + (B eMinus eMinus).1*q*q⁻¹ + (B eMinus eMinus).1) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) d3)
  have z221 : (B eMinus eMinus).2.1 = 0 := by
    have h : (q ^ 0 * (q ^ 2 - 1) * (q ^ 2 + 1)) * (B eMinus eMinus).2.1 = 0 := by
      linear_combination (-q^4) * hK22_1 + ((B eMinus eMinus).2.1*q^3*q⁻¹^3 + (B eMinus eMinus).2.1*q^2*q⁻¹^2 + (B eMinus eMinus).2.1*q*q⁻¹ + (B eMinus eMinus).2.1) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) d1)
  have z222 : (B eMinus eMinus).2.2 = 0 := by
    have h : (q ^ 0 * (q ^ 2 - 1) * 1) * (B eMinus eMinus).2.2 = 0 := by
      linear_combination (-q^4) * hK22_2 + ((B eMinus eMinus).2.2*q^3*q⁻¹^3 - (B eMinus eMinus).2.2*q^3*q⁻¹ + (B eMinus eMinus).2.2*q^2*q⁻¹^2 - (B eMinus eMinus).2.2*q^2 + (B eMinus eMinus).2.2*q*q⁻¹ + (B eMinus eMinus).2.2) * hinv
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) d2) one_ne_zero)
  have rA : (B ePlus eCartan).1 + (B eCartan ePlus).1*q^2 = 0 := by
    linear_combination (q^2) * hF00_0 + (-(B ePlus eCartan).1*q*q⁻¹ - (B ePlus eCartan).1) * hinv
  have rB : -(B eCartan ePlus).1*q^3 + (B eMinus ePlus).2.1*q^2 + (B eMinus ePlus).2.1 = 0 := by
    linear_combination (-q) * hE20_0 + (-(B eMinus ePlus).2.1) * hinv
  have rC : -(B ePlus eCartan).1*q + (B ePlus eMinus).2.1*q^2 + (B ePlus eMinus).2.1 = 0 := by
    linear_combination (-q) * hE02_0 + (-(B ePlus eMinus).2.1) * hinv
  have rD : -(B ePlus eCartan).1*q^2 - (B ePlus eCartan).1 - (B eCartan ePlus).1*q^2 - (B eCartan ePlus).1 + (B eCartan eCartan).2.1*q^2 + (B eCartan eCartan).2.1 = 0 := by
    linear_combination (-q) * hE11_0 + ((B ePlus eCartan).1 + (B eCartan ePlus).1 - (B eCartan eCartan).2.1) * hinv
  have rE : (B eCartan eMinus).2.2 + (B eMinus eCartan).2.2*q^2 = 0 := by
    linear_combination (q^2) * hE22_2 + (-(B eCartan eMinus).2.2*q*q⁻¹ - (B eCartan eMinus).2.2) * hinv
  have rF : -(B eMinus ePlus).2.1*q^2 - (B eMinus ePlus).2.1 + (B eMinus eCartan).2.2*q^3 = 0 := by
    linear_combination (q) * hF20_2 + ((B eMinus ePlus).2.1) * hinv
  have rC2 : (q ^ 2 + 1) * (B ePlus eMinus).2.1 + q ^ 3 * (B eCartan ePlus).1 = 0 := by
    linear_combination rC + q * rA
  have rD2 : (B eCartan eCartan).2.1 - (B ePlus eCartan).1 - (B eCartan ePlus).1 = 0 :=
    cancel' d1 (by linear_combination rD)
  have rG : (B eMinus eCartan).2.2 - (B eCartan ePlus).1 = 0 :=
    cancel' (pow_ne_zero 3 hq) (by linear_combination rF + rB)
  refine ⟨(B eCartan ePlus).1 * (q ^ 2 + 1)⁻¹, fun x y => ?_⟩
  rw [hexp x y]
  simp only [vAdd, vSmul, qBracket, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (x.1 * y.1 * z000 +
        x.1 * y.2.1 * (rA + q ^ 2 * (B eCartan ePlus).1 * hs) +
        x.1 * y.2.2 * z020 +
        x.2.1 * y.1 * (-(B eCartan ePlus).1) * hs +
        x.2.1 * y.2.1 * z110 +
        x.2.1 * y.2.2 * z120 +
        x.2.2 * y.1 * z200 +
        x.2.2 * y.2.1 * z210 +
        x.2.2 * y.2.2 * z220)
  · linear_combination (x.1 * y.1 * z001 +
        x.1 * y.2.1 * z011 +
        x.1 * y.2.2 * ((q ^ 2 + 1)⁻¹ * rC2 - (B ePlus eMinus).2.1 * hs) +
        x.2.1 * y.1 * z101 +
        x.2.1 * y.2.1 * (rD2 + rA - (1 - q ^ 2) * (B eCartan ePlus).1 * hs) +
        x.2.1 * y.2.2 * z121 +
        x.2.2 * y.1 * ((q ^ 2 + 1)⁻¹ * rB - (B eMinus ePlus).2.1 * hs) +
        x.2.2 * y.2.1 * z211 +
        x.2.2 * y.2.2 * z221)
  · linear_combination (x.1 * y.1 * z002 +
        x.1 * y.2.1 * z012 +
        x.1 * y.2.2 * z022 +
        x.2.1 * y.1 * z102 +
        x.2.1 * y.2.1 * z112 +
        x.2.1 * y.2.2 * (rE - q ^ 2 * rG + q ^ 2 * (B eCartan ePlus).1 * hs) +
        x.2.2 * y.1 * z202 +
        x.2.2 * y.2.1 * (rG - (B eCartan ePlus).1 * hs) +
        x.2.2 * y.2.2 * z222)


theorem p2a : ∀ (K : Type) [CommRing K] (q : K) (x : Vec3 K),
      detAd q x = -(q ^ 2 * (q ^ 2 - 1) * (q ^ 2 + 1) ^ 3 * x.2.1 *
        (x.1 * x.2.2 * q - x.2.1 ^ 2)) := by
  intro K _ q x
  simp only [detAd]
  ring

theorem p2b : ∀ (K : Type) [Field K] (q : K) (x u v : Vec3 K),
      q ≠ 0 → q ^ 2 + 1 ≠ 0 → x ≠ vZero →
      qBracket q x u = vZero → qBracket q x v = vZero →
        WedgeZero u v := by
  intro K _ q x u v hq hq1 hx hu hv
  exact wedge_of_ker q hq hq1 x u v hx hu hv

theorem p3 : ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (∀ x y : Vec3 K, vAdd (qBracket (1 : K) x y) (qBracket (1 : K) y x) = vZero) ∧
      (∀ x y z : Vec3 K,
        vAdd (vAdd (qBracket (1 : K) x (qBracket (1 : K) y z))
                   (qBracket (1 : K) y (qBracket (1 : K) z x)))
             (qBracket (1 : K) z (qBracket (1 : K) x y)) = vZero) ∧
      (∀ x : Vec3 K, detAd (1 : K) x = 0) ∧
      (∀ x : Vec3 K, x ≠ vZero →
        ∀ v : Vec3 K, qBracket (1 : K) x v = vZero ↔ ∃ t : K, v = vSmul t x) := by
  intro K _ h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    rw [vzero_iff]
    simp only [qBracket, vAdd]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro x y z
    rw [vzero_iff]
    simp only [qBracket, vAdd]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro x
    simp only [detAd]
    ring
  · intro x hx v
    have h1 : (1 : K) ≠ 0 := one_ne_zero
    have h11 : (1 : K) ^ 2 + 1 ≠ 0 := by
      have : (1 : K) ^ 2 + 1 = 2 := by norm_num
      rw [this]
      exact h2
    constructor
    · intro hv
      have hxx : qBracket (1 : K) x x = vZero := by
        rw [self_br, vzero_iff]
        simp only [vSmul]
        refine ⟨?_, ?_, ?_⟩ <;> ring
      exact wedge_smul v x hx (wedge_of_ker 1 h1 h11 x v x hx hv hxx)
    · rintro ⟨t, rfl⟩
      rw [br_smul, self_br]
      rw [vzero_iff]
      simp only [vSmul]
      refine ⟨?_, ?_, ?_⟩ <;> ring

theorem p4 : ∀ (K : Type) [Field K] (q : K), q ≠ 0 → q ^ 2 ≠ 1 → q ^ 2 + 1 ≠ 0 →
      (∀ x : Vec3 K, qBracket q x x = vSmul (-(q ^ 4 - 1) * x.2.1) x) ∧
      (∀ x : Vec3 K, (∀ v : Vec3 K, qBracket q x v = vZero) ↔ x = vZero) ∧
      (∀ x : Vec3 K,
        (∀ v : Vec3 K, qBracket q x v = vZero → v = vZero) ↔
          (x.2.1 ≠ 0 ∧ x.1 * x.2.2 * q ≠ x.2.1 ^ 2)) ∧
      (∀ x : Vec3 K, x ≠ vZero → x.2.1 = 0 →
        ∀ v : Vec3 K, qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t x) ∧
      (∀ x : Vec3 K, x.2.1 ≠ 0 → x.1 * x.2.2 * q = x.2.1 ^ 2 →
        twistedKerGen q x ≠ vZero ∧
        qBracket q x x ≠ vZero ∧
        ∀ v : Vec3 K, qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t (twistedKerGen q x)) ∧
      (∀ v : Vec3 K, qBracket q (eCartan : Vec3 K) v = vZero → v = vZero) ∧
      (∀ v : Vec3 K, qBracket q (ePlus : Vec3 K) v = vZero ↔ ∃ t : K, v = vSmul t ePlus) ∧
      (qBracket q (1, q, q) (1, q, q) ≠ vZero ∧
        ∀ v : Vec3 K, qBracket q (1, q, q) v = vZero ↔
          ∃ t : K, v = vSmul t (twistedKerGen q (1, q, q))) ∧
      (∀ v : Vec3 K, qBracket q (eMinus : Vec3 K) v = vZero ↔ ∃ t : K, v = vSmul t eMinus) := by
  intro K _ q hq hq2 hq1
  have d2 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq2
  have hq4 : q ^ 4 - 1 ≠ 0 := by
    have e : q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by ring
    rw [e]
    exact mul_ne_zero d2 hq1
  have hq4' : 1 - q ^ 4 ≠ 0 := by
    intro h
    apply hq4
    linear_combination -h
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq
  have hqq : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  -- kernel of ad_0 is everything; ePlus is a nonzero vector
  have hP0 : (ePlus : Vec3 K) ≠ vZero := by
    intro h
    rw [vzero_iff, ePlus_1] at h
    exact one_ne_zero h.1
  -- (4e)
  have e4 : ∀ x : Vec3 K, x.2.1 ≠ 0 → x.1 * x.2.2 * q = x.2.1 ^ 2 →
      twistedKerGen q x ≠ vZero ∧
      qBracket q x x ≠ vZero ∧
      ∀ v : Vec3 K, qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t (twistedKerGen q x) := by
    intro x hx2 hc
    have htk : twistedKerGen q x ≠ vZero := by
      intro h
      rw [vzero_iff] at h
      simp only [twistedKerGen] at h
      exact mul_ne_zero hx2 hqq h.2.1
    have hx0 : x ≠ vZero := by
      intro h
      rw [vzero_iff] at h
      exact hx2 h.2.1
    refine ⟨htk, ?_, ?_⟩
    · intro h
      rw [self_br, vzero_iff] at h
      simp only [vSmul] at h
      have : -(q ^ 4 - 1) * x.2.1 * x.2.1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq4) hx2) hx2
      exact this h.2.1
    · intro v
      constructor
      · intro hv
        exact wedge_smul v _ htk (wedge_of_ker q hq hq1 x v _ hx0 hv (ker_tk q x hc))
      · rintro ⟨t, rfl⟩
        rw [br_smul, ker_tk q x hc, smul_vzero]
  refine ⟨self_br q, ?_, ?_, ?_, e4, ?_, ?_, ?_, ?_⟩
  · -- (4b)
    intro x
    constructor
    · intro h
      have h1 := h ePlus
      have h3 := h eMinus
      rw [br_zero_iff] at h1 h3
      simp only [ePlus_1, ePlus_2, ePlus_3, eMinus_1, eMinus_2, eMinus_3] at h1 h3
      have hx2 : x.2.1 = 0 := cancel' hq1 (by linear_combination h1.1)
      have hx3 : x.2.2 = 0 := cancel' hq3 (by linear_combination h1.2.1)
      have hx1 : x.1 = 0 := cancel' hq3 (by linear_combination -h3.2.1)
      exact (vzero_iff x).mpr ⟨hx1, hx2, hx3⟩
    · rintro rfl v
      rw [br_zero_iff]
      simp only [vZero]
      refine ⟨?_, ?_, ?_⟩ <;> ring
  · -- (4c)
    intro x
    constructor
    · intro hinj
      have hx0 : x ≠ vZero := by
        intro h
        apply hP0
        apply hinj
        rw [h, br_zero_iff]
        simp only [vZero]
        refine ⟨?_, ?_, ?_⟩ <;> ring
      constructor
      · intro hx2
        apply hx0
        apply hinj
        rw [br_zero_iff, hx2]
        refine ⟨?_, ?_, ?_⟩ <;> ring
      · intro hc
        have h0 := hinj _ (ker_tk q x hc)
        rw [vzero_iff] at h0
        simp only [twistedKerGen] at h0
        apply hx0
        exact (vzero_iff x).mpr ⟨cancel' (pow_ne_zero 4 hq) (by linear_combination h0.1),
          cancel' hqq (by linear_combination h0.2.1), h0.2.2⟩
    · rintro ⟨hx2, hc⟩ v hv
      rw [br_zero_iff] at hv
      obtain ⟨hv1, hv2, hv3⟩ := hv
      have hD : q ^ 2 * (q ^ 2 - 1) * (q ^ 2 + 1) ^ 3 * x.2.1 * (x.1 * x.2.2 * q - x.2.1 ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hqq d2) (pow_ne_zero 3 hq1)) hx2)
          (sub_ne_zero.mpr hc)
      refine (vzero_iff v).mpr ⟨cancel' hD ?_, cancel' hD ?_, cancel' hD ?_⟩
      · linear_combination (-q^8*x.2.1^2 - q^6*x.2.1^2 - q^5*x.1*x.2.2 + q^4*x.2.1^2 - q^3*x.1*x.2.2 + q^2*x.2.1^2) * hv1 + (q^8*x.1*x.2.1 + 2*q^6*x.1*x.2.1 + q^4*x.1*x.2.1) * hv2 + (-q^7*x.1^2 - q^5*x.1^2) * hv3
      · linear_combination (-q^7*x.2.1*x.2.2 - q^5*x.2.1*x.2.2) * hv1 + (q^6*x.2.1^2 + 2*q^4*x.2.1^2 + q^2*x.2.1^2) * hv2 + (-q^5*x.1*x.2.1 - q^3*x.1*x.2.1) * hv3
      · linear_combination (-q^5*x.2.2^2 - q^3*x.2.2^2) * hv1 + (q^4*x.2.1*x.2.2 + 2*q^2*x.2.1*x.2.2 + x.2.1*x.2.2) * hv2 + (-q^7*x.1*x.2.2 + q^6*x.2.1^2 - q^5*x.1*x.2.2 + q^4*x.2.1^2 - q^2*x.2.1^2 - x.2.1^2) * hv3
  · -- (4d)
    intro x hx hx2 v
    constructor
    · intro hv
      have hxx : qBracket q x x = vZero := by
        rw [self_br, hx2, vzero_iff]
        simp only [vSmul]
        refine ⟨?_, ?_, ?_⟩ <;> ring
      exact wedge_smul v x hx (wedge_of_ker q hq hq1 x v x hx hv hxx)
    · rintro ⟨t, rfl⟩
      rw [br_smul, self_br, hx2]
      rw [vzero_iff]
      simp only [vSmul]
      refine ⟨?_, ?_, ?_⟩ <;> ring
  · -- (4f) Cartan
    intro v hv
    rw [br_zero_iff] at hv
    simp only [eCartan_1, eCartan_2, eCartan_3] at hv
    exact (vzero_iff v).mpr ⟨cancel' hq1 (by linear_combination hv.1),
      cancel' hq4' (by linear_combination hv.2.1),
      cancel' (mul_ne_zero hqq hq1) (by linear_combination -hv.2.2)⟩
  · -- (4f) ePlus
    intro v
    constructor
    · intro hv
      rw [br_zero_iff] at hv
      simp only [ePlus_1, ePlus_2, ePlus_3] at hv
      have h2 : v.2.1 = 0 := cancel' (mul_ne_zero hqq hq1) (by linear_combination -hv.1)
      have h3 : v.2.2 = 0 := cancel' hq3 (by linear_combination -hv.2.1)
      refine ⟨v.1, (smul_iff _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
      · rw [ePlus_1, mul_one]
      · rw [ePlus_2, mul_zero, h2]
      · rw [ePlus_3, mul_zero, h3]
    · rintro ⟨t, rfl⟩
      rw [br_zero_iff]
      simp only [vSmul, ePlus_1, ePlus_2, ePlus_3]
      refine ⟨?_, ?_, ?_⟩ <;> ring
  · -- (4f) (1, q, q)
    have h := e4 (1, q, q) hq (by show (1 : K) * q * q = q ^ 2; ring)
    exact ⟨h.2.1, h.2.2⟩
  · -- (4f) eMinus
    intro v
    constructor
    · intro hv
      rw [br_zero_iff] at hv
      simp only [eMinus_1, eMinus_2, eMinus_3] at hv
      have h1 : v.1 = 0 := cancel' hq3 (by linear_combination hv.2.1)
      have h2 : v.2.1 = 0 := cancel' hq1 (by linear_combination hv.2.2)
      refine ⟨v.2.2, (smul_iff _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
      · rw [eMinus_1, mul_zero, h1]
      · rw [eMinus_2, mul_zero, h2]
      · rw [eMinus_3, mul_one]
    · rintro ⟨t, rfl⟩
      rw [br_zero_iff]
      simp only [vSmul, eMinus_1, eMinus_2, eMinus_3]
      refine ⟨?_, ?_, ?_⟩ <;> ring

end OMA.S_mo_417529.Proof

theorem OMA.solution : type_of% @OMA.S_mo_417529.main :=
  ⟨OMA.S_mo_417529.Proof.p1a, OMA.S_mo_417529.Proof.p1b, OMA.S_mo_417529.Proof.p2a,
    OMA.S_mo_417529.Proof.p2b, OMA.S_mo_417529.Proof.p3, OMA.S_mo_417529.Proof.p4⟩
