import OMAStatements.S_mo_216368

namespace D265S

open Matrix OMA.S_mo_216368

/-! ## Part 1: the Lorentz cone -/

section Lorentz

/-- The Minkowski bilinear form. -/
def Bf (n : ℕ) (x y : Fin (n + 1) → ℝ) : ℝ :=
  x 0 * y 0 - ∑ i : Fin n, x i.succ * y i.succ

/-- The Minkowski bilinear form as a bilinear map. -/
def Bl (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (Bf n)
    (fun a b c => by
      simp only [Bf, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun r a b => by
      simp only [Bf, Pi.smul_apply, smul_eq_mul]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring)
    (fun a b c => by
      simp only [Bf, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun r a b => by
      simp only [Bf, Pi.smul_apply, smul_eq_mul]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring)

theorem Bl_apply (n : ℕ) (x y : Fin (n + 1) → ℝ) : Bl n x y = Bf n x y := rfl

theorem Bl_symm (n : ℕ) (x y : Fin (n + 1) → ℝ) : Bl n y x = Bl n x y := by
  rw [Bl_apply, Bl_apply]
  unfold Bf
  rw [mul_comm (y 0)]
  exact congrArg (fun t => x 0 * y 0 - t) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- Standard basis vectors. -/
def e (n : ℕ) (i j : Fin (n + 1)) : ℝ := if i = j then 1 else 0

theorem e00 (n : ℕ) : e n 0 0 = 1 := by
  unfold e
  exact if_pos rfl

theorem e0s {n : ℕ} (k : Fin n) : e n 0 k.succ = 0 := by
  unfold e
  exact if_neg (Fin.succ_ne_zero k).symm

theorem es0 {n : ℕ} (k : Fin n) : e n k.succ 0 = 0 := by
  unfold e
  exact if_neg (Fin.succ_ne_zero k)

theorem ess {n : ℕ} (k l : Fin n) : e n k.succ l.succ = if k = l then 1 else 0 := by
  by_cases h : k = l
  · rw [if_pos h, h]
    unfold e
    exact if_pos rfl
  · rw [if_neg h]
    unfold e
    exact if_neg fun h' => h (Fin.succ_injective _ h')

theorem decomp {n : ℕ} (x : Fin (n + 1) → ℝ) : x = ∑ i, x i • e n i := by
  funext j
  simp [e, Finset.sum_apply]

theorem expand {n : ℕ} (β : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ)
    (x y : Fin (n + 1) → ℝ) :
    β x y = ∑ i, ∑ j, x i * y j * β (e n i) (e n j) := by
  calc β x y = β (∑ i, x i • e n i) (∑ j, y j • e n j) := by rw [← decomp x, ← decomp y]
    _ = ∑ i, ∑ j, x i * y j * β (e n i) (e n j) := by
      rw [map_sum β (fun i => x i • e n i) Finset.univ, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul β (x i) (e n i), LinearMap.smul_apply,
        map_sum (β (e n i)) (fun j => y j • e n j) Finset.univ, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul (β (e n i)) (y j) (e n j), smul_eq_mul]
      ring

theorem B00 (n : ℕ) : Bl n (e n 0) (e n 0) = 1 := by
  rw [Bl_apply]
  unfold Bf
  simp [e00, e0s]

theorem B0s {n : ℕ} (k : Fin n) : Bl n (e n 0) (e n k.succ) = 0 := by
  rw [Bl_apply]
  unfold Bf
  simp [e00, e0s, es0]

theorem Bs0 {n : ℕ} (k : Fin n) : Bl n (e n k.succ) (e n 0) = 0 := by
  rw [Bl_symm]
  exact B0s k

theorem Bss {n : ℕ} (k l : Fin n) :
    Bl n (e n k.succ) (e n l.succ) = -(if k = l then 1 else 0) := by
  rw [Bl_apply]
  unfold Bf
  rw [es0, es0, Finset.sum_eq_single k]
  · by_cases h : k = l
    · rw [← h]
      simp [ess]
    · simp [ess, h, Ne.symm h]
  · intro i _ hi
    simp [ess, Ne.symm hi]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem Bxe0 {n : ℕ} (x : Fin (n + 1) → ℝ) : Bl n x (e n 0) = x 0 := by
  rw [Bl_apply]
  unfold Bf
  simp [e00, e0s]

theorem mink_eq {n : ℕ} (x : Fin (n + 1) → ℝ) : minkowskiForm n x = Bl n x x := by
  rw [Bl_apply]
  unfold minkowskiForm Bf
  simp only [sq]

theorem coneB {n : ℕ} (x : Fin (n + 1) → ℝ) :
    IsLorentzCone n x ↔ 0 < x 0 ∧ 0 < Bl n x x := by
  unfold IsLorentzCone
  rw [mink_eq]

theorem sq2 {n : ℕ} (β : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ)
    (hs : ∀ u v, β v u = β u v) (u v : Fin (n + 1) → ℝ) (a : ℝ) :
    β (u + a • v) (u + a • v) = β u u + 2 * a * β u v + a * a * β v v := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs u v]
  ring

theorem sq3 {n : ℕ} (β : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ)
    (hs : ∀ u v, β v u = β u v) (u v w : Fin (n + 1) → ℝ) (a b : ℝ) :
    β (u + a • v + b • w) (u + a • v + b • w) =
      β u u + a * a * β v v + b * b * β w w + 2 * a * β u v + 2 * b * β u w
        + 2 * a * b * β v w := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hs u v, hs u w, hs v w]
  ring

theorem Bl_smul {n : ℕ} (a : ℝ) (u : Fin (n + 1) → ℝ) :
    Bl n (a • u) (a • u) = a * a * Bl n u u := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem Bl_le {n : ℕ} (y : Fin (n + 1) → ℝ) : Bl n y y ≤ y 0 * y 0 := by
  rw [Bl_apply]
  unfold Bf
  have : 0 ≤ ∑ i : Fin n, y i.succ * y i.succ :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

theorem lim0 {q b c δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ε : ℝ, 0 < ε → ε < δ → 0 ≤ q + b * ε + c * ε ^ 2) : 0 ≤ q := by
  by_contra hq
  rw [not_le] at hq
  have hM : 0 < |b| + |c| + 1 := by positivity
  have hq' : 0 < -q / (2 * (|b| + |c| + 1)) := div_pos (by linarith) (by linarith)
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε ≤ 1 ∧
      ε ≤ -q / (2 * (|b| + |c| + 1)) :=
    ⟨min (δ / 2) (min 1 (-q / (2 * (|b| + |c| + 1)))),
      lt_min (by linarith) (lt_min one_pos hq'),
      lt_of_le_of_lt (min_le_left _ _) (by linarith),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hε4 : ε * (2 * (|b| + |c| + 1)) ≤ -q := (le_div_iff₀ (by linarith)).mp hε3
  have h1 := h ε hε hε1
  have hb : b * ε ≤ |b| * ε := mul_le_mul_of_nonneg_right (le_abs_self b) hε.le
  have hc1 : c * ε ^ 2 ≤ |c| * ε ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg ε)
  have hc2 : |c| * ε ^ 2 ≤ |c| * ε := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    nlinarith
  have hbe : 0 ≤ |b| * ε := mul_nonneg (abs_nonneg b) hε.le
  have hce : 0 ≤ |c| * ε := mul_nonneg (abs_nonneg c) hε.le
  nlinarith [abs_nonneg b, abs_nonneg c]

theorem null_pres {n : ℕ} (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hT : ∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x))
    (x : Fin (n + 1) → ℝ) (hx0 : 0 < x 0) (hxx : Bl n x x = 0) :
    Bl n (T x) (T x) = 0 := by
  have hs := Bl_symm n
  have hpos : ∀ ε : ℝ, 0 < ε → 0 < (T x) 0 + ε * T (e n 0) 0 ∧
      0 < Bl n (T x) (T x) + 2 * ε * Bl n (T x) (T (e n 0))
        + ε * ε * Bl n (T (e n 0)) (T (e n 0)) := by
    intro ε hε
    have hc : IsLorentzCone n (x + ε • e n 0) := by
      rw [coneB, sq2 (Bl n) hs, B00, Bxe0, hxx]
      refine ⟨?_, by nlinarith [mul_pos hε hx0, mul_pos hε hε]⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e00]
      linarith
    have h2 := (hT _).mp hc
    rw [coneB, map_add T x (ε • e n 0), map_smul T ε (e n 0), sq2 (Bl n) hs] at h2
    refine ⟨?_, h2.2⟩
    have h3 := h2.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3
    exact h3
  have hneg : ∀ ε : ℝ, 0 < ε → ε < x 0 → ¬ (0 < (T x) 0 - ε * T (e n 0) 0 ∧
      0 < Bl n (T x) (T x) + 2 * (-ε) * Bl n (T x) (T (e n 0))
        + (-ε) * (-ε) * Bl n (T (e n 0)) (T (e n 0))) := by
    intro ε hε hεx hcon
    have hnc : ¬ IsLorentzCone n (x + (-ε) • e n 0) := by
      rw [coneB, sq2 (Bl n) hs, B00, Bxe0, hxx]
      intro h
      have h' := h.2
      nlinarith [mul_pos hε hx0, mul_pos hε (sub_pos.mpr hεx)]
    apply hnc
    rw [hT, coneB, map_add T x ((-ε) • e n 0), map_smul T (-ε) (e n 0), sq2 (Bl n) hs]
    refine ⟨?_, hcon.2⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hcon.1]
  have hq0 : 0 ≤ Bl n (T x) (T x) := by
    refine lim0 one_pos (b := 2 * Bl n (T x) (T (e n 0)))
      (c := Bl n (T (e n 0)) (T (e n 0))) fun ε hε _ => ?_
    have h4 := (hpos ε hε).2
    nlinarith
  have ht0 : 0 ≤ (T x) 0 := by
    refine lim0 one_pos (b := T (e n 0) 0) (c := 0) fun ε hε _ => ?_
    have h4 := (hpos ε hε).1
    nlinarith
  rcases ht0.lt_or_eq with ht | ht
  · have hq1 : 0 ≤ -Bl n (T x) (T x) := by
      refine lim0 (δ := min (x 0) ((T x) 0 / (|T (e n 0) 0| + 1)))
        (lt_min hx0 (div_pos ht (by positivity)))
        (b := 2 * Bl n (T x) (T (e n 0))) (c := -Bl n (T (e n 0)) (T (e n 0)))
        fun ε hε hεδ => ?_
      have hε1 : ε < x 0 := lt_of_lt_of_le hεδ (min_le_left _ _)
      have hε2 : ε < (T x) 0 / (|T (e n 0) 0| + 1) := lt_of_lt_of_le hεδ (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hε2
      have hw : ε * T (e n 0) 0 ≤ ε * |T (e n 0) 0| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
      have hfirst : 0 < (T x) 0 - ε * T (e n 0) 0 := by nlinarith
      have h5 := hneg ε hε hε1
      have h6 : ¬ (0 < Bl n (T x) (T x) + 2 * (-ε) * Bl n (T x) (T (e n 0))
          + (-ε) * (-ε) * Bl n (T (e n 0)) (T (e n 0))) := fun h => h5 ⟨hfirst, h⟩
      rw [not_lt] at h6
      nlinarith
    linarith
  · have h7 := Bl_le (T x)
    rw [← ht] at h7
    linarith

theorem quad_scale {n : ℕ} (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hT : ∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) (x : Fin (n + 1) → ℝ) :
    Bl n (T x) (T x) = Bl n (T (e n 0)) (T (e n 0)) * Bl n x x := by
  have hs := Bl_symm n
  let β : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => Bl n (T u) (T v))
      (fun a b c => by simp only [map_add, LinearMap.add_apply])
      (fun r a b => by simp only [map_smul, LinearMap.smul_apply])
      (fun a b c => by simp only [map_add])
      (fun r a b => by simp only [map_smul])
  have hβ : ∀ u v, β u v = Bl n (T u) (T v) := fun u v => rfl
  have hβs : ∀ u v, β v u = β u v := fun u v => by rw [hβ, hβ, hs]
  have hc' : β (e n 0) (e n 0) = Bl n (T (e n 0)) (T (e n 0)) := rfl
  have hnull : ∀ y, 0 < y 0 → Bl n y y = 0 → β y y = 0 :=
    fun y h1 h2 => null_pres T hT y h1 h2
  have h1 : ∀ k : Fin n, β (e n 0) (e n k.succ) = 0 ∧
      β (e n k.succ) (e n k.succ) = -Bl n (T (e n 0)) (T (e n 0)) := by
    intro k
    have hp := hnull (e n 0 + (1 : ℝ) • e n k.succ)
      (by simp [e00, es0])
      (by rw [sq2 (Bl n) hs, B00, B0s, Bss, if_pos rfl]; norm_num)
    have hm := hnull (e n 0 + (-1 : ℝ) • e n k.succ)
      (by simp [e00, es0])
      (by rw [sq2 (Bl n) hs, B00, B0s, Bss, if_pos rfl]; norm_num)
    rw [sq2 β hβs, hc'] at hp hm
    constructor <;> linarith
  have h2 : ∀ k l : Fin n, k ≠ l → β (e n k.succ) (e n l.succ) = 0 := by
    intro k l hkl
    have hv := hnull (e n 0 + (3 / 5 : ℝ) • e n k.succ + (4 / 5 : ℝ) • e n l.succ)
      (by simp [e00, es0])
      (by
        rw [sq3 (Bl n) hs, B00, B0s, B0s, Bss, Bss, Bss, if_pos rfl, if_pos rfl, if_neg hkl]
        norm_num)
    rw [sq3 β hβs, hc', (h1 k).1, (h1 k).2, (h1 l).1, (h1 l).2] at hv
    linarith
  have hall : ∀ i j, β (e n i) (e n j) = Bl n (T (e n 0)) (T (e n 0)) * Bl n (e n i) (e n j) := by
    intro i j
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
    · rw [B00, mul_one, hc']
    · rw [(h1 l).1, B0s, mul_zero]
    · rw [hβs, (h1 k).1, Bs0, mul_zero]
    · by_cases hkl : k = l
      · rw [← hkl, (h1 k).2, Bss, if_pos rfl]
        ring
      · rw [h2 k l hkl, Bss, if_neg hkl]
        ring
  have hx : β x x = Bl n (T (e n 0)) (T (e n 0)) * Bl n x x := by
    rw [expand β x x, expand (Bl n) x x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hall]
    ring
  exact hx

/-- Scaling a linear equivalence by a nonzero scalar. -/
noncomputable def scaleEquiv {n : ℕ} (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (a : ℝ) (ha : a ≠ 0) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x := a • T x
  invFun y := T.symm (a⁻¹ • y)
  map_add' x y := by simp only [map_add, smul_add]
  map_smul' r x := by
    simp only [map_smul, RingHom.id_apply]
    exact smul_comm a r (T x)
  left_inv x := by simp [inv_smul_smul₀ ha]
  right_inv y := by simp [smul_inv_smul₀ ha]

theorem scaleEquiv_apply {n : ℕ} (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (a : ℝ)
    (ha : a ≠ 0) (x : Fin (n + 1) → ℝ) : scaleEquiv T a ha x = a • T x := rfl

theorem single0 (n : ℕ) : (Pi.single (0 : Fin (n + 1)) (1 : ℝ) : Fin (n + 1) → ℝ) = e n 0 := by
  funext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · rw [e00]
    exact Pi.single_eq_same _ _
  · rw [e0s]
    exact Pi.single_eq_of_ne (Fin.succ_ne_zero k) _

theorem fac_unique {n : ℕ} (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (p q : ℝ × ((Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)))
    (hp : 0 < p.1 ∧ IsOrthochronousLorentz n p.2 ∧ ∀ x, T x = p.1 • p.2 x)
    (hq : 0 < q.1 ∧ IsOrthochronousLorentz n q.2 ∧ ∀ x, T x = q.1 • q.2 x) : q = p := by
  obtain ⟨hp1, ⟨hpL, -⟩, hpT⟩ := hp
  obtain ⟨hq1, ⟨hqL, -⟩, hqT⟩ := hq
  have hBp : Bl n (T (e n 0)) (T (e n 0)) = p.1 * p.1 := by
    rw [hpT, Bl_smul, ← mink_eq, hpL, mink_eq, B00, mul_one]
  have hBq : Bl n (T (e n 0)) (T (e n 0)) = q.1 * q.1 := by
    rw [hqT, Bl_smul, ← mink_eq, hqL, mink_eq, B00, mul_one]
  have h1 : q.1 = p.1 := by nlinarith [mul_pos hp1 hq1]
  have h2 : q.2 = p.2 := by
    apply LinearEquiv.ext
    intro x
    have h := (hqT x).symm.trans (hpT x)
    rw [h1] at h
    have h' := congrArg (fun y => p.1⁻¹ • y) h
    simpa only [inv_smul_smul₀ hp1.ne'] using h'
  exact Prod.ext h1 h2

theorem rcs {n : ℕ} (u v : Fin (n + 1) → ℝ) (hu0 : 0 < u 0) (hu : 0 < Bl n u u)
    (hv0 : 0 < v 0) (hv : 0 < Bl n v v) : 0 < Bl n u v := by
  rw [Bl_apply] at hu hv ⊢
  unfold Bf at hu hv ⊢
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => u i.succ)
    (fun i : Fin n => v i.succ)
  simp only [sq] at hcs
  have hSu : 0 ≤ ∑ i : Fin n, u i.succ * u i.succ :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hSv : 0 ≤ ∑ i : Fin n, v i.succ * v i.succ :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : (∑ i : Fin n, u i.succ * u i.succ) * (∑ i : Fin n, v i.succ * v i.succ) ≤
      (∑ i : Fin n, u i.succ * u i.succ) * (v 0 * v 0) :=
    mul_le_mul_of_nonneg_left (by linarith) hSu
  have h2 : (∑ i : Fin n, u i.succ * u i.succ) * (v 0 * v 0) < (u 0 * u 0) * (v 0 * v 0) :=
    mul_lt_mul_of_pos_right (by linarith) (mul_pos hv0 hv0)
  have h3 : (∑ i : Fin n, u i.succ * v i.succ) * (∑ i : Fin n, u i.succ * v i.succ) <
      (u 0 * v 0) * (u 0 * v 0) := by nlinarith
  have h4 : (∑ i : Fin n, u i.succ * v i.succ) < u 0 * v 0 := by
    by_contra h
    rw [not_lt] at h
    have h5 := mul_self_le_mul_self (mul_pos hu0 hv0).le h
    linarith
  linarith

theorem ortho_cone {n : ℕ} (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hL : IsOrthochronousLorentz n L) (x : Fin (n + 1) → ℝ) :
    IsLorentzCone n x ↔ IsLorentzCone n (L x) := by
  obtain ⟨hQ, h0⟩ := hL
  rw [single0] at h0
  have hs := Bl_symm n
  have hQ' : ∀ y, Bl n (L y) (L y) = Bl n y y := fun y => by
    rw [← mink_eq, ← mink_eq, hQ]
  have hB : ∀ y z, Bl n (L y) (L z) = Bl n y z := by
    intro y z
    have h := hQ' (y + (1 : ℝ) • z)
    rw [map_add L y ((1 : ℝ) • z), map_smul L (1 : ℝ) z, sq2 (Bl n) hs, sq2 (Bl n) hs,
      hQ', hQ'] at h
    linarith
  have hf : 0 < Bl n (L (e n 0)) (L (e n 0)) := by
    rw [hQ', B00]
    exact one_pos
  have hxf : Bl n (L x) (L (e n 0)) = x 0 := by rw [hB, Bxe0]
  rw [coneB, coneB, hQ']
  constructor
  · rintro ⟨hx0, hxx⟩
    refine ⟨?_, hxx⟩
    have hle := Bl_le (L x)
    rw [hQ'] at hle
    by_contra hneg
    rw [not_lt] at hneg
    have hy0 : 0 < (-(L x)) 0 := by
      rw [Pi.neg_apply]
      nlinarith
    have hyy : 0 < Bl n (-(L x)) (-(L x)) := by
      simpa only [map_neg, LinearMap.neg_apply, neg_neg, hQ'] using hxx
    have h8 := rcs (-(L x)) (L (e n 0)) hy0 hyy h0 hf
    simp only [map_neg, LinearMap.neg_apply, hxf] at h8
    linarith
  · rintro ⟨hx0, hxx⟩
    refine ⟨?_, hxx⟩
    rw [← hxf]
    exact rcs (L x) (L (e n 0)) hx0 (by rw [hQ']; exact hxx) h0 hf

theorem pos_mul_iff' {l a : ℝ} (hl : 0 < l) : 0 < l * a ↔ 0 < a :=
  ⟨fun h => by
    by_contra h'
    rw [not_lt] at h'
    nlinarith, fun h => mul_pos hl h⟩

theorem scale_cone {n : ℕ} (l : ℝ) (hl : 0 < l) (y : Fin (n + 1) → ℝ) :
    IsLorentzCone n (l • y) ↔ IsLorentzCone n y := by
  rw [coneB, coneB, Bl_smul, Pi.smul_apply, smul_eq_mul, pos_mul_iff' hl,
    pos_mul_iff' (mul_pos hl hl)]

theorem part1 (n : ℕ) (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) :
    (∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) ↔
      ∃! p : ℝ × ((Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)),
        0 < p.1 ∧ IsOrthochronousLorentz n p.2 ∧ ∀ x, T x = p.1 • p.2 x := by
  constructor
  · intro hT
    have he0 : IsLorentzCone n (e n 0) := by
      rw [coneB, e00, B00]
      exact ⟨one_pos, one_pos⟩
    have hTe0 := (coneB _).mp ((hT _).mp he0)
    have hl2 := Real.mul_self_sqrt hTe0.2.le
    have hl := Real.sqrt_pos.mpr hTe0.2
    generalize Real.sqrt (Bl n (T (e n 0)) (T (e n 0))) = l at hl hl2
    have hlinv : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
    have hp : 0 < l ∧ IsOrthochronousLorentz n (scaleEquiv T l⁻¹ (inv_ne_zero hl.ne')) ∧
        ∀ x, T x = l • (scaleEquiv T l⁻¹ (inv_ne_zero hl.ne')) x := by
      refine ⟨hl, ⟨fun x => ?_, ?_⟩, fun x => ?_⟩
      · rw [mink_eq, mink_eq, scaleEquiv_apply, Bl_smul, quad_scale T hT, ← hl2]
        calc l⁻¹ * l⁻¹ * (l * l * Bl n x x) = (l⁻¹ * l) * (l⁻¹ * l) * Bl n x x := by ring
          _ = Bl n x x := by rw [hlinv]; ring
      · rw [single0, scaleEquiv_apply, Pi.smul_apply, smul_eq_mul]
        exact mul_pos (inv_pos.mpr hl) hTe0.1
      · rw [scaleEquiv_apply, smul_inv_smul₀ hl.ne']
    exact ⟨(l, scaleEquiv T l⁻¹ (inv_ne_zero hl.ne')), hp, fun q hq => fac_unique T _ q hp hq⟩
  · rintro ⟨p, ⟨hp1, hp2, hp3⟩, -⟩ x
    rw [hp3 x, scale_cone p.1 hp1]
    exact ortho_cone p.2 hp2 x

end Lorentz

/-! ## Parts 2-4: congruence actions on Hermitian positive definite matrices -/

section Gen

variable {R : Type*} [Ring R] [StarRing R] {n : ℕ}

theorem ent (g : Matrix (Fin n) (Fin n) R) (w : Fin n → R) (a b : Fin n) :
    (g * vecMulVec w (star w) * gᴴ) a b = (∑ k, g a k * w k) * star (∑ l, g b l * w l) := by
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, Pi.star_apply, star_sum,
    star_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  try exact Finset.sum_comm

theorem ent_single (g : Matrix (Fin n) (Fin n) R) (b k : Fin n) :
    ∑ l, g b l * (Pi.single k (1 : R) : Fin n → R) l = g b k := by
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, mul_one]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem rowdiag (g : Matrix (Fin n) (Fin n) R) (off : ∀ a b, a ≠ b → g a b = 0)
    (w : Fin n → R) (a : Fin n) : ∑ l, g a l * w l = g a a * w a :=
  Finset.sum_eq_single a (fun l _ hl => by rw [off a l (Ne.symm hl), zero_mul])
    (fun h => absurd (Finset.mem_univ a) h)

theorem hw_entries (g : Matrix (Fin n) (Fin n) R)
    (hw : ∀ w : Fin n → R, g * vecMulVec w (star w) * gᴴ = vecMulVec w (star w))
    (w : Fin n → R) (a b : Fin n) :
    (∑ k, g a k * w k) * star (∑ l, g b l * w l) = w a * star (w b) := by
  rw [← ent, hw, vecMulVec_apply, Pi.star_apply]

theorem hw_entriesT (g : Matrix (Fin n) (Fin n) R)
    (hw : ∀ w : Fin n → R, g * vecMulVec w (star w) * gᴴ = (vecMulVec w (star w))ᵀ)
    (w : Fin n → R) (a b : Fin n) :
    (∑ k, g a k * w k) * star (∑ l, g b l * w l) = w b * star (w a) := by
  rw [← ent, hw, transpose_apply, vecMulVec_apply, Pi.star_apply]

theorem kcore [NoZeroDivisors R] [Nontrivial R] (hR : ∀ x : R, x * star x = 0 → x = 0)
    (g : Matrix (Fin n) (Fin n) R)
    (hd : ∀ (w : Fin n → R) (a : Fin n),
      (∑ k, g a k * w k) * star (∑ l, g a l * w l) = w a * star (w a))
    (ho : ∀ a b : Fin n,
      (∑ k, g a k * (fun _ : Fin n => (1 : R)) k) *
        star (∑ l, g b l * (fun _ : Fin n => (1 : R)) l) = 1) :
    (∀ a b, a ≠ b → g a b = 0) ∧ (∀ a, g a a * star (g a a) = 1) ∧ (∀ a b, g a a = g b b) := by
  have hk : ∀ k a, g a k * star (g a k) =
      (Pi.single k (1 : R) : Fin n → R) a * star ((Pi.single k (1 : R) : Fin n → R) a) := by
    intro k a
    have h := hd (Pi.single k 1) a
    rw [ent_single] at h
    exact h
  have off : ∀ a b, a ≠ b → g a b = 0 := by
    intro a b hab
    apply hR
    rw [hk b a, Pi.single_eq_of_ne hab, star_zero, mul_zero]
  have dg : ∀ a, g a a * star (g a a) = 1 := by
    intro a
    rw [hk a a, Pi.single_eq_same, star_one, mul_one]
  have rs : ∀ a, ∑ l, g a l = g a a := fun a =>
    Finset.sum_eq_single a (fun l _ hl => off a l (Ne.symm hl))
      (fun h => absurd (Finset.mem_univ a) h)
  refine ⟨off, dg, fun a b => ?_⟩
  have h1 := ho a b
  simp only [mul_one] at h1
  rw [rs, rs] at h1
  have hne : star (g b b) ≠ 0 := by
    intro h0
    have h2 := dg b
    rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  have h3 : (g a a - g b b) * star (g b b) = 0 := by rw [sub_mul, h1, dg b, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hne)

theorem kcoreN [NoZeroDivisors R] [Nontrivial R] (hR : ∀ x : R, x * star x = 0 → x = 0)
    (g : Matrix (Fin n) (Fin n) R)
    (hw : ∀ w : Fin n → R, g * vecMulVec w (star w) * gᴴ = vecMulVec w (star w)) :
    (∀ a b, a ≠ b → g a b = 0) ∧ (∀ a, g a a * star (g a a) = 1) ∧ (∀ a b, g a a = g b b) :=
  kcore hR g (fun w a => hw_entries g hw w a a)
    (fun a b => by simpa using hw_entries g hw (fun _ => 1) a b)

theorem kcoreT [NoZeroDivisors R] [Nontrivial R] (hR : ∀ x : R, x * star x = 0 → x = 0)
    (g : Matrix (Fin n) (Fin n) R)
    (hw : ∀ w : Fin n → R, g * vecMulVec w (star w) * gᴴ = (vecMulVec w (star w))ᵀ) :
    (∀ a b, a ≠ b → g a b = 0) ∧ (∀ a, g a a * star (g a a) = 1) ∧ (∀ a b, g a a = g b b) :=
  kcore hR g (fun w a => hw_entriesT g hw w a a)
    (fun a b => by simpa using hw_entriesT g hw (fun _ => 1) a b)

theorem comm_gen (g : Matrix (Fin n) (Fin n) R)
    (hw : ∀ w : Fin n → R, g * vecMulVec w (star w) * gᴴ = vecMulVec w (star w))
    (off : ∀ a b, a ≠ b → g a b = 0) (eqd : ∀ a b, g a a = g b b) (i0 i1 : Fin n)
    (h01 : i0 ≠ i1) (hsu : star (g i0 i0) * g i0 i0 = 1) (q : R) :
    g i0 i0 * star q = star q * g i0 i0 := by
  have hw01 := hw_entries g hw ((Pi.single i0 1 + Pi.single i1 q : Fin n → R)) i0 i1
  rw [rowdiag g off, rowdiag g off] at hw01
  have hw0 : (Pi.single i0 1 + Pi.single i1 q : Fin n → R) i0 = 1 := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, add_zero]
  have hw1 : (Pi.single i0 1 + Pi.single i1 q : Fin n → R) i1 = q := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, zero_add]
  rw [hw0, hw1, eqd i1 i0, mul_one, one_mul, star_mul] at hw01
  calc g i0 i0 * star q = g i0 i0 * (star q * star (g i0 i0)) * g i0 i0 := by
        rw [mul_assoc, mul_assoc, hsu, mul_one]
    _ = star q * g i0 i0 := by rw [hw01]

theorem herm_test (w : Fin n → R) : (1 + vecMulVec w (star w)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_add, conjTranspose_one, conjTranspose_vecMulVec, star_star]

theorem one_conj (X : Matrix (Fin n) (Fin n) R) : (1 : Matrix (Fin n) (Fin n) R) * X * 1ᴴ = X := by
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem neg_one_conj (X : Matrix (Fin n) (Fin n) R) :
    (-1 : Matrix (Fin n) (Fin n) R) * X * (-1)ᴴ = X := by
  rw [conjTranspose_neg, conjTranspose_one, neg_mul, Matrix.one_mul, mul_neg, Matrix.mul_one,
    neg_neg]

theorem from_test (g X M : Matrix (Fin n) (Fin n) R) (h1 : g * 1 * gᴴ = 1)
    (h2 : g * (1 + M) * gᴴ = 1 + X) : g * M * gᴴ = X := by
  rw [mul_add, add_mul, h1] at h2
  exact add_left_cancel h2

theorem idq (v w : Fin n → R) :
    star v ⬝ᵥ ((1 + vecMulVec w (star w)) *ᵥ v) =
      star v ⬝ᵥ v + (star v ⬝ᵥ w) * star (star v ⬝ᵥ w) := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  congr 1
  simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, star_sum, star_mul, star_star,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  try exact Finset.sum_comm

theorem conj_vec (A X : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    star v ⬝ᵥ ((A * X * Aᴴ) *ᵥ v) = star (Aᴴ *ᵥ v) ⬝ᵥ (X *ᵥ (Aᴴ *ᵥ v)) := by
  have h1 : (A * X * Aᴴ) *ᵥ v = A *ᵥ (X *ᵥ (Aᴴ *ᵥ v)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, dotProduct_mulVec (star v) A, star_mulVec, conjTranspose_conjTranspose]

theorem ne_zero_ct (g : (Matrix (Fin n) (Fin n) R)ˣ) (v : Fin n → R) (hv : v ≠ 0) :
    (g.1)ᴴ *ᵥ v ≠ 0 := by
  intro h0
  apply hv
  have h : v = ((g⁻¹).1)ᴴ *ᵥ ((g.1)ᴴ *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one,
      Matrix.one_mulVec]
  rw [h, h0, Matrix.mulVec_zero]

theorem fwd_conj (P : R → Prop) (g : (Matrix (Fin n) (Fin n) R)ˣ)
    (X : Matrix (Fin n) (Fin n) R)
    (h : X.IsHermitian ∧ ∀ v : Fin n → R, v ≠ 0 → P (star v ⬝ᵥ X *ᵥ v)) :
    (g.1 * X * (g.1)ᴴ).IsHermitian ∧
      ∀ v : Fin n → R, v ≠ 0 → P (star v ⬝ᵥ (g.1 * X * (g.1)ᴴ) *ᵥ v) := by
  refine ⟨isHermitian_mul_mul_conjTranspose _ h.1, fun v hv => ?_⟩
  rw [conj_vec]
  exact h.2 _ (ne_zero_ct g v hv)

theorem gen_conj (P : R → Prop) (g : (Matrix (Fin n) (Fin n) R)ˣ)
    (X : Matrix (Fin n) (Fin n) R) :
    (X.IsHermitian ∧ ∀ v : Fin n → R, v ≠ 0 → P (star v ⬝ᵥ X *ᵥ v)) ↔
    ((g.1 * X * (g.1)ᴴ).IsHermitian ∧
      ∀ v : Fin n → R, v ≠ 0 → P (star v ⬝ᵥ (g.1 * X * (g.1)ᴴ) *ᵥ v)) := by
  refine ⟨fwd_conj P g X, fun h => ?_⟩
  have h2 := fwd_conj P g⁻¹ _ h
  have key : (g⁻¹).1 * (g.1 * X * (g.1)ᴴ) * ((g⁻¹).1)ᴴ = X := by
    rw [show (g⁻¹).1 * (g.1 * X * (g.1)ᴴ) * ((g⁻¹).1)ᴴ
        = ((g⁻¹).1 * g.1) * X * ((g.1)ᴴ * ((g⁻¹).1)ᴴ) by simp only [Matrix.mul_assoc],
      ← conjTranspose_mul, Units.inv_mul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [key] at h2
  exact h2

end Gen

/-! ### Real symmetric matrices -/

theorem real_conj (n : ℕ) (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) (X : Matrix (Fin n) (Fin n) ℝ) :
    X.PosDef ↔ (g.1 * X * g.1ᵀ).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff g.isUnit).symm

theorem real_test {n : ℕ} (w : Fin n → ℝ) : (1 + vecMulVec w (star w)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (herm_test w) ?_
  intro x hx
  rw [idq]
  have h1 : 0 ≤ (star x ⬝ᵥ w) * star (star x ⬝ᵥ w) := by
    rw [star_trivial]
    exact mul_self_nonneg _
  have h2 : 0 < star x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [dotProduct]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rw [Pi.star_apply, star_trivial]
      exact mul_self_nonneg _
    · rw [Pi.star_apply, star_trivial]
      exact mul_self_pos.mpr hi
  linarith

theorem real_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  have h := real_test (0 : Fin n → ℝ)
  rwa [zero_vecMulVec, add_zero] at h

theorem real_ker (n : ℕ) (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    (∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → g.1 * X * g.1ᵀ = X) ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro H
    have H' : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → g.1 * X * (g.1)ᴴ = X := by
      intro X hX
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact H X hX
    have h1 := H' 1 real_one
    have hw : ∀ w : Fin n → ℝ,
        g.1 * vecMulVec w (star w) * (g.1)ᴴ = vecMulVec w (star w) := fun w =>
      from_test _ _ _ h1 (H' _ (real_test w))
    obtain ⟨off, dg, eqd⟩ := kcoreN (fun x hx => by
        rw [star_trivial] at hx
        exact mul_self_eq_zero.mp hx) g.1 hw
    rcases n with _ | m
    · left
      exact Units.ext (Matrix.ext fun a _ => a.elim0)
    · have hu := dg 0
      rw [star_trivial] at hu
      rcases mul_self_eq_one_iff.mp hu with hu1 | hu1
      · left
        apply Units.ext
        ext a b
        by_cases hab : a = b
        · rw [← hab, eqd a 0, hu1]
          simp
        · rw [off a b hab]
          simp [Matrix.one_apply_ne hab]
      · right
        apply Units.ext
        ext a b
        by_cases hab : a = b
        · rw [← hab, eqd a 0, hu1]
          simp
        · rw [off a b hab]
          simp [Matrix.one_apply_ne hab]
  · rintro (rfl | rfl) X _
    · rw [Units.val_one, transpose_one, Matrix.one_mul, Matrix.mul_one]
    · rw [Units.val_neg, Units.val_one, transpose_neg, transpose_one, neg_mul, Matrix.one_mul,
        mul_neg, Matrix.mul_one, neg_neg]

/-! ### Complex Hermitian matrices -/

theorem cx_hR : ∀ x : ℂ, x * star x = 0 → x = 0 := by
  intro x hx
  have h := Complex.mul_conj x
  rw [starRingEnd_apply] at h
  rw [h, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at hx
  exact hx

theorem reC_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (AddMonoidHom.mk' (fun z : ℂ => z.re) Complex.add_re) f s

theorem cx_test {n : ℕ} (w : Fin n → ℂ) : IsHermPosDefC (1 + vecMulVec w (star w)) := by
  unfold IsHermPosDefC
  refine ⟨?_, fun v hv => ?_⟩
  · unfold Matrix.IsHermitian
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_vecMulVec, star_star]
  · rw [idq, Complex.add_re]
    have h1 : 0 ≤ ((star v ⬝ᵥ w) * star (star v ⬝ᵥ w)).re := by
      have hc := Complex.mul_conj (star v ⬝ᵥ w)
      rw [starRingEnd_apply] at hc
      rw [hc, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have h2 : 0 < (star v ⬝ᵥ v).re := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      rw [dotProduct, reC_sum]
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · have hz := @Complex.normSq_eq_conj_mul_self (v j)
        rw [starRingEnd_apply] at hz
        rw [Pi.star_apply, ← hz, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      · have hz := @Complex.normSq_eq_conj_mul_self (v i)
        rw [starRingEnd_apply] at hz
        rw [Pi.star_apply, ← hz, Complex.ofReal_re]
        exact Complex.normSq_pos.mpr hi
    linarith

theorem cx_one {n : ℕ} : IsHermPosDefC (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have h := cx_test (0 : Fin n → ℂ)
  rwa [zero_vecMulVec, add_zero] at h

theorem cx_conj {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℂ) :
    IsHermPosDefC X ↔ IsHermPosDefC (g.1 * X * g.1ᴴ) :=
  gen_conj (fun z : ℂ => 0 < z.re) g X

theorem cx_ker (n : ℕ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X → g.1 * X * g.1ᴴ = X) ↔
      ∃ u : ℂ, Complex.normSq u = 1 ∧ g.1 = u • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  constructor
  · intro H
    have h1 : g.1 * 1 * (g.1)ᴴ = 1 := H 1 cx_one
    have hw : ∀ w : Fin n → ℂ,
        g.1 * vecMulVec w (star w) * (g.1)ᴴ = vecMulVec w (star w) := fun w =>
      from_test _ _ _ h1 (H _ (cx_test w))
    obtain ⟨off, dg, eqd⟩ := kcoreN cx_hR g.1 hw
    rcases n with _ | m
    · exact ⟨1, Complex.normSq_one, Matrix.ext fun a _ => a.elim0⟩
    · refine ⟨g.1 0 0, ?_, ?_⟩
      · have h := dg 0
        have hc := Complex.mul_conj (g.1 0 0)
        rw [starRingEnd_apply] at hc
        rw [hc] at h
        exact_mod_cast h
      · ext a b
        by_cases hab : a = b
        · rw [← hab, eqd a 0]
          simp
        · rw [off a b hab]
          simp [Matrix.one_apply_ne hab]
  · rintro ⟨u, hu, hg⟩ X _
    have hu' : star u * u = 1 := by
      have hc := Complex.mul_conj u
      rw [starRingEnd_apply] at hc
      rw [mul_comm, hc, hu, Complex.ofReal_one]
    rw [hg, conjTranspose_smul, conjTranspose_one, smul_mul_assoc, Matrix.one_mul,
      mul_smul_comm, Matrix.mul_one, smul_smul, hu', one_smul]

theorem cx_tr {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (h : IsHermPosDefC X) :
    IsHermPosDefC Xᵀ := by
  unfold IsHermPosDefC at h ⊢
  refine ⟨h.1.transpose, fun v hv => ?_⟩
  have hsv : star v ≠ 0 := fun h0 => hv (by rw [← star_star v, h0, star_zero])
  have key : star v ⬝ᵥ (Xᵀ *ᵥ v) = star (star v) ⬝ᵥ (X *ᵥ star v) := by
    rw [star_star, mulVec_transpose, dotProduct_comm (star v) (v ᵥ* X),
      dotProduct_mulVec v X (star v)]
  rw [key]
  exact h.2 _ hsv

theorem cx_tr_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    IsHermPosDefC X ↔ IsHermPosDefC Xᵀ :=
  ⟨cx_tr X, fun h => by
    have h' := cx_tr _ h
    rwa [transpose_transpose] at h'⟩

theorem cx_notr (n : ℕ) (hn : 2 ≤ n) : ¬ ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
    ∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X → g.1 * X * g.1ᴴ = Xᵀ := by
  rintro ⟨g, H⟩
  have h1 : g.1 * 1 * (g.1)ᴴ = 1 := by rw [H 1 cx_one, transpose_one]
  have hw : ∀ w : Fin n → ℂ,
      g.1 * vecMulVec w (star w) * (g.1)ᴴ = (vecMulVec w (star w))ᵀ := by
    intro w
    have h := H _ (cx_test w)
    rw [transpose_add, transpose_one] at h
    exact from_test _ _ _ h1 h
  obtain ⟨off, dg, eqd⟩ := kcoreT cx_hR g.1 hw
  obtain ⟨i0, hi0⟩ : ∃ i : Fin n, i.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i : Fin n, i.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have h01 : i0 ≠ i1 := by
    intro h
    rw [h] at hi0
    omega
  have hw01 := hw_entriesT g.1 hw ((Pi.single i0 1 + Pi.single i1 Complex.I : Fin n → ℂ)) i0 i1
  rw [rowdiag g.1 off, rowdiag g.1 off] at hw01
  have hw0 : (Pi.single i0 1 + Pi.single i1 Complex.I : Fin n → ℂ) i0 = 1 := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, add_zero]
  have hw1 : (Pi.single i0 1 + Pi.single i1 Complex.I : Fin n → ℂ) i1 = Complex.I := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, zero_add]
  rw [hw0, hw1, eqd i1 i0, star_mul, star_one, mul_one, mul_one] at hw01
  have h3 : g.1 i0 i0 * star (g.1 i0 i0) * star Complex.I = Complex.I := by
    calc g.1 i0 i0 * star (g.1 i0 i0) * star Complex.I
        = g.1 i0 i0 * (star Complex.I * star (g.1 i0 i0)) := by ring
      _ = Complex.I := hw01
  have hI : star Complex.I = -Complex.I :=
    (starRingEnd_apply (R := ℂ) Complex.I).symm.trans Complex.conj_I
  rw [dg i0, one_mul, hI] at h3
  have h4 := congrArg Complex.im h3
  rw [Complex.neg_im, Complex.I_im] at h4
  linarith

/-! ### Quaternionic Hermitian matrices -/

/-- The quaternion `i`. -/
def QI : Quaternion ℝ := QuaternionAlgebra.mk 0 1 0 0

/-- The quaternion `j`. -/
def QJ : Quaternion ℝ := QuaternionAlgebra.mk 0 0 1 0

theorem QI_re : QI.re = 0 := rfl
theorem QI_imI : QI.imI = 1 := rfl
theorem QI_imJ : QI.imJ = 0 := rfl
theorem QI_imK : QI.imK = 0 := rfl
theorem QJ_re : QJ.re = 0 := rfl
theorem QJ_imI : QJ.imI = 0 := rfl
theorem QJ_imJ : QJ.imJ = 1 := rfl
theorem QJ_imK : QJ.imK = 0 := rfl

theorem qt_hR : ∀ x : Quaternion ℝ, x * star x = 0 → x = 0 := by
  intro x hx
  rw [Quaternion.self_mul_star] at hx
  have h := congrArg (fun z : Quaternion ℝ => z.re) hx
  simp only [Quaternion.re_coe, Quaternion.re_zero] at h
  exact Quaternion.normSq_eq_zero.mp h

theorem reH_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (AddMonoidHom.mk' (fun z : Quaternion ℝ => z.re) fun a b => Quaternion.re_add a b) f s

theorem qt_test {n : ℕ} (w : Fin n → Quaternion ℝ) :
    IsHermPosDefH (1 + vecMulVec w (star w)) := by
  unfold IsHermPosDefH
  refine ⟨?_, fun v hv => ?_⟩
  · exact herm_test w
  · have key : star v ⬝ᵥ ((1 + vecMulVec w (star w)) *ᵥ v) =
        star v ⬝ᵥ v + (star v ⬝ᵥ w) * star (star v ⬝ᵥ w) := idq v w
    rw [key, Quaternion.re_add]
    have h1 : 0 ≤ ((star v ⬝ᵥ w) * star (star v ⬝ᵥ w)).re := by
      rw [Quaternion.self_mul_star, Quaternion.re_coe]
      exact Quaternion.normSq_nonneg
    have h2 : 0 < (star v ⬝ᵥ v).re := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      rw [dotProduct, reH_sum]
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · rw [Pi.star_apply, Quaternion.star_mul_self, Quaternion.re_coe]
        exact Quaternion.normSq_nonneg
      · rw [Pi.star_apply, Quaternion.star_mul_self, Quaternion.re_coe]
        exact lt_of_le_of_ne Quaternion.normSq_nonneg
          (Ne.symm (Quaternion.normSq_ne_zero.mpr hi))
    linarith

theorem qt_one {n : ℕ} : IsHermPosDefH (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
  have h := qt_test (0 : Fin n → Quaternion ℝ)
  rwa [zero_vecMulVec, add_zero] at h

theorem qt_conj {n : ℕ} (g : (Matrix (Fin n) (Fin n) (Quaternion ℝ))ˣ)
    (X : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    IsHermPosDefH X ↔ IsHermPosDefH (g.1 * X * g.1ᴴ) :=
  gen_conj (fun z : Quaternion ℝ => 0 < z.re) g X

theorem real_of_comm (u : Quaternion ℝ) (hI : u * star QI = star QI * u)
    (hJ : u * star QJ = star QJ * u) : u.imI = 0 ∧ u.imJ = 0 ∧ u.imK = 0 := by
  have e1 := congrArg (fun z : Quaternion ℝ => z.imK) hI
  have e2 := congrArg (fun z : Quaternion ℝ => z.imJ) hI
  have e3 := congrArg (fun z : Quaternion ℝ => z.imK) hJ
  simp only [Quaternion.imK_mul, Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, QI_re, QI_imI, QI_imJ, QI_imK, QJ_re, QJ_imI,
    QJ_imJ, QJ_imK] at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem qt_ker (n : ℕ) (hn : 2 ≤ n) (g : (Matrix (Fin n) (Fin n) (Quaternion ℝ))ˣ) :
    (∀ X : Matrix (Fin n) (Fin n) (Quaternion ℝ), IsHermPosDefH X → g.1 * X * g.1ᴴ = X) ↔
      g = 1 ∨ g = -1 := by
  constructor
  · intro H
    have h1 : g.1 * 1 * (g.1)ᴴ = 1 := H 1 qt_one
    have hw : ∀ w : Fin n → Quaternion ℝ,
        g.1 * vecMulVec w (star w) * (g.1)ᴴ = vecMulVec w (star w) := fun w =>
      from_test _ _ _ h1 (H _ (qt_test w))
    obtain ⟨off, dg, eqd⟩ := kcoreN qt_hR g.1 hw
    have dg' : ∀ a, g.1 a a * star (g.1 a a) = 1 := dg
    obtain ⟨i0, hi0⟩ : ∃ i : Fin n, i.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨i1, hi1⟩ : ∃ i : Fin n, i.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
    have h01 : i0 ≠ i1 := by
      intro h
      rw [h] at hi0
      omega
    have hsu : star (g.1 i0 i0) * g.1 i0 i0 = 1 := by
      rw [Quaternion.star_mul_self, ← Quaternion.self_mul_star, dg' i0]
    have hcI : g.1 i0 i0 * star QI = star QI * g.1 i0 i0 :=
      comm_gen g.1 hw off eqd i0 i1 h01 hsu QI
    have hcJ : g.1 i0 i0 * star QJ = star QJ * g.1 i0 i0 :=
      comm_gen g.1 hw off eqd i0 i1 h01 hsu QJ
    obtain ⟨hI, hJ, hK⟩ := real_of_comm (g.1 i0 i0) hcI hcJ
    have hre := congrArg (fun z : Quaternion ℝ => z.re) (dg' i0)
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, hI, hJ, hK, Quaternion.re_one] at hre
    have hr : (g.1 i0 i0).re * (g.1 i0 i0).re = 1 := by linarith
    have hdiag : ∀ a, g.1 a a = g.1 i0 i0 := fun a => eqd a i0
    rcases mul_self_eq_one_iff.mp hr with hr1 | hr1
    · left
      have hu : g.1 i0 i0 = 1 := by
        ext
        · rw [hr1, Quaternion.re_one]
        · rw [hI, Quaternion.imI_one]
        · rw [hJ, Quaternion.imJ_one]
        · rw [hK, Quaternion.imK_one]
      apply Units.ext
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b
      · rw [← hab, hdiag a, hu]
        simp
      · rw [off a b hab]
        simp [Matrix.one_apply_ne hab]
    · right
      have hu : g.1 i0 i0 = -1 := by
        ext
        · rw [hr1, Quaternion.re_neg, Quaternion.re_one]
        · rw [hI, Quaternion.imI_neg, Quaternion.imI_one, neg_zero]
        · rw [hJ, Quaternion.imJ_neg, Quaternion.imJ_one, neg_zero]
        · rw [hK, Quaternion.imK_neg, Quaternion.imK_one, neg_zero]
      apply Units.ext
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b
      · rw [← hab, hdiag a, hu]
        simp
      · rw [off a b hab]
        simp [Matrix.one_apply_ne hab]
  · rintro (rfl | rfl) X _
    · rw [Units.val_one]
      exact one_conj X
    · rw [Units.val_neg, Units.val_one]
      exact neg_one_conj X

end D265S

theorem OMA.solution : type_of% @OMA.S_mo_216368.main := by
  refine ⟨fun n T => D265S.part1 n T,
    fun n => ⟨fun g X => D265S.real_conj n g X, fun g => D265S.real_ker n g⟩,
    fun n => ⟨fun g X => D265S.cx_conj g X, fun g => D265S.cx_ker n g,
      fun X => D265S.cx_tr_iff X, fun hn => D265S.cx_notr n hn⟩,
    fun n => ⟨fun g X => D265S.qt_conj g X, fun hn g => D265S.qt_ker n hn g⟩⟩
