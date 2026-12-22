import OMAStatements.S_mo_506511
import Mathlib

namespace OMA.FMet
open scoped commutatorElement

/-! ### Hall's center-by-metabelian group: matrices `[[1,a,c],[0,u,b],[0,0,1]]` -/

structure P where
  u : ℚˣ
  a : ℚ
  b : ℚ
  c : ℚ

theorem P.ext {p q : P} (hu : p.u = q.u) (ha : p.a = q.a) (hb : p.b = q.b) (hc : p.c = q.c) :
    p = q := by
  obtain ⟨pu, pa, pb, pc⟩ := p
  obtain ⟨qu, qa, qb, qc⟩ := q
  have hu' : pu = qu := hu
  have ha' : pa = qa := ha
  have hb' : pb = qb := hb
  have hc' : pc = qc := hc
  rw [hu', ha', hb', hc']

def pmul (p q : P) : P :=
  ⟨p.u * q.u, q.a + p.a * (q.u : ℚ), (p.u : ℚ) * q.b + p.b, q.c + p.a * q.b + p.c⟩

def pone : P := ⟨1, 0, 0, 0⟩

def pinv (p : P) : P :=
  ⟨p.u⁻¹, -(p.a * ((p.u⁻¹ : ℚˣ) : ℚ)), -(((p.u⁻¹ : ℚˣ) : ℚ) * p.b),
    p.a * ((p.u⁻¹ : ℚˣ) : ℚ) * p.b - p.c⟩

theorem inv_unit (u : ℚˣ) : ((u⁻¹ : ℚˣ) : ℚ) * (u : ℚ) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem pmul_assoc (p q r : P) : pmul (pmul p q) r = pmul p (pmul q r) := by
  refine P.ext ?_ ?_ ?_ ?_
  · exact mul_assoc _ _ _
  · show r.a + (q.a + p.a * (q.u : ℚ)) * (r.u : ℚ) =
      (r.a + q.a * (r.u : ℚ)) + p.a * ((q.u * r.u : ℚˣ) : ℚ)
    rw [Units.val_mul]; ring
  · show ((p.u * q.u : ℚˣ) : ℚ) * r.b + ((p.u : ℚ) * q.b + p.b) =
      (p.u : ℚ) * ((q.u : ℚ) * r.b + q.b) + p.b
    rw [Units.val_mul]; ring
  · show r.c + (q.a + p.a * (q.u : ℚ)) * r.b + (q.c + p.a * q.b + p.c) =
      (r.c + q.a * r.b + q.c) + p.a * ((q.u : ℚ) * r.b + q.b) + p.c
    ring

theorem pone_mul (p : P) : pmul pone p = p := by
  refine P.ext ?_ ?_ ?_ ?_
  · exact one_mul _
  · show p.a + 0 * (p.u : ℚ) = p.a
    ring
  · show ((1 : ℚˣ) : ℚ) * p.b + 0 = p.b
    rw [Units.val_one]; ring
  · show p.c + 0 * p.b + 0 = p.c
    ring

theorem pmul_one (p : P) : pmul p pone = p := by
  refine P.ext ?_ ?_ ?_ ?_
  · exact mul_one _
  · show 0 + p.a * ((1 : ℚˣ) : ℚ) = p.a
    rw [Units.val_one]; ring
  · show (p.u : ℚ) * 0 + p.b = p.b
    ring
  · show 0 + p.a * 0 + p.c = p.c
    ring

theorem pinv_mul (p : P) : pmul (pinv p) p = pone := by
  have h := inv_unit p.u
  refine P.ext ?_ ?_ ?_ ?_
  · exact inv_mul_cancel _
  · show p.a + -(p.a * ((p.u⁻¹ : ℚˣ) : ℚ)) * (p.u : ℚ) = 0
    linear_combination (-p.a) * h
  · show ((p.u⁻¹ : ℚˣ) : ℚ) * p.b + -(((p.u⁻¹ : ℚˣ) : ℚ) * p.b) = 0
    ring
  · show p.c + -(p.a * ((p.u⁻¹ : ℚˣ) : ℚ)) * p.b + (p.a * ((p.u⁻¹ : ℚˣ) : ℚ) * p.b - p.c) = 0
    ring

instance : Group P where
  mul := pmul
  one := pone
  inv := pinv
  mul_assoc := pmul_assoc
  one_mul := pone_mul
  mul_one := pmul_one
  inv_mul_cancel := pinv_mul

theorem mul_u (p q : P) : (p * q).u = p.u * q.u := rfl
theorem mul_a (p q : P) : (p * q).a = q.a + p.a * (q.u : ℚ) := rfl
theorem mul_b (p q : P) : (p * q).b = (p.u : ℚ) * q.b + p.b := rfl
theorem mul_c (p q : P) : (p * q).c = q.c + p.a * q.b + p.c := rfl
theorem inv_u (p : P) : (p⁻¹).u = p.u⁻¹ := rfl
theorem inv_a (p : P) : (p⁻¹).a = -(p.a * ((p.u⁻¹ : ℚˣ) : ℚ)) := rfl
theorem inv_b (p : P) : (p⁻¹).b = -(((p.u⁻¹ : ℚˣ) : ℚ) * p.b) := rfl
theorem inv_c (p : P) : (p⁻¹).c = p.a * ((p.u⁻¹ : ℚˣ) : ℚ) * p.b - p.c := rfl
theorem one_u : (1 : P).u = 1 := rfl
theorem one_a : (1 : P).a = 0 := rfl
theorem one_b : (1 : P).b = 0 := rfl
theorem one_c : (1 : P).c = 0 := rfl

/-- The subgroup `u = 1`. -/
def K : Subgroup P where
  carrier := {p | p.u = 1}
  mul_mem' := by
    intro p q hp hq
    have hp' : p.u = 1 := hp
    have hq' : q.u = 1 := hq
    show (p * q).u = 1
    rw [mul_u, hp', hq', mul_one]
  one_mem' := show (1 : P).u = 1 from rfl
  inv_mem' := by
    intro p hp
    have hp' : p.u = 1 := hp
    show (p⁻¹).u = 1
    rw [inv_u, hp', inv_one]

/-- Central matrices whose corner entry is integral after multiplying by `M`. -/
def Z (M : ℚ) : Subgroup P where
  carrier := {p | p.u = 1 ∧ p.a = 0 ∧ p.b = 0 ∧ ∃ k : ℤ, M * p.c = k}
  mul_mem' := by
    rintro p q ⟨h1, h2, h3, k, hk⟩ ⟨g1, g2, g3, l, hl⟩
    refine ⟨?_, ?_, ?_, k + l, ?_⟩
    · rw [mul_u, h1, g1, mul_one]
    · rw [mul_a, h2, g2]; ring
    · rw [mul_b, h3, g3]; ring
    · rw [mul_c, h2, Int.cast_add, ← hk, ← hl]; ring
  one_mem' := ⟨rfl, rfl, rfl, 0, by rw [one_c, Int.cast_zero, mul_zero]⟩
  inv_mem' := by
    rintro p ⟨h1, h2, h3, k, hk⟩
    refine ⟨?_, ?_, ?_, -k, ?_⟩
    · rw [inv_u, h1, inv_one]
    · rw [inv_a, h2]; ring
    · rw [inv_b, h3]; ring
    · rw [inv_c, h2, Int.cast_neg, ← hk]; ring

theorem mem_Z {M : ℚ} {p : P} (h1 : p.u = 1) (h2 : p.a = 0) (h3 : p.b = 0)
    (h4 : ∃ k : ℤ, M * p.c = k) : p ∈ Z M := ⟨h1, h2, h3, h4⟩

theorem of_mem_Z {M : ℚ} {p : P} (h : p ∈ Z M) :
    p.u = 1 ∧ p.a = 0 ∧ p.b = 0 ∧ ∃ k : ℤ, M * p.c = k := h

theorem central {z : P} (h1 : z.u = 1) (h2 : z.a = 0) (h3 : z.b = 0) (g : P) :
    g * z = z * g := by
  refine P.ext ?_ ?_ ?_ ?_
  · rw [mul_u, mul_u, mul_comm]
  · rw [mul_a, mul_a, h1, h2, Units.val_one]; ring
  · rw [mul_b, mul_b, h1, h3, Units.val_one]; ring
  · rw [mul_c, mul_c, h2, h3]; ring

instance Z_normal (M : ℚ) : (Z M).Normal where
  conj_mem := by
    intro z hz g
    have hz' : z.u = 1 ∧ z.a = 0 ∧ z.b = 0 ∧ ∃ k : ℤ, M * z.c = k := hz
    have h : g * z * g⁻¹ = z := by
      rw [central hz'.1 hz'.2.1 hz'.2.2.1 g, mul_assoc, mul_inv_cancel, mul_one]
    rw [h]
    exact hz

theorem comm_mem_K (p q : P) : ⁅p, q⁆ ∈ K := by
  show (⁅p, q⁆).u = 1
  rw [commutatorElement_def, mul_u, mul_u, mul_u, inv_u, inv_u, mul_comm p.u q.u,
    mul_inv_cancel_right, mul_inv_cancel]

theorem comm_K {p q : P} (hp : p.u = 1) (hq : q.u = 1) :
    (⁅p, q⁆).u = 1 ∧ (⁅p, q⁆).a = 0 ∧ (⁅p, q⁆).b = 0 ∧ (⁅p, q⁆).c = p.a * q.b - q.a * p.b := by
  refine ⟨comm_mem_K p q, ?_, ?_, ?_⟩
  · simp only [commutatorElement_def, mul_u, mul_a, mul_b, mul_c, inv_u, inv_a, inv_b, inv_c,
      hp, hq, inv_one, Units.val_one, mul_one, one_mul]
    ring
  · simp only [commutatorElement_def, mul_u, mul_a, mul_b, mul_c, inv_u, inv_a, inv_b, inv_c,
      hp, hq, inv_one, Units.val_one, mul_one, one_mul]
    ring
  · simp only [commutatorElement_def, mul_u, mul_a, mul_b, mul_c, inv_u, inv_a, inv_b, inv_c,
      hp, hq, inv_one, Units.val_one, mul_one, one_mul]
    ring

/-- Commutators do not see central factors. -/
theorem comm_congr {p q x y : P} (hu : p.u = x.u) (ha : p.a = x.a) (hb : p.b = x.b)
    (gu : q.u = y.u) (ga : q.a = y.a) (gb : q.b = y.b) : ⁅p, q⁆ = ⁅x, y⁆ := by
  refine P.ext ?_ ?_ ?_ ?_
  · simp only [commutatorElement_def, mul_u, inv_u, hu, gu]
  · simp only [commutatorElement_def, mul_u, mul_a, inv_u, inv_a, hu, gu, ha, ga]
  · simp only [commutatorElement_def, mul_u, mul_b, inv_u, inv_b, hu, gu, hb, gb]
  · simp only [commutatorElement_def, mul_u, mul_a, mul_b, mul_c, inv_u, inv_a, inv_b, inv_c,
      hu, gu, ha, ga, hb, gb]
    ring

theorem eq_of_quot {p x : P} (h1 : (p * x⁻¹).u = 1) (h2 : (p * x⁻¹).a = 0)
    (h3 : (p * x⁻¹).b = 0) : p.u = x.u ∧ p.a = x.a ∧ p.b = x.b := by
  have h : p = (p * x⁻¹) * x := (inv_mul_cancel_right p x).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [h, mul_u, h1, one_mul]
  · rw [h, mul_a, h2]; ring
  · rw [h, mul_b, h1, h3, Units.val_one]; ring

def two : ℚˣ := Units.mk0 2 (by norm_num)

def A : P := ⟨1, 1, 1, 0⟩
def T : P := ⟨two, 0, 0, 0⟩

theorem T_pow (d : ℕ) : (T ^ d).u = two ^ d ∧ (T ^ d).a = 0 ∧ (T ^ d).b = 0 := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨rfl, rfl, rfl⟩
  | succ d ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, mul_u, h1, pow_succ]; rfl
    · rw [pow_succ, mul_a, h2]
      show (0 : ℚ) + 0 * _ = 0
      ring
    · rw [pow_succ, mul_b, h3]
      show _ * (0 : ℚ) + 0 = 0
      ring

theorem two_pow_val (d : ℕ) : ((two ^ d : ℚˣ) : ℚ) = 2 ^ d := by
  rw [Units.val_pow_eq_pow_val]; rfl

/-- `v = [T⁻¹, A]` and its conjugates by powers of `T`. -/
theorem v_val : (⁅T⁻¹, A⁆).u = 1 ∧ (⁅T⁻¹, A⁆).a = 1 ∧ (⁅T⁻¹, A⁆).b = -(1 / 2) := by
  have h2 : ((two⁻¹ : ℚˣ) : ℚ) = 1 / 2 := by
    rw [Units.val_inv_eq_inv_val]
    show (2 : ℚ)⁻¹ = 1 / 2
    norm_num
  have h2' : ((two : ℚˣ) : ℚ) = 2 := rfl
  refine ⟨comm_mem_K _ _, ?_, ?_⟩
  · simp only [commutatorElement_def, mul_u, mul_a, inv_u, inv_a, A, T, inv_inv, inv_one,
      Units.val_mul, Units.val_one, h2, h2']
    norm_num
  · simp only [commutatorElement_def, mul_u, mul_b, inv_u, inv_b, A, T, inv_inv, inv_one,
      Units.val_mul, Units.val_one, h2, h2']
    norm_num

theorem conj_val {t v : P} (ha : t.a = 0) (hb : t.b = 0) (hv : v.u = 1) :
    (t⁻¹ * v * t).u = 1 ∧ (t⁻¹ * v * t).a = v.a * (t.u : ℚ) ∧
      (t⁻¹ * v * t).b = ((t.u⁻¹ : ℚˣ) : ℚ) * v.b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_u, mul_u, inv_u, hv, mul_one, inv_mul_cancel]
  · rw [mul_a, mul_a, inv_a, ha]; ring
  · rw [mul_b, mul_b, inv_b, hb, inv_u]; ring

theorem arith0 {n k p : ℚ} (hp : p ≠ 0)
    (h : n * (1 * ((1 / p) * (-(1 / 2))) - 1 * p * (-(1 / 2))) = k) :
    n * (p * p - 1) = k * (p * 2) := by
  have h' : 1 / p * p = 1 := one_div_mul_cancel hp
  rw [← h]
  linear_combination n * h'

theorem arith {N : ℕ} (hN : 0 < N) {k : ℤ}
    (h : (N : ℚ) * (1 * ((1 / 2 ^ N) * (-(1 / 2))) - 1 * 2 ^ N * (-(1 / 2))) = k) : False := by
  have hp : (2 : ℚ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : (N : ℚ) * (2 ^ N * 2 ^ N - 1) = k * (2 ^ N * 2) := arith0 hp h
  have h2 : (N : ℤ) * (2 ^ N * 2 ^ N - 1) = k * (2 ^ N * 2) := by exact_mod_cast h1
  have hd : ((2 : ℤ) ^ N) ∣ (N : ℤ) := by
    refine ⟨(N : ℤ) * 2 ^ N - k * 2, ?_⟩
    linear_combination (-1 : ℤ) * h2
  have hd' : (2 ^ N : ℕ) ∣ N := by exact_mod_cast hd
  exact absurd (Nat.le_of_dvd hN hd') (not_le.mpr Nat.lt_two_pow_self)

theorem common_den {ι : Type*} {S : Set ι} (hS : S.Finite) (f : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ s ∈ S, ∃ k : ℤ, (N : ℚ) * f s = k := by
  refine ⟨∏ s ∈ hS.toFinset, (f s).den, Finset.prod_pos fun s _ => (f s).den_pos, ?_⟩
  intro s hs
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun s => (f s).den) (hS.mem_toFinset.mpr hs)
  have hm' : ∏ s ∈ hS.toFinset, (f s).den = (f s).den * m := hm
  refine ⟨(m : ℤ) * (f s).num, ?_⟩
  have h1 := Rat.mul_den_eq_num (f s)
  have h2 : ((∏ s ∈ hS.toFinset, (f s).den : ℕ) : ℚ) = ((f s).den : ℚ) * (m : ℚ) := by
    rw [hm', Nat.cast_mul]
  rw [h2, Int.cast_mul, ← h1, Int.cast_natCast]
  ring

/-! ### The general argument -/

section
variable {F E : Type*} [Group F] [Group E]

theorem map_second (θ : F →* P) {w : F} (hw : w ∈ ⁅commutator F, commutator F⁆) :
    (θ w).u = 1 ∧ (θ w).a = 0 ∧ (θ w).b = 0 := by
  have h1 : commutator F ≤ K.comap θ := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    show θ ⁅g₁, g₂⁆ ∈ K
    rw [map_commutatorElement]
    exact comm_mem_K _ _
  have h2 : ⁅commutator F, commutator F⁆ ≤ (Z 0).comap θ := by
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    show θ ⁅g₁, g₂⁆ ∈ Z 0
    rw [map_commutatorElement]
    obtain ⟨a1, a2, a3, _⟩ := comm_K (p := θ g₁) (q := θ g₂) (h1 hg₁) (h1 hg₂)
    exact mem_Z a1 a2 a3 ⟨0, by rw [Int.cast_zero, zero_mul]⟩
  have hz : θ w ∈ Z 0 := h2 hw
  obtain ⟨a1, a2, a3, _⟩ := of_mem_Z hz
  exact ⟨a1, a2, a3⟩

theorem key (θ : F →* P) (x y : F) (hx : θ x = A) (hy : θ y = T)
    (ψ : E →* F) (χ : F →* E) (R : Subgroup E)
    (h1 : ∀ e ∈ R, ψ e ∈ ⁅commutator F, commutator F⁆)
    (h2 : ∀ w ∈ ⁅commutator F, commutator F⁆, χ w ∈ R)
    (h3 : ∀ w, ψ (χ w) * w⁻¹ ∈ ⁅commutator F, commutator F⁆)
    (hR : R.IsFinitelyNormallyGenerated) : False := by
  obtain ⟨S, hS, hSR⟩ := hR
  obtain ⟨N, hN, hNS⟩ := common_den hS (fun e => (θ (ψ e)).c)
  have hRZ : R ≤ (Z (N : ℚ)).comap (θ.comp ψ) := by
    rw [← hSR]
    refine Subgroup.normalClosure_le_normal ?_
    intro s hs
    have hsR : s ∈ R := by
      rw [← hSR]
      exact Subgroup.subset_normalClosure hs
    obtain ⟨a1, a2, a3⟩ := map_second θ (h1 s hsR)
    show θ (ψ s) ∈ Z (N : ℚ)
    exact mem_Z a1 a2 a3 (hNS s hs)
  -- `θ ∘ ψ ∘ χ` and `θ` agree on commutators
  have hagree : commutator F ≤ MonoidHom.eqLocus (θ.comp (ψ.comp χ)) θ := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    show θ (ψ (χ ⁅g₁, g₂⁆)) = θ ⁅g₁, g₂⁆
    have e : ∀ w, (θ (ψ (χ w))).u = (θ w).u ∧ (θ (ψ (χ w))).a = (θ w).a ∧
        (θ (ψ (χ w))).b = (θ w).b := by
      intro w
      have := map_second θ (h3 w)
      rw [map_mul, map_inv] at this
      exact eq_of_quot this.1 this.2.1 this.2.2
    rw [map_commutatorElement, map_commutatorElement, map_commutatorElement,
      map_commutatorElement]
    exact comm_congr (e g₁).1 (e g₁).2.1 (e g₁).2.2 (e g₂).1 (e g₂).2.1 (e g₂).2.2
  have hbound : ∀ w ∈ ⁅commutator F, commutator F⁆, ∃ k : ℤ, (N : ℚ) * (θ w).c = k := by
    intro w hw
    have hw' : w ∈ commutator F := Subgroup.commutator_le_left _ _ hw
    have e1 : θ (ψ (χ w)) = θ w := hagree hw'
    have e2 : θ (ψ (χ w)) ∈ Z (N : ℚ) := hRZ (h2 w hw)
    rw [e1] at e2
    exact (of_mem_Z e2).2.2.2
  -- the witness
  have hv : ⁅y⁻¹, x⁆ ∈ commutator F := by
    rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hv' : (y ^ N)⁻¹ * ⁅y⁻¹, x⁆ * y ^ N ∈ commutator F := by
    have := (inferInstance : (commutator F).Normal).conj_mem _ hv ((y ^ N)⁻¹)
    rwa [inv_inv] at this
  obtain ⟨k, hk⟩ := hbound _ (Subgroup.commutator_mem_commutator hv hv')
  have t1 : θ ⁅y⁻¹, x⁆ = ⁅T⁻¹, A⁆ := by rw [map_commutatorElement, map_inv, hx, hy]
  have t2 : θ ((y ^ N)⁻¹ * ⁅y⁻¹, x⁆ * y ^ N) = (T ^ N)⁻¹ * ⁅T⁻¹, A⁆ * T ^ N := by
    rw [map_mul, map_mul, map_inv, map_pow, t1, hy]
  obtain ⟨p1, p2, p3⟩ := T_pow N
  obtain ⟨v1, v2, v3⟩ := v_val
  obtain ⟨c1, c2, c3⟩ := conj_val p2 p3 v1
  rw [map_commutatorElement, t1, t2, (comm_K v1 c1).2.2.2, c2, c3, p1, v2, v3,
    Units.val_inv_eq_inv_val, two_pow_val, inv_eq_one_div] at hk
  exact arith hN hk

end

end OMA.FMet

theorem OMA.solution : type_of% @OMA.S_mo_506511.main := by
  intro n hn hfp
  obtain ⟨m, φ, hφ, hker⟩ := hfp.out
  have hq : Function.Surjective (QuotientGroup.mk'
      ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆) :=
    QuotientGroup.mk'_surjective _
  choose f hf using fun i : Fin m => hq (φ (FreeGroup.of i))
  choose g hg using fun i : Fin n => hφ (QuotientGroup.mk'
      ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆ (FreeGroup.of i))
  have e1 : ∀ e, QuotientGroup.mk'
      ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆ (FreeGroup.lift f e) =
        φ e := by
    intro e
    have : (QuotientGroup.mk'
      ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆).comp
        (FreeGroup.lift f) = φ := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact hf i
    exact DFunLike.congr_fun this e
  have e2 : ∀ w, φ (FreeGroup.lift g w) = QuotientGroup.mk'
      ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆ w := by
    intro w
    have : φ.comp (FreeGroup.lift g) = QuotientGroup.mk'
      ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆ := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact hg i
    exact DFunLike.congr_fun this w
  have hmem : ∀ w, QuotientGroup.mk'
      ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆ w = 1 ↔
        w ∈ ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆ :=
    fun w => QuotientGroup.eq_one_iff w
  have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num)
  refine OMA.FMet.key
    (FreeGroup.lift fun i : Fin n => if i = ⟨0, by omega⟩ then OMA.FMet.A else OMA.FMet.T)
    (FreeGroup.of ⟨0, by omega⟩) (FreeGroup.of ⟨1, by omega⟩) ?_ ?_
    (FreeGroup.lift f) (FreeGroup.lift g) φ.ker ?_ ?_ ?_ hker
  · rw [FreeGroup.lift_apply_of]
    exact if_pos rfl
  · rw [FreeGroup.lift_apply_of]
    exact if_neg hne
  · intro e he
    rw [← hmem, e1]
    exact he
  · intro w hw
    show φ _ = 1
    rw [e2]
    exact (hmem w).2 hw
  · intro w
    rw [← hmem, map_mul, map_inv, e1, e2, mul_inv_cancel]
