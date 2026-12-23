import OMAStatements.S_mo_245089
import Mathlib

namespace OMA.mo_245089_proof

open MeasureTheory OMA.S_mo_245089

noncomputable section R1

def rz_e (m : ℤ) (x : ℝ) : ℂ := Complex.exp ((m : ℂ) * Complex.I * (x : ℂ))

theorem rz_e_mul (m n : ℤ) (x : ℝ) : rz_e m x * rz_e n x = rz_e (m + n) x := by
  unfold rz_e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rz_e_zero (x : ℝ) : rz_e 0 x = 1 := by
  unfold rz_e
  rw [Int.cast_zero, zero_mul, zero_mul, Complex.exp_zero]

theorem rz_e_cont (m : ℤ) : Continuous (rz_e m) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

theorem rz_int_e (s t : ℤ) {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (2 * Real.pi * (s : ℝ))..(2 * Real.pi * (t : ℝ)), rz_e m x = 0 := by
  have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hm) Complex.I_ne_zero
  have h1 : ∀ r : ℤ,
      Complex.exp ((m : ℂ) * Complex.I * ((2 * Real.pi * (r : ℝ) : ℝ) : ℂ)) = 1 := fun r =>
    Complex.exp_eq_one_iff.2 ⟨m * r, by push_cast; ring⟩
  have h := integral_exp_mul_complex (a := 2 * Real.pi * (s : ℝ)) (b := 2 * Real.pi * (t : ℝ)) hc
  rw [h1, h1, sub_self, zero_div] at h
  exact h

def rz_T (R : ℤ) : Submodule ℂ (ℝ → ℂ) := Submodule.span ℂ {f | ∃ m : ℤ, |m| ≤ R ∧ f = rz_e m}

theorem rz_e_mem {R m : ℤ} (h : |m| ≤ R) : rz_e m ∈ rz_T R := Submodule.subset_span ⟨m, h, rfl⟩

theorem rz_T_mul {R R' : ℤ} {f g : ℝ → ℂ} (hf : f ∈ rz_T R) (hg : g ∈ rz_T R') :
    f * g ∈ rz_T (R + R') := by
  refine Submodule.span_induction (p := fun f _ => f * g ∈ rz_T (R + R')) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨m, hm, rfl⟩
    refine Submodule.span_induction (p := fun g _ => rz_e m * g ∈ rz_T (R + R')) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨n, hn, rfl⟩
      have h : rz_e m * rz_e n = rz_e (m + n) := funext fun x => rz_e_mul m n x
      show rz_e m * rz_e n ∈ rz_T (R + R')
      rw [h]
      refine rz_e_mem ?_
      rw [abs_le] at hm hn ⊢
      constructor <;> omega
    · show rz_e m * 0 ∈ rz_T (R + R')
      rw [mul_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      show rz_e m * (a + b) ∈ rz_T (R + R')
      rw [mul_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      show rz_e m * (c • a) ∈ rz_T (R + R')
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c ha
  · show 0 * g ∈ rz_T (R + R')
    rw [zero_mul]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    show (a + b) * g ∈ rz_T (R + R')
    rw [add_mul]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    show (c • a) * g ∈ rz_T (R + R')
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c ha

theorem rz_T_int {R : ℤ} {f : ℝ → ℂ} (hf : f ∈ rz_T R) : Continuous f ∧ ∀ s t N : ℤ, R < |N| →
    ∫ x in (2 * Real.pi * (s : ℝ))..(2 * Real.pi * (t : ℝ)), f x * rz_e N x = 0 := by
  refine Submodule.span_induction (p := fun f _ => Continuous f ∧ ∀ s t N : ℤ, R < |N| →
    ∫ x in (2 * Real.pi * (s : ℝ))..(2 * Real.pi * (t : ℝ)), f x * rz_e N x = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨m, hm, rfl⟩
    refine ⟨rz_e_cont m, fun s t N hN => ?_⟩
    simp only [rz_e_mul]
    refine rz_int_e s t fun h => ?_
    have h2 : N = -m := by omega
    rw [h2, abs_neg] at hN
    omega
  · refine ⟨continuous_const, fun s t N _ => ?_⟩
    simp only [Pi.zero_apply, zero_mul, intervalIntegral.integral_zero]
  · rintro a b _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨ha.add hb, fun s t N hN => ?_⟩
    have h : ∀ x, (a + b) x * rz_e N x = a x * rz_e N x + b x * rz_e N x := fun x =>
      add_mul (a x) (b x) _
    simp only [h]
    exact (intervalIntegral.integral_add (f := fun x => a x * rz_e N x)
      (g := fun x => b x * rz_e N x) ((ha.mul (rz_e_cont N)).intervalIntegrable _ _)
      ((hb.mul (rz_e_cont N)).intervalIntegrable _ _)).trans
      (by rw [ha' s t N hN, hb' s t N hN, add_zero])
  · rintro c a _ ⟨ha, ha'⟩
    refine ⟨continuous_const.mul ha, fun s t N hN => ?_⟩
    have h : ∀ x, (c • a) x * rz_e N x = c * (a x * rz_e N x) := fun x => mul_assoc c (a x) _
    simp only [h]
    rw [intervalIntegral.integral_const_mul, ha' s t N hN, mul_zero]

def rz_c (N : ℤ) (x : ℝ) : ℂ := ((Real.cos ((N : ℝ) * x) : ℝ) : ℂ)

theorem rz_c_eq (N : ℤ) (x : ℝ) : rz_c N x = (rz_e N x + rz_e (-N) x) / 2 := by
  have h1 : (((N : ℝ) * x : ℝ) : ℂ) * Complex.I = (N : ℂ) * Complex.I * (x : ℂ) := by
    push_cast; ring
  have h2 : -(((N : ℝ) * x : ℝ) : ℂ) * Complex.I = ((-N : ℤ) : ℂ) * Complex.I * (x : ℂ) := by
    push_cast; ring
  unfold rz_c rz_e
  rw [Complex.ofReal_cos, Complex.cos, h1, h2]

theorem rz_g_eq (N : ℤ) (x : ℝ) (α β γ : ℂ) : α + β * rz_c N x + γ * rz_c N x ^ 2 =
    (α + γ / 2) + β / 2 * rz_e N x + β / 2 * rz_e (-N) x + γ / 4 * rz_e (N + N) x +
      γ / 4 * rz_e (-N + -N) x := by
  have hp : rz_e N x * rz_e (-N) x = 1 := by rw [rz_e_mul, add_neg_cancel, rz_e_zero]
  rw [rz_c_eq, ← rz_e_mul N N, ← rz_e_mul (-N) (-N)]
  linear_combination (γ / 2) * hp

theorem rz_int5 {G e1 e2 e3 e4 : ℝ → ℂ} (hG : Continuous G) (h1 : Continuous e1)
    (h2 : Continuous e2) (h3 : Continuous e3) (h4 : Continuous e4) {a b : ℝ}
    (z1 : ∫ x in a..b, G x * e1 x = 0) (z2 : ∫ x in a..b, G x * e2 x = 0)
    (z3 : ∫ x in a..b, G x * e3 x = 0) (z4 : ∫ x in a..b, G x * e4 x = 0)
    (c0 c1 c2 c3 c4 : ℂ) :
    ∫ x in a..b, (c0 * G x + c1 * (G x * e1 x) + c2 * (G x * e2 x) + c3 * (G x * e3 x) +
      c4 * (G x * e4 x)) = c0 * ∫ x in a..b, G x := by
  have A : ∀ f g : ℝ → ℂ, Continuous f → Continuous g →
      ∫ x in a..b, (f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x := fun f g hf hg =>
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have i0 : Continuous fun x => c0 * G x := continuous_const.mul hG
  have i1 : Continuous fun x => c1 * (G x * e1 x) := continuous_const.mul (hG.mul h1)
  have i2 : Continuous fun x => c2 * (G x * e2 x) := continuous_const.mul (hG.mul h2)
  have i3 : Continuous fun x => c3 * (G x * e3 x) := continuous_const.mul (hG.mul h3)
  have i4 : Continuous fun x => c4 * (G x * e4 x) := continuous_const.mul (hG.mul h4)
  rw [A (fun x => c0 * G x + c1 * (G x * e1 x) + c2 * (G x * e2 x) + c3 * (G x * e3 x))
      (fun x => c4 * (G x * e4 x)) (((i0.add i1).add i2).add i3) i4,
    A (fun x => c0 * G x + c1 * (G x * e1 x) + c2 * (G x * e2 x)) (fun x => c3 * (G x * e3 x))
      ((i0.add i1).add i2) i3,
    A (fun x => c0 * G x + c1 * (G x * e1 x)) (fun x => c2 * (G x * e2 x)) (i0.add i1) i2,
    A (fun x => c0 * G x) (fun x => c1 * (G x * e1 x)) i0 i1]
  simp only [intervalIntegral.integral_const_mul, z1, z2, z3, z4, mul_zero, add_zero]

def rz_P (al be ga : ℕ → ℂ) (N : ℕ → ℤ) (n : ℕ) (x : ℝ) : ℂ :=
  ∏ i ∈ Finset.range n, (al i + be i * rz_c (N i) x + ga i * rz_c (N i) x ^ 2)

theorem rz_mean (al be ga : ℕ → ℂ) (N : ℕ → ℤ) (hN0 : 1 ≤ N 0) (hN : ∀ i, 4 * N i ≤ N (i + 1))
    (s t : ℤ) (n : ℕ) : rz_P al be ga N n ∈ rz_T (∑ i ∈ Finset.range n, 2 * N i) ∧
    3 * (∑ i ∈ Finset.range n, 2 * N i) ≤ 2 * N n ∧ 1 ≤ N n ∧
    ∫ x in (2 * Real.pi * (s : ℝ))..(2 * Real.pi * (t : ℝ)), rz_P al be ga N n x =
      ((2 * Real.pi * (t : ℝ) - 2 * Real.pi * (s : ℝ) : ℝ) : ℂ) *
        ∏ i ∈ Finset.range n, (al i + ga i / 2) := by
  induction n with
  | zero =>
    have h : rz_P al be ga N 0 = rz_e 0 := funext fun x => by
      rw [rz_e_zero]; exact Finset.prod_range_zero _
    refine ⟨?_, ?_, hN0, ?_⟩
    · rw [h, Finset.sum_range_zero]
      exact rz_e_mem (by rw [abs_zero])
    · rw [Finset.sum_range_zero]; omega
    · simp only [h, rz_e_zero]
      rw [intervalIntegral.integral_const, Finset.prod_range_zero, mul_one, Complex.real_smul,
        mul_one]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have h5 := hN n
    have hc := (rz_T_int h1).1
    have hz := (rz_T_int h1).2 s t
    have hab : |N n| = N n := abs_of_nonneg (by omega)
    have hab2 : |N n + N n| = N n + N n := abs_of_nonneg (by omega)
    have hab3 : |-N n + -N n| = N n + N n := by
      rw [← neg_add, abs_neg, hab2]
    have hs : ∀ x, rz_P al be ga N (n + 1) x = (al n + ga n / 2) * rz_P al be ga N n x +
        be n / 2 * (rz_P al be ga N n x * rz_e (N n) x) +
        be n / 2 * (rz_P al be ga N n x * rz_e (-N n) x) +
        ga n / 4 * (rz_P al be ga N n x * rz_e (N n + N n) x) +
        ga n / 4 * (rz_P al be ga N n x * rz_e (-N n + -N n) x) := fun x => by
      have e : rz_P al be ga N (n + 1) x = rz_P al be ga N n x *
        (al n + be n * rz_c (N n) x + ga n * rz_c (N n) x ^ 2) := Finset.prod_range_succ _ _
      rw [e, rz_g_eq]
      ring
    refine ⟨?_, ?_, by omega, ?_⟩
    · have hF : (al n + ga n / 2) • rz_e 0 + (be n / 2) • rz_e (N n) + (be n / 2) • rz_e (-N n) +
          (ga n / 4) • rz_e (N n + N n) + (ga n / 4) • rz_e (-N n + -N n) ∈ rz_T (2 * N n) := by
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          ?_ ?_) ?_) ?_) ?_ <;> refine Submodule.smul_mem _ _ (rz_e_mem ?_)
        · rw [abs_zero]; omega
        · omega
        · rw [abs_neg]; omega
        · omega
        · omega
      have hm := rz_T_mul h1 hF
      rw [Finset.sum_range_succ]
      have e : rz_P al be ga N (n + 1) = rz_P al be ga N n * ((al n + ga n / 2) • rz_e 0 +
          (be n / 2) • rz_e (N n) + (be n / 2) • rz_e (-N n) + (ga n / 4) • rz_e (N n + N n) +
          (ga n / 4) • rz_e (-N n + -N n)) := funext fun x => by
        rw [hs x]
        simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rz_e_zero]
        ring
      rw [e]
      exact hm
    · rw [Finset.sum_range_succ]; omega
    · simp only [hs]
      rw [rz_int5 hc (rz_e_cont _) (rz_e_cont _) (rz_e_cont _) (rz_e_cont _)
        (hz (N n) (by omega)) (hz (-N n) (by rw [abs_neg]; omega)) (hz (N n + N n) (by omega))
        (hz (-N n + -N n) (by omega)), h4, Finset.prod_range_succ]
      ring

def rz (N : ℕ → ℤ) (l : ℕ) (x : ℝ) : ℝ := ∏ i ∈ Finset.range l, (1 + Real.cos ((N i : ℝ) * x))

theorem rz_succ (N : ℕ → ℤ) (l : ℕ) (x : ℝ) :
    rz N (l + 1) x = rz N l x * (1 + Real.cos ((N l : ℝ) * x)) := Finset.prod_range_succ _ _

theorem rz_zero (N : ℕ → ℤ) (x : ℝ) : rz N 0 x = 1 := Finset.prod_range_zero _

theorem rz_nonneg (N : ℕ → ℤ) (l : ℕ) (x : ℝ) : 0 ≤ rz N l x :=
  Finset.prod_nonneg fun i _ => by linarith [Real.neg_one_le_cos ((N i : ℝ) * x)]

theorem rz_cont (N : ℕ → ℤ) (l : ℕ) : Continuous (rz N l) :=
  continuous_finset_prod _ fun _ _ =>
    continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))

def rz_U (z : ℂ) (N : ℕ → ℤ) (n : ℕ) (x : ℝ) : ℂ := ∏ i ∈ Finset.range n, (1 + z * rz_c (N i) x)

theorem rz_U_cont (z : ℂ) (N : ℕ → ℤ) (n : ℕ) : Continuous (rz_U z N n) :=
  continuous_finset_prod _ fun _ _ => continuous_const.add (continuous_const.mul
    (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))))

theorem rz_U_eq (z : ℂ) (N : ℕ → ℤ) (l : ℕ) (x : ℝ) (n : ℕ) (h : l ≤ n) :
    rz_U z N n x * ((rz N l x : ℝ) : ℂ) = rz_P (fun _ => 1) (fun i => if i < l then 1 + z else z)
      (fun i => if i < l then z else 0) N n x := by
  induction n, h using Nat.le_induction with
  | base =>
    unfold rz_U rz rz_P
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    beta_reduce
    rw [if_pos hi', if_pos hi', Complex.ofReal_add, Complex.ofReal_one]
    show (1 + z * rz_c (N i) x) * (1 + rz_c (N i) x) = _
    ring
  | succ n hn ih =>
    have e1 : rz_U z N (n + 1) x = rz_U z N n x * (1 + z * rz_c (N n) x) :=
      Finset.prod_range_succ _ _
    have e2 : ∀ al be ga : ℕ → ℂ, rz_P al be ga N (n + 1) x = rz_P al be ga N n x *
        (al n + be n * rz_c (N n) x + ga n * rz_c (N n) x ^ 2) := fun _ _ _ =>
      Finset.prod_range_succ _ _
    rw [e1, e2, ← ih, if_neg (not_lt.2 hn), if_neg (not_lt.2 hn)]
    ring

theorem rz_mean1 (N : ℕ → ℤ) (hN0 : 1 ≤ N 0) (hN : ∀ i, 4 * N i ≤ N (i + 1)) (z : ℂ) {l n : ℕ}
    (h : l ≤ n) : ∫ x in (0 : ℝ)..(2 * Real.pi), rz_U z N n x * ((rz N l x : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * (1 + z / 2) ^ l := by
  have h1 := (rz_mean (fun _ => 1) (fun i => if i < l then 1 + z else z)
    (fun i => if i < l then z else 0) N hN0 hN 0 1 n).2.2.2
  simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, sub_zero] at h1
  simp only [rz_U_eq z N l _ n h]
  rw [h1]
  congr 1
  have h2 : ∀ i, ((1 : ℂ) + (if i < l then z else 0) / 2) = if i < l then 1 + z / 2 else 1 :=
    fun i => by split_ifs <;> simp
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have h3 : (Finset.range n).filter (fun i => i < l) = Finset.range l := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h3, Finset.card_range]

theorem rz_mean0 (N : ℕ → ℤ) (hN0 : 1 ≤ N 0) (hN : ∀ i, 4 * N i ≤ N (i + 1)) (n : ℕ) :
    ∫ x in (-(4 * Real.pi))..(4 * Real.pi), rz N n x = 8 * Real.pi := by
  have h1 := (rz_mean (fun _ => 1) (fun _ => 1) (fun _ => 0) N hN0 hN (-2) 2 n).2.2.2
  have h2 : ∀ x, rz_P (fun _ => 1) (fun _ => 1) (fun _ => 0) N n x = ((rz N n x : ℝ) : ℂ) :=
    fun x => by
      unfold rz_P rz rz_c
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast
      ring
  have h3 : 2 * Real.pi * (((-2 : ℤ) : ℤ) : ℝ) = -(4 * Real.pi) := by push_cast; ring
  have h4 : 2 * Real.pi * (((2 : ℤ) : ℤ) : ℝ) = 4 * Real.pi := by push_cast; ring
  simp only [h2, zero_div, add_zero, Finset.prod_const_one, mul_one] at h1
  rw [h3, h4, intervalIntegral.integral_ofReal] at h1
  rw [Complex.ofReal_inj.1 h1]
  ring

/-! ### one-variable factors with two derivatives -/

structure RzJ (u u1 u2 : ℝ → ℝ) (K L : ℝ) : Prop where
  d1 : ∀ x, HasDerivAt u (u1 x) x
  d2 : ∀ x, HasDerivAt u1 (u2 x) x
  c2 : Continuous u2
  b0 : ∀ x, |u x| ≤ K
  b1 : ∀ x, |u1 x| ≤ K * L
  b2 : ∀ x, |u2 x| ≤ K * L ^ 2
  z : ∀ x, 4 * Real.pi ≤ |x| → u x = 0 ∧ u1 x = 0 ∧ u2 x = 0

theorem rz_abs_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem rz_abs_add {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B := by
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem rz_abs_sub {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B := by
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem rz_abs_cos (x : ℝ) : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x

theorem rz_abs_sin (x : ℝ) : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x

theorem rz_dcos (N x : ℝ) : HasDerivAt (fun y => Real.cos (N * y)) (-(N * Real.sin (N * x))) x :=
  (((hasDerivAt_id' x).const_mul N).congr_deriv (mul_one N)).cos.congr_deriv (by ring)

theorem rz_dsin (N x : ℝ) : HasDerivAt (fun y => Real.sin (N * y)) (N * Real.cos (N * x)) x :=
  (((hasDerivAt_id' x).const_mul N).congr_deriv (mul_one N)).sin.congr_deriv (by ring)

theorem RzJ.mono {u u1 u2 : ℝ → ℝ} {K L K' L' : ℝ} (h : RzJ u u1 u2 K L) (hK : K ≤ K')
    (h0 : 0 ≤ K) (hL : L ≤ L') (h1 : 0 ≤ L) : RzJ u u1 u2 K' L' where
  d1 := h.d1
  d2 := h.d2
  c2 := h.c2
  b0 x := (h.b0 x).trans hK
  b1 x := (h.b1 x).trans (mul_le_mul hK hL h1 (h0.trans hK))
  b2 x := (h.b2 x).trans (mul_le_mul hK (pow_le_pow_left₀ h1 hL 2) (sq_nonneg L) (h0.trans hK))
  z := h.z

theorem RzJ.c1 {u u1 u2 : ℝ → ℝ} {K L : ℝ} (h : RzJ u u1 u2 K L) : Continuous u1 :=
  continuous_iff_continuousAt.2 fun x => (h.d2 x).continuousAt

theorem RzJ.c0 {u u1 u2 : ℝ → ℝ} {K L : ℝ} (h : RzJ u u1 u2 K L) : Continuous u :=
  continuous_iff_continuousAt.2 fun x => (h.d1 x).continuousAt

theorem rz_ccos (N : ℝ) : Continuous fun x : ℝ => Real.cos (N * x) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

theorem rz_csin (N : ℝ) : Continuous fun x : ℝ => Real.sin (N * x) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

theorem RzJ.mul_cos {u u1 u2 : ℝ → ℝ} {K L N : ℝ} (h : RzJ u u1 u2 K L) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hN : L ≤ N) : ∃ v1 v2 : ℝ → ℝ, RzJ (fun x => u x * (1 + Real.cos (N * x))) v1 v2 (5 * K) N := by
  have hN0 : 0 ≤ N := hL.trans hN
  have e1 : K * L ≤ K * N := mul_le_mul_of_nonneg_left hN hK
  have e2 : 0 ≤ K * N := mul_nonneg hK hN0
  have e3 : K * L ^ 2 ≤ K * N ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hN 2) hK
  have e4 : K * L * N ≤ K * N ^ 2 := by
    calc K * L * N ≤ K * N * N := mul_le_mul_of_nonneg_right e1 hN0
      _ = K * N ^ 2 := by ring
  have e5 : 0 ≤ K * N ^ 2 := mul_nonneg hK (sq_nonneg N)
  have hc : ∀ x, |1 + Real.cos (N * x)| ≤ 1 + 1 := fun x =>
    rz_abs_add (by rw [abs_one]) (rz_abs_cos _)
  have hNa : |N| ≤ N := (abs_of_nonneg hN0).le
  have hs : ∀ x, |N * Real.sin (N * x)| ≤ N * 1 := fun x => rz_abs_mul hNa (rz_abs_sin _)
  have hN2 : |N ^ 2| ≤ N ^ 2 := (abs_of_nonneg (sq_nonneg N)).le
  have hs2 : ∀ x, |N ^ 2 * Real.cos (N * x)| ≤ N ^ 2 * 1 := fun x =>
    rz_abs_mul hN2 (rz_abs_cos _)
  have h2a : |(2 : ℝ)| ≤ 2 := (abs_of_nonneg zero_le_two).le
  refine ⟨fun x => u1 x * (1 + Real.cos (N * x)) - u x * (N * Real.sin (N * x)),
    fun x => u2 x * (1 + Real.cos (N * x)) - 2 * (u1 x * (N * Real.sin (N * x))) -
      u x * (N ^ 2 * Real.cos (N * x)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ((h.d1 x).mul ((rz_dcos N x).const_add 1)).congr_deriv
      (show u1 x * (1 + Real.cos (N * x)) + u x * (-(N * Real.sin (N * x))) = _ by ring)
  · intro x
    exact (((h.d2 x).mul ((rz_dcos N x).const_add 1)).sub
      ((h.d1 x).mul ((rz_dsin N x).const_mul N))).congr_deriv
      (show u2 x * (1 + Real.cos (N * x)) + u1 x * (-(N * Real.sin (N * x))) -
        (u1 x * (N * Real.sin (N * x)) + u x * (N * (N * Real.cos (N * x)))) = _ by ring)
  · exact ((h.c2.mul (continuous_const.add (rz_ccos N))).sub (continuous_const.mul
      (h.c1.mul (continuous_const.mul (rz_csin N))))).sub
      (h.c0.mul (continuous_const.mul (rz_ccos N)))
  · intro x
    refine (rz_abs_mul (h.b0 x) (hc x)).trans ?_
    linarith
  · intro x
    refine (rz_abs_sub (rz_abs_mul (h.b1 x) (hc x)) (rz_abs_mul (h.b0 x) (hs x))).trans ?_
    linarith
  · intro x
    refine (rz_abs_sub (rz_abs_sub (rz_abs_mul (h.b2 x) (hc x))
      (rz_abs_mul h2a (rz_abs_mul (h.b1 x) (hs x)))) (rz_abs_mul (h.b0 x) (hs2 x))).trans ?_
    linarith
  · intro x hx
    obtain ⟨z0, z1, z2⟩ := h.z x hx
    simp only [z0, z1, z2, zero_mul, mul_zero, sub_zero, and_self]

theorem RzJ.step {u u1 u2 : ℝ → ℝ} {K L N δ : ℝ} (h : RzJ u u1 u2 K L) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hN : 0 < N) (hδ : L * N⁻¹ ≤ δ) (hδ1 : δ ≤ 1) : ∃ a a1 a2 : ℝ → ℝ,
    (∀ x, HasDerivAt a (a1 x) x) ∧ (∀ x, HasDerivAt a1 (a2 x) x) ∧ Continuous a2 ∧
    (∀ x, 4 * Real.pi ≤ |x| → a x = 0 ∧ a1 x = 0 ∧ a2 x = 0) ∧
    (∀ x, |a2 x - u x * Real.cos (N * x)| ≤ 3 * K * δ) ∧ (∀ x, |a x| * L ^ 2 ≤ K * δ) ∧
    ∀ x, |a1 x| * L ≤ 2 * K * δ := by
  obtain ⟨i, hi⟩ : ∃ i, i = N⁻¹ := ⟨_, rfl⟩
  rw [← hi] at hδ
  have hi0 : 0 ≤ i := hi ▸ (inv_pos.2 hN).le
  have hNi : N * i = 1 := by rw [hi]; exact mul_inv_cancel₀ hN.ne'
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hr0 : 0 ≤ L * i := mul_nonneg hL0 hi0
  have hδ0 : 0 ≤ δ := hr0.trans hδ
  have hr2 : (L * i) ^ 2 ≤ δ := by
    calc (L * i) ^ 2 = (L * i) * (L * i) := sq _
      _ ≤ δ * 1 := mul_le_mul hδ (hδ.trans hδ1) hr0 hδ0
      _ = δ := mul_one δ
  have k1 : K * (L * i) ≤ K * δ := mul_le_mul_of_nonneg_left hδ hK
  have k2 : K * (L * i) ^ 2 ≤ K * δ := mul_le_mul_of_nonneg_left hr2 hK
  have hia : |i| ≤ i := (abs_of_nonneg hi0).le
  have hi2 : |i ^ 2| ≤ i ^ 2 := (abs_of_nonneg (sq_nonneg i)).le
  have h2a : |(2 : ℝ)| ≤ 2 := (abs_of_nonneg zero_le_two).le
  refine ⟨fun x => -(u x * Real.cos (N * x)) * i ^ 2,
    fun x => u x * Real.sin (N * x) * i - u1 x * Real.cos (N * x) * i ^ 2,
    fun x => u x * Real.cos (N * x) + (2 * (u1 x * Real.sin (N * x) * i) -
      u2 x * Real.cos (N * x) * i ^ 2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (((h.d1 x).mul (rz_dcos N x)).neg.mul_const (i ^ 2)).congr_deriv
      (show -(u1 x * Real.cos (N * x) + u x * (-(N * Real.sin (N * x)))) * i ^ 2 = _ by
        linear_combination (u x * Real.sin (N * x) * i) * hNi)
  · intro x
    exact ((((h.d1 x).mul (rz_dsin N x)).mul_const i).sub
      (((h.d2 x).mul (rz_dcos N x)).mul_const (i ^ 2))).congr_deriv
      (show (u1 x * Real.sin (N * x) + u x * (N * Real.cos (N * x))) * i -
        (u2 x * Real.cos (N * x) + u1 x * (-(N * Real.sin (N * x)))) * i ^ 2 = _ by
        linear_combination (u x * Real.cos (N * x) + u1 x * Real.sin (N * x) * i) * hNi)
  · exact (h.c0.mul (rz_ccos N)).add ((continuous_const.mul ((h.c1.mul (rz_csin N)).mul
      continuous_const)).sub ((h.c2.mul (rz_ccos N)).mul continuous_const))
  · intro x hx
    obtain ⟨z0, z1, z2⟩ := h.z x hx
    simp only [z0, z1, z2, zero_mul, mul_zero, sub_zero, add_zero, neg_zero, and_self]
  · intro x
    show |u x * Real.cos (N * x) + (2 * (u1 x * Real.sin (N * x) * i) -
      u2 x * Real.cos (N * x) * i ^ 2) - u x * Real.cos (N * x)| ≤ _
    rw [add_sub_cancel_left]
    refine (rz_abs_sub (rz_abs_mul h2a (rz_abs_mul (rz_abs_mul (h.b1 x) (rz_abs_sin _)) hia))
      (rz_abs_mul (rz_abs_mul (h.b2 x) (rz_abs_cos _)) hi2)).trans ?_
    calc 2 * (K * L * 1 * i) + K * L ^ 2 * 1 * i ^ 2 = 2 * (K * (L * i)) + K * (L * i) ^ 2 := by
          ring
      _ ≤ 3 * K * δ := by linarith
  · intro x
    have e : |-(u x * Real.cos (N * x)) * i ^ 2| ≤ K * 1 * i ^ 2 :=
      rz_abs_mul (by rw [abs_neg]; exact rz_abs_mul (h.b0 x) (rz_abs_cos _)) hi2
    calc |-(u x * Real.cos (N * x)) * i ^ 2| * L ^ 2 ≤ K * 1 * i ^ 2 * L ^ 2 :=
          mul_le_mul_of_nonneg_right e (sq_nonneg L)
      _ = K * (L * i) ^ 2 := by ring
      _ ≤ K * δ := k2
  · intro x
    have e : |u x * Real.sin (N * x) * i - u1 x * Real.cos (N * x) * i ^ 2| ≤
        K * 1 * i + K * L * 1 * i ^ 2 :=
      rz_abs_sub (rz_abs_mul (rz_abs_mul (h.b0 x) (rz_abs_sin _)) hia)
        (rz_abs_mul (rz_abs_mul (h.b1 x) (rz_abs_cos _)) hi2)
    calc |u x * Real.sin (N * x) * i - u1 x * Real.cos (N * x) * i ^ 2| * L ≤
          (K * 1 * i + K * L * 1 * i ^ 2) * L := mul_le_mul_of_nonneg_right e hL0
      _ = K * (L * i) + K * (L * i) ^ 2 := by ring
      _ ≤ 2 * K * δ := by linarith

theorem rz_chi : ∃ (χ χ1 χ2 : ℝ → ℝ) (K : ℝ), 1 ≤ K ∧ RzJ χ χ1 χ2 K 1 ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x, 0 ≤ x → x ≤ 2 * Real.pi → χ x = 1 := by
  have hp := Real.pi_pos
  let f : ContDiffBump (Real.pi : ℝ) := ⟨Real.pi, 2 * Real.pi, hp, by linarith⟩
  have hf : ContDiff ℝ 2 (f : ℝ → ℝ) := f.contDiff
  have hs : HasCompactSupport (f : ℝ → ℝ) := f.hasCompactSupport
  have hd1 : ContDiff ℝ 1 (deriv (f : ℝ → ℝ)) :=
    (contDiff_succ_iff_deriv (n := 1).1 (by exact_mod_cast hf)).2.2
  have hd2 : Continuous (deriv (deriv (f : ℝ → ℝ))) := hd1.continuous_deriv le_rfl
  obtain ⟨C0, h0⟩ := hf.continuous.bounded_above_of_compact_support hs
  obtain ⟨C1, h1⟩ := hd1.continuous.bounded_above_of_compact_support hs.deriv
  obtain ⟨C2, h2⟩ := hd2.bounded_above_of_compact_support hs.deriv.deriv
  have hz : ∀ x, 4 * Real.pi ≤ |x| → x ∉ tsupport (f : ℝ → ℝ) := fun x hx hm => by
    rw [f.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hm
    have hm' : |x - Real.pi| ≤ 2 * Real.pi := hm
    rw [abs_le] at hm'
    rcases le_abs.1 hx with h | h <;> linarith [hm'.1, hm'.2]
  refine ⟨f, deriv f, deriv (deriv f), max 1 (max C0 (max C1 C2)), le_max_left _ _,
    ⟨fun x => ((hf.differentiable (by norm_num)) x).hasDerivAt,
      fun x => ((hd1.differentiable (by norm_num)) x).hasDerivAt, hd2, fun x => ?_, fun x => ?_,
      fun x => ?_, fun x hx => ?_⟩, fun x => ⟨f.nonneg, f.le_one⟩, fun x hx0 hx1 => ?_⟩
  · exact (h0 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [mul_one]
    exact (h1 x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · rw [one_pow, mul_one]
    exact (h2 x).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have hx' := hz x hx
    have t1 : tsupport (deriv (f : ℝ → ℝ)) ⊆ tsupport (f : ℝ → ℝ) := tsupport_deriv_subset
    have t2 : tsupport (deriv (deriv (f : ℝ → ℝ))) ⊆ tsupport (deriv (f : ℝ → ℝ)) :=
      tsupport_deriv_subset
    exact ⟨image_eq_zero_of_notMem_tsupport hx',
      image_eq_zero_of_notMem_tsupport fun h => hx' (t1 h),
      image_eq_zero_of_notMem_tsupport fun h => hx' (t1 (t2 h))⟩
  · refine f.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |x - Real.pi| ≤ Real.pi
    rw [abs_le]
    constructor <;> linarith

theorem rz_JA {χ χ1 χ2 : ℝ → ℝ} {K0 : ℝ} (h : RzJ χ χ1 χ2 K0 1) (hK : 1 ≤ K0) (N : ℕ → ℤ)
    (Λ : ℕ → ℝ) (h0 : 1 ≤ Λ 0) (h1 : ∀ i, Λ i ≤ (N i : ℝ)) (h2 : ∀ i, (N i : ℝ) ≤ Λ (i + 1))
    (l : ℕ) : 1 ≤ Λ l ∧ ∃ u1 u2 : ℝ → ℝ, RzJ (fun x => χ x * rz N l x) u1 u2 (5 ^ l * K0) (Λ l) := by
  have hK0 : (0 : ℝ) ≤ K0 := zero_le_one.trans hK
  induction l with
  | zero =>
    refine ⟨h0, χ1, χ2, ?_⟩
    have e : (fun x => χ x * rz N 0 x) = χ := funext fun x => by rw [rz_zero, mul_one]
    rw [e, pow_zero, one_mul]
    exact h.mono le_rfl hK0 h0 zero_le_one
  | succ l ih =>
    obtain ⟨hl, u1, u2, hu⟩ := ih
    have hk : (0 : ℝ) ≤ 5 ^ l * K0 := mul_nonneg (pow_nonneg (by norm_num) l) hK0
    have hN1 : (0 : ℝ) ≤ (N l : ℝ) := (zero_le_one.trans hl).trans (h1 l)
    obtain ⟨v1, v2, hv⟩ := hu.mul_cos hk (zero_le_one.trans hl) (h1 l)
    refine ⟨(hl.trans (h1 l)).trans (h2 l), v1, v2, ?_⟩
    have e : (fun x => χ x * rz N (l + 1) x) =
        fun x => χ x * rz N l x * (1 + Real.cos ((N l : ℝ) * x)) := funext fun x => by
      rw [rz_succ, mul_assoc]
    have e5 : (5 : ℝ) ^ (l + 1) * K0 = 5 * (5 ^ l * K0) := by ring
    rw [e, e5]
    exact hv.mono le_rfl (mul_nonneg (by norm_num) hk) (h2 l) hN1

end R1

noncomputable section R2

def rz_D (a a1 a2 : ℝ → ℝ) : Prop := (∀ x, HasDerivAt a (a1 x) x) ∧
  (∀ x, HasDerivAt a1 (a2 x) x) ∧ Continuous a2 ∧
  ∀ x, 4 * Real.pi ≤ |x| → a x = 0 ∧ a1 x = 0 ∧ a2 x = 0

theorem RzJ.toD {u u1 u2 : ℝ → ℝ} {K L : ℝ} (h : RzJ u u1 u2 K L) : rz_D u u1 u2 :=
  ⟨h.d1, h.d2, h.c2, h.z⟩

theorem rz_step2 {u u1 u2 v v1 v2 : ℝ → ℝ} {K L N δ : ℝ} (h : RzJ u u1 u2 K L)
    (h' : RzJ v v1 v2 K L) (hK : 0 ≤ K) (hL : 1 ≤ L) (hN : 0 < N) (hδ : L * N⁻¹ ≤ δ)
    (hδ1 : δ ≤ 1) : ∃ a a1 a2 : ℝ → ℝ, rz_D a a1 a2 ∧
    ∀ x y, |a2 x * v y - u x * Real.cos (N * x) * v y| ≤ 3 * K ^ 2 * δ ∧
      |a x * v2 y| ≤ K ^ 2 * δ ∧ |a1 x * v1 y| ≤ 2 * K ^ 2 * δ := by
  obtain ⟨a, a1, a2, d1, d2, c2, hz, e1, e2, e3⟩ := h.step hK hL hN hδ hδ1
  refine ⟨a, a1, a2, ⟨d1, d2, c2, hz⟩, fun x y => ⟨?_, ?_, ?_⟩⟩
  · rw [← sub_mul]
    refine (rz_abs_mul (e1 x) (h'.b0 y)).trans (le_of_eq ?_)
    ring
  · refine (rz_abs_mul le_rfl (h'.b2 y)).trans ?_
    calc |a x| * (K * L ^ 2) = K * (|a x| * L ^ 2) := by ring
      _ ≤ K * (K * δ) := mul_le_mul_of_nonneg_left (e2 x) hK
      _ = K ^ 2 * δ := by ring
  · refine (rz_abs_mul le_rfl (h'.b1 y)).trans ?_
    calc |a1 x| * (K * L) = K * (|a1 x| * L) := by ring
      _ ≤ K * (2 * K * δ) := mul_le_mul_of_nonneg_left (e3 x) hK
      _ = 2 * K ^ 2 * δ := by ring

theorem rz_combine {p q r A B : ℝ} (h1 : |p - r| ≤ A) (h2 : |q| ≤ B) :
    |p + q - r| ≤ A + B ∧ |p - q - r| ≤ A + B := by
  rw [abs_le] at h1 h2
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem rz_layer {χ χ1 χ2 : ℝ → ℝ} {K0 : ℝ} (h : RzJ χ χ1 χ2 K0 1) (hK : 1 ≤ K0) (b : ℤ)
    (hb : 2 ≤ b) (l : ℕ) : ∃ a a1 a2 v v1 v2 a' a1' a2' v' v1' v2' : ℝ → ℝ,
    (rz_D a a1 a2 ∧ rz_D v v1 v2 ∧ rz_D a' a1' a2' ∧ rz_D v' v1' v2') ∧ ∀ x y,
    (|a2 x * v y + a x * v2 y - χ x * χ y * ((rz (fun i => b ^ (2 * i + 1)) (l + 1) x -
        rz (fun i => b ^ (2 * i + 1)) l x) * rz (fun i => b ^ (2 * i + 2)) l y)| ≤
          4 * (5 ^ (l + 1) * K0) ^ 2 * (b : ℝ)⁻¹ ∧
      |a2 x * v y - a x * v2 y - χ x * χ y * ((rz (fun i => b ^ (2 * i + 1)) (l + 1) x -
        rz (fun i => b ^ (2 * i + 1)) l x) * rz (fun i => b ^ (2 * i + 2)) l y)| ≤
          4 * (5 ^ (l + 1) * K0) ^ 2 * (b : ℝ)⁻¹ ∧
      |a1 x * v1 y| ≤ 2 * (5 ^ (l + 1) * K0) ^ 2 * (b : ℝ)⁻¹) ∧
    |a2' x * v' y + a' x * v2' y - χ x * χ y * (rz (fun i => b ^ (2 * i + 1)) (l + 1) x *
        (rz (fun i => b ^ (2 * i + 2)) (l + 1) y - rz (fun i => b ^ (2 * i + 2)) l y))| ≤
          4 * (5 ^ (l + 1) * K0) ^ 2 * (b : ℝ)⁻¹ ∧
      |a2' x * v' y - a' x * v2' y - -(χ x * χ y * (rz (fun i => b ^ (2 * i + 1)) (l + 1) x *
        (rz (fun i => b ^ (2 * i + 2)) (l + 1) y - rz (fun i => b ^ (2 * i + 2)) l y)))| ≤
          4 * (5 ^ (l + 1) * K0) ^ 2 * (b : ℝ)⁻¹ ∧
      |a1' x * v1' y| ≤ 2 * (5 ^ (l + 1) * K0) ^ 2 * (b : ℝ)⁻¹ := by
  have hbr : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := one_le_two.trans hbr
  have hb0 : (0 : ℝ) < (b : ℝ) := zero_lt_two.trans_le hbr
  have hK0 : (0 : ℝ) ≤ K0 := zero_le_one.trans hK
  have pm : ∀ {i j : ℕ}, i ≤ j → (b : ℝ) ^ i ≤ (b : ℝ) ^ j := fun hij =>
    pow_le_pow_right₀ hb1 hij
  have cM : ∀ i : ℕ, ((b ^ (2 * i + 1) : ℤ) : ℝ) = (b : ℝ) ^ (2 * i + 1) := fun i =>
    Int.cast_pow b _
  have cM' : ∀ i : ℕ, ((b ^ (2 * i + 2) : ℤ) : ℝ) = (b : ℝ) ^ (2 * i + 2) := fun i =>
    Int.cast_pow b _
  obtain ⟨hl1, u1, u2, hu⟩ := rz_JA h hK (fun i => b ^ (2 * i + 1)) (fun i => (b : ℝ) ^ (2 * i))
    (by simp) (fun i => by
      show (b : ℝ) ^ (2 * i) ≤ ((b ^ (2 * i + 1) : ℤ) : ℝ)
      rw [cM]; exact pm (by omega)) (fun i => by
      show ((b ^ (2 * i + 1) : ℤ) : ℝ) ≤ (b : ℝ) ^ (2 * (i + 1))
      rw [cM]; exact pm (by omega)) l
  obtain ⟨-, v1, v2, hv⟩ := rz_JA h hK (fun i => b ^ (2 * i + 2)) (fun i => (b : ℝ) ^ (2 * i))
    (by simp) (fun i => by
      show (b : ℝ) ^ (2 * i) ≤ ((b ^ (2 * i + 2) : ℤ) : ℝ)
      rw [cM']; exact pm (by omega)) (fun i => by
      show ((b ^ (2 * i + 2) : ℤ) : ℝ) ≤ (b : ℝ) ^ (2 * (i + 1))
      rw [cM']; exact pm (by omega)) l
  have hk : (0 : ℝ) ≤ 5 ^ l * K0 := mul_nonneg (pow_nonneg (by norm_num) l) hK0
  have e5 : (5 : ℝ) ^ (l + 1) * K0 = 5 * (5 ^ l * K0) := by ring
  have hk5 : (0 : ℝ) ≤ 5 ^ (l + 1) * K0 := by rw [e5]; exact mul_nonneg (by norm_num) hk
  have hkk : (5 : ℝ) ^ l * K0 ≤ 5 ^ (l + 1) * K0 := by rw [e5]; linarith
  have hl1' : (1 : ℝ) ≤ (b : ℝ) ^ (2 * l) := hl1
  have hl0 : (0 : ℝ) ≤ (b : ℝ) ^ (2 * l) := zero_le_one.trans hl1'
  have hp : ∀ j : ℕ, (0 : ℝ) < (b : ℝ) ^ j := fun j => pow_pos hb0 j
  have hr : ∀ j : ℕ, (b : ℝ) ^ j * ((b : ℝ) ^ (j + 1))⁻¹ ≤ (b : ℝ)⁻¹ := fun j => by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hp j).ne', one_mul]
  have hδ1 : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hu5 := hu.mono hkk hk le_rfl hl0
  have hv5 := hv.mono hkk hk le_rfl hl0
  obtain ⟨a, a1, a2, hD, hE⟩ := rz_step2 hu5 hv5 hk5 hl1' (hp (2 * l + 1)) (hr (2 * l)) hδ1
  obtain ⟨w1, w2, hw⟩ := hu.mul_cos (N := (b : ℝ) ^ (2 * l + 1)) hk hl0 (pm (Nat.le_succ (2 * l)))
  rw [← e5] at hw
  have hv5' := hv.mono (L' := (b : ℝ) ^ (2 * l + 1)) hkk hk (pm (Nat.le_succ (2 * l))) hl0
  obtain ⟨c, c1, c2, hD', hE'⟩ := rz_step2 hv5' hw hk5 (hl1'.trans (pm (Nat.le_succ (2 * l))))
    (hp (2 * l + 1 + 1)) (hr (2 * l + 1)) hδ1
  refine ⟨a, a1, a2, _, v1, v2, _, w1, w2, c, c1, c2, ⟨hD, hv.toD, hw.toD, hD'⟩, fun x y => ?_⟩
  have sM : rz (fun i => b ^ (2 * i + 1)) (l + 1) x = rz (fun i => b ^ (2 * i + 1)) l x *
      (1 + Real.cos ((b : ℝ) ^ (2 * l + 1) * x)) := by
    rw [rz_succ]
    show _ * (1 + Real.cos (((b ^ (2 * l + 1) : ℤ) : ℝ) * x)) = _
    rw [cM]
  have sM' : rz (fun i => b ^ (2 * i + 2)) (l + 1) y = rz (fun i => b ^ (2 * i + 2)) l y *
      (1 + Real.cos ((b : ℝ) ^ (2 * l + 1 + 1) * y)) := by
    rw [rz_succ]
    show _ * (1 + Real.cos (((b ^ (2 * l + 2) : ℤ) : ℝ) * y)) = _
    rw [cM']
  obtain ⟨p1, p2, p3⟩ := hE x y
  obtain ⟨q1, q2, q3⟩ := hE' y x
  have n1 : 3 * (5 ^ (l + 1) * K0) ^ 2 * (b : ℝ)⁻¹ + (5 ^ (l + 1) * K0) ^ 2 * (b : ℝ)⁻¹ =
      4 * (5 ^ (l + 1) * K0) ^ 2 * (b : ℝ)⁻¹ := by ring
  have P := rz_combine p1 p2
  have Q := rz_combine q1 q2
  rw [n1] at P Q
  rw [sM, sM']
  refine ⟨⟨?_, ?_, p3⟩, ?_, ?_, ?_⟩
  · refine le_of_eq_of_le (congrArg _ ?_) P.1
    ring
  · refine le_of_eq_of_le (congrArg _ ?_) P.2
    ring
  · refine le_of_eq_of_le (congrArg _ ?_) Q.1
    ring
  · rw [← abs_neg]
    refine le_of_eq_of_le (congrArg _ ?_) Q.2
    ring
  · rw [mul_comm]
    exact q3

theorem rz_sum_close (n : ℕ) (F T : ℕ → ℝ) (c : ℝ) (h : ∀ l, l < n → |F l - T l| ≤ c) :
    |∑ l ∈ Finset.range n, F l - ∑ l ∈ Finset.range n, T l| ≤ n * c := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_card_nsmul (Finset.range n) (fun l => |F l - T l|) c
    fun l hl => h l (Finset.mem_range.1 hl)
  rwa [Finset.card_range, nsmul_eq_mul] at this

def rz_Q (A B : ℕ → ℝ → ℝ) (n : ℕ) (x y : ℝ) : ℝ := ∑ l ∈ Finset.range n,
  ((A (l + 1) x - A l x) * B l y - A (l + 1) x * (B (l + 1) y - B l y))

theorem rz_fam {χ χ1 χ2 : ℝ → ℝ} {K0 : ℝ} (h : RzJ χ χ1 χ2 K0 1) (hK : 1 ≤ K0) (n : ℕ) :
    ∃ N N' : ℕ → ℤ, ((1 ≤ N 0 ∧ ∀ i, 4 * N i ≤ N (i + 1)) ∧
      (1 ≤ N' 0 ∧ ∀ i, 4 * N' i ≤ N' (i + 1))) ∧
    ∃ a a1 a2 v v1 v2 : Fin n ⊕ Fin n → ℝ → ℝ,
    (∀ i, rz_D (a i) (a1 i) (a2 i) ∧ rz_D (v i) (v1 i) (v2 i)) ∧ ∀ x y,
      |∑ i, (a2 i x * v i y + a i x * v2 i y) - χ x * χ y * (rz N n x * rz N' n y - 1)| ≤ 1 ∧
      |∑ i, a1 i x * v1 i y| ≤ 1 ∧
      |∑ i, (a2 i x * v i y - a i x * v2 i y) - χ x * χ y * rz_Q (rz N) (rz N') n x y| ≤ 1 := by
  have hK0 : (0 : ℝ) ≤ K0 := zero_le_one.trans hK
  obtain ⟨m, hm⟩ := exists_nat_ge (8 * (n : ℝ) * (5 ^ n * K0) ^ 2)
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (m : ℤ) + 2 := ⟨_, rfl⟩
  have hb2 : 2 ≤ b := by omega
  have hbm : (m : ℝ) ≤ (b : ℝ) := by rw [hb]; push_cast; linarith
  have hb0 : (0 : ℝ) < (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    linarith
  have hsmall : 8 * (n : ℝ) * (5 ^ n * K0) ^ 2 * (b : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hb0]
    exact hm.trans hbm
  have hi0 : 0 ≤ (b : ℝ)⁻¹ := (inv_pos.2 hb0).le
  choose a a1 a2 v v1 v2 a' a1' a2' v' v1' v2' hD hE using rz_layer h hK b hb2
  have hKl : ∀ l, l < n → (5 ^ (l + 1) * K0) ^ 2 * (b : ℝ)⁻¹ ≤ (5 ^ n * K0) ^ 2 * (b : ℝ)⁻¹ :=
    fun l hl => mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (pow_nonneg (by norm_num) _) hK0)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hK0) 2) hi0
  have hpos : ∀ j : ℕ, (0 : ℤ) < b ^ j := fun j => pow_pos (by omega) j
  have h4 : 4 ≤ b * b := by nlinarith
  have hS : ∀ F : Fin n ⊕ Fin n → ℝ, ∀ F1 F2 : ℕ → ℝ, (∀ l : Fin n, F (Sum.inl l) = F1 l) →
      (∀ l : Fin n, F (Sum.inr l) = F2 l) →
      ∑ i, F i = ∑ l ∈ Finset.range n, F1 l + ∑ l ∈ Finset.range n, F2 l := by
    intro F F1 F2 e1 e2
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun l _ => e1 l,
      Finset.sum_congr rfl fun l _ => e2 l, Fin.sum_univ_eq_sum_range F1 n,
      Fin.sum_univ_eq_sum_range F2 n]
  refine ⟨fun i => b ^ (2 * i + 1), fun i => b ^ (2 * i + 2), ⟨⟨hpos _, fun i => ?_⟩,
    ⟨hpos _, fun i => ?_⟩⟩, Sum.elim (fun l => a l) (fun l => a' l),
    Sum.elim (fun l => a1 l) (fun l => a1' l), Sum.elim (fun l => a2 l) (fun l => a2' l),
    Sum.elim (fun l => v l) (fun l => v' l), Sum.elim (fun l => v1 l) (fun l => v1' l),
    Sum.elim (fun l => v2 l) (fun l => v2' l), ?_, fun x y => ?_⟩
  · show 4 * b ^ (2 * i + 1) ≤ b ^ (2 * (i + 1) + 1)
    have e : b ^ (2 * (i + 1) + 1) = (b * b) * b ^ (2 * i + 1) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h4 (hpos _).le
  · show 4 * b ^ (2 * i + 2) ≤ b ^ (2 * (i + 1) + 2)
    have e : b ^ (2 * (i + 1) + 2) = (b * b) * b ^ (2 * i + 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h4 (hpos _).le
  · rintro (l | l)
    · exact ⟨(hD l).1, (hD l).2.1⟩
    · exact ⟨(hD l).2.2.1, (hD l).2.2.2⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ → ℝ, A = rz fun i => b ^ (2 * i + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ → ℝ, B = rz fun i => b ^ (2 * i + 2) := ⟨_, rfl⟩
  have hA0 : A 0 x = 1 := by rw [hA]; exact rz_zero _ _
  have hB0 : B 0 y = 1 := by rw [hB]; exact rz_zero _ _
  simp only [← hA, ← hB] at hE ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [hS _ (fun l => a2 l x * v l y + a l x * v2 l y)
      (fun l => a2' l x * v' l y + a' l x * v2' l y) (fun _ => rfl) (fun _ => rfl)]
    have c1 := rz_sum_close n (fun l => a2 l x * v l y + a l x * v2 l y)
      (fun l => χ x * χ y * ((A (l + 1) x - A l x) * B l y))
      (4 * ((5 ^ n * K0) ^ 2 * (b : ℝ)⁻¹)) fun l hl =>
        ((hE l x y).1.1).trans (by linarith [hKl l hl])
    have c2 := rz_sum_close n (fun l => a2' l x * v' l y + a' l x * v2' l y)
      (fun l => χ x * χ y * (A (l + 1) x * (B (l + 1) y - B l y)))
      (4 * ((5 ^ n * K0) ^ 2 * (b : ℝ)⁻¹)) fun l hl =>
        ((hE l x y).2.1).trans (by linarith [hKl l hl])
    have e : ∑ l ∈ Finset.range n, χ x * χ y * ((A (l + 1) x - A l x) * B l y) +
        ∑ l ∈ Finset.range n, χ x * χ y * (A (l + 1) x * (B (l + 1) y - B l y)) =
        χ x * χ y * (A n x * B n y - 1) := by
      rw [← Finset.sum_add_distrib]
      have e1 : ∀ l ∈ Finset.range n, χ x * χ y * ((A (l + 1) x - A l x) * B l y) +
          χ x * χ y * (A (l + 1) x * (B (l + 1) y - B l y)) =
          χ x * χ y * (A (l + 1) x * B (l + 1) y) - χ x * χ y * (A l x * B l y) := fun l _ => by
        ring
      rw [Finset.sum_congr rfl e1, Finset.sum_range_sub (fun l => χ x * χ y * (A l x * B l y)),
        hA0, hB0]
      ring
    have c3 := rz_abs_add c1 c2
    rw [← e]
    refine (le_of_eq_of_le (congrArg _ ?_) c3).trans ?_
    · ring
    · linarith
  · rw [hS _ (fun l => a1 l x * v1 l y) (fun l => a1' l x * v1' l y) (fun _ => rfl)
      (fun _ => rfl)]
    have c1 := rz_sum_close n (fun l => a1 l x * v1 l y) (fun _ => 0)
      (2 * ((5 ^ n * K0) ^ 2 * (b : ℝ)⁻¹)) fun l hl => by
        rw [sub_zero]; exact ((hE l x y).1.2.2).trans (by linarith [hKl l hl])
    have c2 := rz_sum_close n (fun l => a1' l x * v1' l y) (fun _ => 0)
      (2 * ((5 ^ n * K0) ^ 2 * (b : ℝ)⁻¹)) fun l hl => by
        rw [sub_zero]; exact ((hE l x y).2.2.2).trans (by linarith [hKl l hl])
    rw [Finset.sum_const_zero, sub_zero] at c1 c2
    refine (rz_abs_add c1 c2).trans ?_
    have : 0 ≤ (n : ℝ) * ((5 ^ n * K0) ^ 2 * (b : ℝ)⁻¹) :=
      mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (sq_nonneg _) hi0)
    linarith
  · rw [hS _ (fun l => a2 l x * v l y - a l x * v2 l y)
      (fun l => a2' l x * v' l y - a' l x * v2' l y) (fun _ => rfl) (fun _ => rfl)]
    have c1 := rz_sum_close n (fun l => a2 l x * v l y - a l x * v2 l y)
      (fun l => χ x * χ y * ((A (l + 1) x - A l x) * B l y))
      (4 * ((5 ^ n * K0) ^ 2 * (b : ℝ)⁻¹)) fun l hl =>
        ((hE l x y).1.2.1).trans (by linarith [hKl l hl])
    have c2 := rz_sum_close n (fun l => a2' l x * v' l y - a' l x * v2' l y)
      (fun l => -(χ x * χ y * (A (l + 1) x * (B (l + 1) y - B l y))))
      (4 * ((5 ^ n * K0) ^ 2 * (b : ℝ)⁻¹)) fun l hl =>
        ((hE l x y).2.2.1).trans (by linarith [hKl l hl])
    have e : ∑ l ∈ Finset.range n, χ x * χ y * ((A (l + 1) x - A l x) * B l y) +
        ∑ l ∈ Finset.range n, -(χ x * χ y * (A (l + 1) x * (B (l + 1) y - B l y))) =
        χ x * χ y * rz_Q A B n x y := by
      unfold rz_Q
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have c3 := rz_abs_add c1 c2
    rw [← e]
    refine (le_of_eq_of_le (congrArg _ ?_) c3).trans ?_
    · ring
    · linarith

/-! ### integrals over boxes -/

def rz_bx (a b : ℝ) : Set (ℝ × ℝ) := Set.Ioc a b ×ˢ Set.Ioc a b

theorem rz_bx_int {E : Type*} [NormedAddCommGroup E] {F : ℝ × ℝ → E} (hF : Continuous F)
    (a b : ℝ) : IntegrableOn F (rz_bx a b) :=
  (hF.continuousOn.integrableOn_compact ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := a) (b := b)))).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

theorem rz_bx_mul {L : Type*} [RCLike L] (f g : ℝ → L) {a b : ℝ} (h : a ≤ b) :
    ∫ p in rz_bx a b, f p.1 * g p.2 = (∫ x in a..b, f x) * ∫ y in a..b, g y := by
  rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h]
  exact setIntegral_prod_mul f g _ _

theorem rz_U_bound (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (hs : s ^ 2 = ((m : ℝ)⁻¹) ^ 2) (N : ℕ → ℤ)
    (x : ℝ) : ‖rz_U ((s : ℂ) * Complex.I) N (m ^ 2) x‖ ≤ 2 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 : ∀ i, ‖1 + (s : ℂ) * Complex.I * rz_c (N i) x‖ ^ 2 ≤ Real.exp (((m : ℝ)⁻¹) ^ 2) := by
    intro i
    have e : 1 + (s : ℂ) * Complex.I * rz_c (N i) x =
        ((1 : ℝ) : ℂ) + ((s * Real.cos ((N i : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
      unfold rz_c
      push_cast
      ring
    rw [e, Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow, hs]
    have hc : Real.cos ((N i : ℝ) * x) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have h2 : ((m : ℝ)⁻¹) ^ 2 * Real.cos ((N i : ℝ) * x) ^ 2 ≤ ((m : ℝ)⁻¹) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    linarith [Real.add_one_le_exp (((m : ℝ)⁻¹) ^ 2)]
  have h2 : ‖rz_U ((s : ℂ) * Complex.I) N (m ^ 2) x‖ ^ 2 ≤ 2 ^ 2 := by
    unfold rz_U
    rw [norm_prod, ← Finset.prod_pow]
    refine (Finset.prod_le_prod (fun i _ => sq_nonneg _) fun i _ => h1 i).trans ?_
    rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
    have e : ((m ^ 2 : ℕ) : ℝ) * ((m : ℝ)⁻¹) ^ 2 = 1 := by
      push_cast
      rw [← mul_pow, mul_inv_cancel₀ hm0.ne', one_pow]
    rw [e]
    linarith [Real.exp_one_lt_d9]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_two two_ne_zero).1 h2

theorem rz_cQ (N N' : ℕ → ℤ) (n : ℕ) :
    Continuous fun p : ℝ × ℝ => rz_Q (rz N) (rz N') n p.1 p.2 :=
  continuous_finset_sum _ fun l _ =>
    ((((rz_cont N (l + 1)).comp continuous_fst).sub ((rz_cont N l).comp continuous_fst)).mul
      ((rz_cont N' l).comp continuous_snd)).sub
    (((rz_cont N (l + 1)).comp continuous_fst).mul
      (((rz_cont N' (l + 1)).comp continuous_snd).sub ((rz_cont N' l).comp continuous_snd)))

theorem rz_lower (N N' : ℕ → ℤ) (h1 : 1 ≤ N 0) (h2 : ∀ i, 4 * N i ≤ N (i + 1)) (h1' : 1 ≤ N' 0)
    (h2' : ∀ i, 4 * N' i ≤ N' (i + 1)) (m : ℕ) (hm : 1 ≤ m) :
    (2 * Real.pi) ^ 2 * m / 4 ≤
      ∫ p in rz_bx 0 (2 * Real.pi), |rz_Q (rz N) (rz N') (m ^ 2) p.1 p.2| := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (m : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = m ^ 2 := ⟨_, rfl⟩
  have hεn : (n : ℝ) * ε = m := by
    rw [hn, hε]; push_cast
    rw [sq, mul_assoc, mul_inv_cancel₀ hm0.ne', mul_one]
  have hε0 : 0 ≤ ε := hε ▸ (inv_pos.2 hm0).le
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℂ, U = rz_U ((ε : ℂ) * Complex.I) N n := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℂ, V = rz_U (((-ε : ℝ) : ℂ) * Complex.I) N' n := ⟨_, rfl⟩
  have cU : Continuous U := hU ▸ rz_U_cont _ _ _
  have cV : Continuous V := hV ▸ rz_U_cont _ _ _
  have cA : ∀ l, Continuous fun x : ℝ => ((rz N l x : ℝ) : ℂ) := fun l =>
    Complex.continuous_ofReal.comp (rz_cont N l)
  have cB : ∀ l, Continuous fun x : ℝ => ((rz N' l x : ℝ) : ℂ) := fun l =>
    Complex.continuous_ofReal.comp (rz_cont N' l)
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = 1 + (ε : ℂ) * Complex.I / 2 := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : ℂ, w' = 1 + ((-ε : ℝ) : ℂ) * Complex.I / 2 := ⟨_, rfl⟩
  have mU : ∀ i, i ≤ n → ∫ x in (0 : ℝ)..(2 * Real.pi), U x * ((rz N i x : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * w ^ i := fun i hi => by
    rw [hU, hw]; exact rz_mean1 N h1 h2 _ hi
  have mV : ∀ i, i ≤ n → ∫ x in (0 : ℝ)..(2 * Real.pi), V x * ((rz N' i x : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * w' ^ i := fun i hi => by
    rw [hV, hw']; exact rz_mean1 N' h1' h2' _ hi
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℝ × ℝ → ℂ, ∀ i j p, T i j p =
      (U p.1 * ((rz N i p.1 : ℝ) : ℂ)) * (V p.2 * ((rz N' j p.2 : ℝ) : ℂ)) :=
    ⟨fun i j p => _, fun _ _ _ => rfl⟩
  have cT : ∀ i j, Continuous (T i j) := fun i j => by
    have e : T i j = fun p : ℝ × ℝ =>
      (U p.1 * ((rz N i p.1 : ℝ) : ℂ)) * (V p.2 * ((rz N' j p.2 : ℝ) : ℂ)) := funext (hT i j)
    rw [e]
    exact ((cU.mul (cA i)).comp continuous_fst).mul ((cV.mul (cB j)).comp continuous_snd)
  have iT : ∀ i j, i ≤ n → j ≤ n → ∫ p in rz_bx 0 (2 * Real.pi), T i j p =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * (w ^ i * w' ^ j) := by
    intro i j hi hj
    simp only [hT]
    refine (rz_bx_mul (fun x => U x * ((rz N i x : ℝ) : ℂ))
      (fun y => V y * ((rz N' j y : ℝ) : ℂ)) hpi).trans ?_
    rw [mU i hi, mV j hj]
    push_cast
    ring
  have hq : w * w' = ((1 + ε ^ 2 / 4 : ℝ) : ℂ) := by
    rw [hw, hw']
    push_cast
    linear_combination (-(ε : ℂ) ^ 2 / 4) * Complex.I_sq
  have h2w : 2 * w - 1 - w * w' = ((-(ε ^ 2 / 4) : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by
    rw [hq, hw]
    push_cast
    ring
  obtain ⟨S, hS⟩ : ∃ S : ℝ × ℝ → ℂ, ∀ p, S p =
      U p.1 * V p.2 * ((rz_Q (rz N) (rz N') n p.1 p.2 : ℝ) : ℂ) := ⟨fun p => _, fun _ => rfl⟩
  have cS : Continuous S := by
    have e : S = fun p : ℝ × ℝ =>
      U p.1 * V p.2 * ((rz_Q (rz N) (rz N') n p.1 p.2 : ℝ) : ℂ) := funext hS
    rw [e]
    exact ((cU.comp continuous_fst).mul (cV.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp (rz_cQ N N' n))
  have eS : ∀ p : ℝ × ℝ, S p =
      ∑ l ∈ Finset.range n, (T (l + 1) l p + T (l + 1) l p - T l l p - T (l + 1) (l + 1) p) := by
    intro p
    rw [hS]
    unfold rz_Q
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hT]
    push_cast
    ring
  have J : ∀ F : ℝ × ℝ → ℂ, Continuous F → IntegrableOn F (rz_bx 0 (2 * Real.pi)) :=
    fun F hF => rz_bx_int hF _ _
  have k2 : ∀ l, Continuous fun p => T (l + 1) l p + T (l + 1) l p := fun l =>
    (cT _ _).add (cT _ _)
  have k3 : ∀ l, Continuous fun p => T (l + 1) l p + T (l + 1) l p - T l l p := fun l =>
    (k2 l).sub (cT _ _)
  have k4 : ∀ l, Continuous fun p =>
      T (l + 1) l p + T (l + 1) l p - T l l p - T (l + 1) (l + 1) p := fun l =>
    (k3 l).sub (cT _ _)
  have iS : ∫ p in rz_bx 0 (2 * Real.pi), S p = ∑ l ∈ Finset.range n,
      (((2 * Real.pi) ^ 2 * (1 + ε ^ 2 / 4) ^ l : ℝ) : ℂ) *
        (((-(ε ^ 2 / 4) : ℝ) : ℂ) + (ε : ℂ) * Complex.I) := by
    simp only [eS]
    refine (integral_finset_sum (f := fun l p =>
      T (l + 1) l p + T (l + 1) l p - T l l p - T (l + 1) (l + 1) p) (Finset.range n)
      fun l _ => J _ (k4 l)).trans ?_
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l + 1 ≤ n := Finset.mem_range.1 hl
    have hl0 : l ≤ n := (Nat.le_succ l).trans hl'
    have s1 := integral_sub (μ := volume.restrict (rz_bx 0 (2 * Real.pi)))
      (f := fun p => T (l + 1) l p + T (l + 1) l p - T l l p) (g := T (l + 1) (l + 1))
      (J _ (k3 l)) (J _ (cT _ _))
    have s2 := integral_sub (μ := volume.restrict (rz_bx 0 (2 * Real.pi)))
      (f := fun p => T (l + 1) l p + T (l + 1) l p) (g := T l l) (J _ (k2 l)) (J _ (cT _ _))
    have s3 := integral_add (μ := volume.restrict (rz_bx 0 (2 * Real.pi)))
      (f := T (l + 1) l) (g := T (l + 1) l) (J _ (cT _ _)) (J _ (cT _ _))
    refine s1.trans ?_
    rw [s2, s3, iT _ _ hl' hl0, iT _ _ hl0 hl0, iT _ _ hl' hl', ← h2w,
      Complex.ofReal_mul, Complex.ofReal_pow (1 + ε ^ 2 / 4), ← hq]
    ring
  have im : (∫ p in rz_bx 0 (2 * Real.pi), S p).im =
      ∑ l ∈ Finset.range n, (2 * Real.pi) ^ 2 * (1 + ε ^ 2 / 4) ^ l * ε := by
    rw [iS, Complex.im_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.I_im, zero_add, mul_one]
  have low : (2 * Real.pi) ^ 2 * m ≤
      ∑ l ∈ Finset.range n, (2 * Real.pi) ^ 2 * (1 + ε ^ 2 / 4) ^ l * ε := by
    have h3 : ∀ l ∈ Finset.range n, (2 * Real.pi) ^ 2 * ε ≤
        (2 * Real.pi) ^ 2 * (1 + ε ^ 2 / 4) ^ l * ε := fun l _ => by
      refine mul_le_mul_of_nonneg_right ?_ hε0
      refine le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ ?_)
      linarith [sq_nonneg ε]
    have h4 := Finset.card_nsmul_le_sum (Finset.range n) _ _ h3
    rw [Finset.card_range, nsmul_eq_mul] at h4
    calc (2 * Real.pi) ^ 2 * m = n * ((2 * Real.pi) ^ 2 * ε) := by rw [← hεn]; ring
      _ ≤ _ := h4
  have bS : ∀ p : ℝ × ℝ, ‖S p‖ ≤ 4 * |rz_Q (rz N) (rz N') n p.1 p.2| := by
    intro p
    have b1 : ‖U p.1‖ ≤ 2 := by
      rw [hU, hn]; exact rz_U_bound m hm ε (by rw [hε]) N p.1
    have b2 : ‖V p.2‖ ≤ 2 := by
      rw [hV, hn]; exact rz_U_bound m hm (-ε) (by rw [hε, neg_sq]) N' p.2
    rw [hS, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc ‖U p.1‖ * ‖V p.2‖ ≤ 2 * 2 := mul_le_mul b1 b2 (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have fin1 : ∫ p in rz_bx 0 (2 * Real.pi), ‖S p‖ ≤
      ∫ p in rz_bx 0 (2 * Real.pi), 4 * |rz_Q (rz N) (rz N') n p.1 p.2| :=
    setIntegral_mono (rz_bx_int cS.norm _ _)
      (rz_bx_int (continuous_const.mul (rz_cQ N N' n).abs) _ _) bS
  have fin2 : ∫ p in rz_bx 0 (2 * Real.pi), 4 * |rz_Q (rz N) (rz N') n p.1 p.2| =
      4 * ∫ p in rz_bx 0 (2 * Real.pi), |rz_Q (rz N) (rz N') n p.1 p.2| := integral_const_mul _ _
  have fin3 := Complex.im_le_norm (∫ p in rz_bx 0 (2 * Real.pi), S p)
  have fin4 : ‖∫ p in rz_bx 0 (2 * Real.pi), S p‖ ≤ ∫ p in rz_bx 0 (2 * Real.pi), ‖S p‖ :=
    norm_integral_le_integral_norm _
  rw [im] at fin3
  rw [← hn]
  linarith

theorem rz_D.cont {a a1 a2 : ℝ → ℝ} (h : rz_D a a1 a2) :
    Continuous a ∧ Continuous a1 ∧ Continuous a2 :=
  ⟨continuous_iff_continuousAt.2 fun x => (h.1 x).continuousAt,
    continuous_iff_continuousAt.2 fun x => (h.2.1 x).continuousAt, h.2.2.1⟩

theorem rz_out {p : ℝ × ℝ} (hp : p ∉ rz_bx (-(4 * Real.pi)) (4 * Real.pi)) :
    4 * Real.pi ≤ |p.1| ∨ 4 * Real.pi ≤ |p.2| := by
  by_contra h
  rw [not_or, not_le, not_le, abs_lt, abs_lt] at h
  exact hp ⟨⟨h.1.1, h.1.2.le⟩, ⟨h.2.1, h.2.2.le⟩⟩

/-- finite sums of products `a(x) b(y)` with `(d1^2 + d2^2)` and `d1 d2` bounded in `L¹` and `(d1^2 - d2^2)` unbounded in `L¹` -/
theorem riesz_family : ∃ C R : ℝ, 0 < R ∧ ∀ M : ℝ, ∃ (ι : Type) (_ : Fintype ι) (a a1 a2 b b1 b2 : ι → ℝ → ℝ),
    (∀ i x, HasDerivAt (a i) (a1 i x) x ∧ HasDerivAt (a1 i) (a2 i x) x ∧
      HasDerivAt (b i) (b1 i x) x ∧ HasDerivAt (b1 i) (b2 i x) x) ∧
    (∀ i, Continuous (a2 i) ∧ Continuous (b2 i)) ∧
    (∀ i x, R ≤ |x| → a i x = 0 ∧ a1 i x = 0 ∧ a2 i x = 0 ∧ b i x = 0 ∧ b1 i x = 0 ∧ b2 i x = 0) ∧
    (∫ p : ℝ × ℝ, |∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2)|) +
      2 * (∫ p : ℝ × ℝ, |∑ i, a1 i p.1 * b1 i p.2|) ≤ C ∧
    M ≤ ∫ p : ℝ × ℝ, |∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2)|  := by
  have hpi := Real.pi_pos
  obtain ⟨χ, χ1, χ2, K0, hK, hχ, hχ1, hχ2⟩ := rz_chi
  refine ⟨5 * (8 * Real.pi) ^ 2, 4 * Real.pi, by linarith, fun M => ?_⟩
  obtain ⟨m0, hm0⟩ := exists_nat_ge ((M + (2 * Real.pi) ^ 2) * 4 / (2 * Real.pi) ^ 2)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = m0 + 1 := ⟨_, rfl⟩
  have hsq : (0 : ℝ) < (2 * Real.pi) ^ 2 := pow_pos (by linarith) 2
  have hmM : M + (2 * Real.pi) ^ 2 ≤ (2 * Real.pi) ^ 2 * m / 4 := by
    rw [div_le_iff₀ hsq] at hm0
    have e : (m : ℝ) = m0 + 1 := by rw [hm]; push_cast; ring
    have e2 : (2 * Real.pi) ^ 2 * (m : ℝ) = (m0 : ℝ) * (2 * Real.pi) ^ 2 + (2 * Real.pi) ^ 2 := by
      rw [e]; ring
    rw [e2]
    linarith
  obtain ⟨N, N', ⟨⟨g1, g2⟩, g1', g2'⟩, a, a1, a2, b, b1, b2, hD, hE⟩ := rz_fam hχ hK (m ^ 2)
  have ca := fun i => (hD i).1.cont
  have cb := fun i => (hD i).2.cont
  have z1 := fun i => (hD i).1.2.2.2
  have z2 := fun i => (hD i).2.2.2.2
  have cA : Continuous (rz N (m ^ 2)) := rz_cont _ _
  have cB : Continuous (rz N' (m ^ 2)) := rz_cont _ _
  have k1 : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
      Continuous fun p : ℝ × ℝ => f p.1 * g p.2 := fun hf hg =>
    (hf.comp continuous_fst).mul (hg.comp continuous_snd)
  have c1 : Continuous fun p : ℝ × ℝ => ∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2) :=
    continuous_finset_sum _ fun i _ => (k1 (ca i).2.2 (cb i).1).add (k1 (ca i).1 (cb i).2.2)
  have c2 : Continuous fun p : ℝ × ℝ => ∑ i, a1 i p.1 * b1 i p.2 :=
    continuous_finset_sum _ fun i _ => k1 (ca i).2.1 (cb i).2.1
  have c3 : Continuous fun p : ℝ × ℝ => ∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2) :=
    continuous_finset_sum _ fun i _ => (k1 (ca i).2.2 (cb i).1).sub (k1 (ca i).1 (cb i).2.2)
  have h8 : (-(4 * Real.pi)) ≤ 4 * Real.pi := by linarith
  have h02 : (0 : ℝ) ≤ 2 * Real.pi := by linarith
  have o1 : ∫ p in rz_bx (-(4 * Real.pi)) (4 * Real.pi),
      |∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2)| =
      ∫ p : ℝ × ℝ, |∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2)| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      refine abs_eq_zero.2 (Finset.sum_eq_zero fun i _ => ?_)
      rcases rz_out hp with h | h
      · rw [(z1 i _ h).1, (z1 i _ h).2.2, zero_mul, zero_mul, add_zero]
      · rw [(z2 i _ h).1, (z2 i _ h).2.2, mul_zero, mul_zero, add_zero]
  have o2 : ∫ p in rz_bx (-(4 * Real.pi)) (4 * Real.pi), |∑ i, a1 i p.1 * b1 i p.2| =
      ∫ p : ℝ × ℝ, |∑ i, a1 i p.1 * b1 i p.2| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      refine abs_eq_zero.2 (Finset.sum_eq_zero fun i _ => ?_)
      rcases rz_out hp with h | h
      · rw [(z1 i _ h).2.1, zero_mul]
      · rw [(z2 i _ h).2.1, mul_zero]
  have o3 : ∫ p in rz_bx (-(4 * Real.pi)) (4 * Real.pi),
      |∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2)| =
      ∫ p : ℝ × ℝ, |∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2)| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      refine abs_eq_zero.2 (Finset.sum_eq_zero fun i _ => ?_)
      rcases rz_out hp with h | h
      · rw [(z1 i _ h).1, (z1 i _ h).2.2, zero_mul, zero_mul, sub_zero]
      · rw [(z2 i _ h).1, (z2 i _ h).2.2, mul_zero, mul_zero, sub_zero]
  have ic : ∀ (r s c : ℝ), r ≤ s → ∫ _ in rz_bx r s, c = (s - r) ^ 2 * c := fun r s c hrs => by
    have e := rz_bx_mul (fun _ => c) (fun _ => (1 : ℝ)) hrs
    simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at e
    rw [e]
    ring
  refine ⟨Fin (m ^ 2) ⊕ Fin (m ^ 2), inferInstance, a, a1, a2, b, b1, b2,
    fun i x => ⟨(hD i).1.1 x, (hD i).1.2.1 x, (hD i).2.1 x, (hD i).2.2.1 x⟩,
    fun i => ⟨(ca i).2.2, (cb i).2.2⟩,
    fun i x hx => ⟨(z1 i x hx).1, (z1 i x hx).2.1, (z1 i x hx).2.2, (z2 i x hx).1,
      (z2 i x hx).2.1, (z2 i x hx).2.2⟩, ?_, ?_⟩
  · rw [← o1, ← o2]
    have t1 : ∫ p in rz_bx (-(4 * Real.pi)) (4 * Real.pi),
        |∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2)| ≤ 3 * (8 * Real.pi) ^ 2 := by
      have s : ∀ p : ℝ × ℝ, |∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2)| ≤
          rz N (m ^ 2) p.1 * rz N' (m ^ 2) p.2 + 2 := by
        intro p
        have e := abs_le.1 (hE p.1 p.2).1
        have pAB := mul_nonneg (rz_nonneg N (m ^ 2) p.1) (rz_nonneg N' (m ^ 2) p.2)
        have x0 := mul_nonneg (hχ1 p.1).1 (hχ1 p.2).1
        have x1 : χ p.1 * χ p.2 ≤ 1 := mul_le_one₀ (hχ1 p.1).2 (hχ1 p.2).1 (hχ1 p.2).2
        have y1 : χ p.1 * χ p.2 * (rz N (m ^ 2) p.1 * rz N' (m ^ 2) p.2) ≤
            1 * (rz N (m ^ 2) p.1 * rz N' (m ^ 2) p.2) := mul_le_mul_of_nonneg_right x1 pAB
        have y0 := mul_nonneg x0 pAB
        have y2 : χ p.1 * χ p.2 * (rz N (m ^ 2) p.1 * rz N' (m ^ 2) p.2 - 1) =
            χ p.1 * χ p.2 * (rz N (m ^ 2) p.1 * rz N' (m ^ 2) p.2) - χ p.1 * χ p.2 := by ring
        rw [abs_le]
        constructor <;> linarith [e.1, e.2]
      refine (setIntegral_mono (rz_bx_int c1.abs _ _)
        (rz_bx_int ((k1 cA cB).add continuous_const) _ _) s).trans (le_of_eq ?_)
      refine (integral_add (f := fun p : ℝ × ℝ => rz N (m ^ 2) p.1 * rz N' (m ^ 2) p.2)
        (g := fun _ => (2 : ℝ)) (rz_bx_int (k1 cA cB) _ _)
        (rz_bx_int continuous_const _ _)).trans ?_
      rw [rz_bx_mul (rz N (m ^ 2)) (rz N' (m ^ 2)) h8, rz_mean0 N g1 g2, rz_mean0 N' g1' g2',
        ic _ _ _ h8]
      ring
    have t2 : ∫ p in rz_bx (-(4 * Real.pi)) (4 * Real.pi), |∑ i, a1 i p.1 * b1 i p.2| ≤
        (8 * Real.pi) ^ 2 := by
      refine (setIntegral_mono (g := fun _ => (1 : ℝ)) (rz_bx_int c2.abs _ _)
        (rz_bx_int continuous_const _ _) fun p => (hE p.1 p.2).2.1).trans (le_of_eq ?_)
      rw [ic _ _ _ h8]
      ring
    linarith
  · rw [← o3]
    have low := rz_lower N N' g1 g2 g1' g2' m (by omega)
    have sub : rz_bx 0 (2 * Real.pi) ⊆ rz_bx (-(4 * Real.pi)) (4 * Real.pi) :=
      Set.prod_mono (Set.Ioc_subset_Ioc (by linarith) (by linarith))
        (Set.Ioc_subset_Ioc (by linarith) (by linarith))
    have t3 : ∫ p in rz_bx 0 (2 * Real.pi),
        |∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2)| ≤
        ∫ p in rz_bx (-(4 * Real.pi)) (4 * Real.pi),
          |∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2)| :=
      setIntegral_mono_set (rz_bx_int c3.abs _ _)
        (Filter.Eventually.of_forall fun p => abs_nonneg _) (Filter.Eventually.of_forall sub)
    have mb : MeasurableSet (rz_bx 0 (2 * Real.pi)) := measurableSet_Ioc.prod measurableSet_Ioc
    have t4 : ∫ p in rz_bx 0 (2 * Real.pi), |rz_Q (rz N) (rz N') (m ^ 2) p.1 p.2| ≤
        ∫ p in rz_bx 0 (2 * Real.pi),
          (|∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2)| + 1) := by
      refine setIntegral_mono_on (rz_bx_int (rz_cQ N N' (m ^ 2)).abs _ _)
        (rz_bx_int (c3.abs.add continuous_const) _ _) mb fun p hp => ?_
      have e := (hE p.1 p.2).2.2
      rw [hχ2 p.1 hp.1.1.le hp.1.2, hχ2 p.2 hp.2.1.le hp.2.2, one_mul, one_mul] at e
      have e' := abs_le.1 e
      have q := abs_le.1 (le_refl |∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2)|)
      rw [abs_le]
      constructor <;> linarith [e'.1, e'.2, q.1, q.2]
    have t5 := integral_add (μ := volume.restrict (rz_bx 0 (2 * Real.pi)))
      (f := fun p : ℝ × ℝ => |∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2)|)
      (g := fun _ => (1 : ℝ)) (rz_bx_int c3.abs _ _) (rz_bx_int continuous_const _ _)
    have t6 := ic 0 (2 * Real.pi) 1 h02
    rw [sub_zero, mul_one] at t6
    rw [t5, t6] at t4
    linarith

end R2

section R3

open scoped BoundedContinuousFunction

theorem r3_ibp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f f' g g' : E → ℝ} (v : E) (hf : ∀ x, HasLineDerivAt ℝ f (f' x) x v)
    (hg : ∀ x, HasLineDerivAt ℝ g (g' x) x v) (cf : Continuous f) (cf' : Continuous f')
    (cg : Continuous g) (cg' : Continuous g') (sg : HasCompactSupport g)
    (sg' : HasCompactSupport g') : ∫ x, f x * g' x ∂μ = -∫ x, f' x * g x ∂μ :=
  integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (v := v)
    (B := ContinuousLinearMap.mul ℝ ℝ)
    ((cf'.mul cg).integrable_of_hasCompactSupport sg.mul_left)
    ((cf.mul cg').integrable_of_hasCompactSupport sg'.mul_left)
    ((cf.mul cg).integrable_of_hasCompactSupport sg.mul_left) (fun x _ => hf x) fun x _ => hg x

theorem r3_supp {R : ℝ} {F : ℝ × ℝ → ℝ} (h : ∀ p, (R ≤ |p.1| ∨ R ≤ |p.2|) → F p = 0) :
    HasCompactSupport F := by
  have hK : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  refine HasCompactSupport.intro hK fun p hp => h p ?_
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  exact hp ⟨abs_le.1 hc.1.le, abs_le.1 hc.2.le⟩

theorem r3_prod {R : ℝ} {a b : ℝ → ℝ} (ha : ∀ x, R ≤ |x| → a x = 0) (hb : ∀ x, R ≤ |x| → b x = 0)
    (p : ℝ × ℝ) (hp : R ≤ |p.1| ∨ R ≤ |p.2|) : a p.1 * b p.2 = 0 := by
  rcases hp with hp | hp
  · rw [ha _ hp, zero_mul]
  · rw [hb _ hp, mul_zero]

theorem r3_shift {a : ℝ → ℝ} {a' x : ℝ} (h : HasDerivAt a a' x) :
    HasDerivAt (fun t => a (x + t)) a' 0 :=
  HasDerivAt.comp_const_add x 0 (by rw [add_zero]; exact h)

theorem r3_d1 {a a1 c : ℝ → ℝ} (h : ∀ x, HasDerivAt a (a1 x) x) (p : ℝ × ℝ) :
    HasLineDerivAt ℝ (fun q : ℝ × ℝ => a q.1 * c q.2) (a1 p.1 * c p.2) p (1, 0) :=
  ((r3_shift (h p.1)).mul_const (c p.2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by simp)

theorem r3_d2 {b b1 c : ℝ → ℝ} (h : ∀ x, HasDerivAt b (b1 x) x) (p : ℝ × ℝ) :
    HasLineDerivAt ℝ (fun q : ℝ × ℝ => c q.1 * b q.2) (c p.1 * b1 p.2) p (0, 1) :=
  ((r3_shift (h p.2)).const_mul (c p.1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by simp)

theorem r3_cont {a a1 : ℝ → ℝ} (h : ∀ x, HasDerivAt a (a1 x) x) : Continuous a :=
  continuous_iff_continuousAt.2 fun x => (h x).continuousAt

theorem r3_cp {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p : ℝ × ℝ => a p.1 * b p.2 :=
  (ha.comp continuous_fst).mul (hb.comp continuous_snd)

def r3_C1 (u ux uy : ℝ × ℝ → ℝ) : Prop :=
  Continuous u ∧ Continuous ux ∧ Continuous uy ∧
    (∀ p, HasLineDerivAt ℝ u (ux p) p (1, 0)) ∧ ∀ p, HasLineDerivAt ℝ u (uy p) p (0, 1)

theorem r3_swap {R : ℝ} {u ux uy : ℝ × ℝ → ℝ} (hu : r3_C1 u ux uy) {a a1 b b1 : ℝ → ℝ}
    (ha : ∀ x, HasDerivAt a (a1 x) x) (hb : ∀ x, HasDerivAt b (b1 x) x) (ca1 : Continuous a1)
    (cb1 : Continuous b1) (za : ∀ x, R ≤ |x| → a x = 0) (za1 : ∀ x, R ≤ |x| → a1 x = 0)
    (zb : ∀ x, R ≤ |x| → b x = 0) (zb1 : ∀ x, R ≤ |x| → b1 x = 0) :
    ∫ p, ux p * (a p.1 * b1 p.2) = ∫ p, uy p * (a1 p.1 * b p.2) := by
  obtain ⟨cu, cx, cy, hx, hy⟩ := hu
  have ca := r3_cont ha
  have cb := r3_cont hb
  have h1 : ∫ p, u p * (a1 p.1 * b1 p.2) = -∫ p, ux p * (a p.1 * b1 p.2) :=
    r3_ibp (1, 0) hx (r3_d1 ha) cu cx (r3_cp ca cb1) (r3_cp ca1 cb1)
      (r3_supp (r3_prod za zb1)) (r3_supp (r3_prod za1 zb1))
  have h2 : ∫ p, u p * (a1 p.1 * b1 p.2) = -∫ p, uy p * (a1 p.1 * b p.2) :=
    r3_ibp (0, 1) hy (r3_d2 hb) cu cy (r3_cp ca1 cb) (r3_cp ca1 cb1)
      (r3_supp (r3_prod za1 zb)) (r3_supp (r3_prod za1 zb1))
  linarith

theorem r3_family : ∃ C R : ℝ, ∀ M : ℝ, ∃ Q : ℝ × ℝ → ℝ, Continuous Q ∧
    (∀ p, (R ≤ |p.1| ∨ R ≤ |p.2|) → Q p = 0) ∧ M ≤ ∫ p, |Q p| ∧
    ∀ (u ux uy w wx wy : ℝ × ℝ → ℝ) (K : ℝ), r3_C1 u ux uy → r3_C1 w wx wy → 0 ≤ K →
      (∀ p, |p.1| < R → |p.2| < R → |ux p| ≤ K ∧ |uy p| ≤ K ∧ |wx p| ≤ K ∧ |wy p| ≤ K) →
      |∫ p, (ux p - wy p) * Q p| ≤ 2 * K * C := by
  obtain ⟨C, R, -, H⟩ := riesz_family
  refine ⟨C, R, fun M => ?_⟩
  obtain ⟨ι, hι, a, a1, a2, b, b1, b2, hd, hc, hz, hC, hM⟩ := H M
  have da : ∀ i x, HasDerivAt (a i) (a1 i x) x := fun i x => (hd i x).1
  have da1 : ∀ i x, HasDerivAt (a1 i) (a2 i x) x := fun i x => (hd i x).2.1
  have db : ∀ i x, HasDerivAt (b i) (b1 i x) x := fun i x => (hd i x).2.2.1
  have db1 : ∀ i x, HasDerivAt (b1 i) (b2 i x) x := fun i x => (hd i x).2.2.2
  have ca : ∀ i, Continuous (a i) := fun i => r3_cont (da i)
  have ca1 : ∀ i, Continuous (a1 i) := fun i => r3_cont (da1 i)
  have cb : ∀ i, Continuous (b i) := fun i => r3_cont (db i)
  have cb1 : ∀ i, Continuous (b1 i) := fun i => r3_cont (db1 i)
  have za : ∀ i x, R ≤ |x| → a i x = 0 := fun i x hx => (hz i x hx).1
  have za1 : ∀ i x, R ≤ |x| → a1 i x = 0 := fun i x hx => (hz i x hx).2.1
  have za2 : ∀ i x, R ≤ |x| → a2 i x = 0 := fun i x hx => (hz i x hx).2.2.1
  have zb : ∀ i x, R ≤ |x| → b i x = 0 := fun i x hx => (hz i x hx).2.2.2.1
  have zb1 : ∀ i x, R ≤ |x| → b1 i x = 0 := fun i x hx => (hz i x hx).2.2.2.2.1
  have zb2 : ∀ i x, R ≤ |x| → b2 i x = 0 := fun i x hx => (hz i x hx).2.2.2.2.2
  have cQ : Continuous fun p : ℝ × ℝ => ∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2) :=
    continuous_finsetSum _ fun i _ => (r3_cp (hc i).1 (cb i)).sub (r3_cp (ca i) (hc i).2)
  have cL : Continuous fun p : ℝ × ℝ => ∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2) :=
    continuous_finsetSum _ fun i _ => (r3_cp (hc i).1 (cb i)).add (r3_cp (ca i) (hc i).2)
  have cX : Continuous fun p : ℝ × ℝ => ∑ i, a1 i p.1 * b1 i p.2 :=
    continuous_finsetSum _ fun i _ => r3_cp (ca1 i) (cb1 i)
  have zQ : ∀ p : ℝ × ℝ, (R ≤ |p.1| ∨ R ≤ |p.2|) →
      ∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2) = 0 := fun p hp =>
    Finset.sum_eq_zero fun i _ => by
      rw [r3_prod (za2 i) (zb i) p hp, r3_prod (za i) (zb2 i) p hp, sub_zero]
  have zL : ∀ p : ℝ × ℝ, (R ≤ |p.1| ∨ R ≤ |p.2|) →
      ∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2) = 0 := fun p hp =>
    Finset.sum_eq_zero fun i _ => by
      rw [r3_prod (za2 i) (zb i) p hp, r3_prod (za i) (zb2 i) p hp, add_zero]
  have zX : ∀ p : ℝ × ℝ, (R ≤ |p.1| ∨ R ≤ |p.2|) → ∑ i, a1 i p.1 * b1 i p.2 = 0 := fun p hp =>
    Finset.sum_eq_zero fun i _ => r3_prod (za1 i) (zb1 i) p hp
  refine ⟨_, cQ, zQ, hM, fun u ux uy w wx wy K hu hw hK hb => ?_⟩
  let z : ι → ℝ × ℝ → ℝ := fun i p =>
    2 * (uy p * (a1 i p.1 * b1 i p.2) - ux p * (a i p.1 * b2 i p.2))
      + 2 * (wx p * (a1 i p.1 * b1 i p.2) - wy p * (a2 i p.1 * b i p.2))
  have hint : ∀ {f : ℝ × ℝ → ℝ} {c d : ℝ → ℝ}, Continuous f → Continuous c → Continuous d →
      (∀ x, R ≤ |x| → c x = 0) → (∀ x, R ≤ |x| → d x = 0) →
      Integrable fun p : ℝ × ℝ => f p * (c p.1 * d p.2) := fun hf h1 h2 h3 h4 =>
    (hf.mul (r3_cp h1 h2)).integrable_of_hasCompactSupport (r3_supp (r3_prod h3 h4)).mul_left
  have i1 : ∀ i, Integrable fun p : ℝ × ℝ =>
      uy p * (a1 i p.1 * b1 i p.2) - ux p * (a i p.1 * b2 i p.2) := fun i =>
    (hint hu.2.2.1 (ca1 i) (cb1 i) (za1 i) (zb1 i)).sub
      (hint hu.2.1 (ca i) (hc i).2 (za i) (zb2 i))
  have i2 : ∀ i, Integrable fun p : ℝ × ℝ =>
      wx p * (a1 i p.1 * b1 i p.2) - wy p * (a2 i p.1 * b i p.2) := fun i =>
    (hint hw.2.1 (ca1 i) (cb1 i) (za1 i) (zb1 i)).sub
      (hint hw.2.2.1 (hc i).1 (cb i) (za2 i) (zb i))
  have e1 : ∀ i, ∫ p, (uy p * (a1 i p.1 * b1 i p.2) - ux p * (a i p.1 * b2 i p.2)) = 0 := by
    intro i
    rw [integral_sub (hint hu.2.2.1 (ca1 i) (cb1 i) (za1 i) (zb1 i))
      (hint hu.2.1 (ca i) (hc i).2 (za i) (zb2 i)),
      r3_swap hu (da i) (db1 i) (ca1 i) (hc i).2 (za i) (za1 i) (zb1 i) (zb2 i), sub_self]
  have e2 : ∀ i, ∫ p, (wx p * (a1 i p.1 * b1 i p.2) - wy p * (a2 i p.1 * b i p.2)) = 0 := by
    intro i
    rw [integral_sub (hint hw.2.1 (ca1 i) (cb1 i) (za1 i) (zb1 i))
      (hint hw.2.2.1 (hc i).1 (cb i) (za2 i) (zb i)),
      r3_swap hw (da1 i) (db i) (hc i).1 (cb1 i) (za1 i) (za2 i) (zb i) (zb1 i), sub_self]
  have iz : ∀ i, Integrable (z i) := fun i => ((i1 i).const_mul 2).add ((i2 i).const_mul 2)
  have ez : ∀ i, ∫ p, z i p = 0 := by
    intro i
    show ∫ p, (2 * (uy p * (a1 i p.1 * b1 i p.2) - ux p * (a i p.1 * b2 i p.2))
      + 2 * (wx p * (a1 i p.1 * b1 i p.2) - wy p * (a2 i p.1 * b i p.2))) = 0
    rw [integral_add ((i1 i).const_mul 2) ((i2 i).const_mul 2), integral_const_mul,
      integral_const_mul, e1, e2, mul_zero, add_zero]
  have eZ : ∫ p, ∑ i, z i p = 0 := by
    rw [integral_finsetSum _ fun i _ => iz i]
    exact Finset.sum_eq_zero fun i _ => ez i
  have iZ : Integrable fun p => ∑ i, z i p := integrable_finsetSum _ fun i _ => iz i
  let G : ℝ × ℝ → ℝ := fun p =>
    (ux p + wy p) * ∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2)
      - 2 * ((uy p + wx p) * ∑ i, a1 i p.1 * b1 i p.2)
  have cG : Continuous G := ((hu.2.1.add hw.2.2.1).mul cL).sub
    (continuous_const.mul ((hu.2.2.1.add hw.2.1).mul cX))
  have iG : Integrable G := cG.integrable_of_hasCompactSupport (r3_supp (R := R) fun p hp => by
    show _ * _ - 2 * (_ * _) = (0 : ℝ)
    rw [zL p hp, zX p hp]
    ring)
  have hpt : ∀ p, (ux p - wy p) * ∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2)
      = G p + ∑ i, z i p := by
    intro p
    have h1 : ∑ i, z i p = 2 * (uy p * ∑ i, a1 i p.1 * b1 i p.2 - ux p * ∑ i, a i p.1 * b2 i p.2)
        + 2 * (wx p * ∑ i, a1 i p.1 * b1 i p.2 - wy p * ∑ i, a2 i p.1 * b i p.2) := by
      simp only [z, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1]
    simp only [G, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have h3 : ∫ p, (ux p - wy p) * ∑ i, (a2 i p.1 * b i p.2 - a i p.1 * b2 i p.2) = ∫ p, G p := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add iG iZ, eZ, add_zero]
  have iL : Integrable fun p : ℝ × ℝ => |∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2)| :=
    (cL.integrable_of_hasCompactSupport (r3_supp zL)).abs
  have iX : Integrable fun p : ℝ × ℝ => |∑ i, a1 i p.1 * b1 i p.2| :=
    (cX.integrable_of_hasCompactSupport (r3_supp zX)).abs
  have hle : ∀ p, |G p| ≤ 2 * K * |∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2)|
      + 4 * K * |∑ i, a1 i p.1 * b1 i p.2| := by
    intro p
    show |(ux p + wy p) * _ - 2 * ((uy p + wx p) * _)| ≤ _
    by_cases hp : R ≤ |p.1| ∨ R ≤ |p.2|
    · rw [zL p hp, zX p hp]
      simp
    · rw [not_or, not_le, not_le] at hp
      obtain ⟨k1, k2, k3, k4⟩ := hb p hp.1 hp.2
      have l1 : |ux p + wy p| ≤ 2 * K := (abs_add_le _ _).trans (by linarith)
      have l2 : |uy p + wx p| ≤ 2 * K := (abs_add_le _ _).trans (by linarith)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have m1 := mul_le_mul_of_nonneg_right l1
        (abs_nonneg (∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2)))
      have m2 := mul_le_mul_of_nonneg_right l2 (abs_nonneg (∑ i, a1 i p.1 * b1 i p.2))
      linarith
  rw [h3]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono iG.abs ((iL.const_mul (2 * K)).add (iX.const_mul (4 * K))) hle).trans ?_
  have h4 : ∫ p : ℝ × ℝ, (2 * K * |∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2)|
      + 4 * K * |∑ i, a1 i p.1 * b1 i p.2|)
      = 2 * K * ((∫ p : ℝ × ℝ, |∑ i, (a2 i p.1 * b i p.2 + a i p.1 * b2 i p.2)|)
        + 2 * ∫ p : ℝ × ℝ, |∑ i, a1 i p.1 * b1 i p.2|) := by
    rw [integral_add (iL.const_mul (2 * K)) (iX.const_mul (4 * K)), integral_const_mul,
      integral_const_mul]
    ring
  exact h4.trans_le (mul_le_mul_of_nonneg_left hC (by linarith))

theorem r3_fun (Q : ℝ × ℝ → ℝ) (cQ : Continuous Q) (sQ : HasCompactSupport Q) :
    ∃ T : (ℝ × ℝ →ᵇ ℝ) →L[ℝ] ℝ, ∀ h, T h = ∫ p, h p * Q p := by
  have hi : ∀ h : ℝ × ℝ →ᵇ ℝ, Integrable fun p => h p * Q p := fun h =>
    (h.continuous.mul cQ).integrable_of_hasCompactSupport sQ.mul_left
  let T0 : (ℝ × ℝ →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h => ∫ p, h p * Q p
      map_add' := fun h k => by
        show ∫ p, (h + k) p * Q p = (∫ p, h p * Q p) + ∫ p, k p * Q p
        rw [← integral_add (hi h) (hi k)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p => add_mul (h p) (k p) (Q p))
      map_smul' := fun c h => by
        show ∫ p, (c • h) p * Q p = c * ∫ p, h p * Q p
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p => mul_assoc c (h p) (Q p)) }
  refine ⟨T0.mkContinuous (∫ p, |Q p|) fun h => ?_, fun h => rfl⟩
  show |∫ p, h p * Q p| ≤ (∫ p, |Q p|) * ‖h‖
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_mul_const]
  refine integral_mono (hi h).abs
    ((cQ.integrable_of_hasCompactSupport sQ).abs.mul_const ‖h‖) fun p => ?_
  show |h p * Q p| ≤ |Q p| * ‖h‖
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm p) (abs_nonneg _)

theorem r3_nopot : ∃ h : ℝ × ℝ →ᵇ ℝ, ∀ u ux uy w wx wy : ℝ × ℝ → ℝ, r3_C1 u ux uy →
    r3_C1 w wx wy → ¬ ∀ p, ux p - wy p = h p := by
  obtain ⟨C, R, H⟩ := r3_family
  choose Q cQ zQ mQ bQ using fun n : ℕ => H n
  choose T hT using fun n : ℕ => r3_fun (Q n) (cQ n) (r3_supp (zQ n))
  by_contra hcon
  have hcon' : ∀ h : ℝ × ℝ →ᵇ ℝ, ∃ u ux uy w wx wy : ℝ × ℝ → ℝ, r3_C1 u ux uy ∧ r3_C1 w wx wy ∧
      ∀ p, ux p - wy p = h p := by
    intro h
    by_contra h1
    exact hcon ⟨h, fun u ux uy w wx wy hu hw he => h1 ⟨u, ux, uy, w, wx, wy, hu, hw, he⟩⟩
  have hbox : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := banach_steinhaus (g := T) fun h => by
    obtain ⟨u, ux, uy, w, wx, wy, hu, hw, he⟩ := hcon' h
    obtain ⟨c1, h1⟩ := hbox.exists_bound_of_continuousOn hu.2.1.continuousOn
    obtain ⟨c2, h2⟩ := hbox.exists_bound_of_continuousOn hu.2.2.1.continuousOn
    obtain ⟨c3, h3⟩ := hbox.exists_bound_of_continuousOn hw.2.1.continuousOn
    obtain ⟨c4, h4⟩ := hbox.exists_bound_of_continuousOn hw.2.2.1.continuousOn
    have p1 := abs_nonneg c1
    have p2 := abs_nonneg c2
    have p3 := abs_nonneg c3
    have p4 := abs_nonneg c4
    refine ⟨2 * (|c1| + |c2| + |c3| + |c4|) * C, fun n => ?_⟩
    have h5 := bQ n u ux uy w wx wy (|c1| + |c2| + |c3| + |c4|) hu hw (by linarith)
      fun p hp hp' => by
        have hm : p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := ⟨abs_le.1 hp.le, abs_le.1 hp'.le⟩
        have q1 : |ux p| ≤ c1 := h1 p hm
        have q2 : |uy p| ≤ c2 := h2 p hm
        have q3 : |wx p| ≤ c3 := h3 p hm
        have q4 : |wy p| ≤ c4 := h4 p hm
        have t1 := le_abs_self c1
        have t2 := le_abs_self c2
        have t3 := le_abs_self c3
        have t4 := le_abs_self c4
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    simp only [he] at h5
    rw [hT, Real.norm_eq_abs]
    exact h5
  obtain ⟨n, hn⟩ := exists_nat_gt
    (K + ∫ p, (Set.Icc (-R) R ×ˢ Set.Icc (-R) R).indicator (fun _ : ℝ × ℝ => (1 : ℝ)) p)
  have hpos : ∀ p, 0 < |Q n p| + 1 := fun p => by
    have := abs_nonneg (Q n p)
    linarith
  have ch : Continuous fun p => Q n p / (|Q n p| + 1) :=
    (cQ n).div ((cQ n).abs.add continuous_const) fun p => (hpos p).ne'
  have bh : ∀ p, ‖Q n p / (|Q n p| + 1)‖ ≤ 1 := fun p => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos p), div_le_one (hpos p)]
    linarith
  let h : ℝ × ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ ch 1 bh
  have nh : ‖h‖ ≤ 1 := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le ch zero_le_one bh
  have h1 : T n h ≤ K := by
    refine (le_abs_self _).trans (((T n).le_opNorm h).trans ?_)
    calc ‖T n‖ * ‖h‖ ≤ ‖T n‖ * 1 := mul_le_mul_of_nonneg_left nh (norm_nonneg (T n))
      _ ≤ K := by rw [mul_one]; exact hK n
  have sQ : HasCompactSupport (Q n) := r3_supp (zQ n)
  have ih : Integrable fun p => h p * Q n p :=
    (h.continuous.mul (cQ n)).integrable_of_hasCompactSupport sQ.mul_left
  have ib : Integrable
      ((Set.Icc (-R) R ×ˢ Set.Icc (-R) R).indicator (fun _ : ℝ × ℝ => (1 : ℝ))) :=
    (integrable_indicator_iff hbox.isClosed.measurableSet).2
      (continuous_const.continuousOn.integrableOn_compact hbox)
  have h2 : ∫ p, |Q n p| ≤ ∫ p, (h p * Q n p
      + (Set.Icc (-R) R ×ˢ Set.Icc (-R) R).indicator (fun _ : ℝ × ℝ => (1 : ℝ)) p) := by
    refine integral_mono ((cQ n).integrable_of_hasCompactSupport sQ).abs (ih.add ib) fun p => ?_
    show |Q n p| ≤ Q n p / (|Q n p| + 1) * Q n p + _
    by_cases hp : p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hp, div_mul_eq_mul_div, ← abs_mul_abs_self (Q n p),
        ← sub_le_iff_le_add, le_div_iff₀ (hpos p)]
      nlinarith
    · have hp' : R ≤ |p.1| ∨ R ≤ |p.2| := by
        by_contra hc
        rw [not_or, not_le, not_le] at hc
        exact hp ⟨abs_le.1 hc.1.le, abs_le.1 hc.2.le⟩
      rw [Set.indicator_of_notMem hp, zQ n p hp']
      simp
  rw [integral_add ih ib, ← hT] at h2
  have h3 := mQ n
  linarith

/-! ### The field in space -/

theorem r3_pd {U : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 1 U) (i : Fin 3) :
    pd i U = (fun x => fderiv ℝ U x (Pi.single i 1)) ∧ Continuous (pd i U) ∧
      ∀ x, HasLineDerivAt ℝ U (pd i U x) x (Pi.single i 1) := by
  have hd : ∀ x, DifferentiableAt ℝ U x := fun x => hU.contDiffAt.differentiableAt one_ne_zero
  have h1 : pd i U = fun x => fderiv ℝ U x (Pi.single i 1) :=
    funext fun x => (hd x).lineDeriv_eq_fderiv
  refine ⟨h1, ?_, fun x => (hd x).lineDifferentiableAt.hasLineDerivAt⟩
  rw [h1]
  exact (hU.continuous_fderiv one_ne_zero).clm_apply continuous_const

def r3_e (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2, 0]

theorem r3_e_cont : Continuous r3_e := by
  refine continuous_pi fun i => ?_
  fin_cases i
  exacts [continuous_fst, continuous_snd, continuous_const]

theorem r3_slice {g : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hg : ContDiff ℝ 1 g) (j : Fin 3) :
    r3_C1 (fun p => g (r3_e p) j) (fun p => pd 0 (fun y => g y j) (r3_e p))
      (fun p => pd 1 (fun y => g y j) (r3_e p)) := by
  have hU : ContDiff ℝ 1 fun y => g y j := contDiff_pi.1 hg j
  refine ⟨hU.continuous.comp r3_e_cont, (r3_pd hU 0).2.1.comp r3_e_cont,
    (r3_pd hU 1).2.1.comp r3_e_cont, fun p => ?_, fun p => ?_⟩
  · refine HasDerivAt.congr_of_eventuallyEq ((r3_pd hU 0).2.2 (r3_e p))
      (Filter.Eventually.of_forall fun t => ?_)
    have h1 : r3_e (p + t • ((1 : ℝ), (0 : ℝ))) = r3_e p + t • Pi.single 0 1 := by
      ext i
      fin_cases i <;> simp [r3_e]
    exact congrArg (fun x => g x j) h1
  · refine HasDerivAt.congr_of_eventuallyEq ((r3_pd hU 1).2.2 (r3_e p))
      (Filter.Eventually.of_forall fun t => ?_)
    have h1 : r3_e (p + t • ((0 : ℝ), (1 : ℝ))) = r3_e p + t • Pi.single 1 1 := by
      ext i
      fin_cases i <;> simp [r3_e]
    exact congrArg (fun x => g x j) h1

/-- Part (A) of `main`, from `riesz_family`. -/
theorem partA : ∃ f : (Fin 3 → ℝ) → (Fin 3 → ℝ), Continuous f ∧ DivZero f ∧
    WeakDivZero Set.univ f ∧
    ¬ ∃ g : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ 1 g ∧ ∀ x, curl g x = f x := by
  obtain ⟨h, hh⟩ := r3_nopot
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => ![0, 0, h (x 0, x 1)]
  have cF : Continuous F := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [continuous_const, continuous_const,
      h.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1))]
  have key : ∀ x i, HasLineDerivAt ℝ (fun y => F y i) 0 x (Pi.single i 1) := by
    intro x i
    refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (0 : ℝ) (F x i))
      (Filter.Eventually.of_forall fun t => ?_)
    fin_cases i
    · rfl
    · rfl
    · show h ((x + t • (Pi.single 2 1 : Fin 3 → ℝ)) 0, (x + t • (Pi.single 2 1 : Fin 3 → ℝ)) 1)
        = h (x 0, x 1)
      simp
  refine ⟨F, cF, fun x => ⟨fun i => (key x i).lineDifferentiableAt,
    Finset.sum_eq_zero fun i _ => (key x i).lineDeriv⟩,
    ⟨cF.locallyIntegrable.locallyIntegrableOn _, fun φ hφ => ?_⟩, ?_⟩
  · have hφ1 : ContDiff ℝ 1 φ := by exact_mod_cast hφ.1 1
    have cFi : ∀ i, Continuous fun x => F x i := fun i => (continuous_apply i).comp cF
    have sp : ∀ i, HasCompactSupport (pd i φ) := fun i => by
      rw [(r3_pd hφ1 i).1]
      exact hφ.2.1.fderiv_apply ℝ _
    refine (integral_finsetSum (f := fun i x => F x i * pd i φ x) Finset.univ fun i _ => ((cFi i).mul
      (r3_pd hφ1 i).2.1).integrable_of_hasCompactSupport (sp i).mul_left).trans ?_
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ∫ x, F x i * pd i φ x = -∫ x, (0 : ℝ) * φ x :=
      r3_ibp (Pi.single i 1) (fun x => key x i) (r3_pd hφ1 i).2.2 (cFi i) continuous_const
        hφ1.continuous (r3_pd hφ1 i).2.1 hφ.2.1 (sp i)
    rw [h1]
    simp
  · rintro ⟨g, hg, hc⟩
    exact hh _ _ _ _ _ _ (r3_slice hg 1) (r3_slice hg 0) fun p => congrFun (hc (r3_e p)) 2

end R3

section W

/-- The homotopy operator with base point `0`: `g x = ∫₀¹ t f(t x) × x dt`. -/
noncomputable def homot (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∫ t in (0 : ℝ)..1, t • crossProduct (f (t • x)) x

section W1

theorem w1_pd_shift (u : (Fin 3 → ℝ) → ℝ) (a x : Fin 3 → ℝ) (i : Fin 3) :
    pd i (fun y => u (y + a)) x = pd i u (x + a) := by
  simp only [pd, lineDeriv, add_right_comm _ _ a]

theorem w1_curl_shift (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (a x : Fin 3 → ℝ) :
    curl (fun y => φ (y + a)) x = curl φ (x + a) := by
  simp only [curl, pd, lineDeriv, add_right_comm _ _ a]

theorem w1_pd_out (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (hx : x ∉ tsupport φ) (i : Fin 3) :
    pd i φ x = 0 := by
  have h1 : ∀ᶠ y in nhds x, φ y = 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have hc : Filter.Tendsto (fun t : ℝ => x + t • (Pi.single i 1 : Fin 3 → ℝ)) (nhds 0)
      (nhds x) := by
    have hcont : Continuous (fun t : ℝ => x + t • (Pi.single i 1 : Fin 3 → ℝ)) := by
      fun_prop
    simpa using hcont.tendsto 0
  have h2 : (fun t : ℝ => φ (x + t • (Pi.single i 1 : Fin 3 → ℝ))) =ᶠ[nhds 0]
      fun _ => (0 : ℝ) := hc.eventually h1
  simp only [pd, lineDeriv]
  rw [h2.deriv_eq]
  simp

theorem w1_test_shift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set (Fin 3 → ℝ)) (a : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → F) (hφ : IsTest Ω φ) :
    IsTest ((fun y => y + a) ⁻¹' Ω) (fun y => φ (y + a)) := by
  refine ⟨fun n => (hφ.1 n).comp (contDiff_id.add contDiff_const), ?_, ?_⟩
  · exact hφ.2.1.comp_homeomorph (Homeomorph.addRight a)
  · intro y hy
    have e : (fun y => φ (y + a)) = φ ∘ (Homeomorph.addRight a) := rfl
    rw [e, tsupport_comp_eq_preimage] at hy
    exact hφ.2.2 hy

theorem w1_loc_shift {E : Type} [NormedAddCommGroup E] (Ω : Set (Fin 3 → ℝ)) (hΩ : IsOpen Ω)
    (a : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → E) (hf : LocallyIntegrableOn f Ω) :
    LocallyIntegrableOn (fun y => f (y + a)) ((fun y => y + a) ⁻¹' Ω) := by
  have hΩ' : IsOpen ((fun y => y + a) ⁻¹' Ω) := hΩ.preimage (continuous_id.add continuous_const)
  rw [locallyIntegrableOn_iff hΩ'.isLocallyClosed]
  intro k hk hkc
  have h1 : IntegrableOn f ((fun y => y + a) '' k) :=
    (locallyIntegrableOn_iff hΩ.isLocallyClosed).1 hf _
      (by rintro _ ⟨y, hy, rfl⟩; exact hk hy)
      (hkc.image (continuous_id.add continuous_const))
  exact ((measurePreserving_add_right volume a).integrableOn_image
    (measurableEmbedding_addRight a)).1 h1

theorem w1_preim_cancel (Ω : Set (Fin 3 → ℝ)) (a : Fin 3 → ℝ) :
    (fun y => y + -a) ⁻¹' ((fun y => y + a) ⁻¹' Ω) = Ω := by
  ext y; simp

theorem shift_div (Ω : Set (Fin 3 → ℝ)) (hΩ : IsOpen Ω) (a : Fin 3 → ℝ)
    (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hf : WeakDivZero Ω f) :
    WeakDivZero ((fun y => y + a) ⁻¹' Ω) (fun y => f (y + a)) := by
  refine ⟨w1_loc_shift Ω hΩ a f hf.1, fun φ hφ => ?_⟩
  have ht := w1_test_shift _ (-a) φ hφ
  rw [w1_preim_cancel] at ht
  have h0 := hf.2 _ ht
  rw [← integral_add_right_eq_self _ a] at h0
  simp only [w1_pd_shift, add_neg_cancel_right] at h0
  exact h0

theorem shift_curl (Ω : Set (Fin 3 → ℝ)) (hΩ : IsOpen Ω) (a : Fin 3 → ℝ)
    (g f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (h : WeakCurl ((fun y => y + a) ⁻¹' Ω) g (fun y => f (y + a))) :
    WeakCurl Ω (fun y => g (y + -a)) f := by
  have hΩ' : IsOpen ((fun y => y + a) ⁻¹' Ω) := hΩ.preimage (continuous_id.add continuous_const)
  refine ⟨?_, fun φ hφ => ?_⟩
  · have := w1_loc_shift _ hΩ' (-a) g h.1
    rwa [w1_preim_cancel] at this
  · have e1 := h.2 _ (w1_test_shift Ω a φ hφ)
    simp only [w1_curl_shift] at e1
    rw [integral_add_right_eq_self (fun x => ∑ i, f x i * φ x i) a] at e1
    show ∫ x, ∑ i, g (x + -a) i * curl φ x i = _
    rw [← e1, ← integral_add_right_eq_self (fun x => ∑ i, g (x + -a) i * curl φ x i) a]
    simp only [add_neg_cancel_right]

theorem w1_div_congr (Ω : Set (Fin 3 → ℝ)) (hΩ : IsOpen Ω) (f f' : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (h : f' =ᵐ[volume.restrict Ω] f) (hf : WeakDivZero Ω f) : WeakDivZero Ω f' := by
  refine ⟨hf.1.congr h.symm, fun φ hφ => ?_⟩
  refine (integral_congr_ae ?_).trans (hf.2 φ hφ)
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).1 h] with x hx
  by_cases hxΩ : x ∈ Ω
  · simp only [hx hxΩ]
  · have hxt : x ∉ tsupport φ := fun h'' => hxΩ (hφ.2.2 h'')
    simp only [w1_pd_out φ x hxt, mul_zero]

theorem w1_curl_congr (Ω : Set (Fin 3 → ℝ)) (hΩ : IsOpen Ω) (g f f' : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (h : f' =ᵐ[volume.restrict Ω] f) (hg : WeakCurl Ω g f') : WeakCurl Ω g f := by
  refine ⟨hg.1, fun φ hφ => ?_⟩
  refine (hg.2 φ hφ).trans (integral_congr_ae ?_)
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).1 h] with x hx
  by_cases hxΩ : x ∈ Ω
  · simp only [hx hxΩ]
  · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h'' => hxΩ (hφ.2.2 h''))
    simp only [h0, Pi.zero_apply, mul_zero]

theorem w1_inv_loc : LocallyIntegrable (fun z : Fin 3 → ℝ => (‖z‖ ^ 2)⁻¹) := by
  refine locallyIntegrable_of_norm_le_rpow (μ := volume) (C := 1) (α := 2) (by simp)
    (by norm_num) (Filter.Eventually.of_forall fun z => ?_)
    ((measurable_norm.pow_const 2).inv).aestronglyMeasurable
  simp only [Real.rpow_neg (norm_nonneg z), Real.rpow_two, one_mul,
    Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg ‖z‖)), le_refl]

theorem w1_enorm_split (u : ℝ) (v : Fin 3 → ℝ) : ‖u * ‖v‖‖ₑ = ‖v‖ₑ * ‖u‖ₑ := by
  first
  | simp only [enorm_mul, enorm_norm, mul_comm]
  | rw [enorm_mul, enorm_norm, mul_comm]

theorem w1_inner_bound (c y : Fin 3 → ℝ) (r ρ : ℝ)
    (hρ : ∀ a ∈ Metric.ball c r, ‖y - a‖ ≤ ρ) :
    ∫⁻ a in Metric.ball c r, ‖(‖y - a‖ ^ 2)⁻¹‖ₑ ≤
      ∫⁻ z in Metric.closedBall (0 : Fin 3 → ℝ) ρ, ‖(‖z‖ ^ 2)⁻¹‖ₑ := by
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  conv_rhs => rw [← lintegral_add_right_eq_self _ (-y)]
  refine lintegral_mono fun a => ?_
  by_cases ha : a ∈ Metric.ball c r
  · have h1 : a + -y ∈ Metric.closedBall (0 : Fin 3 → ℝ) ρ := by
      rw [mem_closedBall_zero_iff, ← sub_eq_add_neg, norm_sub_rev]
      exact hρ a ha
    rw [Set.indicator_of_mem ha, Set.indicator_of_mem h1, ← sub_eq_add_neg, norm_sub_rev]
  · first
    | rw [Set.indicator_of_notMem ha]
    | rw [Set.indicator_of_not_mem ha]
    first
    | exact zero_le _
    | exact zero_le
    | exact bot_le

theorem good_base (Ω : Set (Fin 3 → ℝ)) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hm : StronglyMeasurable f) (hf : LocallyIntegrableOn f Ω) :
    ∃ a ∈ Ω, LocallyIntegrableOn (fun y => (‖y - a‖ ^ 2)⁻¹ * ‖f y‖) Ω := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ c hc
  set q : ℕ → (Fin 3 → ℝ) := TopologicalSpace.denseSeq (Fin 3 → ℝ) with hq
  have hmeasF : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      ‖(‖p.2 - p.1‖ ^ 2)⁻¹ * ‖f p.2‖‖ₑ) :=
    (((((measurable_snd.sub measurable_fst).norm).pow_const 2).inv).mul
      (hm.measurable.comp measurable_snd).norm).enorm
  have key : ∀ p : ℕ × ℕ, Metric.closedBall (q p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ Ω →
      ∀ᵐ a ∂(volume.restrict (Metric.ball c r)),
        ∫⁻ y in Metric.closedBall (q p.1) (1 / ((p.2 : ℝ) + 1)), ‖(‖y - a‖ ^ 2)⁻¹ * ‖f y‖‖ₑ < ⊤ := by
    intro p hp
    set B' := Metric.closedBall (q p.1) (1 / ((p.2 : ℝ) + 1)) with hB'
    set ρ : ℝ := 1 / ((p.2 : ℝ) + 1) + dist (q p.1) c + r with hρdef
    have hρ : ∀ y ∈ B', ∀ a ∈ Metric.ball c r, ‖y - a‖ ≤ ρ := by
      intro y hy a ha
      rw [← dist_eq_norm]
      have h1 : dist y (q p.1) ≤ 1 / ((p.2 : ℝ) + 1) := hy
      have h2 : dist c a < r := by rw [dist_comm]; exact ha
      calc dist y a ≤ dist y (q p.1) + dist (q p.1) c + dist c a := dist_triangle4 _ _ _ _
        _ ≤ ρ := by rw [hρdef]; linarith
    have hC : ∫⁻ z in Metric.closedBall (0 : Fin 3 → ℝ) ρ, ‖(‖z‖ ^ 2)⁻¹‖ₑ < ⊤ :=
      (w1_inv_loc.integrableOn_isCompact (isCompact_closedBall 0 ρ)).2
    have hfB : ∫⁻ y in B', ‖f y‖ₑ < ⊤ :=
      (hf.integrableOn_compact_subset hp (isCompact_closedBall _ _)).2
    refine ae_lt_top' ((hmeasF.lintegral_prod_right' (ν := volume.restrict B'))).aemeasurable ?_
    try dsimp only
    rw [lintegral_lintegral_swap]
    swap
    · exact hmeasF.aemeasurable
    refine (lt_of_le_of_lt (b := ∫⁻ y in B', ‖f y‖ₑ *
      ∫⁻ z in Metric.closedBall (0 : Fin 3 → ℝ) ρ, ‖(‖z‖ ^ 2)⁻¹‖ₑ) (c := ⊤) ?_ ?_).ne
    · refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun y hy => ?_
      simp only [w1_enorm_split]
      rw [lintegral_const_mul _ (show Measurable fun a : Fin 3 → ℝ => ‖(‖y - a‖ ^ 2)⁻¹‖ₑ from
        (((measurable_const.sub measurable_id).norm.pow_const 2).inv).enorm)]
      first
      | exact mul_le_mul' le_rfl (w1_inner_bound c y r ρ (hρ y hy))
      | exact mul_le_mul_left' (w1_inner_bound c y r ρ (hρ y hy)) _
    · rw [lintegral_mul_const _ hm.measurable.enorm]
      exact ENNReal.mul_lt_top hfB hC
  have hall : ∀ᵐ a ∂(volume.restrict (Metric.ball c r)), ∀ p : ℕ × ℕ,
      Metric.closedBall (q p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ Ω →
        ∫⁻ y in Metric.closedBall (q p.1) (1 / ((p.2 : ℝ) + 1)), ‖(‖y - a‖ ^ 2)⁻¹ * ‖f y‖‖ₑ < ⊤ := by
    rw [ae_all_iff]
    intro p
    by_cases hp : Metric.closedBall (q p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ Ω
    · filter_upwards [key p hp] with a ha _ using ha
    · exact Filter.Eventually.of_forall fun a h => absurd h hp
  have hin : ∀ᵐ a ∂(volume.restrict (Metric.ball c r)), a ∈ Metric.ball c r :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hpos : volume.restrict (Metric.ball c r) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (Metric.measure_ball_pos volume c hr).ne'
  haveI : (ae (volume.restrict (Metric.ball c r))).NeBot := ae_neBot.2 hpos
  obtain ⟨a, ha1, ha2⟩ := (hall.and hin).exists
  refine ⟨a, hrΩ ha2, fun x hx => ?_⟩
  obtain ⟨e, he, heΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < e / 3 by positivity)
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨j, hj⟩ : ∃ j, dist x (q j) < 1 / ((n : ℝ) + 1) := by
    first
    | exact (TopologicalSpace.denseRange_denseSeq (Fin 3 → ℝ)).exists_dist_lt x hn0
    | exact Metric.denseRange_iff.1 (TopologicalSpace.denseRange_denseSeq (Fin 3 → ℝ)) x _ hn0
  have hsub : Metric.closedBall (q j) (1 / ((n : ℝ) + 1)) ⊆ Ω := by
    intro y hy
    apply heΩ
    have h1 : dist y (q j) ≤ 1 / ((n : ℝ) + 1) := hy
    rw [Metric.mem_ball]
    calc dist y x ≤ dist y (q j) + dist (q j) x := dist_triangle _ _ _
      _ < e := by rw [dist_comm (q j)]; linarith
  have hfin := ha1 (j, n) hsub
  refine ⟨Metric.ball (q j) (1 / ((n : ℝ) + 1)),
    mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball]; exact hj)),
    ⟨((((measurable_id.sub_const a).norm.pow_const 2).inv).mul hm.measurable.norm).aestronglyMeasurable, ?_⟩⟩
  exact lt_of_le_of_lt (lintegral_mono_set Metric.ball_subset_closedBall) hfin

theorem w1_r1_of_r2 (Ω : Set (Fin 3 → ℝ)) (hΩ : IsOpen Ω) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hm : StronglyMeasurable f) (hf : LocallyIntegrableOn f Ω)
    (hr2 : LocallyIntegrableOn (fun y => (‖y‖ ^ 2)⁻¹ * ‖f y‖) Ω) :
    LocallyIntegrableOn (fun y => ‖y‖⁻¹ * ‖f y‖) Ω := by
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed] at hf hr2 ⊢
  intro k hk hkc
  have hsum : IntegrableOn (fun y => (‖y‖ ^ 2)⁻¹ * ‖f y‖ + ‖f y‖) k :=
    Integrable.add (hr2 k hk hkc) (Integrable.norm (hf k hk hkc))
  refine hsum.mono' ((measurable_norm.inv.mul hm.measurable.norm).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  have hF : 0 ≤ ‖f y‖ := norm_nonneg _
  have hn : 0 ≤ ‖y‖ := norm_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hn) hF)]
  have key : ‖y‖⁻¹ ≤ (‖y‖ ^ 2)⁻¹ + 1 := by
    rcases hn.eq_or_lt with h | h
    · rw [← h]; simp
    · rcases le_or_gt ‖y‖ 1 with h1 | h1
      · have : ‖y‖⁻¹ ≤ (‖y‖ ^ 2)⁻¹ := by
          rw [inv_le_inv₀ h (pow_pos h 2)]
          nlinarith
        linarith
      · have : ‖y‖⁻¹ ≤ 1 := by
          first
          | exact inv_le_one_of_one_le₀ h1.le
          | exact inv_le_one h1.le
        have : 0 ≤ (‖y‖ ^ 2)⁻¹ := by positivity
        linarith
  have := mul_le_mul_of_nonneg_right key hF
  linarith

theorem w1_cross_le (u v : Fin 3 → ℝ) : ‖crossProduct u v‖ ≤ 2 * (‖u‖ * ‖v‖) := by
  have hu : ∀ i, |u i| ≤ ‖u‖ := fun i => by simpa using norm_le_pi_norm u i
  have hv : ∀ i, |v i| ≤ ‖v‖ := fun i => by simpa using norm_le_pi_norm v i
  have hb : ∀ i j k l : Fin 3, |u i * v j - u k * v l| ≤ 2 * (‖u‖ * ‖v‖) := by
    intro i j k l
    have h1 : |u i * v j - u k * v l| ≤ |u i| * |v j| + |u k| * |v l| := by
      simpa [abs_mul] using norm_sub_le (u i * v j) (u k * v l)
    have h2 : |u i| * |v j| ≤ ‖u‖ * ‖v‖ :=
      mul_le_mul (hu i) (hv j) (abs_nonneg _) (norm_nonneg _)
    have h3 : |u k| * |v l| ≤ ‖u‖ * ‖v‖ :=
      mul_le_mul (hu k) (hv l) (abs_nonneg _) (norm_nonneg _)
    linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [cross_apply, Real.norm_eq_abs]
  fin_cases k
  · exact hb 1 2 2 1
  · exact hb 2 0 0 2
  · exact hb 0 1 1 0

theorem w1_cross_cont :
    Continuous (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => crossProduct q.1 q.2) := by
  have e : (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => crossProduct q.1 q.2) = fun q =>
      ![q.1 1 * q.2 2 - q.1 2 * q.2 1, q.1 2 * q.2 0 - q.1 0 * q.2 2,
        q.1 0 * q.2 1 - q.1 1 * q.2 0] := by
    funext q; exact cross_apply _ _
  rw [e]
  refine continuous_pi fun k => ?_
  fin_cases k
  · first
    | exact ((continuous_apply 1).comp continuous_fst).mul ((continuous_apply 2).comp continuous_snd)
        |>.sub (((continuous_apply 2).comp continuous_fst).mul ((continuous_apply 1).comp continuous_snd))
    | (simp; fun_prop)
  · first
    | exact ((continuous_apply 2).comp continuous_fst).mul ((continuous_apply 0).comp continuous_snd)
        |>.sub (((continuous_apply 0).comp continuous_fst).mul ((continuous_apply 2).comp continuous_snd))
    | (simp; fun_prop)
  · first
    | exact ((continuous_apply 0).comp continuous_fst).mul ((continuous_apply 1).comp continuous_snd)
        |>.sub (((continuous_apply 1).comp continuous_fst).mul ((continuous_apply 0).comp continuous_snd))
    | (simp; fun_prop)

theorem w1_real_bound (R t u F : ℝ) (ht : 0 < t) (hu : 0 ≤ u) (huR : u ≤ R) (hF : 0 ≤ F) :
    t * u * F ≤ R ^ 3 * t ^ 3 * ((t * u) ^ 2)⁻¹ * F := by
  rcases hu.eq_or_lt with h | hu'
  · rw [← h]; simp
  · have htn := ht.ne'
    have hun := hu'.ne'
    have h3 : u ^ 3 ≤ R ^ 3 := by
      first
      | exact pow_le_pow_left₀ hu huR 3
      | exact pow_le_pow_left hu huR 3
    have h1 : u ≤ R ^ 3 / u ^ 2 := by
      rw [le_div_iff₀ (pow_pos hu' 2)]
      nlinarith
    have e : R ^ 3 * t ^ 3 * ((t * u) ^ 2)⁻¹ * F = (R ^ 3 / u ^ 2) * (t * F) := by
      field_simp <;> ring
    rw [e]
    calc t * u * F = u * (t * F) := by ring
      _ ≤ (R ^ 3 / u ^ 2) * (t * F) := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- W1: the Tonelli bound behind `homot` (substitute `y = t x`). -/
theorem homot_int (Ω : Set (Fin 3 → ℝ)) (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    (h0 : (0 : Fin 3 → ℝ) ∈ Ω) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hm : StronglyMeasurable f)
    (hf : LocallyIntegrableOn f Ω)
    (hr : LocallyIntegrableOn (fun y => ‖y‖⁻¹ * ‖f y‖) Ω)
    (hr2 : LocallyIntegrableOn (fun y => (‖y‖ ^ 2)⁻¹ * ‖f y‖) Ω) (K : Set (Fin 3 → ℝ))
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    IntegrableOn (fun p : ℝ × (Fin 3 → ℝ) => p.1 * ‖p.2‖ * ‖f (p.1 • p.2)‖)
      (Set.Ioc 0 1 ×ˢ K) := by
  set Ks : Set (Fin 3 → ℝ) := (fun p : ℝ × (Fin 3 → ℝ) => p.1 • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ K)
    with hKs
  have hKsc : IsCompact Ks := (isCompact_Icc.prod hK).image (continuous_fst.smul continuous_snd)
  have hKsΩ : Ks ⊆ Ω := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact hc.smul_mem_of_zero_mem h0 (hKΩ hx) ht
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hC : ∫⁻ y in Ks, ‖(‖y‖ ^ 2)⁻¹ * ‖f y‖‖ₑ < ⊤ :=
    (hr2.integrableOn_compact_subset hKsΩ hKsc).2
  have hmeasG : Measurable (fun p : ℝ × (Fin 3 → ℝ) => p.1 * ‖p.2‖ * ‖f (p.1 • p.2)‖) :=
    (measurable_fst.mul measurable_snd.norm).mul
      (hm.measurable.comp (measurable_fst.smul measurable_snd)).norm
  have hmeash : Measurable (fun y : Fin 3 → ℝ => ‖(‖y‖ ^ 2)⁻¹ * ‖f y‖‖ₑ) :=
    (((measurable_norm.pow_const 2).inv).mul hm.measurable.norm).enorm
  have hmeasI : Measurable (Ks.indicator fun y : Fin 3 → ℝ => ‖(‖y‖ ^ 2)⁻¹ * ‖f y‖‖ₑ) :=
    hmeash.indicator hKsc.isClosed.measurableSet
  have hd : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hinner : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∫⁻ x in K, ‖t * ‖x‖ * ‖f (t • x)‖‖ₑ ≤
      ENNReal.ofReal (|R| ^ 3) * ∫⁻ y in Ks, ‖(‖y‖ ^ 2)⁻¹ * ‖f y‖‖ₑ := by
    intro t ht
    have h1 : ∫⁻ x in K, ‖t * ‖x‖ * ‖f (t • x)‖‖ₑ ≤ ∫⁻ x, ENNReal.ofReal (|R| ^ 3 * t ^ 3) *
        Ks.indicator (fun y => ‖(‖y‖ ^ 2)⁻¹ * ‖f y‖‖ₑ) (t • x) := by
      rw [← lintegral_indicator hK.measurableSet]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ K
      · have hmem : t • x ∈ Ks := ⟨(t, x), ⟨Set.Ioc_subset_Icc_self ht, hx⟩, rfl⟩
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hmem]
        have hnn1 : 0 ≤ t * ‖x‖ * ‖f (t • x)‖ :=
          mul_nonneg (mul_nonneg ht.1.le (norm_nonneg _)) (norm_nonneg _)
        have hnn2 : 0 ≤ (‖t • x‖ ^ 2)⁻¹ * ‖f (t • x)‖ := by positivity
        rw [Real.enorm_of_nonneg hnn1, Real.enorm_of_nonneg hnn2,
          ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (abs_nonneg R) 3) (pow_nonneg ht.1.le 3))]
        apply ENNReal.ofReal_le_ofReal
        rw [norm_smul, Real.norm_of_nonneg ht.1.le, ← mul_assoc]
        exact w1_real_bound |R| t ‖x‖ ‖f (t • x)‖ ht.1 (norm_nonneg _)
          ((hR x hx).trans (le_abs_self R)) (norm_nonneg _)
      · first
        | rw [Set.indicator_of_notMem hx]
        | rw [Set.indicator_of_not_mem hx]
        first
    | exact zero_le _
    | exact zero_le
    | exact bot_le
    have h2 : ∫⁻ x, ENNReal.ofReal (|R| ^ 3 * t ^ 3) *
        Ks.indicator (fun y => ‖(‖y‖ ^ 2)⁻¹ * ‖f y‖‖ₑ) (t • x) =
        ENNReal.ofReal (|R| ^ 3) * ∫⁻ y in Ks, ‖(‖y‖ ^ 2)⁻¹ * ‖f y‖‖ₑ := by
      rw [lintegral_const_mul _ (show Measurable fun x : Fin 3 → ℝ =>
        Ks.indicator (fun y => ‖(‖y‖ ^ 2)⁻¹ * ‖f y‖‖ₑ) (t • x) from
          hmeasI.comp (measurable_const_smul t))]
      have e1 : ∫⁻ x, Ks.indicator (fun y => ‖(‖y‖ ^ 2)⁻¹ * ‖f y‖‖ₑ) (t • x) =
          ENNReal.ofReal |(t ^ 3)⁻¹| * ∫⁻ y in Ks, ‖(‖y‖ ^ 2)⁻¹ * ‖f y‖‖ₑ := by
        have e2 := lintegral_map hmeasI (measurable_const_smul t) (μ := volume)
        rw [Measure.map_addHaar_smul (μ := volume) ht.1.ne', lintegral_smul_measure, hd,
          lintegral_indicator hKsc.isClosed.measurableSet, smul_eq_mul] at e2
        exact e2.symm
      rw [e1, ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (abs_nonneg R) 3) (pow_nonneg ht.1.le 3))]
      congr 2
      rw [abs_of_pos (inv_pos.2 (pow_pos ht.1 3)), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 3 ht.1.ne'), mul_one]
    exact h1.trans h2.le
  refine ⟨hmeasG.aestronglyMeasurable, ?_⟩
  show ∫⁻ p in Set.Ioc 0 1 ×ˢ K, ‖p.1 * ‖p.2‖ * ‖f (p.1 • p.2)‖‖ₑ < ⊤
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeasG.enorm.aemeasurable]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc hinner) ?_
  rw [setLIntegral_const, Real.volume_Ioc]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC) ENNReal.ofReal_lt_top

/-- W1: `homot f` is locally integrable. -/
theorem homot_loc (Ω : Set (Fin 3 → ℝ)) (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    (h0 : (0 : Fin 3 → ℝ) ∈ Ω) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hm : StronglyMeasurable f)
    (hf : LocallyIntegrableOn f Ω)
    (hr : LocallyIntegrableOn (fun y => ‖y‖⁻¹ * ‖f y‖) Ω)
    (hr2 : LocallyIntegrableOn (fun y => (‖y‖ ^ 2)⁻¹ * ‖f y‖) Ω) :
    LocallyIntegrableOn (homot f) Ω := by
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  intro K hKΩ hK
  have hI := homot_int Ω hΩ hc h0 f hm hf hr hr2 K hK hKΩ
  have hmeas : Measurable (fun p : ℝ × (Fin 3 → ℝ) => p.1 • crossProduct (f (p.1 • p.2)) p.2) := by
    have hc2 : Continuous (fun z : ℝ × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) =>
        z.1 • crossProduct z.2.1 z.2.2) :=
      continuous_fst.smul (w1_cross_cont.comp continuous_snd)
    exact hc2.measurable.comp (measurable_fst.prodMk
      ((hm.measurable.comp (measurable_fst.smul measurable_snd)).prodMk measurable_snd))
  have hG : Integrable (fun p : ℝ × (Fin 3 → ℝ) => p.1 • crossProduct (f (p.1 • p.2)) p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (hI.const_mul 2).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hK.measurableSet)] with p hp
    have ht : 0 ≤ p.1 := hp.1.1.le
    rw [norm_smul, Real.norm_of_nonneg ht]
    have := w1_cross_le (f (p.1 • p.2)) p.2
    calc p.1 * ‖crossProduct (f (p.1 • p.2)) p.2‖ ≤ p.1 * (2 * (‖f (p.1 • p.2)‖ * ‖p.2‖)) :=
          mul_le_mul_of_nonneg_left this ht
      _ = 2 * (p.1 * ‖p.2‖ * ‖f (p.1 • p.2)‖) := by ring
  have e : homot f = fun x => ∫ t in Set.Ioc (0 : ℝ) 1, t • crossProduct (f (t • x)) x := by
    funext x
    exact intervalIntegral.integral_of_le zero_le_one
  rw [e]
  exact hG.integral_prod_right

end W1

/-! W2 (T6): proof of `weak_poincare`. Paper: PROOF_W.md / PROOF_B2.md route 2, t-version.
For `t ∈ (0,1]` put `u = t⁻¹`. After `x = u y`,
`∫ g · curl φ` becomes `∫₀¹ ∫ f(y) · u³ (y × curl φ(u y)) dy dt`, and pointwise
`u³ (y × curl φ(u y)) = ∇_y (u² y · φ(u y)) + ∂_t (t⁻¹ φ(t⁻¹ y))`.
The gradient term integrates to zero (weak divergence), the `t`-derivative integrates
to `φ(y) - ε⁻¹ φ(ε⁻¹ y)` on `[ε, 1]`, and the last term tends to zero. -/

section W2

open Set Filter Topology

noncomputable def w2D (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) (k i : Fin 3) : ℝ :=
  fderiv ℝ φ z (Pi.single k 1) i

noncomputable def w2psi (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (u : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  u ^ 2 * ∑ j, y j * φ (u • y) j

noncomputable def w2gA (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (u : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  u ^ 2 * (φ (u • y) i + u * ∑ j, y j * w2D φ (u • y) i j)

noncomputable def w2gB (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (u : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  -(u ^ 2) * φ (u • y) i - u ^ 3 * ∑ k, y k * w2D φ (u • y) k i

theorem w2_pd {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : Differentiable ℝ φ) (i j : Fin 3)
    (z : Fin 3 → ℝ) : pd i (fun y => φ y j) z = w2D φ z i j := by
  have h : HasFDerivAt (fun y => φ y j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp (fderiv ℝ φ z)) z :=
    (hasFDerivAt_pi'.1 (hφ z).hasFDerivAt) j
  unfold pd
  rw [h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv]
  rfl

theorem w2_curl {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : Differentiable ℝ φ) (z : Fin 3 → ℝ) :
    curl φ z = ![w2D φ z 1 2 - w2D φ z 2 1, w2D φ z 2 0 - w2D φ z 0 2,
      w2D φ z 0 1 - w2D φ z 1 0] := by
  simp only [curl, w2_pd hφ]

theorem w2_lin (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (w : Fin 3 → ℝ) (i : Fin 3) :
    L w i = ∑ k, w k * L (Pi.single k 1) i := by
  have hw : w = ∑ k, w k • (Pi.single k (1 : ℝ) : Fin 3 → ℝ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp [map_sum, Finset.sum_apply]

theorem w2_D_cont {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : ContDiff ℝ 1 φ) (k i : Fin 3) :
    Continuous fun z => w2D φ z k i :=
  (continuous_apply i).comp
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

theorem w2_D_zero {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ} (hz : z ∉ tsupport φ)
    (k i : Fin 3) : w2D φ z k i = 0 := by
  have h : fderiv ℝ φ z = 0 := by
    by_contra hne
    exact hz (support_fderiv_subset ℝ (Function.mem_support.2 hne))
  simp [w2D, h]

theorem w2_curl_zero {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : Differentiable ℝ φ)
    {z : Fin 3 → ℝ} (hz : z ∉ tsupport φ) : curl φ z = 0 := by
  rw [w2_curl hφ]
  simp [w2_D_zero hz]

theorem w2_dot_le (a b : Fin 3 → ℝ) : |∑ i, a i * b i| ≤ 3 * (‖a‖ * ‖b‖) := by
  have h : ∀ i, |a i * b i| ≤ ‖a‖ * ‖b‖ := by
    intro i
    rw [abs_mul]
    exact mul_le_mul (by simpa using norm_le_pi_norm a i) (by simpa using norm_le_pi_norm b i)
      (abs_nonneg _) (norm_nonneg _)
  calc |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun i _ => h i
    _ = 3 * (‖a‖ * ‖b‖) := by simp

theorem w2_cross_le (a b : Fin 3 → ℝ) : ‖crossProduct a b‖ ≤ 2 * (‖a‖ * ‖b‖) := by
  have ha : ∀ i, |a i| ≤ ‖a‖ := fun i => by simpa using norm_le_pi_norm a i
  have hb : ∀ i, |b i| ≤ ‖b‖ := fun i => by simpa using norm_le_pi_norm b i
  have key : ∀ i j k l : Fin 3, |a i * b j - a k * b l| ≤ 2 * (‖a‖ * ‖b‖) := by
    intro i j k l
    have h1 : |a i * b j| ≤ ‖a‖ * ‖b‖ := by
      rw [abs_mul]; exact mul_le_mul (ha i) (hb j) (abs_nonneg _) (norm_nonneg _)
    have h2 : |a k * b l| ≤ ‖a‖ * ‖b‖ := by
      rw [abs_mul]; exact mul_le_mul (ha k) (hb l) (abs_nonneg _) (norm_nonneg _)
    calc |a i * b j - a k * b l| ≤ |a i * b j| + |a k * b l| := abs_sub _ _
      _ ≤ 2 * (‖a‖ * ‖b‖) := by linarith
  have hnn : 0 ≤ 2 * (‖a‖ * ‖b‖) := by positivity
  refine (pi_norm_le_iff_of_nonneg hnn).2 fun i => ?_
  rw [Real.norm_eq_abs, cross_apply]
  fin_cases i
  · exact key 1 2 2 1
  · exact key 2 0 0 2
  · exact key 0 1 1 0

theorem w2_cross_cont : Continuous fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => crossProduct q.1 q.2 := by
  have h : (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => crossProduct q.1 q.2) = fun q =>
      ![q.1 1 * q.2 2 - q.1 2 * q.2 1, q.1 2 * q.2 0 - q.1 0 * q.2 2,
        q.1 0 * q.2 1 - q.1 1 * q.2 0] := funext fun q => cross_apply _ _
  rw [h]
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Matrix.cons_val_zero]; fun_prop
  · simp only [Matrix.cons_val_one, Matrix.head_cons]; fun_prop
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; fun_prop

theorem w2_triple (a b c : Fin 3 → ℝ) :
    ∑ i, c i * crossProduct a b i = ∑ i, a i * crossProduct b c i := by
  simp only [cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

theorem w2_alg (a : Fin 3 → Fin 3 → ℝ) (v y w : Fin 3 → ℝ) (u : ℝ) :
    ∑ i, v i * (u ^ 3 * crossProduct y ![a 1 2 - a 2 1, a 2 0 - a 0 2, a 0 1 - a 1 0] i) =
      ∑ i, v i * (u ^ 2 * (w i + u * ∑ j, y j * a i j)) +
      ∑ i, v i * (-(u ^ 2) * w i - u ^ 3 * ∑ k, y k * a k i) := by
  simp only [cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

theorem w2_hasDeriv_Psi {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : Differentiable ℝ φ)
    (y : Fin 3 → ℝ) (i : Fin 3) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s => s⁻¹ * φ (s⁻¹ • y) i) (w2gB φ t⁻¹ y i) t := by
  have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
  have h2 : HasDerivAt (fun s : ℝ => s⁻¹ • y) ((-(t ^ 2)⁻¹) • y) t := h1.smul_const y
  have h3 : HasDerivAt (fun s : ℝ => φ (s⁻¹ • y)) (fderiv ℝ φ (t⁻¹ • y) ((-(t ^ 2)⁻¹) • y)) t :=
    (hφ (t⁻¹ • y)).hasFDerivAt.comp_hasDerivAt t h2
  have h4 : HasDerivAt (fun s : ℝ => φ (s⁻¹ • y) i)
      (fderiv ℝ φ (t⁻¹ • y) ((-(t ^ 2)⁻¹) • y) i) t := (hasDerivAt_pi.1 h3) i
  have h5 := h1.mul h4
  have e : -(t ^ 2)⁻¹ * φ (t⁻¹ • y) i + t⁻¹ * fderiv ℝ φ (t⁻¹ • y) ((-(t ^ 2)⁻¹) • y) i =
      w2gB φ t⁻¹ y i := by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, w2_lin (fderiv ℝ φ (t⁻¹ • y)) y i]
    simp only [w2gB, w2D]
    ring
  rw [← e]
  exact h5

theorem w2_pd_psi {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : Differentiable ℝ φ) (u : ℝ) (i : Fin 3)
    (y : Fin 3 → ℝ) : pd i (w2psi φ u) y = w2gA φ u y i := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 3)), HasDerivAt
      (fun s : ℝ => (y + s • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) j *
        φ (u • (y + s • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))) j)
      ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j * φ (u • y) j + y j * (u * w2D φ (u • y) i j)) 0 := by
    intro j _
    have h1 : HasDerivAt (fun s : ℝ => (y + s • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) j)
        ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j)).const_add
        (y j)
      simpa using this
    have hu : HasDerivAt (fun s : ℝ => u • (y + s • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
        (u • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) 0 := by
      have h0 := (((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single i (1 : ℝ) : Fin 3 → ℝ)).const_add y).const_smul u
      rw [one_smul] at h0
      exact h0
    have h3 := (hφ (u • y)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hu (by simp)
    have h4 := (hasDerivAt_pi.1 h3) j
    have h2 : HasDerivAt (fun s : ℝ => φ (u • (y + s • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))) j)
        (u * w2D φ (u • y) i j) 0 := by
      exact h4.congr_deriv (by simp [w2D, map_smul])
    have h5 := h1.mul h2
    exact h5.congr_deriv (by simp)
  have hs := (HasDerivAt.fun_sum hterm).const_mul (u ^ 2)
  have hl : HasLineDerivAt ℝ (w2psi φ u) (w2gA φ u y i) y (Pi.single i (1 : ℝ)) := by
    unfold HasLineDerivAt
    have hsum1 : ∑ j, (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j * φ (u • y) j = φ (u • y) i := by
      simp [Pi.single_apply]
    have e : u ^ 2 * ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j * φ (u • y) j + y j * (u * w2D φ (u • y) i j)) =
        w2gA φ u y i := by
      rw [Finset.sum_add_distrib, hsum1]
      unfold w2gA
      rw [Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← e]
    exact hs
  unfold pd
  exact hl.lineDeriv

theorem w2_gA_cont {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : ContDiff ℝ 1 φ) (u : ℝ) :
    Continuous fun y => fun i => w2gA φ u y i := by
  have hc : Continuous φ := hφ.continuous
  refine continuous_pi fun i => ?_
  unfold w2gA
  have hD : ∀ k l : Fin 3, Continuous fun y : Fin 3 → ℝ => w2D φ (u • y) k l :=
    fun k l => (w2_D_cont hφ k l).comp (continuous_const_smul u)
  have hφi : Continuous fun y : Fin 3 → ℝ => φ (u • y) i :=
    (continuous_apply i).comp (hc.comp (continuous_const_smul u))
  refine continuous_const.mul (hφi.add (continuous_const.mul ?_))
  exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul (hD i j)

theorem w2_gB_cont {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : ContDiff ℝ 1 φ) (i : Fin 3) :
    Continuous fun q : ℝ × (Fin 3 → ℝ) => w2gB φ q.1 q.2 i := by
  have hc : Continuous φ := hφ.continuous
  unfold w2gB
  have hz : Continuous fun q : ℝ × (Fin 3 → ℝ) => q.1 • q.2 := continuous_smul
  have hD : ∀ k : Fin 3, Continuous fun q : ℝ × (Fin 3 → ℝ) => w2D φ (q.1 • q.2) k i :=
    fun k => (w2_D_cont hφ k i).comp hz
  have hφi : Continuous fun q : ℝ × (Fin 3 → ℝ) => φ (q.1 • q.2) i :=
    (continuous_apply i).comp (hc.comp hz)
  refine ((continuous_fst.pow 2).neg.mul hφi).sub ((continuous_fst.pow 3).mul ?_)
  exact continuous_finset_sum _ fun k _ =>
    ((continuous_apply k).comp continuous_snd).mul (hD k)

theorem w2_gA_zero {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {u : ℝ} {y : Fin 3 → ℝ}
    (hy : u • y ∉ tsupport φ) (i : Fin 3) : w2gA φ u y i = 0 := by
  simp [w2gA, w2_D_zero hy, image_eq_zero_of_notMem_tsupport hy]

theorem w2_gB_zero {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {u : ℝ} {y : Fin 3 → ℝ}
    (hy : u • y ∉ tsupport φ) (i : Fin 3) : w2gB φ u y i = 0 := by
  simp [w2gB, w2_D_zero hy, image_eq_zero_of_notMem_tsupport hy]

theorem w2_pre {Ω : Set (Fin 3 → ℝ)} (hc : Convex ℝ Ω) (h0 : (0 : Fin 3 → ℝ) ∈ Ω)
    {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : IsTest Ω φ) {u : ℝ} (hu : 1 ≤ u) :
    IsCompact ((fun y => u • y) ⁻¹' tsupport φ) ∧ IsClosed ((fun y => u • y) ⁻¹' tsupport φ) ∧
      (fun y => u • y) ⁻¹' tsupport φ ⊆ Ω := by
  have hu0 : u ≠ 0 := (zero_lt_one.trans_le hu).ne'
  have hcl : IsClosed ((fun y => u • y) ⁻¹' tsupport φ) :=
    IsClosed.preimage (continuous_const_smul u) (isClosed_tsupport φ)
  have hsub : (fun y => u • y) ⁻¹' tsupport φ ⊆ (fun z => u⁻¹ • z) '' tsupport φ := by
    intro y hy
    exact ⟨u • y, hy, by simp [smul_smul, inv_mul_cancel₀ hu0]⟩
  have hcpt : IsCompact ((fun z => u⁻¹ • z) '' tsupport φ) :=
    (show IsCompact (tsupport φ) from hφ.2.1).image (continuous_const_smul u⁻¹)
  refine ⟨hcpt.of_isClosed_subset hcl hsub, hcl, ?_⟩
  intro y hy
  have h1 : u • y ∈ Ω := hφ.2.2 hy
  have h2 : u⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.2 (zero_le_one.trans hu), inv_le_one_of_one_le₀ hu⟩
  have h3 := hc.smul_mem_of_zero_mem h0 h1 h2
  simpa [smul_smul, inv_mul_cancel₀ hu0] using h3

theorem w2_psi_test {Ω : Set (Fin 3 → ℝ)} (hc : Convex ℝ Ω) (h0 : (0 : Fin 3 → ℝ) ∈ Ω)
    {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : IsTest Ω φ) {u : ℝ} (hu : 1 ≤ u) :
    IsTest Ω (w2psi φ u) := by
  obtain ⟨hcpt, hcl, hsub⟩ := w2_pre hc h0 hφ hu
  have hsupp : tsupport (w2psi φ u) ⊆ (fun y => u • y) ⁻¹' tsupport φ := by
    refine closure_minimal ?_ hcl
    intro y hy
    by_contra hny
    apply hy
    simp [w2psi, image_eq_zero_of_notMem_tsupport hny]
  refine ⟨fun n => ?_, hcpt.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hsub⟩
  have hφn : ContDiff ℝ n φ := hφ.1 n
  have hcomp : ContDiff ℝ n (fun y : Fin 3 → ℝ => φ (u • y)) := hφn.comp (contDiff_const_smul u)
  unfold w2psi
  exact contDiff_const.mul (ContDiff.sum fun j _ =>
    (contDiff_pi.1 contDiff_id j).mul (contDiff_pi.1 hcomp j))

theorem w2_int {Ω : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf : LocallyIntegrableOn f Ω) {g : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hg : Continuous g)
    {L : Set (Fin 3 → ℝ)} (hL : IsCompact L) (hLΩ : L ⊆ Ω) (hg0 : ∀ y, y ∉ L → g y = 0) :
    Integrable (fun y => ∑ i, f y i * g y i) := by
  have hfL : IntegrableOn f L := hf.integrableOn_compact_subset hLΩ hL
  have hon : IntegrableOn (fun y => ∑ i, f y i * g y i) L := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hfi : IntegrableOn (fun y => f y i) L :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).integrable_comp hfL
    exact hfi.mul_continuousOn ((continuous_apply i).comp hg).continuousOn hL
  refine hon.integrable_of_forall_notMem_eq_zero fun y hy => ?_
  simp [hg0 y hy]

theorem w2_star {Ω : Set (Fin 3 → ℝ)} (hc : Convex ℝ Ω) (h0 : (0 : Fin 3 → ℝ) ∈ Ω)
    {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : IsTest Ω φ) :
    ∃ K' : Set (Fin 3 → ℝ), IsCompact K' ∧ K' ⊆ Ω ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ tsupport φ, t • x ∈ K') := by
  refine ⟨(fun p : ℝ × (Fin 3 → ℝ) => p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ tsupport φ), ?_, ?_, ?_⟩
  · exact (isCompact_Icc.prod (show IsCompact (tsupport φ) from hφ.2.1)).image continuous_smul
  · rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact hc.smul_mem_of_zero_mem h0 (hφ.2.2 hp2) hp1
  · intro t ht x hx
    exact ⟨(t, x), ⟨ht, hx⟩, rfl⟩

theorem w2_notin {K' : Set (Fin 3 → ℝ)} {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hK' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ tsupport φ, t • x ∈ K') {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    {y : Fin 3 → ℝ} (hy : y ∉ K') : t⁻¹ • y ∉ tsupport φ := by
  intro h
  apply hy
  have := hK' t ⟨ht.1.le, ht.2⟩ _ h
  simpa [smul_smul, mul_inv_cancel₀ ht.1.ne'] using this

theorem w2_inner {Ω : Set (Fin 3 → ℝ)} (hc : Convex ℝ Ω) (h0 : (0 : Fin 3 → ℝ) ∈ Ω)
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hf : WeakDivZero Ω f)
    {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : IsTest Ω φ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫ x, ∑ i, curl φ x i * (t • crossProduct (f (t • x)) x) i =
      ∫ y, ∑ i, f y i * w2gB φ t⁻¹ y i := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have hu : 1 ≤ t⁻¹ := one_le_inv₀ ht.1 |>.2 ht.2
  have hφ1 : ContDiff ℝ 1 φ := by exact_mod_cast hφ.1 1
  have hd : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
  set u : ℝ := t⁻¹ with hudef
  set Q : (Fin 3 → ℝ) → ℝ := fun y => ∑ i, curl φ (u • y) i * (t • crossProduct (f y) (u • y)) i
    with hQ
  have e1 : (fun x => ∑ i, curl φ x i * (t • crossProduct (f (t • x)) x) i) =
      fun x => Q (t • x) := by
    funext x
    simp only [hQ, hudef, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  have e2 : ∫ x, Q (t • x) = |(t ^ 3)⁻¹| * ∫ y, Q y := by
    rw [Measure.integral_comp_smul volume Q t, Module.finrank_fin_fun, smul_eq_mul]
  have htu : t * u = 1 := by rw [hudef]; exact mul_inv_cancel₀ ht0
  have e3 : ∀ y, |(t ^ 3)⁻¹| * Q y =
      ∑ i, f y i * w2gA φ u y i + ∑ i, f y i * w2gB φ u y i := by
    intro y
    have habs : |(t ^ 3)⁻¹| = u ^ 3 := by
      rw [abs_of_pos (inv_pos.2 (pow_pos ht.1 3)), hudef, inv_pow]
    have hcr : crossProduct (f y) (u • y) = u • crossProduct (f y) y :=
      (crossProduct (f y)).map_smul u y
    have hQ1 : Q y = ∑ i, curl φ (u • y) i * crossProduct (f y) y i := by
      simp only [hQ, hcr, smul_smul, htu, one_smul]
    have hA := w2_alg (w2D φ (u • y)) (f y) y (φ (u • y)) u
    rw [habs, hQ1, w2_triple, w2_curl hd, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hA
    ring
  obtain ⟨hLc, -, hLΩ⟩ := w2_pre hc h0 hφ hu
  have iA : Integrable fun y => ∑ i, f y i * w2gA φ u y i :=
    w2_int hf.1 (w2_gA_cont hφ1 u) hLc hLΩ fun y hy => funext fun i => w2_gA_zero hy i
  have hBc : Continuous fun y => fun i => w2gB φ u y i :=
    continuous_pi fun i => (w2_gB_cont hφ1 i).comp (continuous_const.prodMk continuous_id)
  have iB : Integrable fun y => ∑ i, f y i * w2gB φ u y i :=
    w2_int hf.1 hBc hLc hLΩ fun y hy => funext fun i => w2_gB_zero hy i
  have hA0 : ∫ y, ∑ i, f y i * w2gA φ u y i = 0 := by
    have := hf.2 (w2psi φ u) (w2_psi_test hc h0 hφ hu)
    simpa only [w2_pd_psi hd] using this
  rw [e1, e2, ← integral_const_mul]
  simp only [e3]
  rw [integral_add iA iB, hA0, zero_add]

theorem w2_ftc {Ω : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hm : StronglyMeasurable f) (hf : LocallyIntegrableOn f Ω)
    {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : IsTest Ω φ) {K' : Set (Fin 3 → ℝ)}
    (hK'c : IsCompact K') (hK'Ω : K' ⊆ Ω)
    (hK' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ tsupport φ, t • x ∈ K') {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∫ t in Ioc ε 1, (∫ y, ∑ i, f y i * w2gB φ t⁻¹ y i) =
      (∫ y, ∑ i, f y i * φ y i) - ∫ y in K', ∑ i, f y i * (ε⁻¹ * φ (ε⁻¹ • y) i) := by
  have hφ1 : ContDiff ℝ 1 φ := by exact_mod_cast hφ.1 1
  have hd : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
  have hfK : IntegrableOn f K' := hf.integrableOn_compact_subset hK'Ω hK'c
  have hK'm : MeasurableSet K' := hK'c.isClosed.measurableSet
  have hfm : Measurable f := hm.measurable
  have hin : ∀ t ∈ Ioc ε 1, (∫ y, ∑ i, f y i * w2gB φ t⁻¹ y i) =
      ∫ y in K', ∑ i, f y i * w2gB φ t⁻¹ y i := by
    intro t ht
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨hε.trans ht.1, ht.2⟩
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    simp [w2_gB_zero (w2_notin hK' ht' hy)]
  rw [setIntegral_congr_fun measurableSet_Ioc hin]
  obtain ⟨M, hM⟩ : ∃ M, ∀ q ∈ Icc (1 : ℝ) ε⁻¹ ×ˢ K', ‖fun i => w2gB φ q.1 q.2 i‖ ≤ M :=
    (isCompact_Icc.prod hK'c).exists_bound_of_continuousOn
      (continuous_pi fun i => w2_gB_cont hφ1 i).continuousOn
  have hHm : Measurable fun p : ℝ × (Fin 3 → ℝ) => ∑ i, f p.2 i * w2gB φ p.1⁻¹ p.2 i :=
    Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (hfm.comp measurable_snd)).mul
        ((w2_gB_cont hφ1 i).measurable.comp (measurable_fst.inv.prodMk measurable_snd))
  have hint : Integrable (Function.uncurry fun (t : ℝ) (y : Fin 3 → ℝ) =>
      ∑ i, f y i * w2gB φ t⁻¹ y i) ((volume.restrict (Ioc ε 1)).prod (volume.restrict K')) := by
    have hb : Integrable (fun z : ℝ × (Fin 3 → ℝ) => (3 * M) * ‖f z.2‖)
        ((volume.restrict (Ioc ε 1)).prod (volume.restrict K')) :=
      (integrable_const (3 * M)).mul_prod hfK.norm
    refine hb.mono' hHm.aestronglyMeasurable ?_
    have hae : ∀ᵐ z ∂((volume.restrict (Ioc ε 1)).prod (volume.restrict K')),
        z ∈ Ioc ε 1 ×ˢ K' := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod hK'm)
    filter_upwards [hae] with z hz
    have ht0 : 0 < z.1 := hε.trans hz.1.1
    have hz1 : z.1⁻¹ ∈ Icc (1 : ℝ) ε⁻¹ :=
      ⟨(one_le_inv₀ ht0).2 hz.1.2, (inv_le_inv₀ ht0 hε).2 hz.1.1.le⟩
    have hb1 := hM (z.1⁻¹, z.2) ⟨hz1, hz.2⟩
    rw [Real.norm_eq_abs]
    calc |∑ i, f z.2 i * w2gB φ z.1⁻¹ z.2 i| ≤ 3 * (‖f z.2‖ * ‖fun i => w2gB φ z.1⁻¹ z.2 i‖) :=
          w2_dot_le (f z.2) (fun i => w2gB φ z.1⁻¹ z.2 i)
      _ ≤ 3 * (‖f z.2‖ * M) := by gcongr
      _ = 3 * M * ‖f z.2‖ := by ring
  rw [integral_integral_swap hint]
  have hFTC : ∀ y : Fin 3 → ℝ, ∫ t in Ioc ε 1, ∑ i, f y i * w2gB φ t⁻¹ y i =
      ∑ i, f y i * φ y i - ∑ i, f y i * (ε⁻¹ * φ (ε⁻¹ • y) i) := by
    intro y
    have hcont : ∀ i, ContinuousOn (fun t : ℝ => w2gB φ t⁻¹ y i) (Icc ε 1) := by
      intro i
      refine (w2_gB_cont hφ1 i).comp_continuousOn
        ((continuousOn_id.inv₀ fun t ht => (hε.trans_le ht.1).ne').prodMk continuousOn_const)
    have hone : ∀ i, ∫ t in Ioc ε 1, w2gB φ t⁻¹ y i = φ y i - ε⁻¹ * φ (ε⁻¹ • y) i := by
      intro i
      rw [← intervalIntegral.integral_of_le hε1]
      have hd' : ∀ t ∈ uIcc ε 1, HasDerivAt (fun s => s⁻¹ * φ (s⁻¹ • y) i)
          (w2gB φ t⁻¹ y i) t := by
        intro t ht
        rw [uIcc_of_le hε1] at ht
        exact w2_hasDeriv_Psi hd y i (hε.trans_le ht.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
        ((hcont i).mono (by rw [uIcc_of_le hε1])).intervalIntegrable]
      simp
    have hii : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun t => f y i * w2gB φ t⁻¹ y i) (volume.restrict (Ioc ε 1)) := by
      intro i _
      exact (((hcont i).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).const_mul _
    rw [integral_finsetSum _ hii, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, hone i]
    ring
  simp only [hFTC]
  have hφc : Continuous φ := hφ1.continuous
  have hg1 : ∀ y, y ∉ K' → φ y = 0 := by
    intro y hy
    refine image_eq_zero_of_notMem_tsupport fun h => hy ?_
    simpa using hK' 1 ⟨zero_le_one, le_rfl⟩ y h
  have i1 : Integrable fun y => ∑ i, f y i * φ y i := w2_int hf hφc hK'c hK'Ω hg1
  have hg2c : Continuous fun y : Fin 3 → ℝ => fun i => ε⁻¹ * φ (ε⁻¹ • y) i :=
    continuous_pi fun i => continuous_const.mul
      ((continuous_apply i).comp (hφc.comp (continuous_const_smul _)))
  have hg2 : ∀ y, y ∉ K' → (fun i => ε⁻¹ * φ (ε⁻¹ • y) i) = 0 := by
    intro y hy
    funext i
    simp [image_eq_zero_of_notMem_tsupport (w2_notin hK' ⟨hε, hε1⟩ hy)]
  have i2 : Integrable fun y => ∑ i, f y i * (ε⁻¹ * φ (ε⁻¹ • y) i) :=
    w2_int hf hg2c hK'c hK'Ω hg2
  rw [integral_sub i1.integrableOn i2.integrableOn]
  exact congrArg (· - ∫ y in K', ∑ i, f y i * (ε⁻¹ * φ (ε⁻¹ • y) i))
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      show ∑ i, f y i * φ y i = 0
      simp [hg1 y hy])

theorem w2_curl_cont {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hφ : ContDiff ℝ 1 φ) :
    Continuous (curl φ) := by
  have hd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have h : curl φ = fun z => ![w2D φ z 1 2 - w2D φ z 2 1, w2D φ z 2 0 - w2D φ z 0 2,
      w2D φ z 0 1 - w2D φ z 1 0] := funext (w2_curl hd)
  rw [h]
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Matrix.cons_val_zero]
    exact (w2_D_cont hφ 1 2).sub (w2_D_cont hφ 2 1)
  · simp only [Matrix.cons_val_one, Matrix.head_cons]
    exact (w2_D_cont hφ 2 0).sub (w2_D_cont hφ 0 2)
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact (w2_D_cont hφ 0 1).sub (w2_D_cont hφ 1 0)

noncomputable def w2G (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : ℝ × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  p.1 • crossProduct (f (p.1 • p.2)) p.2

noncomputable def w2F (f φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : ℝ × (Fin 3 → ℝ)) : ℝ :=
  ∑ i, curl φ p.2 i * w2G f p i

end W2

section W2m

open Set Filter Topology

/-- W2: the weak identity for `homot f`, one test field at a time. -/
theorem weak_poincare (Ω : Set (Fin 3 → ℝ)) (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    (h0 : (0 : Fin 3 → ℝ) ∈ Ω) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hm : StronglyMeasurable f)
    (hf : WeakDivZero Ω f)
    (hr : LocallyIntegrableOn (fun y => ‖y‖⁻¹ * ‖f y‖) Ω)
    (hr2 : LocallyIntegrableOn (fun y => (‖y‖ ^ 2)⁻¹ * ‖f y‖) Ω) (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hφ : IsTest Ω φ) :
    ∫ x, ∑ i, homot f x i * curl φ x i = ∫ x, ∑ i, f x i * φ x i := by
  have hφ1 : ContDiff ℝ 1 φ := by exact_mod_cast hφ.1 1
  have hd : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
  have hfm : Measurable f := hm.measurable
  have hKc : IsCompact (tsupport φ) := hφ.2.1
  have hKm : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
  have hKΩ : tsupport φ ⊆ Ω := hφ.2.2
  obtain ⟨K', hK'c, hK'Ω, hK'⟩ := w2_star hc h0 hφ
  have hK'm : MeasurableSet K' := hK'c.isClosed.measurableSet
  have hcc : Continuous (curl φ) := w2_curl_cont hφ1
  obtain ⟨Cc, hCc⟩ : ∃ C, ∀ z, ‖curl φ z‖ ≤ C :=
    (HasCompactSupport.intro hKc fun z hz => w2_curl_zero hd hz).exists_bound_of_continuous hcc
  have hH : Integrable (fun p : ℝ × (Fin 3 → ℝ) => p.1 * ‖p.2‖ * ‖f (p.1 • p.2)‖)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (tsupport φ))) := by
    have := homot_int Ω hΩ hc h0 f hm hf.1 hr hr2 (tsupport φ) hKc hKΩ
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at this
  have hae : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (tsupport φ))),
      p ∈ Ioc (0 : ℝ) 1 ×ˢ tsupport φ := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod hKm)
  have hGm : Measurable (w2G f) := by
    unfold w2G
    exact measurable_fst.smul (w2_cross_cont.measurable.comp
      ((hfm.comp continuous_smul.measurable).prodMk measurable_snd))
  have hJ1 : Integrable (w2G f)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (tsupport φ))) := by
    refine (hH.const_mul 2).mono' hGm.aestronglyMeasurable ?_
    filter_upwards [hae] with p hp
    have h1 : 0 < p.1 := hp.1.1
    rw [w2G, norm_smul, Real.norm_eq_abs, abs_of_pos h1]
    calc p.1 * ‖crossProduct (f (p.1 • p.2)) p.2‖ ≤ p.1 * (2 * (‖f (p.1 • p.2)‖ * ‖p.2‖)) :=
          mul_le_mul_of_nonneg_left (w2_cross_le _ _) h1.le
      _ = 2 * (p.1 * ‖p.2‖ * ‖f (p.1 • p.2)‖) := by ring
  have hFm : Measurable (w2F f φ) := by
    unfold w2F
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (hcc.measurable.comp measurable_snd)).mul
        ((measurable_pi_apply i).comp hGm)
  have hJ2 : Integrable (w2F f φ)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (tsupport φ))) := by
    refine (hJ1.norm.const_mul (3 * Cc)).mono' hFm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun p => ?_
    rw [w2F, Real.norm_eq_abs]
    calc |∑ i, curl φ p.2 i * w2G f p i| ≤ 3 * (‖curl φ p.2‖ * ‖w2G f p‖) := w2_dot_le _ _
      _ ≤ 3 * (Cc * ‖w2G f p‖) := by gcongr; exact hCc _
      _ = 3 * Cc * ‖w2G f p‖ := by ring
  have hS1 : ∀ᵐ x ∂(volume.restrict (tsupport φ)),
      ∑ i, homot f x i * curl φ x i = ∫ t in Ioc (0 : ℝ) 1, w2F f φ (t, x) := by
    filter_upwards [hJ1.prod_left_ae] with x hx
    have hii : IntervalIntegrable (fun t : ℝ => t • crossProduct (f (t • x)) x) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hx
    let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ∑ i, curl φ x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
    have hL : ∀ v : Fin 3 → ℝ, L v = ∑ i, curl φ x i * v i := by
      intro v
      simp [L]
    calc ∑ i, homot f x i * curl φ x i = L (homot f x) := by
          rw [hL]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = ∫ t in (0 : ℝ)..1, L (t • crossProduct (f (t • x)) x) := by
          rw [homot]; exact (L.intervalIntegral_comp_comm hii).symm
      _ = ∫ t in Ioc (0 : ℝ) 1, w2F f φ (t, x) := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          simp only [hL, w2F, w2G]
  have hS2 : ∫ x, ∑ i, homot f x i * curl φ x i =
      ∫ t in Ioc (0 : ℝ) 1, ∫ x in tsupport φ, w2F f φ (t, x) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) fun x hx => by
      simp [w2_curl_zero hd hx]]
    rw [integral_congr_ae hS1]
    exact integral_integral_swap (f := fun x t => w2F f φ (t, x)) hJ2.swap
  have hVint : IntegrableOn (fun t => ∫ x in tsupport φ, w2F f φ (t, x)) (Ioc (0 : ℝ) 1) :=
    hJ2.integral_prod_left
  have hS3 : ∀ t ∈ Ioc (0 : ℝ) 1, ∫ x in tsupport φ, w2F f φ (t, x) =
      ∫ y, ∑ i, f y i * w2gB φ t⁻¹ y i := by
    intro t ht
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [w2F, w2_curl_zero hd hx]]
    exact w2_inner hc h0 hf hφ ht
  set ε : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹ with hεdef
  have hεpos : ∀ n, 0 < ε n := fun n => inv_pos.2 (by positivity)
  have hε1 : ∀ n, ε n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have hεinv : ∀ n, (ε n)⁻¹ = (n : ℝ) + 2 := fun n => inv_inv _
  set T : ℕ → ℝ := fun n => ∫ y in K', ∑ i, f y i * ((ε n)⁻¹ * φ ((ε n)⁻¹ • y) i) with hTdef
  set a : ℕ → ℝ := fun n => ∫ t in Ioc 0 (ε n), ∫ x in tsupport φ, w2F f φ (t, x) with hadef
  have key : ∀ n, (∫ x, ∑ i, homot f x i * curl φ x i) - ∫ x, ∑ i, f x i * φ x i = a n - T n := by
    intro n
    have hsplit := setIntegral_union (μ := volume)
      (f := fun t => ∫ x in tsupport φ, w2F f φ (t, x))
      (Ioc_disjoint_Ioc_of_le (le_refl (ε n))) measurableSet_Ioc
      (hVint.mono_set (Ioc_subset_Ioc_right (hε1 n)))
      (hVint.mono_set (Ioc_subset_Ioc_left (hεpos n).le))
    rw [Ioc_union_Ioc_eq_Ioc (hεpos n).le (hε1 n)] at hsplit
    have h2 : ∫ t in Ioc (ε n) 1, ∫ x in tsupport φ, w2F f φ (t, x) =
        ∫ t in Ioc (ε n) 1, ∫ y, ∑ i, f y i * w2gB φ t⁻¹ y i :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht => hS3 t ⟨(hεpos n).trans ht.1, ht.2⟩
    rw [w2_ftc hm hf.1 hφ hK'c hK'Ω hK' (hεpos n) (hε1 n)] at h2
    rw [hS2, hsplit, h2]
    have e : ∀ A B C : ℝ, A + (B - C) - B = A - C := fun A B C => by ring
    exact e _ _ _
  have ha : Tendsto a atTop (𝓝 0) := by
    have hanti : Antitone fun n => Ioc (0 : ℝ) (ε n) := by
      intro m n hmn
      refine Ioc_subset_Ioc_right ?_
      exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
    have hemp : (⋂ n, Ioc (0 : ℝ) (ε n)) = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      rw [mem_iInter] at ht
      have ht0 : 0 < t := (ht 0).1
      obtain ⟨N, hN⟩ := exists_nat_gt t⁻¹
      have h1 : t ≤ ε N := (ht N).2
      have h2 : (N : ℝ) + 2 ≤ t⁻¹ := by
        have := (le_inv_comm₀ ht0 (by positivity : (0 : ℝ) < (N : ℝ) + 2)).1 h1
        simpa [hεdef] using this
      linarith
    have := tendsto_setIntegral_of_antitone (μ := volume)
      (f := fun t => ∫ x in tsupport φ, w2F f φ (t, x)) (fun n => measurableSet_Ioc) hanti
      ⟨0, hVint.mono_set (Ioc_subset_Ioc_right (hε1 0))⟩
    rwa [hemp, setIntegral_empty] at this
  have hT : Tendsto T atTop (𝓝 0) := by
    obtain ⟨R0, hR0⟩ := hKc.exists_bound_of_continuousOn continuous_norm.continuousOn
    set R : ℝ := max R0 0 with hRdef
    have hR : ∀ x ∈ tsupport φ, ‖x‖ ≤ R := fun x hx => by
      have := hR0 x hx; rw [norm_norm] at this; exact this.trans (le_max_left _ _)
    have hR0' : 0 ≤ R := le_max_right _ _
    obtain ⟨Cφ, hCφ⟩ := (show HasCompactSupport φ from hφ.2.1).exists_bound_of_continuous
      hφ1.continuous
    have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
    have hne : ∀ᵐ y ∂(volume.restrict K'), y ≠ 0 := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simp
    have hbint : Integrable (fun y : Fin 3 → ℝ => 3 * (R * Cφ) * (‖y‖⁻¹ * ‖f y‖))
        (volume.restrict K') := (hr.integrableOn_compact_subset hK'Ω hK'c).const_mul _
    have hmeas : ∀ n, AEStronglyMeasurable
        (fun y => ∑ i, f y i * ((ε n)⁻¹ * φ ((ε n)⁻¹ • y) i)) (volume.restrict K') := by
      intro n
      refine (Finset.measurable_fun_sum _ fun i _ => ?_).aestronglyMeasurable
      exact ((measurable_pi_apply i).comp hfm).mul
        (measurable_const.mul ((measurable_pi_apply i).comp
          (hφ1.continuous.measurable.comp (measurable_const_smul _))))
    have hbound : ∀ n, ∀ᵐ y ∂(volume.restrict K'),
        ‖∑ i, f y i * ((ε n)⁻¹ * φ ((ε n)⁻¹ • y) i)‖ ≤ 3 * (R * Cφ) * (‖y‖⁻¹ * ‖f y‖) := by
      intro n
      filter_upwards [hne] with y hy0
      have hs : 0 < (ε n)⁻¹ := inv_pos.2 (hεpos n)
      have hb0 : 0 ≤ 3 * (R * Cφ) * (‖y‖⁻¹ * ‖f y‖) := by positivity
      by_cases hy : (ε n)⁻¹ • y ∈ tsupport φ
      · have h1 : (ε n)⁻¹ * ‖y‖ ≤ R := by
          have := hR _ hy
          rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at this
        have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
        have h2 : (ε n)⁻¹ ≤ R * ‖y‖⁻¹ := (le_mul_inv_iff₀ hy').2 h1
        rw [Real.norm_eq_abs]
        calc |∑ i, f y i * ((ε n)⁻¹ * φ ((ε n)⁻¹ • y) i)|
            = |∑ i, f y i * ((ε n)⁻¹ • φ ((ε n)⁻¹ • y)) i| := by simp only [Pi.smul_apply, smul_eq_mul]
          _ ≤ 3 * (‖f y‖ * ‖(ε n)⁻¹ • φ ((ε n)⁻¹ • y)‖) := w2_dot_le _ _
          _ = 3 * (‖f y‖ * ((ε n)⁻¹ * ‖φ ((ε n)⁻¹ • y)‖)) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
          _ ≤ 3 * (‖f y‖ * ((R * ‖y‖⁻¹) * Cφ)) := by
              gcongr
              exact hCφ _
          _ = 3 * (R * Cφ) * (‖y‖⁻¹ * ‖f y‖) := by ring
      · have h0' : φ ((ε n)⁻¹ • y) = 0 := image_eq_zero_of_notMem_tsupport hy
        simp only [h0', Pi.zero_apply, mul_zero, Finset.sum_const_zero, norm_zero]
        exact hb0
    have hlim : ∀ᵐ y ∂(volume.restrict K'),
        Tendsto (fun n => ∑ i, f y i * ((ε n)⁻¹ * φ ((ε n)⁻¹ • y) i)) atTop (𝓝 0) := by
      filter_upwards [hne] with y hy0
      have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
      obtain ⟨N, hN⟩ := exists_nat_gt (R / ‖y‖)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnot : (ε n)⁻¹ • y ∉ tsupport φ := by
        intro h
        have h1 := hR _ h
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hεpos n)), hεinv n] at h1
        have h2 : R < (N : ℝ) * ‖y‖ := (div_lt_iff₀ hy').1 hN
        have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      simp [image_eq_zero_of_notMem_tsupport hnot]
    have := tendsto_integral_of_dominated_convergence _ hmeas hbint hbound hlim
    simpa [hTdef] using this
  have hlimit : Tendsto (fun n => a n - T n) atTop (𝓝 0) := by
    simpa using ha.sub hT
  have hconst : Tendsto (fun _ : ℕ => (∫ x, ∑ i, homot f x i * curl φ x i) -
      ∫ x, ∑ i, f x i * φ x i) atTop (𝓝 0) := hlimit.congr fun n => (key n).symm
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hconst)

end W2m

section W1b

/-- Part (B) of `main`. -/
theorem partB : ∀ Ω : Set (Fin 3 → ℝ), IsOpen Ω → Convex ℝ Ω →
    ∀ f, WeakDivZero Ω f → ∃ g, WeakCurl Ω g f := by
  intro Ω hΩ hc f hf
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, fun x hx => ((Set.mem_empty_iff_false x).1 hx).elim, fun φ hφ => ?_⟩
    have hφ0 : φ = 0 := by
      funext x
      by_contra hx
      exact (Set.mem_empty_iff_false x).1 (hφ.2.2 (subset_tsupport φ (Function.mem_support.2 hx)))
    subst hφ0
    simp
  · obtain ⟨F, hFm, hFf⟩ : ∃ F : (Fin 3 → ℝ) → (Fin 3 → ℝ), StronglyMeasurable F ∧
        F =ᵐ[volume.restrict Ω] f :=
      ⟨hf.1.aestronglyMeasurable.mk f, hf.1.aestronglyMeasurable.stronglyMeasurable_mk,
        hf.1.aestronglyMeasurable.ae_eq_mk.symm⟩
    have hF : WeakDivZero Ω F := w1_div_congr Ω hΩ f F hFf hf
    obtain ⟨a, haΩ, ha⟩ := good_base Ω hΩ hne F hFm hF.1
    have hΩ' : IsOpen ((fun y => y + a) ⁻¹' Ω) := hΩ.preimage (continuous_id.add continuous_const)
    have hc' : Convex ℝ ((fun y => y + a) ⁻¹' Ω) := hc.translate_preimage_left a
    have h0' : (0 : Fin 3 → ℝ) ∈ (fun y => y + a) ⁻¹' Ω := by simpa using haΩ
    have hF' : WeakDivZero ((fun y => y + a) ⁻¹' Ω) (fun y => F (y + a)) := shift_div Ω hΩ a F hF
    have hm' : StronglyMeasurable (fun y => F (y + a)) := hFm.comp_measurable (measurable_add_const a)
    have hr2' : LocallyIntegrableOn (fun y => (‖y‖ ^ 2)⁻¹ * ‖F (y + a)‖)
        ((fun y => y + a) ⁻¹' Ω) := by
      have := w1_loc_shift Ω hΩ a _ ha
      simpa only [add_sub_cancel_right] using this
    have hr' := w1_r1_of_r2 _ hΩ' _ hm' hF'.1 hr2'
    refine ⟨fun y => homot (fun y => F (y + a)) (y + -a), w1_curl_congr Ω hΩ _ f F hFf ?_⟩
    exact shift_curl Ω hΩ a _ F ⟨homot_loc _ hΩ' hc' h0' _ hm' hF'.1 hr' hr2',
      fun φ hφ => weak_poincare _ hΩ' hc' h0' _ hm' hF' hr' hr2' φ hφ⟩

end W1b

end W

theorem main_proof : type_of% @OMA.S_mo_245089.main := ⟨partA, partB⟩

end OMA.mo_245089_proof

theorem OMA.solution : type_of% @OMA.S_mo_245089.main := @OMA.mo_245089_proof.main_proof
