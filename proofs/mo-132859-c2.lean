import OMAStatements.S_mo_132859_c2
import Mathlib

namespace LV36mo132859

theorem nlt (z : ℂ) : ‖z‖ < 1 ↔ z.re * z.re + z.im * z.im < 1 := by
  have h1 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have h2 := norm_nonneg z
  constructor
  · intro h
    nlinarith
  · intro h
    by_contra hc
    push_neg at hc
    nlinarith

theorem nlt' (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ < 1 ↔ x * x + y * y < 1 := nlt ⟨x, y⟩

theorem qeq (p q : ℝ) (z : ℂ) : z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 ↔
    (z.re * z.re - z.im * z.im + p * z.re + q = 0 ∧ 2 * z.re * z.im + p * z.im = 0) := by
  rw [Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

theorem qeq' (p q x y : ℝ) : (⟨x, y⟩ : ℂ) ^ 2 + (p : ℂ) * (⟨x, y⟩ : ℂ) + (q : ℂ) = 0 ↔
    (x * x - y * y + p * x + q = 0 ∧ 2 * x * y + p * y = 0) := qeq p q ⟨x, y⟩

theorem mlt {t x y : ℝ} (ht : 0 < t) : t * x < t * y ↔ x < y :=
  ⟨fun h => by nlinarith, fun h => by nlinarith⟩

theorem real_case (u v : ℝ) (hu : u * u < 1) (hv : v * v < 1) :
    |u * v| < 1 ∧ |-(u + v)| < |1 + u * v| := by
  have hu1 : u < 1 := by nlinarith
  have hu2 : -1 < u := by nlinarith
  have hv1 : v < 1 := by nlinarith
  have hv2 : -1 < v := by nlinarith
  have k1 : 0 < (1 - u) * (1 - v) := mul_pos (by linarith) (by linarith)
  have k2 : 0 < (1 + u) * (1 + v) := mul_pos (by linarith) (by linarith)
  have k3 : 0 < (1 - u) * (1 + v) := mul_pos (by linarith) (by linarith)
  have k4 : 0 < (1 + u) * (1 - v) := mul_pos (by linarith) (by linarith)
  have hpos : 0 < 1 + u * v := by nlinarith
  rw [abs_of_pos hpos]
  constructor
  · rw [abs_lt]
    constructor <;> nlinarith
  · rw [abs_lt]
    constructor <;> nlinarith

theorem quad (p q : ℝ) :
    (∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < 1) ↔ (|q| < 1 ∧ |p| < |1 + q|) := by
  constructor
  · intro H
    rcases le_or_gt 0 (p ^ 2 - 4 * q) with hD | hD
    · obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s * s = p ^ 2 - 4 * q :=
        ⟨Real.sqrt (p ^ 2 - 4 * q), Real.sqrt_nonneg _, Real.mul_self_sqrt hD⟩
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (-p + s) / 2 := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (-p - s) / 2 := ⟨_, rfl⟩
      have h1 := (nlt' u 0).1 (H ⟨u, 0⟩ ((qeq' p q u 0).2
        ⟨by rw [hu]; linear_combination (1 / 4 : ℝ) * hs2, by ring⟩))
      have h2 := (nlt' v 0).1 (H ⟨v, 0⟩ ((qeq' p q v 0).2
        ⟨by rw [hv]; linear_combination (1 / 4 : ℝ) * hs2, by ring⟩))
      have hq : q = u * v := by
        rw [hu, hv]
        linear_combination (1 / 4 : ℝ) * hs2
      have hp : p = -(u + v) := by
        rw [hu, hv]
        ring
      rw [hq, hp]
      exact real_case u v (by nlinarith) (by nlinarith)
    · obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s * s = 4 * q - p ^ 2 :=
        ⟨Real.sqrt (4 * q - p ^ 2), Real.sqrt_nonneg _, Real.mul_self_sqrt (by linarith)⟩
      have h1 := (nlt' (-p / 2) (s / 2)).1 (H ⟨-p / 2, s / 2⟩ ((qeq' p q (-p / 2) (s / 2)).2
        ⟨by linear_combination (-1 / 4 : ℝ) * hs2, by ring⟩))
      have hq1 : q < 1 := by nlinarith
      have hq0 : 0 < q := by nlinarith [sq_nonneg p]
      have h1q : 0 < 1 + q := by linarith
      rw [abs_of_pos h1q]
      exact ⟨abs_lt.2 ⟨by linarith, hq1⟩,
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (1 - q)]) h1q.le⟩
  · rintro ⟨hq, hp⟩ z hz
    obtain ⟨h1, h2⟩ := (qeq p q z).1 hz
    rw [nlt]
    have hq' := abs_lt.1 hq
    have h1q : 0 < 1 + q := by linarith [hq'.1]
    rw [abs_of_pos h1q] at hp
    have hp' := abs_lt.1 hp
    have hy : z.im * (2 * z.re + p) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 hy with hy0 | hx
    · rw [hy0] at h1 ⊢
      have hx1 : z.re < 1 := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0 : ℝ) ≤ z.re + 1 + p)]
      have hx2 : -1 < z.re := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -1 - z.re)
          (by linarith : (0 : ℝ) ≤ 1 - z.re - p)]
      nlinarith [mul_pos (sub_pos.2 hx1) (by linarith : (0 : ℝ) < z.re + 1)]
    · have hzz : z.re * z.re + z.im * z.im = q := by
        linear_combination -h1 + z.re * hx
      linarith [hq'.2]

theorem part1 (a₂ a₁ a₀ : ℝ) (ha : a₂ ≠ 0) :
    ((∀ z : ℂ, (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
        |a₀| < |a₂| ∧ |a₁| < |a₂ + a₀|) := by
  obtain ⟨p, rfl⟩ : ∃ p, a₁ = a₂ * p := ⟨a₁ / a₂, (mul_div_cancel₀ a₁ ha).symm⟩
  obtain ⟨q, rfl⟩ : ∃ q, a₀ = a₂ * q := ⟨a₀ / a₂, (mul_div_cancel₀ a₀ ha).symm⟩
  have hA : 0 < |a₂| := abs_pos.2 ha
  have ha' : (a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  have e : ∀ z : ℂ, (a₂ : ℂ) * z ^ 2 + ((a₂ * p : ℝ) : ℂ) * z + ((a₂ * q : ℝ) : ℂ) =
      (a₂ : ℂ) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
    intro z
    push_cast
    ring
  have hiff : (∀ z : ℂ, (a₂ : ℂ) * z ^ 2 + ((a₂ * p : ℝ) : ℂ) * z + ((a₂ * q : ℝ) : ℂ) = 0 →
      ‖z‖ < 1) ↔ (∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < 1) := by
    refine forall_congr' fun z => ?_
    rw [e z, mul_eq_zero, or_iff_right ha']
  have e1 : a₂ + a₂ * q = a₂ * (1 + q) := by ring
  rw [hiff, quad p q, e1]
  simp only [abs_mul]
  rw [mul_lt_iff_lt_one_right hA, mlt hA]

theorem fac (r p q : ℝ) (z : ℂ) :
    z ^ 3 + ((p - r : ℝ) : ℂ) * z ^ 2 + ((q - r * p : ℝ) : ℂ) * z + ((-(r * q) : ℝ) : ℂ) =
      (z - r) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
  push_cast
  ring

theorem cub_rpq (r p q : ℝ) :
    (∀ z : ℂ, z ^ 3 + ((p - r : ℝ) : ℂ) * z ^ 2 + ((q - r * p : ℝ) : ℂ) * z +
        ((-(r * q) : ℝ) : ℂ) = 0 → ‖z‖ < 1) ↔
      (|r| < 1 ∧ |q| < 1 ∧ |p| < |1 + q|) := by
  rw [← quad p q]
  constructor
  · intro H
    refine ⟨?_, fun z hz => H z (by rw [fac, hz, mul_zero])⟩
    have := H (r : ℂ) (by rw [fac, sub_self, zero_mul])
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  · rintro ⟨hr, hq⟩ z hz
    rw [fac] at hz
    rcases mul_eq_zero.1 hz with h | h
    · rw [sub_eq_zero.1 h, Complex.norm_real, Real.norm_eq_abs]
      exact hr
    · exact hq z h

theorem step1 (r p q : ℝ) (hr : 1 ≤ r) (hlt : r * q < 1) (hgt : -1 < r * q)
    (P2 : 0 < (1 - r ^ 2) * ((1 + q) ^ 2 - p ^ 2))
    (P3a : 0 < (1 - q) * (1 + q * r ^ 2 + r * p))
    (P3b : 0 < (1 + q) * (1 - q * r ^ 2) - r * p * (1 - q)) : False := by
  have hq1 : q < 1 := by nlinarith
  have hq2 : -1 < q := by nlinarith
  have hr2 : 0 ≤ r ^ 2 - 1 := by nlinarith
  have hP : (1 + q) ^ 2 < p ^ 2 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg hr2 (sub_nonneg.2 hc)]
  have h1q : 0 < 1 + q := by linarith
  have hqr1 : 0 < 1 + q * r := by linarith
  have hqr2 : 0 < 1 - q * r := by linarith
  rcases lt_or_ge (1 + q) p with hp | hp
  · nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < r) (by linarith : (0 : ℝ) < 1 - q))
      (sub_pos.2 hp), mul_nonneg (mul_nonneg h1q.le (sub_nonneg.2 hr)) hqr1.le]
  · have hp2 : p < -(1 + q) := by nlinarith
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < 1 - q) (by linarith : (0 : ℝ) < r))
      (by linarith : (0 : ℝ) < -(1 + q) - p),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - q) (sub_nonneg.2 hr)) hqr2.le]

theorem jf (r p q : ℝ) (hr : |r| < 1) (hq : |q| < 1) (hp : |p| < |1 + q|) :
    |-(r * q)| < 1 ∧ |p - r + -(r * q)| < |1 + (q - r * p)| ∧
      |-(r * q) * (p - r) - (q - r * p)| < 1 - (-(r * q)) ^ 2 := by
  have hrp1 : -(|r| * |p|) ≤ r * p := by
    rw [← abs_mul]
    exact neg_abs_le _
  have hrp2 : r * p ≤ |r| * |p| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hqr : q * r ^ 2 = q * |r| ^ 2 := by rw [sq_abs]
  have hqr2 : q ^ 2 * r ^ 2 = q ^ 2 * |r| ^ 2 := by rw [sq_abs]
  have hs0 := abs_nonneg r
  have hr' := abs_lt.1 hr
  have hq' := abs_lt.1 hq
  have h1q : 0 < 1 + q := by linarith [hq'.1]
  rw [abs_of_pos h1q] at hp
  have hp' := abs_lt.1 hp
  have hpb : |r| * |p| ≤ |r| * (1 + q) := mul_le_mul_of_nonneg_left hp.le hs0
  have hqs1 : 0 < 1 - q * |r| := by
    linarith [mul_nonneg (sub_nonneg.2 hq'.2.le) hs0]
  have hqs2 : 0 < 1 + q * |r| := by
    linarith [mul_nonneg h1q.le hs0]
  have G1 : 0 < 1 + q * r ^ 2 + r * p := by
    linarith [mul_pos (sub_pos.2 hr) hqs1]
  have k1 : r * p * (1 - q) ≤ |r| * |p| * (1 - q) :=
    mul_le_mul_of_nonneg_right hrp2 (by linarith)
  have k2 : |r| * |p| * (1 - q) ≤ |r| * (1 + q) * (1 - q) :=
    mul_le_mul_of_nonneg_right hpb (by linarith)
  have G2 : 0 < (1 + q) * (1 - q * r ^ 2) - r * p * (1 - q) := by
    linarith [mul_pos (mul_pos h1q (sub_pos.2 hr)) hqs2]
  have m1 : 0 < (1 - r) * (1 - q) := mul_pos (by linarith) (by linarith)
  have m2 : 0 < (1 + r) * (1 + q) := mul_pos (by linarith) (by linarith)
  have m3 : 0 < (1 - r) * (1 + q) := mul_pos (by linarith) (by linarith)
  have m4 : 0 < (1 + r) * (1 - q) := mul_pos (by linarith) (by linarith)
  have f1 : 0 < (1 - r) * (1 + r) := mul_pos (by linarith) (by linarith)
  have f2 : 0 < (1 + q - p) * (1 + q + p) := mul_pos (by linarith) (by linarith)
  have G3 := mul_pos (by linarith : (0 : ℝ) < 1 - q) G1
  have G4 := mul_pos f1 f2
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_neg, abs_lt]
    constructor <;> linarith
  · rw [← sq_lt_sq]
    linarith
  · rw [abs_lt]
    constructor <;> linarith

theorem jb_r (r p q : ℝ) (h1a : -1 < r * q) (h1b : r * q < 1)
    (P2 : 0 < (1 - r ^ 2) * ((1 + q) ^ 2 - p ^ 2))
    (P3a : 0 < (1 - q) * (1 + q * r ^ 2 + r * p))
    (P3b : 0 < (1 + q) * (1 - q * r ^ 2) - r * p * (1 - q)) : |r| < 1 := by
  rcases le_or_gt 0 r with hr0 | hr0
  · rw [abs_of_nonneg hr0]
    by_contra hc
    push_neg at hc
    exact step1 r p q hc h1b h1a P2 P3a P3b
  · rw [abs_of_neg hr0]
    by_contra hc
    push_neg at hc
    exact step1 (-r) (-p) q hc (by linarith) (by linarith) (by linarith [P2])
      (by linarith [P3a]) (by linarith [P3b])

theorem jb_q (r p q : ℝ) (hr : |r| < 1) (hrq : |r| * |q| < 1) (hP : p ^ 2 < (1 + q) ^ 2)
    (P3a : 0 < (1 - q) * (1 + q * r ^ 2 + r * p))
    (P3b : 0 < (1 + q) * (1 - q * r ^ 2) - r * p * (1 - q)) : |q| < 1 := by
  have hrp1 : -(|r| * |p|) ≤ r * p := by
    rw [← abs_mul]
    exact neg_abs_le _
  have hqr : q * r ^ 2 = q * |r| ^ 2 := by rw [sq_abs]
  have hqr2 : q ^ 2 * r ^ 2 = q ^ 2 * |r| ^ 2 := by rw [sq_abs]
  have hs0 := abs_nonneg r
  have hq1 : q < 1 := by
    by_contra hc
    push_neg at hc
    have hG : 1 + q * r ^ 2 + r * p < 0 := by
      by_contra hG
      push_neg at hG
      linarith [mul_nonneg (sub_nonneg.2 hc) hG]
    have h1q : 0 < 1 + q := by linarith
    have hpa : |p| < 1 + q := abs_lt_of_sq_lt_sq hP h1q.le
    have hpb : |r| * |p| ≤ |r| * (1 + q) := mul_le_mul_of_nonneg_left hpa.le hs0
    have hqabs : |q| = q := abs_of_nonneg (by linarith)
    rw [hqabs] at hrq
    linarith [mul_pos (sub_pos.2 hr) (by linarith : (0 : ℝ) < 1 - q * |r|)]
  have hq2 : -1 < q := by
    by_contra hc
    push_neg at hc
    have hq1' : q < -1 := by
      rcases lt_or_eq_of_le hc with h | h
      · exact h
      · exfalso
        rw [h] at hP
        linarith [sq_nonneg p]
    have hn : 0 < -(1 + q) := by linarith
    have hpa : |p| < -(1 + q) := abs_lt_of_sq_lt_sq (by linarith) hn.le
    have hqabs : |q| = -q := abs_of_neg (by linarith)
    rw [hqabs] at hrq
    have k1 : -(|r| * |p|) * (1 - q) ≤ r * p * (1 - q) :=
      mul_le_mul_of_nonneg_right hrp1 (by linarith)
    have k2 : |r| * (1 - q) * |p| ≤ |r| * (1 - q) * (-(1 + q)) :=
      mul_le_mul_of_nonneg_left hpa.le (mul_nonneg hs0 (by linarith))
    have k3 : 0 ≤ (-(1 + q)) * (1 - |r|) * (1 + q * |r|) :=
      mul_nonneg (mul_nonneg hn.le (by linarith)) (by linarith)
    linarith
  exact abs_lt.2 ⟨hq2, hq1⟩

theorem jury (r p q : ℝ) :
    (|r| < 1 ∧ |q| < 1 ∧ |p| < |1 + q|) ↔
      (|-(r * q)| < 1 ∧ |p - r + -(r * q)| < |1 + (q - r * p)| ∧
        |-(r * q) * (p - r) - (q - r * p)| < 1 - (-(r * q)) ^ 2) := by
  constructor
  · rintro ⟨hr, hq, hp⟩
    exact jf r p q hr hq hp
  · rintro ⟨h1, h2, h3⟩
    rw [abs_neg, abs_lt] at h1
    rw [← sq_lt_sq] at h2
    rw [abs_lt] at h3
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h3a, h3b⟩ := h3
    have P2 : 0 < (1 - r ^ 2) * ((1 + q) ^ 2 - p ^ 2) := by linarith
    have P3a : 0 < (1 - q) * (1 + q * r ^ 2 + r * p) := by linarith
    have P3b : 0 < (1 + q) * (1 - q * r ^ 2) - r * p * (1 - q) := by linarith
    have hr := jb_r r p q h1a h1b P2 P3a P3b
    have hr' := abs_lt.1 hr
    have h1r : 0 < 1 - r ^ 2 := by
      linarith [mul_pos (sub_pos.2 hr'.2) (by linarith [hr'.1] : (0 : ℝ) < 1 + r)]
    have hP : p ^ 2 < (1 + q) ^ 2 := by
      by_contra hc
      push_neg at hc
      linarith [mul_nonneg h1r.le (sub_nonneg.2 hc)]
    have hrq : |r| * |q| < 1 := by
      rw [← abs_mul]
      exact abs_lt.2 ⟨h1a, h1b⟩
    exact ⟨hr, jb_q r p q hr hrq hP P3a P3b, sq_lt_sq.1 hP⟩

theorem realroot (a b c : ℝ) : ∃ r : ℝ, r ^ 3 + a * r ^ 2 + b * r + c = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + |a| + |b| + |c| := ⟨_, rfl⟩
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hM1 : 1 ≤ M := by
    rw [hM]
    linarith
  have hM3 : M ^ 3 = M ^ 2 * (1 + |a| + |b| + |c|) := by
    rw [hM]
    ring
  have P1 : 0 ≤ (a + |a|) * M ^ 2 := mul_nonneg (by linarith [neg_abs_le a]) (sq_nonneg M)
  have Q1 : 0 ≤ (|a| - a) * M ^ 2 := mul_nonneg (by linarith [le_abs_self a]) (sq_nonneg M)
  have P2 : 0 ≤ (b + |b|) * M := mul_nonneg (by linarith [neg_abs_le b]) (by linarith)
  have P4 : 0 ≤ |b| * (M ^ 2 - M) := mul_nonneg hb (by nlinarith)
  have P5 : 0 ≤ |c| * (M ^ 2 - 1) := mul_nonneg hc (by nlinarith)
  have hcc1 := neg_abs_le c
  have hcc2 := le_abs_self c
  have hf : ContinuousOn (fun x : ℝ => x ^ 3 + a * x ^ 2 + b * x + c) (Set.Icc (-M) M) :=
    Continuous.continuousOn (by fun_prop)
  have hneg : (-M) ^ 3 + a * (-M) ^ 2 + b * (-M) + c = -(M ^ 3 - a * M ^ 2 + b * M - c) := by
    ring
  have h0 : (0 : ℝ) ∈ Set.Icc ((-M) ^ 3 + a * (-M) ^ 2 + b * (-M) + c)
      (M ^ 3 + a * M ^ 2 + b * M + c) := by
    refine Set.mem_Icc.2 ⟨?_, ?_⟩
    · rw [hneg]
      nlinarith [sq_nonneg M]
    · nlinarith [sq_nonneg M]
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by linarith) hf h0
  exact ⟨r, hr⟩

theorem cub (a b c : ℝ) :
    (∀ z : ℂ, z ^ 3 + (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔
      (|c| < 1 ∧ |a + c| < |1 + b| ∧ |c * a - b| < 1 - c ^ 2) := by
  obtain ⟨r, hr⟩ := realroot a b c
  obtain ⟨p, q, rfl, rfl, rfl⟩ : ∃ p q : ℝ, a = p - r ∧ b = q - r * p ∧ c = -(r * q) :=
    ⟨a + r, b + a * r + r ^ 2, by ring, by ring, by linear_combination hr⟩
  rw [cub_rpq, jury]

theorem part2 (a₃ a₂ a₁ a₀ : ℝ) (ha : a₃ ≠ 0) :
    ((∀ z : ℂ, (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
        |a₀| < |a₃| ∧ |a₂ + a₀| < |a₃ + a₁| ∧ |a₀ * a₂ - a₁ * a₃| < a₃ ^ 2 - a₀ ^ 2) := by
  obtain ⟨a, rfl⟩ : ∃ a, a₂ = a₃ * a := ⟨a₂ / a₃, (mul_div_cancel₀ a₂ ha).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, a₁ = a₃ * b := ⟨a₁ / a₃, (mul_div_cancel₀ a₁ ha).symm⟩
  obtain ⟨c, rfl⟩ : ∃ c, a₀ = a₃ * c := ⟨a₀ / a₃, (mul_div_cancel₀ a₀ ha).symm⟩
  have hA : 0 < |a₃| := abs_pos.2 ha
  have hA2 : 0 < a₃ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha))
  have ha' : (a₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  have e : ∀ z : ℂ, (a₃ : ℂ) * z ^ 3 + ((a₃ * a : ℝ) : ℂ) * z ^ 2 + ((a₃ * b : ℝ) : ℂ) * z +
      ((a₃ * c : ℝ) : ℂ) = (a₃ : ℂ) * (z ^ 3 + (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ)) := by
    intro z
    push_cast
    ring
  have hiff : (∀ z : ℂ, (a₃ : ℂ) * z ^ 3 + ((a₃ * a : ℝ) : ℂ) * z ^ 2 + ((a₃ * b : ℝ) : ℂ) * z +
      ((a₃ * c : ℝ) : ℂ) = 0 → ‖z‖ < 1) ↔
      (∀ z : ℂ, z ^ 3 + (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) := by
    refine forall_congr' fun z => ?_
    rw [e z, mul_eq_zero, or_iff_right ha']
  have e1 : a₃ * a + a₃ * c = a₃ * (a + c) := by ring
  have e2 : a₃ + a₃ * b = a₃ * (1 + b) := by ring
  have e3 : a₃ * c * (a₃ * a) - a₃ * b * a₃ = a₃ ^ 2 * (c * a - b) := by ring
  have e4 : a₃ ^ 2 - (a₃ * c) ^ 2 = a₃ ^ 2 * (1 - c ^ 2) := by ring
  rw [hiff, cub, e1, e2, e3, e4]
  simp only [abs_mul]
  rw [abs_of_pos hA2, mul_lt_iff_lt_one_right hA, mlt hA, mlt hA2]

end LV36mo132859

theorem OMA.solution : type_of% @OMA.S_mo_132859_c2.main :=
  ⟨LV36mo132859.part1, LV36mo132859.part2⟩
