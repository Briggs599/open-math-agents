import OMAStatements.S_mo_344268_c2
import Mathlib

namespace LV33mo344268

open Complex

theorem lvcross (a w : ℂ) :
    a.re * w.im - a.im * w.re = ‖a‖ * ‖w‖ * Real.sin (arg w - arg a) := by
  rw [Real.sin_sub, ← norm_mul_cos_arg a, ← norm_mul_sin_arg a, ← norm_mul_cos_arg w,
    ← norm_mul_sin_arg w]
  ring

theorem lvdot (N w : ℂ) :
    N.re * w.re + N.im * w.im = ‖w‖ * (‖N‖ * Real.cos (arg w - arg N)) := by
  rw [Real.cos_sub, ← norm_mul_cos_arg N, ← norm_mul_sin_arg N, ← norm_mul_cos_arg w,
    ← norm_mul_sin_arg w]
  ring

theorem lvargb {w : ℂ} (hw : 0 ≤ w.re) : -(Real.pi / 2) ≤ arg w ∧ arg w ≤ Real.pi / 2 :=
  abs_le.1 (abs_arg_le_pi_div_two_iff.2 hw)

theorem lvcosr (y : ℝ) (h1 : -(Real.pi + Real.pi / 2) ≤ y) (h2 : y ≤ Real.pi + Real.pi / 2)
    (hc : 0 < Real.cos y) : -(Real.pi / 2) < y ∧ y < Real.pi / 2 := by
  constructor
  · by_contra h
    push_neg at h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -y) (by linarith) (by linarith)
    rw [Real.cos_neg] at this
    linarith
  · by_contra h
    push_neg at h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h h2
    linarith

theorem lvsinnp (x : ℝ) (h1 : -Real.pi ≤ x) (h2 : x ≤ 0) : Real.sin x ≤ 0 := by
  rcases eq_or_lt_of_le h1 with h | h
  · have : Real.sin x = 0 := by rw [← h, Real.sin_neg, Real.sin_pi, neg_zero]
    linarith
  · rcases eq_or_lt_of_le h2 with h' | h'
    · have : Real.sin x = 0 := by rw [h', Real.sin_zero]
      linarith
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt h' h).le

theorem lvorder (ta tb t : ℝ)
    (ha1 : -(Real.pi / 2) ≤ ta) (ha2 : ta ≤ Real.pi / 2)
    (hb1 : -(Real.pi / 2) ≤ tb) (hb2 : tb ≤ Real.pi / 2)
    (ht1 : -(Real.pi / 2) ≤ t) (ht2 : t ≤ Real.pi / 2)
    (s1 : 0 ≤ Real.sin (t - ta)) (s2 : 0 ≤ Real.sin (tb - t)) (s3 : 0 < Real.sin (tb - ta)) :
    ta < tb ∧ ta ≤ t ∧ t ≤ tb := by
  have hab : ta < tb := by
    by_contra h
    push_neg at h
    have := lvsinnp (tb - ta) (by linarith) (by linarith)
    linarith
  refine ⟨hab, ?_, ?_⟩
  · by_contra h
    push_neg at h
    have hpi : -Real.pi < t - ta := by
      by_contra h'
      push_neg at h'
      linarith
    have := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith : t - ta < 0) hpi
    linarith
  · by_contra h
    push_neg at h
    have hpi : -Real.pi < tb - t := by
      by_contra h'
      push_neg at h'
      linarith
    have := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith : tb - t < 0) hpi
    linarith

theorem lvposmul {x d c : ℝ} (hx : 0 ≤ x) (h : x * d = c) (hc : 0 < c) : 0 < d := by
  by_contra h'
  push_neg at h'
  have := mul_nonpos_of_nonneg_of_nonpos hx h'
  linarith

theorem lvabsarg (x z : ℂ) (hx : x ≠ 0) (hz : z ≠ 0) (hxr : 0 ≤ x.re) (hzr : 0 ≤ z.re)
    (h : x.re * z.im - x.im * z.re = 0) : |arg z| = |arg x| := by
  have hs : ‖x‖ * ‖z‖ * Real.sin (arg z - arg x) = 0 := by rw [← lvcross]; exact h
  have hn : 0 < ‖x‖ * ‖z‖ := mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hz)
  have hsin : Real.sin (arg z - arg x) = 0 := by
    rcases mul_eq_zero.1 hs with h0 | h0
    · exact absurd h0 hn.ne'
    · exact h0
  obtain ⟨hx1, hx2⟩ := lvargb hxr
  obtain ⟨hz1, hz2⟩ := lvargb hzr
  by_cases e1 : arg z - arg x = Real.pi
  · have : arg z = -arg x := by linarith
    rw [this, abs_neg]
  by_cases e2 : arg z - arg x = -Real.pi
  · have : arg z = -arg x := by linarith
    rw [this, abs_neg]
  have l1 : -Real.pi < arg z - arg x := by
    rcases lt_or_eq_of_le (show -Real.pi ≤ arg z - arg x by linarith) with h1 | h1
    · exact h1
    · exact absurd h1.symm e2
  have l2 : arg z - arg x < Real.pi := by
    rcases lt_or_eq_of_le (show arg z - arg x ≤ Real.pi by linarith) with h1 | h1
    · exact h1
    · exact absurd h1 e1
  have := (Real.sin_eq_zero_iff_of_lt_of_lt l1 l2).1 hsin
  have : arg z = arg x := by linarith
  rw [this]

theorem lvnorm (a b : ℂ) (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    ‖μ • a + ν • b‖ ≤ μ * ‖a‖ + ν * ‖b‖ := by
  calc ‖μ • a + ν • b‖ ≤ ‖μ • a‖ + ‖ν • b‖ := norm_add_le _ _
    _ = μ * ‖a‖ + ν * ‖b‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hμ, Real.norm_of_nonneg hν]

theorem lvre (a b : ℂ) (μ ν : ℝ) : (μ • a + ν • b).re = μ * a.re + ν * b.re := by
  simp

theorem lvim (a b : ℂ) (μ ν : ℝ) : (μ • a + ν • b).im = μ * a.im + ν * b.im := by
  simp

/-- The collinear case (`a`, `b`, `0` collinear). -/
theorem lvzero (M : ℝ) (hM : 0 ≤ M) (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re)
    (hGa : |arg a| ≤ M * (1 - ‖a‖)) (hGb : |arg b| ≤ M * (1 - ‖b‖))
    (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hs : μ + ν = 1)
    (hc : a.re * b.im - a.im * b.re = 0) :
    |arg (μ • a + ν • b)| ≤ M * (1 - ‖μ • a + ν • b‖) := by
  obtain ⟨z, hz⟩ : ∃ z, z = μ • a + ν • b := ⟨_, rfl⟩
  rw [← hz]
  have hzre : z.re = μ * a.re + ν * b.re := by rw [hz]; exact lvre a b μ ν
  have hzim : z.im = μ * a.im + ν * b.im := by rw [hz]; exact lvim a b μ ν
  have hzr : 0 ≤ z.re := by rw [hzre]; exact add_nonneg (mul_nonneg hμ ha) (mul_nonneg hν hb)
  have hn : ‖z‖ ≤ μ * ‖a‖ + ν * ‖b‖ := by rw [hz]; exact lvnorm a b μ ν hμ hν
  by_cases hz0 : z = 0
  · rw [hz0, arg_zero, norm_zero, abs_zero]
    simpa using hM
  have caz : a.re * z.im - a.im * z.re = 0 := by
    rw [hzre, hzim]
    linear_combination ν * hc
  have cbz : b.re * z.im - b.im * z.re = 0 := by
    rw [hzre, hzim]
    linear_combination (-μ) * hc
  have hμ1 : μ ≤ 1 := by linarith
  have hν1 : ν ≤ 1 := by linarith
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := by
      intro hb0
      apply hz0
      rw [hz, ha0, hb0]
      simp
    have e := lvabsarg b z hb0 hz0 hb hzr cbz
    rw [ha0, norm_zero] at hn
    have k : M * ‖z‖ ≤ M * ‖b‖ := by
      apply mul_le_mul_of_nonneg_left _ hM
      have := mul_le_mul_of_nonneg_right hν1 (norm_nonneg b)
      linarith
    rw [e]
    linarith
  by_cases hb0 : b = 0
  · have e := lvabsarg a z ha0 hz0 ha hzr caz
    rw [hb0, norm_zero] at hn
    have k : M * ‖z‖ ≤ M * ‖a‖ := by
      apply mul_le_mul_of_nonneg_left _ hM
      have := mul_le_mul_of_nonneg_right hμ1 (norm_nonneg a)
      linarith
    rw [e]
    linarith
  have ea := lvabsarg a z ha0 hz0 ha hzr caz
  have eb := lvabsarg b z hb0 hz0 hb hzr cbz
  have k1 : μ * |arg a| ≤ μ * (M * (1 - ‖a‖)) := mul_le_mul_of_nonneg_left hGa hμ
  have k2 : ν * |arg b| ≤ ν * (M * (1 - ‖b‖)) := mul_le_mul_of_nonneg_left hGb hν
  have k3 : M * ‖z‖ ≤ M * (μ * ‖a‖ + ν * ‖b‖) := mul_le_mul_of_nonneg_left hn hM
  have k4 : μ * M + ν * M = M := by rw [← add_mul, hs, one_mul]
  have e : |arg z| = μ * |arg a| + ν * |arg b| := by
    rw [← ea, ← eb]
    linear_combination (-|arg z|) * hs
  linarith

/-- The main case: `0` is strictly on one side of the line through `a` and `b`. -/
theorem lvpos (M : ℝ) (hM : 0 ≤ M) (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re)
    (hGa : |arg a| ≤ M * (1 - ‖a‖)) (hGb : |arg b| ≤ M * (1 - ‖b‖))
    (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hs : μ + ν = 1)
    (hc : 0 < a.re * b.im - a.im * b.re) :
    |arg (μ • a + ν • b)| ≤ M * (1 - ‖μ • a + ν • b‖) := by
  obtain ⟨z, hz⟩ : ∃ z, z = μ • a + ν • b := ⟨_, rfl⟩
  rw [← hz]
  obtain ⟨c, hcdef⟩ : ∃ c, c = a.re * b.im - a.im * b.re := ⟨_, rfl⟩
  rw [← hcdef] at hc
  have hzre : z.re = μ * a.re + ν * b.re := by rw [hz]; exact lvre a b μ ν
  have hzim : z.im = μ * a.im + ν * b.im := by rw [hz]; exact lvim a b μ ν
  have hzr : 0 ≤ z.re := by rw [hzre]; exact add_nonneg (mul_nonneg hμ ha) (mul_nonneg hν hb)
  obtain ⟨N, hNre, hNim⟩ : ∃ N : ℂ, N.re = b.im - a.im ∧ N.im = -(b.re - a.re) :=
    ⟨⟨_, _⟩, rfl, rfl⟩
  have dA : N.re * a.re + N.im * a.im = c := by rw [hNre, hNim, hcdef]; ring
  have dB : N.re * b.re + N.im * b.im = c := by rw [hNre, hNim, hcdef]; ring
  have dZ : N.re * z.re + N.im * z.im = c := by
    rw [hNre, hNim, hzre, hzim, hcdef]
    linear_combination (a.re * b.im - a.im * b.re) * hs
  rw [lvdot N a] at dA
  rw [lvdot N b] at dB
  rw [lvdot N z] at dZ
  have hDa := lvposmul (norm_nonneg a) dA hc
  have hDb := lvposmul (norm_nonneg b) dB hc
  have hDz := lvposmul (norm_nonneg z) dZ hc
  have hca := lvposmul (norm_nonneg N) rfl hDa
  have hcb := lvposmul (norm_nonneg N) rfl hDb
  have ha0 : a ≠ 0 := by
    intro h; rw [h, norm_zero, zero_mul] at dA; linarith
  have hb0 : b ≠ 0 := by
    intro h; rw [h, norm_zero, zero_mul] at dB; linarith
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero, zero_mul] at dZ; linarith
  have hna := norm_pos_iff.2 ha0
  have hnb := norm_pos_iff.2 hb0
  have hnz := norm_pos_iff.2 hz0
  obtain ⟨ta1, ta2⟩ := lvargb ha
  obtain ⟨tb1, tb2⟩ := lvargb hb
  obtain ⟨tz1, tz2⟩ := lvargb hzr
  have hα1 := neg_pi_lt_arg N
  have hα2 := arg_le_pi N
  obtain ⟨ra1, ra2⟩ := lvcosr (arg a - arg N) (by linarith) (by linarith) hca
  obtain ⟨rb1, rb2⟩ := lvcosr (arg b - arg N) (by linarith) (by linarith) hcb
  -- lvcross products
  have cAZ : ‖a‖ * ‖z‖ * Real.sin (arg z - arg a) = ν * c := by
    rw [← lvcross, hzre, hzim, hcdef]; ring
  have cZB : ‖z‖ * ‖b‖ * Real.sin (arg b - arg z) = μ * c := by
    rw [← lvcross, hzre, hzim, hcdef]; ring
  have cAB : ‖a‖ * ‖b‖ * Real.sin (arg b - arg a) = c := by
    rw [← lvcross, hcdef]
  have s1 : 0 ≤ Real.sin (arg z - arg a) := by
    by_contra h
    push_neg at h
    have := mul_neg_of_pos_of_neg (mul_pos hna hnz) h
    linarith [mul_nonneg hν hc.le]
  have s2 : 0 ≤ Real.sin (arg b - arg z) := by
    by_contra h
    push_neg at h
    have := mul_neg_of_pos_of_neg (mul_pos hnz hnb) h
    linarith [mul_nonneg hμ hc.le]
  have s3 : 0 < Real.sin (arg b - arg a) := lvposmul (mul_nonneg hna.le hnb.le) cAB hc
  obtain ⟨hab, hat, htb⟩ := lvorder (arg a) (arg b) (arg z) ta1 ta2 tb1 tb2 tz1 tz2 s1 s2 s3
  -- the weight of `b` in angle
  have hd : 0 < arg b - arg a := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s, s = (arg z - arg a) / (arg b - arg a) := ⟨_, rfl⟩
  have hss : s * (arg b - arg a) = arg z - arg a := by
    rw [hsdef]; exact div_mul_cancel₀ _ hd.ne'
  have hs0 : 0 ≤ s := by rw [hsdef]; exact div_nonneg (by linarith) hd.le
  have hs1 : s ≤ 1 := by rw [hsdef, div_le_one hd]; linarith
  have h1s : 0 ≤ 1 - s := by linarith
  have ht : arg z = (1 - s) * arg a + s * arg b := by linear_combination -hss
  -- concavity of cos
  have hcos : (1 - s) * Real.cos (arg a - arg N) + s * Real.cos (arg b - arg N) ≤
      Real.cos (arg z - arg N) := by
    have h := strictConcaveOn_cos_Icc.concaveOn.2
      (⟨ra1.le, ra2.le⟩ : arg a - arg N ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
      (⟨rb1.le, rb2.le⟩ : arg b - arg N ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
      h1s hs0 (by ring)
    simp only [smul_eq_mul] at h
    have harg : (1 - s) * (arg a - arg N) + s * (arg b - arg N) = arg z - arg N := by
      rw [ht]; ring
    rw [harg] at h
    exact h
  have hE : (1 - s) * (‖N‖ * Real.cos (arg a - arg N)) + s * (‖N‖ * Real.cos (arg b - arg N)) ≤
      ‖N‖ * Real.cos (arg z - arg N) := by
    calc (1 - s) * (‖N‖ * Real.cos (arg a - arg N)) + s * (‖N‖ * Real.cos (arg b - arg N))
        = ‖N‖ * ((1 - s) * Real.cos (arg a - arg N) + s * Real.cos (arg b - arg N)) := by ring
      _ ≤ ‖N‖ * Real.cos (arg z - arg N) := mul_le_mul_of_nonneg_left hcos (norm_nonneg N)
  -- abbreviations
  obtain ⟨Da, hDa'⟩ : ∃ D, D = ‖N‖ * Real.cos (arg a - arg N) := ⟨_, rfl⟩
  obtain ⟨Db, hDb'⟩ : ∃ D, D = ‖N‖ * Real.cos (arg b - arg N) := ⟨_, rfl⟩
  obtain ⟨Dz, hDz'⟩ : ∃ D, D = ‖N‖ * Real.cos (arg z - arg N) := ⟨_, rfl⟩
  rw [← hDa'] at dA hDa hE
  rw [← hDb'] at dB hDb hE
  rw [← hDz'] at dZ hDz hE
  -- the norm of `z` is at most the angle-weighted average of the norms
  have hx : 0 ≤ ‖a‖ * Db := mul_nonneg hna.le hDb.le
  have hy : 0 ≤ ‖b‖ * Da := mul_nonneg hnb.le hDa.le
  have hxy : (‖a‖ * Db) * (‖b‖ * Da) = c ^ 2 := by
    calc (‖a‖ * Db) * (‖b‖ * Da) = (‖a‖ * Da) * (‖b‖ * Db) := by ring
      _ = c ^ 2 := by rw [dA, dB]; ring
  have hprod : (‖a‖ * Db + ‖b‖ * Da - 2 * c) * (‖a‖ * Db + ‖b‖ * Da + 2 * c) ≥ 0 := by
    have e : (‖a‖ * Db + ‖b‖ * Da - 2 * c) * (‖a‖ * Db + ‖b‖ * Da + 2 * c) =
        (‖a‖ * Db - ‖b‖ * Da) ^ 2 := by linear_combination 4 * hxy
    rw [e]
    exact sq_nonneg _
  have hsum : 2 * c ≤ ‖a‖ * Db + ‖b‖ * Da := by
    by_contra h
    push_neg at h
    have := mul_neg_of_neg_of_pos (by linarith : ‖a‖ * Db + ‖b‖ * Da - 2 * c < 0)
      (by linarith : 0 < ‖a‖ * Db + ‖b‖ * Da + 2 * c)
    linarith
  have hEpos : 0 < (1 - s) * Da + s * Db := by
    rcases eq_or_lt_of_le hs0 with h0 | h0
    · rw [← h0]; simp [hDa]
    · have := mul_pos h0 hDb
      have := mul_nonneg h1s hDa.le
      linarith
  have hzE : ‖z‖ * ((1 - s) * Da + s * Db) ≤ c := by
    have := mul_le_mul_of_nonneg_left hE hnz.le
    linarith
  have hRE : c ≤ ((1 - s) * ‖a‖ + s * ‖b‖) * ((1 - s) * Da + s * Db) := by
    have e : ((1 - s) * ‖a‖ + s * ‖b‖) * ((1 - s) * Da + s * Db) =
        (1 - s) ^ 2 * (‖a‖ * Da) + s ^ 2 * (‖b‖ * Db) + s * (1 - s) * (‖a‖ * Db + ‖b‖ * Da) := by
      ring
    rw [e, dA, dB]
    linarith [mul_le_mul_of_nonneg_left hsum (mul_nonneg hs0 h1s)]
  have hnorm : ‖z‖ ≤ (1 - s) * ‖a‖ + s * ‖b‖ := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_right h hEpos
    linarith
  -- the angle is the same average of the angles
  have habs : |arg z| ≤ (1 - s) * |arg a| + s * |arg b| := by
    have p1 : (1 - s) * arg a ≤ (1 - s) * |arg a| := mul_le_mul_of_nonneg_left (le_abs_self _) h1s
    have p2 : s * arg b ≤ s * |arg b| := mul_le_mul_of_nonneg_left (le_abs_self _) hs0
    have p3 : (1 - s) * (-|arg a|) ≤ (1 - s) * arg a :=
      mul_le_mul_of_nonneg_left (neg_abs_le _) h1s
    have p4 : s * (-|arg b|) ≤ s * arg b := mul_le_mul_of_nonneg_left (neg_abs_le _) hs0
    rw [ht]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have k1 : (1 - s) * |arg a| ≤ (1 - s) * (M * (1 - ‖a‖)) := mul_le_mul_of_nonneg_left hGa h1s
  have k2 : s * |arg b| ≤ s * (M * (1 - ‖b‖)) := mul_le_mul_of_nonneg_left hGb hs0
  have k3 : M * ‖z‖ ≤ M * ((1 - s) * ‖a‖ + s * ‖b‖) := mul_le_mul_of_nonneg_left hnorm hM
  linarith

theorem lvseg (M : ℝ) (hM : 0 ≤ M) (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re)
    (hGa : |arg a| ≤ M * (1 - ‖a‖)) (hGb : |arg b| ≤ M * (1 - ‖b‖))
    (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hs : μ + ν = 1) :
    |arg (μ • a + ν • b)| ≤ M * (1 - ‖μ • a + ν • b‖) ∧ 0 ≤ (μ • a + ν • b).re := by
  refine ⟨?_, by rw [lvre]; exact add_nonneg (mul_nonneg hμ ha) (mul_nonneg hν hb)⟩
  rcases lt_trichotomy (a.re * b.im - a.im * b.re) 0 with hc | hc | hc
  · rw [add_comm]
    apply lvpos M hM b a hb ha hGb hGa ν μ hν hμ (by linarith)
    linarith
  · exact lvzero M hM a b ha hb hGa hGb μ ν hμ hν hs hc
  · exact lvpos M hM a b ha hb hGa hGb μ ν hμ hν hs hc

end LV33mo344268

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_344268_c2.main := by
  intro z₁ z₂ h1 h2 ha1 ha2 _ z hz _
  have hp1 : 0 < 1 - ‖z₁‖ := by linarith
  have hp2 : 0 < 1 - ‖z₂‖ := by linarith
  have hM0 : 0 ≤ max (|arg z₁| / (1 - ‖z₁‖)) (|arg z₂| / (1 - ‖z₂‖)) :=
    le_max_of_le_left (div_nonneg (abs_nonneg _) hp1.le)
  obtain ⟨M, hMdef⟩ : ∃ M, M = max (|arg z₁| / (1 - ‖z₁‖)) (|arg z₂| / (1 - ‖z₂‖)) := ⟨_, rfl⟩
  rw [← hMdef] at hM0 ⊢
  have hG1 : |arg z₁| ≤ M * (1 - ‖z₁‖) := by
    have := le_max_left (|arg z₁| / (1 - ‖z₁‖)) (|arg z₂| / (1 - ‖z₂‖))
    rw [← hMdef, div_le_iff₀ hp1] at this
    exact this
  have hG2 : |arg z₂| ≤ M * (1 - ‖z₂‖) := by
    have := le_max_right (|arg z₁| / (1 - ‖z₁‖)) (|arg z₂| / (1 - ‖z₂‖))
    rw [← hMdef, div_le_iff₀ hp2] at this
    exact this
  have hr1 : 0 ≤ z₁.re := abs_arg_le_pi_div_two_iff.1 ha1
  have hr2 : 0 ≤ z₂.re := abs_arg_le_pi_div_two_iff.1 ha2
  have hG0 : |arg (1 : ℂ)| ≤ M * (1 - ‖(1 : ℂ)‖) := by simp
  rw [convexHull_insert (Set.insert_nonempty z₂ {1}), convexJoin_singleton_left, convexHull_pair] at hz
  obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 hz
  obtain ⟨μ, ν, hμ, hν, hμν, rfl⟩ := hw
  obtain ⟨hGw, hrw⟩ := LV33mo344268.lvseg M hM0 z₂ 1 hr2 (by simp) hG2 hG0 μ ν hμ hν hμν
  have hnw : ‖μ • z₂ + ν • (1 : ℂ)‖ ≤ 1 := by
    have := LV33mo344268.lvnorm z₂ 1 μ ν hμ hν
    rw [norm_one] at this
    have := mul_le_mul_of_nonneg_left h2.le hμ
    linarith
  obtain ⟨μ', ν', hμ', hν', hμν', rfl⟩ := hzw
  obtain ⟨hGz, -⟩ := LV33mo344268.lvseg M hM0 z₁ _ hr1 hrw hG1 hGw μ' ν' hμ' hν' hμν'
  have hnz : ‖μ' • z₁ + ν' • (μ • z₂ + ν • (1 : ℂ))‖ ≤ 1 := by
    have := LV33mo344268.lvnorm z₁ (μ • z₂ + ν • (1 : ℂ)) μ' ν' hμ' hν'
    have := mul_le_mul_of_nonneg_left h1.le hμ'
    have := mul_le_mul_of_nonneg_left hnw hν'
    linarith
  rcases eq_or_lt_of_le (sub_nonneg.2 hnz) with h0 | h0
  · rw [← h0, div_zero]
    exact hM0
  · rw [div_le_iff₀ h0]
    exact hGz
