import OMAStatements.S_mo_464723
import Mathlib

/-! Own proof of mo-464723 (lane D188).
1. Bezout: `a v₀ + b v₁ = 1` gives `w₀ = (-b, a)`; if `det(v, x) = 0` then `x = (a x₀ + b x₁) v`.
2. `N(w' + k v) ≥ |k| N(v) - N(w')` reduces the minimisation over associated classes to a finite
   range; along the line `t ↦ N(w₀ + t v)` (Lipschitz) a minimiser exists on a compact interval,
   and rounding the minimiser gives `N(w₀) ≤ h + N(v)/2`.
3. For a Markoff triple, `(y - 2)(xz - y - 2) = (x - z)² + 4 > 0`; the discriminant gives
   `x²y² ≥ 4(x² + y²)`.
4. Along the Vieta orbit `aₙ₊₂ - 2aₙ₊₁ + aₙ = (x - 2) aₙ₊₁ > 0`, so the differences are strictly
   increasing; local and global minima coincide and a minimum exists. -/

namespace OMA.S_mo_464723.Proof

open OMA.S_mo_464723

theorem det_add_smul (v w : Fin 2 → ℤ) (k : ℤ) : det2 v (w + k • v) = det2 v w := by
  simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem det_neg (v w : Fin 2 → ℤ) : det2 v (-w) = -det2 v w := by
  simp only [det2, Pi.neg_apply]
  ring

theorem det_sub (v w u : Fin 2 → ℤ) : det2 v (w - u) = det2 v w - det2 v u := by
  simp only [det2, Pi.sub_apply]
  ring

theorem det_add (v w u : Fin 2 → ℤ) : det2 v (w + u) = det2 v w + det2 v u := by
  simp only [det2, Pi.add_apply]
  ring

theorem par {v : Fin 2 → ℤ} (hv : IsPrimitive v) (x : Fin 2 → ℤ) (h : det2 v x = 0) :
    ∃ k : ℤ, x = k • v := by
  obtain ⟨a, b, hab⟩ := hv
  have h' : v 0 * x 1 - v 1 * x 0 = 0 := h
  refine ⟨a * x 0 + b * x 1, ?_⟩
  funext i
  fin_cases i
  · show x 0 = (a * x 0 + b * x 1) * v 0
    linear_combination (-(x 0)) * hab - b * h'
  · show x 1 = (a * x 0 + b * x 1) * v 1
    linear_combination (-(x 1)) * hab + a * h'

theorem abs_one_cases {d : ℤ} (h : |d| = 1) : d = 1 ∨ d = -1 :=
  (abs_eq zero_le_one).1 h

theorem part1 :
    ∀ v : Fin 2 → ℤ, IsPrimitive v →
      (∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀) ∧
      (∀ w : Fin 2 → ℤ, IsAssociated v w → IsPrimitive w) ∧
      (∀ w₀ w : Fin 2 → ℤ, IsAssociated v w₀ →
        (IsAssociated v w ↔
          ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v)) := by
  intro v hv
  refine ⟨?_, fun w hw => ?_, fun w₀ w h₀ => ⟨fun hw => ?_, ?_⟩⟩
  · obtain ⟨a, b, hab⟩ := hv
    refine ⟨![-b, a], ?_⟩
    have e : det2 v ![-b, a] = 1 := by
      show v 0 * a - v 1 * -b = 1
      linear_combination hab
    show |det2 v ![-b, a]| = 1
    rw [e, abs_one]
  · have hd : v 0 * w 1 - v 1 * w 0 = 1 ∨ v 0 * w 1 - v 1 * w 0 = -1 := abs_one_cases hw
    rcases hd with hd | hd
    · exact ⟨-(v 1), v 0, by linear_combination hd⟩
    · exact ⟨v 1, -(v 0), by linear_combination -hd⟩
  · rcases abs_one_cases hw with hd | hd <;> rcases abs_one_cases h₀ with hd₀ | hd₀
    · obtain ⟨k, hk⟩ := par hv (w - w₀) (by rw [det_sub, hd, hd₀, sub_self])
      exact ⟨k, Or.inl (by rw [← hk]; abel)⟩
    · obtain ⟨k, hk⟩ := par hv (w + w₀) (by rw [det_add, hd, hd₀, add_neg_cancel])
      exact ⟨k, Or.inr (by rw [← hk]; abel)⟩
    · obtain ⟨k, hk⟩ := par hv (w + w₀) (by rw [det_add, hd, hd₀, neg_add_cancel])
      exact ⟨k, Or.inr (by rw [← hk]; abel)⟩
    · obtain ⟨k, hk⟩ := par hv (w - w₀) (by rw [det_sub, hd, hd₀, sub_self])
      exact ⟨k, Or.inl (by rw [← hk]; abel)⟩
  · rintro ⟨k, hk | hk⟩
    · show |det2 v w| = 1
      rw [hk, det_add_smul]
      exact h₀
    · show |det2 v w| = 1
      rw [hk, det_add_smul, det_neg, abs_neg]
      exact h₀

theorem toR2_add (w u : Fin 2 → ℤ) : toR2 (w + u) = toR2 w + toR2 u := by
  funext i
  simp [toR2]

theorem toR2_smul (k : ℤ) (w : Fin 2 → ℤ) : toR2 (k • w) = (k : ℝ) • toR2 w := by
  funext i
  simp [toR2]

theorem toR2_neg (w : Fin 2 → ℤ) : toR2 (-w) = -toR2 w := by
  funext i
  simp [toR2]

theorem toR2_sub (w u : Fin 2 → ℤ) : toR2 (w - u) = toR2 w - toR2 u := by
  funext i
  simp [toR2]

theorem lower (N : Seminorm ℝ (Fin 2 → ℝ)) (a b : Fin 2 → ℝ) (t : ℝ) :
    |t| * N b - N a ≤ N (a + t • b) := by
  have h1 : N (t • b) ≤ N (a + t • b) + N a := by
    calc N (t • b) = N ((a + t • b) - a) := by congr 1; abel
      _ ≤ N (a + t • b) + N a := map_sub_le_add N _ _
  rw [map_smul_eq_mul, Real.norm_eq_abs] at h1
  linarith

theorem lip (N : Seminorm ℝ (Fin 2 → ℝ)) (a b : Fin 2 → ℝ) (s t : ℝ) :
    N (a + t • b) ≤ N (a + s • b) + |t - s| * N b := by
  have e : a + t • b = (a + s • b) + (t - s) • b := by
    rw [sub_smul]
    abel
  rw [e]
  calc N ((a + s • b) + (t - s) • b) ≤ N (a + s • b) + N ((t - s) • b) := map_add_le_add N _ _
    _ = N (a + s • b) + |t - s| * N b := by rw [map_smul_eq_mul, Real.norm_eq_abs]

theorem part2 :
    ∀ (N : Seminorm ℝ (Fin 2 → ℝ)), (∀ u, N u = 0 → u = 0) →
      ∀ v : Fin 2 → ℤ, IsPrimitive v →
        ∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀ ∧
          (∀ w : Fin 2 → ℤ, IsAssociated v w → N (toR2 w₀) ≤ N (toR2 w)) ∧
          N (toR2 w₀) ≤ N (toR2 (w₀ + v)) ∧
          N (toR2 w₀) ≤ N (toR2 (w₀ - v)) ∧
          ∃ h : ℝ,
            (∀ w : Fin 2 → ℤ, IsAssociated v w →
              ∀ t : ℝ, h ≤ N (toR2 w + t • toR2 v)) ∧
            (∃ t₀ : ℝ, N (toR2 w₀ + t₀ • toR2 v) = h) ∧
            h ≤ N (toR2 w₀) ∧
            N (toR2 w₀) ≤ h + N (toR2 v) / 2 := by
  intro N hN v hv
  obtain ⟨hex, -, hiff⟩ := part1 v hv
  have hNv : 0 < N (toR2 v) := by
    rcases (apply_nonneg N (toR2 v)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 := hN _ h.symm
      have e0 : v 0 = 0 := by
        have := congrFun h0 0
        simpa [toR2] using this
      have e1 : v 1 = 0 := by
        have := congrFun h0 1
        simpa [toR2] using this
      obtain ⟨a, b, hab⟩ := hv
      rw [e0, e1] at hab
      simp at hab
  obtain ⟨w', hw'⟩ := hex
  let f : ℤ → ℝ := fun k => N (toR2 (w' + k • v))
  have hf : ∀ k : ℤ, f k = N (toR2 w' + (k : ℝ) • toR2 v) := fun k => by
    show N (toR2 (w' + k • v)) = _
    rw [toR2_add, toR2_smul]
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * N (toR2 w') / N (toR2 v))
  obtain ⟨k₀, -, hk₀⟩ := (Finset.Icc (-(K : ℤ)) K).exists_min_image f ⟨0, by simp⟩
  have hmin : ∀ k : ℤ, f k₀ ≤ f k := by
    intro k
    by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
    · exact hk₀ k hk
    · have h0 : f k₀ ≤ f 0 := hk₀ 0 (by simp)
      have hf0 : f 0 = N (toR2 w') := by rw [hf]; simp
      have hkK : (K : ℝ) ≤ |(k : ℝ)| := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hk
        have : (K : ℤ) ≤ |k| := by
          rcases hk with hk | hk
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        rw [← Int.cast_abs]
        exact_mod_cast this
      have hl := lower N (toR2 w') (toR2 v) (k : ℝ)
      rw [← hf] at hl
      have hKN : 2 * N (toR2 w') ≤ K * N (toR2 v) := by
        rw [div_le_iff₀ hNv] at hK
        linarith
      have : (K : ℝ) * N (toR2 v) ≤ |(k : ℝ)| * N (toR2 v) :=
        mul_le_mul_of_nonneg_right hkK hNv.le
      linarith
  set w₀ := w' + k₀ • v with hw₀
  have hw₀a : IsAssociated v w₀ := (hiff w' w₀ hw').2 ⟨k₀, Or.inl rfl⟩
  have hiff₀ : ∀ w, IsAssociated v w ↔ ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v :=
    fun w => hiff w₀ w hw₀a
  have hglob : ∀ w : Fin 2 → ℤ, IsAssociated v w → N (toR2 w₀) ≤ N (toR2 w) := by
    intro w hw
    obtain ⟨k, hk | hk⟩ := (hiff w' w hw').1 hw
    · rw [hk]
      exact hmin k
    · have e : toR2 w = -toR2 (w' + (-k) • v) := by
        rw [hk, ← toR2_neg]
        congr 1
        rw [neg_add, neg_smul, neg_neg]
      rw [e, map_neg_eq_map]
      exact hmin (-k)
  have hassoc_shift : ∀ k : ℤ, IsAssociated v (w₀ + k • v) := fun k =>
    (hiff₀ (w₀ + k • v)).2 ⟨k, Or.inl rfl⟩
  -- the line through `w₀`
  let g : ℝ → ℝ := fun t => N (toR2 w₀ + t • toR2 v)
  have hg_lip : ∀ s t, g t ≤ g s + |t - s| * N (toR2 v) := fun s t => lip N _ _ s t
  have hg_cont : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨N (toR2 v), (apply_nonneg N _)⟩)
      fun s t => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := hg_lip t s
    have h2 := hg_lip s t
    rw [abs_sub_comm t s] at h2
    show |g s - g t| ≤ N (toR2 v) * |s - t|
    rw [abs_sub_le_iff]
    constructor <;> linarith
  obtain ⟨T, hT⟩ := exists_nat_ge (2 * N (toR2 w₀) / N (toR2 v))
  obtain ⟨t₀, ht₀mem, ht₀⟩ := (isCompact_Icc (a := -(T : ℝ)) (b := T)).exists_isMinOn
    ⟨0, by constructor <;> simp⟩ hg_cont.continuousOn
  have hg0 : g 0 = N (toR2 w₀) := by
    show N (toR2 w₀ + (0 : ℝ) • toR2 v) = _
    rw [zero_smul, add_zero]
  have hgmin : ∀ t, g t₀ ≤ g t := by
    intro t
    by_cases ht : t ∈ Set.Icc (-(T : ℝ)) T
    · exact isMinOn_iff.mp ht₀ t ht
    · have h0 : g t₀ ≤ g 0 := isMinOn_iff.mp ht₀ 0 ⟨by simp, by simp⟩
      have hTt : (T : ℝ) ≤ |t| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with ht | ht
        · rw [abs_of_neg (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)])]; linarith
        · rw [abs_of_pos (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)])]; linarith
      have hl := lower N (toR2 w₀) (toR2 v) t
      have hTN : 2 * N (toR2 w₀) ≤ T * N (toR2 v) := by
        rw [div_le_iff₀ hNv] at hT
        linarith
      have : (T : ℝ) * N (toR2 v) ≤ |t| * N (toR2 v) := mul_le_mul_of_nonneg_right hTt hNv.le
      show g t₀ ≤ N (toR2 w₀ + t • toR2 v)
      linarith
  refine ⟨w₀, hw₀a, hglob, ?_, ?_, g t₀, fun w hw t => ?_, ⟨t₀, rfl⟩, ?_, ?_⟩
  · have := hglob _ (hassoc_shift 1)
    rwa [one_smul] at this
  · have := hglob _ (hassoc_shift (-1))
    rwa [neg_smul, one_smul, ← sub_eq_add_neg] at this
  · obtain ⟨k, hk | hk⟩ := (hiff₀ w).1 hw
    · have e : toR2 w + t • toR2 v = toR2 w₀ + ((k : ℝ) + t) • toR2 v := by
        rw [hk, toR2_add w₀ (k • v), toR2_smul k v, add_smul]
        abel
      rw [e]
      exact hgmin _
    · have e : toR2 w + t • toR2 v = -(toR2 w₀ + (-((k : ℝ) + t)) • toR2 v) := by
        rw [hk, toR2_add (-w₀) (k • v), toR2_smul k v, toR2_neg w₀, neg_smul, add_smul]
        abel
      rw [e, map_neg_eq_map]
      exact hgmin _
  · rw [← hg0]
    exact hgmin 0
  · have hr := abs_sub_round t₀
    have h1 : N (toR2 w₀) ≤ g (round t₀ : ℤ) := by
      have := hglob _ (hassoc_shift (round t₀))
      rw [toR2_add w₀ (round t₀ • v), toR2_smul (round t₀) v] at this
      exact this
    have h2 := hg_lip t₀ ((round t₀ : ℤ) : ℝ)
    rw [abs_sub_comm] at h2
    have h3 : |t₀ - ((round t₀ : ℤ) : ℝ)| * N (toR2 v) ≤ 1 / 2 * N (toR2 v) :=
      mul_le_mul_of_nonneg_right hr hNv.le
    linarith

theorem part3 :
    ∀ x y z : ℝ, 2 < x → 2 < y → 2 < z → x ^ 2 + y ^ 2 + z ^ 2 = x * y * z →
      (2 < x * z - y ∧ x ^ 2 + z ^ 2 + (x * z - y) ^ 2 = x * z * (x * z - y)) ∧
      (2 < x * y - z ∧ x ^ 2 + (x * y - z) ^ 2 + y ^ 2 = x * (x * y - z) * y) ∧
      1 / x ^ 2 + 1 / y ^ 2 ≤ 1 / 4 ∧
      ∀ l l' : ℝ, 0 < l → 0 < l' →
        x = 2 * Real.cosh (l / 2) → y = 2 * Real.cosh (l' / 2) →
        1 ≤ Real.sinh (l / 2) * Real.sinh (l' / 2) := by
  intro x y z hx hy hz h
  have hd : 4 * (x ^ 2 + y ^ 2) ≤ x ^ 2 * y ^ 2 := by
    nlinarith [sq_nonneg (2 * z - x * y)]
  refine ⟨⟨?_, by linear_combination h⟩, ⟨?_, by linear_combination h⟩, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hy.le) (sub_nonneg.2 hc), sq_nonneg (x - z)]
  · by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hz.le) (sub_nonneg.2 hc), sq_nonneg (x - y)]
  · have hx2 : 0 < x ^ 2 := by positivity
    have hy2 : 0 < y ^ 2 := by positivity
    rw [div_add_div _ _ hx2.ne' hy2.ne', div_le_div_iff₀ (mul_pos hx2 hy2) (by norm_num)]
    linarith
  · intro l l' hl hl' hxl hyl
    have hs : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.2 (by linarith)
    have hs' : 0 < Real.sinh (l' / 2) := Real.sinh_pos_iff.2 (by linarith)
    have e1 : Real.cosh (l / 2) ^ 2 = Real.sinh (l / 2) ^ 2 + 1 := Real.cosh_sq (x := l / 2)
    have e2 : Real.cosh (l' / 2) ^ 2 = Real.sinh (l' / 2) ^ 2 + 1 := Real.cosh_sq (x := l' / 2)
    subst hxl hyl
    have h3 : 4 * ((2 * Real.cosh (l / 2)) ^ 2 + (2 * Real.cosh (l' / 2)) ^ 2) =
        16 * ((Real.sinh (l / 2) ^ 2 + 1) + (Real.sinh (l' / 2) ^ 2 + 1)) := by
      rw [mul_pow, mul_pow, e1, e2]
      ring
    have h4 : (2 * Real.cosh (l / 2)) ^ 2 * (2 * Real.cosh (l' / 2)) ^ 2 =
        16 * ((Real.sinh (l / 2) ^ 2 + 1) * (Real.sinh (l' / 2) ^ 2 + 1)) := by
      rw [mul_pow, mul_pow, e1, e2]
      ring
    rw [h3, h4] at hd
    have key : 1 ≤ (Real.sinh (l / 2) * Real.sinh (l' / 2)) ^ 2 := by nlinarith
    nlinarith [mul_pos hs hs']


theorem step_prev (x : ℝ) (p : ℝ × ℝ) : vietaStep x (vietaPrev x p) = p := by
  obtain ⟨a, b⟩ := p
  exact Prod.ext rfl (by show x * a - (x * a - b) = b; ring)

theorem orbit_succ (x y z : ℝ) (n : ℤ) :
    vietaOrbit x y z (n + 1) = vietaStep x (vietaOrbit x y z n) := by
  rcases n with k | k
  · show (vietaStep x)^[k + 1] (y, z) = vietaStep x ((vietaStep x)^[k] (y, z))
    exact Function.iterate_succ_apply' _ _ _
  · rcases k with _ | k
    · show (vietaStep x)^[0] (y, z) = vietaStep x ((vietaPrev x)^[0 + 1] (y, z))
      exact (step_prev x (y, z)).symm
    · show (vietaPrev x)^[k + 1] (y, z) = vietaStep x ((vietaPrev x)^[k + 1 + 1] (y, z))
      rw [Function.iterate_succ_apply' (vietaPrev x) (k + 1), step_prev]

/-- The Markoff condition with first entry `x` and the bound `> 2`. -/
def Pm (x : ℝ) (p : ℝ × ℝ) : Prop :=
  2 < p.1 ∧ 2 < p.2 ∧ x ^ 2 + p.1 ^ 2 + p.2 ^ 2 = x * p.1 * p.2

theorem Pm_step {x : ℝ} (hx : 2 < x) {p : ℝ × ℝ} (hp : Pm x p) : Pm x (vietaStep x p) := by
  obtain ⟨h1, h2, h3⟩ := hp
  show 2 < p.2 ∧ 2 < x * p.2 - p.1 ∧ x ^ 2 + p.2 ^ 2 + (x * p.2 - p.1) ^ 2 =
    x * p.2 * (x * p.2 - p.1)
  refine ⟨h2, ?_, by linear_combination h3⟩
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hc), sq_nonneg (x - p.2)]

theorem Pm_prev {x : ℝ} (hx : 2 < x) {p : ℝ × ℝ} (hp : Pm x p) : Pm x (vietaPrev x p) := by
  obtain ⟨h1, h2, h3⟩ := hp
  show 2 < x * p.1 - p.2 ∧ 2 < p.1 ∧ x ^ 2 + (x * p.1 - p.2) ^ 2 + p.1 ^ 2 =
    x * (x * p.1 - p.2) * p.1
  refine ⟨?_, h1, by linear_combination h3⟩
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 hc), sq_nonneg (x - p.1)]

theorem conv_min (a : ℤ → ℝ) (hconv : ∀ n, a (n + 1) - a n < a (n + 1 + 1) - a (n + 1))
    (n0 : ℤ) (h1 : a n0 ≤ a (n0 + 1)) (h2 : a n0 ≤ a (n0 - 1)) : ∀ m, a n0 ≤ a m := by
  have hmono : StrictMono (fun n => a (n + 1) - a n) := strictMono_int_of_lt_succ hconv
  have up : ∀ k : ℕ, a n0 ≤ a (n0 + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 : a (n0 + 1) - a n0 ≤ a (n0 + k + 1) - a (n0 + k) :=
        hmono.monotone (show n0 ≤ n0 + (k : ℤ) by omega)
      have e : n0 + ((k + 1 : ℕ) : ℤ) = n0 + k + 1 := by push_cast; ring
      rw [e]
      linarith
  have down : ∀ k : ℕ, a n0 ≤ a (n0 - k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 : a (n0 - k - 1 + 1) - a (n0 - k - 1) ≤ a (n0 - 1 + 1) - a (n0 - 1) :=
        hmono.monotone (show n0 - (k : ℤ) - 1 ≤ n0 - 1 by omega)
      have e1 : n0 - (k : ℤ) - 1 + 1 = n0 - k := by ring
      have e2 : n0 - 1 + 1 = n0 := by ring
      rw [e1, e2] at h3
      have e : n0 - ((k + 1 : ℕ) : ℤ) = n0 - k - 1 := by push_cast; ring
      rw [e]
      linarith
  intro m
  by_cases hm : n0 ≤ m
  · have e : m = n0 + ((m - n0).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    rw [e]
    exact up _
  · have e : m = n0 - ((n0 - m).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    rw [e]
    exact down _

theorem exists_min (a : ℤ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hgrow : ∀ n, a (n + 1) - a n + δ ≤ a (n + 1 + 1) - a (n + 1)) :
    ∃ n0, a n0 ≤ a (n0 + 1) ∧ a n0 ≤ a (n0 - 1) := by
  have hup : ∀ (n : ℤ) (k : ℕ), a (n + 1) - a n + k * δ ≤ a (n + k + 1) - a (n + k) := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hgrow (n + k)
      have e : n + ((k + 1 : ℕ) : ℤ) = n + k + 1 := by push_cast; ring
      rw [e]
      push_cast
      linarith
  have hdown : ∀ (n : ℤ) (k : ℕ), a (n - k + 1) - a (n - k) + k * δ ≤ a (n + 1) - a n := by
    intro n k
    have h := hup (n - k) k
    have e : n - (k : ℤ) + k = n := by ring
    rw [e] at h
    exact h
  by_cases h0 : 0 ≤ a 1 - a 0
  · -- search to the left
    have hex : ∃ k : ℕ, a (-(k : ℤ) - 1 + 1) - a (-(k : ℤ) - 1) ≤ 0 := by
      obtain ⟨k, hk⟩ := exists_nat_ge ((a 0 - a (-1)) / δ)
      refine ⟨k, ?_⟩
      have h := hdown (-1) k
      have e1 : (-1 : ℤ) - k + 1 = -(k : ℤ) - 1 + 1 := by ring
      have e2 : (-1 : ℤ) - k = -(k : ℤ) - 1 := by ring
      have e3 : (-1 : ℤ) + 1 = 0 := by norm_num
      rw [e1, e2, e3] at h
      rw [div_le_iff₀ hδ] at hk
      linarith
    classical
    let k0 := Nat.find hex
    have hk0 : a (-(k0 : ℤ) - 1 + 1) - a (-(k0 : ℤ) - 1) ≤ 0 := Nat.find_spec hex
    refine ⟨-(k0 : ℤ), ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k0 with hz | hpos
      · rw [hz]
        simpa using h0
      · have hmin := Nat.find_min hex (show k0 - 1 < k0 by omega)
        push_neg at hmin
        have e1 : -((k0 - 1 : ℕ) : ℤ) - 1 + 1 = -(k0 : ℤ) + 1 := by
          rw [Nat.cast_sub (show 1 ≤ k0 by omega)]
          ring
        have e2 : -((k0 - 1 : ℕ) : ℤ) - 1 = -(k0 : ℤ) := by
          rw [Nat.cast_sub (show 1 ≤ k0 by omega)]
          ring
        rw [e1, e2] at hmin
        linarith
    · have e : -(k0 : ℤ) - 1 + 1 = -(k0 : ℤ) := by ring
      rw [e] at hk0
      linarith
  · -- search to the right
    push_neg at h0
    have hex : ∃ k : ℕ, 0 ≤ a ((k : ℤ) + 1) - a (k : ℤ) := by
      obtain ⟨k, hk⟩ := exists_nat_ge ((a 0 - a 1) / δ)
      refine ⟨k, ?_⟩
      have h := hup 0 k
      rw [zero_add, zero_add] at h
      rw [div_le_iff₀ hδ] at hk
      linarith
    classical
    let k0 := Nat.find hex
    have hk0 : 0 ≤ a ((k0 : ℤ) + 1) - a (k0 : ℤ) := Nat.find_spec hex
    refine ⟨(k0 : ℤ), by linarith, ?_⟩
    rcases Nat.eq_zero_or_pos k0 with hz | hpos
    · exfalso
      rw [hz] at hk0
      simp at hk0
      linarith
    · have hmin := Nat.find_min hex (show k0 - 1 < k0 by omega)
      push_neg at hmin
      have e1 : ((k0 - 1 : ℕ) : ℤ) + 1 = (k0 : ℤ) := by
        rw [Nat.cast_sub (show 1 ≤ k0 by omega)]
        ring
      have e2 : ((k0 - 1 : ℕ) : ℤ) = (k0 : ℤ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ k0 by omega)]
        ring
      rw [e1, e2] at hmin
      linarith

theorem part4 :
    ∀ x y z : ℝ, 2 < x → 2 < y → 2 < z → x ^ 2 + y ^ 2 + z ^ 2 = x * y * z →
      (∀ n : ℤ, 2 < (vietaOrbit x y z n).1 ∧ 2 < (vietaOrbit x y z n).2 ∧
        x ^ 2 + (vietaOrbit x y z n).1 ^ 2 + (vietaOrbit x y z n).2 ^ 2 =
          x * (vietaOrbit x y z n).1 * (vietaOrbit x y z n).2) ∧
      (∃ n₀ : ℤ, ∀ n : ℤ, (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z n).1) ∧
      (∀ n₀ : ℤ,
        ((vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z (n₀ + 1)).1 ∧
         (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z (n₀ - 1)).1) ↔
        (∀ n : ℤ, (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z n).1)) := by
  intro x y z hx hy hz h
  have h0 : Pm x (y, z) := ⟨hy, hz, h⟩
  have hstep : ∀ k : ℕ, Pm x ((vietaStep x)^[k] (y, z)) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Pm_step hx ih
  have hprev : ∀ k : ℕ, Pm x ((vietaPrev x)^[k] (y, z)) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Pm_prev hx ih
  have hP : ∀ n : ℤ, Pm x (vietaOrbit x y z n) := by
    intro n
    rcases n with k | k
    · exact hstep k
    · exact hprev (k + 1)
  let a : ℤ → ℝ := fun n => (vietaOrbit x y z n).1
  have hsucc : ∀ n, a (n + 1) = (vietaOrbit x y z n).2 := by
    intro n
    show (vietaOrbit x y z (n + 1)).1 = _
    rw [orbit_succ]
    rfl
  have hrec : ∀ n, a (n + 1 + 1) = x * a (n + 1) - a n := by
    intro n
    rw [hsucc (n + 1), orbit_succ, hsucc n]
    rfl
  have hgrow : ∀ n, a (n + 1) - a n + 2 * (x - 2) ≤ a (n + 1 + 1) - a (n + 1) := by
    intro n
    rw [hrec]
    have ha : 2 < a (n + 1) := (hP (n + 1)).1
    nlinarith [mul_nonneg (sub_nonneg.2 hx.le) (sub_nonneg.2 ha.le)]
  have hδ : (0 : ℝ) < 2 * (x - 2) := by linarith
  have hconv : ∀ n, a (n + 1) - a n < a (n + 1 + 1) - a (n + 1) := fun n => by
    have := hgrow n
    linarith
  refine ⟨fun n => hP n, ?_, fun n₀ => ⟨fun hh => conv_min a hconv n₀ hh.1 hh.2,
    fun hh => ⟨hh _, hh _⟩⟩⟩
  obtain ⟨n0, h1, h2⟩ := exists_min a _ hδ hgrow
  exact ⟨n0, conv_min a hconv n0 h1 h2⟩

end OMA.S_mo_464723.Proof

open OMA.S_mo_464723.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_464723.main :=
  ⟨part1, part2, part3, part4⟩
