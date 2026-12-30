import OMAStatements.S_oeis_a188571_c2
import Mathlib

/-!
The step `quadStep` is the integer matrix `M` with rows `(1,2,3,0), (1,1,0,3), (1,0,1,2), (0,1,1,1)`.
The matrix with rows `(4,4,0,-12), (2,4,-6,0), (0,-4,4,4), (-2,0,2,4)` times `M` is `8` times the identity.
So modulo an odd prime `p` the reduced step is injective on the finite set `(ZMod p)^4`, the reduced
orbit of `(1,0,0,0)` is purely periodic, and the coordinate (which is `0` at `n = 0`) vanishes
modulo `p` along a full residue class of indices. Modulo `2` all coordinates vanish from `n = 2` on.
The recurrence holds for the whole state, by linearity of the step and a check at `n = 0`.
-/

namespace HB70Q571

open OMA.S_oeis_a188571_c2

theorem qs (v : ℤ × ℤ × ℤ × ℤ) : quadStep v = (v.1 + 2 * v.2.1 + 3 * v.2.2.1,
    v.1 + v.2.1 + 3 * v.2.2.2, v.1 + v.2.2.1 + 2 * v.2.2.2, v.2.1 + v.2.2.1 + v.2.2.2) := by
  obtain ⟨c1, c2, c3, c4⟩ := v
  rfl

theorem qp_succ (n : ℕ) : quadPow (n + 1) = quadStep (quadPow n) := rfl

/-- The step modulo `p`. -/
def stepR (p : ℕ) (w : ZMod p × ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p × ZMod p :=
  (w.1 + 2 * w.2.1 + 3 * w.2.2.1, w.1 + w.2.1 + 3 * w.2.2.2, w.1 + w.2.2.1 + 2 * w.2.2.2,
    w.2.1 + w.2.2.1 + w.2.2.2)

/-- Eight times the inverse step modulo `p`. -/
def invR (p : ℕ) (w : ZMod p × ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p × ZMod p :=
  (4 * w.1 + 4 * w.2.1 - 12 * w.2.2.2, 2 * w.1 + 4 * w.2.1 - 6 * w.2.2.1,
    -4 * w.2.1 + 4 * w.2.2.1 + 4 * w.2.2.2, -2 * w.1 + 2 * w.2.2.1 + 4 * w.2.2.2)

/-- Reduction modulo `p`. -/
def red (p : ℕ) (v : ℤ × ℤ × ℤ × ℤ) : ZMod p × ZMod p × ZMod p × ZMod p :=
  ((v.1 : ZMod p), (v.2.1 : ZMod p), (v.2.2.1 : ZMod p), (v.2.2.2 : ZMod p))

theorem invR_stepR (p : ℕ) (w : ZMod p × ZMod p × ZMod p × ZMod p) :
    invR p (stepR p w) = (8 * w.1, 8 * w.2.1, 8 * w.2.2.1, 8 * w.2.2.2) := by
  obtain ⟨w1, w2, w3, w4⟩ := w
  simp only [invR, stepR, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem red_step (p : ℕ) (v : ℤ × ℤ × ℤ × ℤ) : red p (quadStep v) = stepR p (red p v) := by
  rw [qs]
  obtain ⟨c1, c2, c3, c4⟩ := v
  simp only [red, stepR, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

theorem s_succ (p n : ℕ) : red p (quadPow (n + 1)) = stepR p (red p (quadPow n)) := by
  rw [qp_succ]
  exact red_step p _

theorem eight_ne (p : ℕ) (hp : p.Prime) (hp2 : ¬ p = 2) : (8 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((8 : ℤ) : ZMod p) = 0 := by rw [Int.cast_ofNat]; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have h'' : p ∣ 8 := by exact_mod_cast h'
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h'')
  have h3 := Nat.le_of_dvd (by norm_num) h2
  have h4 := hp.two_le
  omega

theorem stepR_inj (p : ℕ) (hp : p.Prime) (hp2 : ¬ p = 2) : Function.Injective (stepR p) := by
  haveI := Fact.mk hp
  have h8 := eight_ne p hp hp2
  rintro ⟨v1, v2, v3, v4⟩ ⟨w1, w2, w3, w4⟩ h
  have e := congrArg (invR p) h
  rw [invR_stepR, invR_stepR] at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  rw [mul_left_cancel₀ h8 e1, mul_left_cancel₀ h8 e2, mul_left_cancel₀ h8 e3,
    mul_left_cancel₀ h8 e4]

theorem back (p : ℕ) (hp : p.Prime) (hp2 : ¬ p = 2) (T : ℕ) :
    ∀ i, red p (quadPow i) = red p (quadPow (i + T)) → red p (quadPow 0) = red p (quadPow T) := by
  intro i
  induction i with
  | zero =>
    intro h
    rw [Nat.zero_add] at h
    exact h
  | succ i ih =>
    intro h
    apply ih
    apply stepR_inj p hp hp2
    rw [← s_succ, ← s_succ, show i + T + 1 = i + 1 + T by omega]
    exact h

theorem fwd (p T : ℕ) (h0 : red p (quadPow 0) = red p (quadPow T)) :
    ∀ n, red p (quadPow (n + T)) = red p (quadPow n) := by
  intro n
  induction n with
  | zero =>
    rw [Nat.zero_add]
    exact h0.symm
  | succ n ih =>
    rw [show n + 1 + T = n + T + 1 by omega, s_succ, s_succ, ih]

theorem period (p : ℕ) (hp : p.Prime) (hp2 : ¬ p = 2) :
    ∃ T, 0 < T ∧ ∀ n, red p (quadPow (n + T)) = red p (quadPow n) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x, y, hxy, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => red p (quadPow n))
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · obtain ⟨T, rfl⟩ : ∃ T, y = x + T := ⟨y - x, by omega⟩
    exact ⟨T, by omega, fwd p T (back p hp hp2 T x he)⟩
  · obtain ⟨T, rfl⟩ : ∃ T, x = y + T := ⟨x - y, by omega⟩
    exact ⟨T, by omega, fwd p T (back p hp hp2 T y he.symm)⟩

theorem multT (p T : ℕ) (hper : ∀ n, red p (quadPow (n + T)) = red p (quadPow n)) :
    ∀ k, red p (quadPow (k * T)) = red p (quadPow 0) := by
  intro k
  induction k with
  | zero => rw [Nat.zero_mul]
  | succ k ih => rw [show (k + 1) * T = k * T + T by ring, hper, ih]

theorem allEven (n : ℕ) : (2 : ℤ) ∣ (quadPow (n + 2)).1 ∧ (2 : ℤ) ∣ (quadPow (n + 2)).2.1 ∧
    (2 : ℤ) ∣ (quadPow (n + 2)).2.2.1 ∧ (2 : ℤ) ∣ (quadPow (n + 2)).2.2.2 := by
  induction n with
  | zero =>
    have h2 : quadPow (0 + 2) = (6, 2, 2, 2) := by decide
    rw [h2]
    exact ⟨⟨3, by norm_num⟩, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [show n + 1 + 2 = n + 2 + 1 by omega, qp_succ, qs]
    exact ⟨dvd_add (dvd_add h1 (Dvd.dvd.mul_left h2 2)) (Dvd.dvd.mul_left h3 3),
      dvd_add (dvd_add h1 h2) (Dvd.dvd.mul_left h4 3),
      dvd_add (dvd_add h1 h3) (Dvd.dvd.mul_left h4 2), dvd_add (dvd_add h2 h3) h4⟩

theorem dvd_iff (p n : ℕ) : (p : ℤ) ∣ a n ↔ (red p (quadPow n)).2.1 = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Iff.rfl

theorem part1 (p : ℕ) (hp : p.Prime) : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (p : ℤ) ∣ a n := by
  intro N
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨N + 2, by omega, ?_⟩
    exact_mod_cast (allEven N).2.1
  · obtain ⟨T, hT, hper⟩ := period p hp hp2
    refine ⟨N * T, Nat.le_mul_of_pos_right N hT, ?_⟩
    rw [dvd_iff, multT p T hper N]
    show ((0 : ℤ) : ZMod p) = 0
    exact Int.cast_zero

theorem part3 (p : ℕ) (hp : p.Prime) :
    ∃ N T : ℕ, 0 < T ∧ ∀ n : ℕ, N ≤ n → ((p : ℤ) ∣ a (n + T) ↔ (p : ℤ) ∣ a n) := by
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨2, 1, by norm_num, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have e1 : (2 : ℤ) ∣ a (m + 2) := (allEven m).2.1
    have e2 : (2 : ℤ) ∣ a (m + 2 + 1) := by
      rw [show m + 2 + 1 = (m + 1) + 2 by omega]
      exact (allEven (m + 1)).2.1
    exact iff_of_true (by exact_mod_cast e2) (by exact_mod_cast e1)
  · obtain ⟨T, hT, hper⟩ := period p hp hp2
    refine ⟨0, T, hT, fun n _ => ?_⟩
    rw [dvd_iff, dvd_iff, hper]

/-- The combination of four states given by the recurrence. -/
def lc (u3 u2 u1 u0 : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (4 * u3.1 + 4 * u2.1 - 16 * u1.1 + 8 * u0.1,
    4 * u3.2.1 + 4 * u2.2.1 - 16 * u1.2.1 + 8 * u0.2.1,
    4 * u3.2.2.1 + 4 * u2.2.2.1 - 16 * u1.2.2.1 + 8 * u0.2.2.1,
    4 * u3.2.2.2 + 4 * u2.2.2.2 - 16 * u1.2.2.2 + 8 * u0.2.2.2)

theorem lc_step (u3 u2 u1 u0 : ℤ × ℤ × ℤ × ℤ) :
    quadStep (lc u3 u2 u1 u0) = lc (quadStep u3) (quadStep u2) (quadStep u1) (quadStep u0) := by
  simp only [qs, lc, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem qrec (n : ℕ) :
    quadPow (n + 4) = lc (quadPow (n + 3)) (quadPow (n + 2)) (quadPow (n + 1)) (quadPow n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    show quadStep (quadPow (n + 4)) = lc (quadStep (quadPow (n + 3)))
      (quadStep (quadPow (n + 2))) (quadStep (quadPow (n + 1))) (quadStep (quadPow n))
    rw [ih, lc_step]

theorem part2 : ∀ n : ℕ, 4 ≤ n →
    a n = 4 * a (n - 1) + 4 * a (n - 2) - 16 * a (n - 3) + 8 * a (n - 4) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
  exact congrArg (fun v : ℤ × ℤ × ℤ × ℤ => v.2.1) (qrec m)

end HB70Q571

theorem OMA.solution : type_of% @OMA.S_oeis_a188571_c2.main :=
  ⟨HB70Q571.part1, HB70Q571.part2, HB70Q571.part3⟩
