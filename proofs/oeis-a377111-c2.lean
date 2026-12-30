import OMAStatements.S_oeis_a377111_c2
import Mathlib

/-!
Reduce the coordinates modulo `p`: they follow the linear map `stepZ` (multiplication by
`2 + √2 + √3`). Multiplication by `β = 2 + 5√2 + 3√3 - 4√6` undoes it up to the factor `23`
(`(2 + √2 + √3) β = 23`), so for `p ≠ 23` the map is injective on the finite set `(ZMod p)^4`
and the orbit of `(1,0,0,0)` is purely periodic; as `a 0 = 0`, `p` divides `a (m T)` for all `m`.
For `p = 23` the orbit is periodic from index 1 with period 22 and `23 ∣ a 5` (finite check).
An infinite, eventually periodic set of indices has eventually periodic gaps: with
`c = count P (N0 + T) - count P N0` one gets `nth P (j + c) = nth P j + T` for large `j`.
-/

namespace HB67A377111

open OMA.S_oeis_a377111_c2

/-! ### Enumerating an eventually periodic infinite set -/

theorem nth_shift (P : ℕ → Prop) [DecidablePred P] (N0 T : ℕ)
    (hper : ∀ n, N0 ≤ n → (P (n + T) ↔ P n)) (hinf : {n | P n}.Infinite) :
    ∃ c N : ℕ, ∀ j, N ≤ j → Nat.nth P (j + c) = Nat.nth P j + T := by
  have hc : ∀ n, N0 ≤ n →
      Nat.count P (n + T) = Nat.count P n + (Nat.count P (N0 + T) - Nat.count P N0) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have := Nat.count_monotone (p := P) (show N0 ≤ N0 + T by omega)
      omega
    | succ n hn ih =>
      rw [show n + 1 + T = (n + T) + 1 by omega, Nat.count_succ, Nat.count_succ, ih]
      by_cases h : P n
      · rw [if_pos ((hper n hn).mpr h), if_pos h]
        omega
      · rw [if_neg (fun h' => h ((hper n hn).mp h')), if_neg h]
        omega
  refine ⟨Nat.count P (N0 + T) - Nat.count P N0, Nat.count P N0, fun j hj => ?_⟩
  have hPn : P (Nat.nth P j) := Nat.nth_mem_of_infinite hinf j
  have hcn : Nat.count P (Nat.nth P j) = j := Nat.count_nth_of_infinite hinf j
  have hN0 : N0 ≤ Nat.nth P j := by
    by_contra hlt
    have h1 := Nat.count_monotone (p := P) (show Nat.nth P j + 1 ≤ N0 by omega)
    rw [Nat.count_succ, if_pos hPn] at h1
    omega
  have h1 : P (Nat.nth P j + T) := (hper _ hN0).mpr hPn
  have h2 := hc _ hN0
  rw [hcn] at h2
  rw [← h2]
  exact Nat.nth_count h1

theorem infinite_of (P : ℕ → Prop) (n0 T : ℕ) (hT : 0 < T) (h : ∀ m, P (n0 + m * T)) :
    {n | P n}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have h1 : n0 + (B + 1) * T ∈ {n | P n} := h (B + 1)
  have h2 : n0 + (B + 1) * T ≤ B := hB h1
  have h3 : B + 1 ≤ (B + 1) * T := Nat.le_mul_of_pos_right (B + 1) hT
  exact absurd (le_trans h3 (le_trans (Nat.le_add_left _ _) h2)) (Nat.not_succ_le_self B)

/-! ### The coordinates modulo `p` -/

section W

variable (p : ℕ)

def castV (v : ℕ × ℕ × ℕ × ℕ) : ZMod p × ZMod p × ZMod p × ZMod p :=
  ((v.1 : ZMod p), (v.2.1 : ZMod p), (v.2.2.1 : ZMod p), (v.2.2.2 : ZMod p))

def stepZ (w : ZMod p × ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p × ZMod p :=
  (2 * w.1 + 2 * w.2.1 + 3 * w.2.2.1, w.1 + 2 * w.2.1 + 3 * w.2.2.2,
    w.1 + 2 * w.2.2.1 + 2 * w.2.2.2, w.2.1 + w.2.2.1 + 2 * w.2.2.2)

def stepB (w : ZMod p × ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p × ZMod p :=
  (2 * w.1 + 10 * w.2.1 + 9 * w.2.2.1 - 24 * w.2.2.2,
    5 * w.1 + 2 * w.2.1 - 12 * w.2.2.1 + 9 * w.2.2.2,
    3 * w.1 - 8 * w.2.1 + 2 * w.2.2.1 + 10 * w.2.2.2,
    -4 * w.1 + 3 * w.2.1 + 5 * w.2.2.1 + 2 * w.2.2.2)

def W (n : ℕ) : ZMod p × ZMod p × ZMod p × ZMod p := castV p (coords n)

theorem W_succ (n : ℕ) : W p (n + 1) = stepZ p (W p n) := by
  unfold W
  rcases h : coords n with ⟨x, y, z, t⟩
  simp only [coords, h, castV, stepZ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

theorem W_zero : W p 0 = (1, 0, 0, 0) := by
  simp [W, coords, castV]

theorem dvd_iff (n : ℕ) : p ∣ a n ↔ (W p n).2.2.1 = 0 :=
  (ZMod.natCast_eq_zero_iff (a n) p).symm

theorem W_fwd (N0 T : ℕ) (h : W p (N0 + T) = W p N0) : ∀ n, N0 ≤ n → W p (n + T) = W p n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih => rw [show n + 1 + T = (n + T) + 1 by omega, W_succ, W_succ, ih]

theorem iter_per (N0 T : ℕ) (hf : ∀ n, N0 ≤ n → W p (n + T) = W p n) (n0 : ℕ) (h0 : N0 ≤ n0) :
    ∀ m, W p (n0 + m * T) = W p n0 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, ← Nat.add_assoc, hf _ (le_trans h0 (Nat.le_add_right _ _)), ih]

theorem BM (w : ZMod p × ZMod p × ZMod p × ZMod p) :
    stepB p (stepZ p w) = (23 * w.1, 23 * w.2.1, 23 * w.2.2.1, 23 * w.2.2.2) := by
  obtain ⟨x, y, z, t⟩ := w
  simp only [stepB, stepZ, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem inj (hp : p.Prime) (h23 : p ≠ 23) : Function.Injective (stepZ p) := by
  haveI := Fact.mk hp
  have hne : (23 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((23 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact h23 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 23)).mp h1)
  intro u v huv
  have h := congrArg (stepB p) huv
  rw [BM, BM] at h
  obtain ⟨x, y, z, t⟩ := u
  obtain ⟨x', y', z', t'⟩ := v
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨mul_left_cancel₀ hne h1, mul_left_cancel₀ hne h2, mul_left_cancel₀ hne h3,
    mul_left_cancel₀ hne h4⟩

theorem exists_rep [NeZero p] : ∃ i j : ℕ, i < j ∧ W p i = W p j := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (W p)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨i, j, hlt, h⟩
  · exact ⟨j, i, hlt, h.symm⟩

theorem pure (hp : p.Prime) (h23 : p ≠ 23) : ∃ T, 0 < T ∧ ∀ n, W p (n + T) = W p n := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i, j, hij, h⟩ := exists_rep p
  have hinj := inj p hp h23
  refine ⟨j - i, by omega, ?_⟩
  have back : ∀ m, W p (m + (j - i)) = W p m → W p (j - i) = W p 0 := by
    intro m
    induction m with
    | zero =>
      intro h0
      simpa using h0
    | succ m ih =>
      intro hm
      apply ih
      apply hinj
      rw [← W_succ, ← W_succ, show m + (j - i) + 1 = m + 1 + (j - i) by omega]
      exact hm
  have h0 : W p (0 + (j - i)) = W p 0 := by
    rw [zero_add]
    exact back i (by rw [show i + (j - i) = j by omega]; exact h.symm)
  exact fun n => W_fwd p 0 (j - i) h0 n (Nat.zero_le n)

end W

theorem W23_per : W 23 (1 + 22) = W 23 1 := by decide +kernel

theorem W23_five : (W 23 5).2.2.1 = 0 := by decide +kernel

theorem facts (p : ℕ) (hp : p.Prime) : ∃ N0 T : ℕ, 0 < T ∧
    (∀ n, N0 ≤ n → (p ∣ a (n + T) ↔ p ∣ a n)) ∧ {n | p ∣ a n}.Infinite := by
  by_cases h23 : p = 23
  · subst h23
    have hf := W_fwd 23 1 22 W23_per
    refine ⟨1, 22, by norm_num, fun n hn => ?_, ?_⟩
    · rw [dvd_iff, dvd_iff, hf n hn]
    · apply infinite_of (fun n => 23 ∣ a n) 5 22 (by norm_num)
      intro m
      show 23 ∣ a (5 + m * 22)
      rw [dvd_iff, iter_per 23 1 22 hf 5 (by norm_num) m]
      exact W23_five
  · obtain ⟨T, hT, hper⟩ := pure p hp h23
    refine ⟨0, T, hT, fun n _ => ?_, ?_⟩
    · rw [dvd_iff, dvd_iff, hper n]
    · apply infinite_of (fun n => p ∣ a n) 0 T hT
      intro m
      show p ∣ a (0 + m * T)
      rw [dvd_iff, iter_per p 0 T (fun n _ => hper n) 0 le_rfl m]
      simp [W_zero]

theorem main' : ∀ p : ℕ, Nat.Prime p → ∃ k : ℕ → ℕ,
    StrictMono k ∧ (∀ n : ℕ, p ∣ a n ↔ ∃ j : ℕ, k j = n) ∧
    (∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j+d) = gap k j) := by
  classical
  intro p hp
  obtain ⟨N0, T, hT, hper, hinf⟩ := facts p hp
  obtain ⟨c, N, hs⟩ := nth_shift (fun n => p ∣ a n) N0 T hper hinf
  refine ⟨Nat.nth (fun n => p ∣ a n), Nat.nth_strictMono hinf,
    fun n => ⟨fun h => ⟨_, Nat.nth_count h⟩, ?_⟩, N, c, ?_, ?_⟩
  · rintro ⟨j, rfl⟩
    exact Nat.nth_mem_of_infinite hinf j
  · rcases Nat.eq_zero_or_pos c with h0 | h0
    · exfalso
      have := hs N le_rfl
      rw [h0, Nat.add_zero] at this
      omega
    · exact h0
  · intro j hj
    simp only [gap]
    rw [show j + c + 1 = (j + 1) + c by omega, hs (j + 1) (by omega), hs j hj]
    omega

end HB67A377111

theorem OMA.solution : type_of% @OMA.S_oeis_a377111_c2.main :=
  HB67A377111.main'
