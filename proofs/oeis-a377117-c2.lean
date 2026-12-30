import OMAStatements.S_oeis_a377117_c2
import Mathlib

/-!
Modulo `p` the triple `state` follows the companion map `advance (x, y, z) = (y, z, 6x + 6y)`.
For `p ∤ 6` this map is injective on the finite set `(ZMod p)^3`, so the orbit of `(0, 4, 6)` is
purely periodic; as its first coordinate is `0`, `p ∣ a (m T + 1)` for every `m ≥ 1`.
For `p = 2, 3` the triple is `0` modulo `p` from index 2 on, so `p ∣ a n` for all `n ≥ 3`.
An infinite, eventually periodic set of indices has eventually periodic gaps: with
`c = count P (N0 + T) - count P N0` one gets `nth P (j + c) = nth P j + T` for large `j`.
-/

namespace HB67A377117

open OMA.S_oeis_a377117_c2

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

/-! ### The triples modulo `p` -/

def castT (p : ℕ) (u : ℕ × ℕ × ℕ) : ZMod p × ZMod p × ZMod p :=
  ((u.1 : ZMod p), (u.2.1 : ZMod p), (u.2.2 : ZMod p))

theorem cast_adv (p : ℕ) (u : ℕ × ℕ × ℕ) : castT p (advance u) = advance (castT p u) := by
  obtain ⟨x, y, z⟩ := u
  simp only [advance, castT, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]

theorem Z_succ (R : Type) [CommSemiring R] (m : ℕ) : state R (m + 1) = advance (state R m) :=
  Function.iterate_succ_apply' _ _ _

theorem cast_state (p m : ℕ) : castT p (state ℕ m) = state (ZMod p) m := by
  induction m with
  | zero => simp [state, castT]
  | succ m ih => rw [Z_succ, Z_succ, cast_adv, ih]

theorem dvd_iff (p n : ℕ) (hn : 2 ≤ n) : p ∣ a n ↔ (state (ZMod p) (n - 1)).1 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, ← cast_state]
  exact (ZMod.natCast_eq_zero_iff _ p).symm

theorem Z_fwd (p N0 T : ℕ) (h : state (ZMod p) (N0 + T) = state (ZMod p) N0) :
    ∀ n, N0 ≤ n → state (ZMod p) (n + T) = state (ZMod p) n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih => rw [show n + 1 + T = (n + T) + 1 by omega, Z_succ, Z_succ, ih]

theorem iter_per (p T : ℕ) (hf : ∀ n, state (ZMod p) (n + T) = state (ZMod p) n) :
    ∀ m, state (ZMod p) (m * T) = state (ZMod p) 0 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [add_mul, one_mul, hf, ih]

theorem inj (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    Function.Injective (advance : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p) := by
  haveI := Fact.mk hp
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((6 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h1
    rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 3 from h1) with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  intro u v huv
  obtain ⟨x, y, z⟩ := u
  obtain ⟨x', y', z'⟩ := v
  simp only [advance, Prod.mk.injEq] at huv ⊢
  obtain ⟨e1, e2, e3⟩ := huv
  have e4 : 6 * x = 6 * x' := by
    rw [mul_add, mul_add, e1] at e3
    exact add_right_cancel e3
  exact ⟨mul_left_cancel₀ h6 e4, e1, e2⟩

theorem pure (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    ∃ T, 0 < T ∧ ∀ n, state (ZMod p) (n + T) = state (ZMod p) n := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => state (ZMod p) n)
  have hinj := inj p hp h2 h3
  have key : ∀ i j : ℕ, i < j → state (ZMod p) i = state (ZMod p) j →
      ∃ T, 0 < T ∧ ∀ n, state (ZMod p) (n + T) = state (ZMod p) n := by
    intro i j hij h
    refine ⟨j - i, by omega, ?_⟩
    have back : ∀ m, state (ZMod p) (m + (j - i)) = state (ZMod p) m →
        state (ZMod p) (j - i) = state (ZMod p) 0 := by
      intro m
      induction m with
      | zero =>
        intro h0
        simpa using h0
      | succ m ih =>
        intro hm
        apply ih
        apply hinj
        rw [← Z_succ, ← Z_succ, show m + (j - i) + 1 = m + 1 + (j - i) by omega]
        exact hm
    have h0 : state (ZMod p) (0 + (j - i)) = state (ZMod p) 0 := by
      rw [zero_add]
      exact back i (by rw [show i + (j - i) = j by omega]; exact h.symm)
    exact fun n => Z_fwd p 0 (j - i) h0 n (Nat.zero_le n)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt h
  · exact key j i hlt h.symm

theorem Z_zero_from (p : ℕ) (h : state (ZMod p) 2 = (0, 0, 0)) :
    ∀ m, 2 ≤ m → state (ZMod p) m = (0, 0, 0) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    rw [Z_succ, ih]
    simp [advance]

theorem Z2 : state (ZMod 2) 2 = (0, 0, 0) := by decide +kernel

theorem Z3 : state (ZMod 3) 2 = (0, 0, 0) := by decide +kernel

theorem small (p : ℕ) (h : state (ZMod p) 2 = (0, 0, 0)) : ∃ N0 T : ℕ, 0 < T ∧
    (∀ n, N0 ≤ n → (p ∣ a (n + T) ↔ p ∣ a n)) ∧ {n | p ∣ a n}.Infinite := by
  have hall : ∀ n, 3 ≤ n → p ∣ a n := by
    intro n hn
    rw [dvd_iff p n (by omega), Z_zero_from p h (n - 1) (by omega)]
  refine ⟨3, 1, Nat.one_pos, fun n hn => ⟨fun _ => hall n hn, fun _ => hall (n + 1) (by omega)⟩, ?_⟩
  apply infinite_of (fun n => p ∣ a n) 3 1 Nat.one_pos
  intro m
  exact hall (3 + m * 1) (by omega)

theorem facts (p : ℕ) (hp : p.Prime) : ∃ N0 T : ℕ, 0 < T ∧
    (∀ n, N0 ≤ n → (p ∣ a (n + T) ↔ p ∣ a n)) ∧ {n | p ∣ a n}.Infinite := by
  by_cases h2 : p = 2
  · subst h2
    exact small 2 Z2
  by_cases h3 : p = 3
  · subst h3
    exact small 3 Z3
  obtain ⟨T, hT, hper⟩ := pure p hp h2 h3
  refine ⟨2, T, hT, fun n hn => ?_, ?_⟩
  · rw [dvd_iff p (n + T) (by omega), dvd_iff p n hn, show n + T - 1 = (n - 1) + T by omega,
      hper (n - 1)]
  · apply infinite_of (fun n => p ∣ a n) (T + 1) T hT
    intro m
    show p ∣ a (T + 1 + m * T)
    have e : T + 1 + m * T - 1 = (m + 1) * T := by
      rw [add_mul, one_mul]
      omega
    rw [dvd_iff p (T + 1 + m * T) (by omega), e, iter_per p T hper (m + 1)]
    simp [state]

theorem main' : primeGaps := by
  classical
  unfold primeGaps
  intro p hp
  obtain ⟨N0, T, hT, hper, hinf⟩ := facts p hp
  obtain ⟨c, N, hs⟩ := nth_shift (fun n => p ∣ a n) N0 T hper hinf
  refine ⟨hinf, N, c, ?_, ?_⟩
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

end HB67A377117

theorem OMA.solution : type_of% @OMA.S_oeis_a377117_c2.main :=
  HB67A377117.main'
