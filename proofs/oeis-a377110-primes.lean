import OMAStatements.S_oeis_a377110_primes
import Mathlib

/-!
Proof. Over `ℤ`, `a` satisfies `a(n+4) = 8a(n+3) - 14a(n+2) - 8a(n+1) + 23a(n)` with `a(0) = 0` and
`a(3) = 23`. Modulo a prime `p ≠ 23` the state `(a(n), …, a(n+3))` evolves by an invertible linear
map of the finite set `(ℤ/p)^4`, so it is purely periodic and `p ∣ a(n)` holds for all multiples of
the period (since `a(0) = 0`). Modulo `23` the recurrence has order three from `n = 1` on, the state
`(a(n+1), a(n+2), a(n+3))` is purely periodic, and `23 ∣ a(3 + kP)`. In both cases the set of
indices `n` with `p ∣ a(n)` is infinite and eventually periodic with some period `P`, so its
enumeration satisfies `nth (k + c) = nth k + P` for large `k` (with `c` the number of hits in one
period), and the gaps of the enumeration are eventually periodic with period `c`.
-/

namespace OMA.a377110_live1

open OMA.S_oeis_a377110_primes


/-- A sequence of states driven by an injective map of a finite set is purely periodic. -/
theorem lib_periodic {S : Type} [Finite S] (T : S → S) (hT : Function.Injective T) (s : ℕ → S)
    (hs : ∀ n, s (n + 1) = T (s n)) : ∃ P, 0 < P ∧ ∀ n, s (n + P) = s n := by
  obtain ⟨x, y, hxy, he⟩ := Finite.exists_ne_map_eq_of_infinite s
  wlog h : x < y generalizing x y
  · exact this y x hxy.symm he.symm (lt_of_le_of_ne (not_lt.1 h) hxy.symm)
  have key : ∀ i, s (i + (y - x)) = s i → s (y - x) = s 0 := by
    intro i
    induction i with
    | zero => intro h0; simpa using h0
    | succ i ih =>
      intro h1
      apply ih
      apply hT
      rw [← hs, ← hs, show i + (y - x) + 1 = i + 1 + (y - x) by omega]
      exact h1
  have h0 : s (y - x) = s 0 := key x (by rw [show x + (y - x) = y by omega]; exact he.symm)
  refine ⟨y - x, by omega, fun n ↦ ?_⟩
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [show n + 1 + (y - x) = n + (y - x) + 1 by omega, hs, ih, hs]

/-- Iterating a period. -/
theorem lib_iter {S : Type} {s : ℕ → S} {P : ℕ} (h : ∀ n, s (n + P) = s n) (m k : ℕ) :
    s (m + k * P) = s m := by
  induction k with
  | zero => simp
  | succ k ih => rw [show m + (k + 1) * P = m + k * P + P by ring, h, ih]

theorem lib_z8 : (8 : ZMod 23) ≠ 0 := by decide

theorem lib_z23 : (23 : ZMod 23) = 0 := by decide

theorem lib_ne_23 {p : ℕ} (hp : p.Prime) (h : p ≠ 23) : (23 : ZMod p) ≠ 0 := by
  intro h1
  have h2 : ((23 : ℕ) : ZMod p) = 0 := by exact_mod_cast h1
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact h ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h2)

/-- The divisibility pattern of a solution of the recurrence modulo a prime. -/
theorem lib_zeros (a : ℕ → ℤ) (h0 : a 0 = 0) (h3 : a 3 = 23)
    (hrec : ∀ n, a (n + 4) = 8 * a (n + 3) - 14 * a (n + 2) - 8 * a (n + 1) + 23 * a n)
    (p : ℕ) (hp : p.Prime) :
    ∃ M P, 0 < P ∧ (∀ n, M ≤ n → ((p : ℤ) ∣ a (n + P) ↔ (p : ℤ) ∣ a n)) ∧
      ∀ N, ∃ n, N < n ∧ (p : ℤ) ∣ a n := by
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases h23 : p = 23
  · subst h23
    let s : ℕ → ZMod 23 × ZMod 23 × ZMod 23 := fun n ↦
      ((a (n + 1) : ZMod 23), (a (n + 2) : ZMod 23), (a (n + 3) : ZMod 23))
    let T : ZMod 23 × ZMod 23 × ZMod 23 → ZMod 23 × ZMod 23 × ZMod 23 := fun x ↦
      (x.2.1, x.2.2, 8 * x.2.2 - 14 * x.2.1 - 8 * x.1)
    have hT : Function.Injective T := by
      rintro ⟨x0, x1, x2⟩ ⟨y0, y1, y2⟩ h
      simp only [T, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h4⟩ := h
      subst h1 h2
      have h5 : (8 : ZMod 23) * x0 = 8 * y0 := by linear_combination -h4
      rw [mul_left_cancel₀ lib_z8 h5]
    have hs : ∀ n, s (n + 1) = T (s n) := by
      intro n
      have e : ((a (n + 4) : ℤ) : ZMod 23) = 8 * (a (n + 3) : ZMod 23) -
          14 * (a (n + 2) : ZMod 23) - 8 * (a (n + 1) : ZMod 23) := by
        rw [hrec n]
        push_cast
        rw [lib_z23, zero_mul, add_zero]
      simp only [s, T, Nat.add_assoc, Nat.reduceAdd]
      rw [e]
    obtain ⟨P, hP, hper⟩ := lib_periodic T hT s hs
    have hv : ∀ n, (a (n + 1 + P) : ZMod 23) = (a (n + 1) : ZMod 23) := by
      intro n
      have := congrArg Prod.fst (hper n)
      simp only [s] at this
      rwa [show n + P + 1 = n + 1 + P by omega] at this
    refine ⟨1, P, hP, fun n hn ↦ ?_, fun N ↦ ⟨3 + (N + 1) * P, by nlinarith, ?_⟩⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hv m]
    · have h1 := congrArg (fun x ↦ x.2.1) (lib_iter hper 1 (N + 1))
      simp only [s] at h1
      rw [show 3 + (N + 1) * P = 1 + (N + 1) * P + 2 by ring, h1, h3]
      exact_mod_cast lib_z23
  · let s : ℕ → ZMod p × ZMod p × ZMod p × ZMod p := fun n ↦
      ((a n : ZMod p), (a (n + 1) : ZMod p), (a (n + 2) : ZMod p), (a (n + 3) : ZMod p))
    let T : ZMod p × ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p × ZMod p := fun x ↦
      (x.2.1, x.2.2.1, x.2.2.2, 8 * x.2.2.2 - 14 * x.2.2.1 - 8 * x.2.1 + 23 * x.1)
    have hT : Function.Injective T := by
      rintro ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩ h
      simp only [T, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3', h4⟩ := h
      subst h1 h2 h3'
      have h5 : (23 : ZMod p) * x0 = 23 * y0 := by linear_combination h4
      rw [mul_left_cancel₀ (lib_ne_23 hp h23) h5]
    have hs : ∀ n, s (n + 1) = T (s n) := by
      intro n
      have e : ((a (n + 4) : ℤ) : ZMod p) = 8 * (a (n + 3) : ZMod p) -
          14 * (a (n + 2) : ZMod p) - 8 * (a (n + 1) : ZMod p) + 23 * (a n : ZMod p) := by
        rw [hrec n]
        push_cast
        ring
      simp only [s, T, Nat.add_assoc, Nat.reduceAdd]
      rw [e]
    obtain ⟨P, hP, hper⟩ := lib_periodic T hT s hs
    refine ⟨0, P, hP, fun n _ ↦ ?_, fun N ↦ ⟨0 + (N + 1) * P, by nlinarith, ?_⟩⟩
    · have := congrArg Prod.fst (hper n)
      simp only [s] at this
      rw [this]
    · have h1 := congrArg Prod.fst (lib_iter hper 0 (N + 1))
      simp only [s] at h1
      rw [h1, h0]
      simp

/-- An eventually periodic infinite set of naturals: its enumeration shifts by a period. -/
theorem lib_nth (q : ℕ → Prop) [DecidablePred q] {M P : ℕ} (hP : 0 < P)
    (hper : ∀ n, M ≤ n → (q (n + P) ↔ q n)) (hinf : ∀ N, ∃ n, N < n ∧ q n) :
    {n | q n}.Infinite ∧ ∃ c N, 0 < c ∧ ∀ k, N ≤ k → Nat.nth q (k + c) = Nat.nth q k + P := by
  have hI : {n | q n}.Infinite := Set.infinite_of_forall_exists_gt fun N ↦
    let ⟨n, h1, h2⟩ := hinf N
    ⟨n, h2, h1⟩
  refine ⟨hI, ?_⟩
  have hc : ∀ n, M ≤ n → Nat.count q (n + P) + Nat.count q M = Nat.count q n + Nat.count q (M + P) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => ring
    | succ n hn ih =>
      rw [show n + 1 + P = n + P + 1 by omega, Nat.count_succ, Nat.count_succ]
      by_cases h : q n
      · rw [if_pos ((hper n hn).2 h), if_pos h]
        omega
      · rw [if_neg (fun h' ↦ h ((hper n hn).1 h')), if_neg h]
        omega
  have hmono : Nat.count q M ≤ Nat.count q (M + P) := Nat.count_monotone q (by omega)
  refine ⟨Nat.count q (M + P) - Nat.count q M, Nat.count q M, ?_, fun k hk ↦ ?_⟩
  · by_contra hzero
    have hcM : ∀ j, Nat.count q (M + j * P) = Nat.count q M := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have := hc (M + j * P) (by omega)
        rw [show M + (j + 1) * P = M + j * P + P by ring]
        omega
    have hn0 := Nat.nth_mem_of_infinite hI (Nat.count q M)
    have hle : M ≤ Nat.nth q (Nat.count q M) := Nat.le_nth_count hI M
    have hcn : Nat.count q (Nat.nth q (Nat.count q M)) = Nat.count q M :=
      Nat.count_nth_of_infinite hI _
    have h1 : Nat.count q (Nat.nth q (Nat.count q M) + 1) = Nat.count q M + 1 := by
      rw [Nat.count_succ, if_pos hn0, hcn]
    have h2 := Nat.count_monotone q
      (show Nat.nth q (Nat.count q M) + 1 ≤ M + (Nat.nth q (Nat.count q M) + 1) * P by nlinarith)
    rw [hcM, h1] at h2
    omega
  · have hn := Nat.nth_mem_of_infinite hI k
    have hMk : M ≤ Nat.nth q k := (Nat.count_le_iff_le_nth hI).1 hk
    have hck : Nat.count q (Nat.nth q k) = k := Nat.count_nth_of_infinite hI k
    have h1 := hc _ hMk
    have h2 : Nat.count q (Nat.nth q k + P) = k + (Nat.count q (M + P) - Nat.count q M) := by
      omega
    rw [← h2]
    exact Nat.nth_count ((hper _ hMk).2 hn)


/-! ### The sequence of the statement -/

/-- One multiplication by `2 + √2 + √3` in the basis `1, √2, √3, √6`. -/
def mulStep (x : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (2 * x.1 + 2 * x.2.1 + 3 * x.2.2.1, x.1 + 2 * x.2.1 + 3 * x.2.2.2,
    x.1 + 2 * x.2.2.1 + 2 * x.2.2.2, x.2.1 + x.2.2.1 + 2 * x.2.2.2)

theorem c_succ (n : ℕ) : coords (n + 1) = mulStep (coords n) := by
  first
  | rfl
  | (rw [coords]; rfl)

theorem hstep (x : ℤ × ℤ × ℤ × ℤ) :
    (mulStep (mulStep (mulStep (mulStep x)))).2.1 = 8 * (mulStep (mulStep (mulStep x))).2.1 -
      14 * (mulStep (mulStep x)).2.1 - 8 * (mulStep x).2.1 + 23 * x.2.1 := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [mulStep]
  ring

theorem a_rec (n : ℕ) :
    a (n + 4) = 8 * a (n + 3) - 14 * a (n + 2) - 8 * a (n + 1) + 23 * a n := by
  have h := hstep (coords n)
  simp only [a, show n + 4 = n + 3 + 1 from rfl, show n + 3 = n + 2 + 1 from rfl,
    show n + 2 = n + 1 + 1 from rfl, c_succ]
  linarith

theorem a_zero : a 0 = 0 := by
  first
  | rfl
  | decide

theorem a_three : a 3 = 23 := by
  first
  | decide
  | rfl
  | norm_num [a, coords]

theorem main' : ∀ p : ℕ, p.Prime →
    {n : ℕ | (p : ℤ) ∣ a n}.Infinite ∧
      ∃ N L : ℕ, 0 < L ∧ ∀ i : ℕ, N ≤ i →
        Nat.nth (fun n => (p : ℤ) ∣ a n) (i + L + 1) - Nat.nth (fun n => (p : ℤ) ∣ a n) (i + L) =
          Nat.nth (fun n => (p : ℤ) ∣ a n) (i + 1) - Nat.nth (fun n => (p : ℤ) ∣ a n) i := by
  intro p hp
  obtain ⟨M, P, hP, hper, hinf⟩ := lib_zeros a a_zero a_three a_rec p hp
  obtain ⟨hI, c, N, hc, hsh⟩ := lib_nth (fun n ↦ (p : ℤ) ∣ a n) hP hper hinf
  refine ⟨hI, N, c, hc, fun k hk ↦ ?_⟩
  rw [show k + c + 1 = k + 1 + c by ring, hsh k hk, hsh (k + 1) (by omega)]
  omega

end OMA.a377110_live1

theorem OMA.solution : type_of% @OMA.S_oeis_a377110_primes.main :=
  OMA.a377110_live1.main'
