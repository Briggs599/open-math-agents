import OMAStatements.S_mo_360463_c2
import Mathlib

/-! Write `B = ∑ bₙ tⁿ` and `W = ∑ zₙ tⁿ`. Newton's recurrence says `W B = (t B)'`. The coaction sends
`t B` to `t B` composed with `ξ(t)`, whose derivative is `1` modulo `2`, so `ξ(t) ρ(W)(t) = t W(ξ(t))`.
Modulo `2` also `z (2 n) = (z n) ^ 2`, and the coefficient of `t ^ (2 ^ j - 1)` in `ξ(t) ^ n` is `1` for
`n = 2 ^ j - 1` and `0` for every other `n`. The coefficient of `t ^ (2 ^ j)` therefore gives
`∑ ξᵢ ρ(z_(2^(j-i)-1)) ^ (2 ^ i) = z_(2^j-1)`, and the recurrence of `zeta` inverts this relation. -/

namespace RR10M360463

open PowerSeries

section Char2

variable {T : Type*} [CommRing T]

theorem two_ps (h2 : (2 : T) = 0) : (2 : T⟦X⟧) = 0 := by
  have h : (2 : T⟦X⟧) = C (2 : T) := (map_ofNat (C (R := T)) 2).symm
  rw [h, h2, map_zero]

theorem add_sq2 (h2 : (2 : T) = 0) (a b : T) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  linear_combination (a * b) * h2

theorem sum_sq2 (h2 : (2 : T) = 0) {ι : Type*} (s : Finset ι) (f : ι → T) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq2 h2, ih]

theorem sum_pow2 (h2 : (2 : T) = 0) {ι : Type*} (s : Finset ι) (f : ι → T) (n : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ n) = ∑ i ∈ s, f i ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    rw [e, pow_mul, ih, sum_sq2 h2]
    exact Finset.sum_congr rfl fun i _ => (pow_mul _ _ _).symm

theorem sq_split (h2 : (2 : T) = 0) (G : T⟦X⟧) (c : T) :
    (X * G + C c) ^ 2 = X ^ 2 * G ^ 2 + C (c ^ 2) := by
  rw [map_pow]
  linear_combination (X * G * C c) * two_ps h2

theorem coeff_sq_step (h2 : (2 : T) = 0) (G : T⟦X⟧) (c : T) (n : ℕ) :
    coeff (n + 2) ((X * G + C c) ^ 2) = coeff n (G ^ 2) := by
  rw [sq_split h2, map_add, coeff_X_pow_mul, coeff_C, if_neg (by omega), add_zero]

theorem sq_even (h2 : (2 : T) = 0) (m : ℕ) : ∀ F : T⟦X⟧,
    coeff (2 * m) (F ^ 2) = (coeff m F) ^ 2 := by
  induction m with
  | zero =>
    intro F
    rw [mul_zero, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_pow]
  | succ m ih =>
    intro F
    have e : 2 * (m + 1) = 2 * m + 2 := by ring
    have h := coeff_sq_step h2 (PowerSeries.mk fun p => coeff (p + 1) F) (constantCoeff F) (2 * m)
    rw [← eq_X_mul_shift_add_const F, ih, coeff_mk] at h
    rw [e, h]

theorem sq_odd (h2 : (2 : T) = 0) (m : ℕ) : ∀ F : T⟦X⟧, coeff (2 * m + 1) (F ^ 2) = 0 := by
  induction m with
  | zero =>
    intro F
    have h : coeff 1 ((X * (PowerSeries.mk fun p => coeff (p + 1) F) + C (constantCoeff F)) ^ 2)
        = 0 := by
      rw [sq_split h2, map_add, coeff_X_pow_mul', if_neg (by omega), coeff_C, if_neg (by omega),
        add_zero]
    rw [← eq_X_mul_shift_add_const F] at h
    rw [mul_zero, zero_add]
    exact h
  | succ m ih =>
    intro F
    have e : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
    have h := coeff_sq_step h2 (PowerSeries.mk fun p => coeff (p + 1) F) (constantCoeff F)
      (2 * m + 1)
    rw [← eq_X_mul_shift_add_const F, ih] at h
    rw [e, h]

theorem D_sq (h2 : (2 : T) = 0) (Q : T⟦X⟧) : derivative T (Q ^ 2) = 0 := by
  rw [pow_two, Derivation.leibniz]
  simp only [smul_eq_mul]
  linear_combination (Q * derivative T Q) * two_ps h2

theorem D_D (h2 : (2 : T) = 0) (P : T⟦X⟧) : derivative T (derivative T P) = 0 := by
  ext n
  rw [coeff_derivative, coeff_derivative, map_zero]
  have q : ((n : T) + 1) * (((n + 1 : ℕ) : T) + 1) = 0 := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (n + 1)
    have h := congrArg (Nat.cast : ℕ → T) ht
    push_cast at h ⊢
    linear_combination h + (t : T) * h2
  linear_combination (coeff (n + 1 + 1) P) * q

/-! ### The series `ξ(t)` -/

/-- The series with coefficient `x i` at `t ^ (2 ^ i)`. -/
noncomputable def ser (x : ℕ → T) : T⟦X⟧ :=
  PowerSeries.mk fun m => ∑ i ∈ Finset.range (m + 1), if 2 ^ i = m then x i else 0

theorem ser_zero (x : ℕ → T) : constantCoeff (ser x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ser, coeff_mk]
  simp

theorem coeff_pow_lt {S : T⟦X⟧} (hS : constantCoeff S = 0) {n d : ℕ} (h : n < d) :
    coeff n (S ^ d) = 0 := by
  obtain ⟨U, hU⟩ := X_dvd_iff.2 hS
  rw [hU, mul_pow, coeff_X_pow_mul', if_neg (by omega)]

theorem D_ser (h2 : (2 : T) = 0) {x : ℕ → T} (h0 : x 0 = 1) : derivative T (ser x) = 1 := by
  ext n
  rw [coeff_derivative, ser, coeff_mk, coeff_one]
  rcases n with _ | m
  · simp [h0]
  · rw [if_neg (Nat.succ_ne_zero m), Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · rcases i with _ | k
      · exfalso
        rw [pow_zero] at h
        omega
      · have h3 : ((m + 1 : ℕ) : T) + 1 = ((2 ^ (k + 1) : ℕ) : T) := by
          rw [h]
          exact (Nat.cast_succ _).symm
        have h4 : ((2 ^ (k + 1) : ℕ) : T) = 0 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, h2, mul_zero]
        rw [h3, h4, mul_zero]
    · rw [zero_mul]

theorem delta (h2 : (2 : T) = 0) {x : ℕ → T} (h0 : x 0 = 1) (j : ℕ) : ∀ n : ℕ,
    coeff (2 ^ j - 1) (ser x ^ n) = if n = 2 ^ j - 1 then 1 else 0 := by
  induction j with
  | zero =>
    intro n
    rw [pow_zero, Nat.sub_self]
    rcases n with _ | n
    · rw [pow_zero, coeff_one]
    · rw [coeff_pow_lt (ser_zero x) (Nat.succ_pos n), if_neg (Nat.succ_ne_zero n)]
  | succ j ih =>
    intro n
    obtain ⟨N, hN⟩ : ∃ N, 2 ^ j = N + 1 := ⟨2 ^ j - 1, by have := Nat.two_pow_pos j; omega⟩
    have e1 : 2 ^ j - 1 = N := by omega
    have e2 : 2 ^ (j + 1) - 1 = 2 * N + 1 := by rw [pow_succ]; omega
    rw [e1] at ih
    rw [e2]
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
    · have e3 : ser x ^ n = (ser x ^ m) ^ 2 := by rw [hm, ← pow_mul, mul_comm]
      rw [e3, sq_odd h2, if_neg (by omega)]
    · have e3 : ser x ^ n = ser x * (ser x ^ m) ^ 2 := by rw [hm]; ring
      have h5 : derivative T (ser x * (ser x ^ m) ^ 2) = (ser x ^ m) ^ 2 := by
        rw [Derivation.leibniz, D_sq h2, D_ser h2 h0, smul_zero, zero_add, smul_eq_mul, mul_one]
      have h6 := coeff_derivative (ser x * (ser x ^ m) ^ 2) (2 * N)
      have h7 : ((2 * N : ℕ) : T) + 1 = 1 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add]
      rw [h5, sq_even h2, ih, h7, mul_one] at h6
      rw [e3, ← h6]
      by_cases hmN : m = N
      · rw [if_pos hmN, if_pos (by omega), one_pow]
      · rw [if_neg hmN, if_neg (by omega), zero_pow two_ne_zero]

/-! ### Substitution -/

/-- `F` composed with `S`. -/
noncomputable def sb (S F : T⟦X⟧) : T⟦X⟧ := PowerSeries.subst S F

theorem sb_mul {S : T⟦X⟧} (hS : constantCoeff S = 0) (F G : T⟦X⟧) :
    sb S (F * G) = sb S F * sb S G :=
  subst_mul (HasSubst.of_constantCoeff_zero' hS) F G

theorem sb_X {S : T⟦X⟧} (hS : constantCoeff S = 0) : sb S X = S :=
  subst_X (HasSubst.of_constantCoeff_zero' hS)

theorem D_sb {S : T⟦X⟧} (hS : constantCoeff S = 0) (F : T⟦X⟧) :
    derivative T (sb S F) = sb S (derivative T F) * derivative T S :=
  derivative_subst (HasSubst.of_constantCoeff_zero' hS)

theorem coeff_sb {S : T⟦X⟧} (hS : constantCoeff S = 0) (F : T⟦X⟧) (n : ℕ) :
    coeff n (sb S F) = ∑ d ∈ Finset.range (n + 1), coeff d F * coeff n (S ^ d) := by
  have h := coeff_subst' (HasSubst.of_constantCoeff_zero' hS) F n
  have h1 : (Function.support fun d : ℕ => coeff d F • coeff n (S ^ d)) ⊆
      ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) := by
    intro d hd
    by_contra hc
    have hlt : n < d := by
      by_contra h'
      exact hc (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
    refine hd ?_
    show coeff d F • coeff n (S ^ d) = 0
    rw [coeff_pow_lt hS hlt, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ h1] at h
  refine h.trans (Finset.sum_congr rfl fun d _ => ?_)
  rw [smul_eq_mul]

/-! ### Newton's recurrence -/

theorem newton (h2 : (2 : T) = 0) {β w : ℕ → T} (hβ : β 0 = 1) (hw0 : w 0 = 1)
    (hw : ∀ n : ℕ, w (n + 1) = ((n + 1 : ℕ) : T) * β (n + 1) +
      ∑ k : Fin n, β (n - k.val) * w (k.val + 1)) :
    PowerSeries.mk w * PowerSeries.mk β = derivative T (X * PowerSeries.mk β) := by
  ext n
  rw [coeff_derivative, coeff_succ_X_mul, coeff_mk, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  rcases n with _ | m
  · simp [hβ, hw0]
  · have hF : ∑ k : Fin m, β (m - k.val) * w (k.val + 1) =
        ∑ k ∈ Finset.range m, w (k + 1) * β (m + 1 - (k + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => w (k + 1) * β (m + 1 - (k + 1))) m]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_add_right, mul_comm]
    have h3 : ∑ k ∈ Finset.range (m + 1 + 1), w k * β (m + 1 - k) =
        (∑ k ∈ Finset.range m, w (k + 1) * β (m + 1 - (k + 1)) + w 0 * β (m + 1 - 0)) +
          w (m + 1) * β (m + 1 - (m + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
    refine h3.trans ?_
    rw [Nat.sub_self, Nat.sub_zero, hβ, hw0, hw m, hF]
    generalize ∑ k ∈ Finset.range m, w (k + 1) * β (m + 1 - (k + 1)) = s
    linear_combination s * h2

theorem unit_mk {β : ℕ → T} (hβ : β 0 = 1) : IsUnit (PowerSeries.mk β) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, hβ]
  exact isUnit_one

theorem w_double (h2 : (2 : T) = 0) {β w : ℕ → T} (hβ : β 0 = 1) (hw0 : w 0 = 1)
    (hw : ∀ n : ℕ, w (n + 1) = ((n + 1 : ℕ) : T) * β (n + 1) +
      ∑ k : Fin n, β (n - k.val) * w (k.val + 1)) (n : ℕ) : w (2 * n) = w n ^ 2 := by
  have n1 := newton h2 hβ hw0 hw
  have n2 : derivative T (X * PowerSeries.mk β) =
      X * derivative T (PowerSeries.mk β) + PowerSeries.mk β := by
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one]
  have n3 : PowerSeries.mk w * derivative T (PowerSeries.mk β) +
      PowerSeries.mk β * derivative T (PowerSeries.mk w) = 0 := by
    have h := D_D h2 (X * PowerSeries.mk β)
    rw [← n1, Derivation.leibniz] at h
    simpa only [smul_eq_mul] using h
  have n4 := n1.trans n2
  have key : PowerSeries.mk w = X * derivative T (PowerSeries.mk w) + PowerSeries.mk w ^ 2 := by
    apply (unit_mk hβ).mul_right_cancel
    linear_combination (-X) * n3 + (-PowerSeries.mk w) * n4
  rcases n with _ | m
  · rw [mul_zero, hw0, one_pow]
  · have c := congrArg (coeff (2 * (m + 1))) key
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    have h0 : ((2 * m + 1 : ℕ) : T) + 1 = 0 := by
      push_cast
      linear_combination ((m : T) + 1) * h2
    rw [map_add, sq_even h2, e, coeff_succ_X_mul, coeff_derivative, h0, mul_zero, zero_add,
      coeff_mk, coeff_mk] at c
    rw [e]
    exact c

theorem w_pow {w : ℕ → T} (h : ∀ n, w (2 * n) = w n ^ 2) (i m : ℕ) :
    w (2 ^ i * m) = w m ^ (2 ^ i) := by
  induction i with
  | zero => rw [pow_zero, one_mul, pow_one]
  | succ i ih =>
    have e : 2 ^ (i + 1) * m = 2 * (2 ^ i * m) := by rw [pow_succ]; ring
    have e' : 2 ^ (i + 1) = 2 ^ i * 2 := pow_succ 2 i
    rw [e, h, ih, ← pow_mul, e']

/-! ### The relation before inversion -/

theorem coeff_ser_mul (x c : ℕ → T) (j : ℕ) :
    coeff (2 ^ j) (ser x * PowerSeries.mk c) =
      ∑ i ∈ Finset.range (j + 1), x i * c (2 ^ j - 2 ^ i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ a ∈ Finset.range (2 ^ j).succ,
      coeff a (ser x) * coeff (2 ^ j - a) (PowerSeries.mk c) =
        ∑ i ∈ Finset.range (j + 1), if a = 2 ^ i then x i * c (2 ^ j - a) else 0 := by
    intro a ha
    have ha' : a ≤ 2 ^ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have h3 : ∑ i ∈ Finset.range (a + 1), (if 2 ^ i = a then x i else 0) =
        ∑ i ∈ Finset.range (j + 1), if 2 ^ i = a then x i else 0 := by
      have z1 : ∀ i, a + 1 ≤ i → 2 ^ i ≠ a := by
        intro i hi he
        have := Nat.lt_two_pow_self (n := i)
        omega
      have z2 : ∀ i, j + 1 ≤ i → 2 ^ i ≠ a := by
        intro i hi he
        have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (show j < i by omega)
        omega
      have p1 : ∑ i ∈ Finset.range (a + 1), (if 2 ^ i = a then x i else 0) =
          ∑ i ∈ Finset.range (a + 1 + (j + 1)), if 2 ^ i = a then x i else 0 := by
        refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
        exact if_neg (z1 i (by
          by_contra hh
          exact hi (Finset.mem_range.2 (by omega))))
      have p2 : ∑ i ∈ Finset.range (j + 1), (if 2 ^ i = a then x i else 0) =
          ∑ i ∈ Finset.range (a + 1 + (j + 1)), if 2 ^ i = a then x i else 0 := by
        refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
        exact if_neg (z2 i (by
          by_contra hh
          exact hi (Finset.mem_range.2 (by omega))))
      rw [p1, p2]
    rw [ser, coeff_mk, coeff_mk, h3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 2 ^ i = a
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), zero_mul]
  refine (Finset.sum_congr rfl h1).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h5 := Nat.pow_le_pow_right (by norm_num : 0 < 2)
    (show i ≤ j by have := Finset.mem_range.1 hi; omega)
  have key : 2 ^ i ∈ Finset.range (2 ^ j).succ := Finset.mem_range.2 (Nat.lt_succ_of_le h5)
  refine (Finset.sum_eq_single (2 ^ i) (fun a _ ha => ?_) fun h => absurd key h).trans ?_
  · exact if_neg ha
  · exact if_pos rfl

theorem relation (h2 : (2 : T) = 0) {x β w β' c : ℕ → T} (hx0 : x 0 = 1)
    (hβ : β 0 = 1) (hw0 : w 0 = 1)
    (hw : ∀ n : ℕ, w (n + 1) = ((n + 1 : ℕ) : T) * β (n + 1) +
      ∑ k : Fin n, β (n - k.val) * w (k.val + 1))
    (hβ0' : β' 0 = 1) (hc0 : c 0 = 1)
    (hc : ∀ n : ℕ, c (n + 1) = ((n + 1 : ℕ) : T) * β' (n + 1) +
      ∑ k : Fin n, β' (n - k.val) * c (k.val + 1))
    (hβ' : ∀ n : ℕ, β' n = ∑ s ∈ Finset.range (n + 1), coeff (n + 1) (ser x ^ (s + 1)) * β s)
    (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), x i * c (2 ^ (j - i) - 1) ^ (2 ^ i) = w (2 ^ j - 1) := by
  have hS := ser_zero x
  have G : X * PowerSeries.mk β' = sb (ser x) (X * PowerSeries.mk β) := by
    ext n
    rw [coeff_sb hS, Finset.sum_range_succ', coeff_zero_X_mul, zero_mul, add_zero]
    rcases n with _ | n
    · rw [coeff_zero_X_mul, Finset.sum_range_zero]
    · rw [coeff_succ_X_mul, coeff_mk, hβ']
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [coeff_succ_X_mul, coeff_mk, mul_comm]
  have k1 : PowerSeries.mk c * PowerSeries.mk β' =
      sb (ser x) (PowerSeries.mk w) * sb (ser x) (PowerSeries.mk β) := by
    rw [newton h2 hβ0' hc0 hc, G, D_sb hS, D_ser h2 hx0, mul_one, ← newton h2 hβ hw0 hw, sb_mul hS]
  have k2 : X * PowerSeries.mk β' = ser x * sb (ser x) (PowerSeries.mk β) := by
    rw [G, sb_mul hS, sb_X hS]
  have k3 : ser x * PowerSeries.mk c = X * sb (ser x) (PowerSeries.mk w) := by
    apply (unit_mk hβ0').mul_right_cancel
    linear_combination (ser x) * k1 - (sb (ser x) (PowerSeries.mk w)) * k2
  have h := congrArg (coeff (2 ^ j)) k3
  have e : 2 ^ j = (2 ^ j - 1) + 1 := by have := Nat.two_pow_pos j; omega
  have r : coeff (2 ^ j) (X * sb (ser x) (PowerSeries.mk w)) = w (2 ^ j - 1) := by
    have r1 : coeff (2 ^ j) (X * sb (ser x) (PowerSeries.mk w)) =
        coeff (2 ^ j - 1) (sb (ser x) (PowerSeries.mk w)) := by
      conv_lhs => rw [e]
      exact coeff_succ_X_mul _ _
    rw [r1, coeff_sb hS, Finset.sum_eq_single (2 ^ j - 1)]
    · rw [delta h2 hx0, if_pos rfl, mul_one, coeff_mk]
    · intro d _ hd
      rw [delta h2 hx0, if_neg hd, mul_zero]
    · intro hd
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hd
  rw [coeff_ser_mul, r] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := by have := Finset.mem_range.1 hi; omega
  have e5 : 2 ^ j - 2 ^ i = 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [Nat.mul_sub, ← pow_add, mul_one, Nat.add_sub_cancel' hij]
  rw [e5, w_pow (w_double h2 hβ0' hc0 hc)]

/-! ### Inversion -/

theorem invert (h2 : (2 : T) = 0) {x e w c : ℕ → T} (hx0 : x 0 = 1) (he0 : e 0 = 1)
    (he : ∀ n : ℕ, e (n + 1) = ∑ i ∈ Finset.range (n + 1), e i * x (n + 1 - i) ^ (2 ^ i))
    (hr : ∀ j : ℕ,
      ∑ i ∈ Finset.range (j + 1), x i * c (2 ^ (j - i) - 1) ^ (2 ^ i) = w (2 ^ j - 1)) (j : ℕ) :
    c (2 ^ j - 1) = ∑ k ∈ Finset.range (j + 1), e k * w (2 ^ (j - k) - 1) ^ (2 ^ k) := by
  have hinv : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), e k * x (n - k) ^ (2 ^ k) =
      if n = 0 then 1 else 0 := by
    intro n
    rcases n with _ | n
    · simp [hx0, he0]
    · rw [Finset.sum_range_succ, Nat.sub_self, hx0, one_pow, mul_one, ← he n,
        if_neg (Nat.succ_ne_zero n), ← two_mul, h2, zero_mul]
  have s1 : ∑ k ∈ Finset.range (j + 1), e k * w (2 ^ (j - k) - 1) ^ (2 ^ k) =
      ∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (j + 1 - k),
        (fun k i : ℕ => e k * x i ^ (2 ^ k) * c (2 ^ (j - k - i) - 1) ^ (2 ^ (i + k))) k i := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have e1 : j + 1 - k = j - k + 1 := by omega
    rw [e1, ← hr (j - k), sum_pow2 h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show e k * (x i * c (2 ^ (j - k - i) - 1) ^ (2 ^ i)) ^ (2 ^ k) =
      e k * x i ^ (2 ^ k) * c (2 ^ (j - k - i) - 1) ^ (2 ^ (i + k))
    rw [mul_pow, ← pow_mul, ← pow_add, mul_assoc]
  have s2 : ∑ s ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (s + 1),
        (fun k i : ℕ => e k * x i ^ (2 ^ k) * c (2 ^ (j - k - i) - 1) ^ (2 ^ (i + k))) k (s - k) =
      ∑ s ∈ Finset.range (j + 1), (if s = 0 then 1 else 0) * c (2 ^ (j - s) - 1) ^ (2 ^ s) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hinv s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have e1 : j - k - (s - k) = j - s := by omega
    have e2 : s - k + k = s := by omega
    show e k * x (s - k) ^ (2 ^ k) * c (2 ^ (j - k - (s - k)) - 1) ^ (2 ^ (s - k + k)) = _
    rw [e1, e2]
  rw [s1, ← Finset.sum_range_diag_flip, s2, Finset.sum_eq_single 0]
  · rw [if_pos rfl, one_mul, Nat.sub_zero, pow_zero, pow_one]
  · intro s _ hs
    rw [if_neg hs, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos j)) h

end Char2

/-! ### The statement -/

open OMA.S_mo_360463_c2 TensorProduct

abbrev TT := DualSteenrod ⊗[F₂] HomologyMO

noncomputable def inl : DualSteenrod →ₐ[F₂] TT := Algebra.TensorProduct.includeLeft

noncomputable def inr : HomologyMO →ₐ[F₂] TT := Algebra.TensorProduct.includeRight

theorem inl_apply (a : DualSteenrod) : inl a = a ⊗ₜ[F₂] (1 : HomologyMO) := rfl

theorem inr_apply (a : HomologyMO) : inr a = (1 : DualSteenrod) ⊗ₜ[F₂] a := rfl

theorem tmul_eq (a : DualSteenrod) (h : HomologyMO) : (a ⊗ₜ[F₂] h : TT) = inl a * inr h := by
  rw [inl_apply, inr_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem two_TT : (2 : TT) = 0 := by
  have h : (2 : F₂) = 0 := by decide
  have h1 : (2 : TT) = algebraMap F₂ TT 2 := (map_ofNat (algebraMap F₂ TT) 2).symm
  rw [h1, h, map_zero]

theorem xi_zero : xi 0 = 1 := rfl

theorem b_zero : b 0 = 1 := rfl

theorem z_zero : z 0 = 1 := by rw [z]

theorem z_succ (n : ℕ) : z (n + 1) = ((n + 1 : ℕ) : HomologyMO) * b (n + 1) +
    ∑ k : Fin n, b (n - k.val) * z (k.val + 1) := by rw [z]

theorem zeta_zero : zeta 0 = 1 := by rw [zeta]

theorem zeta_succ (n : ℕ) : zeta (n + 1) =
    ∑ i : Fin (n + 1), zeta i.val * xi (n + 1 - i.val) ^ (2 ^ i.val) := by rw [zeta]

theorem map_xiSeries : PowerSeries.map (inl : DualSteenrod →+* TT) xiSeries =
    ser fun i => inl (xi i) := by
  ext m
  rw [coeff_map, xiSeries, ser, coeff_mk, coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

theorem inl_coeff (m s : ℕ) : inl (PowerSeries.coeff m (xiSeries ^ s)) =
    PowerSeries.coeff m ((ser fun i => inl (xi i)) ^ s) := by
  rw [← map_xiSeries, ← map_pow, coeff_map]
  rfl

theorem rho_b (n : ℕ) : rho (b n) = ∑ s ∈ Finset.range (n + 1),
    PowerSeries.coeff (n + 1) ((ser fun i => inl (xi i)) ^ (s + 1)) * inr (b s) := by
  rcases n with _ | n
  · rw [b_zero, map_one, Finset.sum_range_one, b_zero, map_one, mul_one, pow_one, ser, coeff_mk]
    simp [xi_zero]
  · have h : rho (b (n + 1)) = ∑ s ∈ Finset.range (n + 2),
        PowerSeries.coeff (n + 2) (xiSeries ^ (s + 1)) ⊗ₜ[F₂] b s := by
      show rho (MvPolynomial.X n) = _
      rw [rho, MvPolynomial.aeval_X]
    rw [h]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [tmul_eq, inl_coeff]

theorem image_succ (f : HomologyMO →ₐ[F₂] TT) (n : ℕ) :
    f (z (n + 1)) = ((n + 1 : ℕ) : TT) * f (b (n + 1)) +
      ∑ k : Fin n, f (b (n - k.val)) * f (z (k.val + 1)) := by
  rw [z_succ, map_add, map_mul, map_natCast, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [map_mul]

end RR10M360463

open RR10M360463 in
theorem OMA.solution : type_of% @OMA.S_mo_360463_c2.main := by
  intro j
  have hr := relation (x := fun i => inl (OMA.S_mo_360463_c2.xi i))
    (β := fun n => inr (OMA.S_mo_360463_c2.b n)) (w := fun n => inr (OMA.S_mo_360463_c2.z n))
    (β' := fun n => OMA.S_mo_360463_c2.rho (OMA.S_mo_360463_c2.b n))
    (c := fun n => OMA.S_mo_360463_c2.rho (OMA.S_mo_360463_c2.z n)) two_TT
    (by show inl (OMA.S_mo_360463_c2.xi 0) = 1; rw [xi_zero, map_one])
    (by show inr (OMA.S_mo_360463_c2.b 0) = 1; rw [b_zero, map_one])
    (by show inr (OMA.S_mo_360463_c2.z 0) = 1; rw [z_zero, map_one])
    (image_succ inr)
    (by show OMA.S_mo_360463_c2.rho (OMA.S_mo_360463_c2.b 0) = 1; rw [b_zero, map_one])
    (by show OMA.S_mo_360463_c2.rho (OMA.S_mo_360463_c2.z 0) = 1; rw [z_zero, map_one])
    (image_succ OMA.S_mo_360463_c2.rho) rho_b
  have h := invert (x := fun i => inl (OMA.S_mo_360463_c2.xi i))
    (e := fun i => inl (OMA.S_mo_360463_c2.zeta i))
    (w := fun n => inr (OMA.S_mo_360463_c2.z n))
    (c := fun n => OMA.S_mo_360463_c2.rho (OMA.S_mo_360463_c2.z n)) two_TT
    (by show inl (OMA.S_mo_360463_c2.xi 0) = 1; rw [xi_zero, map_one])
    (by show inl (OMA.S_mo_360463_c2.zeta 0) = 1; rw [zeta_zero, map_one])
    (by
      intro n
      show inl (OMA.S_mo_360463_c2.zeta (n + 1)) = ∑ i ∈ Finset.range (n + 1),
        inl (OMA.S_mo_360463_c2.zeta i) * inl (OMA.S_mo_360463_c2.xi (n + 1 - i)) ^ (2 ^ i)
      rw [zeta_succ, map_sum, ← Fin.sum_univ_eq_sum_range (fun i =>
        inl (OMA.S_mo_360463_c2.zeta i) * inl (OMA.S_mo_360463_c2.xi (n + 1 - i)) ^ (2 ^ i)) (n + 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow]) hr j
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  show inl _ * inr _ ^ (2 ^ i) = _
  rw [tmul_eq, map_pow]
