import OMAStatements.S_mo_101332
import Mathlib

/-! Own proof of mo-101332 (lane D164): the top Wronskian coefficient is computed by isolating
the single surviving term of each convolution; in characteristic p it must vanish; the two
unicritical examples are computed coefficientwise; Riemann-Hurwitz by linear arithmetic. -/

namespace OMA.S_mo_101332

section W
variable {k : Type} [Field k]

theorem sumFin_eq (n : Nat) (f : Nat → k) : sumFin n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin n f + f n = _
    rw [ih, Finset.sum_range_succ]

theorem wr_lead (P Q : Nat → k) (d q : Nat) (hqd : q < d) (hP : HasDeg P d) (hQ : HasDeg Q q) :
    wronskian P Q (d + q - 1) = ((d - q : Nat) : k) * (P d * Q q) := by
  have h1 : polyMul (polyDeriv P) Q (d + q - 1) = (d : k) * (P d * Q q) := by
    unfold polyMul polyDeriv
    rw [sumFin_eq, Finset.sum_eq_single (d - 1)]
    · rw [show d - 1 + 1 = d by omega, show d + q - 1 - (d - 1) = q by omega]
      ring
    · intro i _ hi
      by_cases h : d < i + 1
      · rw [hP.2 _ h]
        ring
      · rw [hQ.2 _ (by omega)]
        ring
    · intro h
      exfalso
      apply h
      rw [Finset.mem_range]
      omega
  have h2 : polyMul P (polyDeriv Q) (d + q - 1) = (q : k) * (P d * Q q) := by
    unfold polyMul polyDeriv
    rw [sumFin_eq, Finset.sum_eq_single d]
    · rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · subst hq0
        rw [show d + 0 - 1 - d + 1 = 1 by omega, hQ.2 1 (by omega)]
        simp
      · rw [show d + q - 1 - d + 1 = q by omega]
        ring
    · intro i _ hi
      by_cases h : d < i
      · rw [hP.2 _ h]
        ring
      · rw [hQ.2 _ (by omega)]
        ring
    · intro h
      rw [Finset.mem_range] at h
      have hq0 : q = 0 := by omega
      subst hq0
      rw [show d + 0 - 1 - d + 1 = 1 by omega, hQ.2 1 (by omega)]
      ring
  show polyMul (polyDeriv P) Q (d + q - 1) - polyMul P (polyDeriv Q) (d + q - 1) = _
  rw [h1, h2, Nat.cast_sub hqd.le]
  ring

theorem mul_one_right (P : Nat → k) (n : Nat) : polyMul P (polyOne k) n = P n := by
  unfold polyMul polyOne
  rw [sumFin_eq, Finset.sum_eq_single n]
  · rw [Nat.sub_self, if_pos rfl, mul_one]
  · intro i hi hin
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega), mul_zero]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_range]
    omega

theorem deriv_one (n : Nat) : polyDeriv (polyOne k) n = 0 := by
  unfold polyDeriv polyOne
  rw [if_neg (by omega), mul_zero]

theorem mul_zero_fun (P : Nat → k) (n : Nat) : polyMul P (fun _ => (0 : k)) n = 0 := by
  unfold polyMul
  rw [sumFin_eq]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_zero]

theorem part3a (p : Nat) (hc : CharPField k p) (d : Nat) (hd : 1 < d) (hpd : p ∣ d) :
    HasDeg (polyZeroModP k d) d ∧ HasDeg (polyOne k) 0 ∧
      IsConstNonzero (wronskian (polyZeroModP k d) (polyOne k)) := by
  have hdk : (d : k) = 0 := (hc.2 d).mpr hpd
  have hW : ∀ n, wronskian (polyZeroModP k d) (polyOne k) n =
      polyDeriv (polyZeroModP k d) n := by
    intro n
    show polyMul (polyDeriv (polyZeroModP k d)) (polyOne k) n -
      polyMul (polyZeroModP k d) (polyDeriv (polyOne k)) n = _
    rw [mul_one_right]
    have : polyDeriv (polyOne k) = fun _ => (0 : k) := funext deriv_one
    rw [this, mul_zero_fun, sub_zero]
  refine ⟨⟨?_, fun i hi => ?_⟩, ⟨?_, fun i hi => ?_⟩, ?_, fun i hi => ?_⟩
  · unfold polyZeroModP
    rw [if_pos rfl]
    exact one_ne_zero
  · unfold polyZeroModP
    rw [if_neg (by omega), if_neg (by omega)]
  · unfold polyOne
    rw [if_pos rfl]
    exact one_ne_zero
  · unfold polyOne
    rw [if_neg (by omega)]
  · rw [hW]
    unfold polyDeriv polyZeroModP
    rw [if_neg (by omega), if_pos rfl]
    simp
  · rw [hW]
    unfold polyDeriv polyZeroModP
    by_cases h : i + 1 = d
    · rw [if_pos h, h, hdk, zero_mul]
    · rw [if_neg h, if_neg (by omega), mul_zero]

theorem part3b (p : Nat) (hc : CharPField k p) (d : Nat) (hd : 1 < d) (hpd : p ∣ (d - 1)) :
    HasDeg (polyOneModP k d) d ∧ HasDeg (polyX k) 1 ∧ polyOneModP k d 0 = 1 ∧
      IsConstNonzero (wronskian (polyOneModP k d) (polyX k)) := by
  have hdk : ((d - 1 : Nat) : k) = 0 := (hc.2 (d - 1)).mpr hpd
  have hdk' : (d : k) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_eq_zero] at hdk
    exact hdk
  have hdX : polyDeriv (polyX k) = polyOne k := by
    funext n
    unfold polyDeriv polyX polyOne
    by_cases h : n = 0
    · subst h
      rw [if_pos rfl, if_pos rfl]
      simp
    · rw [if_neg (by omega), if_neg h, mul_zero]
  -- (P' * X)(n)
  have hA : ∀ n, polyMul (polyDeriv (polyOneModP k d)) (polyX k) n =
      if n = d then (d : k) else 0 := by
    intro n
    unfold polyMul polyX
    rw [sumFin_eq]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [Finset.sum_range_one, if_neg (by omega), mul_zero, if_neg (by omega)]
    · rw [Finset.sum_eq_single (n - 1)]
      · rw [if_pos (by omega)]
        unfold polyDeriv polyOneModP
        rw [mul_one, show n - 1 + 1 = n by omega]
        by_cases h : n = d
        · rw [if_pos h, if_pos h, mul_one, h]
        · rw [if_neg h, if_neg h, if_neg (by omega), mul_zero]
      · intro i hi hin
        rw [Finset.mem_range] at hi
        rw [if_neg (by omega), mul_zero]
      · intro h
        exfalso
        apply h
        rw [Finset.mem_range]
        omega
  have hB : ∀ n, polyMul (polyOneModP k d) (polyDeriv (polyX k)) n = polyOneModP k d n := by
    intro n
    rw [hdX, mul_one_right]
  have hW : ∀ n, wronskian (polyOneModP k d) (polyX k) n =
      (if n = d then (d : k) else 0) - polyOneModP k d n := by
    intro n
    show polyMul (polyDeriv (polyOneModP k d)) (polyX k) n -
      polyMul (polyOneModP k d) (polyDeriv (polyX k)) n = _
    rw [hA, hB]
  refine ⟨⟨?_, fun i hi => ?_⟩, ⟨?_, fun i hi => ?_⟩, ?_, ?_, fun i hi => ?_⟩
  · unfold polyOneModP
    rw [if_pos rfl]
    exact one_ne_zero
  · unfold polyOneModP
    rw [if_neg (by omega), if_neg (by omega)]
  · unfold polyX
    rw [if_pos rfl]
    exact one_ne_zero
  · unfold polyX
    rw [if_neg (by omega)]
  · unfold polyOneModP
    rw [if_neg (by omega), if_pos rfl]
  · rw [hW]
    unfold polyOneModP
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    simp
  · rw [hW]
    unfold polyOneModP
    by_cases h : i = d
    · rw [if_pos h, if_pos h, hdk', sub_self]
    · rw [if_neg h, if_neg h, if_neg (by omega), sub_zero]

end W

theorem part2 (k : Type) [Field k] (p : Nat) (hc : CharPField k p) (P Q : Nat → k) (d q : Nat)
    (hd : 1 < d) (hqd : q < d) (hP : HasDeg P d) (hQ : HasDeg Q q)
    (hW : IsConstNonzero (wronskian P Q)) : p ∣ (d - q) := by
  have h0 := hW.2 (d + q - 1) (by omega)
  rw [wr_lead P Q d q hqd hP hQ] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact (hc.2 (d - q)).mp h
  · exfalso
    exact mul_ne_zero hP.1 hQ.1 h

end OMA.S_mo_101332

theorem OMA.solution : type_of% @OMA.S_mo_101332.main := by
  exact ⟨fun k _ P Q d q hqd hP hQ => OMA.S_mo_101332.wr_lead P Q d q hqd hP hQ,
    fun k _ p hc P Q d q hd hqd hP hQ hW => OMA.S_mo_101332.part2 k p hc P Q d q hd hqd hP hQ hW,
    fun k _ p hc => ⟨fun d hd hpd => OMA.S_mo_101332.part3a p hc d hd hpd,
      fun d hd hpd => OMA.S_mo_101332.part3b p hc d hd hpd⟩,
    fun g d e w _ _ _ h => ⟨by omega, by omega, by omega⟩⟩
