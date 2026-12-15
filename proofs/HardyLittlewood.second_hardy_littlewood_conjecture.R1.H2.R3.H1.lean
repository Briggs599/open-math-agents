import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R3
import Mathlib

/-! Finite check by kernel evaluation: for each residue `r < 210` and window length
`27 ≤ y ≤ 134`, the count of `i < y` with `r + i + 1` coprime to `210` is at most the number
of trial-division primes `≤ y`, which is a lower bound for `π y`. -/

namespace D23HL

def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt f n + (if f n then 1 else 0)

def isPrimeB (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2) || (n % d != 0)

def cop (r i : Nat) : Bool :=
  decide ((r + i + 1) % 2 ≠ 0 ∧ (r + i + 1) % 3 ≠ 0 ∧ (r + i + 1) % 5 ≠ 0 ∧ (r + i + 1) % 7 ≠ 0)

def checkAll : Bool :=
  (List.range 210).all fun r => (List.range 108).all fun k =>
    decide (cnt (cop r) (k + 27) ≤ cnt isPrimeB (k + 27 + 1))

theorem checkAll_ok : checkAll = true := by decide +kernel

theorem cnt_spec (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    Nat.count p n = cnt (fun i => decide (p i)) n := by
  induction n with
  | zero => simp [Nat.count_zero, cnt]
  | succ n ih =>
    rw [Nat.count_succ, ih]
    simp [cnt]

theorem isPrimeB_sound (n : ℕ) (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun m hm hdvd => ?_⟩
  have hm' := hall m (List.mem_range.2 hm)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hm'
  rcases hm' with hm2 | hmod
  · interval_cases m
    · rw [Nat.zero_dvd] at hdvd
      omega
    · rfl
  · exact absurd (Nat.dvd_iff_mod_eq_zero.mp hdvd) hmod

end D23HL

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R3.H1 := by
  intro r hr y hy1 hy2
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 27 := ⟨y - 27, by omega⟩
  have hk : D23HL.cnt (D23HL.cop r) (k + 27) ≤ D23HL.cnt D23HL.isPrimeB (k + 27 + 1) := by
    have h := D23HL.checkAll_ok
    unfold D23HL.checkAll at h
    rw [List.all_eq_true] at h
    have h' := h r (List.mem_range.2 hr)
    rw [List.all_eq_true] at h'
    have h'' := h' k (List.mem_range.2 (by omega))
    exact of_decide_eq_true h''
  have hpr : D23HL.cnt D23HL.isPrimeB (k + 27 + 1)
      = Nat.count (fun i => D23HL.isPrimeB i = true) (k + 27 + 1) := by
    rw [D23HL.cnt_spec]
    simp
  calc Nat.count _ (k + 27) = D23HL.cnt (D23HL.cop r) (k + 27) := D23HL.cnt_spec _ _
    _ ≤ D23HL.cnt D23HL.isPrimeB (k + 27 + 1) := hk
    _ = Nat.count (fun i => D23HL.isPrimeB i = true) (k + 27 + 1) := hpr
    _ ≤ Nat.primeCounting' (k + 27 + 1) :=
        Nat.count_mono_left fun j _ hj => D23HL.isPrimeB_sound j hj
    _ = Nat.primeCounting (k + 27) := rfl
