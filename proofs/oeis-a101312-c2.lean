import OMAStatements.S_oeis_a101312_c2
import Mathlib

namespace LV42a101312

open OMA.S_oeis_a101312_c2

/-! ### The number of skipped century years in closed form -/

theorem skips_succ (n : ℕ) (hn : 1900 ≤ n) :
    skips (n + 1) = skips n + (if IsSkip (n + 1) then 1 else 0) := by
  unfold skips
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_Icc_succ_top (show 1901 ≤ n + 1 by omega)]

theorem skips_1900 : skips 1900 = 0 := by
  first
  | (unfold skips; rw [Finset.Icc_eq_empty (show ¬ (1901 ≤ 1900) by norm_num)]; rfl)
  | (unfold skips; rw [Finset.Icc_eq_empty (show ¬ (1901 ≤ 1900) by norm_num)]; simp)
  | decide

theorem skips_closed (y : ℕ) (hy : 1900 ≤ y) : skips y + 15 + y / 400 = y / 100 := by
  induction y, hy using Nat.le_induction with
  | base =>
    have h0 := skips_1900
    omega
  | succ n hn ih =>
    rw [skips_succ n hn]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      omega
    · by_cases h1 : (n + 1) % 100 = 0
      · have h2 : (n + 1) % 400 = 0 := by
          by_contra h3
          exact h ⟨h1, h3⟩
        omega
      · omega

/-! ### Year types: weekday of 1 January and leap status -/

/-- Position in the 28-year block, with the closed form of `skips`. -/
def T (y : ℕ) : ℕ := (y - 1901 + 16 * (y / 100 - y / 400 - 15)) % 28

/-- `y` has the same type as the year `1901 + T y` of the basic block. -/
def Q (y : ℕ) : Prop :=
  daysBeforeYear y % 7 = daysBeforeYear (1901 + T y) % 7 ∧ isLeap y = isLeap (1901 + T y)

theorem base400 : ∀ r < 400, ¬ IsSkip (1901 + r) →
    (daysBeforeYear (1901 + r) % 7 =
        daysBeforeYear (1901 + (1901 + r - 1901 + 16 * ((1901 + r) / 100 - (1901 + r) / 400 - 15)) % 28) % 7 ∧
      isLeap (1901 + r) =
        isLeap (1901 + (1901 + r - 1901 + 16 * ((1901 + r) / 100 - (1901 + r) / 400 - 15)) % 28)) := by
  decide +kernel

theorem Q_base (r : ℕ) (hr : r < 400) (h : ¬ IsSkip (1901 + r)) : Q (1901 + r) :=
  base400 r hr h

theorem Q_shift (y : ℕ) (hy : 1901 ≤ y) (h : Q y) : Q (y + 400) := by
  have hc := skips_closed y (by omega)
  have hT : T (y + 400) = T y := by
    unfold T
    omega
  have hd : daysBeforeYear (y + 400) % 7 = daysBeforeYear y % 7 := by
    have e1 : (y + 400 - 1) / 4 = (y - 1) / 4 + 100 := by omega
    have e2 : (y + 400 - 1) / 100 = (y - 1) / 100 + 4 := by omega
    have e3 : (y + 400 - 1) / 400 = (y - 1) / 400 + 1 := by omega
    have e4 : (y - 1) / 100 ≤ (y - 1) / 4 := by omega
    have e5 : y + 400 - 1 = (y - 1) + 400 := by omega
    unfold daysBeforeYear
    rw [e1, e2, e3, e5]
    omega
  have hl : isLeap (y + 400) = isLeap y := by
    unfold isLeap
    rw [show (y + 400) % 4 = y % 4 by omega, show (y + 400) % 100 = y % 100 by omega,
      show (y + 400) % 400 = y % 400 by omega]
  unfold Q at *
  rw [hT, hd, hl]
  exact h

theorem Q_all (y : ℕ) (hy : 1901 ≤ y) (hs : ¬ IsSkip y) : Q y := by
  have key : ∀ q r, r < 400 → ¬ IsSkip (1901 + 400 * q + r) → Q (1901 + 400 * q + r) := by
    intro q
    induction q with
    | zero =>
      intro r hr h
      have e0 : 1901 + 400 * 0 + r = 1901 + r := by omega
      rw [e0] at h ⊢
      exact Q_base r hr h
    | succ q ih =>
      intro r hr h
      have e : 1901 + 400 * (q + 1) + r = (1901 + 400 * q + r) + 400 := by omega
      rw [e] at h ⊢
      have h' : ¬ IsSkip (1901 + 400 * q + r) := by
        intro h2
        apply h
        obtain ⟨a, b⟩ := h2
        exact ⟨by omega, by omega⟩
      exact Q_shift _ (by omega) (ih r hr h')
  have hk := key ((y - 1901) / 400) ((y - 1901) % 400) (Nat.mod_lt _ (by norm_num))
  have e : 1901 + 400 * ((y - 1901) / 400) + (y - 1901) % 400 = y := by omega
  rw [e] at hk
  exact hk hs

/-! ### The count depends only on the year type -/

def dbmL (L : Bool) (m : ℕ) : ℕ :=
  ((List.range (m - 1)).map (fun i => if i + 1 = 2 then (if L then 29 else 28)
    else if i + 1 = 4 ∨ i + 1 = 6 ∨ i + 1 = 9 ∨ i + 1 = 11 then 30 else 31)).sum

theorem dbm_eq (y m : ℕ) : daysBeforeMonth y m = dbmL (isLeap y) m := rfl

def G (L : Bool) (c : ℕ) : ℕ :=
  ((List.range 12).filter (fun i => (c + dbmL L (i + 1)) % 7 == 0)).length

theorem count_eq (y d w : ℕ) (hw : w < 7) :
    count y d w = G (isLeap y) ((daysBeforeYear y + (d - 1) + (7 - w)) % 7) := by
  unfold count G weekday
  congr 1
  apply List.filter_congr
  intro i _
  try dsimp only
  rw [dbm_eq]
  have key : ((daysBeforeYear y + dbmL (isLeap y) (i + 1) + (d - 1)) % 7 = w) ↔
      (((daysBeforeYear y + (d - 1) + (7 - w)) % 7 + dbmL (isLeap y) (i + 1)) % 7 = 0) := by
    omega
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact key

theorem cyc : ∀ s < 28, ∀ t < 7,
    isLeap (1901 + (s + 4 * t) % 28) = isLeap (1901 + s) ∧
      daysBeforeYear (1901 + (s + 4 * t) % 28) % 7 = (daysBeforeYear (1901 + s) + 5 * t) % 7 := by
  decide +kernel

theorem solve : ∀ d w : ℕ, 1 ≤ d → d ≤ 28 → w < 7 →
    ∃ k < 28, ∀ y : ℕ, 1901 ≤ y → ¬ IsSkip y →
      count y d w = basic (y - 1901 + 16 * skips y + k) := by
  intro d w hd1 hd2 hw
  obtain ⟨t, ht, ht7⟩ : ∃ t, t = (3 * (d + 12 - w)) % 7 ∧ t < 7 :=
    ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  refine ⟨4 * t, by omega, ?_⟩
  intro y hy hs
  have hQ := Q_all y hy hs
  have hc := skips_closed y (by omega)
  have hT28 : T y < 28 := by
    unfold T
    exact Nat.mod_lt _ (by norm_num)
  have hidx : (y - 1901 + 16 * skips y + 4 * t) % 28 = (T y + 4 * t) % 28 := by
    unfold T
    omega
  obtain ⟨hQd, hQl⟩ := hQ
  obtain ⟨hcl, hcd⟩ := cyc (T y) hT28 t ht7
  have h1 : count y d w = G (isLeap y) ((daysBeforeYear y + (d - 1) + (7 - w)) % 7) :=
    count_eq y d w hw
  have h2 : basic (y - 1901 + 16 * skips y + 4 * t) = count (1901 + (T y + 4 * t) % 28) 13 4 := by
    show count (1901 + (y - 1901 + 16 * skips y + 4 * t) % 28) 13 4 = _
    rw [hidx]
  have h3 : count (1901 + (T y + 4 * t) % 28) 13 4 =
      G (isLeap (1901 + (T y + 4 * t) % 28))
        ((daysBeforeYear (1901 + (T y + 4 * t) % 28) + (13 - 1) + (7 - 4)) % 7) :=
    count_eq _ 13 4 (by norm_num)
  have h4 : (daysBeforeYear y + (d - 1) + (7 - w)) % 7 =
      (daysBeforeYear (1901 + (T y + 4 * t) % 28) + (13 - 1) + (7 - 4)) % 7 := by
    omega
  rw [h1, h2, h3, h4, hcl, ← hQl]

end LV42a101312

theorem OMA.solution : type_of% @OMA.S_oeis_a101312_c2.main := LV42a101312.solve
