import OMAReductions.R_bb6_sheep_map_R2
import Mathlib

/-!
Step H2 of reduction bb6-sheep-map.R2. Write x = 2^a y with y odd. Each of the first a raw steps
halves x and adds to the second counter; then one step (y at least 5) or two steps (y = 3) give
the next reset, and the second counters add up to the stated formula.
-/

namespace FILER49SHEEP

open OMA.S_bb6_sheep_map

/-- The raw step lifted to `Option`. -/
def adv (o : Option (ℕ × ℕ)) : Option (ℕ × ℕ) := o.bind step

theorem adv_odd (j n : ℕ) : adv (some (2 * j + 3, n)) = some (j, j + n + 4) := by
  have h1 : ¬ ((2 * j + 1) % 2 = 0) := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  show step (2 * j + 1 + 2, n) = _
  first
    | (simp only [step, if_neg h1, h2]; done)
    | (show (if (2 * j + 1) % 2 = 0 then some (3 * ((2 * j + 1) / 2) + n + 2, 2)
        else some ((2 * j + 1) / 2, (2 * j + 1) / 2 + n + 4)) = _
       rw [if_neg h1, h2])

theorem adv_even (j n : ℕ) : adv (some (2 * j + 2, n)) = some (3 * j + n + 2, 2) := by
  have h1 : (2 * j) % 2 = 0 := by omega
  have h2 : (2 * j) / 2 = j := by omega
  show step (2 * j + 2, n) = _
  first
    | (simp only [step, if_pos h1, h2]; done)
    | (show (if (2 * j) % 2 = 0 then some (3 * ((2 * j) / 2) + n + 2, 2)
        else some ((2 * j) / 2, (2 * j) / 2 + n + 4)) = _
       rw [if_pos h1, h2])

theorem it1 (o : Option (ℕ × ℕ)) : adv^[1] o = adv o := rfl

theorem it2 (o : Option (ℕ × ℕ)) : adv^[2] o = adv (adv o) := rfl

/-- Halving phase: from `2 ^ a * y` down to the odd part `y`. -/
theorem halve (y : ℕ) (hy : 3 ≤ y) : ∀ a n : ℕ,
    adv^[a] (some (2 ^ a * y - 3, n)) = some (y - 3, n + a + (2 ^ a * y - y)) := by
  intro a
  induction a with
  | zero => intro n; simp
  | succ a ih =>
    intro n
    have hz : y ≤ 2 ^ a * y := Nat.le_mul_of_pos_left y (Nat.two_pow_pos a)
    have hs : 2 ^ (a + 1) * y = 2 * (2 ^ a * y) := by ring
    have e1 : 2 ^ (a + 1) * y - 3 = 2 * (2 ^ a * y - 3) + 3 := by omega
    rw [Function.iterate_succ_apply, e1, adv_odd, ih]
    congr 2
    omega

theorem key (a y : ℕ) (hodd : y % 2 = 1) (hy : 3 ≤ y) :
    ∃ t : ℕ, 0 < t ∧ adv^[t] (some (2 ^ a * y - 3, 2)) =
      some ((if y = 3 then 2 ^ a * y + a + 3 else 2 ^ a * y + (y - 1) / 2 + a) - 3, 2) := by
  have hz : y ≤ 2 ^ a * y := Nat.le_mul_of_pos_left y (Nat.two_pow_pos a)
  by_cases h3 : y = 3
  · refine ⟨a + 2, by omega, ?_⟩
    have e0 : y - 3 = 0 := by omega
    have e1 : 2 + a + (2 ^ a * y - y) = (1 + a + (2 ^ a * y - y)) + 1 := by omega
    have e2 : adv (some (0, (1 + a + (2 ^ a * y - y)) + 1)) =
        some (2 * 0 + 2, 1 + a + (2 ^ a * y - y)) := rfl
    rw [Nat.add_comm a 2, Function.iterate_add_apply, halve y hy, e0, e1,
      it2, e2, adv_even, if_pos h3]
    congr 2
    omega
  · refine ⟨a + 1, by omega, ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, y = 2 * j + 5 := ⟨(y - 5) / 2, by omega⟩
    have e0 : y - 3 = 2 * j + 2 := by omega
    rw [Nat.add_comm a 1, Function.iterate_add_apply, halve y hy, e0,
      it1, adv_even, if_neg h3]
    congr 2
    omega

end FILER49SHEEP

theorem OMA.solution : OMA.R_bb6_sheep_map_R2.H2 := by
  intro x hx hne
  have hx0 : x ≠ 0 := by omega
  have hfac : 2 ^ x.factorization 2 * (x / 2 ^ x.factorization 2) = x :=
    Nat.ordProj_mul_ordCompl_eq_self x 2
  have hnd : ¬ 2 ∣ x / 2 ^ x.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hx0
  have gen : ∀ a y : ℕ, 2 ^ a * y = x → ¬ 2 ∣ y →
      (if y = 1 then x else if y = 3 then x + a + 3 else x + (y - 1) / 2 + a) ≠ x →
      ∃ t : ℕ, 0 < t ∧ FILER49SHEEP.adv^[t] (some (x - 3, 2)) =
        some ((if y = 1 then x else if y = 3 then x + a + 3
          else x + (y - 1) / 2 + a) - 3, 2) := by
    intro a y h1 h2 h3
    have hy1 : y ≠ 1 := fun h => h3 (if_pos h)
    have hodd : y % 2 = 1 := by omega
    have hk := FILER49SHEEP.key a y hodd (by omega)
    rw [h1] at hk
    rw [if_neg hy1]
    exact hk
  exact gen (x.factorization 2) (x / 2 ^ x.factorization 2) hfac hnd hne
