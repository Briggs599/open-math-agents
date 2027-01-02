import OMAReductions.R_Erdos273_erdos_273_R1_H2_R3

/-!
Each group is a finite set of moduli, and whether `18 * n ≡ a d [MOD d]` holds depends only on
`n` modulo `d`. So it suffices to choose the residues `a` and to check every `n` below a common
multiple of the moduli of the group (9, 18, 288 and 1890). The residues are `18 * rep d`, where
`rep d` is the class of `n` that `d` covers:
* `36, 8, 48, 96, 288` cover `n` = 0 mod 2, 1 mod 4, 3 mod 8, 7 mod 16, 15 mod 16;
* `5, 15, 30, 90` cover the classes 0, 1, 2, 3 mod 5 (each has period 5 in `n`);
* `54, 135, 270` (periods 3, 15, 15) cover the class 4 mod 5;
* `14, 21, 63, 35, 105, 210, 315` (periods 7, 7, 7, 35, 35, 35, 35) cover the class `r` mod 5,
  where `r` is the class of the packet left out (or 4 when the left-out packet is not a single).
-/

namespace Erdos273StepH1

/-- A representative of the class of `n` covered by the modulus `d`. -/
def rep (r d : ℕ) : ℕ :=
  if d = 8 then 1 else if d = 48 then 3 else if d = 96 then 7 else if d = 288 then 15 else
  if d = 15 then 1 else if d = 30 then 2 else if d = 90 then 3 else
  if d = 54 then 4 else if d = 135 then 9 else if d = 270 then 14 else
  if d = 14 then r else if d = 21 then r + 5 else if d = 63 then r + 10 else
  if d = 35 then r + 15 else if d = 105 then r + 20 else if d = 210 then r + 25 else
  if d = 315 then r + 30 else 0

/-- The residues used when packet `i` is left out. -/
def A (i : Fin 6) (d : ℕ) : ℕ := 18 * rep (if i.val < 4 then i.val else 4) d

def packet : Fin 6 → Finset ℕ :=
  ![{5}, {15}, {30}, {90}, {54,135,270}, {14,21,63,35,105,210,315}]

def groups (i : Fin 6) : Fin 4 → Finset ℕ :=
  ![{9}, {18}, {36,8,48,96,288}, (Finset.univ.erase i).biUnion packet]

/-- A common multiple of the moduli of each group. -/
def M : Fin 4 → ℕ := ![9, 18, 288, 1890]

def U : Finset ℕ := {5,8,9,14,15,18,21,30,35,36,48,54,63,90,96,105,135,210,270,288,315}

theorem cover (s : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) (hm0 : 0 < m) (hm : ∀ d ∈ s, d ∣ m)
    (h : ∀ n < m, ∃ d ∈ s, Nat.ModEq d (18 * n) (a d)) :
    ∀ n : ℕ, ∃ d ∈ s, Nat.ModEq d (18 * n) (a d) := by
  intro n
  obtain ⟨d, hd, hn⟩ := h (n % m) (Nat.mod_lt n hm0)
  refine ⟨d, hd, ?_⟩
  have h1 : Nat.ModEq d (n % m) n := (Nat.mod_modEq n m).of_dvd (hm d hd)
  exact (h1.mul_left 18).symm.trans hn

theorem hU : ∀ d ∈ U, 5 ≤ d ∧ d ≠ 6 ∧ (2 * d + 1).Prime := by
  intro d hd
  simp only [U, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem hsub : ∀ (i : Fin 6) (j : Fin 4), groups i j ⊆ U := by
  decide +kernel

theorem hM0 : ∀ j : Fin 4, 0 < M j := by
  decide +kernel

theorem hM : ∀ (i : Fin 6) (j : Fin 4), ∀ d ∈ groups i j, d ∣ M j := by
  decide +kernel

theorem hC : ∀ (i : Fin 6) (j : Fin 4), ∀ n < M j,
    ∃ d ∈ groups i j, Nat.ModEq d (18 * n) (A i d) := by
  decide +kernel

end Erdos273StepH1

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1_H2_R3.H1 := by
  show ∀ (i : Fin 6) (j : Fin 4),
    (∀ d ∈ Erdos273StepH1.groups i j, 5 ≤ d ∧ d ≠ 6 ∧ (2 * d + 1).Prime) ∧
      ∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ Erdos273StepH1.groups i j, Nat.ModEq d (18 * n) (a d)
  intro i j
  exact ⟨fun d hd => Erdos273StepH1.hU d (Erdos273StepH1.hsub i j hd), Erdos273StepH1.A i,
    Erdos273StepH1.cover _ _ _ (Erdos273StepH1.hM0 j) (Erdos273StepH1.hM i j)
      (Erdos273StepH1.hC i j)⟩
