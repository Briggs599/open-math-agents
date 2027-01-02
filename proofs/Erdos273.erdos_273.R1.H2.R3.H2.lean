import OMAReductions.R_Erdos273_erdos_273_R1_H2_R3

/-!
Whether `6 * n ≡ b d [MOD d]` holds depends only on `n` modulo `d / gcd 6 d`, and every such
period divides `2100` (equivalently `d ∣ 6 * 2100`). So it suffices to choose `b` and to check every
`n < 2100`. The residues `b d = 6 * r d` cover:
* `5, 15, 30`: `n` = 0, 1, 2 mod 5;
* `20, 120, 50, 75, 300, 200, 600`: the class 3 mod 5 (by `n` mod 10, 20, 25, 25, 50, 100, 100);
* `14, 21, 35, 105, 210`: the classes 0..4 mod 7 inside 4 mod 5; `90` covers 4 mod 5, 0 mod 3;
  `63, 315` finish 5 mod 7 (1 and 2 mod 3); `140, 56, 168` finish 6 mod 7 (even; 1, 3 mod 4).
-/

namespace Erdos273StepH2

/-- The residues. -/
def b (d : ℕ) : ℕ :=
  if d = 15 then 6 else if d = 20 then 18 else if d = 21 then 6 else if d = 30 then 12 else
  if d = 35 then 54 else if d = 50 then 18 else if d = 56 then 78 else if d = 63 then 114 else
  if d = 75 then 48 else if d = 90 then 54 else if d = 105 then 144 else if d = 120 then 48 else
  if d = 140 then 204 else if d = 168 then 162 else if d = 200 then 108 else
  if d = 210 then 24 else if d = 300 then 228 else if d = 315 then 534 else
  if d = 600 then 588 else 0

def B : Finset ℕ := {5,14,15,20,21,30,35,50,56,63,75,90,105,120,140,168,200,210,300,315,600}

theorem cover (s : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) (hm0 : 0 < m) (hm : ∀ d ∈ s, d ∣ 6 * m)
    (h : ∀ n < m, ∃ d ∈ s, Nat.ModEq d (6 * n) (a d)) :
    ∀ n : ℕ, ∃ d ∈ s, Nat.ModEq d (6 * n) (a d) := by
  intro n
  obtain ⟨d, hd, hn⟩ := h (n % m) (Nat.mod_lt n hm0)
  refine ⟨d, hd, ?_⟩
  have h0 : Nat.ModEq d (6 * m * (n / m)) 0 :=
    Nat.modEq_zero_iff_dvd.mpr ((hm d hd).mul_right (n / m))
  have key : Nat.ModEq d (6 * (n % m) + 6 * m * (n / m)) (6 * (n % m)) := by
    have := (Nat.ModEq.refl (6 * (n % m))).add h0
    rwa [Nat.add_zero] at this
  have e : 6 * n = 6 * (n % m) + 6 * m * (n / m) := by
    have := Nat.mod_add_div n m
    rw [mul_assoc, ← mul_add, this]
  rw [e]
  exact key.trans hn

theorem hB : ∀ d ∈ B, 5 ≤ d ∧ d ≠ 6 ∧ (2 * d + 1).Prime := by
  intro d hd
  simp only [B, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem hdvd : ∀ d ∈ B, d ∣ 6 * 2100 := by
  decide +kernel

theorem hC : ∀ n < 2100, ∃ d ∈ B, Nat.ModEq d (6 * n) (b d) := by
  decide +kernel

end Erdos273StepH2

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1_H2_R3.H2 := by
  show (∀ d ∈ Erdos273StepH2.B, 5 ≤ d ∧ d ≠ 6 ∧ (2 * d + 1).Prime) ∧
    ∃ b : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ Erdos273StepH2.B, Nat.ModEq d (6 * n) (b d)
  exact ⟨Erdos273StepH2.hB, Erdos273StepH2.b,
    Erdos273StepH2.cover _ _ 2100 (by norm_num) Erdos273StepH2.hdvd Erdos273StepH2.hC⟩
