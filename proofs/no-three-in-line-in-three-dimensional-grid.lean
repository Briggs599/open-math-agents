import OMAStatements.S_no_three_in_line_in_three_dimensional_grid
import Mathlib

/-! Lower bound `74 ≤ a 7`: an explicit 74-point set in the `7 × 7 × 7` grid with no three points
collinear, checked by kernel evaluation of an integer cross-product test. -/

namespace OMA.P_no_three_in_line_in_three_dimensional_grid

open OMA.S_no_three_in_line_in_three_dimensional_grid

/-- The witness: 74 points of the grid `{0, ..., 6}^3`. -/
def W : List (ℕ × ℕ × ℕ) := [
  (0, 0, 1), (0, 1, 0), (0, 1, 4), (0, 2, 2), (0, 2, 4), (0, 3, 5), (0, 3, 6), (0, 4, 1),
  (0, 4, 2), (0, 5, 3), (0, 6, 3), (0, 6, 6), (1, 0, 5), (1, 1, 3), (1, 2, 6), (1, 3, 1),
  (1, 5, 0), (1, 5, 6), (1, 6, 2), (1, 6, 5), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 5),
  (2, 2, 2), (2, 2, 6), (2, 4, 5), (2, 5, 1), (2, 5, 4), (2, 6, 2), (3, 0, 2), (3, 0, 3),
  (3, 1, 4), (3, 1, 6), (3, 2, 0), (3, 2, 4), (3, 3, 0), (3, 4, 1), (3, 4, 2), (3, 5, 5),
  (3, 5, 6), (3, 6, 1), (3, 6, 5), (4, 0, 0), (4, 1, 1), (4, 1, 5), (4, 2, 5), (4, 3, 6),
  (4, 4, 6), (4, 5, 1), (4, 5, 2), (4, 6, 3), (4, 6, 4), (5, 0, 3), (5, 0, 5), (5, 1, 1),
  (5, 1, 3), (5, 2, 5), (5, 3, 0), (5, 3, 1), (5, 4, 6), (5, 5, 0), (5, 5, 2), (5, 6, 4),
  (5, 6, 6), (6, 0, 2), (6, 1, 6), (6, 2, 0), (6, 2, 3), (6, 3, 2), (6, 3, 3), (6, 4, 5),
  (6, 5, 4), (6, 6, 1)]

/-- Integer cross-product test for `a, b, c` written without subtraction: the three components of
`(b - a) × (c - a)` vanish. -/
def colP (a b c : ℕ × ℕ × ℕ) : Prop :=
  b.1 * c.2.1 + b.2.1 * a.1 + a.2.1 * c.1 = b.2.1 * c.1 + b.1 * a.2.1 + a.1 * c.2.1 ∧
  b.2.1 * c.2.2 + b.2.2 * a.2.1 + a.2.2 * c.2.1 = b.2.2 * c.2.1 + b.2.1 * a.2.2 + a.2.1 * c.2.2 ∧
  b.2.2 * c.1 + b.1 * a.2.2 + a.1 * c.2.2 = b.1 * c.2.2 + b.2.2 * a.1 + a.2.2 * c.1

instance (a b c : ℕ × ℕ × ℕ) : Decidable (colP a b c) := by unfold colP; infer_instance

/-- For a fixed point `a`, every pair `b, c` of the witness with `a, b, c` pairwise distinct
fails the cross-product test. -/
def chkA (a : ℕ × ℕ × ℕ) : Bool :=
  W.all fun b => W.all fun c => decide (a = b ∨ b = c ∨ a = c ∨ ¬ colP a b c)

theorem c0 : chkA (0, 0, 1) = true := by decide +kernel
theorem c1 : chkA (0, 1, 0) = true := by decide +kernel
theorem c2 : chkA (0, 1, 4) = true := by decide +kernel
theorem c3 : chkA (0, 2, 2) = true := by decide +kernel
theorem c4 : chkA (0, 2, 4) = true := by decide +kernel
theorem c5 : chkA (0, 3, 5) = true := by decide +kernel
theorem c6 : chkA (0, 3, 6) = true := by decide +kernel
theorem c7 : chkA (0, 4, 1) = true := by decide +kernel
theorem c8 : chkA (0, 4, 2) = true := by decide +kernel
theorem c9 : chkA (0, 5, 3) = true := by decide +kernel
theorem c10 : chkA (0, 6, 3) = true := by decide +kernel
theorem c11 : chkA (0, 6, 6) = true := by decide +kernel
theorem c12 : chkA (1, 0, 5) = true := by decide +kernel
theorem c13 : chkA (1, 1, 3) = true := by decide +kernel
theorem c14 : chkA (1, 2, 6) = true := by decide +kernel
theorem c15 : chkA (1, 3, 1) = true := by decide +kernel
theorem c16 : chkA (1, 5, 0) = true := by decide +kernel
theorem c17 : chkA (1, 5, 6) = true := by decide +kernel
theorem c18 : chkA (1, 6, 2) = true := by decide +kernel
theorem c19 : chkA (1, 6, 5) = true := by decide +kernel
theorem c20 : chkA (2, 0, 0) = true := by decide +kernel
theorem c21 : chkA (2, 0, 1) = true := by decide +kernel
theorem c22 : chkA (2, 1, 0) = true := by decide +kernel
theorem c23 : chkA (2, 1, 5) = true := by decide +kernel
theorem c24 : chkA (2, 2, 2) = true := by decide +kernel
theorem c25 : chkA (2, 2, 6) = true := by decide +kernel
theorem c26 : chkA (2, 4, 5) = true := by decide +kernel
theorem c27 : chkA (2, 5, 1) = true := by decide +kernel
theorem c28 : chkA (2, 5, 4) = true := by decide +kernel
theorem c29 : chkA (2, 6, 2) = true := by decide +kernel
theorem c30 : chkA (3, 0, 2) = true := by decide +kernel
theorem c31 : chkA (3, 0, 3) = true := by decide +kernel
theorem c32 : chkA (3, 1, 4) = true := by decide +kernel
theorem c33 : chkA (3, 1, 6) = true := by decide +kernel
theorem c34 : chkA (3, 2, 0) = true := by decide +kernel
theorem c35 : chkA (3, 2, 4) = true := by decide +kernel
theorem c36 : chkA (3, 3, 0) = true := by decide +kernel
theorem c37 : chkA (3, 4, 1) = true := by decide +kernel
theorem c38 : chkA (3, 4, 2) = true := by decide +kernel
theorem c39 : chkA (3, 5, 5) = true := by decide +kernel
theorem c40 : chkA (3, 5, 6) = true := by decide +kernel
theorem c41 : chkA (3, 6, 1) = true := by decide +kernel
theorem c42 : chkA (3, 6, 5) = true := by decide +kernel
theorem c43 : chkA (4, 0, 0) = true := by decide +kernel
theorem c44 : chkA (4, 1, 1) = true := by decide +kernel
theorem c45 : chkA (4, 1, 5) = true := by decide +kernel
theorem c46 : chkA (4, 2, 5) = true := by decide +kernel
theorem c47 : chkA (4, 3, 6) = true := by decide +kernel
theorem c48 : chkA (4, 4, 6) = true := by decide +kernel
theorem c49 : chkA (4, 5, 1) = true := by decide +kernel
theorem c50 : chkA (4, 5, 2) = true := by decide +kernel
theorem c51 : chkA (4, 6, 3) = true := by decide +kernel
theorem c52 : chkA (4, 6, 4) = true := by decide +kernel
theorem c53 : chkA (5, 0, 3) = true := by decide +kernel
theorem c54 : chkA (5, 0, 5) = true := by decide +kernel
theorem c55 : chkA (5, 1, 1) = true := by decide +kernel
theorem c56 : chkA (5, 1, 3) = true := by decide +kernel
theorem c57 : chkA (5, 2, 5) = true := by decide +kernel
theorem c58 : chkA (5, 3, 0) = true := by decide +kernel
theorem c59 : chkA (5, 3, 1) = true := by decide +kernel
theorem c60 : chkA (5, 4, 6) = true := by decide +kernel
theorem c61 : chkA (5, 5, 0) = true := by decide +kernel
theorem c62 : chkA (5, 5, 2) = true := by decide +kernel
theorem c63 : chkA (5, 6, 4) = true := by decide +kernel
theorem c64 : chkA (5, 6, 6) = true := by decide +kernel
theorem c65 : chkA (6, 0, 2) = true := by decide +kernel
theorem c66 : chkA (6, 1, 6) = true := by decide +kernel
theorem c67 : chkA (6, 2, 0) = true := by decide +kernel
theorem c68 : chkA (6, 2, 3) = true := by decide +kernel
theorem c69 : chkA (6, 3, 2) = true := by decide +kernel
theorem c70 : chkA (6, 3, 3) = true := by decide +kernel
theorem c71 : chkA (6, 4, 5) = true := by decide +kernel
theorem c72 : chkA (6, 5, 4) = true := by decide +kernel
theorem c73 : chkA (6, 6, 1) = true := by decide +kernel

theorem chk_all : ∀ a ∈ W, chkA a = true := by
  intro a ha
  simp only [W, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73

theorem W_nodup : W.Nodup := by decide +kernel

theorem W_range : ∀ t ∈ W, t.1 < 7 ∧ t.2.1 < 7 ∧ t.2.2 < 7 := by decide +kernel

theorem W_length : W.length = 74 := rfl

theorem not_colP {a b c : ℕ × ℕ × ℕ} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : ¬ colP a b c := by
  have h := chk_all a ha
  unfold chkA at h
  rw [List.all_eq_true] at h
  have h2 := h b hb
  rw [List.all_eq_true] at h2
  rcases of_decide_eq_true (h2 c hc) with h3 | h3 | h3 | h3
  · exact absurd h3 hab
  · exact absurd h3 hbc
  · exact absurd h3 hac
  · exact h3

/-- The grid point attached to a triple. -/
noncomputable def pt (t : ℕ × ℕ × ℕ) : Space := gridPoint t.1 t.2.1 t.2.2

theorem pt_inj : Function.Injective pt := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  have h0 := congrArg (fun w : Space => w 0) h
  have h1 := congrArg (fun w : Space => w 1) h
  have h2 := congrArg (fun w : Space => w 2) h
  simp [pt, gridPoint] at h0 h1 h2
  subst h0 h1 h2
  rfl

/-- The witness as a finite set of points of `ℝ³`. -/
noncomputable def S : Finset Space := W.toFinset.image pt

theorem S_card : S.card = 74 := by
  unfold S
  rw [Finset.card_image_of_injective _ pt_inj, List.toFinset_card_of_nodup W_nodup]
  rfl

theorem S_sub : S ⊆ grid 7 := by
  unfold S grid
  apply Finset.image_subset_image
  intro t ht
  rw [List.mem_toFinset] at ht
  have h := W_range t ht
  simp only [Finset.mem_product, Finset.mem_range]
  exact h

theorem coord (x y z : ℕ) (r : ℝ) (v : Space) (x0 y0 z0 : ℕ)
    (h : gridPoint x y z = r • v +ᵥ gridPoint x0 y0 z0) :
    (x : ℝ) = r * v 0 + x0 ∧ (y : ℝ) = r * v 1 + y0 ∧ (z : ℝ) = r * v 2 + z0 := by
  have h0 := congrArg (fun w : Space => w 0) h
  have h1 := congrArg (fun w : Space => w 1) h
  have h2 := congrArg (fun w : Space => w 2) h
  simp [gridPoint] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem S_noThree : NoThreeCollinear S := by
  intro p hp q hq r hr hpq hqr hpr hcol
  unfold S at hp hq hr
  obtain ⟨⟨ax, ay, az⟩, ha, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨⟨bx, bY, bz⟩, hb, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨⟨cx, cy, cz⟩, hc, rfl⟩ := Finset.mem_image.1 hr
  rw [List.mem_toFinset] at ha hb hc
  have hab : ((ax, ay, az) : ℕ × ℕ × ℕ) ≠ (bx, bY, bz) := fun h => hpq (by rw [h])
  have hbc : ((bx, bY, bz) : ℕ × ℕ × ℕ) ≠ (cx, cy, cz) := fun h => hqr (by rw [h])
  have hac : ((ax, ay, az) : ℕ × ℕ × ℕ) ≠ (cx, cy, cz) := fun h => hpr (by rw [h])
  apply not_colP ha hb hc hab hbc hac
  have hmem : pt (ax, ay, az) ∈ ({pt (ax, ay, az), pt (bx, bY, bz), pt (cx, cy, cz)} : Set Space) := by
    simp
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hmem).1 hcol
  obtain ⟨r1, h1⟩ := hv (pt (bx, bY, bz)) (by simp)
  obtain ⟨r2, h2⟩ := hv (pt (cx, cy, cz)) (by simp)
  obtain ⟨b0, b1, b2⟩ := coord bx bY bz r1 v ax ay az h1
  obtain ⟨c0, c1, c2⟩ := coord cx cy cz r2 v ax ay az h2
  have e1 : (bx : ℝ) * cy + bY * ax + ay * cx = bY * cx + bx * ay + ax * cy := by
    linear_combination ((cy : ℝ) - ay) * b0 + r1 * v 0 * c1 - ((cx : ℝ) - ax) * b1 - r1 * v 1 * c0
  have e2 : (bY : ℝ) * cz + bz * ay + az * cy = bz * cy + bY * az + ay * cz := by
    linear_combination ((cz : ℝ) - az) * b1 + r1 * v 1 * c2 - ((cy : ℝ) - ay) * b2 - r1 * v 2 * c1
  have e3 : (bz : ℝ) * cx + bx * az + ax * cz = bx * cz + bz * ax + az * cx := by
    linear_combination ((cx : ℝ) - ax) * b2 + r1 * v 2 * c0 - ((cz : ℝ) - az) * b0 - r1 * v 0 * c2
  dsimp only [colP]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast e1
  · exact_mod_cast e2
  · exact_mod_cast e3

end OMA.P_no_three_in_line_in_three_dimensional_grid

open OMA.S_no_three_in_line_in_three_dimensional_grid in
theorem OMA.solution : type_of% @OMA.S_no_three_in_line_in_three_dimensional_grid.main := by
  show 74 ≤ sSup {k : ℕ | ∃ S : Finset Space, S ⊆ grid 7 ∧ NoThreeCollinear S ∧ S.card = k}
  have hbdd : BddAbove {k : ℕ | ∃ S : Finset Space, S ⊆ grid 7 ∧ NoThreeCollinear S ∧ S.card = k} := by
    refine ⟨(grid 7).card, fun k hk => ?_⟩
    obtain ⟨T, hT, -, rfl⟩ := hk
    exact Finset.card_le_card hT
  refine le_csSup hbdd ?_
  rw [Set.mem_setOf_eq]
  exact ⟨OMA.P_no_three_in_line_in_three_dimensional_grid.S, OMA.P_no_three_in_line_in_three_dimensional_grid.S_sub, OMA.P_no_three_in_line_in_three_dimensional_grid.S_noThree, OMA.P_no_three_in_line_in_three_dimensional_grid.S_card⟩
