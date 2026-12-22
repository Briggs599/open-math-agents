import OMAStatements.S_mo_317060

/-! Own proof of mo-317060 (lane D109). Ring axioms, trace forms and discriminants of the
quadratic and Delone-Faddeev cubic rings are polynomial identities (`grind`); the common
index divisor statements evaluate the index form at `(1,0), (0,1), (1,1), (1,-1)` and use that
`xy(x-y)` is even; the concrete fields are finite checks (squarefreeness via `|m| ≤ 22`). -/

namespace OMA.S_mo_317060.Proof

theorem one_le_sq (y : Int) (hy : y ≠ 0) : 1 ≤ y * y := by
  rcases Int.lt_or_lt_of_ne hy with h | h
  · have := Int.mul_pos_of_neg_of_neg h h; omega
  · have := Int.mul_pos h h; omega

theorem sumFin_one : ∀ (N : Nat) (ι : Fin N → Int), (∀ k, ι k = 1) → sumFin ι = (N : Int)
  | 0, _, _ => rfl
  | N + 1, ι, h => by
    show sumFin (fun i : Fin N => ι i.castSucc) + ι ⟨N, Nat.lt_succ_self N⟩ = ((N + 1 : Nat) : Int)
    rw [sumFin_one N _ (fun k => h _), h]
    omega

theorem sumFin_bound : ∀ (N : Nat) (ι : Fin N → Int) (hasCid2 : Fin N → Bool),
    (∀ k, 1 ≤ ι k) → (∀ k, hasCid2 k = true → 4 ≤ ι k) →
    (N : Int) + 3 * sumFin (fun k => if hasCid2 k = true then 1 else 0) ≤ sumFin ι
  | 0, _, _, _, _ => by simp [sumFin]
  | N + 1, ι, hc, h1, h4 => by
    have ih := sumFin_bound N (fun i => ι i.castSucc) (fun i => hc i.castSucc)
      (fun k => h1 _) (fun k hk => h4 _ hk)
    show ((N + 1 : Nat) : Int) +
        3 * (sumFin (fun i : Fin N => if hc i.castSucc = true then (1 : Int) else 0) +
          (if hc ⟨N, Nat.lt_succ_self N⟩ = true then 1 else 0)) ≤
      sumFin (fun i : Fin N => ι i.castSucc) + ι ⟨N, Nat.lt_succ_self N⟩
    have hl := h1 ⟨N, Nat.lt_succ_self N⟩
    by_cases hb : hc ⟨N, Nat.lt_succ_self N⟩ = true
    · have := h4 _ hb
      rw [if_pos hb]; omega
    · rw [if_neg hb]; omega

theorem even_xy (x y : Int) : 2 ∣ x * y * (x - y) := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx
  · refine ⟨x / 2 * y * (x - y), ?_⟩
    have e : x = 2 * (x / 2) := by omega
    rw [e]; grind
  · rcases hy with hy | hy
    · refine ⟨x * (y / 2) * (x - y), ?_⟩
      have e : y = 2 * (y / 2) := by omega
      rw [e]; grind
    · refine ⟨x * y * ((x - y) / 2), ?_⟩
      have e : x - y = 2 * ((x - y) / 2) := by omega
      rw [e]; grind

theorem idx_even (a b c d : Int) (ha : 2 ∣ a) (hd : 2 ∣ d) (hbc : 2 ∣ (b + c)) (x y : Int) :
    2 ∣ cubicIndex a b c d x y := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨d', rfl⟩ := hd
  obtain ⟨k, hk⟩ := hbc
  obtain ⟨w, hw⟩ := even_xy x y
  have hc : c = 2 * k - b := by omega
  subst hc
  refine ⟨a' * x * x * x + d' * y * y * y + k * x * y * y + b * w, ?_⟩
  simp only [cubicIndex]
  have e : b * x * x * y + (2 * k - b) * x * y * y = 2 * (k * x * y * y) + b * (x * y * (x - y)) := by
    grind
  rw [hw] at e
  grind

theorem idx_sq (a b c d : Int) (ha : 2 ∣ a) (hd : 2 ∣ d) (hbc : 2 ∣ (b + c)) (x y : Int)
    (h0 : cubicIndex a b c d x y ≠ 0) :
    4 ≤ cubicIndex a b c d x y * cubicIndex a b c d x y := by
  obtain ⟨m, hm⟩ := idx_even a b c d ha hd hbc x y
  rw [hm]
  have hm0 : m ≠ 0 := by intro h; apply h0; rw [hm, h]; rfl
  have := one_le_sq m hm0
  have e : 2 * m * (2 * m) = 4 * (m * m) := by grind
  rw [e]; omega

theorem i10 (a b c d : Int) : cubicIndex a b c d 1 0 = a := by simp only [cubicIndex]; omega
theorem i01 (a b c d : Int) : cubicIndex a b c d 0 1 = d := by simp only [cubicIndex]; omega
theorem i11 (a b c d : Int) : cubicIndex a b c d 1 1 = a + b + c + d := by
  simp only [cubicIndex]; omega
theorem i1m (a b c d : Int) : cubicIndex a b c d 1 (-1) = a - b + c - d := by
  simp only [cubicIndex]; grind

theorem part3 (a b c d : Int) :
    ((∀ x y : Int, 2 ∣ cubicIndex a b c d x y) ↔ (2 ∣ a ∧ 2 ∣ d ∧ 2 ∣ (b + c))) ∧
      (2 ∣ a → 2 ∣ d → 2 ∣ (b + c) →
        ∀ x y : Int, cubicIndex a b c d x y ≠ 0 →
          4 ≤ cubicIndex a b c d x y * cubicIndex a b c d x y) ∧
      (∀ p : Int, (∀ z : Int, p ∣ 2 * z → p ∣ z) →
        (∀ x y : Int, p ∣ cubicIndex a b c d x y) →
        p ∣ a ∧ p ∣ b ∧ p ∣ c ∧ p ∣ d) := by
  refine ⟨⟨fun h => ?_, fun ⟨ha, hd, hbc⟩ x y => idx_even a b c d ha hd hbc x y⟩,
    fun ha hd hbc x y h0 => idx_sq a b c d ha hd hbc x y h0, fun p hp h => ?_⟩
  · have h1 := h 1 0
    have h2 := h 0 1
    have h3 := h 1 1
    rw [i10] at h1
    rw [i01] at h2
    rw [i11] at h3
    refine ⟨h1, h2, ?_⟩
    have e : b + c = (a + b + c + d) - a - d := by omega
    rw [e]
    exact Int.dvd_sub (Int.dvd_sub h3 h1) h2
  · have ha := h 1 0
    have hd := h 0 1
    have h3 := h 1 1
    have h4 := h 1 (-1)
    rw [i10] at ha
    rw [i01] at hd
    rw [i11] at h3
    rw [i1m] at h4
    have hbc : p ∣ b + c := by
      have e : b + c = (a + b + c + d) - a - d := by omega
      rw [e]; exact Int.dvd_sub (Int.dvd_sub h3 ha) hd
    have hcb : p ∣ c - b := by
      have e : c - b = (a - b + c - d) - a + d := by omega
      rw [e]; exact Int.dvd_add (Int.dvd_sub h4 ha) hd
    have hc : p ∣ c := by
      apply hp
      have e : 2 * c = (b + c) + (c - b) := by omega
      rw [e]; exact Int.dvd_add hbc hcb
    have hb : p ∣ b := by
      have e : b = (b + c) - c := by omega
      rw [e]; exact Int.dvd_sub hbc hc
    exact ⟨ha, hb, hc, hd⟩

theorem sqfree (X : Int) (n : Nat) (hX : X.natAbs = n)
    (hdec : ∀ k : Nat, k ≤ 22 → n % (k * k) = 0 → k = 1) (hn : n < 529) (hn0 : 0 < n) :
    ∀ m : Int, m * m ∣ X → m = 1 ∨ m = -1 := by
  intro m hm
  have h1 : (m.natAbs * m.natAbs) ∣ n := by
    rw [← hX, ← Int.natAbs_mul]
    exact Int.natAbs_dvd_natAbs.mpr hm
  have h2 : m.natAbs * m.natAbs ≤ n := Nat.le_of_dvd hn0 h1
  have hk : m.natAbs ≤ 22 := by
    apply Classical.byContradiction
    intro h
    have h3 : 23 * 23 ≤ m.natAbs * m.natAbs := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h4 := hdec _ hk (Nat.mod_eq_zero_of_dvd h1)
  omega

end OMA.S_mo_317060.Proof

open OMA.S_mo_317060 OMA.S_mo_317060.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_317060.main := by
  refine ⟨fun t n => ⟨?_, fun u y => ?_, one_le_sq, ?_⟩, sumFin_one, fun a b c d => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    part3, ⟨⟨by decide, sqfree _ 23 (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩,
      ⟨by decide, sqfree _ 503 (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩,
      sumFin_bound⟩⟩
  · simp only [quadDisc, det2, quadTr, quadMul] <;> grind
  · simp only [quadElemDisc, quadDisc, det2, quadTr, quadMul] <;> grind
  · simp only [quadElemDisc, quadDisc, det2, quadTr, quadMul] <;> grind
  · rintro ⟨x0, x1, x2⟩ ⟨y0, y1, y2⟩
    simp only [cubicMul, CubicElem.mk.injEq]
    refine ⟨by grind, by grind, by grind⟩
  · rintro ⟨x0, x1, x2⟩ ⟨y0, y1, y2⟩ ⟨z0, z1, z2⟩
    simp only [cubicMul, CubicElem.mk.injEq]
    refine ⟨by grind, by grind, by grind⟩
  · rintro ⟨x0, x1, x2⟩
    simp only [cubicMul, CubicElem.mk.injEq]
    refine ⟨by grind, by grind, by grind⟩
  · rintro ⟨x0, x1, x2⟩ ⟨y0, y1, y2⟩ ⟨z0, z1, z2⟩
    simp only [cubicMul, cubicAdd, CubicElem.mk.injEq]
    refine ⟨by grind, by grind, by grind⟩
  · simp only [cubicDisc, det3, cubicTr, cubicMul]; grind
  · intro u x y
    simp only [cubicElemDisc, cubicDisc, det3, cubicTr, cubicMul, cubicIndex]
    grind
  · exact fun x y h => one_le_sq _ h
  · exact ⟨1, 0, by decide, by decide⟩
  · exact fun x y h => idx_sq 2 1 (-1) 2 ⟨1, rfl⟩ ⟨1, rfl⟩ ⟨0, by decide⟩ x y h
  · exact ⟨1, 0, by decide, by decide⟩
