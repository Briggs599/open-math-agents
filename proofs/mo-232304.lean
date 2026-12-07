import OMAStatements.S_mo_232304

namespace OMA.S_mo_232304.Y1Sol
open OMA.S_mo_232304

theorem main' : ∀ (n : ℕ), 2 ≤ n → ∀ (a c : ℝ), 0 < c → c < a →
  sSup (diskLevels n a) ≤ sSup (surfaceLevels n a c) ∧
  sSup (surfaceLevels n a c) ≤ sSup (diskLevels n a) + 4*c^2 := by
  intro n hn a c hc hca
  have ha : 0 < a := lt_trans hc hca
  have ha2 : 0 < a^2 := by positivity
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  -- planar bound
  have hpl : ∀ p q : ℝ × ℝ, p.1^2 + p.2^2 ≤ a^2 → q.1^2 + q.2^2 ≤ a^2 → planar p q ≤ 4*a^2 := by
    intro p q hp hq
    unfold planar
    nlinarith [sq_nonneg (p.1 + q.1), sq_nonneg (p.2 + q.2)]
  -- z bound on surface
  have hz : ∀ (x y z : ℝ), x + y + a^2*(z/c)^2 = a^2 → 0 ≤ x + y → z^2 ≤ c^2 := by
    intro x y z h hxy
    have h1 : a^2 * (z/c)^2 ≤ a^2 * 1 := by linarith
    have h2 : (z/c)^2 ≤ 1 := le_of_mul_le_mul_left h1 ha2
    rw [div_pow, div_le_one (by positivity)] at h2
    exact h2
  have hDbdd : BddAbove (diskLevels n a) := by
    refine ⟨4*a^2, ?_⟩
    rintro d ⟨p, hp, hd⟩
    exact le_trans (hd i0 i1 h01) (hpl _ _ (hp i0) (hp i1))
  have hDne : (diskLevels n a).Nonempty := by
    refine ⟨0, fun _ => (0,0), ?_, ?_⟩
    · intro i
      show (0:ℝ)^2 + (0:ℝ)^2 ≤ a^2
      nlinarith [sq_nonneg a]
    · intro i j _; simp [planar]
  have hSbdd : BddAbove (surfaceLevels n a c) := by
    refine ⟨4*a^2 + 4*c^2, ?_⟩
    rintro d ⟨p, z, hp, hd⟩
    have hp0 := hp i0
    have hp1 := hp i1
    have hq0 : (p i0).1^2 + (p i0).2^2 ≤ a^2 := by nlinarith [sq_nonneg (z i0 / c)]
    have hq1 : (p i1).1^2 + (p i1).2^2 ≤ a^2 := by nlinarith [sq_nonneg (z i1 / c)]
    have hz0 := hz _ _ _ hp0 (by positivity)
    have hz1 := hz _ _ _ hp1 (by positivity)
    have := hd i0 i1 h01
    have := hpl _ _ hq0 hq1
    nlinarith [sq_nonneg (z i0 + z i1)]
  have hSne : (surfaceLevels n a c).Nonempty := by
    refine ⟨0, fun _ => (0,0), fun _ => c, ?_, ?_⟩
    · intro i
      show (0:ℝ)^2 + (0:ℝ)^2 + a^2 * (c/c)^2 = a^2
      rw [div_self hc.ne']; ring
    · intro i j _; simp [planar]
  constructor
  · apply csSup_le_csSup hSbdd hDne
    rintro d ⟨p, hp, hd⟩
    refine ⟨p, fun i => c * Real.sqrt (1 - ((p i).1^2 + (p i).2^2)/a^2), ?_, ?_⟩
    · intro i
      have hr : ((p i).1^2 + (p i).2^2)/a^2 ≤ 1 := by
        rw [div_le_one ha2]; exact hp i
      have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1 - ((p i).1^2 + (p i).2^2)/a^2 by linarith)
      have : (c * Real.sqrt (1 - ((p i).1^2 + (p i).2^2)/a^2) / c) =
          Real.sqrt (1 - ((p i).1^2 + (p i).2^2)/a^2) := by
        first
        | rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ hc.ne']
        | field_simp
      have h3 : a^2 * (((p i).1^2 + (p i).2^2)/a^2) = (p i).1^2 + (p i).2^2 := by
        first
        | rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self ha2.ne', mul_one]
        | field_simp
      rw [this, hs, mul_sub, mul_one, h3]
      ring
    · intro i j hij
      have := hd i j hij
      nlinarith [sq_nonneg (c * Real.sqrt (1 - ((p i).1^2 + (p i).2^2)/a^2) -
        c * Real.sqrt (1 - ((p j).1^2 + (p j).2^2)/a^2))]
  · apply csSup_le hSne
    rintro d ⟨p, z, hp, hd⟩
    have hmem : d - 4*c^2 ∈ diskLevels n a := by
      refine ⟨p, ?_, ?_⟩
      · intro i
        have := hp i
        nlinarith [sq_nonneg (z i / c)]
      · intro i j hij
        have hq0 : (p i).1^2 + (p i).2^2 ≤ a^2 := by nlinarith [hp i, sq_nonneg (z i / c)]
        have hq1 : (p j).1^2 + (p j).2^2 ≤ a^2 := by nlinarith [hp j, sq_nonneg (z j / c)]
        have hz0 := hz _ _ _ (hp i) (by positivity)
        have hz1 := hz _ _ _ (hp j) (by positivity)
        have := hd i j hij
        nlinarith [sq_nonneg (z i + z j)]
    have := le_csSup hDbdd hmem
    linarith

end OMA.S_mo_232304.Y1Sol

theorem OMA.solution : type_of% @OMA.S_mo_232304.main := OMA.S_mo_232304.Y1Sol.main'
