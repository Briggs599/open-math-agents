import OMAStatements.S_mo_247875

open OMA.S_mo_247875

namespace OMA.D259M247875

theorem s_ne (m : ℕ) (hm : m ≠ 0) : s m ≠ 0 := by
  unfold s
  split_ifs with h
  · exact Nat.cast_ne_zero.2 (by omega)
  · exact one_ne_zero

theorem part2 (i j : ℕ) : structureCoeff (i+1) (j+1) * s (i+1+(j+1)) =
    s (i+1) * structureCoeff i (j+1) +
    (if (i+1)%2 = 0 then 1 else -1) * s (j+1) * structureCoeff (i+1) j := by
  unfold structureCoeff s
  split_ifs <;>
    first
    | (exfalso; omega)
    | (norm_num; done)
    | (rw [show (i + 1 + (j + 1)) / 2 = (i + 1) / 2 + (j + 1) / 2 by omega]; push_cast; ring)
    | ring

theorem part6 (p : ℕ) (t : ℚ) : derivation p t ↔ (p = 1 ∨ p = 2 ∨ t = 0) := by
  constructor
  · intro hd
    by_contra hcon
    push_neg at hcon
    obtain ⟨hp1, hp2, ht⟩ := hcon
    have key : ∀ i j : ℕ, i + j = p → i ≠ 0 → j ≠ 0 → structureCoeff i j = 1 → False := by
      intro i j hij hi hj hc
      have h := hd i j
      have hjp : j ≠ p := by omega
      have hip : i ≠ p := by omega
      rw [hc, if_pos hij, if_neg hi, if_neg hj] at h
      simp only [one_mul, zero_mul, add_zero] at h
      exact ht h
    rcases Nat.lt_or_ge p 3 with h3 | h3
    · have hp0 : p = 0 := by omega
      subst hp0
      have h := hd 0 0
      simp only [structureCoeff] at h
      norm_num at h
      exact ht h
    · rcases Nat.even_or_odd p with hev | hodd
      · obtain ⟨k, hk⟩ := hev
        apply key 2 (p - 2) (by omega) (by omega) (by omega)
        unfold structureCoeff
        rw [if_neg (by omega)]
      · obtain ⟨k, hk⟩ := hodd
        apply key 1 (p - 1) (by omega) (by omega) (by omega)
        unfold structureCoeff
        rw [if_neg (by omega)]
  · rintro (rfl | rfl | rfl)
    · intro i j
      unfold structureCoeff
      split_ifs <;> first | (exfalso; omega) | ring
    · intro i j
      unfold structureCoeff
      split_ifs <;> first | (exfalso; omega) | ring
    · intro i j
      simp

end OMA.D259M247875

open OMA.D259M247875 in
theorem OMA.solution : type_of% @OMA.S_mo_247875.main := by
  refine ⟨⟨⟨(0, 1), fun h => by simpa using congrArg Prod.snd h, rfl⟩, fun a ha => ⟨(0, 1),
    fun h => by simpa using congrArg Prod.snd h, ?_⟩⟩, part2, ?_, ?_, ?_, part6, ?_⟩
  · refine Prod.ext ?_ ?_
    · show a.1 * 0 = 0
      ring
    · show a.1 * 1 + a.2 * 0 = 0
      rw [ha]
      ring
  · intro n a b
    refine Prod.ext ?_ ?_
    · show (0 : ℚ) = a.1 * 0
      ring
    · show s n * (a.1 * b.1) = a.1 * (s n * b.1) + a.2 * 0
      ring
  · intro n a
    refine Prod.ext ?_ ?_
    · rfl
    · show s n * 0 = 0
      ring
  · intro n a
    constructor
    · intro h
      have ha : a.1 = 0 := by
        by_cases hn : n = 0
        · rw [if_pos hn] at h
          exact h
        · rw [if_neg hn] at h
          have h2 : s n * a.1 = 0 := congrArg Prod.snd h
          rcases mul_eq_zero.1 h2 with h3 | h3
          · exact absurd h3 (s_ne n hn)
          · exact h3
      refine ⟨((s (n + 1))⁻¹ * a.2, 0), Prod.ext ?_ ?_⟩
      · show (0 : ℚ) = a.1
        exact ha.symm
      · show s (n + 1) * ((s (n + 1))⁻¹ * a.2) = a.2
        rw [← mul_assoc, mul_inv_cancel₀ (s_ne (n + 1) (by omega)), one_mul]
    · rintro ⟨b, rfl⟩
      split_ifs with hn
      · rfl
      · refine Prod.ext ?_ ?_
        · rfl
        · show s n * 0 = 0
          ring
  · intro p t a
    show (if p = p then (diff (p + 1) a).1 * t else 0) = 0
    rw [if_pos rfl]
    show (0 : ℚ) * t = 0
    ring
