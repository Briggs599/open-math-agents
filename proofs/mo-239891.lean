import OMAStatements.S_mo_239891

namespace OMA.S_mo_239891.Y1Sol
open OMA.S_mo_239891

theorem helper (n : ℕ) (hn : 2 ≤ n) :
  ∃ x : L n, (∀ i, (x.val i : ZMod n) = 1) ∧
    (∀ i j, ((x.val i - x.val j : ℤ) : ZMod n) = 0) ∧
    ¬ sameClass n x ⟨0, by simp⟩ ∧
    ¬ ∃ y : L n, sameClass n x y ∧ ∀ i j, y.val i - y.val j = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let xv : Fin (m+2) → ℤ := fun i => if i = 0 then 1 - ((m + 2 : ℕ) : ℤ) else 1
  have hsum : ∑ i, xv i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [xv, Fin.succ_ne_zero, if_false, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  have hx1 : xv 1 = 1 := by simp [xv]
  have hcast : ∀ i, (xv i : ZMod (m+2)) = 1 := by
    intro i
    by_cases h : i = 0
    · simp only [xv, h, if_true]
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self]; simp
    · simp [xv, h]
  have key : ∀ w : ℤ, 1 ≠ ((m + 2 : ℕ) : ℤ) * w := by
    intro w hw
    push_cast at hw
    rcases le_or_gt w 0 with h | h
    · nlinarith
    · nlinarith
  refine ⟨⟨xv, hsum⟩, hcast, ?_, ?_, ?_⟩
  · intro i j
    rw [Int.cast_sub, hcast i, hcast j, sub_self]
  · rintro ⟨z, hz⟩
    have h1 : xv 1 - 0 = ((m + 2 : ℕ) : ℤ) * z.val 1 := hz 1
    rw [hx1, sub_zero] at h1
    exact key _ h1
  · rintro ⟨y, ⟨z, hz⟩, hy⟩
    have hyc : ∀ i, y.val i = y.val 0 := fun i => by linarith [hy i 0]
    have hs := y.property
    have : ∑ i : Fin (m+2), y.val i = ((m + 2 : ℕ) : ℤ) * y.val 0 := by
      rw [Finset.sum_congr rfl (fun i _ => hyc i)]
      simp
    have hy0 : y.val 0 = 0 := by
      have h2 : ((m + 2 : ℕ) : ℤ) * y.val 0 = 0 := by rw [← this]; exact hs
      rcases mul_eq_zero.mp h2 with h | h
      · push_cast at h; omega
      · exact h
    have h1 : xv 1 - y.val 1 = ((m + 2 : ℕ) : ℤ) * z.val 1 := hz 1
    rw [hyc 1, hy0, hx1, sub_zero] at h1
    exact key _ h1

end OMA.S_mo_239891.Y1Sol

theorem OMA.solution : type_of% @OMA.S_mo_239891.main := by
  intro q _ hq
  exact OMA.S_mo_239891.Y1Sol.helper (q-1) (by omega)
