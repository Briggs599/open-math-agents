import OMAStatements.S_arxiv_1904_12523

namespace T1904
open OMA.S_arxiv_1904_12523

theorem natAbs_cast (n : ℤ) : ((n.natAbs : ℕ) : ℂ) = ((|n| : ℤ) : ℂ) := by
  rw [← Int.natCast_natAbs, Int.cast_natCast]

theorem pair (u : ℤ → ℂ) (k : ℤ) (hk : 0 < k) (n : ℤ) :
    term u k n + term u k (k - n) =
      if n ∈ Finset.Ioo 0 k then 2 * ((n : ℂ) * ((k - n : ℤ) : ℂ) * u n * u (k - n)) else 0 := by
  unfold term
  rw [sub_sub_cancel, natAbs_cast, natAbs_cast]
  split_ifs with h
  · rw [Finset.mem_Ioo] at h
    rw [abs_of_pos h.1, abs_of_pos (by linarith : (0 : ℤ) < k - n)]
    push_cast
    ring
  · rw [Finset.mem_Ioo] at h
    rcases le_or_gt n 0 with h1 | h1
    · rw [abs_of_nonpos h1, abs_of_nonneg (by linarith : (0 : ℤ) ≤ k - n)]
      push_cast
      ring
    · have h2 : k ≤ n := by
        by_contra h3
        exact h ⟨h1, by linarith⟩
      rw [abs_of_pos h1, abs_of_nonpos (by linarith : k - n ≤ 0)]
      push_cast
      ring

end T1904

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_12523.main := by
  intro u k hk hs
  have hs2 : Summable (fun n => OMA.S_arxiv_1904_12523.term u k (k - n)) :=
    (Equiv.subLeft k).summable_iff.2 hs
  have hrefl : ∑' n, OMA.S_arxiv_1904_12523.term u k (k - n) =
      ∑' n, OMA.S_arxiv_1904_12523.term u k n :=
    (Equiv.subLeft k).tsum_eq (OMA.S_arxiv_1904_12523.term u k)
  have hadd := hs.tsum_add hs2
  rw [hrefl] at hadd
  rw [tsum_congr (T1904.pair u k hk)] at hadd
  rw [tsum_eq_sum (s := Finset.Ioo 0 k) (fun n hn => if_neg hn)] at hadd
  rw [Finset.sum_congr rfl (fun n hn => if_pos hn), ← Finset.mul_sum] at hadd
  linear_combination (1 / 2 : ℂ) * hadd.symm
