import OMAReductions.R_oeis_a003327_R1_H1_R1_H2_R1_H1_R1

/-!
Take `m = (s+t)/2`, `k = (s-t)/2`, `u = (w+d)/2`, `v = (w-d)/2`. Both `s + t` and `s - t` are even
with `0 ≤ w + d < s + t`, and likewise for the differences, so these are natural numbers with
`u < m` and `v < k`.
-/

theorem OMA.solution : OMA.R_oeis_a003327_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro s t w d h1 h2 h3 h4 h5 h6
  refine ⟨((s + t) / 2).toNat, ((s - t) / 2).toNat, ((w + d) / 2).toNat, ((w - d) / 2).toNat,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
