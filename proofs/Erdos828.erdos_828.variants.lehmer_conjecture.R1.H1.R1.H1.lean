import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R1.H1
  intro n _ _ h2
  subst h2
  first
    | exact Nat.prime_two.prime
    | exact Nat.prime_iff.mp Nat.prime_two
    | exact Nat.prime_two
