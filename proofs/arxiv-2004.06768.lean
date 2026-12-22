import OMAStatements.S_arxiv_2004_06768

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_06768.main := by
  intro d _hd
  have h1 : ∀ p ∈ d.divisorsAntidiagonal, 48 * ((p.1 : ℤ) ^ 4 - 1) * (p.2 : ℤ) =
      48 * ((d : ℤ) * (p.1 : ℤ) ^ 3) - 48 * (p.2 : ℤ) := by
    intro p hp
    have hpd := (Nat.mem_divisorsAntidiagonal.1 hp).1
    have hpd' : (d : ℤ) = (p.1 : ℤ) * (p.2 : ℤ) := by exact_mod_cast hpd.symm
    rw [hpd']
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum]
  have s3 : ∑ p ∈ d.divisorsAntidiagonal, (p.1 : ℤ) ^ 3 = (ArithmeticFunction.sigma 3 d : ℤ) := by
    rw [ArithmeticFunction.sigma_apply]
    push_cast
    exact Nat.sum_divisorsAntidiagonal (fun i _ => (i : ℤ) ^ 3)
  have s1 : ∑ p ∈ d.divisorsAntidiagonal, (p.2 : ℤ) = (ArithmeticFunction.sigma 1 d : ℤ) := by
    rw [ArithmeticFunction.sigma_apply]
    push_cast
    simp only [pow_one]
    exact Nat.sum_divisorsAntidiagonal' (fun _ j => (j : ℤ))
  rw [s3, s1]
  ring
