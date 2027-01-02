import OMAReductions.R_oeis_a140601_R1_H2_R1_H2_R1_H2_R1

/-!
With `k = b - a`: `b.descFactorial k = k! * C(b,k)`, `y.descFactorial k = k! * C(y,k)`,
`(a+b)! = C(a+b,a) * a! * b!`, `y! = C(y,b) * b! * (y-b)!` and `b! = C(b,k) * k! * a!`
(as `b - k = a`). So both sides of the first divisibility are the two sides of the second one
times `M = k! * (y-b)! * a! * b! ≠ 0`, which cancels.
-/

theorem OMA.solution : OMA.R_oeis_a140601_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a140601_R1_H2_R1_H2_R1_H2_R1.H1
  intro a b y hab hby
  have hk : b - (b - a) = a := by omega
  have e1 : b.descFactorial (b - a) = (b - a).factorial * b.choose (b - a) :=
    Nat.descFactorial_eq_factorial_mul_choose b (b - a)
  have e2 : y.descFactorial (b - a) = (b - a).factorial * y.choose (b - a) :=
    Nat.descFactorial_eq_factorial_mul_choose y (b - a)
  have e3 : (a + b).factorial = (a + b).choose a * a.factorial * b.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h
    exact h.symm
  have e4 : y.factorial = y.choose b * b.factorial * (y - b).factorial :=
    (Nat.choose_mul_factorial_mul_factorial hby).symm
  have e5 : b.factorial = b.choose (b - a) * (b - a).factorial * a.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le b a)
    rw [hk] at h
    exact h.symm
  have hM0 : (b - a).factorial * (y - b).factorial * a.factorial * b.factorial ≠ 0 := by
    positivity
  have L : (b.descFactorial (b - a) + y.descFactorial (b - a)) * (y - b).factorial *
        (a + b).factorial =
      ((b.choose (b - a) + y.choose (b - a)) * (a + b).choose a) *
        ((b - a).factorial * (y - b).factorial * a.factorial * b.factorial) := by
    rw [e1, e2, e3]
    ring
  have R : y.factorial * b.factorial =
      (y.choose b * b.choose (b - a)) *
        ((b - a).factorial * (y - b).factorial * a.factorial * b.factorial) := by
    calc y.factorial * b.factorial
        = y.choose b * b.factorial * (y - b).factorial * b.factorial := by rw [← e4]
      _ = y.choose b * (b.choose (b - a) * (b - a).factorial * a.factorial) *
            (y - b).factorial * b.factorial := by rw [← e5]
      _ = (y.choose b * b.choose (b - a)) *
            ((b - a).factorial * (y - b).factorial * a.factorial * b.factorial) := by ring
  rw [L, R]
  exact mul_dvd_mul_iff_right hM0
