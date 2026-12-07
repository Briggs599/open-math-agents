import OMAStatements.S_mo_195763

open OMA.S_mo_195763

theorem OMA.solution : type_of% @OMA.S_mo_195763.main := by
  have hd : Differentiable ℂ (fun z : ℂ => Complex.exp (Real.pi * z)) := by fun_prop
  have hd' : Differentiable ℂ (fun z : ℂ => Complex.exp (-(Real.pi * z))) := by fun_prop
  constructor
  · have hg : Gauge (fun z => Complex.exp (Real.pi * z)) := by
      refine ⟨hd, fun z => Complex.exp_ne_zero _, fun z => ?_⟩
      show Complex.exp (Real.pi * (z + Complex.I)) = -Complex.exp (Real.pi * z)
      rw [mul_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    refine ⟨_, hg, ?_⟩
    refine ⟨{ toFun := fun f => ⟨fun z => Complex.exp (Real.pi * z) * f.val z, hd.mul f.2.1,
                fun z => by
                  show Complex.exp (Real.pi * (z + Complex.I)) * f.val (z + Complex.I)
                    = -1 * (Complex.exp (Real.pi * z) * f.val z)
                  rw [f.2.2 z, mul_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring⟩,
              invFun := fun f => ⟨fun z => Complex.exp (-(Real.pi * z)) * f.val z, hd'.mul f.2.1,
                fun z => by
                  show Complex.exp (-(Real.pi * (z + Complex.I))) * f.val (z + Complex.I)
                    = 1 * (Complex.exp (-(Real.pi * z)) * f.val z)
                  rw [f.2.2 z, show -(↑Real.pi * (z + Complex.I)) = -(↑Real.pi * z) + -(↑Real.pi * Complex.I) by ring,
                    Complex.exp_add, Complex.exp_neg (↑Real.pi * Complex.I), Complex.exp_pi_mul_I]
                  ring⟩,
              left_inv := fun f => Subtype.ext <| funext fun z => by
                show Complex.exp (-(Real.pi * z)) * (Complex.exp (Real.pi * z) * f.val z) = f.val z
                rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul],
              right_inv := fun f => Subtype.ext <| funext fun z => by
                show Complex.exp (Real.pi * z) * (Complex.exp (-(Real.pi * z)) * f.val z) = f.val z
                rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] },
      fun f z => rfl⟩
  · rintro ⟨g, ⟨hdg, hne, hper⟩, hder⟩
    have h1 := is_const_of_deriv_eq_zero hdg hder (0 + Complex.I) 0
    have h2 := hper 0
    have h3 : 2 * g 0 = 0 := by linear_combination h2 - h1
    exact hne 0 ((mul_eq_zero.mp h3).resolve_left two_ne_zero)
