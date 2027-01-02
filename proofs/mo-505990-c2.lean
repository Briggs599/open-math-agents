import OMAStatements.S_mo_505990_c2
import Mathlib

/-! On the family `f g₀` the Lee form is `thetaX f = f' / f`, so `f * thetaX f = f'` and the codifferential
of the Lee form is `-f'' / f ^ 2`. The two terms in `f' ^ 2` on the right cancel, and both sides are
`-2 f'' / f ^ 2`. Only `f ≠ 0` is used. -/

theorem OMA.solution : type_of% @OMA.S_mo_505990_c2.main := by
  intro f _ _ hpos x
  have hne : f x ≠ 0 := (hpos x).ne'
  have hlee : (fun t => f t * OMA.S_mo_505990_c2.thetaX f t) = deriv f := by
    funext t
    have ht : f t ≠ 0 := (hpos t).ne'
    show f t * (deriv f t / f t) = deriv f t
    field_simp
  have hco : OMA.S_mo_505990_c2.codiffLee f x = -deriv (deriv f) x / (f x) ^ 2 := by
    unfold OMA.S_mo_505990_c2.codiffLee
    rw [hlee]
  have hdd : OMA.S_mo_505990_c2.ddCtop f x = deriv (deriv f) x := rfl
  have hth : OMA.S_mo_505990_c2.thetaX f x = deriv f x / f x := rfl
  rw [hco, hdd, hth]
  generalize deriv (deriv f) x = b
  generalize deriv f x = a
  generalize f x = c at hne ⊢
  have e1 : b * (2 * c ^ 2) / c ^ 4 = 2 * b / c ^ 2 := by
    rw [div_eq_div_iff (pow_ne_zero 4 hne) (pow_ne_zero 2 hne)]
    ring
  have e2 : 2 * (a / c) ^ 2 / c = 2 * a ^ 2 / c ^ 3 := by ring
  rw [e1, e2]
  ring
