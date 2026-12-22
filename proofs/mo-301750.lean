import OMAStatements.S_mo_301750

namespace P301750

open OMA.S_mo_301750 Complex

theorem key {n : ℕ} (c c' : ℂ → ℂ) (hc : ∀ x, c' (x * I) = c x) (q v : Fin n → ℂ → ℂ) (t : ℂ) :
    solvesAt sin c q v t ↔ solvesAt sinh c' (fun i z => q i z * I) (fun i z => v i z * I) t := by
  have hs : ∀ i j, sinh (q i t * I - q j t * I) = sin (q i t - q j t) * I := by
    intro i j; rw [← sub_mul, sinh_mul_I]
  have hacc : ∀ i, acceleration sinh c' (fun j => q j t * I) (fun j => v j t * I) i =
      acceleration sin c (fun j => q j t) (fun j => v j t) i * I := by
    intro i
    unfold acceleration
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_mul, sinh_mul_I, hc]
    simp only [div_eq_mul_inv, mul_inv, inv_I]
    linear_combination
      (-(v i t) * v j t * 2 * c (q i t - q j t) * (sin (q i t - q j t))⁻¹ * I) * I_sq
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩
    · show sinh (q i t * I - q j t * I) ≠ 0
      rw [hs]
      exact mul_ne_zero (h1 i j hij) I_ne_zero
    · exact (h2 i).1.mul_const I
    · have := (h2 i).2.mul_const I
      rw [← hacc i] at this
      exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩
    · have := h1 i j hij
      change sinh (q i t * I - q j t * I) ≠ 0 at this
      rw [hs] at this
      exact left_ne_zero_of_mul this
    · have := (h2 i).1.mul_const (-I)
      simp only [mul_assoc, mul_neg, I_mul_I, neg_neg, mul_one] at this
      exact this
    · have h' : HasDerivAt (fun z => v i z * I)
          (acceleration sin c (fun j => q j t) (fun j => v j t) i * I) t := by
        rw [← hacc i]
        exact (h2 i).2
      have := h'.mul_const (-I)
      simp only [mul_assoc, mul_neg, I_mul_I, neg_neg, mul_one] at this
      exact this

theorem main' : type_of% @OMA.S_mo_301750.main := by
  intro n q v t cotangent
  cases cotangent
  · exact key (fun _ => 1) (fun _ => 1) (fun _ => rfl) q v t
  · exact key cos cosh (fun x => cosh_mul_I x) q v t

end P301750

theorem OMA.solution : type_of% @OMA.S_mo_301750.main := P301750.main'
