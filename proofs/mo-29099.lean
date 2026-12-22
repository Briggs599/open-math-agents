import OMAStatements.S_mo_29099
import Mathlib

namespace OMA.D264_29099

open OMA.S_mo_29099 Real MeasureTheory Set

theorem part1 : ¬ ∃ f g : ℝ × ℝ → ℝ, Coefficient f ∧ Coefficient g ∧ HasCurvature f g (-(2 * π)) := by
  rintro ⟨f, g, ⟨hf, hf1, hf2⟩, ⟨hg, hg1, hg2⟩, hc⟩
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hcf : (fun x : ℝ × ℝ => fderiv ℝ f x (1, 0) + fderiv ℝ g x (0, 1)) = fun _ => -(2 * π) :=
    funext hc
  have hint : IntegrableOn (fun x : ℝ × ℝ => fderiv ℝ f x (1, 0) + fderiv ℝ g x (0, 1))
      (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) 1) := by
    rw [hcf]
    exact continuousOn_const.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have key := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g) 0 0 1 1
    hfd.continuous.continuousOn hgd.continuous.continuousOn
    (fun x _ => (hfd x).hasFDerivAt) (fun x _ => (hgd x).hasFDerivAt) hint
  have hL : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      fderiv ℝ f (x, y) (1, 0) + fderiv ℝ g (x, y) (0, 1)) = -(2 * π) := by
    have hc' : ∀ p : ℝ × ℝ, fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) = -(2 * π) := hc
    simp only [hc']
    simp
  have hg01 : ∀ x, g (x, 1) = g (x, 0) := fun x => by
    have := hg2 x 0
    rw [zero_add] at this
    exact this
  have hf01 : ∀ y, f (1, y) = f (0, y) := fun y => by
    have := hf1 0 y
    rw [zero_add] at this
    exact this
  rw [hL] at key
  simp only [hg01, hf01, sub_self, zero_add] at key
  linarith [Real.pi_pos]

theorem part2 : ∃ f g : ℝ × ℝ → ℝ, Coefficient f ∧ Coefficient g ∧ HasCurvature f g 0 ∧
      holonomy f g = Complex.exp (-(2 * (π : ℂ)) * Complex.I) := by
  have hco : Coefficient (fun _ : ℝ × ℝ => (0 : ℝ)) :=
    And.intro contDiff_const (And.intro (fun _ _ => rfl) (fun _ _ => rfl))
  refine ⟨fun _ => 0, fun _ => 0, hco, hco, ?_, ?_⟩
  · intro p
    simp
  · have h1 : Complex.exp (-(2 * (π : ℂ)) * Complex.I) = 1 := by
      rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    rw [h1]
    unfold holonomy
    simp

end OMA.D264_29099

open OMA.S_mo_29099 OMA.D264_29099 in
theorem OMA.solution : type_of% @OMA.S_mo_29099.main := ⟨part1, part2⟩
