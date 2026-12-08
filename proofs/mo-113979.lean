import OMAStatements.S_mo_113979
import Mathlib

namespace OMA.mo_113979_proof

open Matrix

lemma detne {n : ℕ} (A : GL (Fin n) ℂ) : (A : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero

noncomputable def Mu (a : ℝ) : GL (Fin 2) ℂ :=
  ⟨!![1, (a : ℂ); 0, 1], !![1, ((-a : ℝ) : ℂ); 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma Mu_val (a : ℝ) : ((Mu a : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, (a : ℂ); 0, 1] :=
  rfl

lemma Mu_zero : Mu 0 = 1 := by
  apply Units.ext
  rw [Mu_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma Mu_add (a b : ℝ) : Mu (a + b) = Mu a * Mu b := by
  apply Units.ext
  rw [Units.val_mul, Mu_val, Mu_val, Mu_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma key (φ : ℝ → ℝ) (F : ℂ → ℂ) (hF : ∀ t, F t = ((φ ‖t‖ : ℝ) : ℂ)) (a : ℝ)
    (hd : HasDerivAt (fun x : ℝ => φ |x|) a 1) (ha : a ≠ 0) : ¬ DifferentiableAt ℂ F 1 := by
  intro hdiff
  have hc : HasDerivAt F (deriv F 1) 1 := hdiff.hasDerivAt
  set c := deriv F 1 with hcdef
  -- real direction
  have hc' : HasDerivAt F c ((1 : ℝ) : ℂ) := by simpa using hc
  have h2 : HasDerivAt (fun y : ℝ => (F (y : ℂ)).re) c.re 1 := hc'.real_of_complex
  have hfun : (fun y : ℝ => (F (y : ℂ)).re) = fun x : ℝ => φ |x| := by
    funext y
    rw [hF]
    simp
  rw [hfun] at h2
  have hre : c.re = a := h2.unique hd
  -- imaginary direction
  have hp : HasDerivAt (fun w : ℂ => (1 : ℂ) + w * Complex.I) Complex.I 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).mul_const Complex.I).const_add (1 : ℂ)
    simpa using this
  have hc0 : HasDerivAt F c ((fun w : ℂ => (1 : ℂ) + w * Complex.I) 0) := by simpa using hc
  have h3 : HasDerivAt (fun w : ℂ => -Complex.I * F ((1 : ℂ) + w * Complex.I))
      (-Complex.I * (c * Complex.I)) ((0 : ℝ) : ℂ) := by
    have := (hc0.comp (0 : ℂ) hp).const_mul (-Complex.I)
    simpa using this
  have h4 : HasDerivAt (fun x : ℝ => (-Complex.I * F ((1 : ℂ) + (x : ℂ) * Complex.I)).re)
      (-Complex.I * (c * Complex.I)).re 0 := h3.real_of_complex
  have hfun2 : (fun x : ℝ => (-Complex.I * F ((1 : ℂ) + (x : ℂ) * Complex.I)).re) =
      fun _ => (0 : ℝ) := by
    funext x
    rw [hF]
    simp
  rw [hfun2] at h4
  have him := h4.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simp [Complex.mul_re, Complex.mul_im] at him
  exact ha (hre.symm.trans him)

end OMA.mo_113979_proof

open OMA.mo_113979_proof in
theorem OMA.solution : type_of% @OMA.S_mo_113979.main := by
  intro n hn
  refine ⟨⟨{ toFun := fun A => Units.mk0 ((‖(A : Matrix (Fin n) (Fin n) ℂ).det‖ : ℝ) : ℂ)
                (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (detne A)))
             map_one' := by apply Units.ext; simp
             map_mul' := by intro A B; apply Units.ext; simp [Matrix.det_mul] }, fun A => rfl⟩,
    ⟨{ toFun := fun A => Mu (Real.log ‖(A : Matrix (Fin n) (Fin n) ℂ).det‖)
       map_one' := by simp [Mu_zero]
       map_mul' := by
         intro A B
         rw [← Mu_add]
         congr 1
         rw [Units.val_mul, Matrix.det_mul, norm_mul,
           Real.log_mul (norm_ne_zero_iff.2 (detne A)) (norm_ne_zero_iff.2 (detne B))] },
      fun A => rfl⟩, ?_, ?_⟩
  · refine key (fun r => r ^ n) _ ?_ ((n : ℝ) * 1 ^ (n - 1)) ?_ ?_
    · intro t
      simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow]
    · have h := hasDerivAt_pow n (1 : ℝ)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds (one_pos : (0 : ℝ) < 1)] with x hx
      simp [abs_of_pos hx]
    · simp
      omega
  · refine key (fun r => Real.log (r ^ n)) _ ?_ ((n : ℝ) * (1 : ℝ)⁻¹) ?_ ?_
    · intro t
      simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow]
    · have h := (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul (n : ℝ)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds (one_pos : (0 : ℝ) < 1)] with x hx
      simp only [abs_of_pos hx, Real.log_pow]
    · simp
      omega
