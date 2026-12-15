import OMAStatements.S_mo_497924
import Mathlib

namespace OMA.mo497924_proof

open OMA.S_mo_497924

theorem evalRel_zero {R : Type} [CommRing R] {e d : ℕ} (i : Fin e) :
    evalRel (0 : Fin e ⊕ Fin d → R) i = 0 := by
  simp [evalRel]

theorem evalRel_add {R : Type} [CommRing R] {e d : ℕ} (w w' : Fin e ⊕ Fin d → R) (i : Fin e) :
    evalRel (w + w') i = evalRel w i + evalRel w' i := by
  simp only [evalRel, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  ring

theorem evalRel_smul {R : Type} [CommRing R] {e d : ℕ} (r : R) (w : Fin e ⊕ Fin d → R)
    (i : Fin e) : evalRel (r • w) i = MvPolynomial.C r * evalRel w i := by
  simp only [evalRel, Pi.smul_apply, smul_eq_mul, map_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem evalRel_alg {R : Type} [CommRing R] {e d : ℕ} {B : Type} [CommRing B] [Algebra R B]
    (φ : MvPolynomial (Fin e × Fin d) R →ₐ[R] B) (w : Fin e ⊕ Fin d → R) (i : Fin e) :
    φ (evalRel w i) = algebraMap R B (w (Sum.inl i)) +
      ∑ j : Fin d, φ (MvPolynomial.X (i, j)) * algebraMap R B (w (Sum.inr j)) := by
  simp only [evalRel, map_add, map_sum, map_mul, MvPolynomial.algHom_C]

end OMA.mo497924_proof

theorem OMA.solution : type_of% @OMA.S_mo_497924.main := by
  intro R _ e d K hK
  obtain ⟨S, hSfin, hS⟩ := Submodule.fg_def.1 hK
  let G : Set (MvPolynomial (Fin e × Fin d) R) :=
    (fun q : (Fin e ⊕ Fin d → R) × Fin e => OMA.S_mo_497924.evalRel q.1 q.2) ''
      (S ×ˢ Set.univ)
  have hGfin : G.Finite := (hSfin.prod Set.finite_univ).image _
  have hEq : OMA.S_mo_497924.grassIdeal R e d K = Ideal.span G := by
    unfold OMA.S_mo_497924.grassIdeal
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro p ⟨w, hw, i, rfl⟩
      rw [← hS] at hw
      have key : ∀ w ∈ Submodule.span R S, ∀ i : Fin e,
          OMA.S_mo_497924.evalRel w i ∈ Ideal.span G := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem x hx =>
          intro i
          exact Ideal.subset_span ⟨(x, i), ⟨hx, Set.mem_univ _⟩, rfl⟩
        | zero =>
          intro i
          rw [OMA.mo497924_proof.evalRel_zero]
          exact Ideal.zero_mem _
        | add x y _ _ hx hy =>
          intro i
          rw [OMA.mo497924_proof.evalRel_add]
          exact Ideal.add_mem _ (hx i) (hy i)
        | smul a x _ hx =>
          intro i
          rw [OMA.mo497924_proof.evalRel_smul]
          exact Ideal.mul_mem_left _ _ (hx i)
      exact key w hw i
    · apply Ideal.span_mono
      rintro p ⟨⟨w, i⟩, ⟨hw, -⟩, rfl⟩
      refine ⟨w, ?_, i, rfl⟩
      rw [← hS]
      exact Submodule.subset_span hw
  have hFG : (OMA.S_mo_497924.grassIdeal R e d K).FG := by
    rw [hEq]
    exact Submodule.fg_span hGfin
  refine ⟨hFG, Algebra.FinitePresentation.quotient hFG, ?_⟩
  intro B _ _ φ
  unfold OMA.S_mo_497924.grassIdeal
  rw [Ideal.span_le]
  constructor
  · intro h w hw i
    have := h (show OMA.S_mo_497924.evalRel w i ∈
      {p | ∃ w ∈ K, ∃ i : Fin e, p = OMA.S_mo_497924.evalRel w i} from ⟨w, hw, i, rfl⟩)
    rw [SetLike.mem_coe, RingHom.mem_ker] at this
    rw [← OMA.mo497924_proof.evalRel_alg]
    exact this
  · rintro h p ⟨w, hw, i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    show φ (OMA.S_mo_497924.evalRel w i) = 0
    rw [OMA.mo497924_proof.evalRel_alg]
    exact h w hw i
