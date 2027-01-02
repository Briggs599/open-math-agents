import OMAStatements.S_mo_363801_c2
import Mathlib

/-! If `V = W (X)` near `p` and `X p = 0`, then the derivative of `V` at `p` is `W p ∘ X' p`, so its
range lies in the range of `W p`, which is `F p`. Both ranges are complements of `T p`, and two nested
complements of one subspace are equal. This contradicts `F p ≠ range (V' p)`. -/

namespace RR5M363801

open OMA.S_mo_363801_c2

theorem compl_unique {n : ℕ} {T A B : Submodule ℝ (E n)} (hA : IsCompl T A) (hB : IsCompl T B)
    (h : A ≤ B) : A = B := by
  apply le_antisymm h
  intro x hx
  have hx' : x ∈ T ⊔ A := by rw [hA.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hx'
  have hyB : y ∈ B := by
    have e' : y = x - z := by rw [← e]; abel
    rw [e']
    exact B.sub_mem hx (h hz)
  have h0 : y ∈ T ⊓ B := Submodule.mem_inf.2 ⟨hy, hyB⟩
  rw [hB.inf_eq_bot, Submodule.mem_bot] at h0
  rw [← e, h0, zero_add]
  exact hz

theorem deriv_factor {n m : ℕ} {V : E n → E n} {W : E n → E m →L[ℝ] E n} {X : E n → E m}
    {U : Set (E n)} {p : E n} (hU : IsOpen U) (hp : p ∈ U) (hW : DifferentiableAt ℝ W p)
    (hX : DifferentiableAt ℝ X p) (hV : ∀ q ∈ U, V q = W q (X q)) (h0 : X p = 0) (v : E n) :
    fderiv ℝ V p v = W p (fderiv ℝ X p v) := by
  have h1 := hW.hasFDerivAt.clm_apply hX.hasFDerivAt
  have h2 : V =ᶠ[nhds p] fun q => W q (X q) :=
    Filter.eventually_of_mem (hU.mem_nhds hp) hV
  have h3 := (h1.congr_of_eventuallyEq h2).fderiv
  rw [h3]
  simp [h0]

end RR5M363801

theorem OMA.solution : type_of% @OMA.S_mo_363801_c2.main := by
  intro n k _ _ M T F V _ _ _ hT p hpM hne
  rintro ⟨U, W, X, hU, hpU, hW, hX, hV, hM⟩
  obtain ⟨-, h1, h2⟩ := hT p hpM
  obtain ⟨hX0, -, hWF⟩ := hM p ⟨hpM, hpU⟩
  have dW : DifferentiableAt ℝ W p := (hW.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have dX : DifferentiableAt ℝ X p := (hX.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  refine hne (RR5M363801.compl_unique h1 h2 ?_).symm
  rw [← hWF]
  rintro _ ⟨v, rfl⟩
  exact ⟨fderiv ℝ X p v,
    (RR5M363801.deriv_factor hU hpU dW dX (fun q hq => (hV q hq).1) hX0 v).symm⟩
