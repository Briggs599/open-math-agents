import OMAStatements.S_mo_230591
import Mathlib

namespace OMA.mo_230591_proof
open OMA.S_mo_230591

lemma emb : Topology.IsEmbedding (fun s : ℝ => fun _ : ℝ => s) := by
  first
  | exact Function.LeftInverse.isEmbedding (f := fun g : ℝ → ℝ => g 0)
      (g := fun s : ℝ => fun _ : ℝ => s) (fun s => rfl) (continuous_apply 0)
      (continuous_pi fun _ => continuous_id)
  | exact Topology.IsEmbedding.of_leftInverse (f := fun g : ℝ → ℝ => g 0)
      (g := fun s : ℝ => fun _ : ℝ => s) (fun s => rfl) (continuous_apply 0)
      (continuous_pi fun _ => continuous_id)
  | exact (Function.LeftInverse.isClosedEmbedding (f := fun g : ℝ → ℝ => g 0)
      (g := fun s : ℝ => fun _ : ℝ => s) (fun s => rfl) (continuous_apply 0)
      (continuous_pi fun _ => continuous_id)).isEmbedding

lemma tan1 (t : ℝ) : tangent (fun s : ℝ => fun _ : ℝ => s) t = fun _ => 1 := by
  funext x
  simp [tangent]

end OMA.mo_230591_proof

open OMA.mo_230591_proof OMA.S_mo_230591 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230591.main) := by
  intro h
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (fun s : ℝ => fun _ : ℝ => s) p.1 p.2) := by
    simpa using (contDiff_fst : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1))
  have hi : ∀ s t, MeasureTheory.Integrable
      (energyDensity (tangent (fun s : ℝ => fun _ : ℝ => s) s)
        (tangent (fun s : ℝ => fun _ : ℝ => s) t)) := by
    intro s t
    have : energyDensity (tangent (fun s : ℝ => fun _ : ℝ => s) s)
        (tangent (fun s : ℝ => fun _ : ℝ => s) t) = fun _ => 0 := by
      funext x
      simp [energyDensity, tan1]
    rw [this]
    exact MeasureTheory.integrable_zero _ _ _
  have ht : tangent (fun s : ℝ => fun _ : ℝ => s) 0 ≠ 0 := by
    rw [tan1]
    intro h0
    have := congrFun h0 0
    simp at this
  have := h _ hc emb hi 0 ht
  simp [energyDensity, tan1] at this

