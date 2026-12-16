import OMAStatements.S_mo_246798
import Mathlib

/-! Own disproof. The statement asks for convergence at EVERY point `y` of the second space,
with the iterates only fixed almost everywhere (apart from the zeroth). Take both systems to be
the identity operator on a Dirac probability space and `X = Y = 1`. On the second space
`Bool` with `μ₂ = δ_true`, the point `false` is null, so the representatives `G k` may take the
values `2k + 1` there. Then `(∑_{k<n} F k x * G k false) / n = n² / n = n` diverges. -/

namespace OMA.P_mo_246798
open OMA.S_mo_246798 MeasureTheory Filter

noncomputable def idDS {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) : PositiveDS μ where
  op := LinearMap.id
  positive := fun _ hf => hf
  contractive := fun _ _ _ => le_rfl

lemma orbitRep_id {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℂ)
    (hX : MemLp X 1 μ) (F : ℕ → Ω → ℂ) (h0 : F 0 = X) (h : ∀ k, F k =ᵐ[μ] X) :
    OrbitRep (idDS μ) X F := by
  unfold OrbitRep
  refine ⟨hX, h0, fun k => ?_⟩
  have hit : ((idDS μ).op : Lp ℂ 1 μ → Lp ℂ 1 μ)^[k] (hX.toLp X) = hX.toLp X := by
    simp only [idDS, LinearMap.id_coe, Function.iterate_id, id]
  rw [hit]
  exact (h k).trans hX.coeFn_toLp.symm

noncomputable def G : ℕ → Bool → ℂ := fun k b => if b then 1 else (2 * (k : ℂ) + 1)

lemma G_zero : G 0 = fun _ => (1 : ℂ) := by
  funext b
  cases b <;> simp [G]

lemma G_ae (k : ℕ) : G k =ᵐ[Measure.dirac true] fun _ => (1 : ℂ) := by
  rw [Filter.EventuallyEq, ae_dirac_eq]
  exact Filter.eventually_pure.mpr (by simp [G])

lemma sum_G (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℂ) * G k false = (n : ℂ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hG : G n false = 2 * (n : ℂ) + 1 := by simp [G]
    rw [Finset.sum_range_succ, ih, hG]
    push_cast
    ring

end OMA.P_mo_246798

open OMA.P_mo_246798 OMA.S_mo_246798 MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246798.main) := by
  intro H
  obtain ⟨S, -, hS, hall⟩ := H Unit (Measure.dirac ()) (idDS _) 2 (by norm_num)
    (fun _ => (1 : ℂ)) (memLp_const (1 : ℂ)) (fun _ _ => (1 : ℂ))
    (orbitRep_id _ _ (memLp_const (1 : ℂ)) _ rfl (fun _ => EventuallyEq.rfl))
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (μ := Measure.dirac ()) (s := S)
    (by rw [hS]; exact one_ne_zero)
  obtain ⟨c, hc⟩ := hall Bool (Measure.dirac true) (idDS _) (fun _ => (1 : ℂ))
    (memLp_const (1 : ℂ)) G (orbitRep_id _ _ (memLp_const (1 : ℂ)) G G_zero G_ae) x hx false
  have heq : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.range n, (1 : ℂ) * G k false) / (n : ℂ) = (n : ℂ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn0 : (n : ℂ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    rw [sum_G n, pow_two, mul_div_cancel_right₀ _ hn0]
  have hc' : Tendsto (fun n : ℕ => (n : ℂ)) atTop (nhds c) := hc.congr' heq
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop ‖c‖
    (by simpa using hc'.norm)
