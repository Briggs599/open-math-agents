import OMAStatements.S_mo_460103
import Mathlib

open MeasureTheory Set OMA.S_mo_460103 in
theorem OMA.solution : type_of% @OMA.S_mo_460103.main := by
  intro Ω _ _ _ hP lam u g hu _ hVu heq
  have hf : MemLp (fun x => lam * u x - V x * u x) 2 (volume.restrict Ω) :=
    (hu.1.const_mul lam).sub hVu
  refine hP _ hf u g hu ?_
  intro v h hv
  have hi1 : Integrable (fun x => u x * v x) (volume.restrict Ω) := by
    have := MemLp.integrable_mul hu.1 hv.1
    simpa [Pi.mul_def] using this
  have hi2 : Integrable (fun x => V x * u x * v x) (volume.restrict Ω) := by
    have := MemLp.integrable_mul hVu hv.1
    simpa [Pi.mul_def] using this
  have e1 := heq v h hv
  have e2 : (∫ x in Ω, (lam * u x - V x * u x) * v x) =
      lam * (∫ x in Ω, u x * v x) - ∫ x in Ω, V x * u x * v x := by
    have : (fun x => (lam * u x - V x * u x) * v x) =
        fun x => lam * (u x * v x) - V x * u x * v x := by
      funext x; ring
    rw [this, integral_sub (hi1.const_mul lam) hi2, integral_const_mul]
  rw [e2]; linarith
