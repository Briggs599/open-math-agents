import OMAStatements.S_mo_229329
import Mathlib

/-! Own proof (D83). The Picard iterates are affine in the path and in the initial state,
so all derivatives are explicit; the counterexample uses the constant coefficient `2 • id`
and the path `H s = s • 1`. -/

namespace OMA.mo_229329_proof

open OMA.S_mo_229329
open scoped unitInterval ContDiff

lemma increment_apply {m : ℕ} (t : I) (W : OMA.S_mo_229329.Path m) : increment t W = W t - W 0 := by
  first
  | rfl
  | simp [increment]

lemma telescope {m d : ℕ} (L : Diffusion m d) (W : OMA.S_mo_229329.Path m) (t : I) (n : ℕ) (q : ℕ → I)
    (h0 : q 0 = 0) (hn : q n = t) :
    (∑ i ∈ Finset.range n, L (W (q (i + 1)) - W (q i))) = L (increment t W) := by
  have h1 : (∑ i ∈ Finset.range n, L (W (q (i + 1)) - W (q i))) =
      L (∑ i ∈ Finset.range n, (W (q (i + 1)) - W (q i))) := (map_sum L _ _).symm
  have h2 : (∑ i ∈ Finset.range n, (W (q (i + 1)) - W (q i))) = W (q n) - W (q 0) :=
    Finset.sum_range_sub (fun i => W (q i)) n
  rw [h1, h2, increment_apply, hn, h0]

lemma picardOne_eq {m d : ℕ} (diffusion : Vec d → Diffusion m d) (t : I) (x : Vec d) :
    picardOne diffusion t x = fun W => x + ((diffusion x).comp (increment t)) W := rfl

lemma deriv_path {m d : ℕ} (diffusion : Vec d → Diffusion m d) (t : I) (x : Vec d)
    (W : OMA.S_mo_229329.Path m) :
    HasFDerivAt (picardOne diffusion t x) ((diffusion x).comp (increment t)) W := by
  have h := ((diffusion x).comp (increment t)).hasFDerivAt (x := W)
  have h3 := (hasFDerivAt_const x W).add h
  rw [zero_add] at h3
  rw [picardOne_eq]
  exact h3

lemma deriv_state {m d : ℕ} (diffusion : Vec d → Diffusion m d) (t : I) (x : Vec d)
    (W : OMA.S_mo_229329.Path m) (diffusion' : Vec d →L[ℝ] Diffusion m d) (hd : HasFDerivAt diffusion diffusion' x) :
    HasFDerivAt (fun y => picardOne diffusion t y W)
      (ContinuousLinearMap.id ℝ (Vec d) +
        (ContinuousLinearMap.apply ℝ (Vec d) (increment t W)).comp diffusion') x := by
  have h2 : HasFDerivAt (fun y => ContinuousLinearMap.apply ℝ (Vec d) (increment t W) (diffusion y))
      ((ContinuousLinearMap.apply ℝ (Vec d) (increment t W)).comp diffusion') x :=
    (ContinuousLinearMap.apply ℝ (Vec d) (increment t W)).hasFDerivAt.comp x hd
  have h := (hasFDerivAt_id x).add h2
  first
  | exact h
  | simpa [picardOne, ContinuousLinearMap.apply_apply] using h

/-- The constant diffusion coefficient `2 • id`. -/
noncomputable def sigma2 : Vec 0 → Diffusion 0 0 := fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ (Vec 0)

/-- The Cameron–Martin direction `H s = s`. -/
noncomputable def Hpath : OMA.S_mo_229329.Path 0 := ⟨fun s => ((s : ℝ)) • (1 : Vec 0), by
  first
  | fun_prop
  | continuity⟩

lemma Hpath_apply (s : I) : Hpath s = ((s : ℝ)) • (1 : Vec 0) := rfl

lemma counter : ∃ (diffusion : Vec 0 → Diffusion 0 0) (H : OMA.S_mo_229329.Path 0),
      ContDiff ℝ ∞ diffusion ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖diffusion x‖ ≤ K * (1 + ‖x‖)) ∧
      (∀ s : I, H s = ∫ _ in (0 : ℝ)..(s : ℝ), (1 : Vec 0)) ∧
      ∀ (x : Vec 0) (W : OMA.S_mo_229329.Path 0), fderiv ℝ (picardOne diffusion 1 x) W H ≠ H 1 := by
  refine ⟨sigma2, Hpath, contDiff_const, ⟨2, by norm_num, fun x => ?_⟩, fun s => ?_, fun x W => ?_⟩
  · have h1 : ‖sigma2 x‖ ≤ 2 := by
      calc ‖sigma2 x‖ = ‖(2 : ℝ) • ContinuousLinearMap.id ℝ (Vec 0)‖ := rfl
        _ ≤ ‖(2 : ℝ)‖ * ‖ContinuousLinearMap.id ℝ (Vec 0)‖ := by
            first
            | exact ContinuousLinearMap.opNorm_smul_le _ _
            | exact (norm_smul (2 : ℝ) (ContinuousLinearMap.id ℝ (Vec 0))).le
            | simpa using norm_smul_le (2 : ℝ) (ContinuousLinearMap.id ℝ (Vec 0))
        _ ≤ ‖(2 : ℝ)‖ * 1 :=
            mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
        _ = 2 := by norm_num
    have h2 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
    nlinarith
  · rw [intervalIntegral.integral_const, sub_zero, Hpath_apply]
  · rw [(deriv_path sigma2 1 x W).fderiv]
    intro h
    have h' := congrFun h 0
    simp [sigma2, increment_apply, Hpath_apply] at h' <;> norm_num at h'

end OMA.mo_229329_proof

theorem OMA.solution : type_of% @OMA.S_mo_229329.main := by
  refine ⟨fun m d diffusion x W t => ⟨fun n q h0 hn => OMA.mo_229329_proof.telescope _ W t n q h0 hn,
    ?_, ?_, OMA.mo_229329_proof.deriv_path diffusion t x W,
    fun diffusion' hd => OMA.mo_229329_proof.deriv_state diffusion t x W diffusion' hd⟩,
    OMA.mo_229329_proof.counter⟩
  · exact hasFDerivAt_const x W
  · exact hasFDerivAt_id x
