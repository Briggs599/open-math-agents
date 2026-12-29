import OMAStatements.S_mo_418736_c2
import Mathlib

namespace OMA.mo_418736_c2_proof

theorem smul_eq (A : Type*) [Ring A] [Algebra ℂ A] (N : AlgebraNorm ℂ A) (c : ℂ) (z : A) :
    N (c • z) = ‖c‖ * N z := by
  first
  | exact map_smul_eq_mul N c z
  | exact N.smul' c z

theorem nonneg (A : Type*) [Ring A] [Algebra ℂ A] (N : AlgebraNorm ℂ A) (z : A) : 0 ≤ N z := by
  first
  | exact apply_nonneg N z
  | exact N.nonneg' z
  | (have h0 : N 0 = 0 := map_zero N
     have h1 : N (z + -z) ≤ N z + N (-z) := map_add_le_add N z (-z)
     have h2 : N (-z) = N z := map_neg_eq_map N z
     rw [add_neg_cancel, h0, h2] at h1
     linarith)

theorem main_aux : ∀ (A : Type*) [Ring A] [Algebra ℂ A] (N₁ N₂ : AlgebraNorm ℂ A),
      N₁ ≠ N₂ → N₁ 1 = 1 → N₂ 1 = 1 →
        ∃ x : A, N₁ (x - 1) < 1 ∧ N₂ (x - 1) < 1 ∧ ∀ α : ℂ, x ≠ α • (1 : A) := by
  intro A _ _ N₁ N₂ hne h1 h2
  have hy : ∃ y : A, N₁ y ≠ N₂ y := by
    by_contra h
    push_neg at h
    exact hne (AlgebraNorm.ext h)
  obtain ⟨y, hy⟩ := hy
  have hns : ∀ β : ℂ, y ≠ β • (1 : A) := by
    intro β hβ
    apply hy
    rw [hβ, smul_eq A N₁, smul_eq A N₂, h1, h2]
  have ha := nonneg A N₁ y
  have hb := nonneg A N₂ y
  set t : ℝ := 1 / (N₁ y + N₂ y + 1) with ht_def
  have hd : 0 < N₁ y + N₂ y + 1 := by linarith
  have ht : 0 < t := by rw [ht_def]; exact div_pos one_pos hd
  have hnt : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have key : ∀ c : ℝ, 0 ≤ c → c ≤ N₁ y + N₂ y → t * c < 1 := by
    intro c hc hcle
    rw [ht_def, div_mul_eq_mul_div, one_mul, div_lt_one hd]
    linarith
  have hsub : 1 + (t : ℂ) • y - 1 = (t : ℂ) • y := by abel
  refine ⟨1 + (t : ℂ) • y, ?_, ?_, ?_⟩
  · rw [hsub, smul_eq A N₁, hnt]
    exact key _ ha (by linarith)
  · rw [hsub, smul_eq A N₂, hnt]
    exact key _ hb (by linarith)
  · intro α hα
    have h3 : (t : ℂ) • y = (α - 1) • (1 : A) := by
      rw [sub_smul, one_smul, ← hα]
      abel
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    apply hns ((t : ℂ)⁻¹ * (α - 1))
    rw [mul_smul, ← h3, smul_smul, inv_mul_cancel₀ htc, one_smul]

end OMA.mo_418736_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_418736_c2.main :=
  OMA.mo_418736_c2_proof.main_aux
