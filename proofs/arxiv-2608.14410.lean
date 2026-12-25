import OMAStatements.S_arxiv_2608_14410
import Mathlib

namespace OMA.P_arxiv_2608_14410

open OMA.S_arxiv_2608_14410

theorem rodSum_succ {n : ℕ} (k : Fin n) (f : Fin n → ℝ) :
    rodSum (k.val + 1) f = rodSum k.val f + 2 * f k := by
  unfold rodSum
  have h : ∀ i : Fin n, (if i.val < k.val + 1 then f i else -f i) =
      (if i.val < k.val then f i else -f i) + (if i = k then 2 * f i else 0) := by
    intro i
    by_cases h1 : i.val < k.val
    · have h2 : i.val < k.val + 1 := by omega
      have h3 : i ≠ k := by
        intro e; rw [e] at h1; omega
      simp [h1, h2, h3]
    · by_cases h4 : i = k
      · subst h4
        rw [if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), if_pos rfl]
        ring
      · have h5 : ¬ i.val < k.val + 1 := by
          intro h6
          apply h4
          exact Fin.ext (by omega)
        simp [h1, h4, h5]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  simp

theorem rodSum_lin {n : ℕ} (k : ℕ) (α z : Fin n → ℝ) (t : ℝ) :
    rodSum k (fun i => α i * (t - z i)) = t * rodSum k α - rodSum k (fun i => α i * z i) := by
  unfold rodSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> ring

end OMA.P_arxiv_2608_14410

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14410.main := by
  intro n α z β k₁ k₂ k
  simp only [OMA.S_arxiv_2608_14410.rodDirection, Matrix.det_fin_two_of]
  rw [OMA.P_arxiv_2608_14410.rodSum_succ k α, OMA.P_arxiv_2608_14410.rodSum_succ k,
    OMA.P_arxiv_2608_14410.rodSum_succ k, OMA.P_arxiv_2608_14410.rodSum_lin]
  try dsimp only
  ring
