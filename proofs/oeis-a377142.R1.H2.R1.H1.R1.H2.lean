import OMAReductions.R_oeis_a377142_R1_H2_R1_H1_R1

/-!
With `w i = (i+2)/(i+1)` (decreasing, `w 0 = 2`, `w i ≥ 1`) and `s n = ∑_{i<n} f i ≤ B + 2n`,
the quantity `(∏_{i<n} w i ^ f i) * w n ^ (B + 2n - s n)` is at most `2^B (n+1)^2` by induction:
passing from `n` to `n+1` replaces `w (n+1)` by the larger `w n` and gains the factor
`w n ^ 2 = ((n+2)/(n+1))^2`. Dropping the last factor (which is `≥ 1`) gives the claim.
-/

namespace A377142StepH2

def w (i : ℕ) : ℚ := ((i:ℚ)+2)/(i+1)

theorem w_pos (i : ℕ) : 0 < w i := by
  unfold w; positivity

theorem w_ge_one (i : ℕ) : 1 ≤ w i := by
  unfold w
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem w_anti (i : ℕ) : w (i+1) ≤ w i := by
  unfold w
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem w_sq (i : ℕ) : ((i:ℚ)+1)^2 * w i ^ 2 = (((i+1:ℕ):ℚ)+1)^2 := by
  have h : ((i:ℚ)+1) ≠ 0 := by positivity
  unfold w
  push_cast
  first
  | (field_simp; ring)
  | field_simp
  | (rw [div_pow]; field_simp; ring)

theorem key (f : ℕ → ℕ) (B : ℕ) (hf : ∀ n, (∑ i ∈ Finset.range n, f i) ≤ B+2*n) :
    ∀ n : ℕ, (∏ i ∈ Finset.range n, w i ^ (f i)) *
      w n ^ (B + 2*n - ∑ i ∈ Finset.range n, f i) ≤ (2:ℚ)^B * ((n:ℚ)+1)^2 := by
  intro n
  induction n with
  | zero => simp [w]
  | succ n ih =>
    have h1 := hf n
    have h2 := hf (n+1)
    rw [Finset.sum_range_succ] at h2
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hP : 0 ≤ ∏ i ∈ Finset.range n, w i ^ (f i) :=
      Finset.prod_nonneg (fun i _ => pow_nonneg (w_pos i).le _)
    have hv : w (n+1) ^ (B + 2*(n+1) - ((∑ i ∈ Finset.range n, f i) + f n))
        ≤ w n ^ (B + 2*(n+1) - ((∑ i ∈ Finset.range n, f i) + f n)) :=
      by first
        | exact pow_le_pow_left (w_pos _).le (w_anti n) _
        | exact pow_le_pow_left₀ (w_pos _).le (w_anti n) _
    have hsplit : w n ^ (f n) * w n ^ (B + 2*(n+1) - ((∑ i ∈ Finset.range n, f i) + f n))
        = w n ^ (B + 2*n - ∑ i ∈ Finset.range n, f i) * w n ^ 2 := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hq : 0 ≤ (∏ i ∈ Finset.range n, w i ^ (f i)) * w n ^ (f n) :=
      mul_nonneg hP (pow_nonneg (w_pos n).le _)
    calc (∏ i ∈ Finset.range n, w i ^ (f i)) * w n ^ (f n) *
          w (n+1) ^ (B + 2*(n+1) - ((∑ i ∈ Finset.range n, f i) + f n))
        ≤ (∏ i ∈ Finset.range n, w i ^ (f i)) * w n ^ (f n) *
          w n ^ (B + 2*(n+1) - ((∑ i ∈ Finset.range n, f i) + f n)) :=
          mul_le_mul_of_nonneg_left hv hq
      _ = ((∏ i ∈ Finset.range n, w i ^ (f i)) *
          w n ^ (B + 2*n - ∑ i ∈ Finset.range n, f i)) * w n ^ 2 := by
          first
          | rw [mul_assoc, hsplit, mul_assoc]
          | linear_combination (∏ i ∈ Finset.range n, w i ^ (f i)) * hsplit
      _ ≤ (2:ℚ)^B * ((n:ℚ)+1)^2 * w n ^ 2 :=
          mul_le_mul_of_nonneg_right ih (pow_nonneg (w_pos n).le 2)
      _ = (2:ℚ)^B * (((n+1:ℕ):ℚ)+1)^2 := by
          rw [← w_sq n]; ring

end A377142StepH2

theorem OMA.solution : OMA.R_oeis_a377142_R1_H2_R1_H1_R1.H2 := by
  intro f B hf n
  have hk := A377142StepH2.key f B hf n
  have hP : 0 ≤ ∏ i ∈ Finset.range n, A377142StepH2.w i ^ (f i) :=
    Finset.prod_nonneg (fun i _ => pow_nonneg (A377142StepH2.w_pos i).le _)
  have h1 : (1:ℚ) ≤ A377142StepH2.w n ^ (B + 2*n - ∑ i ∈ Finset.range n, f i) := by
    first
    | simpa using pow_le_pow_left zero_le_one (A377142StepH2.w_ge_one n)
        (B + 2*n - ∑ i ∈ Finset.range n, f i)
    | exact one_le_pow₀ (A377142StepH2.w_ge_one n)
  exact (le_mul_of_one_le_right hP h1).trans hk
