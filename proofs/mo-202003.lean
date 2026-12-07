import OMAStatements.S_mo_202003

open Filter Topology
open OMA.S_mo_202003

theorem OMA.solution : type_of% @OMA.S_mo_202003.main := by
  intro R h
  have hw : ∀ p, weight R p = 0 ∨ weight R p = p := by
    intro p; unfold weight; split_ifs <;> simp
  have hsucc : ∀ B, total R (B+1) = total R B + weight R B := by
    intro B; unfold total; rw [Finset.sum_range_succ]
  have hwnn : ∀ p, 0 ≤ weight R p := by
    intro p; rcases hw p with h | h <;> rw [h] <;> positivity
  have htnn : ∀ B, 0 ≤ total R B := fun B => Finset.sum_nonneg (fun p _ => hwnn p)
  have hev1 : ∀ᶠ B : ℕ in atTop, total R B / ((B : ℝ) / Real.log B) < 2 :=
    h.eventually (gt_mem_nhds (by norm_num))
  have hlog : ∀ᶠ B : ℕ in atTop, (4:ℝ) ≤ Real.log (B : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and (hlog.and (eventually_ge_atTop 1)))
  have step1 : ∀ B, N ≤ B → weight R B = 0 := by
    intro B hB
    rcases hw B with h0 | hBw
    · exact h0
    exfalso
    obtain ⟨hf, hl, -⟩ := hN (B+1) (by omega)
    obtain ⟨-, -, hB1⟩ := hN B hB
    have hB1' : (1:ℝ) ≤ B := by exact_mod_cast hB1
    have hT : (B:ℝ) ≤ total R (B+1) := by
      rw [hsucc, hBw]; linarith [htnn B]
    push_cast at hf hl
    have hpos : (0:ℝ) < (B:ℝ) + 1 := by linarith
    rw [div_div_eq_mul_div, div_lt_iff₀ hpos] at hf
    nlinarith
  have step2 : ∀ k, total R (N+k) = total R N := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc, hsucc, ih, step1 (N+k) (by omega), add_zero]
  have hlim : Tendsto (fun B : ℕ => total R N * (Real.log B / (B:ℝ))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    have h2 := this.const_mul (total R N)
    simp only [mul_zero, pow_one, one_mul, add_zero, Function.comp_def] at h2
    exact h2
  have heq : (fun B : ℕ => total R B / ((B : ℝ) / Real.log B)) =ᶠ[atTop]
      (fun B : ℕ => total R N * (Real.log B / (B:ℝ))) := by
    filter_upwards [eventually_ge_atTop N] with B hB
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hB
    rw [step2 k, div_div_eq_mul_div, mul_div_assoc]
  have := tendsto_nhds_unique (h.congr' heq) hlim
  norm_num at this
