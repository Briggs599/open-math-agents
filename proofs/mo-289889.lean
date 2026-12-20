import OMAStatements.S_mo_289889

namespace OMA.P289889
open OMA.S_mo_289889

theorem part1 (n : ℕ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (F x : Fin n → ℝ)
    (hG : Function.Injective G)
    (hL : ∀ (t : ℝ) (u : Fin n → ℝ), G (fun i => t * u i) = fun i => t * G u i)
    (hx : G x = F) :
    (circle x ↔ ∃ (m : Fin n → ℤ) (s : ℝ), m ≠ 0 ∧ 0 < s ∧
        F = fun i => s * G (fun j => (m j : ℝ)) i) := by
  constructor
  · rintro ⟨hx0, t, ht, ha⟩
    choose a ha using ha
    have htn : t ≠ 0 := ne_of_gt ht
    have hxa : x = fun j => (1 / t) * (a j : ℝ) := by
      funext j
      rw [← ha j, ← mul_assoc, one_div_mul_cancel htn, one_mul]
    refine ⟨a, 1 / t, ?_, one_div_pos.mpr ht, ?_⟩
    · intro h0
      apply hx0
      funext i
      have h1 : t * x i = 0 := by
        rw [ha i, h0]
        simp
      show x i = 0
      exact (mul_eq_zero.mp h1).resolve_left htn
    · rw [← hx, hxa]
      exact hL (1 / t) (fun j => (a j : ℝ))
  · rintro ⟨m, s, hm, hs, hF⟩
    have hsn : s ≠ 0 := ne_of_gt hs
    have hxm : x = fun j => s * (m j : ℝ) := by
      apply hG
      rw [hx, hF]
      exact (hL s (fun j => (m j : ℝ))).symm
    refine ⟨?_, 1 / s, one_div_pos.mpr hs, fun i => ⟨m i, ?_⟩⟩
    · intro h0
      apply hm
      funext i
      have h2 : s * (m i : ℝ) = 0 := congrFun (hxm.symm.trans h0) i
      have h3 : (m i : ℝ) = 0 := (mul_eq_zero.mp h2).resolve_left hsn
      show m i = 0
      exact_mod_cast h3
    · rw [hxm]
      show 1 / s * (s * (m i : ℝ)) = (m i : ℝ)
      rw [← mul_assoc, one_div_mul_cancel hsn, one_mul]

theorem common (n : ℕ) (x : Fin n → ℝ) (s : ℝ) (hs : 0 < s) (a : Fin n → ℤ) (b : Fin n → ℕ)
    (hb : ∀ i, 0 < b i) (hab : ∀ i, (b i : ℝ) * x i = s * a i) :
    ∀ k : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ i : Fin n, i.val < k → ∃ c : ℤ, (M : ℝ) / s * x i = c := by
  have hsn : s ≠ 0 := ne_of_gt hs
  intro k
  induction k with
  | zero => exact ⟨1, Nat.one_pos, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨M, hM, hMi⟩ := ih
    by_cases hk : k < n
    · refine ⟨M * b ⟨k, hk⟩, Nat.mul_pos hM (hb _), fun i hi => ?_⟩
      rcases Nat.lt_or_ge i.val k with h1 | h1
      · obtain ⟨c, hc⟩ := hMi i h1
        refine ⟨(b ⟨k, hk⟩ : ℤ) * c, ?_⟩
        rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hc, mul_comm (M : ℝ),
          mul_div_assoc, mul_assoc]
      · have hi0 : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
        subst hi0
        refine ⟨(M : ℤ) * a ⟨k, hk⟩, ?_⟩
        rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_div_assoc, mul_assoc,
          div_mul_eq_mul_div, hab]
        first
          | rw [mul_div_cancel_left₀ _ hsn]
          | rw [mul_comm s, mul_div_assoc, div_self hsn, mul_one]
    · exact ⟨M, hM, fun i hi => hMi i (by have := i.isLt; omega)⟩

theorem part2 (n : ℕ) (x : Fin n → ℝ) :
    (circle x ↔ x ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ ∀ i,
       ∃ (a : ℤ) (b : ℕ), 0 < b ∧ (b : ℝ) * x i = s * a) := by
  constructor
  · rintro ⟨hx0, t, ht, ha⟩
    have htn : t ≠ 0 := ne_of_gt ht
    refine ⟨hx0, 1 / t, one_div_pos.mpr ht, fun i => ?_⟩
    obtain ⟨a, ha⟩ := ha i
    refine ⟨a, 1, Nat.one_pos, ?_⟩
    rw [← ha]
    first
      | (rw [Nat.cast_one, one_mul, ← mul_assoc, one_div_mul_cancel htn, one_mul])
      | (simp [htn]; done)
  · rintro ⟨hx0, s, hs, h⟩
    choose a b hb hab using h
    obtain ⟨M, hM, hMi⟩ := common n x s hs a b hb hab n
    exact ⟨hx0, (M : ℝ) / s, div_pos (Nat.cast_pos.mpr hM) hs, fun i => hMi i i.isLt⟩
end OMA.P289889

theorem OMA.solution : type_of% @OMA.S_mo_289889.main := by
  intro n G F x hG hL hx
  exact ⟨OMA.P289889.part1 n G F x hG hL hx, OMA.P289889.part2 n x⟩
