import OMAStatements.S_mo_369735_c2
import Mathlib

/-!
Take `a` least with `n < (a+1)^k`, so `a^k ≤ n`. Put `u = a + 1`, `v = a + x`.
`powerSlope k u v * (u - v) = u^k - v^k` (`geom_sum₂_mul`). If `0 ≤ x` and `v^k ≤ n`, then
`d = (n - v^k) / S(u,v) ≥ 0`, `d ≤ u - v` (as `n ≤ u^k`), and with `w = v + d`,
`w^k - v^k = S(w,v) d ≤ S(u,v) d = n - v^k` since `S` is monotone in its first argument.
So the iterates stay in `[0,1)` with `(a + x_i)^k ≤ n` and increase. The limit `L` is a fixed
point of the (continuous near `L`) step, so `(a + L)^k = n`.
-/

namespace MH5C

open OMA.S_mo_369735_c2 Filter Topology

theorem geom (k : ℕ) (u v : ℝ) : powerSlope k u v * (u - v) = u ^ k - v ^ k := by
  unfold powerSlope
  exact geom_sum₂_mul u v k

theorem slope_pos (k : ℕ) (hk : 1 ≤ k) (u v : ℝ) (hu : 0 < u) (hv : 0 ≤ v) :
    0 < powerSlope k u v := by
  unfold powerSlope
  have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hterm : 0 < u ^ (k - 1) * v ^ (k - 1 - (k - 1)) := by
    have e : k - 1 - (k - 1) = 0 := Nat.sub_self _
    rw [e, pow_zero, mul_one]
    exact pow_pos hu _
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun i => u ^ i * v ^ (k - 1 - i))
      (fun i _ => mul_nonneg (pow_nonneg hu.le _) (pow_nonneg hv _)) hmem)

theorem pow_mono (w u : ℝ) (hw : 0 ≤ w) (hwu : w ≤ u) (i : ℕ) : w ^ i ≤ u ^ i := by
  first
  | exact pow_le_pow_left₀ hw hwu i
  | exact pow_le_pow_left hw hwu i
  | gcongr

theorem slope_mono (k : ℕ) (w u v : ℝ) (hw : 0 ≤ w) (hwu : w ≤ u) (hv : 0 ≤ v) :
    powerSlope k w v ≤ powerSlope k u v := by
  unfold powerSlope
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (pow_mono w u hw hwu i) (pow_nonneg hv _)

theorem core (k : ℕ) (hk : 1 ≤ k) (u v N : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) (hu : 0 < u)
    (hvN : v ^ k ≤ N) (hNu : N ≤ u ^ k) :
    0 ≤ (N - v ^ k) / powerSlope k u v ∧ (v + (N - v ^ k) / powerSlope k u v) ^ k ≤ N := by
  have hS : 0 < powerSlope k u v := slope_pos k hk u v hu hv
  have hSne : powerSlope k u v ≠ 0 := ne_of_gt hS
  have hg := geom k u v
  have hd0 : 0 ≤ (N - v ^ k) / powerSlope k u v := div_nonneg (by linarith) hS.le
  refine ⟨hd0, ?_⟩
  have hSd : powerSlope k u v * ((N - v ^ k) / powerSlope k u v) = N - v ^ k := by
    first
    | exact mul_div_cancel₀ _ hSne
    | (rw [mul_comm]; exact div_mul_cancel₀ _ hSne)
    | field_simp
  have hdu : (N - v ^ k) / powerSlope k u v ≤ u - v := by
    by_contra hcon
    push_neg at hcon
    have h := mul_lt_mul_of_pos_left hcon hS
    linarith
  have hw0 : 0 ≤ v + (N - v ^ k) / powerSlope k u v := by linarith
  have hwu : v + (N - v ^ k) / powerSlope k u v ≤ u := by linarith
  have hgw := geom k (v + (N - v ^ k) / powerSlope k u v) v
  have hsub : v + (N - v ^ k) / powerSlope k u v - v = (N - v ^ k) / powerSlope k u v := by
    ring
  rw [hsub] at hgw
  have hmono := slope_mono k (v + (N - v ^ k) / powerSlope k u v) u v hw0 hwu hv
  have h := mul_le_mul_of_nonneg_right hmono hd0
  linarith

theorem refine_eq (k a r : ℕ) (N : ℝ) (hr : (r : ℝ) = N - (a : ℝ) ^ k) (y : ℝ) :
    OMA.S_mo_369735_c2.refine k a r y =
      y + (N - ((a : ℝ) + y) ^ k) / powerSlope k ((a : ℝ) + 1) ((a : ℝ) + y) := by
  have h : (r : ℝ) - (((a : ℝ) + y) ^ k - (a : ℝ) ^ k) = N - ((a : ℝ) + y) ^ k := by
    rw [hr]; ring
  first
  | (rw [OMA.S_mo_369735_c2.refine, h])
  | (simp only [OMA.S_mo_369735_c2.refine, h])
  | (unfold OMA.S_mo_369735_c2.refine; rw [h])

end MH5C

open OMA.S_mo_369735_c2 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_369735_c2.main := by
  intro n k hk
  have hex : ∃ m : ℕ, n < (m + 1) ^ k := ⟨n, by
    calc n < n + 1 := Nat.lt_succ_self n
      _ = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)⟩
  obtain ⟨a, ha1, hmin⟩ : ∃ a : ℕ, n < (a + 1) ^ k ∧ ∀ m < a, ¬ n < (m + 1) ^ k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have ha0 : a ^ k ≤ n := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h
      rw [zero_pow (by omega)]
      exact Nat.zero_le _
    · have hm := hmin (a - 1) (by omega)
      have e : a - 1 + 1 = a := by omega
      rw [e] at hm
      exact not_lt.mp hm
  refine ⟨a, ha0, ha1, ?_⟩
  intro r x
  have hrdef : r = n - a ^ k := rfl
  have hxdef : x = fraction k a r := rfl
  clear_value x r
  have hr : (r : ℝ) = (n : ℝ) - (a : ℝ) ^ k := by
    rw [hrdef, Nat.cast_sub ha0, Nat.cast_pow]
  have hA : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hAn : (a : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast ha0
  have hNlt : (n : ℝ) < ((a : ℝ) + 1) ^ k := by exact_mod_cast ha1
  have hx0 : x 0 = 0 := by rw [hxdef] <;> rfl
  have hxs : ∀ i, x (i + 1) = OMA.S_mo_369735_c2.refine k a r (x i) := by
    intro i
    rw [hxdef] <;> rfl
  have hrefine := MH5C.refine_eq k a r (n : ℝ) hr
  have hlt1 : ∀ y : ℝ, 0 ≤ y → ((a : ℝ) + y) ^ k ≤ n → y < 1 := by
    intro y hy0 hyN
    by_contra hcon
    push_neg at hcon
    have hp : ((a : ℝ) + 1) ^ k ≤ ((a : ℝ) + y) ^ k :=
      MH5C.pow_mono _ _ (by linarith) (by linarith) k
    linarith
  have hstep : ∀ y : ℝ, 0 ≤ y → ((a : ℝ) + y) ^ k ≤ n →
      0 ≤ ((n : ℝ) - ((a : ℝ) + y) ^ k) / powerSlope k ((a : ℝ) + 1) ((a : ℝ) + y) ∧
      ((a : ℝ) + y + ((n : ℝ) - ((a : ℝ) + y) ^ k) /
        powerSlope k ((a : ℝ) + 1) ((a : ℝ) + y)) ^ k ≤ n := by
    intro y hy0 hyN
    have hy1 := hlt1 y hy0 hyN
    exact MH5C.core k (by omega) ((a : ℝ) + 1) ((a : ℝ) + y) (n : ℝ) (by linarith)
      (by linarith) (by linarith) hyN hNlt.le
  have hinv : ∀ i, 0 ≤ x i ∧ ((a : ℝ) + x i) ^ k ≤ n := by
    intro i
    induction i with
    | zero =>
      rw [hx0]
      exact ⟨le_refl 0, by rw [add_zero]; exact hAn⟩
    | succ i ih =>
      obtain ⟨h1, h2⟩ := hstep (x i) ih.1 ih.2
      rw [hxs i, hrefine]
      refine ⟨by linarith [ih.1], ?_⟩
      rw [← add_assoc]
      exact h2
  have hmono : Monotone x := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hxs i, hrefine]
    linarith [(hstep (x i) (hinv i).1 (hinv i).2).1]
  have hbdd : BddAbove (Set.range x) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (hlt1 (x i) (hinv i).1 (hinv i).2).le
  obtain ⟨L, hT⟩ : ∃ L, Tendsto x atTop (𝓝 L) := ⟨_, tendsto_atTop_ciSup hmono hbdd⟩
  have hL0 : 0 ≤ L := ge_of_tendsto' hT (fun i => (hinv i).1)
  have hSL : 0 < powerSlope k ((a : ℝ) + 1) ((a : ℝ) + L) :=
    MH5C.slope_pos k (by omega) _ _ (by linarith) (by linarith)
  have h1 : Tendsto (fun i => x (i + 1)) atTop (𝓝 L) := hT.comp (tendsto_add_atTop_nat 1)
  have hS : Tendsto (fun i => powerSlope k ((a : ℝ) + 1) ((a : ℝ) + x i)) atTop
      (𝓝 (powerSlope k ((a : ℝ) + 1) ((a : ℝ) + L))) := by
    first
    | (unfold powerSlope
       exact tendsto_finset_sum _
        (fun j _ => tendsto_const_nhds.mul ((tendsto_const_nhds.add hT).pow _)))
    | (have hc : Continuous (fun y : ℝ => powerSlope k ((a : ℝ) + 1) ((a : ℝ) + y)) := by
         unfold powerSlope
         fun_prop
       exact (hc.tendsto L).comp hT)
  have h2 : Tendsto (fun i => x (i + 1)) atTop
      (𝓝 (L + ((n : ℝ) - ((a : ℝ) + L) ^ k) / powerSlope k ((a : ℝ) + 1) ((a : ℝ) + L))) := by
    have e : (fun i => x (i + 1)) = fun i => x i +
        ((n : ℝ) - ((a : ℝ) + x i) ^ k) / powerSlope k ((a : ℝ) + 1) ((a : ℝ) + x i) := by
      funext i
      rw [hxs i, hrefine]
    rw [e]
    have hN : Tendsto (fun i => (n : ℝ) - ((a : ℝ) + x i) ^ k) atTop
        (𝓝 ((n : ℝ) - ((a : ℝ) + L) ^ k)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.add hT).pow k)
    have hD : Tendsto (fun i => ((n : ℝ) - ((a : ℝ) + x i) ^ k) /
        powerSlope k ((a : ℝ) + 1) ((a : ℝ) + x i)) atTop
        (𝓝 (((n : ℝ) - ((a : ℝ) + L) ^ k) / powerSlope k ((a : ℝ) + 1) ((a : ℝ) + L))) :=
      hN.div hS (ne_of_gt hSL)
    exact hT.add hD
  have hfix := tendsto_nhds_unique h1 h2
  have hq : ((n : ℝ) - ((a : ℝ) + L) ^ k) / powerSlope k ((a : ℝ) + 1) ((a : ℝ) + L) = 0 := by
    linarith
  have hpow : ((a : ℝ) + L) ^ k = n := by
    rcases div_eq_zero_iff.mp hq with h | h
    · linarith
    · exact absurd h (ne_of_gt hSL)
  have hg1 := MH5C.geom k ((a : ℝ) + 1) (a : ℝ)
  have e1 : (a : ℝ) + 1 - (a : ℝ) = 1 := by ring
  rw [e1, mul_one] at hg1
  have hx1 : x 1 = 0 + ((n : ℝ) - ((a : ℝ) + 0) ^ k) / powerSlope k ((a : ℝ) + 1) ((a : ℝ) + 0) := by
    have h := hxs 0
    rw [hx0, hrefine] at h
    exact h
  refine ⟨?_, hmono, L, hL0, hlt1 L hL0 hpow.le, hpow, hT⟩
  rw [hx1, zero_add, add_zero, hg1, hr]
