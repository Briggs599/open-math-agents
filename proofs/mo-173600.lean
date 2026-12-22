import OMAStatements.S_mo_173600
import Mathlib

/-! Own proof of mo-173600 (lane D188).
Part 1 is direct polynomial algebra (`X ^ 2 ∣ p` iff the coefficients of degree `0, 1` vanish).
Part 2 is dimension counting: `s < 3` vectors cannot span `k³`, and `2s ≥ 6 > 4` columns in `k⁴`
are linearly dependent. Part 3 follows from `n ^ d / 2 ^ n → 0`. Part 4 is the usual Koszul
argument for a regular pair. -/

namespace OMA.S_mo_173600.Proof

open OMA.S_mo_173600 Polynomial Filter Topology

theorem p1a (k : Type) [Field k] (a b : Polynomial k × Polynomial k) :
    qf1Diff k (qf1Mul k a b) = ((qf1Diff k a).1 * b.1 + a.1 * (qf1Diff k b).1, 0) := by
  refine Prod.ext ?_ rfl
  show X ^ 2 * (a.1 * b.2 + b.1 * a.2) = X ^ 2 * a.2 * b.1 + a.1 * (X ^ 2 * b.2)
  ring

theorem p1b (k : Type) [Field k] (q : Polynomial k) : (qf1Diff k (0, q)).1 = 0 → q = 0 := by
  intro h
  have h' : (X : Polynomial k) ^ 2 * q = 0 := h
  exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 X_ne_zero)

theorem p1c (k : Type) [Field k] (p : Polynomial k) :
    (∃ q : Polynomial k, (qf1Diff k (0, q)).1 = p) ↔ p.eval 0 = 0 ∧ p.coeff 1 = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    have hd : (X : Polynomial k) ^ 2 ∣ p := ⟨q, hq.symm⟩
    rw [X_pow_dvd_iff] at hd
    refine ⟨?_, hd 1 (by norm_num)⟩
    rw [← coeff_zero_eq_eval_zero]
    exact hd 0 (by norm_num)
  · rintro ⟨h0, h1⟩
    have hd : (X : Polynomial k) ^ 2 ∣ p := by
      rw [X_pow_dvd_iff]
      intro d hd
      interval_cases d
      · rw [coeff_zero_eq_eval_zero]
        exact h0
      · exact h1
    obtain ⟨q, hq⟩ := hd
    exact ⟨q, hq.symm⟩

theorem notin_span (k : Type) [Field k] {s : ℕ} (hs : s < 3) (v : Fin s → Fin 3 → k) :
    ∃ t : Fin 3 → k, t ∉ Submodule.span k (Set.range v) := by
  have h := finrank_range_le_card (R := k) v
  rw [Fintype.card_fin] at h
  change Module.finrank k (Submodule.span k (Set.range v)) ≤ s at h
  by_contra hcon
  push_neg at hcon
  have htop : Submodule.span k (Set.range v) = ⊤ := eq_top_iff.2 fun x _ => hcon x
  rw [htop, finrank_top, Module.finrank_fin_fun] at h
  omega

theorem p2a (k : Type) [Field k] {s : ℕ} (hs : s < 3) (a b c : Fin s → k) :
    ∃ t0 t1 t2 : k, ∀ lam : Fin s → k,
      ¬ ((∑ i : Fin s, lam i * a i) = t0 ∧
         (∑ i : Fin s, lam i * b i) = t1 ∧
         (∑ i : Fin s, lam i * c i) = t2) := by
  obtain ⟨t, ht⟩ := notin_span k hs (fun i => ![a i, b i, c i])
  refine ⟨t 0, t 1, t 2, fun lam hl => ht ?_⟩
  obtain ⟨h0, h1, h2⟩ := hl
  have ht' : t = ∑ i, lam i • (fun i => ![a i, b i, c i]) i := by
    funext j
    fin_cases j <;> simp [Finset.sum_apply, ← h0, ← h1, ← h2]
  rw [ht']
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem p2b (k : Type) [Field k] {s : ℕ} (hs : 3 ≤ s) (a b c : Fin s → k) :
    ∃ α : Fin s → k × k, α ≠ 0 ∧ syzygyMap a b c α = 0 := by
  have hli : ¬ LinearIndependent k (Sum.elim (fun i => ![a i, b i, c i, 0])
      (fun i => ![0, a i, b i, c i]) : Fin s ⊕ Fin s → Fin 4 → k) := by
    intro hli
    have h := hli.fintype_card_le_finrank
    rw [Fintype.card_sum, Fintype.card_fin, Module.finrank_fin_fun] at h
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hli
  rw [Fintype.sum_sum_type] at hg
  refine ⟨fun j => (g (Sum.inl j), g (Sum.inr j)), ?_, ?_⟩
  · intro h0
    apply hi
    rcases i with j | j
    · exact congrArg Prod.fst (congrFun h0 j)
    · exact congrArg Prod.snd (congrFun h0 j)
  · funext j
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩
    · have h := congrFun hg 0
      simp [Finset.sum_apply] at h
      show ∑ i, g (Sum.inl i) * a i = 0
      linear_combination h
    · have h := congrFun hg 1
      simp [Finset.sum_apply] at h
      show ∑ i, (g (Sum.inl i) * b i + g (Sum.inr i) * a i) = 0
      rw [Finset.sum_add_distrib]
      linear_combination h
    · have h := congrFun hg 2
      simp [Finset.sum_apply] at h
      show ∑ i, (g (Sum.inl i) * c i + g (Sum.inr i) * b i) = 0
      rw [Finset.sum_add_distrib]
      linear_combination h
    · have h := congrFun hg 3
      simp [Finset.sum_apply] at h
      show ∑ i, g (Sum.inr i) * c i = 0
      linear_combination h
    · exact absurd hj (by omega)

theorem p3 (C d : ℕ) : ∃ n : ℕ, C * (n + 1) ^ d < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two : (1 : ℝ) < 2)
  have hε : (0 : ℝ) < 1 / ((C : ℝ) * 2 ^ d + 1) := by positivity
  obtain ⟨n, hn1, hn⟩ := ((eventually_ge_atTop 1).and ((tendsto_order.1 h).2 _ hε)).exists
  refine ⟨n, ?_⟩
  have hn' : ((n : ℝ)) ^ d / 2 ^ n < 1 / ((C : ℝ) * 2 ^ d + 1) := hn
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hD : (0 : ℝ) < (C : ℝ) * 2 ^ d + 1 := by positivity
  rw [div_lt_div_iff₀ h2 hD, one_mul] at hn'
  have hle : ((n : ℝ) + 1) ^ d ≤ 2 ^ d * (n : ℝ) ^ d := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hnd : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
  have key : (C : ℝ) * ((n : ℝ) + 1) ^ d < 2 ^ n := by
    calc (C : ℝ) * ((n : ℝ) + 1) ^ d ≤ C * (2 ^ d * (n : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left hle hC
      _ ≤ (n : ℝ) ^ d * ((C : ℝ) * 2 ^ d + 1) := by nlinarith
      _ < 2 ^ n := hn'
  exact_mod_cast key

theorem p4 (R : Type) [CommRing R] (f g : R) (hr : IsRegularPair f g) :
    (∀ z : R, koszulD2 f g z = 0 → z = 0) ∧
    (∀ p : R × R, koszulD1 f g p = 0 ↔ ∃ z : R, koszulD2 f g z = p) := by
  obtain ⟨hf, hfg⟩ := hr
  refine ⟨fun z hz => ?_, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · have h : f * z = 0 := congrArg Prod.snd hz
    exact hf z h
  · have hp' : f * p.1 + g * p.2 = 0 := hp
    have h : f * p.1 = g * (-p.2) := by linear_combination hp'
    obtain ⟨z, hz1, hz2⟩ := hfg _ _ h
    refine ⟨-z, Prod.ext ?_ ?_⟩
    · show -g * -z = p.1
      rw [hz1]
      ring
    · show f * -z = p.2
      linear_combination hz2
  · rintro ⟨z, rfl⟩
    show f * (-g * z) + g * (f * z) = 0
    ring

end OMA.S_mo_173600.Proof

open OMA.S_mo_173600.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_173600.main :=
  ⟨p1a, p1b, p1c, p2a, p2b, p3, p4⟩
