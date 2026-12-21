import OMAStatements.S_mo_277367

namespace P277367

theorem nt (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (t : ℤ) :
    ¬ ((p : ℤ) ^ 2 ∣ ∑ i ∈ Finset.range p, (1 + (p : ℤ) * t) ^ (i + 1)) := by
  have hA : ∀ i : ℕ, ∃ q : ℤ, (1 + (p : ℤ) * t) ^ i = 1 + (i : ℤ) * p * t + (p : ℤ) ^ 2 * q := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨(i : ℤ) * t ^ 2 + q + q * p * t, ?_⟩
      rw [pow_succ, hq]
      push_cast
      ring
  have hB : ∀ n : ℕ, ∃ q : ℤ, 2 * ∑ i ∈ Finset.range n, (1 + (p : ℤ) * t) ^ (i + 1) =
      2 * (n : ℤ) + (p : ℤ) * t * n * (n + 1) + (p : ℤ) ^ 2 * q := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨q', hq'⟩ := hA (n + 1)
      refine ⟨q + 2 * q', ?_⟩
      rw [Finset.sum_range_succ, mul_add, hq, hq']
      push_cast
      ring
  rintro ⟨m, hm⟩
  obtain ⟨q, hq⟩ := hB p
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2 : (p : ℤ) * ((p : ℤ) * (2 * m - t * (p + 1) - q)) = (p : ℤ) * 2 := by
    linear_combination hq - 2 * hm
  have h3 : (p : ℤ) * (2 * m - t * (p + 1) - q) = 2 := mul_left_cancel₀ hp0 h2
  have h4 : (p : ℤ) ∣ 2 := ⟨_, h3.symm⟩
  have h5 : p ∣ 2 := by exact_mod_cast h4
  have h6 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h5
  have h7 := hp.two_le
  omega

end P277367

open P277367 in
theorem OMA.solution : type_of% @OMA.S_mo_277367.main := by
  intro p _ hp2 G _ _ hG hnc
  constructor
  · intro hcyc
    by_contra hne
    push_neg at hne
    obtain ⟨y, hy⟩ := hne
    have mem : ∀ g : G, orderOf g ≠ p → g ∈ Subgroup.closure {x : G | orderOf x ≠ p} :=
      fun g hg => Subgroup.subset_closure (show g ∈ {x : G | orderOf x ≠ p} from hg)
    obtain ⟨⟨c, hcH⟩, hgen⟩ :=
      IsCyclic.exists_generator (α := ↥(Subgroup.closure {x : G | orderOf x ≠ p}))
    have hpow : ∀ h ∈ Subgroup.closure {x : G | orderOf x ≠ p}, ∃ k : ℤ, c ^ k = h := by
      intro h hh
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨h, hh⟩)
      refine ⟨k, ?_⟩
      have := congrArg Subtype.val hk
      simpa using this
    have hyo : orderOf y ≠ p := by
      intro h
      apply hy
      rw [← h]
      exact pow_orderOf_eq_one y
    obtain ⟨m, hm⟩ := hpow y (mem y hyo)
    have hcp : c ^ p ≠ 1 := by
      intro hc
      apply hy
      rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc, one_zpow]
    have hco : orderOf c ≠ p := by
      intro h
      apply hcp
      rw [← h]
      exact pow_orderOf_eq_one c
    -- an element outside the cyclic subgroup
    obtain ⟨a, b, hab⟩ := hnc
    have hx : ∃ x : G, x ∉ Subgroup.closure {x : G | orderOf x ≠ p} := by
      by_contra hall
      push_neg at hall
      obtain ⟨i, hi⟩ := hpow a (hall a)
      obtain ⟨j, hj⟩ := hpow b (hall b)
      apply hab
      rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
    obtain ⟨x, hxH⟩ := hx
    have hxo : orderOf x = p := by
      by_contra h
      exact hxH (mem x h)
    have hxp : x ^ p = 1 := by
      rw [← hxo]
      exact pow_orderOf_eq_one x
    have hxcH : x * c ∉ Subgroup.closure {x : G | orderOf x ≠ p} := by
      intro h
      apply hxH
      have := mul_mem h (inv_mem hcH)
      simpa using this
    have hxco : orderOf (x * c) = p := by
      by_contra h
      exact hxcH (mem _ h)
    have hxcp : (x * c) ^ p = 1 := by
      rw [← hxco]
      exact pow_orderOf_eq_one _
    have hconjo : orderOf (x * c * x⁻¹) ≠ p := by
      rw [← SemiconjBy.orderOf_eq x (show SemiconjBy x c (x * c * x⁻¹) by
        unfold SemiconjBy; group)]
      exact hco
    obtain ⟨r, hr⟩ := hpow _ (mem _ hconjo)
    have hconj : ∀ n : ℕ, x ^ n * c * (x ^ n)⁻¹ = c ^ (r ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : x ^ (n + 1) * c * (x ^ (n + 1))⁻¹ = x * (x ^ n * c * (x ^ n)⁻¹) * x⁻¹ := by
          group
        rw [e, ih, ← conj_zpow, ← hr, ← zpow_mul, pow_succ']
    have hprod : ∀ n : ℕ, (x * c) ^ n = c ^ (∑ i ∈ Finset.range n, r ^ (i + 1)) * x ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : x ^ (n + 1) * c = c ^ (r ^ (n + 1)) * x ^ (n + 1) := by
          rw [← hconj (n + 1), inv_mul_cancel_right]
        calc (x * c) ^ (n + 1) = (x * c) ^ n * (x * c) := pow_succ _ _
          _ = c ^ (∑ i ∈ Finset.range n, r ^ (i + 1)) * (x ^ (n + 1) * c) := by
            rw [ih, pow_succ]
            simp only [mul_assoc]
          _ = c ^ (∑ i ∈ Finset.range n, r ^ (i + 1)) * (c ^ (r ^ (n + 1)) * x ^ (n + 1)) := by
            rw [h1]
          _ = c ^ (∑ i ∈ Finset.range (n + 1), r ^ (i + 1)) * x ^ (n + 1) := by
            rw [Finset.sum_range_succ, zpow_add, mul_assoc]
    have hS : c ^ (∑ i ∈ Finset.range p, r ^ (i + 1)) = 1 := by
      have := hprod p
      rw [hxcp, hxp, mul_one] at this
      exact this.symm
    have hR : c ^ (r ^ p - 1) = 1 := by
      have := hconj p
      rw [hxp, one_mul, inv_one, mul_one] at this
      rw [zpow_sub, zpow_one, ← this, mul_inv_cancel]
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hG) c
    have hk2 : 2 ≤ k := by
      by_contra hk2
      apply hcp
      apply orderOf_dvd_iff_pow_eq_one.1
      rw [hk]
      exact (pow_dvd_pow p (by omega : k ≤ 1)).trans (pow_one p).dvd
    have hp2d : ((p : ℤ) ^ 2) ∣ (orderOf c : ℤ) := by
      rw [hk]
      push_cast
      exact pow_dvd_pow _ hk2
    have hd1 : ((p : ℤ) ^ 2) ∣ ∑ i ∈ Finset.range p, r ^ (i + 1) :=
      hp2d.trans (orderOf_dvd_iff_zpow_eq_one.2 hS)
    have hd2 : (p : ℤ) ∣ r ^ p - 1 :=
      ((dvd_pow_self (p : ℤ) two_ne_zero).trans hp2d).trans
        (orderOf_dvd_iff_zpow_eq_one.2 hR)
    have hz : ((r ^ p - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd2
    push_cast at hz
    rw [ZMod.pow_card] at hz
    have hz2 : ((r - 1 : ℤ) : ZMod p) = 0 := by
      push_cast
      exact hz
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz2
    have hrt : r = 1 + (p : ℤ) * t := by linear_combination ht
    rw [hrt] at hd1
    exact nt p (Fact.out) hp2 t hd1
  · intro h
    have hbot : Subgroup.closure {x : G | orderOf x ≠ p} = ⊥ := by
      rw [Subgroup.closure_eq_bot_iff]
      intro g hg
      have hdvd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one (h g)
      rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 hdvd with h1 | h1
      · exact orderOf_eq_one_iff.1 h1
      · exact absurd h1 hg
    rw [hbot]
    first | infer_instance | exact isCyclic_of_subsingleton
