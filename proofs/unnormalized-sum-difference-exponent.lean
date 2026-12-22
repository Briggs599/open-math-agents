import OMAStatements.S_unnormalized_sum_difference_exponent

open OMA.S_unnormalized_sum_difference_exponent

namespace D275USD

theorem mem_sumset' {A : Finset ℤ} {x : ℤ} :
    x ∈ sumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = x := by
  unfold sumset
  simp only [Finset.mem_biUnion, Finset.mem_image]

theorem mem_diffset' {A : Finset ℤ} {x : ℤ} :
    x ∈ diffset A ↔ ∃ a ∈ A, ∃ b ∈ A, a - b = x := by
  unfold diffset
  simp only [Finset.mem_biUnion, Finset.mem_image]

/-- Ruzsa's triangle inequality in the form `|A| |A - A| ≤ |A + A|²`. -/
theorem ruzsa (A : Finset ℤ) :
    A.card * (diffset A).card ≤ (sumset A).card * (sumset A).card := by
  classical
  have hch : ∀ d, ∃ p : ℤ × ℤ, d ∈ diffset A → (p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = d) := by
    intro d
    by_cases hd : d ∈ diffset A
    · obtain ⟨a, ha, b, hb, hab⟩ := mem_diffset'.1 hd
      exact ⟨(a, b), fun _ => ⟨ha, hb, hab⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hd⟩
  choose f hf using hch
  have key : (A ×ˢ diffset A).card ≤ (sumset A ×ˢ sumset A).card := by
    apply Finset.card_le_card_of_injOn
      (fun q : ℤ × ℤ => (q.1 + (f q.2).1, q.1 + (f q.2).2))
    · intro q hq
      have hq' := Finset.mem_product.1 (Finset.mem_coe.1 hq)
      obtain ⟨h1, h2, _⟩ := hf q.2 hq'.2
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, ?_⟩)
      · exact mem_sumset'.2 ⟨q.1, hq'.1, (f q.2).1, h1, rfl⟩
      · exact mem_sumset'.2 ⟨q.1, hq'.1, (f q.2).2, h2, rfl⟩
    · intro q hq r hr hqr
      have hq' := Finset.mem_product.1 (Finset.mem_coe.1 hq)
      have hr' := Finset.mem_product.1 (Finset.mem_coe.1 hr)
      obtain ⟨_, _, hdq⟩ := hf q.2 hq'.2
      obtain ⟨_, _, hdr⟩ := hf r.2 hr'.2
      have e1 : q.1 + (f q.2).1 = r.1 + (f r.2).1 := congrArg Prod.fst hqr
      have e2 : q.1 + (f q.2).2 = r.1 + (f r.2).2 := congrArg Prod.snd hqr
      have hd : q.2 = r.2 := by rw [← hdq, ← hdr]; omega
      have hx : q.1 = r.1 := by rw [hd] at e1; omega
      exact Prod.ext hx hd
  rw [Finset.card_product, Finset.card_product] at key
  exact key

theorem diff_le (A : Finset ℤ) : (diffset A).card ≤ A.card * A.card := by
  classical
  have hsub : diffset A ⊆ (A ×ˢ A).image (fun p : ℤ × ℤ => p.1 - p.2) := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := mem_diffset'.1 hx
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, hab⟩
  calc (diffset A).card ≤ ((A ×ˢ A).image (fun p : ℤ × ℤ => p.1 - p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (A ×ˢ A).card := Finset.card_image_le
    _ = A.card * A.card := Finset.card_product A A

theorem cube_le (A : Finset ℤ) :
    (diffset A).card ^ 3 ≤ (sumset A).card ^ 4 := by
  have h1 := ruzsa A
  have h2 := diff_le A
  set D := (diffset A).card
  set n := A.card
  set s := (sumset A).card
  calc D ^ 3 = D * D * D := by ring
    _ ≤ D * D * (n * n) := Nat.mul_le_mul_left _ h2
    _ = (n * D) * (n * D) := by ring
    _ ≤ (s * s) * (s * s) := Nat.mul_le_mul h1 h1
    _ = s ^ 4 := by ring

theorem adm43 : Admissible ((4 : ℝ) / 3) := by
  intro A _ _
  have hc := cube_le A
  set D := (diffset A).card
  set s := (sumset A).card
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  by_contra hlt
  push_neg at hlt
  have hp : ((s : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) < (D : ℝ) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlt (Real.rpow_nonneg hs0 _) (by norm_num)
  have he : ((s : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = (s : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  rw [he] at hp
  have hc' : ((D ^ 3 : ℕ) : ℝ) ≤ ((s ^ 4 : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at hc'
  linarith

theorem one_le_of_adm {c : ℝ} (hc : Admissible c) : 1 ≤ c := by
  have h := hc {0, 1} (by simp) (by first | decide | rfl | (simp [sumset]; decide) | simp [sumset])
  have hs : (sumset ({0, 1} : Finset ℤ)).card = 3 := by
    first | decide | rfl | (simp [sumset]; decide) | simp [sumset]
  have hd : (diffset ({0, 1} : Finset ℤ)).card = 3 := by
    first | decide | rfl | (simp [diffset]; decide) | simp [diffset]
  rw [hs, hd] at h
  by_contra hlt
  push_neg at hlt
  have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hlt
  rw [Real.rpow_one] at this
  push_cast at h
  linarith

end D275USD

open D275USD in
theorem OMA.solution : type_of% @OMA.S_unnormalized_sum_difference_exponent.main := by
  have hne : ({c : ℝ | Admissible c}).Nonempty := ⟨(4 : ℝ) / 3, adm43⟩
  have hbdd : BddBelow {c : ℝ | Admissible c} := ⟨1, fun c hc => one_le_of_adm hc⟩
  have h1 : (1 : ℝ) ≤ C3e := le_csInf hne (fun c hc => one_le_of_adm hc)
  refine ⟨?_, csInf_le hbdd adm43⟩
  linarith
