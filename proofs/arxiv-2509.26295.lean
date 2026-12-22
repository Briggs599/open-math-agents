import OMAStatements.S_arxiv_2509_26295

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_26295.main := by
  intro K _ _ d A hA
  obtain ⟨N, hN⟩ := hA
  have hinj0 : ∀ k : ℕ, 0 < k → ∀ X : Matrix (Fin d) (Fin d) K,
      (k : K) • X + (A 0 * X - X * A 0) = 0 → X = 0 := by
    intro k hk X h
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have h1 : A 0 * X = X * (A 0 - (k : K) • (1 : Matrix (Fin d) (Fin d) K)) := by
      rw [mul_sub, Matrix.mul_smul, mul_one]
      have h2 : A 0 * X - (X * A 0 - (k : K) • X) = (k : K) • X + (A 0 * X - X * A 0) := by abel
      exact sub_eq_zero.mp (h2.trans h)
    have hpow : ∀ j : ℕ, A 0 ^ j * X = X * (A 0 - (k : K) • (1 : Matrix (Fin d) (Fin d) K)) ^ j := by
      intro j
      induction j with
      | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
      | succ j ih =>
        calc A 0 ^ (j + 1) * X = A 0 ^ j * (A 0 * X) := by rw [pow_succ, mul_assoc]
          _ = A 0 ^ j * (X * (A 0 - (k : K) • (1 : Matrix (Fin d) (Fin d) K))) := by rw [h1]
          _ = (A 0 ^ j * X) * (A 0 - (k : K) • (1 : Matrix (Fin d) (Fin d) K)) := by
            rw [mul_assoc]
          _ = X * (A 0 - (k : K) • (1 : Matrix (Fin d) (Fin d) K)) ^ j
                * (A 0 - (k : K) • (1 : Matrix (Fin d) (Fin d) K)) := by rw [ih]
          _ = X * (A 0 - (k : K) • (1 : Matrix (Fin d) (Fin d) K)) ^ (j + 1) := by
            rw [pow_succ, mul_assoc]
    obtain ⟨x, hxdef⟩ : ∃ x : Matrix (Fin d) (Fin d) K, x = (k : K)⁻¹ • A 0 := ⟨_, rfl⟩
    have hx : x ^ N = 0 := by rw [hxdef, smul_pow, hN, smul_zero]
    have hB : A 0 - (k : K) • (1 : Matrix (Fin d) (Fin d) K) = (-(k : K)) • (1 - x) := by
      rw [hxdef, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hk0, neg_smul, neg_smul, one_smul]
      abel
    have hgeo1 : (1 - x) * ∑ i ∈ Finset.range N, x ^ i = 1 := by
      rw [mul_neg_geom_sum, hx, sub_zero]
    have hgeo2 : (∑ i ∈ Finset.range N, x ^ i) * (1 - x) = 1 := by
      rw [geom_sum_mul_neg, hx, sub_zero]
    let u : (Matrix (Fin d) (Fin d) K)ˣ := ⟨1 - x, ∑ i ∈ Finset.range N, x ^ i, hgeo1, hgeo2⟩
    have hXN : X * (1 - x) ^ N = 0 := by
      have h3 := hpow N
      rw [hN, zero_mul, hB, smul_pow, Matrix.mul_smul] at h3
      have hc : (-(k : K)) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr hk0)
      have h4 := congrArg (fun Z : Matrix (Fin d) (Fin d) K => ((-(k : K)) ^ N)⁻¹ • Z) h3
      simp only [smul_zero, smul_smul, inv_mul_cancel₀ hc, one_smul] at h4
      exact h4.symm
    calc X = X * ((u ^ N : (Matrix (Fin d) (Fin d) K)ˣ) : Matrix (Fin d) (Fin d) K)
          * (((u ^ N)⁻¹ : (Matrix (Fin d) (Fin d) K)ˣ) : Matrix (Fin d) (Fin d) K) :=
          (Units.mul_inv_cancel_right X (u ^ N)).symm
      _ = 0 := by
        rw [Units.val_pow_eq_pow_val]
        show X * (1 - x) ^ N * _ = 0
        rw [hXN, zero_mul]
  have hinj : ∀ k : ℕ, 0 < k → ∀ X Y : Matrix (Fin d) (Fin d) K,
      (k : K) • X + (A 0 * X - X * A 0) = (k : K) • Y + (A 0 * Y - Y * A 0) → X = Y := by
    intro k hk X Y h
    have h5 : (k : K) • (X - Y) + (A 0 * (X - Y) - (X - Y) * A 0) = 0 := by
      calc (k : K) • (X - Y) + (A 0 * (X - Y) - (X - Y) * A 0)
          = ((k : K) • X + (A 0 * X - X * A 0)) - ((k : K) • Y + (A 0 * Y - Y * A 0)) := by
            rw [smul_sub, mul_sub, sub_mul]
            abel
        _ = 0 := sub_eq_zero.mpr h
    exact sub_eq_zero.mp (hinj0 k hk (X - Y) h5)
  obtain ⟨L, hL⟩ : ∃ L : ℕ → (Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K),
      ∀ k X, L k X = (k : K) • X + (A 0 * X - X * A 0) :=
    ⟨fun k => (k : K) • LinearMap.id + (LinearMap.mulLeft K (A 0) - LinearMap.mulRight K (A 0)),
      fun k X => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
          LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]⟩
  have hsurj : ∀ k : ℕ, 0 < k → Function.Surjective (L k) := by
    intro k hk
    refine LinearMap.injective_iff_surjective.mp ?_
    intro X Y h
    rw [hL, hL] at h
    exact hinj k hk X Y h
  have hagree : ∀ (n : ℕ) (Q Q' : ℕ → Matrix (Fin d) (Fin d) K), Q 0 = 1 → Q' 0 = 1 →
      (∀ m : ℕ, 0 < m → m ≤ n →
        (m : K) • Q m + (A 0 * Q m - Q m * A 0) = -∑ i : Fin m, A (m - (i : ℕ)) * Q i) →
      (∀ m : ℕ, 0 < m → m ≤ n →
        (m : K) • Q' m + (A 0 * Q' m - Q' m * A 0) = -∑ i : Fin m, A (m - (i : ℕ)) * Q' i) →
      ∀ m : ℕ, m ≤ n → Q m = Q' m := by
    intro n Q Q' h0 h0' hQ hQ' m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · rw [hm0, h0, h0']
      · apply hinj m hm0
        rw [hQ m hm0 hm, hQ' m hm0 hm]
        have hs : ∑ i : Fin m, A (m - (i : ℕ)) * Q i = ∑ i : Fin m, A (m - (i : ℕ)) * Q' i := by
          apply Finset.sum_congr rfl
          intro i _
          have hi := i.isLt
          rw [ih i hi (by omega)]
        rw [hs]
  have hpart : ∀ n : ℕ, ∃ Q : ℕ → Matrix (Fin d) (Fin d) K, Q 0 = 1 ∧
      ∀ m : ℕ, 0 < m → m ≤ n →
        (m : K) • Q m + (A 0 * Q m - Q m * A 0) = -∑ i : Fin m, A (m - (i : ℕ)) * Q i := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => 1, rfl, fun m hm hm' => absurd hm' (by omega)⟩
    | succ n ih =>
      obtain ⟨Q, hQ0, hQ⟩ := ih
      obtain ⟨Y, hY⟩ := hsurj (n + 1) (Nat.succ_pos n)
        (-∑ i : Fin (n + 1), A (n + 1 - (i : ℕ)) * Q i)
      obtain ⟨Q', hQ'n, hQ'o⟩ : ∃ Q' : ℕ → Matrix (Fin d) (Fin d) K,
          Q' (n + 1) = Y ∧ ∀ i : ℕ, i ≠ n + 1 → Q' i = Q i :=
        ⟨fun i => if i = n + 1 then Y else Q i, by simp, fun i hi => by simp [hi]⟩
      refine ⟨Q', by rw [hQ'o 0 (by omega), hQ0], fun m hm hm' => ?_⟩
      have hs : ∑ i : Fin m, A (m - (i : ℕ)) * Q' i = ∑ i : Fin m, A (m - (i : ℕ)) * Q i := by
        apply Finset.sum_congr rfl
        intro i _
        have hi := i.isLt
        rw [hQ'o i (by omega)]
      rw [hs]
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · rw [hQ'o m (by omega)]
        exact hQ m hm (by omega)
      · have hmn : m = n + 1 := by omega
        subst hmn
        rw [hQ'n, ← hL]
        exact hY
  choose Qs hQs0 hQs using hpart
  refine ⟨fun n => Qs n n, ⟨hQs0 0, fun m hm => ?_⟩, fun P' hP' => ?_⟩
  · have hs : ∑ i : Fin m, A (m - (i : ℕ)) * Qs i i = ∑ i : Fin m, A (m - (i : ℕ)) * Qs m i := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := i.isLt
      rw [hagree i (Qs i) (Qs m) (hQs0 i) (hQs0 m) (hQs i)
        (fun j hj hji => hQs m j hj (by omega)) i le_rfl]
    show (m : K) • Qs m m + (A 0 * Qs m m - Qs m m * A 0) = -∑ i : Fin m, A (m - (i : ℕ)) * Qs i i
    rw [hs]
    exact hQs m m hm le_rfl
  · funext n
    exact hagree n P' (Qs n) hP'.1 (hQs0 n) (fun m hm _ => hP'.2 m hm) (hQs n) n le_rfl
