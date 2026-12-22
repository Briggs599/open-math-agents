import OMAStatements.S_mo_47657

namespace OMA.D250M47657

open MvPolynomial OMA.S_mo_47657

section Part1

variable {K : Type} [Field K]

noncomputable def phi (K : Type) [Field K] : MvPolynomial ℕ K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval (fun j : ℕ => (X 0 : MvPolynomial (Fin 3) K) ^ j * X 1 +
    (-(X 0 : MvPolynomial (Fin 3) K)) ^ j * X 2)

noncomputable def DD (K : Type) [Field K] :
    Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K) :=
  mkDerivation K (fun i : Fin 3 => if i = 1 then (X 0 * X 1 : MvPolynomial (Fin 3) K)
    else if i = 2 then -(X 0 * X 2) else 0)

lemma phi_X (j : ℕ) : phi K (X j) =
    (X 0 : MvPolynomial (Fin 3) K) ^ j * X 1 + (-(X 0)) ^ j * X 2 := by
  simp [phi]

lemma phi_C (a : K) : phi K (C a) = C a := by
  simp [phi]

lemma DD_X0 : DD K (X 0) = 0 := by simp [DD]
lemma DD_X1 : DD K (X 1) = X 0 * X 1 := by simp [DD]
lemma DD_X2 : DD K (X 2) = -(X 0 * X 2) := by simp [DD]

lemma DD_C (c : K) : DD K (C c) = 0 := by
  have := (DD K).map_algebraMap c
  rwa [MvPolynomial.algebraMap_eq] at this

lemma DD_X0pow (n : ℕ) : DD K ((X 0) ^ n) = 0 := by
  rw [Derivation.leibniz_pow, DD_X0, smul_zero, smul_zero]

lemma DD_negX0pow (n : ℕ) : DD K ((-(X 0)) ^ n) = 0 := by
  rw [Derivation.leibniz_pow, map_neg, DD_X0, neg_zero, smul_zero, smul_zero]

lemma DD_phiX (j : ℕ) : DD K (phi K (X j)) = phi K (X (j + 1)) := by
  rw [phi_X, phi_X, map_add, Derivation.leibniz, Derivation.leibniz, DD_X0pow, DD_negX0pow,
    DD_X1, DD_X2]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

lemma diffOp_X (n : ℕ) : diffOp K (X n) = X (n + 1) := by simp [diffOp]

lemma diffOp_C (c : K) : diffOp K (C c) = 0 := by
  have := (diffOp K).map_algebraMap c
  rwa [MvPolynomial.algebraMap_eq] at this

lemma phi_diffOp (f : MvPolynomial ℕ K) : phi K (diffOp K f) = DD K (phi K f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [diffOp_C, map_zero, phi_C, DD_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    rw [Derivation.leibniz, diffOp_X, map_mul, Derivation.leibniz, DD_phiX]
    simp only [smul_eq_mul, map_add, map_mul, hp]
    first | done | ring

lemma phi_iter (r : ℕ) (f : MvPolynomial ℕ K) :
    phi K ((diffOp K)^[r] f) = (DD K)^[r] (phi K f) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', phi_diffOp, ih]

def Form (k : ℕ) (w : MvPolynomial (Fin 3) K) : Prop :=
  ∃ U V : MvPolynomial (Fin 3) K, ∃ c : K,
    w = U * (X 1 * X 1) + V * (X 2 * X 2) + C c * X 0 ^ (2 * k) * (X 1 * X 2)

lemma form_DD {k : ℕ} {w : MvPolynomial (Fin 3) K} (h : Form k w) : Form k (DD K w) := by
  obtain ⟨U, V, c, rfl⟩ := h
  refine ⟨DD K U + 2 * X 0 * U, DD K V - 2 * X 0 * V, 0, ?_⟩
  simp only [map_add, Derivation.leibniz, smul_eq_mul, DD_X1, DD_X2, DD_X0pow, DD_C, map_zero]
  ring

lemma form_base_eq (k : ℕ) : (phi K (X k)) ^ 2 =
    X 0 ^ (2 * k) * (X 1 * X 1) + X 0 ^ (2 * k) * (X 2 * X 2) +
      C ((-1) ^ k + (-1) ^ k : K) * X 0 ^ (2 * k) * (X 1 * X 2) := by
  have hsq : ((-1 : MvPolynomial (Fin 3) K) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hC : (C ((-1) ^ k + (-1) ^ k : K) : MvPolynomial (Fin 3) K) = (-1) ^ k + (-1) ^ k := by
    rw [map_add, map_pow, map_neg, map_one]
  rw [phi_X, neg_pow (X 0 : MvPolynomial (Fin 3) K) k, hC]
  calc ((X 0 : MvPolynomial (Fin 3) K) ^ k * X 1 + (-1) ^ k * X 0 ^ k * X 2) ^ 2
      = X 0 ^ (2 * k) * (X 1 * X 1) + ((-1) ^ k) ^ 2 * (X 0 ^ (2 * k) * (X 2 * X 2)) +
        ((-1) ^ k + (-1) ^ k) * X 0 ^ (2 * k) * (X 1 * X 2) := by ring
    _ = _ := by rw [hsq, one_mul]

lemma form_iter (k r : ℕ) : Form k ((DD K)^[r] ((phi K (X k)) ^ 2)) := by
  induction r with
  | zero => exact ⟨_, _, _, form_base_eq k⟩
  | succ r ih => rw [Function.iterate_succ_apply']; exact form_DD ih

lemma coeff_e_free (h : MvPolynomial ℕ K) (p : ℕ) (hp : p ≠ 0) :
    coeff (Finsupp.single (0 : Fin 3) p) (phi K h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [phi_C, coeff_C, if_neg]
    intro h2
    exact hp (Finsupp.single_eq_zero.1 h2.symm)
  | add a b ha hb => rw [map_add, coeff_add, ha, hb, add_zero]
  | mul_X q n hq =>
    rw [map_mul, phi_X, mul_add, ← mul_assoc, ← mul_assoc, coeff_add, coeff_mul_X',
      coeff_mul_X']
    simp [Finsupp.mem_support_iff, Finsupp.single_apply]

noncomputable def sMon (n : ℕ) : Fin 3 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 1 + Finsupp.single 2 1

lemma coeff_form (n k : ℕ) (hk : 2 * k ≤ n) (U V : MvPolynomial (Fin 3) K) (c : K)
    (h : MvPolynomial ℕ K) :
    coeff (sMon n) (phi K h * (U * (X 1 * X 1) + V * (X 2 * X 2) +
      C c * X 0 ^ (2 * k) * (X 1 * X 2)))
      = coeff (Finsupp.single 0 (n - 2 * k)) (phi K h) * c := by
  have e1 : (X 1 * X 1 : MvPolynomial (Fin 3) K) = monomial (Finsupp.single 1 2) 1 := by
    rw [← pow_two, X_pow_eq_monomial]
  have e2 : (X 2 * X 2 : MvPolynomial (Fin 3) K) = monomial (Finsupp.single 2 2) 1 := by
    rw [← pow_two, X_pow_eq_monomial]
  have e3 : (C c * X 0 ^ (2 * k) * (X 1 * X 2) : MvPolynomial (Fin 3) K) =
      monomial (Finsupp.single 0 (2 * k) + Finsupp.single 1 1 + Finsupp.single 2 1) c := by
    rw [X_pow_eq_monomial]
    simp only [X, C_mul_monomial, monomial_mul, mul_one, add_assoc]
  rw [e1, e2, e3, mul_add, mul_add, ← mul_assoc, ← mul_assoc, coeff_add, coeff_add,
    coeff_mul_monomial', coeff_mul_monomial', coeff_mul_monomial']
  have n1 : ¬ (Finsupp.single (1 : Fin 3) 2 ≤ sMon n) := by
    rw [Finsupp.single_le_iff]; simp [sMon, Finsupp.single_apply]
  have n2 : ¬ (Finsupp.single (2 : Fin 3) 2 ≤ sMon n) := by
    rw [Finsupp.single_le_iff]; simp [sMon, Finsupp.single_apply]
  have p3 : Finsupp.single 0 (2 * k) + Finsupp.single 1 1 + Finsupp.single 2 1 ≤ sMon n := by
    rw [Finsupp.le_def]; intro i; fin_cases i <;> simp [sMon, Finsupp.single_apply, hk]
  have q3 : sMon n - (Finsupp.single 0 (2 * k) + Finsupp.single 1 1 + Finsupp.single 2 1) =
      Finsupp.single 0 (n - 2 * k) := by
    ext i; fin_cases i <;> simp [sMon, Finsupp.single_apply]
  rw [if_neg n1, if_neg n2, if_pos p3, q3, zero_add, zero_add]

lemma gen_zero (m k r : ℕ) (hk : k ≤ m) (h : MvPolynomial ℕ K) :
    coeff (sMon (2 * m + 2)) (phi K (h * diffPow r (X k ^ 2))) = 0 := by
  obtain ⟨U, V, c, hw⟩ := form_iter (K := K) k r
  rw [map_mul, diffPow, phi_iter, map_pow, hw, coeff_form (2 * m + 2) k (by omega),
    coeff_e_free h (2 * m + 2 - 2 * k) (by omega), zero_mul]

theorem part1 [CharZero K] (m : ℕ) :
    diffIdealGen { p : MvPolynomial ℕ K | ∃ k ≤ m, p = X k ^ 2 } <
      diffIdealGen { p : MvPolynomial ℕ K | ∃ k ≤ m + 1, p = X k ^ 2 } := by
  refine lt_of_le_of_ne (Ideal.span_mono ?_) ?_
  · rintro p ⟨f, ⟨k, hk, rfl⟩, r, rfl⟩
    exact ⟨_, ⟨k, by omega, rfl⟩, r, rfl⟩
  · intro heq
    have hmem : (X (m + 1) ^ 2 : MvPolynomial ℕ K) ∈
        diffIdealGen { p : MvPolynomial ℕ K | ∃ k ≤ m + 1, p = X k ^ 2 } :=
      Ideal.subset_span ⟨_, ⟨m + 1, le_rfl, rfl⟩, 0, rfl⟩
    rw [← heq] at hmem
    have key : ∀ x ∈ diffIdealGen { p : MvPolynomial ℕ K | ∃ k ≤ m, p = X k ^ 2 },
        ∀ h : MvPolynomial ℕ K, coeff (sMon (2 * m + 2)) (phi K (h * x)) = 0 := by
      intro x hx
      unfold diffIdealGen Ideal.span at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, ⟨k, hk, rfl⟩, r, rfl⟩ := hx
        intro h
        exact gen_zero m k r hk h
      | zero => intro h; simp
      | add x y _ _ hx hy => intro h; rw [mul_add, map_add, coeff_add, hx, hy, add_zero]
      | smul a x _ hx => intro h; rw [smul_eq_mul, ← mul_assoc]; exact hx _
    have hval : coeff (sMon (2 * m + 2)) (phi K (1 * X (m + 1) ^ 2)) =
        (-1) ^ (m + 1) + (-1) ^ (m + 1) := by
      rw [map_mul, map_pow, form_base_eq, coeff_form (2 * m + 2) (m + 1) (by omega)]
      have : 2 * m + 2 - 2 * (m + 1) = 0 := by omega
      rw [this, Finsupp.single_zero, map_one, coeff_zero_one, one_mul]
    have h0 := key _ hmem 1
    rw [hval, ← two_mul] at h0
    exact (mul_ne_zero two_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))) h0

end Part1

section Part2

variable {K : Type} [Field K]

noncomputable def Jd (K : Type) [Field K] : Ideal (MvPolynomial ℕ K) :=
  Ideal.span (Set.range fun ij : ℕ × ℕ => (X ij.1 * X ij.2 : MvPolynomial ℕ K))

lemma diffOp_mem_J {x : MvPolynomial ℕ K} (hx : x ∈ Jd K) : diffOp K x ∈ Jd K := by
  unfold Jd Ideal.span at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    simp only [Derivation.leibniz, diffOp_X, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.subset_span ⟨(i, j + 1), rfl⟩)
      (Ideal.subset_span ⟨(j, i + 1), rfl⟩)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hx) (Ideal.mul_mem_right _ _ hx')

lemma J_low {x : MvPolynomial ℕ K} (hx : x ∈ Jd K) :
    ∀ a : MvPolynomial ℕ K, coeff 0 (a * x) = 0 ∧
      ∀ p, coeff (Finsupp.single p 1) (a * x) = 0 := by
  unfold Jd Ideal.span at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    intro a
    have e : (X i * X j : MvPolynomial ℕ K) =
        monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
      simp only [X, monomial_mul, mul_one]
    refine ⟨?_, fun p => ?_⟩
    · show coeff 0 (a * (X i * X j)) = 0
      rw [e, coeff_mul_monomial', if_neg]
      intro h
      have h1 := (Finsupp.le_def.1 h) i
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at h1
      omega
    · show coeff (Finsupp.single p 1) (a * (X i * X j)) = 0
      rw [e, coeff_mul_monomial', if_neg]
      intro h
      have h1 := (Finsupp.le_def.1 h) i
      have h2 := (Finsupp.le_def.1 h) j
      simp only [Finsupp.add_apply, Finsupp.single_apply] at h1 h2
      split_ifs at h1 h2 <;> omega
  | zero => intro a; simp
  | add x y _ _ hx hy =>
    intro a
    refine ⟨by rw [mul_add, coeff_add, (hx a).1, (hy a).1, add_zero], fun p => ?_⟩
    rw [mul_add, coeff_add, (hx a).2 p, (hy a).2 p, add_zero]
  | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _

lemma iter_mem_J {x : MvPolynomial ℕ K} (hx : x ∈ Jd K) (r : ℕ) : (diffOp K)^[r] x ∈ Jd K := by
  induction r with
  | zero => exact hx
  | succ r ih => rw [Function.iterate_succ_apply']; exact diffOp_mem_J ih

lemma I_le_J : diffIdealGen ({X 0 ^ 2} : Set (MvPolynomial ℕ K)) ≤ Jd K := by
  unfold diffIdealGen
  rw [Ideal.span_le]
  rintro p ⟨f, hf, r, rfl⟩
  rw [Set.mem_singleton_iff] at hf
  subst hf
  exact iter_mem_J (Ideal.subset_span ⟨(0, 0), by simp [pow_two]⟩) r

lemma diffOp_mem_I {S : Set (MvPolynomial ℕ K)} {x : MvPolynomial ℕ K}
    (hx : x ∈ diffIdealGen S) : diffOp K x ∈ diffIdealGen S := by
  unfold diffIdealGen Ideal.span at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, r, rfl⟩ := hx
    exact Ideal.subset_span ⟨f, hf, r + 1, by simp only [diffPow, Function.iterate_succ_apply']⟩
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hx) (Ideal.mul_mem_right _ _ hx')

lemma mul_D_pow {R : Type*} [CommRing R] [Algebra K R] (D : Derivation K R R) (b : R) (m : ℕ) :
    b * D (b ^ m) = (m : R) * (b ^ m * D b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    calc b * (b ^ m * D b + b * D (b ^ m)) = b ^ m * b * D b + b * (b * D (b ^ m)) := by ring
      _ = b ^ m * b * D b + b * ((m : R) * (b ^ m * D b)) := by rw [ih]
      _ = ((m + 1 : ℕ) : R) * (b ^ m * b * D b) := by push_cast; ring

lemma ritt [CharZero K] {I : Ideal (MvPolynomial ℕ K)} (hI : ∀ x ∈ I, diffOp K x ∈ I)
    (a : MvPolynomial ℕ K) (n : ℕ) (ha : a ^ n ∈ I) : (diffOp K a) ^ (2 * n) ∈ I := by
  have step : ∀ j k : ℕ, a ^ (j + 1) * (diffOp K a) ^ (2 * k) ∈ I →
      a ^ j * (diffOp K a) ^ (2 * (k + 1)) ∈ I := by
    intro j k hx
    have hdx := hI _ hx
    have h1 : diffOp K (a ^ (j + 1) * (diffOp K a) ^ (2 * k)) =
        a ^ (j + 1) * diffOp K ((diffOp K a) ^ (2 * k)) +
          (diffOp K a) ^ (2 * k) * diffOp K (a ^ (j + 1)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h2 : diffOp K (a ^ (j + 1)) =
        ((j + 1 : ℕ) : MvPolynomial ℕ K) * (a ^ j * diffOp K a) := by
      rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    have h3 := mul_D_pow (diffOp K) (diffOp K a) (2 * k)
    have e : ((j + 1 : ℕ) : MvPolynomial ℕ K) * (a ^ j * (diffOp K a) ^ (2 * (k + 1))) =
        diffOp K a * diffOp K (a ^ (j + 1) * (diffOp K a) ^ (2 * k)) -
          ((2 * k : ℕ) : MvPolynomial ℕ K) * diffOp K (diffOp K a) *
            (a ^ (j + 1) * (diffOp K a) ^ (2 * k)) := by
      rw [h1, h2]
      calc ((j + 1 : ℕ) : MvPolynomial ℕ K) * (a ^ j * (diffOp K a) ^ (2 * (k + 1)))
          = a ^ (j + 1) * (diffOp K a * diffOp K ((diffOp K a) ^ (2 * k))) +
              diffOp K a * ((diffOp K a) ^ (2 * k) *
                (((j + 1 : ℕ) : MvPolynomial ℕ K) * (a ^ j * diffOp K a))) -
            ((2 * k : ℕ) : MvPolynomial ℕ K) * diffOp K (diffOp K a) *
              (a ^ (j + 1) * (diffOp K a) ^ (2 * k)) := by
            rw [h3]; ring
        _ = _ := by ring
    have hmem : ((j + 1 : ℕ) : MvPolynomial ℕ K) * (a ^ j * (diffOp K a) ^ (2 * (k + 1))) ∈ I := by
      rw [e]
      exact I.sub_mem (I.mul_mem_left _ hdx) (I.mul_mem_left _ hx)
    have hc : ((j + 1 : ℕ) : MvPolynomial ℕ K) = C ((j + 1 : ℕ) : K) := (map_natCast C _).symm
    have hne : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
    have := I.mul_mem_left (C ((j + 1 : ℕ) : K)⁻¹) hmem
    rwa [hc, ← mul_assoc (C ((j + 1 : ℕ) : K)⁻¹), ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at this
  have main : ∀ k, k ≤ n → a ^ (n - k) * (diffOp K a) ^ (2 * k) ∈ I := by
    intro k
    induction k with
    | zero => intro _; simpa using ha
    | succ k ih =>
      intro hk
      have h' := ih (by omega)
      have e : n - k = (n - (k + 1)) + 1 := by omega
      rw [e] at h'
      exact step _ _ h'
  have := main n le_rfl
  simpa using this

lemma pure_pow_mem [CharZero K] (N : ℕ) :
    (X N : MvPolynomial ℕ K) ^ (2 ^ (N + 1)) ∈
      diffIdealGen ({X 0 ^ 2} : Set (MvPolynomial ℕ K)) := by
  induction N with
  | zero =>
    exact Ideal.subset_span ⟨X 0 ^ 2, Set.mem_singleton _, 0, by simp [diffPow]⟩
  | succ N ih =>
    have := ritt (fun x hx => diffOp_mem_I hx) (X N) _ ih
    rw [diffOp_X] at this
    rwa [show 2 * 2 ^ (N + 1) = 2 ^ (N + 1 + 1) by ring] at this

lemma dlt_irrefl (u : ℕ →₀ ℕ) : ¬ diffLexLt u u := by
  rintro ⟨k, hk, -⟩; exact lt_irrefl _ hk

lemma ne_of_dlt {u v : ℕ →₀ ℕ} (h : diffLexLt u v) : u ≠ v := by
  rintro rfl; exact dlt_irrefl u h

lemma dlt_trans {u v w : ℕ →₀ ℕ} (h1 : diffLexLt u v) (h2 : diffLexLt v w) :
    diffLexLt u w := by
  obtain ⟨k, hk, hk'⟩ := h1
  obtain ⟨l, hl, hl'⟩ := h2
  rcases lt_trichotomy k l with h | h | h
  · refine ⟨l, ?_, fun j hj => ?_⟩
    · rw [hk' l h]; exact hl
    · rw [hk' j (by omega), hl' j hj]
  · subst h
    exact ⟨k, lt_trans hk hl, fun j hj => by rw [hk' j hj, hl' j hj]⟩
  · refine ⟨k, ?_, fun j hj => ?_⟩
    · rw [← hl' k h]; exact hk
    · rw [hk' j hj, hl' j (by omega)]

lemma dlt_total {u v : ℕ →₀ ℕ} (h : u ≠ v) : diffLexLt u v ∨ diffLexLt v u := by
  classical
  have memS : ∀ j, u j ≠ v j → j ∈ (u.support ∪ v.support).filter (fun j => u j ≠ v j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff]
    refine ⟨?_, hj⟩
    by_contra h'
    simp only [not_or, ne_eq, not_not] at h'
    exact hj (by rw [h'.1, h'.2])
  have hS : ((u.support ∪ v.support).filter (fun j => u j ≠ v j)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply h
    ext j
    by_contra hj
    have := memS j hj
    rw [hne] at this
    simp at this
  obtain ⟨k, hk⟩ : ∃ k, k = ((u.support ∪ v.support).filter (fun j => u j ≠ v j)).max' hS :=
    ⟨_, rfl⟩
  have hkS : k ∈ (u.support ∪ v.support).filter (fun j => u j ≠ v j) := by
    rw [hk]; exact Finset.max'_mem _ hS
  have hkne : u k ≠ v k := (Finset.mem_filter.1 hkS).2
  have hab : ∀ j, k < j → u j = v j := by
    intro j hj
    by_contra hj'
    have := Finset.le_max' _ j (memS j hj')
    rw [← hk] at this
    omega
  rcases lt_or_gt_of_ne hkne with h' | h'
  · exact Or.inl ⟨k, h', hab⟩
  · exact Or.inr ⟨k, h', fun j hj => (hab j hj).symm⟩

lemma exists_lead : ∀ (n : ℕ) (s : Finset (ℕ →₀ ℕ)), s.card = n → s.Nonempty →
    ∃ L ∈ s, ∀ u ∈ s, u ≠ L → diffLexLt u L := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs hne
    rw [Finset.card_eq_zero] at hs
    subst hs
    exact absurd hne Finset.not_nonempty_empty
  | succ n ih =>
    intro s hs hne
    obtain ⟨a, ha⟩ := hne
    rcases (s.erase a).eq_empty_or_nonempty with h | h
    · refine ⟨a, ha, fun u hu hne => ?_⟩
      exfalso
      have : u ∈ s.erase a := Finset.mem_erase.2 ⟨hne, hu⟩
      rw [h] at this
      simp at this
    · obtain ⟨L, hL, hL'⟩ := ih (s.erase a)
        (by rw [Finset.card_erase_of_mem ha, hs, Nat.add_sub_cancel]) h
      have hLa : L ≠ a := (Finset.mem_erase.1 hL).1
      rcases dlt_total hLa with h1 | h1
      · refine ⟨a, ha, fun u hu hne => ?_⟩
        by_cases huL : u = L
        · rw [huL]; exact h1
        · exact dlt_trans (hL' u (Finset.mem_erase.2 ⟨hne, hu⟩) huL) h1
      · refine ⟨L, (Finset.mem_erase.1 hL).2, fun u hu hne => ?_⟩
        by_cases hua : u = a
        · rw [hua]; exact h1
        · exact hL' u (Finset.mem_erase.2 ⟨hua, hu⟩) hne

lemma coeff_diffOp (g : MvPolynomial ℕ K) (u : ℕ →₀ ℕ) :
    coeff u (diffOp K g) = ∑ m ∈ g.support, ∑ i ∈ m.support,
      if m - Finsupp.single i 1 + Finsupp.single (i + 1) 1 = u then coeff m g * (m i : K)
      else 0 := by
  classical
  conv_lhs => rw [g.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [diffOp, mkDerivation_monomial, coeff_smul, Finsupp.sum, coeff_sum, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [smul_eq_mul, X, monomial_mul, coeff_monomial, mul_one]
  split_ifs <;> simp

lemma core {L m : ℕ →₀ ℕ} {p i : ℕ} (hp : 0 < L p) (htop : ∀ j, p < j → L j = 0)
    (hm : m = L ∨ diffLexLt m L) (hi : 0 < m i) (hne : ¬ (m = L ∧ i = p)) :
    diffLexLt (m - Finsupp.single i 1 + Finsupp.single (i + 1) 1)
      (L - Finsupp.single p 1 + Finsupp.single (p + 1) 1) := by
  have hmtop : ∀ j, p < j → m j = 0 := by
    rcases hm with rfl | ⟨k, hk, hk'⟩
    · exact htop
    · intro j hj
      have hkp : k ≤ p := by
        by_contra h
        have := htop k (by omega)
        omega
      rw [hk' j (by omega)]; exact htop j hj
  have hip : i ≤ p := by
    by_contra h
    have := hmtop i (by omega)
    omega
  rcases Nat.lt_or_ge i p with h | h
  · refine ⟨p + 1, ?_, fun j hj => ?_⟩
    · have h5 := hmtop (p + 1) (by omega)
      have h6 := htop (p + 1) (by omega)
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      (try split_ifs) <;> omega
    · have h5 := hmtop j (by omega)
      have h6 := htop j (by omega)
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      (try split_ifs) <;> omega
  · have hip' : i = p := by omega
    subst hip'
    rcases hm with rfl | ⟨k, hk, hk'⟩
    · exact absurd ⟨rfl, rfl⟩ hne
    · refine ⟨k, ?_, fun j hj => ?_⟩
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        (try split_ifs) <;> (try subst_vars) <;> omega
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        rw [hk' j hj]

lemma shift [CharZero K] {g : MvPolynomial ℕ K} {L : ℕ →₀ ℕ} {p : ℕ}
    (hg : IsLeadingMonomial g L) (hp : 0 < L p) (htop : ∀ j, p < j → L j = 0) :
    IsLeadingMonomial (diffOp K g) (L - Finsupp.single p 1 + Finsupp.single (p + 1) 1) := by
  classical
  have key : ∀ m ∈ g.support, ∀ i ∈ m.support, ¬ (m = L ∧ i = p) →
      diffLexLt (m - Finsupp.single i 1 + Finsupp.single (i + 1) 1)
        (L - Finsupp.single p 1 + Finsupp.single (p + 1) 1) := by
    intro m hm i hi hne
    apply core hp htop _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)) hne
    by_cases h : m = L
    · exact Or.inl h
    · exact Or.inr (hg.2 m hm h)
  have hpL : p ∈ L.support := Finsupp.mem_support_iff.2 hp.ne'
  have hin : (∑ i ∈ L.support,
      if L - Finsupp.single i 1 + Finsupp.single (i + 1) 1 =
          L - Finsupp.single p 1 + Finsupp.single (p + 1) 1
        then coeff L g * (L i : K) else 0) = coeff L g * (L p : K) := by
    rw [Finset.sum_eq_single_of_mem p hpL
      (fun i hi hip => if_neg (ne_of_dlt (key L hg.1 i hi (fun h => hip h.2))))]
    exact if_pos rfl
  have hcoef : coeff (L - Finsupp.single p 1 + Finsupp.single (p + 1) 1) (diffOp K g) =
      coeff L g * (L p : K) := by
    rw [coeff_diffOp, Finset.sum_eq_single_of_mem L hg.1 (fun m hm hmL =>
      Finset.sum_eq_zero (fun i hi => if_neg (ne_of_dlt (key m hm i hi (fun h => hmL h.1)))))]
    exact hin
  refine ⟨?_, fun u hu huT => ?_⟩
  · rw [mem_support_iff, hcoef]
    exact mul_ne_zero (mem_support_iff.1 hg.1) (Nat.cast_ne_zero.2 hp.ne')
  · rw [mem_support_iff, coeff_diffOp] at hu
    obtain ⟨m, hm, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
    by_cases hc : m - Finsupp.single i 1 + Finsupp.single (i + 1) 1 = u
    · rw [← hc]
      apply key m hm i hi
      intro h
      obtain ⟨h1, h2⟩ := h
      apply huT
      rw [← hc, h1, h2]
    · exact absurd (if_neg hc) hi'

lemma shift_iter [CharZero K] {g : MvPolynomial ℕ K} {L : ℕ →₀ ℕ} {p : ℕ}
    (hg : IsLeadingMonomial g L) (hp : 0 < L p) (htop : ∀ j, p < j → L j = 0) (r : ℕ) :
    IsLeadingMonomial ((diffOp K)^[r + 1] g)
      (L - Finsupp.single p 1 + Finsupp.single (p + r + 1) 1) := by
  induction r with
  | zero =>
    simp only [Nat.zero_add, Function.iterate_one, Nat.add_zero]
    exact shift hg hp htop
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have a1 : 0 < (L - Finsupp.single p 1 + Finsupp.single (p + r + 1) 1 : ℕ →₀ ℕ) (p + r + 1) := by
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      (try split_ifs) <;> omega
    have a2 : ∀ j, p + r + 1 < j →
        (L - Finsupp.single p 1 + Finsupp.single (p + r + 1) 1 : ℕ →₀ ℕ) j = 0 := by
      intro j hj
      have := htop j (by omega)
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      (try split_ifs) <;> omega
    have e : L - Finsupp.single p 1 + Finsupp.single (p + r + 1) 1 -
        Finsupp.single (p + r + 1) 1 + Finsupp.single (p + r + 1 + 1) 1 =
        L - Finsupp.single p 1 + Finsupp.single (p + (r + 1) + 1) 1 := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      (try split_ifs) <;> omega
    have := shift (p := p + r + 1) ih a1 a2
    rw [e] at this
    exact this

theorem part2 [CharZero K] (G : Finset (MvPolynomial ℕ K)) :
    ¬ IsDiffGroebnerBasis (diffIdealGen ({X 0 ^ 2} : Set (MvPolynomial ℕ K)))
      (G : Set (MvPolynomial ℕ K)) := by
  classical
  rintro ⟨hGI, hGB⟩
  obtain ⟨N, hN⟩ : ∃ N, N = G.sup (fun g => g.support.sup (fun m => m.support.sup id)) + 1 :=
    ⟨_, rfl⟩
  have hbound : ∀ g ∈ G, ∀ m ∈ g.support, ∀ j, N ≤ j → m j = 0 := by
    intro g hg m hm j hj
    by_contra hmj
    have h1 : j ≤ m.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hmj)
    have h2 : m.support.sup id ≤ g.support.sup (fun m => m.support.sup id) :=
      Finset.le_sup (f := fun m => m.support.sup id) hm
    have h3 : g.support.sup (fun m => m.support.sup id) ≤
        G.sup (fun g => g.support.sup (fun m => m.support.sup id)) :=
      Finset.le_sup (f := fun g => g.support.sup (fun m => m.support.sup id)) hg
    omega
  have hf : (X N : MvPolynomial ℕ K) ^ (2 ^ (N + 1)) ∈
      diffIdealGen ({X 0 ^ 2} : Set (MvPolynomial ℕ K)) := pure_pow_mem N
  have hmono : (X N : MvPolynomial ℕ K) ^ (2 ^ (N + 1)) =
      monomial (Finsupp.single N (2 ^ (N + 1))) 1 := X_pow_eq_monomial
  have hfne : (X N : MvPolynomial ℕ K) ^ (2 ^ (N + 1)) ≠ 0 := by
    rw [hmono, Ne, monomial_eq_zero]; exact one_ne_zero
  have hlead : IsLeadingMonomial ((X N : MvPolynomial ℕ K) ^ (2 ^ (N + 1)))
      (Finsupp.single N (2 ^ (N + 1))) := by
    rw [hmono]
    refine ⟨?_, fun u hu hne => ?_⟩
    · rw [mem_support_iff, coeff_monomial, if_pos rfl]; exact one_ne_zero
    · rw [mem_support_iff, coeff_monomial, if_neg (Ne.symm hne)] at hu
      exact absurd rfl hu
  obtain ⟨g, hg, r, mg, hmg, hle⟩ := hGB _ hf hfne _ hlead
  have hgG : g ∈ G := Finset.mem_coe.1 hg
  have hgI : g ∈ Jd K := I_le_J (hGI hg)
  have hmg_out : ∀ j, j ≠ N → mg j = 0 := by
    intro j hj
    have := (Finsupp.le_def.1 hle) j
    rw [Finsupp.single_apply, if_neg (Ne.symm hj)] at this
    omega
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hz : (diffOp K)^[r] (0 : MvPolynomial ℕ K) = 0 := Function.iterate_fixed (map_zero _) r
    have h := hmg.1
    rw [diffPow, hz] at h
    simp at h
  have hJ := J_low hgI 1
  simp only [one_mul] at hJ
  have hsne : g.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (fun h => hg0 (support_eq_empty.1 h))
  obtain ⟨L, hL, hL'⟩ := exists_lead g.support.card g.support rfl hsne
  have hgL : IsLeadingMonomial g L := ⟨hL, hL'⟩
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.1 hL) hJ.1
  have hLne : L.support.Nonempty := Finsupp.support_nonempty_iff.2 hL0
  obtain ⟨p, hpdef⟩ : ∃ p, p = L.support.max' hLne := ⟨_, rfl⟩
  have hpmem : p ∈ L.support := by rw [hpdef]; exact L.support.max'_mem hLne
  have hp : 0 < L p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hpmem)
  have htop : ∀ j, p < j → L j = 0 := by
    intro j hj
    by_contra hj'
    have := L.support.le_max' j (Finsupp.mem_support_iff.2 hj')
    rw [← hpdef] at this
    omega
  have hpN : p < N := by
    by_contra h
    have := hbound g hgG L hL p (by omega)
    omega
  cases r with
  | zero =>
    have hmg0 : mg = 0 := by
      ext j
      by_cases hj : j = N
      · show mg j = 0
        rw [hj]; exact hbound g hgG mg hmg.1 _ le_rfl
      · show mg j = 0
        exact hmg_out j hj
    have h := hmg.1
    rw [hmg0] at h
    exact (mem_support_iff.1 h) hJ.1
  | succ r =>
    have hT : IsLeadingMonomial (diffPow (r + 1) g)
        (L - Finsupp.single p 1 + Finsupp.single (p + r + 1) 1) :=
      shift_iter hgL hp htop r
    have hmgT : mg = L - Finsupp.single p 1 + Finsupp.single (p + r + 1) 1 := by
      by_contra hne
      exact dlt_irrefl _ (dlt_trans (hmg.2 _ hT.1 (Ne.symm hne)) (hT.2 _ hmg.1 hne))
    have hLp : L = Finsupp.single p 1 := by
      ext j
      have hTj : mg j = (L - Finsupp.single p 1 + Finsupp.single (p + r + 1) 1 : ℕ →₀ ℕ) j := by
        rw [hmgT]
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hTj ⊢
      rcases lt_trichotomy j p with h | h | h
      · have h0 := hmg_out j (by omega)
        (try split_ifs at hTj ⊢) <;> omega
      · rw [h] at hTj ⊢
        have h0 := hmg_out p (by omega)
        (try split_ifs at hTj ⊢) <;> omega
      · have := htop j h
        (try split_ifs at hTj ⊢) <;> omega
    have := hJ.2 p
    rw [← hLp] at this
    exact (mem_support_iff.1 hL) this

end Part2

end OMA.D250M47657

open OMA.D250M47657 in
theorem OMA.solution : type_of% @OMA.S_mo_47657.main := by
  intro K _ _
  exact ⟨fun m => part1 m, fun G => part2 G⟩
