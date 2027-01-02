import OMAStatements.S_arxiv_2203_01487_c2
import Mathlib

/-!
The conjecture holds for all matrices of the elliptope with `p * q * (r - p * q) ≠ 0`, where
`p, q, r` are the entries 12, 13, 23 of the matrix.

Write `S = Σ + Σ diag(d) Σ`. Such an `S` is in the cell iff `FF(d, T) ≥ 0` on the elliptope (`FF` is
the difference of the log-likelihoods). For large `d₁` the minimum of `FF(d, ·)` is attained at `Σ`
or near the matrix `T₀` with entries `p, q, 2 * p * q - r`. The points `d` with a tie, where the
second minimum is also zero, are frontier points of the cell (`curve`, `glue`). On a semialgebraic
cell they would satisfy a nonzero polynomial equation in two rational parameters, and there
`log (det T / det Σ)` is a rational function of the parameters. The determinants take infinitely many
values (`det_ne`), so `exp` would be algebraic, which is false (`exp_transc'`, `elim_two`).
-/

namespace P2203

open Filter Topology OMA.S_arxiv_2203_01487_c2

noncomputable def dt (a b c : ℝ) : ℝ := 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2

noncomputable def adj (a b c z1 z2 z3 : ℝ) : ℝ :=
  z1 ^ 2 * (1 - c ^ 2) + z2 ^ 2 * (1 - b ^ 2) + z3 ^ 2 * (1 - a ^ 2) +
    2 * z1 * z2 * (b * c - a) + 2 * z1 * z3 * (a * c - b) + 2 * z2 * z3 * (a * b - c)

noncomputable def trS (p q r a b c : ℝ) : ℝ :=
  3 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * p * (b * c - a) + 2 * q * (a * c - b) + 2 * r * (a * b - c)

noncomputable def QS (p q r d1 d2 d3 g1 g2 g3 : ℝ) : ℝ :=
  g1 ^ 2 + g2 ^ 2 + g3 ^ 2 + 2 * p * g1 * g2 + 2 * q * g1 * g3 + 2 * r * g2 * g3 +
    d1 * (g1 + p * g2 + q * g3) ^ 2 + d2 * (p * g1 + g2 + r * g3) ^ 2 +
    d3 * (q * g1 + r * g2 + g3) ^ 2

noncomputable def TR (p q r d1 d2 d3 a b c : ℝ) : ℝ :=
  d1 * adj a b c 1 p q + d2 * adj a b c p 1 r + d3 * adj a b c q r 1 + trS p q r a b c

noncomputable def FF (p q r d1 d2 d3 a b c : ℝ) : ℝ :=
  TR p q r d1 d2 d3 a b c / dt a b c - (d1 + d2 + d3 + 3) +
    Real.log (dt a b c) - Real.log (dt p q r)

/-- the three entries of (adjugate of T) z -/
noncomputable def L1 (a b c z1 z2 z3 : ℝ) : ℝ :=
  (1 - c ^ 2) * z1 + (b * c - a) * z2 + (a * c - b) * z3

noncomputable def L2 (a b c z1 z2 z3 : ℝ) : ℝ :=
  (b * c - a) * z1 + (1 - b ^ 2) * z2 + (a * b - c) * z3

noncomputable def L3 (a b c z1 z2 z3 : ℝ) : ℝ :=
  (a * c - b) * z1 + (a * b - c) * z2 + (1 - a ^ 2) * z3

noncomputable def EA (p q r d1 d2 d3 a b c : ℝ) : ℝ :=
  d1 * (L1 a b c 1 p q * L2 a b c 1 p q) + d2 * (L1 a b c p 1 r * L2 a b c p 1 r) +
    d3 * (L1 a b c q r 1 * L2 a b c q r 1) +
    ((1 - c ^ 2) * L2 a b c 1 p q + (b * c - a) * L2 a b c p 1 r + (a * c - b) * L2 a b c q r 1) -
    dt a b c * (b * c - a)

noncomputable def EB (p q r d1 d2 d3 a b c : ℝ) : ℝ :=
  d1 * (L1 a b c 1 p q * L3 a b c 1 p q) + d2 * (L1 a b c p 1 r * L3 a b c p 1 r) +
    d3 * (L1 a b c q r 1 * L3 a b c q r 1) +
    ((1 - c ^ 2) * L3 a b c 1 p q + (b * c - a) * L3 a b c p 1 r + (a * c - b) * L3 a b c q r 1) -
    dt a b c * (a * c - b)

noncomputable def EC (p q r d1 d2 d3 a b c : ℝ) : ℝ :=
  d1 * (L2 a b c 1 p q * L3 a b c 1 p q) + d2 * (L2 a b c p 1 r * L3 a b c p 1 r) +
    d3 * (L2 a b c q r 1 * L3 a b c q r 1) +
    ((b * c - a) * L3 a b c 1 p q + (1 - b ^ 2) * L3 a b c p 1 r + (a * b - c) * L3 a b c q r 1) -
    dt a b c * (a * b - c)

/-- hypotheses on Sigma -/
structure Good (p q r : ℝ) : Prop where
  hp : p ^ 2 < 1
  hq : q ^ 2 < 1
  hr : r ^ 2 < 1
  hd : 0 < dt p q r
  p0 : p ≠ 0
  q0 : q ≠ 0
  g0 : r - p * q ≠ 0

/-- (x,u) ↦ first two entries of T; the third is u -/
noncomputable def ca (p q r x : ℝ) : ℝ := p - x * (q * (r - p * q) * (1 - p ^ 2))

noncomputable def cb (p q r x : ℝ) : ℝ := q - x * (p * (r - p * q) * (1 - q ^ 2))

theorem frontier_poly {σ : Type} {A : Set (σ → ℝ)} (h : IsSemialgebraic A) :
    ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ ∀ x ∈ frontier A, MvPolynomial.eval x p = 0 := by
  induction h with
  | pos p =>
    by_cases hp : p = 0
    · refine ⟨1, one_ne_zero, fun x hx => ?_⟩
      subst hp
      simp at hx
    · refine ⟨p, hp, fun x hx => ?_⟩
      have := frontier_lt_subset_eq (f := fun _ : σ → ℝ => (0 : ℝ))
        (g := fun x : σ → ℝ => MvPolynomial.eval x p) continuous_const
        (MvPolynomial.continuous_eval p) hx
      exact (show (0 : ℝ) = MvPolynomial.eval x p from this).symm
  | compl s _ ih =>
    obtain ⟨p, hp, h⟩ := ih
    exact ⟨p, hp, fun x hx => h x (by rwa [frontier_compl] at hx)⟩
  | inter s t _ _ ih1 ih2 =>
    obtain ⟨p, hp, h⟩ := ih1
    obtain ⟨q, hq, h'⟩ := ih2
    refine ⟨p * q, mul_ne_zero hp hq, fun x hx => ?_⟩
    rcases frontier_inter_subset s t hx with hx | hx
    · simp [h x hx.1]
    · simp [h' x hx.2]

theorem exp_transc (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0) (u v : ℝ) (huv : u < v)
    (h : ∀ z ∈ Set.Ioo u v, ∑ i ∈ Finset.range (P.natDegree + 1),
      (P.coeff i).eval z * Real.exp z ^ i = 0) : False := by
  have han : AnalyticOnNhd ℝ (fun z : ℝ => ∑ i ∈ Finset.range (P.natDegree + 1),
      (P.coeff i).eval z * Real.exp z ^ i) Set.univ := by
    intro z _
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact (AnalyticOnNhd.eval_polynomial (P.coeff i) z (Set.mem_univ z)).mul
      (analyticAt_rexp.pow i)
  have hmid : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ ((u + v) / 2))
    (Filter.eventually_of_mem (Ioo_mem_nhds hmid.1 hmid.2) (fun z hz => h z hz))
  set N := P.natDegree with hN
  have hlead : ∀ z : ℝ, (P.coeff N).eval z =
      -∑ i ∈ Finset.range N, (P.coeff i).eval z / Real.exp z * Real.exp (-z) ^ (N - 1 - i) := by
    intro z
    have h1 : ∑ i ∈ Finset.range (N + 1), (P.coeff i).eval z * Real.exp z ^ i = 0 :=
      hz (Set.mem_univ z)
    rw [Finset.sum_range_succ] at h1
    have he := Real.exp_pos z
    have h2 : ∑ i ∈ Finset.range N,
        (P.coeff i).eval z / Real.exp z * Real.exp (-z) ^ (N - 1 - i) =
        (∑ i ∈ Finset.range N, (P.coeff i).eval z * Real.exp z ^ i) / Real.exp z ^ N := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have hsplit : Real.exp z ^ N = Real.exp z ^ i * Real.exp z * Real.exp z ^ (N - 1 - i) := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      rw [Real.exp_neg, inv_pow, hsplit]
      field_simp
    rw [h2, eq_neg_iff_add_eq_zero]
    field_simp
    linarith
  have hlim : Tendsto (fun z : ℝ => (P.coeff N).eval z) atTop (𝓝 0) := by
    have h3 : Tendsto (fun z : ℝ => -∑ i ∈ Finset.range N,
        (P.coeff i).eval z / Real.exp z * Real.exp (-z) ^ (N - 1 - i)) atTop
        (𝓝 (-∑ i ∈ Finset.range N, (0 : ℝ) * 0 ^ (N - 1 - i))) := by
      refine (tendsto_finsetSum _ fun i _ => ?_).neg
      exact (Polynomial.tendsto_div_exp_atTop (P.coeff i)).mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.pow _)
    simp only [zero_mul, Finset.sum_const_zero, neg_zero] at h3
    exact h3.congr fun z => (hlead z).symm
  have h4 := (Polynomial.tendsto_nhds_iff (P.coeff N)).1 hlim
  have h5 : P.coeff N = 0 := Polynomial.leadingCoeff_eq_zero.1 h4.1
  exact hP (Polynomial.leadingCoeff_eq_zero.1 h5)

/-- P3b: exchange. -/
theorem exchange (L : Type) [Field L] [Algebra ℝ L] (D E : L)
    (h1 : Algebra.trdeg ℝ L ≤ 1) (hD : Transcendental ℝ D) :
    ∃ P : Polynomial (Polynomial ℝ), P ≠ 0 ∧
      P.eval₂ ((Polynomial.aeval D : Polynomial ℝ →ₐ[ℝ] L) : Polynomial ℝ →+* L) E = 0 := by
  have h2 : AlgebraicIndependent ℝ (fun _ : Unit => D) :=
    (algebraicIndependent_unique_type_iff).2 hD
  have h3 : IsTranscendenceBasis ℝ (fun _ : Unit => D) :=
    h2.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using h1)
  have h4 := h3.isAlgebraic
  have h5 : Set.range (fun _ : Unit => D) = {D} := Set.range_const
  rw [h5] at h4
  obtain ⟨f, hf, hE⟩ := h4.isAlgebraic E
  let D' : Algebra.adjoin ℝ ({D} : Set L) := ⟨D, Algebra.subset_adjoin (Set.mem_singleton D)⟩
  have hval : ∀ g : Polynomial ℝ, ((Polynomial.aeval D' g : Algebra.adjoin ℝ ({D} : Set L)) : L) =
      Polynomial.aeval D g := fun g =>
    (Polynomial.aeval_algHom_apply (Algebra.adjoin ℝ ({D} : Set L)).val D' g).symm
  have hsurj : Function.Surjective ((Polynomial.aeval D' :
      Polynomial ℝ →ₐ[ℝ] Algebra.adjoin ℝ ({D} : Set L)) :
      Polynomial ℝ →+* Algebra.adjoin ℝ ({D} : Set L)) := by
    rintro ⟨y, hy⟩
    have hy2 := hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy2
    obtain ⟨g, hg⟩ := hy2
    exact ⟨g, Subtype.ext ((hval g).trans hg)⟩
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective _ hsurj f
  refine ⟨P, fun h0 => hf (by rw [h0, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hE
  have hr : ((Polynomial.aeval D : Polynomial ℝ →ₐ[ℝ] L) : Polynomial ℝ →+* L) =
      (algebraMap (Algebra.adjoin ℝ ({D} : Set L)) L).comp ((Polynomial.aeval D' :
        Polynomial ℝ →ₐ[ℝ] Algebra.adjoin ℝ ({D} : Set L)) :
        Polynomial ℝ →+* Algebra.adjoin ℝ ({D} : Set L)) :=
    RingHom.ext fun g => (hval g).symm
  rw [hr]
  exact hE

theorem exp_transc' (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0) (Z : Set ℝ) (hZ : Z.Infinite)
    (u v : ℝ) (hsub : Z ⊆ Set.Icc u v)
    (h : ∀ z ∈ Z, ∑ i ∈ Finset.range (P.natDegree + 1),
      (P.coeff i).eval z * Real.exp z ^ i = 0) : False := by
  have han : AnalyticOnNhd ℝ (fun z : ℝ => ∑ i ∈ Finset.range (P.natDegree + 1),
      (P.coeff i).eval z * Real.exp z ^ i) Set.univ := by
    intro z _
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact (AnalyticOnNhd.eval_polynomial (P.coeff i) z (Set.mem_univ z)).mul
      (analyticAt_rexp.pow i)
  obtain ⟨z₀, _, hz₀⟩ := hZ.exists_accPt_of_subset_isCompact isCompact_Icc hsub
  have hfr : ∃ᶠ z in 𝓝[≠] z₀, ∑ i ∈ Finset.range (P.natDegree + 1),
      (P.coeff i).eval z * Real.exp z ^ i = 0 :=
    (accPt_iff_frequently_nhdsNE.1 hz₀).mono fun z hz => h z hz
  have hz := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ z₀) hfr
  exact exp_transc P hP 0 1 one_pos fun z _ => hz (Set.mem_univ z)

/-- The value of a polynomial in two variables. -/
noncomputable def val {F : Type} [Field F] [Algebra ℝ F] (z e : F)
    (P : Polynomial (Polynomial ℝ)) : F :=
  P.eval₂ ((Polynomial.aeval z : Polynomial ℝ →ₐ[ℝ] F) : Polynomial ℝ →+* F) e

/-- Denominators can be cleared, uniformly in the homomorphism. -/
def Clear {σ : Type} (N M D : MvPolynomial σ ℝ) (P : Polynomial (Polynomial ℝ)) : Prop :=
  ∃ (k : ℕ) (H : MvPolynomial σ ℝ), ∀ (F : Type) [Field F] [Algebra ℝ F]
    (φ : MvPolynomial σ ℝ →ₐ[ℝ] F), φ M ≠ 0 →
      φ H = φ M ^ k * val (φ N / φ M) (φ D) P

theorem Clear.add {σ : Type} {N M D : MvPolynomial σ ℝ} {P Q : Polynomial (Polynomial ℝ)}
    (h1 : Clear N M D P) (h2 : Clear N M D Q) : Clear N M D (P + Q) := by
  obtain ⟨k, H, h1⟩ := h1
  obtain ⟨l, G, h2⟩ := h2
  refine ⟨k + l, M ^ l * H + M ^ k * G, fun F _ _ φ hM => ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, h1 F φ hM, h2 F φ hM]
  simp only [val, Polynomial.eval₂_add]
  ring

theorem Clear.mul {σ : Type} {N M D : MvPolynomial σ ℝ} {P Q : Polynomial (Polynomial ℝ)}
    (h1 : Clear N M D P) (h2 : Clear N M D Q) : Clear N M D (P * Q) := by
  obtain ⟨k, H, h1⟩ := h1
  obtain ⟨l, G, h2⟩ := h2
  refine ⟨k + l, H * G, fun F _ _ φ hM => ?_⟩
  rw [map_mul, h1 F φ hM, h2 F φ hM]
  simp only [val, Polynomial.eval₂_mul]
  ring

theorem clear_const {σ : Type} (N M D : MvPolynomial σ ℝ) (r : ℝ) :
    Clear N M D (Polynomial.C (Polynomial.C r)) := by
  refine ⟨0, MvPolynomial.C r, fun F _ _ φ hM => ?_⟩
  have h : φ (MvPolynomial.C r) = algebraMap ℝ F r := φ.commutes r
  simp [val, h]

theorem clear_fst {σ : Type} (N M D : MvPolynomial σ ℝ) :
    Clear N M D (Polynomial.C Polynomial.X) := by
  refine ⟨1, N, fun F _ _ φ hM => ?_⟩
  simp only [val, Polynomial.eval₂_C, RingHom.coe_coe, Polynomial.aeval_X, pow_one]
  field_simp

theorem clear_snd {σ : Type} (N M D : MvPolynomial σ ℝ) :
    Clear N M D Polynomial.X := by
  refine ⟨0, D, fun F _ _ φ hM => ?_⟩
  simp [val]

theorem clear_pow {σ : Type} {N M D : MvPolynomial σ ℝ} {P : Polynomial (Polynomial ℝ)}
    (h : Clear N M D P) (n : ℕ) : Clear N M D (P ^ n) := by
  induction n with
  | zero => simpa using clear_const N M D 1
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem clear_all {σ : Type} (N M D : MvPolynomial σ ℝ) (P : Polynomial (Polynomial ℝ)) :
    Clear N M D P := by
  have hc : ∀ a : Polynomial ℝ, Clear N M D (Polynomial.C a) := by
    intro a
    induction a using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact (clear_const N M D r).mul (clear_pow (clear_fst N M D) n)
  induction P using Polynomial.induction_on' with
  | add p q hp hq => exact hp.add hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact (hc a).mul (clear_pow (clear_snd N M D) n)

theorem trdeg_le_one {L : Type} [Field L] [Algebra ℝ L] (X : Fin 2 → L)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin ℝ (Set.range X)) L)
    (p : MvPolynomial (Fin 2) ℝ) (hp : p ≠ 0) (h0 : MvPolynomial.aeval X p = 0) :
    Algebra.trdeg ℝ L ≤ 1 := by
  classical
  have : FaithfulSMul ℝ L := (faithfulSMul_iff_algebraMap_injective ℝ L).2
    (algebraMap ℝ L).injective
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := ℝ) (A := L) (Set.range X)
  rw [← ht.cardinalMk_eq_trdeg]
  have hsf : (Set.range X).Finite := Set.finite_range _
  have htf : t.Finite := hsf.subset hts
  have hlt : t.ncard ≤ 1 := by
    by_contra hcon
    have h2 : (Set.range X).ncard ≤ 2 := by
      have := Set.ncard_image_le (f := X) (Set.toFinite Set.univ)
      rw [Set.image_univ] at this
      simpa using this
    have h3 : t = Set.range X := Set.eq_of_subset_of_ncard_le hts (by omega) hsf
    subst h3
    have hinj : Function.Injective X := by
      intro i j hij
      by_contra hne
      have hsub : Set.range X ⊆ {X i} := by
        rintro _ ⟨k, rfl⟩
        have hk : k = i ∨ k = j := by omega
        rcases hk with rfl | rfl
        · rfl
        · exact hij.symm
      have := Set.ncard_le_ncard hsub (Set.finite_singleton _)
      rw [Set.ncard_singleton] at this
      omega
    have hind : AlgebraicIndependent ℝ X :=
      ht.1.comp (fun i : Fin 2 => (⟨X i, ⟨i, rfl⟩⟩ : Set.range X))
        (fun i j h => hinj (congrArg Subtype.val h))
    exact hp ((algebraicIndependent_iff.1 hind) p h0)
  rw [← Set.cast_ncard htf]
  exact_mod_cast hlt

theorem val_real (z e : ℝ) (P : Polynomial (Polynomial ℝ)) :
    val z e P = ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).eval z * e ^ i := by
  simp only [val, Polynomial.eval₂_eq_sum_range, RingHom.coe_coe, Polynomial.coe_aeval_eq_eval]

/-- The elimination on an irreducible curve, in a field that contains the coordinate ring. -/
theorem elim_prime_aux {L : Type} [Field L] [Algebra ℝ L]
    (φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] L) (q D N M : MvPolynomial (Fin 2) ℝ) (hq : q ≠ 0)
    (hφ : ∀ p, φ p = 0 ↔ q ∣ p) (hdiv : ∀ l : L, ∃ a b, l = φ a / φ b) (A : Set (Fin 2 → ℝ))
    (hA : ∀ a ∈ A, MvPolynomial.eval a q = 0) (hM : ∀ a ∈ A, MvPolynomial.eval a M ≠ 0)
    (hinf : ((fun a => MvPolynomial.eval a N / MvPolynomial.eval a M) '' A).Infinite)
    (u v : ℝ) (hb : ∀ a ∈ A, MvPolynomial.eval a N / MvPolynomial.eval a M ∈ Set.Icc u v)
    (he : ∀ a ∈ A, MvPolynomial.eval a D =
      Real.exp (MvPolynomial.eval a N / MvPolynomial.eval a M)) : False := by
  classical
  have hdvd : ∀ p, φ p = 0 → ∀ a ∈ A, MvPolynomial.eval a p = 0 := by
    intro p hp a ha
    obtain ⟨r, rfl⟩ := (hφ p).1 hp
    rw [map_mul, hA a ha, zero_mul]
  have hMφ : φ M ≠ 0 := by
    intro h
    obtain ⟨_, a, ha, _⟩ := hinf.nonempty
    exact hM a ha (hdvd M h a ha)
  -- the two generators
  let X : Fin 2 → L := fun i => φ (MvPolynomial.X i)
  have hX : ∀ p, MvPolynomial.aeval X p = φ p := by
    intro p
    exact (DFunLike.congr_fun (MvPolynomial.aeval_unique φ) p).symm
  have hmem : ∀ p, φ p ∈ Algebra.adjoin ℝ (Set.range X) := by
    intro p
    rw [Algebra.adjoin_range_eq_range_aeval, ← hX p]
    exact ⟨p, rfl⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℝ (Set.range X)) L := by
    refine ⟨fun l => ?_⟩
    obtain ⟨a, b, rfl⟩ := hdiv l
    have h1 : IsAlgebraic (Algebra.adjoin ℝ (Set.range X)) (φ a) :=
      isAlgebraic_algebraMap (A := L) (⟨φ a, hmem a⟩ : Algebra.adjoin ℝ (Set.range X))
    have h2 : IsAlgebraic (Algebra.adjoin ℝ (Set.range X)) (φ b) :=
      isAlgebraic_algebraMap (A := L) (⟨φ b, hmem b⟩ : Algebra.adjoin ℝ (Set.range X))
    have h3 := h1.mul h2.inv
    rw [← div_eq_mul_inv] at h3
    exact h3
  have hdeg := trdeg_le_one X halg q hq (by rw [hX]; exact (hφ q).2 dvd_rfl)
  -- a relation in the field gives a relation at the points
  have hpt : ∀ P : Polynomial (Polynomial ℝ), val (φ N / φ M) (φ D) P = 0 → ∀ a ∈ A,
      val (MvPolynomial.eval a N / MvPolynomial.eval a M) (MvPolynomial.eval a D) P = 0 := by
    intro P hP a ha
    obtain ⟨k, H, hH⟩ := clear_all N M D P
    have h1 := hH L φ hMφ
    rw [hP, mul_zero] at h1
    have h2 := hdvd H h1 a ha
    have hev : ∀ p, MvPolynomial.aeval a p = MvPolynomial.eval a p := fun p => rfl
    have h3 := hH ℝ (MvPolynomial.aeval a) (by rw [hev]; exact hM a ha)
    rw [hev, hev, hev, hev, h2] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ (hM a ha))
  have htr : Transcendental ℝ (φ N / φ M) := by
    rintro ⟨f, hf, hf0⟩
    refine hinf ((f.rootSet_finite ℝ).subset ?_)
    rintro _ ⟨a, ha, rfl⟩
    have h1 := hpt (Polynomial.C f) (by simpa [val] using hf0) a ha
    rw [Polynomial.mem_rootSet]
    refine ⟨hf, ?_⟩
    simpa [val] using h1
  obtain ⟨P, hP, hP0⟩ := exchange L (φ N / φ M) (φ D) hdeg htr
  refine exp_transc' P hP _ hinf u v ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact hb a ha
  · rintro _ ⟨a, ha, rfl⟩
    have h1 := hpt P hP0 a ha
    rw [he a ha, val_real] at h1
    exact h1

/-- The elimination on an irreducible curve. -/
theorem elim_prime (q D N M : MvPolynomial (Fin 2) ℝ) (hq : Prime q) (A : Set (Fin 2 → ℝ))
    (hA : ∀ a ∈ A, MvPolynomial.eval a q = 0) (hM : ∀ a ∈ A, MvPolynomial.eval a M ≠ 0)
    (hinf : ((fun a => MvPolynomial.eval a N / MvPolynomial.eval a M) '' A).Infinite)
    (u v : ℝ) (hb : ∀ a ∈ A, MvPolynomial.eval a N / MvPolynomial.eval a M ∈ Set.Icc u v)
    (he : ∀ a ∈ A, MvPolynomial.eval a D =
      Real.exp (MvPolynomial.eval a N / MvPolynomial.eval a M)) : False := by
  have hprime : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  refine elim_prime_aux (L := FractionRing (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {q}))
    ((IsScalarTower.toAlgHom ℝ (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {q})
      (FractionRing (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {q}))).comp
      (Ideal.Quotient.mkₐ ℝ (Ideal.span {q}))) q D N M hq.ne_zero ?_ ?_ A hA hM hinf u v hb he
  · intro p
    change algebraMap (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {q})
      (FractionRing (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {q}))
      (Ideal.Quotient.mk (Ideal.span {q}) p) = 0 ↔ q ∣ p
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  · intro l
    obtain ⟨a, b, _, h⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {q}) l
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, h.symm⟩

/-- On a plane algebraic curve, a polynomial is not the exponential of a rational function that
takes infinitely many values in a bounded set. -/
theorem elim_two (Q D N M : MvPolynomial (Fin 2) ℝ) (hQ : Q ≠ 0) (u v : ℝ) :
    ∀ A : Set (Fin 2 → ℝ), (∀ a ∈ A, MvPolynomial.eval a Q = 0) →
    (∀ a ∈ A, MvPolynomial.eval a M ≠ 0) →
    ((fun a => MvPolynomial.eval a N / MvPolynomial.eval a M) '' A).Infinite →
    (∀ a ∈ A, MvPolynomial.eval a N / MvPolynomial.eval a M ∈ Set.Icc u v) →
    (∀ a ∈ A, MvPolynomial.eval a D =
      Real.exp (MvPolynomial.eval a N / MvPolynomial.eval a M)) → False := by
  induction Q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hQ
  | unit w hw =>
    intro A hA _ hinf _ _
    obtain ⟨_, a, ha, _⟩ := hinf.nonempty
    exact (hw.map (MvPolynomial.eval a)).ne_zero (hA a ha)
  | mul w i hw hi ih =>
    intro A hA hM hinf hb he
    have hun : A = {a ∈ A | MvPolynomial.eval a i = 0} ∪ {a ∈ A | MvPolynomial.eval a w = 0} := by
      ext a
      constructor
      · intro ha
        have h1 := hA a ha
        rw [map_mul, mul_eq_zero] at h1
        exact h1.imp (fun h => ⟨ha, h⟩) (fun h => ⟨ha, h⟩)
      · rintro (h | h)
        · exact h.1
        · exact h.1
    rw [hun, Set.image_union, Set.infinite_union] at hinf
    rcases hinf with hinf | hinf
    · exact elim_prime i D N M hi.prime _ (fun a ha => ha.2) (fun a ha => hM a ha.1) hinf u v
        (fun a ha => hb a ha.1) (fun a ha => he a ha.1)
    · exact ih hw _ (fun a ha => ha.2) (fun a ha => hM a ha.1) hinf
        (fun a ha => hb a ha.1) (fun a ha => he a ha.1)

/-- The pullback of a semialgebraic set under a rational map is semialgebraic where the
denominator does not vanish. -/
theorem clear_mv {σ τ : Type} (g : σ → MvPolynomial τ ℝ) (M : MvPolynomial τ ℝ)
    (p : MvPolynomial σ ℝ) : ∃ (k : ℕ) (H : MvPolynomial τ ℝ), ∀ y : τ → ℝ,
      MvPolynomial.eval y M ≠ 0 → MvPolynomial.eval y H = MvPolynomial.eval y M ^ k *
        MvPolynomial.eval (fun i => MvPolynomial.eval y (g i) / MvPolynomial.eval y M) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, MvPolynomial.C a, fun y _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨k, H, hp⟩ := hp
    obtain ⟨l, G, hq⟩ := hq
    refine ⟨k + l, M ^ l * H + M ^ k * G, fun y hy => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hp y hy, hq y hy, map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨k, H, hp⟩ := hp
    refine ⟨k + 1, H * g i, fun y hy => ?_⟩
    rw [map_mul, hp y hy, map_mul, MvPolynomial.eval_X, pow_succ]
    field_simp

theorem pullback_semialg {σ τ : Type} (g : σ → MvPolynomial τ ℝ) (M : MvPolynomial τ ℝ)
    {A : Set (σ → ℝ)} (h : IsSemialgebraic A) :
    ∃ B : Set (τ → ℝ), IsSemialgebraic B ∧ ∀ y, MvPolynomial.eval y M ≠ 0 →
      (y ∈ B ↔ (fun i => MvPolynomial.eval y (g i) / MvPolynomial.eval y M) ∈ A) := by
  induction h with
  | pos p =>
    obtain ⟨k, H, hH⟩ := clear_mv g M p
    refine ⟨_, IsSemialgebraic.pos (M ^ k * H), fun y hy => ?_⟩
    have h1 : 0 < MvPolynomial.eval y M ^ k * MvPolynomial.eval y M ^ k :=
      mul_self_pos.2 (pow_ne_zero _ hy)
    change 0 < MvPolynomial.eval y (M ^ k * H) ↔ 0 < MvPolynomial.eval _ p
    rw [map_mul, map_pow, hH y hy, ← mul_assoc]
    exact mul_pos_iff_of_pos_left h1
  | compl s _ ih =>
    obtain ⟨B, hB, h⟩ := ih
    exact ⟨Bᶜ, IsSemialgebraic.compl _ hB, fun y hy => not_congr (h y hy)⟩
  | inter s t _ _ ih1 ih2 =>
    obtain ⟨B, hB, h⟩ := ih1
    obtain ⟨C, hC, h'⟩ := ih2
    exact ⟨B ∩ C, IsSemialgebraic.inter _ _ hB hC, fun y hy => and_congr (h y hy) (h' y hy)⟩

/-- The algebra package: a set is not semialgebraic if a rational map of the plane pulls it back
to a set whose frontier contains points `a ∈ C` with `D a = exp (N a / M' a)`, where `N / M'`
takes infinitely many values in a bounded set on `C`. -/
theorem not_semialg {σ : Type} (A : Set (σ → ℝ)) (g : σ → MvPolynomial (Fin 2) ℝ)
    (M D N M' : MvPolynomial (Fin 2) ℝ) (C : Set (Fin 2 → ℝ))
    (hM : ∀ a ∈ C, MvPolynomial.eval a M ≠ 0)
    (hin : ∀ a ∈ C, (fun i => MvPolynomial.eval a (g i) / MvPolynomial.eval a M) ∈ A)
    (hout : ∀ a ∈ C, ∃ᶠ b in 𝓝 a,
      (fun i => MvPolynomial.eval b (g i) / MvPolynomial.eval b M) ∉ A)
    (hM' : ∀ a ∈ C, MvPolynomial.eval a M' ≠ 0)
    (hinf : ((fun a => MvPolynomial.eval a N / MvPolynomial.eval a M') '' C).Infinite)
    (u v : ℝ) (hb : ∀ a ∈ C, MvPolynomial.eval a N / MvPolynomial.eval a M' ∈ Set.Icc u v)
    (he : ∀ a ∈ C, MvPolynomial.eval a D =
      Real.exp (MvPolynomial.eval a N / MvPolynomial.eval a M')) : ¬ IsSemialgebraic A := by
  intro hA
  obtain ⟨B, hB, h⟩ := pullback_semialg g M hA
  obtain ⟨Q, hQ, hz⟩ := frontier_poly hB
  refine elim_two Q D N M' hQ u v C (fun a ha => hz a ?_) hM' hinf hb he
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure ((h a (hM a ha)).2 (hin a ha)), ?_⟩
  rw [mem_closure_iff_frequently]
  have hev : ∀ᶠ b in 𝓝 a, MvPolynomial.eval b M ≠ 0 :=
    (MvPolynomial.continuous_eval M).continuousAt.eventually_ne (hM a ha)
  exact ((hout a ha).and_eventually hev).mono fun b hb' hbB => hb'.1 ((h b hb'.2).1 hbB)

/-- One-variable sign change: a zero with negative values next to it. -/
theorem sign_change (f : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (ha : 0 < f a) (hb : f b < 0) :
    ∃ c ∈ Set.Ioo a b, f c = 0 ∧ ∃ᶠ t in 𝓝 c, t ∈ Set.Icc a b ∧ f t < 0 := by
  let Z : Set ℝ := {t ∈ Set.Icc a b | 0 ≤ f t}
  have hZc : IsClosed Z := by
    have := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
    exact this
  have haZ : a ∈ Z := ⟨⟨le_rfl, hab.le⟩, ha.le⟩
  have hbd : BddAbove Z := ⟨b, fun t ht => ht.1.2⟩
  have hcZ : sSup Z ∈ Z := hZc.csSup_mem ⟨a, haZ⟩ hbd
  set c := sSup Z with hc
  have hcb : c < b := by
    refine lt_of_le_of_ne hcZ.1.2 fun h => ?_
    have := hcZ.2
    rw [h] at this
    linarith
  have hneg : ∀ t, c < t → t ≤ b → f t < 0 := by
    intro t ht htb
    by_contra hcon
    have : t ∈ Z := ⟨⟨hcZ.1.1.trans ht.le, htb⟩, not_lt.1 hcon⟩
    exact absurd (le_csSup hbd this) (not_le.2 ht)
  have hfr : ∃ᶠ t in 𝓝[>] c, t ∈ Set.Icc a b ∧ f t < 0 := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hcb] with t ht
    exact ⟨⟨hcZ.1.1.trans ht.1.le, ht.2.le⟩, hneg t ht.1 ht.2.le⟩
  have hc0 : f c = 0 := by
    refine le_antisymm ?_ hcZ.2
    have hcont : Tendsto f (𝓝[Set.Icc a b] c) (𝓝 (f c)) := hf c hcZ.1
    have hsub : 𝓝[Set.Ioo c b] c ≤ 𝓝[Set.Icc a b] c :=
      nhdsWithin_mono _ fun t ht => ⟨hcZ.1.1.trans ht.1.le, ht.2.le⟩
    have hne : (𝓝[Set.Ioo c b] c).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hcb]
      infer_instance
    refine le_of_tendsto (hcont.mono_left hsub) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hneg t ht.1 ht.2.le).le
  have hac : a < c := by
    refine lt_of_le_of_ne hcZ.1.1 fun h => ?_
    rw [← h] at hc0
    linarith
  exact ⟨c, ⟨hac, hcb⟩, hc0, hfr.filter_mono nhdsWithin_le_nhds⟩

theorem e2_sq (a b c : ℝ) (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1) :
    9 * dt a b c ≤ (3 - a ^ 2 - b ^ 2 - c ^ 2) ^ 2 := by
  unfold dt
  have h1 : 2 * (a * b * c) ≤ (a * b) ^ 2 + c ^ 2 := by nlinarith [sq_nonneg (a * b - c)]
  have h2 : 2 * (a * b * c) ≤ (a * c) ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a * c - b)]
  have h3 : 2 * (a * b * c) ≤ (b * c) ^ 2 + a ^ 2 := by nlinarith [sq_nonneg (b * c - a)]
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (a ^ 2 - c ^ 2)]

/-- coercivity: a lower bound eta * e2 / det on the trace term keeps det away from 0 -/
theorem coercive (η M : ℝ) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ a b c : ℝ,
    a ^ 2 ≤ 1 → b ^ 2 ≤ 1 → c ^ 2 ≤ 1 → 0 < dt a b c →
    η * ((3 - a ^ 2 - b ^ 2 - c ^ 2) / dt a b c) + Real.log (dt a b c) ≤ M → δ ≤ dt a b c := by
  have hlim : Tendsto (fun t : ℝ => η * Real.exp t - 2 * t) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ => Real.exp t * (η - 2 * (t / Real.exp t))) atTop atTop := by
      refine Tendsto.atTop_mul_pos (C := η) hη Real.tendsto_exp_atTop ?_
      have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h3 : Tendsto (fun t : ℝ => t / Real.exp t) atTop (𝓝 0) := by
        refine h2.congr fun t => ?_
        rw [Real.exp_neg, pow_one, div_eq_mul_inv]
      simpa using tendsto_const_nhds.sub (h3.const_mul 2)
    refine h1.congr fun t => ?_
    have := Real.exp_pos t
    field_simp
  obtain ⟨t0, ht0⟩ := (hlim.eventually_gt_atTop M).exists_forall_of_atTop
  refine ⟨Real.exp (-2 * t0), Real.exp_pos _, fun a b c ha hb hc hd h => ?_⟩
  by_contra hcon
  push Not at hcon
  set D := dt a b c with hD
  set t := -(Real.log D) / 2 with ht
  have hlog : Real.log D < -2 * t0 := by
    rw [← Real.log_exp (-2 * t0)]
    exact Real.log_lt_log hd hcon
  have htt : t0 ≤ t := by rw [ht]; linarith
  have h4 : M < η * Real.exp t - 2 * t := ht0 t htt
  have hexp : Real.exp t * Real.exp t * D = 1 := by
    have h5 : D = Real.exp (Real.log D) := (Real.exp_log hd).symm
    have h6 : t + t + Real.log D = 0 := by rw [ht]; ring
    calc Real.exp t * Real.exp t * D = Real.exp t * Real.exp t * Real.exp (Real.log D) := by
          rw [← h5]
      _ = Real.exp (t + t + Real.log D) := by rw [Real.exp_add, Real.exp_add]
      _ = 1 := by rw [h6, Real.exp_zero]
  have he := Real.exp_pos t
  have h6 := e2_sq a b c ha hb hc
  rw [← hD] at h6
  have hn : 0 ≤ 3 - a ^ 2 - b ^ 2 - c ^ 2 := by linarith
  have h7 : Real.exp t ≤ (3 - a ^ 2 - b ^ 2 - c ^ 2) / D := by
    rw [le_div_iff₀ hd]
    have h8 : (Real.exp t * D) ^ 2 ≤ (3 - a ^ 2 - b ^ 2 - c ^ 2) ^ 2 := by
      have h9 : (Real.exp t * D) ^ 2 = D := by
        calc (Real.exp t * D) ^ 2 = (Real.exp t * Real.exp t * D) * D := by ring
          _ = D := by rw [hexp, one_mul]
      rw [h9]; linarith
    exact (sq_le_sq₀ (by positivity) hn).1 h8
  have h10 := mul_le_mul_of_nonneg_left h7 hη.le
  have h11 : Real.log D = -2 * t := by rw [ht]; ring
  linarith

/-- the one-parameter problem at d1 = infinity -/
theorem one_dim (m y : ℝ) (hm : 0 < m) (hy : 0 < y) :
    1 + Real.log m ≤ Real.log y + m / y ∧ (Real.log y + m / y = 1 + Real.log m → y = m) := by
  have hq : 0 < m / y := div_pos hm hy
  have hl : Real.log (m / y) = Real.log m - Real.log y := Real.log_div hm.ne' hy.ne'
  constructor
  · have := Real.log_le_sub_one_of_pos hq
    linarith
  · intro h
    by_contra hne
    have h1 : m / y ≠ 1 := by
      intro h2
      rw [div_eq_one_iff_eq hy.ne'] at h2
      exact hne h2.symm
    have := Real.log_lt_sub_one_of_pos hq h1
    linarith

/-- numerator of w_1 - 1 (the other two are permutations): positive definite in (x, y) -/
theorem W_nonneg (a b c x y : ℝ) (ha : a ^ 2 < 1) (hd : 0 < dt a b c) :
    0 ≤ x ^ 2 * (1 - b ^ 2) + y ^ 2 * (1 - a ^ 2) + 2 * x * y * (a * b - c) := by
  unfold dt at hd
  have h1 : 0 < 1 - a ^ 2 := by linarith
  have h2 : (1 - a ^ 2) * (x ^ 2 * (1 - b ^ 2) + y ^ 2 * (1 - a ^ 2) + 2 * x * y * (a * b - c)) =
      (y * (1 - a ^ 2) + x * (a * b - c)) ^ 2 +
        x ^ 2 * (1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) := by ring
  have h3 : 0 ≤ (1 - a ^ 2) * (x ^ 2 * (1 - b ^ 2) + y ^ 2 * (1 - a ^ 2) +
      2 * x * y * (a * b - c)) := by
    rw [h2]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hd.le)
  exact (mul_nonneg_iff_of_pos_left h1).1 h3

/-- quantitative form: control of the first column by W_1 -/
theorem W_lower (a b c x y : ℝ) (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (hd : 0 < dt a b c) :
    x ^ 2 * dt a b c ≤ x ^ 2 * (1 - b ^ 2) + y ^ 2 * (1 - a ^ 2) + 2 * x * y * (a * b - c) ∧
    y ^ 2 * dt a b c ≤ x ^ 2 * (1 - b ^ 2) + y ^ 2 * (1 - a ^ 2) + 2 * x * y * (a * b - c) := by
  have key : ∀ A X Y B C' Δ : ℝ, 0 < A → A ≤ 1 → 0 ≤ Δ →
      A * (X ^ 2 * B + Y ^ 2 * A + 2 * X * Y * C') = (Y * A + X * C') ^ 2 + X ^ 2 * Δ →
      X ^ 2 * Δ ≤ X ^ 2 * B + Y ^ 2 * A + 2 * X * Y * C' := by
    intro A X Y B C' Δ hA hA1 hΔ h
    have h1 : 0 ≤ X ^ 2 * Δ := by positivity
    have h2 : X ^ 2 * Δ ≤ A * (X ^ 2 * B + Y ^ 2 * A + 2 * X * Y * C') := by
      rw [h]; nlinarith [sq_nonneg (Y * A + X * C')]
    have h3 : 0 ≤ X ^ 2 * B + Y ^ 2 * A + 2 * X * Y * C' :=
      (mul_nonneg_iff_of_pos_left hA).1 (h1.trans h2)
    nlinarith [mul_nonneg (sub_nonneg.2 hA1) h3]
  constructor
  · exact key (1 - a ^ 2) x y (1 - b ^ 2) (a * b - c) (dt a b c) (by linarith)
      (by nlinarith [sq_nonneg a]) hd.le (by unfold dt; ring)
  · have := key (1 - b ^ 2) y x (1 - a ^ 2) (a * b - c) (dt a b c) (by linarith)
      (by nlinarith [sq_nonneg b]) hd.le (by unfold dt; ring)
    linarith

theorem adj_nonneg (a b c z1 z2 z3 : ℝ) (ha : a ^ 2 < 1) (hd : 0 < dt a b c) :
    0 ≤ adj a b c z1 z2 z3 := by
  have h1 : 0 < 1 - a ^ 2 := by linarith
  have h2 : (1 - a ^ 2) * adj a b c z1 z2 z3 =
      (z3 * (1 - a ^ 2) + z1 * (a * c - b) + z2 * (a * b - c)) ^ 2 +
        dt a b c * ((z1 - a * z2) ^ 2 + (1 - a ^ 2) * z2 ^ 2) := by
    unfold adj dt; ring
  have h3 : 0 ≤ (1 - a ^ 2) * adj a b c z1 z2 z3 := by
    rw [h2]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hd.le
      (add_nonneg (sq_nonneg _) (mul_nonneg h1.le (sq_nonneg _))))
  exact (mul_nonneg_iff_of_pos_left h1).1 h3

/-- T1: `s^T T^-1 s` is above all its affine minorants. -/
theorem tangent (a b c s1 s2 s3 y1 y2 y3 : ℝ) (ha : a ^ 2 < 1) (hd : 0 < dt a b c) :
    2 * (s1 * y1 + s2 * y2 + s3 * y3) -
      (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + 2 * a * y1 * y2 + 2 * b * y1 * y3 + 2 * c * y2 * y3) ≤
      adj a b c s1 s2 s3 / dt a b c := by
  rw [le_div_iff₀ hd]
  have h := adj_nonneg a b c (y1 + a * y2 + b * y3 - s1) (a * y1 + y2 + c * y3 - s2)
    (b * y1 + c * y2 + y3 - s3) ha hd
  have h2 : adj a b c (y1 + a * y2 + b * y3 - s1) (a * y1 + y2 + c * y3 - s2)
      (b * y1 + c * y2 + y3 - s3) = adj a b c s1 s2 s3 -
      (2 * (s1 * y1 + s2 * y2 + s3 * y3) -
      (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + 2 * a * y1 * y2 + 2 * b * y1 * y3 + 2 * c * y2 * y3)) *
        dt a b c := by
    unfold adj dt; ring
  linarith

/-- equality in `tangent` when `B y = s` -/
theorem tangent_eq (a b c y1 y2 y3 : ℝ) (hd : 0 < dt a b c) :
    adj a b c (y1 + a * y2 + b * y3) (a * y1 + y2 + c * y3) (b * y1 + c * y2 + y3) / dt a b c =
      y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + 2 * a * y1 * y2 + 2 * b * y1 * y3 + 2 * c * y2 * y3 := by
  rw [div_eq_iff hd.ne']
  unfold adj dt; ring

/-- `w_1 - 1` in terms of the first column of `T - Sigma` -/
theorem w1_sub_one (a b c p q : ℝ) (hd : 0 < dt a b c) :
    adj a b c 1 p q / dt a b c - 1 =
      ((a - p) ^ 2 * (1 - b ^ 2) + (b - q) ^ 2 * (1 - a ^ 2) +
        2 * (a - p) * (b - q) * (a * b - c)) / dt a b c := by
  rw [div_sub_one hd.ne']
  congr 1
  unfold adj dt; ring

/-- the determinant when the first column is that of Sigma; `c = r` and `c = 2pq - r` tie -/
theorem dt_factor (p q r c : ℝ) :
    dt p q c - dt p q r = -(c - r) * (c - (2 * p * q - r)) := by
  unfold dt; ring

theorem two_points (p q r c : ℝ) (h : dt p q c = dt p q r) : c = r ∨ c = 2 * p * q - r := by
  have h1 := dt_factor p q r c
  rw [h, sub_self] at h1
  have h2 : (c - r) * (c - (2 * p * q - r)) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · left; linarith
  · right; linarith

/-- If the second derivative of `H` at `x0` is positive definite on the subspace `W`, then near `x0`
the function lies above its tangents in the directions of `W`. -/
theorem loc_convex {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (H : F → ℝ) (x0 : F)
    (hH : ContDiffAt ℝ 2 H x0) (W : Submodule ℝ F) (κ : ℝ) (hκ : 0 < κ)
    (hpos : ∀ w ∈ W, κ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) x0 w w) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ Metric.ball x0 ρ, ∀ y ∈ Metric.ball x0 ρ, y - x ∈ W →
      H x + fderiv ℝ H x (y - x) ≤ H y := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ H) x0 := hH.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ H)) x0 := h1.fderiv_right (by norm_num)
  have h3 : ∀ᶠ z in 𝓝 x0, ‖fderiv ℝ (fderiv ℝ H) z - fderiv ℝ (fderiv ℝ H) x0‖ < κ := by
    have := Metric.tendsto_nhds.1 h2.continuousAt κ hκ
    simpa only [dist_eq_norm] using this
  have h4 : ∀ᶠ z in 𝓝 x0, DifferentiableAt ℝ H z := by
    filter_upwards [hH.eventually (by first | simp | decide | norm_num)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h5 : ∀ᶠ z in 𝓝 x0, DifferentiableAt ℝ (fderiv ℝ H) z := by
    filter_upwards [h1.eventually (by first | simp | decide | norm_num)] with z hz
    exact hz.differentiableAt (by norm_num)
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and (h4.and h5))
  refine ⟨ρ, hρ, fun x hx y hy hW => ?_⟩
  set Δ := y - x with hΔ
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • Δ ∈ Metric.ball x0 ρ := by
    intro t ht
    have := (convex_ball x0 ρ) hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
    have he : x + t • Δ = (1 - t) • x + t • y := by
      rw [hΔ, smul_sub, sub_smul, one_smul]; abel
    rw [he]; exact this
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • Δ) Δ t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const Δ).const_add x
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => H (x + t • Δ))
      (fderiv ℝ H (x + t • Δ) Δ) t := by
    intro t ht
    exact ((hb _ (hmem t ht)).2.1.hasFDerivAt).comp_hasDerivAt t (hline t)
  have hφ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => fderiv ℝ H (x + t • Δ) Δ)
      (fderiv ℝ (fderiv ℝ H) (x + t • Δ) Δ Δ) t := by
    intro t ht
    have h6 := ((hb _ (hmem t ht)).2.2.hasFDerivAt).comp_hasDerivAt t (hline t)
    have h7 := h6.clm_apply (hasDerivAt_const t Δ)
    simpa using h7
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ fderiv ℝ (fderiv ℝ H) (x + t • Δ) Δ Δ := by
    intro t ht
    have h6 := (hb _ (hmem t ht)).1.le
    have h7 := hpos Δ hW
    set L := fderiv ℝ (fderiv ℝ H) (x + t • Δ) - fderiv ℝ (fderiv ℝ H) x0 with hL
    have h8 : |L Δ Δ| ≤ κ * ‖Δ‖ ^ 2 := by
      calc |L Δ Δ| = ‖L Δ Δ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖L‖ * ‖Δ‖ * ‖Δ‖ := L.le_opNorm₂ Δ Δ
        _ ≤ κ * ‖Δ‖ * ‖Δ‖ := by gcongr
        _ = κ * ‖Δ‖ ^ 2 := by ring
    have h9 : L Δ Δ = fderiv ℝ (fderiv ℝ H) (x + t • Δ) Δ Δ -
        fderiv ℝ (fderiv ℝ H) x0 Δ Δ := by rw [hL]; rfl
    have h10 := (abs_le.1 h8).1
    linarith
  obtain ⟨ξ, hξ, e1⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => H (x + t • Δ))
    (fun t => fderiv ℝ H (x + t • Δ) Δ) zero_lt_one
    (fun t ht => (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht => hφ t (Set.Ioo_subset_Icc_self ht))
  have hsub : Set.Icc (0 : ℝ) ξ ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right hξ.2.le
  obtain ⟨η, hη, e2⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => fderiv ℝ H (x + t • Δ) Δ)
    (fun t => fderiv ℝ (fderiv ℝ H) (x + t • Δ) Δ Δ) hξ.1
    (fun t ht => (hφ' t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hφ' t (hsub (Set.Ioo_subset_Icc_self ht)))
  have h11 := hnn η (hsub (Set.Ioo_subset_Icc_self hη))
  try simp only at e1 e2
  rw [e2] at h11
  have h12 : 0 ≤ fderiv ℝ H (x + ξ • Δ) Δ - fderiv ℝ H (x + (0 : ℝ) • Δ) Δ := by
    have h13 : 0 < ξ - 0 := by linarith [hξ.1]
    have := mul_nonneg h11 h13.le
    rwa [div_mul_cancel₀ _ h13.ne'] at this
  have h14 : x + (1 : ℝ) • Δ = y := by rw [hΔ, one_smul]; abel
  rw [zero_smul, add_zero] at h12 e1
  rw [h14, sub_zero, div_one] at e1
  linarith

theorem TR_split (p q r d1 d2 d3 a b c : ℝ) :
    (1 - a ^ 2) * TR p q r d1 d2 d3 a b c =
      QS p q r d1 d2 d3 (a * c - b) (a * b - c) (1 - a ^ 2) +
        dt a b c * (QS p q r d1 d2 d3 1 (-a) 0 + (1 - a ^ 2) * QS p q r d1 d2 d3 0 1 0) := by
  unfold TR QS trS adj dt; ring

theorem TR_ge (p q r d1 d2 d3 a b c η : ℝ) (ha : a ^ 2 < 1) (hd : 0 < dt a b c)
    (hV : ∀ g1 g2 g3 : ℝ, η * (g1 ^ 2 + g2 ^ 2 + g3 ^ 2) ≤ QS p q r d1 d2 d3 g1 g2 g3) :
    η * (3 - a ^ 2 - b ^ 2 - c ^ 2) ≤ TR p q r d1 d2 d3 a b c := by
  have h1 : 0 < 1 - a ^ 2 := by linarith
  have e1 := hV (a * c - b) (a * b - c) (1 - a ^ 2)
  have e2 := mul_le_mul_of_nonneg_left (hV 1 (-a) 0) hd.le
  have e3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hV 0 1 0) h1.le) hd.le
  have key : (1 - a ^ 2) * (η * (3 - a ^ 2 - b ^ 2 - c ^ 2)) =
      η * ((a * c - b) ^ 2 + (a * b - c) ^ 2 + (1 - a ^ 2) ^ 2) +
        dt a b c * (η * (1 ^ 2 + (-a) ^ 2 + 0 ^ 2)) +
        dt a b c * ((1 - a ^ 2) * (η * (0 ^ 2 + 1 ^ 2 + 0 ^ 2))) := by
    unfold dt; ring
  have h2 : (1 - a ^ 2) * (η * (3 - a ^ 2 - b ^ 2 - c ^ 2)) ≤
      (1 - a ^ 2) * TR p q r d1 d2 d3 a b c := by
    rw [key, TR_split, mul_add]
    linarith
  exact le_of_mul_le_mul_left h2 h1

theorem FF_split (p q r d1 d2 d3 a b c M : ℝ) (hd : 0 < dt a b c) :
    FF p q r d1 d2 d3 a b c =
      (d1 - M) * (((a - p) ^ 2 * (1 - b ^ 2) + (b - q) ^ 2 * (1 - a ^ 2) +
        2 * (a - p) * (b - q) * (a * b - c)) / dt a b c) + FF p q r M d2 d3 a b c := by
  rw [← w1_sub_one a b c p q hd]
  unfold FF TR
  field_simp
  ring

/-- the value at `d1 = infinity`, for a matrix with the first column of `Sigma` -/
theorem FF_line (p q r d2 d3 c : ℝ) (hc : 0 < dt p q c)
    (hlim : d2 * (1 - p ^ 2) + d3 * (1 - q ^ 2) = -1) :
    FF p q r 0 d2 d3 p q c =
      Real.log (dt p q c) + dt p q r / dt p q c - 1 - Real.log (dt p q r) := by
  have h : TR p q r 0 d2 d3 p q c - (0 + d2 + d3 + 3) * dt p q c =
      dt p q r - dt p q c := by
    have h1 : TR p q r 0 d2 d3 p q c - (0 + d2 + d3 + 3) * dt p q c - (dt p q r - dt p q c) =
        (d2 * (1 - p ^ 2) + d3 * (1 - q ^ 2) + 1) * (c - r) ^ 2 := by
      unfold TR trS adj dt; ring
    rw [hlim] at h1
    linarith
  have h2 : TR p q r 0 d2 d3 p q c / dt p q c - (0 + d2 + d3 + 3) =
      dt p q r / dt p q c - 1 := by
    field_simp
    linarith
  unfold FF
  rw [h2]; ring

theorem dt_le_one (a b c : ℝ) (ha : a ^ 2 < 1) : dt a b c ≤ 1 := by
  unfold dt
  nlinarith [sq_nonneg (a * b - c), sq_nonneg a, sq_nonneg b, mul_nonneg (sub_nonneg.2 ha.le) (sq_nonneg b)]

/-- one matrix with `F ≤ 0`: the determinant is bounded below, the first column is near that of Sigma -/
theorem far_pt (p q r M η δ B d1 d2 d3 a b c : ℝ) (ha : a ^ 2 < 1) (hb : b ^ 2 < 1)
    (hc : c ^ 2 < 1) (hD : 0 < dt a b c) (hη : 0 < η) (hδ : 0 < δ)
    (h1 : M + d2 + d3 + 3 + Real.log (dt p q r) ≤ B)
    (h2 : ∀ g1 g2 g3 : ℝ, η * (g1 ^ 2 + g2 ^ 2 + g3 ^ 2) ≤ QS p q r M d2 d3 g1 g2 g3)
    (h3 : M ≤ d1)
    (hco : η * ((3 - a ^ 2 - b ^ 2 - c ^ 2) / dt a b c) + Real.log (dt a b c) ≤ B →
      δ ≤ dt a b c)
    (hF : FF p q r d1 d2 d3 a b c ≤ 0) : δ ≤ dt a b c ∧
      (d1 - M) * ((a - p) ^ 2 * δ) ≤ B - Real.log δ ∧
      (d1 - M) * ((b - q) ^ 2 * δ) ≤ B - Real.log δ := by
  have hW := W_nonneg a b c (a - p) (b - q) ha hD
  have hs := FF_split p q r d1 d2 d3 a b c M hD
  have hf := hF
  have hw := W_lower a b c (a - p) (b - q) ha hb hD
  have htr := TR_ge p q r M d2 d3 a b c η ha hD h2
  set D := dt a b c with hDdef
  set w := (a - p) ^ 2 * (1 - b ^ 2) + (b - q) ^ 2 * (1 - a ^ 2) +
    2 * (a - p) * (b - q) * (a * b - c) with hw0
  have hw1 : 0 ≤ (d1 - M) * (w / D) :=
    mul_nonneg (by linarith) (div_nonneg hW hD.le)
  have hdiv : η * ((3 - a ^ 2 - b ^ 2 - c ^ 2) / D) ≤
      TR p q r M d2 d3 a b c / D := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right htr hD.le
  have hFM : FF p q r M d2 d3 a b c =
      TR p q r M d2 d3 a b c / D - (M + d2 + d3 + 3) +
        Real.log D - Real.log (dt p q r) := rfl
  have hδD : δ ≤ D := by
    refine hco ?_
    change η * ((3 - a ^ 2 - b ^ 2 - c ^ 2) / D) + Real.log D ≤ B
    linarith
  have he2 : 0 ≤ η * ((3 - a ^ 2 - b ^ 2 - c ^ 2) / D) :=
    mul_nonneg hη.le (div_nonneg (by linarith [ha, hb, hc]) hD.le)
  have hlog : Real.log δ ≤ Real.log D := Real.log_le_log hδ hδD
  have hup : (d1 - M) * (w / D) ≤ B - Real.log δ := by linarith
  have hD1 : D ≤ 1 := dt_le_one a b c ha
  have hwD : w ≤ w / D := by
    rw [le_div_iff₀ hD]
    exact mul_le_of_le_one_right hW hD1
  have hq : 0 ≤ d1 - M := by linarith
  refine ⟨hδD, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hq) hup
    exact ((mul_le_mul_of_nonneg_left hδD (sq_nonneg _)).trans hw.1).trans hwD
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hq) hup
    exact ((mul_le_mul_of_nonneg_left hδD (sq_nonneg _)).trans hw.2).trans hwD

/-- a square that stays bounded after multiplication by `d1 → ∞` tends to `0` -/
theorem sq_lim (M δ K x0 : ℝ) (d1 x : ℕ → ℝ) (hδ : 0 < δ) (hd1 : Tendsto d1 atTop atTop)
    (hx : ∀ᶠ n in atTop, (d1 n - M) * ((x n - x0) ^ 2 * δ) ≤ K) : Tendsto x atTop (𝓝 x0) := by
  have hinf : Tendsto (fun n => (d1 n - M) * δ) atTop atTop :=
    by
    have h := (tendsto_atTop_add_const_right atTop (-M) hd1).atTop_mul_const hδ
    simpa [sub_eq_add_neg] using h
  have h0 : Tendsto (fun n => (K) / ((d1 n - M) * δ)) atTop (𝓝 0) :=
    hinf.const_div_atTop _
  have h1 : Tendsto (fun n => (x n - x0) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) ?_ h0
    filter_upwards [hx, hinf.eventually_gt_atTop 0] with n h2 h3
    rw [le_div_iff₀ h3]
    linarith
  have h2 : Tendsto (fun n => |x n - x0|) atTop (𝓝 0) := by
    have := h1.sqrt
    simpa [Real.sqrt_sq_eq_abs] using this
  have h3 := (tendsto_zero_iff_abs_tendsto_zero _).2 h2
  simpa using h3.add_const x0

theorem dt_tend (a b c : ℕ → ℝ) (A B C : ℝ) (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (hc : Tendsto c atTop (𝓝 C)) :
    Tendsto (fun n => dt (a n) (b n) (c n)) atTop (𝓝 (dt A B C)) := by
  unfold dt
  exact (((tendsto_const_nhds.add (((ha.const_mul 2).mul hb).mul hc)).sub (ha.pow 2)).sub
    (hb.pow 2)).sub (hc.pow 2)

theorem adj_tend (a b c : ℕ → ℝ) (A B C z1 z2 z3 : ℝ) (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (hc : Tendsto c atTop (𝓝 C)) :
    Tendsto (fun n => adj (a n) (b n) (c n) z1 z2 z3) atTop (𝓝 (adj A B C z1 z2 z3)) := by
  unfold adj
  exact (((((((hc.pow 2).const_sub 1).const_mul (z1 ^ 2)).add
    (((hb.pow 2).const_sub 1).const_mul (z2 ^ 2))).add
    (((ha.pow 2).const_sub 1).const_mul (z3 ^ 2))).add
    (((hb.mul hc).sub ha).const_mul (2 * z1 * z2))).add
    (((ha.mul hc).sub hb).const_mul (2 * z1 * z3))).add
    (((ha.mul hb).sub hc).const_mul (2 * z2 * z3))

theorem trS_tend (p q r : ℝ) (a b c : ℕ → ℝ) (A B C : ℝ) (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (hc : Tendsto c atTop (𝓝 C)) :
    Tendsto (fun n => trS p q r (a n) (b n) (c n)) atTop (𝓝 (trS p q r A B C)) := by
  unfold trS
  exact (((((ha.pow 2).const_sub 3).sub (hb.pow 2)).sub (hc.pow 2)).add
    (((hb.mul hc).sub ha).const_mul (2 * p))).add
    (((ha.mul hc).sub hb).const_mul (2 * q)) |>.add
    (((ha.mul hb).sub hc).const_mul (2 * r))

theorem FF_tend (p q r D2 D3 A B C : ℝ) (d2 d3 a b c : ℕ → ℝ) (h2 : Tendsto d2 atTop (𝓝 D2))
    (h3 : Tendsto d3 atTop (𝓝 D3)) (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hc : Tendsto c atTop (𝓝 C)) (hd : 0 < dt A B C) :
    Tendsto (fun n => FF p q r 0 (d2 n) (d3 n) (a n) (b n) (c n)) atTop
      (𝓝 (FF p q r 0 D2 D3 A B C)) := by
  have hdt := dt_tend a b c A B C ha hb hc
  have hTR : Tendsto (fun n => TR p q r 0 (d2 n) (d3 n) (a n) (b n) (c n)) atTop
      (𝓝 (TR p q r 0 D2 D3 A B C)) := by
    unfold TR
    exact ((((adj_tend a b c A B C 1 p q ha hb hc).const_mul 0).add
      (h2.mul (adj_tend a b c A B C p 1 r ha hb hc))).add
      (h3.mul (adj_tend a b c A B C q r 1 ha hb hc))).add (trS_tend p q r a b c A B C ha hb hc)
  have hdd : Tendsto (fun n => 0 + d2 n + d3 n + 3) atTop (𝓝 (0 + D2 + D3 + 3)) :=
    ((h2.const_add 0).add h3).add_const 3
  unfold FF
  exact (((hTR.div hdt hd.ne').sub hdd).add (hdt.log hd.ne')).sub_const _

theorem FF_zero_le (p q r d1 d2 d3 a b c : ℝ) (h1 : 0 ≤ d1) (ha : a ^ 2 < 1)
    (hD : 0 < dt a b c) : FF p q r 0 d2 d3 a b c ≤ FF p q r d1 d2 d3 a b c := by
  have hs := FF_split p q r d1 d2 d3 a b c 0 hD
  rw [sub_zero] at hs
  have h2 := mul_nonneg h1 (div_nonneg (W_nonneg a b c (a - p) (b - q) ha hD) hD.le)
  linarith

/-- T4: matrices with `F <= 0` accumulate only at `Sigma` and at `T0`. -/
theorem far_field (p q r d2o d3o M η : ℝ) (hSg : 0 < dt p q r)
    (hlim : d2o * (1 - p ^ 2) + d3o * (1 - q ^ 2) = -1)
    (d1 d2 d3 a b c : ℕ → ℝ) (hd1 : Tendsto d1 atTop atTop) (hd2 : Tendsto d2 atTop (𝓝 d2o))
    (hd3 : Tendsto d3 atTop (𝓝 d3o))
    (ha : ∀ n, a n ^ 2 < 1) (hb : ∀ n, b n ^ 2 < 1) (hc : ∀ n, c n ^ 2 < 1)
    (hT : ∀ n, 0 < dt (a n) (b n) (c n)) (hη : 0 < η)
    (hV : ∀ᶠ n in atTop, ∀ g1 g2 g3 : ℝ,
      η * (g1 ^ 2 + g2 ^ 2 + g3 ^ 2) ≤ QS p q r M (d2 n) (d3 n) g1 g2 g3)
    (hF : ∀ n, FF p q r (d1 n) (d2 n) (d3 n) (a n) (b n) (c n) ≤ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 p) ∧ Tendsto (b ∘ φ) atTop (𝓝 q) ∧
      (Tendsto (c ∘ φ) atTop (𝓝 r) ∨ Tendsto (c ∘ φ) atTop (𝓝 (2 * p * q - r))) := by
  have hbd : ∀ᶠ n in atTop, M + d2 n + d3 n + 3 + Real.log (dt p q r) ≤
      M + d2o + d3o + 4 + Real.log (dt p q r) := by
    have h1 := (hd2.add hd3).eventually_lt_const (show d2o + d3o < d2o + d3o + 1 by linarith)
    filter_upwards [h1] with n hn
    linarith
  obtain ⟨δ, hδ, hco⟩ := coercive η (M + d2o + d3o + 4 + Real.log (dt p q r)) hη
  have hmain := (hbd.and (hV.and (hd1.eventually_ge_atTop M))).mono fun n h =>
    far_pt p q r M η δ _ (d1 n) (d2 n) (d3 n) (a n) (b n) (c n) (ha n) (hb n) (hc n) (hT n) hη hδ
      h.1 h.2.1 h.2.2 (hco (a n) (b n) (c n) (ha n).le (hb n).le (hc n).le (hT n)) (hF n)
  have hA := sq_lim M δ _ p d1 a hδ hd1 (hmain.mono fun n h => h.2.1)
  have hBq := sq_lim M δ _ q d1 b hδ hd1 (hmain.mono fun n h => h.2.2)
  have hcI : ∀ n, c n ∈ Set.Icc (-1 : ℝ) 1 := fun n => by
    have := abs_le.1 ((sq_le_one_iff_abs_le_one (c n)).1 (hc n).le)
    exact ⟨this.1, this.2⟩
  obtain ⟨c0, _, φ, hφ, hc0⟩ := isCompact_Icc.tendsto_subseq hcI
  have hφt := hφ.tendsto_atTop
  have hA' := hA.comp hφt
  have hB' := hBq.comp hφt
  have hdt := dt_tend (a ∘ φ) (b ∘ φ) (c ∘ φ) p q c0 hA' hB' hc0
  have hdpos : 0 < dt p q c0 :=
    lt_of_lt_of_le hδ (ge_of_tendsto hdt ((hφt.eventually hmain).mono fun n h => h.1))
  have hFF := FF_tend p q r d2o d3o p q c0 (d2 ∘ φ) (d3 ∘ φ) (a ∘ φ) (b ∘ φ) (c ∘ φ)
    (hd2.comp hφt) (hd3.comp hφt) hA' hB' hc0 hdpos
  have hle : FF p q r 0 d2o d3o p q c0 ≤ 0 :=
    le_of_tendsto hFF ((hφt.eventually (hd1.eventually_ge_atTop 0)).mono fun n hn =>
      (FF_zero_le p q r (d1 (φ n)) (d2 (φ n)) (d3 (φ n)) (a (φ n)) (b (φ n)) (c (φ n)) hn
        (ha (φ n)) (hT (φ n))).trans (hF (φ n)))
  rw [FF_line p q r d2o d3o c0 hdpos hlim] at hle
  have h1d := one_dim (dt p q r) (dt p q c0) hSg hdpos
  have heq := h1d.2 (by linarith [h1d.1])
  refine ⟨φ, hφ, hA', hB', ?_⟩
  rcases two_points p q r c0 heq with h | h
  · left; rw [← h]; exact hc0
  · right; rw [← h]; exact hc0

/-- On the plane `l = 0` the form of `S` is diagonal when `d2 = -θ/(1-p^2)`, `d3 = -(1-θ)/(1-q^2)`. -/
theorem QS_formula (p q r θ M e2 e3 l y z : ℝ) (hp : 0 < 1 - p ^ 2) (hq : 0 < 1 - q ^ 2) :
    QS p q r M (-θ / (1 - p ^ 2) + e2) (-(1 - θ) / (1 - q ^ 2) + e3) (l - p * y - q * z) y z =
      dt p q r * ((1 - θ) / (1 - q ^ 2) * y ^ 2 + θ / (1 - p ^ 2) * z ^ 2) +
      e2 * ((1 - p ^ 2) * y + (r - p * q) * z) ^ 2 +
      e3 * ((r - p * q) * y + (1 - q ^ 2) * z) ^ 2 +
      2 * l * ((-θ / (1 - p ^ 2) + e2) * p * ((1 - p ^ 2) * y + (r - p * q) * z) +
        (-(1 - θ) / (1 - q ^ 2) + e3) * q * ((r - p * q) * y + (1 - q ^ 2) * z)) +
      l ^ 2 * (1 + M + (-θ / (1 - p ^ 2) + e2) * p ^ 2 + (-(1 - θ) / (1 - q ^ 2) + e3) * q ^ 2) := by
  have h1 := hp.ne'
  have h2 := hq.ne'
  unfold QS dt
  field_simp
  ring

theorem QS_sq (A B y z : ℝ) (hA : A ^ 2 ≤ 1) (hB : B ^ 2 ≤ 1) :
    (A * y + B * z) ^ 2 ≤ 2 * (y ^ 2 + z ^ 2) := by
  have h1 : A ^ 2 * y ^ 2 ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg y)
  have h2 : B ^ 2 * z ^ 2 ≤ 1 * z ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg z)
  have h3 := sq_nonneg (A * y - B * z)
  have h4 : (A * y + B * z) ^ 2 =
      2 * (A ^ 2 * y ^ 2) + 2 * (B ^ 2 * z ^ 2) - (A * y - B * z) ^ 2 := by ring
  rw [h4]
  linarith

theorem QS_cross (κ K l d s w : ℝ) (hκ : 0 < κ) (hd : |d| ≤ K) (hs : s ^ 2 ≤ 1) :
    -(κ / 16 * w ^ 2 + 16 * K ^ 2 / κ * l ^ 2) ≤ 2 * l * (d * s * w) := by
  have h4 : d ^ 2 ≤ K ^ 2 := sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2
  have h3 : (d * s) ^ 2 ≤ K ^ 2 := by
    calc (d * s) ^ 2 = d ^ 2 * s ^ 2 := by ring
      _ ≤ d ^ 2 * 1 := mul_le_mul_of_nonneg_left hs (sq_nonneg d)
      _ ≤ K ^ 2 := by linarith
  have h5 : 0 ≤ (κ * w + 16 * (d * s) * l) ^ 2 := sq_nonneg _
  have h6 : (d * s) ^ 2 * l ^ 2 ≤ K ^ 2 * l ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg l)
  have h7 : 0 ≤ (κ * w ^ 2 + 32 * (d * s) * l * w) * κ + 256 * (K ^ 2 * l ^ 2) := by
    have h10 : (κ * w ^ 2 + 32 * (d * s) * l * w) * κ + 256 * (K ^ 2 * l ^ 2) =
        (κ * w + 16 * (d * s) * l) ^ 2 + 256 * (K ^ 2 * l ^ 2 - (d * s) ^ 2 * l ^ 2) := by ring
    rw [h10]
    linarith
  have h8 : κ / 16 * w ^ 2 + 16 * K ^ 2 / κ * l ^ 2 + 2 * l * (d * s * w) =
      ((κ * w ^ 2 + 32 * (d * s) * l * w) * κ + 256 * (K ^ 2 * l ^ 2)) / (16 * κ) := by
    field_simp
    ring
  have h9 : 0 ≤ κ / 16 * w ^ 2 + 16 * K ^ 2 / κ * l ^ 2 + 2 * l * (d * s * w) := by
    rw [h8]; exact div_nonneg h7 (by positivity)
  linarith

theorem QS_dl (K d s : ℝ) (hK : 0 < K) (hd : |d| ≤ K) (hs : s ^ 2 ≤ 1) : -K ≤ d * s ^ 2 := by
  have h3 : -K * s ^ 2 ≤ d * s ^ 2 := mul_le_mul_of_nonneg_right (abs_le.1 hd).1 (sq_nonneg s)
  have h4 : K * s ^ 2 ≤ K * 1 := mul_le_mul_of_nonneg_left hs hK.le
  linarith

theorem QS_g1 (p q l g1 g2 g3 : ℝ) (hp2 : p ^ 2 ≤ 1) (hq2 : q ^ 2 ≤ 1)
    (hl : l = g1 + p * g2 + q * g3) : g1 ^ 2 ≤ 3 * l ^ 2 + 3 * (g2 ^ 2 + g3 ^ 2) := by
  have h1 : p ^ 2 * g2 ^ 2 ≤ 1 * g2 ^ 2 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg g2)
  have h2 : q ^ 2 * g3 ^ 2 ≤ 1 * g3 ^ 2 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg g3)
  have h3 : g1 ^ 2 = 3 * l ^ 2 + 3 * (p ^ 2 * g2 ^ 2) + 3 * (q ^ 2 * g3 ^ 2) -
      (l + p * g2) ^ 2 - (l + q * g3) ^ 2 - (p * g2 - q * g3) ^ 2 := by rw [hl]; ring
  have h4 := sq_nonneg (l + p * g2)
  have h5 := sq_nonneg (l + q * g3)
  have h6 := sq_nonneg (p * g2 - q * g3)
  rw [h3]
  linarith

theorem QS_core (p q κ K d2 d3 e2 e3 l g1 g2 g3 u v X : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hK : 0 < K) (hp2 : p ^ 2 ≤ 1) (hq2 : q ^ 2 ≤ 1) (hD2 : |d2| ≤ K) (hD3 : |d3| ≤ K)
    (he2 : |e2| ≤ κ / 16) (he3 : |e3| ≤ κ / 16)
    (hu2 : u ^ 2 ≤ 2 * (g2 ^ 2 + g3 ^ 2)) (hv2 : v ^ 2 ≤ 2 * (g2 ^ 2 + g3 ^ 2))
    (hl : l = g1 + p * g2 + q * g3) (hN : κ * (g2 ^ 2 + g3 ^ 2) ≤ X) :
    κ / 8 * (g1 ^ 2 + g2 ^ 2 + g3 ^ 2) ≤
      X + e2 * u ^ 2 + e3 * v ^ 2 + 2 * l * (d2 * p * u + d3 * q * v) +
        l ^ 2 * (1 + (2 * K + 32 * K ^ 2 / κ) + d2 * p ^ 2 + d3 * q ^ 2) := by
  have hb2 : -(κ / 16) * u ^ 2 ≤ e2 * u ^ 2 :=
    mul_le_mul_of_nonneg_right (abs_le.1 he2).1 (sq_nonneg _)
  have hb3 : -(κ / 16) * v ^ 2 ≤ e3 * v ^ 2 :=
    mul_le_mul_of_nonneg_right (abs_le.1 he3).1 (sq_nonneg _)
  have c2 := QS_cross κ K l d2 p u hκ hD2 hp2
  have c3 := QS_cross κ K l d3 q v hκ hD3 hq2
  have hl2 : l ^ 2 * (1 + 32 * K ^ 2 / κ) ≤
      l ^ 2 * (1 + (2 * K + 32 * K ^ 2 / κ) + d2 * p ^ 2 + d3 * q ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    linarith [QS_dl K d2 p hK hD2 hp2, QS_dl K d3 q hK hD3 hq2]
  have hsplit : l ^ 2 * (1 + 32 * K ^ 2 / κ) = l ^ 2 + 2 * (16 * K ^ 2 / κ * l ^ 2) := by ring
  have hg := QS_g1 p q l g1 g2 g3 hp2 hq2 hl
  have hg' : κ / 8 * (g1 ^ 2 + g2 ^ 2 + g3 ^ 2) ≤
      κ / 8 * (3 * l ^ 2 + 4 * (g2 ^ 2 + g3 ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hg2 : κ / 8 * (3 * l ^ 2 + 4 * (g2 ^ 2 + g3 ^ 2)) =
      3 / 8 * (κ * l ^ 2) + 1 / 2 * (κ * (g2 ^ 2 + g3 ^ 2)) := by ring
  have hκl : κ * l ^ 2 ≤ 1 * l ^ 2 := mul_le_mul_of_nonneg_right hκ1 (sq_nonneg l)
  have hku : κ * u ^ 2 ≤ κ * (2 * (g2 ^ 2 + g3 ^ 2)) := mul_le_mul_of_nonneg_left hu2 hκ.le
  have hkv : κ * v ^ 2 ≤ κ * (2 * (g2 ^ 2 + g3 ^ 2)) := mul_le_mul_of_nonneg_left hv2 hκ.le
  have hku' : κ * (2 * (g2 ^ 2 + g3 ^ 2)) = 2 * (κ * (g2 ^ 2 + g3 ^ 2)) := by ring
  have hbu : -(κ / 16) * u ^ 2 = -(1 / 16) * (κ * u ^ 2) := by ring
  have hbv : -(κ / 16) * v ^ 2 = -(1 / 16) * (κ * v ^ 2) := by ring
  have hcu : κ / 16 * u ^ 2 = 1 / 16 * (κ * u ^ 2) := by ring
  have hcv : κ / 16 * v ^ 2 = 1 / 16 * (κ * v ^ 2) := by ring
  have hl0 := sq_nonneg l
  have hexp : 2 * l * (d2 * p * u + d3 * q * v) = 2 * l * (d2 * p * u) + 2 * l * (d3 * q * v) := by
    ring
  rw [hku'] at hku hkv
  rw [hbu] at hb2
  rw [hbv] at hb3
  rw [hcu] at c2
  rw [hcv] at c3
  rw [hsplit] at hl2
  rw [hg2] at hg'
  rw [hexp]
  generalize l ^ 2 * (1 + (2 * K + 32 * K ^ 2 / κ) + d2 * p ^ 2 + d3 * q ^ 2) = Y1 at *
  generalize 16 * K ^ 2 / κ * l ^ 2 = Y2 at *
  generalize 2 * l * (d2 * p * u) = Y3 at *
  generalize 2 * l * (d3 * q * v) = Y4 at *
  generalize e2 * u ^ 2 = Y5 at *
  generalize e3 * v ^ 2 = Y6 at *
  generalize κ * (g2 ^ 2 + g3 ^ 2) = Y7 at *
  generalize κ * u ^ 2 = Y8 at *
  generalize κ * v ^ 2 = Y9 at *
  generalize κ * l ^ 2 = Y10 at *
  generalize l ^ 2 = Y11 at *
  generalize κ / 8 * (g1 ^ 2 + g2 ^ 2 + g3 ^ 2) = Y12 at *
  linarith

theorem QS_g0 (p q r : ℝ) (hq : 0 < 1 - q ^ 2) (hSg : 0 < dt p q r) :
    (r - p * q) ^ 2 ≤ 1 := by
  have h1 : dt p q r = (1 - p ^ 2) * (1 - q ^ 2) - (r - p * q) ^ 2 := by unfold dt; ring
  have h2 : (1 - p ^ 2) * (1 - q ^ 2) ≤ 1 * 1 :=
    mul_le_mul (by linarith [sq_nonneg p]) (by linarith [sq_nonneg q]) hq.le zero_le_one
  linarith

/-- hV: uniform lower bound for the form of `S`, `d1 = M` large and `(d2, d3)` near the limit. -/
theorem QS_lower (p q r θ : ℝ) (hp : 0 < 1 - p ^ 2) (hq : 0 < 1 - q ^ 2) (hSg : 0 < dt p q r)
    (h0 : 0 < θ) (h1 : θ < 1) : ∃ M η ε : ℝ, 0 < η ∧ 0 < ε ∧ ∀ d2 d3 : ℝ,
      |d2 - -θ / (1 - p ^ 2)| ≤ ε → |d3 - -(1 - θ) / (1 - q ^ 2)| ≤ ε →
      ∀ g1 g2 g3 : ℝ, η * (g1 ^ 2 + g2 ^ 2 + g3 ^ 2) ≤ QS p q r M d2 d3 g1 g2 g3 := by
  have k1p : 0 < dt p q r * ((1 - θ) / (1 - q ^ 2)) := mul_pos hSg (div_pos (by linarith) hq)
  have k2p : 0 < dt p q r * (θ / (1 - p ^ 2)) := mul_pos hSg (div_pos h0 hp)
  obtain ⟨κ, hκ, hκ1, hκa, hκb⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      κ ≤ dt p q r * ((1 - θ) / (1 - q ^ 2)) ∧ κ ≤ dt p q r * (θ / (1 - p ^ 2)) :=
    ⟨_, lt_min one_pos (lt_min k1p k2p), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨K, hK0, hKa, hKb⟩ : ∃ K : ℝ, 0 < K ∧ |-θ / (1 - p ^ 2)| + 1 ≤ K ∧
      |-(1 - θ) / (1 - q ^ 2)| + 1 ≤ K := by
    have a1 := abs_nonneg (-θ / (1 - p ^ 2))
    have a2 := abs_nonneg (-(1 - θ) / (1 - q ^ 2))
    exact ⟨|-θ / (1 - p ^ 2)| + |-(1 - θ) / (1 - q ^ 2)| + 1, by linarith, by linarith,
      by linarith⟩
  refine ⟨2 * K + 32 * K ^ 2 / κ, κ / 8, κ / 16, by linarith, by linarith, ?_⟩
  intro d2 d3 hd2 hd3 g1 g2 g3
  have hf := QS_formula p q r θ (2 * K + 32 * K ^ 2 / κ) (d2 - -θ / (1 - p ^ 2))
    (d3 - -(1 - θ) / (1 - q ^ 2)) (g1 + p * g2 + q * g3) g2 g3 hp hq
  have E1 : g1 + p * g2 + q * g3 - p * g2 - q * g3 = g1 := by ring
  rw [E1, add_sub_cancel (-θ / (1 - p ^ 2)) d2, add_sub_cancel (-(1 - θ) / (1 - q ^ 2)) d3] at hf
  rw [hf]
  have hg0 := QS_g0 p q r hq hSg
  have hp1 : (1 - p ^ 2) ^ 2 ≤ 1 := pow_le_one₀ hp.le (by linarith [sq_nonneg p])
  have hq1 : (1 - q ^ 2) ^ 2 ≤ 1 := pow_le_one₀ hq.le (by linarith [sq_nonneg q])
  have hN : κ * (g2 ^ 2 + g3 ^ 2) ≤
      dt p q r * ((1 - θ) / (1 - q ^ 2) * g2 ^ 2 + θ / (1 - p ^ 2) * g3 ^ 2) := by
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hκa (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hκb (sq_nonneg _))
  have hD2 : |d2| ≤ K := by
    have h3 := abs_add_le (-θ / (1 - p ^ 2)) (d2 - -θ / (1 - p ^ 2))
    rw [add_sub_cancel] at h3
    linarith
  have hD3 : |d3| ≤ K := by
    have h3 := abs_add_le (-(1 - θ) / (1 - q ^ 2)) (d3 - -(1 - θ) / (1 - q ^ 2))
    rw [add_sub_cancel] at h3
    linarith
  exact QS_core p q κ K d2 d3 _ _ _ g1 g2 g3 _ _ _ hκ hκ1 hK0 (by linarith) (by linarith) hD2 hD3
    hd2 hd3 (QS_sq _ _ _ _ hp1 hg0) (QS_sq _ _ _ _ hg0 hq1) rfl hN

/-- T2: `d1` cancels. `B = (a0,b0,c0)` has value `0`, `B y = s`, and `L` is the differential at `B` of
the function with `d1 = M`, applied to `T - B`; criticality of `B` is the hypothesis `hL`. -/
theorem cancel_d1 (p q r d1 d2 d3 M a0 b0 c0 a b c y1 y2 y3 L : ℝ) (hM : M ≤ d1)
    (ha : a ^ 2 < 1) (hT : 0 < dt a b c) (hB : 0 < dt a0 b0 c0)
    (e1 : y1 + a0 * y2 + b0 * y3 = 1) (e2 : a0 * y1 + y2 + c0 * y3 = p)
    (e3 : b0 * y1 + c0 * y2 + y3 = q)
    (h0 : FF p q r d1 d2 d3 a0 b0 c0 = 0)
    (hT3 : FF p q r M d2 d3 a0 b0 c0 + L ≤ FF p q r M d2 d3 a b c)
    (hL : L - (d1 - M) *
      (2 * (a - a0) * y1 * y2 + 2 * (b - b0) * y1 * y3 + 2 * (c - c0) * y2 * y3) = 0) :
    0 ≤ FF p q r d1 d2 d3 a b c := by
  have s1 := FF_split p q r d1 d2 d3 a b c M hT
  have s0 := FF_split p q r d1 d2 d3 a0 b0 c0 M hB
  rw [← w1_sub_one a b c p q hT] at s1
  rw [← w1_sub_one a0 b0 c0 p q hB] at s0
  have t0 := tangent_eq a0 b0 c0 y1 y2 y3 hB
  rw [e1, e2, e3] at t0
  have t1 := tangent a b c 1 p q y1 y2 y3 ha hT
  have hy : 1 * y1 + p * y2 + q * y3 = y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + 2 * a0 * y1 * y2 +
      2 * b0 * y1 * y3 + 2 * c0 * y2 * y3 := by
    rw [← e2, ← e3]
    have h1 : y1 = y1 * (y1 + a0 * y2 + b0 * y3) := by rw [e1, mul_one]
    linear_combination h1
  have hw : adj a0 b0 c0 1 p q / dt a0 b0 c0 -
      (2 * (a - a0) * y1 * y2 + 2 * (b - b0) * y1 * y3 + 2 * (c - c0) * y2 * y3) ≤
      adj a b c 1 p q / dt a b c := by
    rw [t0]
    linarith
  have hm := mul_le_mul_of_nonneg_left hw (sub_nonneg.2 hM)
  rw [s1]
  rw [s0] at h0
  linarith

/-- directional derivative of `dt` -/
noncomputable def dt1 (a b c x y z : ℝ) : ℝ :=
  2 * (b * c * x + a * c * y + a * b * z) - 2 * a * x - 2 * b * y - 2 * c * z

/-- half the second directional derivative of `dt` -/
noncomputable def dt2 (a b c x y z : ℝ) : ℝ :=
  2 * (a * y * z + b * x * z + c * x * y) - x ^ 2 - y ^ 2 - z ^ 2

noncomputable def adj1 (a b c s1 s2 s3 x y z : ℝ) : ℝ :=
  -2 * s1 ^ 2 * c * z - 2 * s2 ^ 2 * b * y - 2 * s3 ^ 2 * a * x +
    2 * s1 * s2 * (b * z + c * y - x) + 2 * s1 * s3 * (a * z + c * x - y) +
    2 * s2 * s3 * (a * y + b * x - z)

noncomputable def adj2 (s1 s2 s3 x y z : ℝ) : ℝ :=
  -s1 ^ 2 * z ^ 2 - s2 ^ 2 * y ^ 2 - s3 ^ 2 * x ^ 2 +
    2 * s1 * s2 * (y * z) + 2 * s1 * s3 * (x * z) + 2 * s2 * s3 * (x * y)

/-- directional derivative of `TR` -/
noncomputable def TR1 (p q r d1 d2 d3 a b c x y z : ℝ) : ℝ :=
  d1 * adj1 a b c 1 p q x y z + d2 * adj1 a b c p 1 r x y z + d3 * adj1 a b c q r 1 x y z +
    (-2 * a * x - 2 * b * y - 2 * c * z + 2 * p * (b * z + c * y - x) +
      2 * q * (a * z + c * x - y) + 2 * r * (a * y + b * x - z))

/-- half the second directional derivative of `TR` -/
noncomputable def TR2 (p q r d1 d2 d3 x y z : ℝ) : ℝ :=
  d1 * adj2 1 p q x y z + d2 * adj2 p 1 r x y z + d3 * adj2 q r 1 x y z +
    (-x ^ 2 - y ^ 2 - z ^ 2 + 2 * p * (y * z) + 2 * q * (x * z) + 2 * r * (x * y))

/-- directional derivative of `FF` in `(a,b,c)` -/
noncomputable def GR (p q r d1 d2 d3 a b c x y z : ℝ) : ℝ :=
  (TR1 p q r d1 d2 d3 a b c x y z * dt a b c - TR p q r d1 d2 d3 a b c * dt1 a b c x y z) /
    (dt a b c * dt a b c) + dt1 a b c x y z / dt a b c

theorem cubic_deriv (n0 n1 n2 n3 t : ℝ) :
    HasDerivAt (fun s : ℝ => n0 + s * (n1 + s * (n2 + s * n3)))
      (n1 + 2 * t * n2 + 3 * t ^ 2 * n3) t := by
  have h3 : HasDerivAt (fun s : ℝ => n2 + s * n3) n3 t := by
    have h := ((hasDerivAt_id' t).mul_const n3).const_add n2
    exact h.congr_deriv (one_mul n3)
  have h2 : HasDerivAt (fun s : ℝ => n1 + s * (n2 + s * n3))
      (1 * (n2 + t * n3) + t * n3) t :=
    ((hasDerivAt_id' t).mul h3).const_add n1
  have h1 : HasDerivAt (fun s : ℝ => n0 + s * (n1 + s * (n2 + s * n3)))
      (1 * (n1 + t * (n2 + t * n3)) + t * (1 * (n2 + t * n3) + t * n3)) t :=
    ((hasDerivAt_id' t).mul h2).const_add n0
  exact h1.congr_deriv (by ring)

theorem dt_deriv (a b c x y z t : ℝ) :
    HasDerivAt (fun s : ℝ => dt (a + s * x) (b + s * y) (c + s * z))
      (dt1 (a + t * x) (b + t * y) (c + t * z) x y z) t := by
  have h := cubic_deriv (dt a b c) (dt1 a b c x y z) (dt2 a b c x y z) (2 * x * y * z) t
  have e : (fun s : ℝ => dt (a + s * x) (b + s * y) (c + s * z)) = fun s : ℝ =>
      dt a b c + s * (dt1 a b c x y z + s * (dt2 a b c x y z + s * (2 * x * y * z))) := by
    funext s; unfold dt dt1 dt2; ring
  rw [e]
  exact h.congr_deriv (by unfold dt1 dt2; ring)

theorem dt1_deriv (a b c x y z : ℝ) :
    HasDerivAt (fun s : ℝ => dt1 (a + s * x) (b + s * y) (c + s * z) x y z)
      (2 * dt2 a b c x y z) 0 := by
  have h := cubic_deriv (dt1 a b c x y z) (2 * dt2 a b c x y z) (6 * x * y * z) 0 0
  have e : (fun s : ℝ => dt1 (a + s * x) (b + s * y) (c + s * z) x y z) = fun s : ℝ =>
      dt1 a b c x y z + s * (2 * dt2 a b c x y z + s * (6 * x * y * z + s * 0)) := by
    funext s; unfold dt1 dt2; ring
  rw [e]
  exact h.congr_deriv (by ring)

theorem TR_deriv (p q r d1 d2 d3 a b c x y z t : ℝ) :
    HasDerivAt (fun s : ℝ => TR p q r d1 d2 d3 (a + s * x) (b + s * y) (c + s * z))
      (TR1 p q r d1 d2 d3 (a + t * x) (b + t * y) (c + t * z) x y z) t := by
  have h := cubic_deriv (TR p q r d1 d2 d3 a b c) (TR1 p q r d1 d2 d3 a b c x y z)
    (TR2 p q r d1 d2 d3 x y z) 0 t
  have e : (fun s : ℝ => TR p q r d1 d2 d3 (a + s * x) (b + s * y) (c + s * z)) = fun s : ℝ =>
      TR p q r d1 d2 d3 a b c + s * (TR1 p q r d1 d2 d3 a b c x y z +
        s * (TR2 p q r d1 d2 d3 x y z + s * 0)) := by
    funext s; unfold TR TR1 TR2 adj adj1 adj2 trS; ring
  rw [e]
  exact h.congr_deriv (by unfold TR1 TR2 adj1 adj2; ring)

theorem TR1_deriv (p q r d1 d2 d3 a b c x y z : ℝ) :
    HasDerivAt (fun s : ℝ => TR1 p q r d1 d2 d3 (a + s * x) (b + s * y) (c + s * z) x y z)
      (2 * TR2 p q r d1 d2 d3 x y z) 0 := by
  have h := cubic_deriv (TR1 p q r d1 d2 d3 a b c x y z) (2 * TR2 p q r d1 d2 d3 x y z) 0 0 0
  have e : (fun s : ℝ => TR1 p q r d1 d2 d3 (a + s * x) (b + s * y) (c + s * z) x y z) =
      fun s : ℝ => TR1 p q r d1 d2 d3 a b c x y z +
        s * (2 * TR2 p q r d1 d2 d3 x y z + s * (0 + s * 0)) := by
    funext s; unfold TR1 TR2 adj1 adj2; ring
  rw [e]
  exact h.congr_deriv (by ring)

theorem quot_deriv (N E : ℝ → ℝ) (n e t K K' : ℝ) (hN : HasDerivAt N n t) (hE : HasDerivAt E e t)
    (h0 : E t ≠ 0) :
    HasDerivAt (fun s => N s / E s - K + Real.log (E s) - K')
      ((n * E t - N t * e) / (E t * E t) + e / E t) t := by
  have h := (((hN.div hE h0).sub_const K).add (hE.log h0)).sub_const K'
  exact h.congr_deriv (by rw [pow_two])

/-- first derivative of `FF` along a line in `(a,b,c)` -/
theorem FF_deriv (p q r d1 d2 d3 a b c x y z t : ℝ)
    (h0 : dt (a + t * x) (b + t * y) (c + t * z) ≠ 0) :
    HasDerivAt (fun s : ℝ => FF p q r d1 d2 d3 (a + s * x) (b + s * y) (c + s * z))
      (GR p q r d1 d2 d3 (a + t * x) (b + t * y) (c + t * z) x y z) t :=
  quot_deriv (fun s : ℝ => TR p q r d1 d2 d3 (a + s * x) (b + s * y) (c + s * z))
    (fun s : ℝ => dt (a + s * x) (b + s * y) (c + s * z)) _ _ t
    (d1 + d2 + d3 + 3) (Real.log (dt p q r))
    (TR_deriv p q r d1 d2 d3 a b c x y z t) (dt_deriv a b c x y z t) h0

/-- second derivative of `N/E + log E` in terms of the Taylor coefficients -/
noncomputable def HQ (n0 n1 n2 e0 e1 e2 : ℝ) : ℝ :=
  2 * n2 / e0 - 2 * n1 * e1 / e0 ^ 2 - 2 * n0 * e2 / e0 ^ 2 + 2 * n0 * e1 ^ 2 / e0 ^ 3 +
    2 * e2 / e0 - e1 ^ 2 / e0 ^ 2

theorem quot_deriv2 (N N1 E E1 : ℝ → ℝ) (n2 e2 : ℝ) (hN : HasDerivAt N (N1 0) 0)
    (hN1 : HasDerivAt N1 (2 * n2) 0) (hE : HasDerivAt E (E1 0) 0)
    (hE1 : HasDerivAt E1 (2 * e2) 0) (h0 : E 0 ≠ 0) :
    HasDerivAt (fun s => (N1 s * E s - N s * E1 s) / (E s * E s) + E1 s / E s)
      (HQ (N 0) (N1 0) n2 (E 0) (E1 0) e2) 0 := by
  have hP : HasDerivAt (fun s => N1 s * E s - N s * E1 s)
      ((2 * n2 * E 0 + N1 0 * E1 0) - (N1 0 * E1 0 + N 0 * (2 * e2))) 0 :=
    (hN1.mul hE).sub (hN.mul hE1)
  have hEE : HasDerivAt (fun s => E s * E s) (E1 0 * E 0 + E 0 * E1 0) 0 := hE.mul hE
  have h := (hP.div hEE (mul_ne_zero h0 h0)).add (hE1.div hE h0)
  refine h.congr_deriv ?_
  show ((2 * n2 * E 0 + N1 0 * E1 0 - (N1 0 * E1 0 + N 0 * (2 * e2))) * (E 0 * E 0) -
      (N1 0 * E 0 - N 0 * E1 0) * (E1 0 * E 0 + E 0 * E1 0)) / (E 0 * E 0) ^ 2 +
      (2 * e2 * E 0 - E1 0 * E1 0) / E 0 ^ 2 = _
  unfold HQ
  field_simp
  ring

/-- second derivative of `FF` along a line in `(a,b,c)` -/
theorem FF_deriv2 (p q r d1 d2 d3 a b c x y z : ℝ) (h0 : dt a b c ≠ 0) :
    HasDerivAt (fun s : ℝ => GR p q r d1 d2 d3 (a + s * x) (b + s * y) (c + s * z) x y z)
      (HQ (TR p q r d1 d2 d3 a b c) (TR1 p q r d1 d2 d3 a b c x y z) (TR2 p q r d1 d2 d3 x y z)
        (dt a b c) (dt1 a b c x y z) (dt2 a b c x y z)) 0 := by
  have z1 : a + 0 * x = a := by ring
  have z2 : b + 0 * y = b := by ring
  have z3 : c + 0 * z = c := by ring
  have h := quot_deriv2
    (fun s : ℝ => TR p q r d1 d2 d3 (a + s * x) (b + s * y) (c + s * z))
    (fun s : ℝ => TR1 p q r d1 d2 d3 (a + s * x) (b + s * y) (c + s * z) x y z)
    (fun s : ℝ => dt (a + s * x) (b + s * y) (c + s * z))
    (fun s : ℝ => dt1 (a + s * x) (b + s * y) (c + s * z) x y z)
    (TR2 p q r d1 d2 d3 x y z) (dt2 a b c x y z)
    (TR_deriv p q r d1 d2 d3 a b c x y z 0) (TR1_deriv p q r d1 d2 d3 a b c x y z)
    (dt_deriv a b c x y z 0) (dt1_deriv a b c x y z)
    (by show dt (a + 0 * x) (b + 0 * y) (c + 0 * z) ≠ 0
        rw [z1, z2, z3]; exact h0)
  simp only [z1, z2, z3] at h
  exact h

/-- the second Frechet derivative on the diagonal is the second derivative along the line -/
theorem snd_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (H : F → ℝ) (x0 w : F)
    (hH : ContDiffAt ℝ 2 H x0) (φ1 : ℝ → ℝ) (Q : ℝ)
    (h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => H (x0 + t • w)) (φ1 t) t)
    (h2 : HasDerivAt φ1 Q 0) : fderiv ℝ (fderiv ℝ H) x0 w w = Q := by
  have c1 : ContDiffAt ℝ 1 (fderiv ℝ H) x0 := hH.fderiv_right
    (by first | norm_num | exact le_of_eq one_add_one_eq_two)
  have hd : ∀ᶠ z in 𝓝 x0, DifferentiableAt ℝ H z := by
    filter_upwards [hH.eventually (by first | simp | decide | norm_num)] with z hz
    exact hz.differentiableAt (by norm_num)
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x0 + t • w) w t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const w).const_add x0
  have htend : Tendsto (fun t : ℝ => x0 + t • w) (𝓝 0) (𝓝 x0) := by
    have h5 : Tendsto (fun t : ℝ => x0 + t • w) (𝓝 0) (𝓝 (x0 + (0 : ℝ) • w)) :=
      (hline 0).continuousAt.tendsto
    rwa [zero_smul, add_zero] at h5
  have heq : φ1 =ᶠ[𝓝 0] fun t : ℝ => fderiv ℝ H (x0 + t • w) w := by
    filter_upwards [h1, htend.eventually hd] with t ha hb
    have hb' : HasDerivAt (fun t : ℝ => H (x0 + t • w)) (fderiv ℝ H (x0 + t • w) w) t :=
      hb.hasFDerivAt.comp_hasDerivAt t (hline t)
    exact ha.unique hb'
  have hh : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) x0) (x0 + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact (c1.differentiableAt (by norm_num)).hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ H (x0 + t • w))
      (fderiv ℝ (fderiv ℝ H) x0 w) 0 := hh.comp_hasDerivAt (0 : ℝ) (hline 0)
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ H (x0 + t • w) w)
      (fderiv ℝ (fderiv ℝ H) x0 w w) 0 := by
    have h5 := h3.clm_apply (hasDerivAt_const (0 : ℝ) w)
    exact h5.congr_deriv (by simp)
  exact (h4.congr_of_eventuallyEq heq).unique h2

theorem HQ_M (M n0 n1 n2 e0 e1 e2 W : ℝ) (h0 : e0 ≠ 0) :
    HQ (M * e0 + n0) (M * e1 + n1) (M * (e2 + W) + n2) e0 e1 e2 =
      M * (2 * W / e0) + HQ n0 n1 n2 e0 e1 e2 := by
  unfold HQ
  field_simp
  ring

theorem HQ_quad (n0 D u1 u2 u3 g1 g2 g3 A1 A2 A3 A12 A13 A23 B1 B2 B3 B12 B13 B23 x y z : ℝ) :
    HQ n0 (u1 * x + u2 * y + u3 * z)
      (A1 * x ^ 2 + A2 * y ^ 2 + A3 * z ^ 2 + A12 * (x * y) + A13 * (x * z) + A23 * (y * z))
      D (g1 * x + g2 * y + g3 * z)
      (B1 * x ^ 2 + B2 * y ^ 2 + B3 * z ^ 2 + B12 * (x * y) + B13 * (x * z) + B23 * (y * z)) =
    HQ n0 u1 A1 D g1 B1 * x ^ 2 + HQ n0 u2 A2 D g2 B2 * y ^ 2 + HQ n0 u3 A3 D g3 B3 * z ^ 2 +
    (2 * A12 / D - 2 * (u1 * g2 + u2 * g1) / D ^ 2 - 2 * n0 * B12 / D ^ 2 +
      4 * n0 * (g1 * g2) / D ^ 3 + 2 * B12 / D - 2 * (g1 * g2) / D ^ 2) * (x * y) +
    (2 * A13 / D - 2 * (u1 * g3 + u3 * g1) / D ^ 2 - 2 * n0 * B13 / D ^ 2 +
      4 * n0 * (g1 * g3) / D ^ 3 + 2 * B13 / D - 2 * (g1 * g3) / D ^ 2) * (x * z) +
    (2 * A23 / D - 2 * (u2 * g3 + u3 * g2) / D ^ 2 - 2 * n0 * B23 / D ^ 2 +
      4 * n0 * (g2 * g3) / D ^ 3 + 2 * B23 / D - 2 * (g2 * g3) / D ^ 2) * (y * z) := by
  unfold HQ
  ring

theorem HQ_quad_ex (n0 D u1 u2 u3 g1 g2 g3 A1 A2 A3 A12 A13 A23 B1 B2 B3 B12 B13 B23 : ℝ) :
    ∃ c11 c22 c12 c13 c23 : ℝ, ∀ x y z : ℝ, HQ n0 (u1 * x + u2 * y + u3 * z)
      (A1 * x ^ 2 + A2 * y ^ 2 + A3 * z ^ 2 + A12 * (x * y) + A13 * (x * z) + A23 * (y * z))
      D (g1 * x + g2 * y + g3 * z)
      (B1 * x ^ 2 + B2 * y ^ 2 + B3 * z ^ 2 + B12 * (x * y) + B13 * (x * z) + B23 * (y * z)) =
    c11 * x ^ 2 + c22 * y ^ 2 + HQ n0 u3 A3 D g3 B3 * z ^ 2 + c12 * (x * y) + c13 * (x * z) +
      c23 * (y * z) :=
  ⟨_, _, _, _, _, fun x y z => HQ_quad n0 D u1 u2 u3 g1 g2 g3 A1 A2 A3 A12 A13 A23
    B1 B2 B3 B12 B13 B23 x y z⟩

theorem HQ_zz (s D g : ℝ) (hD : D ≠ 0) :
    HQ ((s + 3) * D) ((s + 2) * g) (-(s + 2)) D g (-1) = g ^ 2 / D ^ 2 := by
  unfold HQ
  field_simp
  ring

theorem absorb (k c11 c22 c12 c13 c23 : ℝ) (hk : 0 < k) : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ M : ℝ, M0 ≤ M →
    ∀ x y z : ℝ, k / 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ M * (x ^ 2 + y ^ 2) +
      (c11 * x ^ 2 + c22 * y ^ 2 + k * z ^ 2 + c12 * (x * y) + c13 * (x * z) + c23 * (y * z)) := by
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ k * u = c13 ^ 2 :=
    ⟨c13 ^ 2 / k, by positivity, by field_simp⟩
  obtain ⟨v, hv0, hv⟩ : ∃ v : ℝ, 0 ≤ v ∧ k * v = c23 ^ 2 :=
    ⟨c23 ^ 2 / k, by positivity, by field_simp⟩
  refine ⟨k / 2 + |c11| + |c22| + |c12| + u + v, by positivity, ?_⟩
  intro M hM x y z
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have h0 := mul_le_mul_of_nonneg_right hM (add_nonneg hx hy)
  have h1 : 0 ≤ k * z ^ 2 / 4 + c13 * (x * z) + u * x ^ 2 := by
    refine (mul_nonneg_iff_of_pos_left hk).1 ?_
    have e : k * (k * z ^ 2 / 4 + c13 * (x * z) + u * x ^ 2) = (k * z / 2 + c13 * x) ^ 2 := by
      linear_combination x ^ 2 * hu
    rw [e]; exact sq_nonneg _
  have h2 : 0 ≤ k * z ^ 2 / 4 + c23 * (y * z) + v * y ^ 2 := by
    refine (mul_nonneg_iff_of_pos_left hk).1 ?_
    have e : k * (k * z ^ 2 / 4 + c23 * (y * z) + v * y ^ 2) = (k * z / 2 + c23 * y) ^ 2 := by
      linear_combination y ^ 2 * hv
    rw [e]; exact sq_nonneg _
  have h3 : 0 ≤ (|c11| + c11) * x ^ 2 := mul_nonneg (by linarith [neg_abs_le c11]) hx
  have h4 : 0 ≤ (|c22| + c22) * y ^ 2 := mul_nonneg (by linarith [neg_abs_le c22]) hy
  have h5 : 0 ≤ |c11| * y ^ 2 := mul_nonneg (abs_nonneg _) hy
  have h6 : 0 ≤ |c22| * x ^ 2 := mul_nonneg (abs_nonneg _) hx
  have h7 : 0 ≤ (|c12| + c12) * (x + y) ^ 2 :=
    mul_nonneg (by linarith [neg_abs_le c12]) (sq_nonneg _)
  have h8 : 0 ≤ (|c12| - c12) * (x - y) ^ 2 :=
    mul_nonneg (by linarith [le_abs_self c12]) (sq_nonneg _)
  have h9 : 0 ≤ |c12| * (x ^ 2 + y ^ 2) := mul_nonneg (abs_nonneg _) (add_nonneg hx hy)
  have h10 : 0 ≤ u * y ^ 2 := mul_nonneg hu0 hy
  have h11 : 0 ≤ v * x ^ 2 := mul_nonneg hv0 hx
  linarith

/-- the second derivative of `FF` at a centre is positive definite for `d1 = M` large -/
theorem centre_pos (p q r d2 d3 c0 : ℝ) (hp : p ^ 2 < 1) (hq : q ^ 2 < 1) (hSg : 0 < dt p q r)
    (hlim : d2 * (1 - p ^ 2) + d3 * (1 - q ^ 2) = -1) (hdt : dt p q c0 = dt p q r)
    (hc : c0 ≠ p * q) :
    ∃ κ M0 : ℝ, 0 < κ ∧ ∀ M : ℝ, M0 ≤ M → ∀ x y z : ℝ, κ * (x ^ 2 + y ^ 2 + z ^ 2) ≤
      HQ (TR p q r M d2 d3 p q c0) (TR1 p q r M d2 d3 p q c0 x y z) (TR2 p q r M d2 d3 x y z)
        (dt p q c0) (dt1 p q c0 x y z) (dt2 p q c0 x y z) := by
  have hD : 0 < dt p q c0 := by rw [hdt]; exact hSg
  have n0 : TR p q r 0 d2 d3 p q c0 = ((d2 + d3) + 3) * dt p q c0 := by
    have h1 : TR p q r 0 d2 d3 p q c0 - ((d2 + d3) + 3) * dt p q c0 =
        (dt p q r - dt p q c0) +
          (d2 * (1 - p ^ 2) + d3 * (1 - q ^ 2) + 1) * (c0 - r) ^ 2 := by
      unfold TR trS adj dt; ring
    rw [hlim, hdt] at h1
    rw [hdt]
    linarith
  have n1 : TR1 p q r 0 d2 d3 p q c0 0 0 1 = ((d2 + d3) + 2) * (2 * (p * q - c0)) := by
    have h1 : TR1 p q r 0 d2 d3 p q c0 0 0 1 - ((d2 + d3) + 2) * (2 * (p * q - c0)) =
        (d2 * (1 - p ^ 2) + d3 * (1 - q ^ 2) + 1) * (2 * (c0 - r)) := by
      unfold TR1 adj1; ring
    rw [hlim] at h1
    linarith
  have n2 : TR2 p q r 0 d2 d3 0 0 1 = -((d2 + d3) + 2) := by
    have h1 : TR2 p q r 0 d2 d3 0 0 1 + ((d2 + d3) + 2) =
        d2 * (1 - p ^ 2) + d3 * (1 - q ^ 2) + 1 := by
      unfold TR2 adj2; ring
    rw [hlim] at h1
    linarith
  set g := 2 * (p * q - c0) with hg
  have hg0 : g ≠ 0 := by
    rw [hg]
    exact mul_ne_zero two_ne_zero (sub_ne_zero.2 hc.symm)
  have hk : 0 < g ^ 2 / dt p q c0 ^ 2 := div_pos (by positivity) (by positivity)
  obtain ⟨c11, c22, c12, c13, c23, hQ⟩ : ∃ c11 c22 c12 c13 c23 : ℝ, ∀ x y z : ℝ,
      HQ (TR p q r 0 d2 d3 p q c0) (TR1 p q r 0 d2 d3 p q c0 x y z) (TR2 p q r 0 d2 d3 x y z)
        (dt p q c0) (dt1 p q c0 x y z) (dt2 p q c0 x y z) =
      c11 * x ^ 2 + c22 * y ^ 2 + g ^ 2 / dt p q c0 ^ 2 * z ^ 2 + c12 * (x * y) +
        c13 * (x * z) + c23 * (y * z) := by
    obtain ⟨c11, c22, c12, c13, c23, h5⟩ := HQ_quad_ex (((d2 + d3) + 3) * dt p q c0) (dt p q c0)
      (TR1 p q r 0 d2 d3 p q c0 1 0 0) (TR1 p q r 0 d2 d3 p q c0 0 1 0) (((d2 + d3) + 2) * g)
      (2 * q * c0 - 2 * p) (2 * p * c0 - 2 * q) g
      (TR2 p q r 0 d2 d3 1 0 0) (TR2 p q r 0 d2 d3 0 1 0) (-((d2 + d3) + 2))
      (2 * d2 * r + 2 * d3 * r + 2 * r) (2 * d2 * (p * r) + 2 * d3 * q + 2 * q)
      (2 * d2 * p + 2 * d3 * (q * r) + 2 * p) (-1) (-1) (-1) (2 * c0) (2 * q) (2 * p)
    refine ⟨c11, c22, c12, c13, c23, fun x y z => ?_⟩
    have h6 := h5 x y z
    rw [HQ_zz (d2 + d3) (dt p q c0) g hD.ne'] at h6
    have u1 : TR1 p q r 0 d2 d3 p q c0 x y z = TR1 p q r 0 d2 d3 p q c0 1 0 0 * x +
        TR1 p q r 0 d2 d3 p q c0 0 1 0 * y + ((d2 + d3) + 2) * g * z := by
      rw [← n1]; unfold TR1 adj1; ring
    have u2 : TR2 p q r 0 d2 d3 x y z = TR2 p q r 0 d2 d3 1 0 0 * x ^ 2 +
        TR2 p q r 0 d2 d3 0 1 0 * y ^ 2 + -((d2 + d3) + 2) * z ^ 2 +
        (2 * d2 * r + 2 * d3 * r + 2 * r) * (x * y) +
        (2 * d2 * (p * r) + 2 * d3 * q + 2 * q) * (x * z) +
        (2 * d2 * p + 2 * d3 * (q * r) + 2 * p) * (y * z) := by
      rw [← n2]; unfold TR2 adj2; ring
    have u3 : dt1 p q c0 x y z = (2 * q * c0 - 2 * p) * x + (2 * p * c0 - 2 * q) * y +
        g * z := by
      rw [hg]; unfold dt1; ring
    have u4 : dt2 p q c0 x y z = (-1) * x ^ 2 + (-1) * y ^ 2 + (-1) * z ^ 2 +
        2 * c0 * (x * y) + 2 * q * (x * z) + 2 * p * (y * z) := by
      unfold dt2; ring
    rw [u1, u2, u3, u4, n0]
    exact h6
  obtain ⟨M0, hM0, hab⟩ := absorb (g ^ 2 / dt p q c0 ^ 2) c11 c22 c12 c13 c23 hk
  refine ⟨g ^ 2 / dt p q c0 ^ 2 / 2, M0, half_pos hk, fun M hM x y z => ?_⟩
  have h1 := hab M hM x y z
  set W := x ^ 2 * (1 - q ^ 2) + y ^ 2 * (1 - p ^ 2) + 2 * x * y * (p * q - c0) with hW
  have e0 : TR p q r M d2 d3 p q c0 = M * dt p q c0 + TR p q r 0 d2 d3 p q c0 := by
    unfold TR adj dt; ring
  have e1 : TR1 p q r M d2 d3 p q c0 x y z =
      M * dt1 p q c0 x y z + TR1 p q r 0 d2 d3 p q c0 x y z := by
    unfold TR1 adj1 dt1; ring
  have e2 : TR2 p q r M d2 d3 x y z =
      M * (dt2 p q c0 x y z + W) + TR2 p q r 0 d2 d3 x y z := by
    rw [hW]; unfold TR2 adj2 dt2; ring
  rw [e0, e1, e2, HQ_M _ _ _ _ _ _ _ _ hD.ne', hQ x y z]
  have hw := W_lower p q c0 x y hp hq hD
  rw [← hW] at hw
  have h2 : x ^ 2 + y ^ 2 ≤ 2 * W / dt p q c0 := by
    rw [le_div_iff₀ hD]
    linarith [hw.1, hw.2]
  have h3 := mul_le_mul_of_nonneg_left h2 (hM0.trans hM)
  linarith

/-- `FF` with `d1 = M` as a function of `(d2, d3, a, b, c)` -/
noncomputable def HH (p q r M : ℝ) (v : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  FF p q r M v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2

theorem HH_contDiffAt (p q r M : ℝ) (v : ℝ × ℝ × ℝ × ℝ × ℝ)
    (h0 : dt v.2.2.1 v.2.2.2.1 v.2.2.2.2 ≠ 0) : ContDiffAt ℝ 2 (HH p q r M) v := by
  have h1 : ContDiff ℝ 2 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ => dt v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
    unfold dt; fun_prop
  have h2 : ContDiff ℝ 2 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ =>
      TR p q r M v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
    unfold TR adj trS; fun_prop
  have h3 : ContDiff ℝ 2 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ => M + v.1 + v.2.1 + 3) := by fun_prop
  exact (((h2.contDiffAt.div h1.contDiffAt h0).sub h3.contDiffAt).add
    (h1.contDiffAt.log h0)).sub contDiffAt_const

theorem HH_line (p q r M d2 d3 a b c x y z : ℝ) :
    (fun t : ℝ => HH p q r M ((d2, d3, a, b, c) + t • ((0, 0, x, y, z) : ℝ × ℝ × ℝ × ℝ × ℝ))) =
      fun t : ℝ => FF p q r M d2 d3 (a + t * x) (b + t * y) (c + t * z) := by
  funext t
  show FF p q r M (d2 + t * 0) (d3 + t * 0) (a + t * x) (b + t * y) (c + t * z) = _
  rw [mul_zero, add_zero, add_zero]

theorem HH_fderiv (p q r M d2 d3 a b c x y z : ℝ) (h0 : dt a b c ≠ 0) :
    fderiv ℝ (HH p q r M) (d2, d3, a, b, c) (0, 0, x, y, z) =
      GR p q r M d2 d3 a b c x y z := by
  have z1 : a + 0 * x = a := by ring
  have z2 : b + 0 * y = b := by ring
  have z3 : c + 0 * z = c := by ring
  have hd : HasFDerivAt (HH p q r M) (fderiv ℝ (HH p q r M) (d2, d3, a, b, c))
      ((d2, d3, a, b, c) + (0 : ℝ) • ((0, 0, x, y, z) : ℝ × ℝ × ℝ × ℝ × ℝ)) := by
    rw [zero_smul, add_zero]
    exact ((HH_contDiffAt p q r M (d2, d3, a, b, c) h0).differentiableAt (by norm_num)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => ((d2, d3, a, b, c) : ℝ × ℝ × ℝ × ℝ × ℝ) +
      t • ((0, 0, x, y, z) : ℝ × ℝ × ℝ × ℝ × ℝ)) (0, 0, x, y, z) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const
      ((0, 0, x, y, z) : ℝ × ℝ × ℝ × ℝ × ℝ)).const_add (d2, d3, a, b, c)
    exact h.congr_deriv (one_smul ℝ _)
  have h1 : HasDerivAt (fun t : ℝ => HH p q r M ((d2, d3, a, b, c) +
      t • ((0, 0, x, y, z) : ℝ × ℝ × ℝ × ℝ × ℝ)))
      (fderiv ℝ (HH p q r M) (d2, d3, a, b, c) (0, 0, x, y, z)) 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((d2, d3, a, b, c) :
      ℝ × ℝ × ℝ × ℝ × ℝ) + t • ((0, 0, x, y, z) : ℝ × ℝ × ℝ × ℝ × ℝ)) (0 : ℝ) hd hline
    exact h
  rw [HH_line] at h1
  have h2 := FF_deriv p q r M d2 d3 a b c x y z 0 (by rw [z1, z2, z3]; exact h0)
  rw [z1, z2, z3] at h2
  exact h1.unique h2

theorem HH_fderiv2 (p q r M d2 d3 a b c x y z : ℝ) (h0 : dt a b c ≠ 0) :
    fderiv ℝ (fderiv ℝ (HH p q r M)) (d2, d3, a, b, c) (0, 0, x, y, z) (0, 0, x, y, z) =
      HQ (TR p q r M d2 d3 a b c) (TR1 p q r M d2 d3 a b c x y z) (TR2 p q r M d2 d3 x y z)
        (dt a b c) (dt1 a b c x y z) (dt2 a b c x y z) := by
  refine snd_line (HH p q r M) (d2, d3, a, b, c) (0, 0, x, y, z)
    (HH_contDiffAt p q r M (d2, d3, a, b, c) h0)
    (fun s : ℝ => GR p q r M d2 d3 (a + s * x) (b + s * y) (c + s * z) x y z) _ ?_
    (FF_deriv2 p q r M d2 d3 a b c x y z h0)
  rw [HH_line]
  have hcont : ContinuousAt (fun s : ℝ => dt (a + s * x) (b + s * y) (c + s * z)) 0 :=
    (dt_deriv a b c x y z 0).continuousAt
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), dt (a + s * x) (b + s * y) (c + s * z) ≠ 0 := by
    refine hcont.eventually_ne ?_
    show dt (a + 0 * x) (b + 0 * y) (c + 0 * z) ≠ 0
    have z1 : a + 0 * x = a := by ring
    have z2 : b + 0 * y = b := by ring
    have z3 : c + 0 * z = c := by ring
    rw [z1, z2, z3]; exact h0
  filter_upwards [hne] with s hs
  exact FF_deriv p q r M d2 d3 a b c x y z s hs

/-- the directions in which only `(a,b,c)` moves -/
def WW : Submodule ℝ (ℝ × ℝ × ℝ × ℝ × ℝ) where
  carrier := {v | v.1 = 0 ∧ v.2.1 = 0}
  zero_mem' := by
    show (0 : ℝ) = 0 ∧ (0 : ℝ) = 0
    exact ⟨rfl, rfl⟩
  add_mem' := by
    rintro u v ⟨h1, h2⟩ ⟨h3, h4⟩
    show (u + v).1 = 0 ∧ (u + v).2.1 = 0
    refine ⟨?_, ?_⟩
    · show u.1 + v.1 = 0
      rw [h1, h3, add_zero]
    · show u.2.1 + v.2.1 = 0
      rw [h2, h4, add_zero]
  smul_mem' := by
    rintro t v ⟨h1, h2⟩
    show (t • v).1 = 0 ∧ (t • v).2.1 = 0
    refine ⟨?_, ?_⟩
    · show t * v.1 = 0
      rw [h1, mul_zero]
    · show t * v.2.1 = 0
      rw [h2, mul_zero]

theorem norm_WW (x y z : ℝ) :
    ‖((0, 0, x, y, z) : ℝ × ℝ × ℝ × ℝ × ℝ)‖ ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  have hs : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by positivity
  have h1 : ‖((0, 0, x, y, z) : ℝ × ℝ × ℝ × ℝ × ℝ)‖ ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
    have n0 : ‖(0 : ℝ)‖ ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
      rw [norm_zero]; exact Real.sqrt_nonneg _
    have nx : ‖x‖ ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (by linarith [sq_nonneg y, sq_nonneg z])
    have ny : ‖y‖ ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (by linarith [sq_nonneg x, sq_nonneg z])
    have nz : ‖z‖ ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (by linarith [sq_nonneg x, sq_nonneg y])
    have h2 : ‖((0, 0, x, y, z) : ℝ × ℝ × ℝ × ℝ × ℝ)‖ =
        max ‖(0 : ℝ)‖ (max ‖(0 : ℝ)‖ (max ‖x‖ (max ‖y‖ ‖z‖))) := by
      first | rfl | simp only [Prod.norm_def]
    rw [h2]
    exact max_le n0 (max_le n0 (max_le nx (max_le ny nz)))
  calc ‖((0, 0, x, y, z) : ℝ × ℝ × ℝ × ℝ × ℝ)‖ ^ 2
      ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hs

/-- P5/T3 at one centre: for `M` large, `FF` lies above its tangent planes near the centre. -/
theorem centre_convex (p q r d2o d3o c0 : ℝ) (hp : p ^ 2 < 1) (hq : q ^ 2 < 1)
    (hSg : 0 < dt p q r) (hlim : d2o * (1 - p ^ 2) + d3o * (1 - q ^ 2) = -1)
    (hdt : dt p q c0 = dt p q r) (hc : c0 ≠ p * q) :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ ρ : ℝ, 0 < ρ ∧ ∀ d2 d3 a b c a' b' c' : ℝ,
      |d2 - d2o| < ρ → |d3 - d3o| < ρ → |a - p| < ρ → |b - q| < ρ → |c - c0| < ρ →
      |a' - p| < ρ → |b' - q| < ρ → |c' - c0| < ρ → 0 < dt a b c ∧ 0 < dt a' b' c' ∧
      FF p q r M d2 d3 a b c + GR p q r M d2 d3 a b c (a' - a) (b' - b) (c' - c) ≤
        FF p q r M d2 d3 a' b' c' := by
  obtain ⟨κ, M0, hκ, hpos⟩ := centre_pos p q r d2o d3o c0 hp hq hSg hlim hdt hc
  refine ⟨M0, fun M hM => ?_⟩
  have hD : 0 < dt p q c0 := by rw [hdt]; exact hSg
  have hpos' : ∀ w ∈ WW, κ * ‖w‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (HH p q r M)) (d2o, d3o, p, q, c0) w w := by
    rintro ⟨w1, w2, x, y, z⟩ hw
    have hw' : w1 = 0 ∧ w2 = 0 := hw
    rw [hw'.1, hw'.2]
    rw [HH_fderiv2 p q r M d2o d3o p q c0 x y z hD.ne']
    exact (mul_le_mul_of_nonneg_left (norm_WW x y z) hκ.le).trans (hpos M hM x y z)
  obtain ⟨ρ1, hρ1, hconv⟩ := loc_convex (HH p q r M) (d2o, d3o, p, q, c0)
    (HH_contDiffAt p q r M (d2o, d3o, p, q, c0) hD.ne') WW κ hκ hpos'
  have hopen : IsOpen {v : ℝ × ℝ × ℝ × ℝ × ℝ | 0 < dt v.2.2.1 v.2.2.2.1 v.2.2.2.2} :=
    isOpen_lt continuous_const (by unfold dt; fun_prop)
  obtain ⟨ρ2, hρ2, hsub⟩ := Metric.isOpen_iff.1 hopen (d2o, d3o, p, q, c0) hD
  refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, ?_⟩
  intro d2 d3 a b c a' b' c' h1 h2 h3 h4 h5 h6 h7 h8
  have hball : ∀ u1 u2 u3 u4 u5 : ℝ, |u1 - d2o| < min ρ1 ρ2 → |u2 - d3o| < min ρ1 ρ2 →
      |u3 - p| < min ρ1 ρ2 → |u4 - q| < min ρ1 ρ2 → |u5 - c0| < min ρ1 ρ2 →
      dist ((u1, u2, u3, u4, u5) : ℝ × ℝ × ℝ × ℝ × ℝ) (d2o, d3o, p, q, c0) < min ρ1 ρ2 := by
    intro u1 u2 u3 u4 u5 k1 k2 k3 k4 k5
    have h9 : dist ((u1, u2, u3, u4, u5) : ℝ × ℝ × ℝ × ℝ × ℝ) (d2o, d3o, p, q, c0) =
        max |u1 - d2o| (max |u2 - d3o| (max |u3 - p| (max |u4 - q| |u5 - c0|))) := by
      first | rfl | simp only [Prod.dist_eq, Real.dist_eq]
    rw [h9]
    exact max_lt k1 (max_lt k2 (max_lt k3 (max_lt k4 k5)))
  have hX := hball d2 d3 a b c h1 h2 h3 h4 h5
  have hY := hball d2 d3 a' b' c' h1 h2 h6 h7 h8
  have hdX : 0 < dt a b c := hsub (Metric.mem_ball.2 (hX.trans_le (min_le_right _ _)))
  have hdY : 0 < dt a' b' c' := hsub (Metric.mem_ball.2 (hY.trans_le (min_le_right _ _)))
  have hdiff : ((d2, d3, a', b', c') : ℝ × ℝ × ℝ × ℝ × ℝ) - (d2, d3, a, b, c) =
      (0, 0, a' - a, b' - b, c' - c) := by
    show ((d2 - d2, d3 - d3, a' - a, b' - b, c' - c) : ℝ × ℝ × ℝ × ℝ × ℝ) = _
    rw [sub_self, sub_self]
  have hmem : ((d2, d3, a', b', c') : ℝ × ℝ × ℝ × ℝ × ℝ) - (d2, d3, a, b, c) ∈ WW := by
    rw [hdiff]
    show (0 : ℝ) = 0 ∧ (0 : ℝ) = 0
    exact ⟨rfl, rfl⟩
  have h := hconv (d2, d3, a, b, c) (Metric.mem_ball.2 (hX.trans_le (min_le_left _ _)))
    (d2, d3, a', b', c') (Metric.mem_ball.2 (hY.trans_le (min_le_left _ _))) hmem
  rw [hdiff, HH_fderiv p q r M d2 d3 a b c _ _ _ hdX.ne'] at h
  exact ⟨hdX, hdY, h⟩

/-- P5/T3 at both centres `c0 = r` and `c0 = 2pq - r`, one `M0`, one radius. -/
theorem two_centres (p q r d2o d3o : ℝ) (hp : p ^ 2 < 1) (hq : q ^ 2 < 1)
    (hSg : 0 < dt p q r) (hlim : d2o * (1 - p ^ 2) + d3o * (1 - q ^ 2) = -1) (hr : r ≠ p * q) :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ ρ : ℝ, 0 < ρ ∧ ∀ c0 : ℝ, (c0 = r ∨ c0 = 2 * p * q - r) →
      ∀ d2 d3 a b c a' b' c' : ℝ,
      |d2 - d2o| < ρ → |d3 - d3o| < ρ → |a - p| < ρ → |b - q| < ρ → |c - c0| < ρ →
      |a' - p| < ρ → |b' - q| < ρ → |c' - c0| < ρ → 0 < dt a b c ∧ 0 < dt a' b' c' ∧
      FF p q r M d2 d3 a b c + GR p q r M d2 d3 a b c (a' - a) (b' - b) (c' - c) ≤
        FF p q r M d2 d3 a' b' c' := by
  have hdt : dt p q (2 * p * q - r) = dt p q r := by unfold dt; ring
  have hr2 : 2 * p * q - r ≠ p * q := fun h => hr (by linarith)
  obtain ⟨M1, h1⟩ := centre_convex p q r d2o d3o r hp hq hSg hlim rfl hr
  obtain ⟨M2, h2⟩ := centre_convex p q r d2o d3o (2 * p * q - r) hp hq hSg hlim hdt hr2
  refine ⟨max M1 M2, fun M hM => ?_⟩
  obtain ⟨ρ1, hρ1, k1⟩ := h1 M ((le_max_left _ _).trans hM)
  obtain ⟨ρ2, hρ2, k2⟩ := h2 M ((le_max_right _ _).trans hM)
  refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, ?_⟩
  intro c0 hc0 d2 d3 a b c a' b' c' j1 j2 j3 j4 j5 j6 j7 j8
  rcases hc0 with e | e
  · rw [e] at j5 j8
    have l := min_le_left ρ1 ρ2
    exact k1 d2 d3 a b c a' b' c' (j1.trans_le l) (j2.trans_le l) (j3.trans_le l)
      (j4.trans_le l) (j5.trans_le l) (j6.trans_le l) (j7.trans_le l) (j8.trans_le l)
  · rw [e] at j5 j8
    have l := min_le_right ρ1 ρ2
    exact k2 d2 d3 a b c a' b' c' (j1.trans_le l) (j2.trans_le l) (j3.trans_le l)
      (j4.trans_le l) (j5.trans_le l) (j6.trans_le l) (j7.trans_le l) (j8.trans_le l)

theorem adj_grad (a b c s1 s2 s3 x y z : ℝ) :
    adj1 a b c s1 s2 s3 x y z * dt a b c - adj a b c s1 s2 s3 * dt1 a b c x y z =
      -2 * (L1 a b c s1 s2 s3 * L2 a b c s1 s2 s3 * x + L1 a b c s1 s2 s3 * L3 a b c s1 s2 s3 * y +
        L2 a b c s1 s2 s3 * L3 a b c s1 s2 s3 * z) := by
  unfold adj1 adj dt dt1 L1 L2 L3; ring

theorem trS_grad (p q r a b c x y z : ℝ) :
    (-2 * a * x - 2 * b * y - 2 * c * z + 2 * p * (b * z + c * y - x) +
      2 * q * (a * z + c * x - y) + 2 * r * (a * y + b * x - z)) * dt a b c -
      trS p q r a b c * dt1 a b c x y z =
      -2 * (((1 - c ^ 2) * L2 a b c 1 p q + (b * c - a) * L2 a b c p 1 r +
          (a * c - b) * L2 a b c q r 1) * x +
        ((1 - c ^ 2) * L3 a b c 1 p q + (b * c - a) * L3 a b c p 1 r +
          (a * c - b) * L3 a b c q r 1) * y +
        ((b * c - a) * L3 a b c 1 p q + (1 - b ^ 2) * L3 a b c p 1 r +
          (a * b - c) * L3 a b c q r 1) * z) := by
  unfold trS dt dt1 L2 L3; ring

theorem GR_eq (p q r d1 d2 d3 a b c x y z : ℝ) (h0 : dt a b c ≠ 0) :
    GR p q r d1 d2 d3 a b c x y z = -2 / dt a b c ^ 2 *
      (EA p q r d1 d2 d3 a b c * x + EB p q r d1 d2 d3 a b c * y +
        EC p q r d1 d2 d3 a b c * z) := by
  have g1 := adj_grad a b c 1 p q x y z
  have g2 := adj_grad a b c p 1 r x y z
  have g3 := adj_grad a b c q r 1 x y z
  have g4 := trS_grad p q r a b c x y z
  have g5 : dt1 a b c x y z =
      2 * ((b * c - a) * x + (a * c - b) * y + (a * b - c) * z) := by
    unfold dt1; ring
  have key : TR1 p q r d1 d2 d3 a b c x y z * dt a b c -
      TR p q r d1 d2 d3 a b c * dt1 a b c x y z + dt1 a b c x y z * dt a b c =
      -2 * (EA p q r d1 d2 d3 a b c * x + EB p q r d1 d2 d3 a b c * y +
        EC p q r d1 d2 d3 a b c * z) := by
    unfold TR1 TR EA EB EC
    linear_combination d1 * g1 + d2 * g2 + d3 * g3 + g4 + dt a b c * g5
  have e : GR p q r d1 d2 d3 a b c x y z =
      (TR1 p q r d1 d2 d3 a b c x y z * dt a b c -
        TR p q r d1 d2 d3 a b c * dt1 a b c x y z + dt1 a b c x y z * dt a b c) /
        dt a b c ^ 2 := by
    unfold GR
    rw [add_div, pow_two, mul_div_mul_right _ _ h0]
  rw [e, key]; ring

theorem lim_half (p q : ℝ) (hp : p ^ 2 < 1) (hq : q ^ 2 < 1) :
    -(1 / 2) / (1 - p ^ 2) * (1 - p ^ 2) + -(1 / 2) / (1 - q ^ 2) * (1 - q ^ 2) = -1 := by
  rw [div_mul_cancel₀ _ (sub_pos.2 hp).ne', div_mul_cancel₀ _ (sub_pos.2 hq).ne']
  norm_num

/-- both centres with one threshold `M0` -/
theorem local_convex_ge (p q r : ℝ) (h : Good p q r) :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ ρ : ℝ, 0 < ρ ∧ ∀ c0 : ℝ, (c0 = r ∨ c0 = 2 * p * q - r) →
      ∀ d2 d3 a1 b1 c1 a b c : ℝ,
      |d2 - -(1 / 2) / (1 - p ^ 2)| < ρ → |d3 - -(1 / 2) / (1 - q ^ 2)| < ρ →
      |a1 - p| < ρ → |b1 - q| < ρ → |c1 - c0| < ρ → |a - p| < ρ → |b - q| < ρ → |c - c0| < ρ →
      0 < dt a1 b1 c1 ∧ 0 < dt a b c ∧
      FF p q r M d2 d3 a1 b1 c1 + -2 / dt a1 b1 c1 ^ 2 *
        (EA p q r M d2 d3 a1 b1 c1 * (a - a1) + EB p q r M d2 d3 a1 b1 c1 * (b - b1) +
          EC p q r M d2 d3 a1 b1 c1 * (c - c1)) ≤ FF p q r M d2 d3 a b c := by
  obtain ⟨M0, h1⟩ := two_centres p q r _ _ h.hp h.hq h.hd (lim_half p q h.hp h.hq)
    (sub_ne_zero.1 h.g0)
  refine ⟨M0, fun M hM => ?_⟩
  obtain ⟨ρ, hρ, h2⟩ := h1 M hM
  refine ⟨ρ, hρ, fun c0 hc0 d2 d3 a1 b1 c1 a b c j1 j2 j3 j4 j5 j6 j7 j8 => ?_⟩
  obtain ⟨k1, k2, k3⟩ := h2 c0 hc0 d2 d3 a1 b1 c1 a b c j1 j2 j3 j4 j5 j6 j7 j8
  rw [GR_eq p q r M d2 d3 a1 b1 c1 _ _ _ k1.ne'] at k3
  exact ⟨k1, k2, k3⟩

/-- First main lemma: near each centre, FF with d1 = M lies above its tangent planes in (a,b,c). -/
theorem local_convex (p q r c0 : ℝ) (h : Good p q r) (hc0 : c0 = r ∨ c0 = 2 * p * q - r) :
    ∃ M ρ : ℝ, 0 < ρ ∧ ∀ d2 d3 a1 b1 c1 a b c : ℝ,
      |d2 - -(1 / 2) / (1 - p ^ 2)| < ρ → |d3 - -(1 / 2) / (1 - q ^ 2)| < ρ →
      |a1 - p| < ρ → |b1 - q| < ρ → |c1 - c0| < ρ → |a - p| < ρ → |b - q| < ρ → |c - c0| < ρ →
      0 < dt a1 b1 c1 ∧ 0 < dt a b c ∧
      FF p q r M d2 d3 a1 b1 c1 + -2 / dt a1 b1 c1 ^ 2 *
        (EA p q r M d2 d3 a1 b1 c1 * (a - a1) + EB p q r M d2 d3 a1 b1 c1 * (b - b1) +
          EC p q r M d2 d3 a1 b1 c1 * (c - c1)) ≤ FF p q r M d2 d3 a b c := by
  obtain ⟨M0, h1⟩ := local_convex_ge p q r h
  obtain ⟨ρ, hρ, h2⟩ := h1 M0 le_rfl
  exact ⟨M0, ρ, hρ, h2 c0 hc0⟩

theorem EA_shift (p q r M d1 d2 d3 a b c : ℝ) : EA p q r d1 d2 d3 a b c =
    EA p q r M d2 d3 a b c + (d1 - M) * (L1 a b c 1 p q * L2 a b c 1 p q) := by
  unfold EA; ring

theorem EB_shift (p q r M d1 d2 d3 a b c : ℝ) : EB p q r d1 d2 d3 a b c =
    EB p q r M d2 d3 a b c + (d1 - M) * (L1 a b c 1 p q * L3 a b c 1 p q) := by
  unfold EB; ring

theorem EC_shift (p q r M d1 d2 d3 a b c : ℝ) : EC p q r d1 d2 d3 a b c =
    EC p q r M d2 d3 a b c + (d1 - M) * (L2 a b c 1 p q * L3 a b c 1 p q) := by
  unfold EC; ring

/-- rows of `T * adj T = det T`, applied to `z` -/
theorem T_adj (a b c z1 z2 z3 : ℝ) :
    L1 a b c z1 z2 z3 + a * L2 a b c z1 z2 z3 + b * L3 a b c z1 z2 z3 = z1 * dt a b c ∧
    a * L1 a b c z1 z2 z3 + L2 a b c z1 z2 z3 + c * L3 a b c z1 z2 z3 = z2 * dt a b c ∧
    b * L1 a b c z1 z2 z3 + c * L2 a b c z1 z2 z3 + L3 a b c z1 z2 z3 = z3 * dt a b c := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold L1 L2 L3 dt <;> ring

/-- a critical zero `B` has `FF ≥ 0` wherever the function with `d1 = M` is above its tangent at `B` -/
theorem local_nonneg (p q r M d1 d2 d3 a0 b0 c0 a b c : ℝ) (hM : M ≤ d1) (ha : a ^ 2 < 1)
    (hT : 0 < dt a b c) (hD : 0 < dt a0 b0 c0) (h0 : FF p q r d1 d2 d3 a0 b0 c0 = 0)
    (hA : EA p q r d1 d2 d3 a0 b0 c0 = 0) (hB : EB p q r d1 d2 d3 a0 b0 c0 = 0)
    (hC : EC p q r d1 d2 d3 a0 b0 c0 = 0)
    (hcv : FF p q r M d2 d3 a0 b0 c0 + -2 / dt a0 b0 c0 ^ 2 *
      (EA p q r M d2 d3 a0 b0 c0 * (a - a0) + EB p q r M d2 d3 a0 b0 c0 * (b - b0) +
        EC p q r M d2 d3 a0 b0 c0 * (c - c0)) ≤ FF p q r M d2 d3 a b c) :
    0 ≤ FF p q r d1 d2 d3 a b c := by
  have hne := hD.ne'
  obtain ⟨t1, t2, t3⟩ := T_adj a0 b0 c0 1 p q
  have kA : EA p q r M d2 d3 a0 b0 c0 =
      -((d1 - M) * (L1 a0 b0 c0 1 p q * L2 a0 b0 c0 1 p q)) := by
    have h := EA_shift p q r M d1 d2 d3 a0 b0 c0
    linarith
  have kB : EB p q r M d2 d3 a0 b0 c0 =
      -((d1 - M) * (L1 a0 b0 c0 1 p q * L3 a0 b0 c0 1 p q)) := by
    have h := EB_shift p q r M d1 d2 d3 a0 b0 c0
    linarith
  have kC : EC p q r M d2 d3 a0 b0 c0 =
      -((d1 - M) * (L2 a0 b0 c0 1 p q * L3 a0 b0 c0 1 p q)) := by
    have h := EC_shift p q r M d1 d2 d3 a0 b0 c0
    linarith
  rw [kA, kB, kC] at hcv
  obtain ⟨l1, hl1⟩ : ∃ l, l = L1 a0 b0 c0 1 p q := ⟨_, rfl⟩
  rw [← hl1] at hcv t1 t2 t3
  obtain ⟨l2, hl2⟩ : ∃ l, l = L2 a0 b0 c0 1 p q := ⟨_, rfl⟩
  rw [← hl2] at hcv t1 t2 t3
  obtain ⟨l3, hl3⟩ : ∃ l, l = L3 a0 b0 c0 1 p q := ⟨_, rfl⟩
  rw [← hl3] at hcv t1 t2 t3
  refine cancel_d1 p q r d1 d2 d3 M a0 b0 c0 a b c (l1 / dt a0 b0 c0) (l2 / dt a0 b0 c0)
    (l3 / dt a0 b0 c0) _ hM ha hT hD ?_ ?_ ?_ h0 hcv ?_
  · calc l1 / dt a0 b0 c0 + a0 * (l2 / dt a0 b0 c0) + b0 * (l3 / dt a0 b0 c0)
        = (l1 + a0 * l2 + b0 * l3) / dt a0 b0 c0 := by ring
      _ = 1 := by rw [t1, mul_div_cancel_right₀ _ hne]
  · calc a0 * (l1 / dt a0 b0 c0) + l2 / dt a0 b0 c0 + c0 * (l3 / dt a0 b0 c0)
        = (a0 * l1 + l2 + c0 * l3) / dt a0 b0 c0 := by ring
      _ = p := by rw [t2, mul_div_cancel_right₀ _ hne]
  · calc b0 * (l1 / dt a0 b0 c0) + c0 * (l2 / dt a0 b0 c0) + l3 / dt a0 b0 c0
        = (b0 * l1 + c0 * l2 + l3) / dt a0 b0 c0 := by ring
      _ = q := by rw [t3, mul_div_cancel_right₀ _ hne]
  · ring

/-- `adj Sigma * Sigma = det Sigma`, entry by entry -/
theorem adj_Sigma (p q r : ℝ) :
    (L1 p q r 1 p q = dt p q r ∧ L1 p q r p 1 r = 0 ∧ L1 p q r q r 1 = 0) ∧
    (L2 p q r 1 p q = 0 ∧ L2 p q r p 1 r = dt p q r ∧ L2 p q r q r 1 = 0) ∧
    (L3 p q r 1 p q = 0 ∧ L3 p q r p 1 r = 0 ∧ L3 p q r q r 1 = dt p q r) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [L1, L2, L3, dt] <;> ring

/-- Sigma is critical for every `d` -/
theorem crit_Sigma (p q r d1 d2 d3 : ℝ) : EA p q r d1 d2 d3 p q r = 0 ∧
    EB p q r d1 d2 d3 p q r = 0 ∧ EC p q r d1 d2 d3 p q r = 0 := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩⟩ := adj_Sigma p q r
  refine ⟨?_, ?_, ?_⟩
  · unfold EA; rw [h1, h2, h3, h4, h5, h6]; ring
  · unfold EB; rw [h1, h2, h3, h7, h8, h9]; ring
  · unfold EC; rw [h4, h5, h6, h7, h8, h9]; ring

theorem FF_Sigma (p q r d1 d2 d3 : ℝ) (hd : 0 < dt p q r) :
    FF p q r d1 d2 d3 p q r = 0 := by
  have h : TR p q r d1 d2 d3 p q r = (d1 + d2 + d3 + 3) * dt p q r := by
    unfold TR adj trS dt; ring
  unfold FF
  rw [h, mul_div_cancel_right₀ _ hd.ne']
  ring

theorem ev_abs (f : ℕ → ℝ) (L ρ : ℝ) (hρ : 0 < ρ) (hf : Tendsto f atTop (𝓝 L)) :
    ∀ᶠ n in atTop, |f n - L| < ρ := by
  have h := Metric.tendsto_nhds.1 hf ρ hρ
  simpa only [Real.dist_eq] using h

/-- Second main lemma: critical zeros that tend to T0 are global minima for large n. -/
theorem glue (p q r : ℝ) (h : Good p q r) (d1 d2 d3 a b c : ℕ → ℝ)
    (hd1 : Tendsto d1 atTop atTop) (hd2 : Tendsto d2 atTop (𝓝 (-(1 / 2) / (1 - p ^ 2))))
    (hd3 : Tendsto d3 atTop (𝓝 (-(1 / 2) / (1 - q ^ 2))))
    (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q))
    (hc : Tendsto c atTop (𝓝 (2 * p * q - r)))
    (hF : ∀ n, FF p q r (d1 n) (d2 n) (d3 n) (a n) (b n) (c n) = 0)
    (hA : ∀ n, EA p q r (d1 n) (d2 n) (d3 n) (a n) (b n) (c n) = 0)
    (hB : ∀ n, EB p q r (d1 n) (d2 n) (d3 n) (a n) (b n) (c n) = 0)
    (hC : ∀ n, EC p q r (d1 n) (d2 n) (d3 n) (a n) (b n) (c n) = 0) :
    ∀ᶠ n in atTop, ∀ a' b' c' : ℝ, a' ^ 2 < 1 → b' ^ 2 < 1 → c' ^ 2 < 1 → 0 < dt a' b' c' →
      0 ≤ FF p q r (d1 n) (d2 n) (d3 n) a' b' c' := by
  by_contra hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (Filter.not_eventually.1 hcon)
  have hbad' : ∀ n, ∃ a' b' c' : ℝ, a' ^ 2 < 1 ∧ b' ^ 2 < 1 ∧ c' ^ 2 < 1 ∧ 0 < dt a' b' c' ∧
      FF p q r (d1 (φ n)) (d2 (φ n)) (d3 (φ n)) a' b' c' < 0 := by
    intro n
    by_contra hno
    refine hbad n fun a' b' c' h1 h2 h3 h4 => ?_
    by_contra h5
    exact hno ⟨a', b', c', h1, h2, h3, h4, not_le.1 h5⟩
  choose a' b' c' ha' hb' hc' hT' hneg using hbad'
  have hp : 0 < 1 - p ^ 2 := sub_pos.2 h.hp
  have hq : 0 < 1 - q ^ 2 := sub_pos.2 h.hq
  have hφt := hφ.tendsto_atTop
  have hd1' := hd1.comp hφt
  have hd2' := hd2.comp hφt
  have hd3' := hd3.comp hφt
  obtain ⟨M, η, ε, hη, hε, hQ⟩ := QS_lower p q r (1 / 2) hp hq h.hd (by norm_num) (by norm_num)
  have hhalf : -(1 - (1 / 2 : ℝ)) = -(1 / 2) := by norm_num
  rw [hhalf] at hQ
  have hlim : -(1 / 2) / (1 - p ^ 2) * (1 - p ^ 2) + -(1 / 2) / (1 - q ^ 2) * (1 - q ^ 2) =
      (-1 : ℝ) := by
    rw [div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hq.ne']
    norm_num
  have hV : ∀ᶠ n in atTop, ∀ g1 g2 g3 : ℝ, η * (g1 ^ 2 + g2 ^ 2 + g3 ^ 2) ≤
      QS p q r M ((d2 ∘ φ) n) ((d3 ∘ φ) n) g1 g2 g3 := by
    filter_upwards [ev_abs _ _ ε hε hd2', ev_abs _ _ ε hε hd3'] with n h1 h2
    exact hQ _ _ h1.le h2.le
  obtain ⟨ψ, hψ, hA', hB', hC'⟩ := far_field p q r _ _ M η h.hd hlim (d1 ∘ φ) (d2 ∘ φ) (d3 ∘ φ)
    a' b' c' hd1' hd2' hd3' ha' hb' hc' hT' hη hV (fun n => (hneg n).le)
  have hψt := hψ.tendsto_atTop
  have hd1'' := hd1'.comp hψt
  have hd2'' := hd2'.comp hψt
  have hd3'' := hd3'.comp hψt
  rcases hC' with hC' | hC'
  · obtain ⟨M1, ρ, hρ, hL⟩ := local_convex p q r r h (Or.inl rfl)
    obtain ⟨n, h1, h2, h3, h4, h5, h6⟩ :=
      ((hd1''.eventually_ge_atTop M1).and ((ev_abs _ _ ρ hρ hd2'').and
        ((ev_abs _ _ ρ hρ hd3'').and ((ev_abs _ _ ρ hρ hA').and
          ((ev_abs _ _ ρ hρ hB').and (ev_abs _ _ ρ hρ hC')))))).exists
    have h0 : ∀ z : ℝ, |z - z| < ρ := fun z => by rw [sub_self, abs_zero]; exact hρ
    obtain ⟨_, hT, hcv⟩ := hL _ _ p q r _ _ _ h2 h3 (h0 p) (h0 q) (h0 r) h4 h5 h6
    obtain ⟨z1, z2, z3⟩ := crit_Sigma p q r (d1 (φ (ψ n))) (d2 (φ (ψ n))) (d3 (φ (ψ n)))
    exact absurd (local_nonneg p q r M1 (d1 (φ (ψ n))) (d2 (φ (ψ n))) (d3 (φ (ψ n))) p q r
      (a' (ψ n)) (b' (ψ n)) (c' (ψ n)) h1 (ha' (ψ n)) hT h.hd (FF_Sigma p q r _ _ _ h.hd)
      z1 z2 z3 hcv) (not_le.2 (hneg (ψ n)))
  · obtain ⟨M1, ρ, hρ, hL⟩ := local_convex p q r (2 * p * q - r) h (Or.inr rfl)
    have hat := (ha.comp hφt).comp hψt
    have hbt := (hb.comp hφt).comp hψt
    have hct := (hc.comp hφt).comp hψt
    obtain ⟨n, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      ((hd1''.eventually_ge_atTop M1).and ((ev_abs _ _ ρ hρ hd2'').and
        ((ev_abs _ _ ρ hρ hd3'').and ((ev_abs _ _ ρ hρ hA').and
          ((ev_abs _ _ ρ hρ hB').and ((ev_abs _ _ ρ hρ hC').and
            ((ev_abs _ _ ρ hρ hat).and ((ev_abs _ _ ρ hρ hbt).and
              (ev_abs _ _ ρ hρ hct))))))))).exists
    obtain ⟨hD, hT, hcv⟩ := hL _ _ _ _ _ _ _ _ h2 h3 h7 h8 h9 h4 h5 h6
    exact absurd (local_nonneg p q r M1 (d1 (φ (ψ n))) (d2 (φ (ψ n))) (d3 (φ (ψ n)))
      (a (φ (ψ n))) (b (φ (ψ n))) (c (φ (ψ n))) (a' (ψ n)) (b' (ψ n)) (c' (ψ n)) h1 (ha' (ψ n))
      hT hD (hF _) (hA _) (hB _) (hC _) hcv) (not_le.2 (hneg (ψ n)))

noncomputable def jX (p q α β x : ℝ) : ℝ := p * β + q * α + x * α * β

noncomputable def aX (p α x : ℝ) : ℝ := -2 * p * α - x * α ^ 2

noncomputable def kA (a b u α β : ℝ) : ℝ := -((1 - b ^ 2) * α + (a * b - u) * β)

noncomputable def kB (a b u α β : ℝ) : ℝ := -((a * b - u) * α + (1 - a ^ 2) * β)

noncomputable def e0 (p q r u : ℝ) : ℝ := (1 - p ^ 2) * (1 - q ^ 2) - (u - p * q) * (r - p * q)

noncomputable def d0 (p q u : ℝ) : ℝ := (1 - p ^ 2) * (1 - q ^ 2) - (u - p * q) ^ 2

noncomputable def l2X (p q r α β x u : ℝ) : ℝ :=
  p * (β * u - α) + aX q β x + r * jX p q α β x

noncomputable def l3X (p q r α β x u : ℝ) : ℝ :=
  p * (α * u - β) + jX p q α β x + r * aX p α x

noncomputable def n2X (p q r α β x u : ℝ) : ℝ :=
  q * (β * u - α) + r * aX q β x + jX p q α β x

noncomputable def n3X (p q r α β x u : ℝ) : ℝ :=
  q * (α * u - β) + r * jX p q α β x + aX p α x

noncomputable def dX (p q α β x u : ℝ) : ℝ := 2 * u * jX p q α β x + aX p α x + aX q β x

theorem L2s (p q α β x u : ℝ) : L2 (p + x * α) (q + x * β) u 1 p q =
    x * kA (p + x * α) (q + x * β) u α β := by unfold L2 kA; ring

theorem L3s (p q α β x u : ℝ) : L3 (p + x * α) (q + x * β) u 1 p q =
    x * kB (p + x * α) (q + x * β) u α β := by unfold L3 kB; ring

theorem L2p (p q r α β x u : ℝ) : L2 (p + x * α) (q + x * β) u p 1 r =
    e0 p q r u + x * l2X p q r α β x u := by unfold L2 l2X e0 aX jX; ring

theorem L3p (p q r α β x u : ℝ) : L3 (p + x * α) (q + x * β) u p 1 r =
    (1 - p ^ 2) * (r - u) + x * l3X p q r α β x u := by unfold L3 l3X aX jX; ring

theorem L2q (p q r α β x u : ℝ) : L2 (p + x * α) (q + x * β) u q r 1 =
    (1 - q ^ 2) * (r - u) + x * n2X p q r α β x u := by unfold L2 n2X aX jX; ring

theorem L3q (p q r α β x u : ℝ) : L3 (p + x * α) (q + x * β) u q r 1 =
    e0 p q r u + x * n3X p q r α β x u := by unfold L3 n3X e0 aX jX; ring

theorem dtX (p q α β x u : ℝ) : dt (p + x * α) (q + x * β) u =
    d0 p q u + x * dX p q α β x u := by unfold dt dX d0 aX jX; ring

/-- right hand side of the third critical equation -/
noncomputable def R3 (p q r a b u : ℝ) : ℝ :=
  dt a b u * (a * b - u) - ((b * u - a) * L3 a b u 1 p q + (1 - b ^ 2) * L3 a b u p 1 r +
    (a * b - u) * L3 a b u q r 1)

noncomputable def R3X (p q r α β x u : ℝ) : ℝ :=
  dX p q α β x u * ((p + x * α) * (q + x * β) - u) + d0 p q u * jX p q α β x -
    ((q + x * β) * u - (p + x * α)) * kB (p + x * α) (q + x * β) u α β -
    (aX q β x * ((1 - p ^ 2) * (r - u) + x * l3X p q r α β x u) +
      (1 - q ^ 2) * l3X p q r α β x u) -
    (jX p q α β x * (e0 p q r u + x * n3X p q r α β x u) + (p * q - u) * n3X p q r α β x u)

theorem R3_eq (p q r α β x u : ℝ) : R3 p q r (p + x * α) (q + x * β) u =
    -(r - u) * ((1 - p ^ 2) * (1 - q ^ 2) + (u - p * q) ^ 2) + x * R3X p q r α β x u := by
  have h1 : (p + x * α) * (q + x * β) - u = (p * q - u) + x * jX p q α β x := by
    unfold jX; ring
  have h2 : 1 - (q + x * β) ^ 2 = (1 - q ^ 2) + x * aX q β x := by unfold aX; ring
  have h3 : d0 p q u * (p * q - u) - (1 - q ^ 2) * ((1 - p ^ 2) * (r - u)) -
      (p * q - u) * e0 p q r u =
      -(r - u) * ((1 - p ^ 2) * (1 - q ^ 2) + (u - p * q) ^ 2) := by
    unfold d0 e0; ring
  unfold R3 R3X
  rw [L3s, L3p, L3q, dtX, h1, h2]
  linear_combination h3

noncomputable def Q1 (a b u α β : ℝ) : ℝ :=
  α ^ 2 * (1 - b ^ 2) + β ^ 2 * (1 - a ^ 2) + 2 * α * β * (a * b - u)

noncomputable def W2 (p r a b c : ℝ) : ℝ :=
  (a - p) ^ 2 * (1 - c ^ 2) + (c - r) ^ 2 * (1 - a ^ 2) + 2 * (a - p) * (c - r) * (a * c - b)

noncomputable def C0 (p q r a b c : ℝ) : ℝ := trS p q r a b c - 3 * dt a b c

noncomputable def W2X (p q r α β x u : ℝ) : ℝ :=
  x * α ^ 2 * (1 - u ^ 2) + (u - r) ^ 2 * aX p α x +
    2 * α * (u - r) * ((p + x * α) * u - (q + x * β))

noncomputable def C0X (p q r α β x u : ℝ) : ℝ :=
  aX p α x + aX q β x + 2 * p * (β * u - α) + 2 * q * (α * u - β) + 2 * r * jX p q α β x -
    3 * dX p q α β x u

theorem W2_eq (p q r α β x u : ℝ) : W2 p r (p + x * α) (q + x * β) u =
    (1 - p ^ 2) * (u - r) ^ 2 + x * W2X p q r α β x u := by unfold W2 W2X aX; ring

theorem C0_eq (p q r α β x u : ℝ) : C0 p q r (p + x * α) (q + x * β) u =
    2 * (u - r) * (u - p * q) + x * C0X p q r α β x u := by
  unfold C0 trS C0X
  rw [dtX]
  unfold dX d0 aX jX; ring

/-- FF with the factor x^2 of the first term shown -/
theorem FF_form (p q r d1 d2 d3 α β x u : ℝ) (hd : dt (p + x * α) (q + x * β) u ≠ 0) :
    FF p q r d1 d2 d3 (p + x * α) (q + x * β) u =
      (x * (x * d1) * Q1 (p + x * α) (q + x * β) u α β + d2 * W2 p r (p + x * α) (q + x * β) u +
        d3 * W2 q r (q + x * β) (p + x * α) u + C0 p q r (p + x * α) (q + x * β) u) /
        dt (p + x * α) (q + x * β) u +
      Real.log (dt (p + x * α) (q + x * β) u) - Real.log (dt p q r) := by
  have h1 : adj (p + x * α) (q + x * β) u 1 p q = dt (p + x * α) (q + x * β) u +
      x ^ 2 * Q1 (p + x * α) (q + x * β) u α β := by unfold adj dt Q1; ring
  have h2 : ∀ a b : ℝ, adj a b u p 1 r = dt a b u + W2 p r a b u := by
    intro a b; unfold adj dt W2; ring
  have h3 : ∀ a b : ℝ, adj a b u q r 1 = dt a b u + W2 q r b a u := by
    intro a b; unfold adj dt W2; ring
  unfold FF TR C0
  rw [h1, h2, h3]
  generalize dt (p + x * α) (q + x * β) u = D at hd ⊢
  field_simp
  ring

/-- EC in the same shape -/
theorem EC_form (p q r d1 d2 d3 α β x u : ℝ) :
    EC p q r d1 d2 d3 (p + x * α) (q + x * β) u =
      x * (x * d1) * (kA (p + x * α) (q + x * β) u α β * kB (p + x * α) (q + x * β) u α β) +
        d2 * (L2 (p + x * α) (q + x * β) u p 1 r * L3 (p + x * α) (q + x * β) u p 1 r) +
        d3 * (L2 (p + x * α) (q + x * β) u q r 1 * L3 (p + x * α) (q + x * β) u q r 1) -
        R3 p q r (p + x * α) (q + x * β) u := by
  unfold EC R3
  rw [L2s]
  have h := L3s p q α β x u
  linear_combination (d1 * x * kA (p + x * α) (q + x * β) u α β) * h

noncomputable def M2X (p q r α β x u : ℝ) : ℝ :=
  l2X p q r α β x u * ((1 - p ^ 2) * (r - u) + x * l3X p q r α β x u) +
    e0 p q r u * l3X p q r α β x u

noncomputable def M3X (p q r α β x u : ℝ) : ℝ :=
  n2X p q r α β x u * (e0 p q r u + x * n3X p q r α β x u) +
    (1 - q ^ 2) * (r - u) * n3X p q r α β x u

noncomputable def sS (p q r : ℝ) : ℝ := (1 - p ^ 2) * (1 - q ^ 2) + (r - p * q) ^ 2

noncomputable def uU (p q r u d2 d3 : ℝ) : ℝ :=
  (u - r) * ((d2 * (1 - p ^ 2) + d3 * (1 - q ^ 2)) * (sS p q r - 2 * (r - p * q) ^ 2) +
    2 * sS p q r + 2 * (r - p * q) * (u - (2 * p * q - r)) - 4 * (r - p * q) ^ 2)

noncomputable def JJ (p q r α β x u e d2 d3 : ℝ) : ℝ :=
  (2 * (r - p * q) - (u - (2 * p * q - r))) *
    (e * (sS p q r * Q1 (p + x * α) (q + x * β) u α β - 2 * (r - p * q) *
        (kA (p + x * α) (q + x * β) u α β * kB (p + x * α) (q + x * β) u α β)) +
      d2 * (sS p q r * W2X p q r α β x u - 2 * (r - p * q) * M2X p q r α β x u) +
      d3 * (sS p q r * W2X q p r β α x u - 2 * (r - p * q) * M3X p q r α β x u) +
      (sS p q r * C0X p q r α β x u + 2 * (r - p * q) * R3X p q r α β x u)) -
    dX p q α β x u * uU p q r u d2 d3

theorem JJ_zero (p q r d1 d2 d3 α β x u : ℝ) (hx : x ≠ 0)
    (hd : dt (p + x * α) (q + x * β) u ≠ 0)
    (hF : FF p q r d1 d2 d3 (p + x * α) (q + x * β) u = 0)
    (hC : EC p q r d1 d2 d3 (p + x * α) (q + x * β) u = 0)
    (he : dt (p + x * α) (q + x * β) u = dt p q r) :
    JJ p q r α β x u (x * d1) d2 d3 = 0 := by
  rw [FF_form p q r d1 d2 d3 α β x u hd, he, add_sub_cancel_right, ← he,
    div_eq_zero_iff, or_iff_left hd, W2_eq, W2_eq q p r β α x u, C0_eq] at hF
  rw [EC_form, L2p, L3p, L2q, L3q, R3_eq] at hC
  rw [dtX] at he
  refine (mul_eq_zero.1 (?_ : x * JJ p q r α β x u (x * d1) d2 d3 = 0)).resolve_left hx
  unfold JJ M2X M3X
  generalize x * d1 = e at *
  generalize Q1 (p + x * α) (q + x * β) u α β = q1 at *
  generalize kA (p + x * α) (q + x * β) u α β = k1 at *
  generalize kB (p + x * α) (q + x * β) u α β = k2 at *
  generalize W2X p q r α β x u = w2 at *
  generalize W2X q p r β α x u = w3 at *
  generalize C0X p q r α β x u = c0 at *
  generalize R3X p q r α β x u = r3 at *
  generalize l2X p q r α β x u = l2 at *
  generalize l3X p q r α β x u = l3 at *
  generalize n2X p q r α β x u = n2 at *
  generalize n3X p q r α β x u = n3 at *
  generalize dX p q α β x u = dx at *
  unfold d0 dt at he
  unfold uU sS
  unfold e0 at *
  linear_combination
    (2 * (r - p * q) - (u - (2 * p * q - r))) *
      ((1 - p ^ 2) * (1 - q ^ 2) + (r - p * q) ^ 2) * hF -
    (2 * (r - p * q) - (u - (2 * p * q - r))) * (2 * (r - p * q)) * hC -
    (u - r) * ((d2 * (1 - p ^ 2) + d3 * (1 - q ^ 2)) *
      ((1 - p ^ 2) * (1 - q ^ 2) + (r - p * q) ^ 2 - 2 * (r - p * q) ^ 2) +
      2 * ((1 - p ^ 2) * (1 - q ^ 2) + (r - p * q) ^ 2) +
      2 * (r - p * q) * (u - (2 * p * q - r)) - 4 * (r - p * q) ^ 2) * he

theorem v1_eq (p q g : ℝ) : sS p q (p * q + g) * Q1 (p + 0 * (-(q * g * (1 - p ^ 2)))) (q + 0 * (-(p * g * (1 - q ^ 2)))) (p * q - g) (-(q * g * (1 - p ^ 2))) (-(p * g * (1 - q ^ 2))) -
      2 * (p * q + g - p * q) * (kA (p + 0 * (-(q * g * (1 - p ^ 2)))) (q + 0 * (-(p * g * (1 - q ^ 2)))) (p * q - g) (-(q * g * (1 - p ^ 2))) (-(p * g * (1 - q ^ 2))) *
        kB (p + 0 * (-(q * g * (1 - p ^ 2)))) (q + 0 * (-(p * g * (1 - q ^ 2)))) (p * q - g) (-(q * g * (1 - p ^ 2))) (-(p * g * (1 - q ^ 2)))) = (-g ^ 2 * (1 - p ^ 2) * (1 - q ^ 2) * (2 * p ^ 2 * q ^ 2 - p ^ 2 - q ^ 2) *
      ((1 - p ^ 2) * (1 - q ^ 2) - g ^ 2)) := by
  unfold sS Q1 kA kB; ring

theorem v2_eq (p q g : ℝ) : sS p q (p * q + g) * W2X p q (p * q + g) (-(q * g * (1 - p ^ 2))) (-(p * g * (1 - q ^ 2))) 0 (p * q - g) -
      2 * (p * q + g - p * q) * M2X p q (p * q + g) (-(q * g * (1 - p ^ 2))) (-(p * g * (1 - q ^ 2))) 0 (p * q - g) = (2 * g ^ 2 * q * (1 - p ^ 2) * (-g ^ 3 * p - g ^ 2 * p ^ 2 * q + g ^ 2 * q - 7 * g * p ^ 3 * q ^ 2 +
      7 * g * p ^ 3 + 7 * g * p * q ^ 2 - 7 * g * p + p ^ 4 * q ^ 3 - p ^ 4 * q - 2 * p ^ 2 * q ^ 3 +
      2 * p ^ 2 * q + q ^ 3 - q)) := by
  unfold sS W2X M2X l2X l3X e0 aX jX; ring

theorem v3_eq (p q g : ℝ) : sS p q (p * q + g) * W2X q p (p * q + g) (-(p * g * (1 - q ^ 2))) (-(q * g * (1 - p ^ 2))) 0 (p * q - g) -
      2 * (p * q + g - p * q) * M3X p q (p * q + g) (-(q * g * (1 - p ^ 2))) (-(p * g * (1 - q ^ 2))) 0 (p * q - g) = (2 * g ^ 2 * p * (1 - q ^ 2) * (-g ^ 3 * q - g ^ 2 * p * q ^ 2 + g ^ 2 * p - 7 * g * p ^ 2 * q ^ 3 +
      7 * g * p ^ 2 * q + 7 * g * q ^ 3 - 7 * g * q + p ^ 3 * q ^ 4 - 2 * p ^ 3 * q ^ 2 + p ^ 3 -
      p * q ^ 4 + 2 * p * q ^ 2 - p)) := by
  unfold sS W2X M3X n2X n3X e0 aX jX; ring

theorem v0_eq (p q g : ℝ) : sS p q (p * q + g) * C0X p q (p * q + g) (-(q * g * (1 - p ^ 2))) (-(p * g * (1 - q ^ 2))) 0 (p * q - g) +
      2 * (p * q + g - p * q) * R3X p q (p * q + g) (-(q * g * (1 - p ^ 2))) (-(p * g * (1 - q ^ 2))) 0 (p * q - g) = (-4 * g * (2 * g ^ 3 * p ^ 2 * q ^ 2 - g ^ 3 * p ^ 2 - g ^ 3 * q ^ 2 + 3 * g ^ 2 * p ^ 3 * q ^ 3 -
      3 * g ^ 2 * p ^ 3 * q - 3 * g ^ 2 * p * q ^ 3 + 3 * g ^ 2 * p * q - 2 * g * p ^ 4 * q ^ 4 +
      3 * g * p ^ 4 * q ^ 2 - g * p ^ 4 + 3 * g * p ^ 2 * q ^ 4 - 4 * g * p ^ 2 * q ^ 2 +
      g * p ^ 2 - g * q ^ 4 + g * q ^ 2 + p ^ 5 * q ^ 5 - 2 * p ^ 5 * q ^ 3 + p ^ 5 * q -
      2 * p ^ 3 * q ^ 5 + 4 * p ^ 3 * q ^ 3 - 2 * p ^ 3 * q + p * q ^ 5 - 2 * p * q ^ 3 + p * q)) := by
  have h1 : C0X p q (p * q + g) (-(q * g * (1 - p ^ 2))) (-(p * g * (1 - q ^ 2))) 0 (p * q - g) = -2 * g * (-6 * g * p ^ 2 * q ^ 2 +
      3 * g * p ^ 2 + 3 * g * q ^ 2 + 2 * p ^ 3 * q ^ 3 - 2 * p ^ 3 * q - 2 * p * q ^ 3 +
      2 * p * q) := by unfold C0X dX aX jX; ring
  have h2 : R3X p q (p * q + g) (-(q * g * (1 - p ^ 2))) (-(p * g * (1 - q ^ 2))) 0 (p * q - g) = -g * (10 * g ^ 2 * p ^ 2 * q ^ 2 -
      5 * g ^ 2 * p ^ 2 - 5 * g ^ 2 * q ^ 2 + 4 * g * p ^ 3 * q ^ 3 - 4 * g * p ^ 3 * q -
      4 * g * p * q ^ 3 + 4 * g * p * q + 2 * p ^ 4 * q ^ 4 - 3 * p ^ 4 * q ^ 2 + p ^ 4 -
      3 * p ^ 2 * q ^ 4 + 4 * p ^ 2 * q ^ 2 - p ^ 2 + q ^ 4 - q ^ 2) := by
    unfold R3X dX kB l3X n3X d0 e0 aX jX; ring
  rw [h1, h2]
  unfold sS; ring

/-- the value of the obstruction at the limit point -/
theorem JJ_val (p q g e d2 d3 : ℝ) (he : e * ((1 - p ^ 2) * (1 - q ^ 2)) = 1)
    (h2 : 2 * (1 - p ^ 2) * d2 = -1) (h3 : 2 * (1 - q ^ 2) * d3 = -1) :
    JJ p q (p * q + g) (-(q * g * (1 - p ^ 2))) (-(p * g * (1 - q ^ 2))) 0 (p * q - g) e d2 d3 *
      ((1 - p ^ 2) * (1 - q ^ 2)) =
      -4 * g ^ 4 * p * q * ((1 - p ^ 2) * (1 - q ^ 2) - g ^ 2) * ((1 - p ^ 2) * (1 - q ^ 2)) := by
  have hs : d2 * (1 - p ^ 2) + d3 * (1 - q ^ 2) = -1 := by linarith
  have hu : uU p q (p * q + g) (p * q - g) d2 d3 = -2 * g * ((1 - p ^ 2) * (1 - q ^ 2) - g ^ 2) := by
    unfold uU
    rw [hs]
    unfold sS; ring
  have hdx : dX p q (-(q * g * (1 - p ^ 2))) (-(p * g * (1 - q ^ 2))) 0 (p * q - g) =
      (2 * g * (-2 * g * p ^ 2 * q ^ 2 + g * p ^ 2 + g * q ^ 2 + 2 * p ^ 3 * q ^ 3 - 2 * p ^ 3 * q -
      2 * p * q ^ 3 + 2 * p * q)) := by
    unfold dX aX jX; ring
  unfold JJ
  rw [v1_eq, v2_eq, v3_eq, v0_eq, hu, hdx]
  linear_combination (2 * g * (-g ^ 2 * (1 - p ^ 2) * (1 - q ^ 2) * (2 * p ^ 2 * q ^ 2 - p ^ 2 - q ^ 2) *
      ((1 - p ^ 2) * (1 - q ^ 2) - g ^ 2))) * he +
    (g * (1 - q ^ 2) * (2 * g ^ 2 * q * (1 - p ^ 2) * (-g ^ 3 * p - g ^ 2 * p ^ 2 * q + g ^ 2 * q - 7 * g * p ^ 3 * q ^ 2 +
      7 * g * p ^ 3 + 7 * g * p * q ^ 2 - 7 * g * p + p ^ 4 * q ^ 3 - p ^ 4 * q - 2 * p ^ 2 * q ^ 3 +
      2 * p ^ 2 * q + q ^ 3 - q))) * h2 +
    (g * (1 - p ^ 2) * (2 * g ^ 2 * p * (1 - q ^ 2) * (-g ^ 3 * q - g ^ 2 * p * q ^ 2 + g ^ 2 * p - 7 * g * p ^ 2 * q ^ 3 +
      7 * g * p ^ 2 * q + 7 * g * q ^ 3 - 7 * g * q + p ^ 3 * q ^ 4 - 2 * p ^ 3 * q ^ 2 + p ^ 3 -
      p * q ^ 4 + 2 * p * q ^ 2 - p))) * h3

theorem cont_JJ (p q r α β : ℝ) : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
    JJ p q r α β z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  have c1 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => jX p q α β z.1 := by unfold jX; fun_prop
  have c2 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => aX p α z.1 := by unfold aX; fun_prop
  have c3 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => aX q β z.1 := by unfold aX; fun_prop
  have c4 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => l2X p q r α β z.1 z.2.1 := by
    unfold l2X; fun_prop
  have c5 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => l3X p q r α β z.1 z.2.1 := by
    unfold l3X; fun_prop
  have c6 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => n2X p q r α β z.1 z.2.1 := by
    unfold n2X; fun_prop
  have c7 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => n3X p q r α β z.1 z.2.1 := by
    unfold n3X; fun_prop
  have c8 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => dX p q α β z.1 z.2.1 := by
    unfold dX; fun_prop
  have c9 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => e0 p q r z.2.1 := by unfold e0; fun_prop
  have c10 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => d0 p q z.2.1 := by unfold d0; fun_prop
  have k1 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
      kA (p + z.1 * α) (q + z.1 * β) z.2.1 α β := by unfold kA; fun_prop
  have k2 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
      kB (p + z.1 * α) (q + z.1 * β) z.2.1 α β := by unfold kB; fun_prop
  have k3 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
      Q1 (p + z.1 * α) (q + z.1 * β) z.2.1 α β := by unfold Q1; fun_prop
  have m1 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => W2X p q r α β z.1 z.2.1 := by
    unfold W2X; fun_prop
  have m2 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => W2X q p r β α z.1 z.2.1 := by
    unfold W2X; fun_prop
  have m3 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => C0X p q r α β z.1 z.2.1 := by
    unfold C0X; fun_prop
  have m4 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => R3X p q r α β z.1 z.2.1 := by
    unfold R3X; fun_prop
  have m5 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => M2X p q r α β z.1 z.2.1 := by
    unfold M2X; fun_prop
  have m6 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ => M3X p q r α β z.1 z.2.1 := by
    unfold M3X; fun_prop
  have m7 : Continuous fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
      uU p q r z.2.1 z.2.2.2.1 z.2.2.2.2 := by unfold uU; fun_prop
  unfold JJ
  fun_prop

theorem det_ne (p q r : ℝ) (h : Good p q r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x u d1 d2 d3 : ℝ, 0 < x → x < δ → |u - (2 * p * q - r)| < δ →
      |x * d1 - 1 / ((1 - p ^ 2) * (1 - q ^ 2))| < δ →
      |d2 - -(1 / 2) / (1 - p ^ 2)| < δ → |d3 - -(1 / 2) / (1 - q ^ 2)| < δ →
      FF p q r d1 d2 d3 (ca p q r x) (cb p q r x) u = 0 →
      EA p q r d1 d2 d3 (ca p q r x) (cb p q r x) u = 0 →
      EB p q r d1 d2 d3 (ca p q r x) (cb p q r x) u = 0 →
      EC p q r d1 d2 d3 (ca p q r x) (cb p q r x) u = 0 →
      dt (ca p q r x) (cb p q r x) u ≠ dt p q r := by
  have hA : 0 < 1 - p ^ 2 := by linarith [h.hp]
  have hB : 0 < 1 - q ^ 2 := by linarith [h.hq]
  have hg := h.g0
  have hval := JJ_val p q (r - p * q) (1 / ((1 - p ^ 2) * (1 - q ^ 2))) (-(1 / 2) / (1 - p ^ 2))
    (-(1 / 2) / (1 - q ^ 2)) (by field_simp) (by field_simp) (by field_simp)
  rw [show p * q + (r - p * q) = r by ring, show p * q - (r - p * q) = 2 * p * q - r by ring]
    at hval
  have hD : 0 < (1 - p ^ 2) * (1 - q ^ 2) - (r - p * q) ^ 2 := by
    have := h.hd
    unfold dt at this
    linarith [show (1 - p ^ 2) * (1 - q ^ 2) - (r - p * q) ^ 2 =
      1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2 by ring]
  have hne : JJ p q r (-(q * (r - p * q) * (1 - p ^ 2))) (-(p * (r - p * q) * (1 - q ^ 2))) 0
      (2 * p * q - r) (1 / ((1 - p ^ 2) * (1 - q ^ 2))) (-(1 / 2) / (1 - p ^ 2))
      (-(1 / 2) / (1 - q ^ 2)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hval
    have h4 : -4 * (r - p * q) ^ 4 * p * q * ((1 - p ^ 2) * (1 - q ^ 2) - (r - p * q) ^ 2) *
        ((1 - p ^ 2) * (1 - q ^ 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hg)) h.p0) h.q0) hD.ne')
        (mul_pos hA hB).ne'
    exact h4 hval.symm
  have hev := ((cont_JJ p q r (-(q * (r - p * q) * (1 - p ^ 2)))
    (-(p * (r - p * q) * (1 - q ^ 2)))).continuousAt (x := (0, 2 * p * q - r,
      1 / ((1 - p ^ 2) * (1 - q ^ 2)), -(1 / 2) / (1 - p ^ 2),
      -(1 / 2) / (1 - q ^ 2)))).eventually_ne hne
  have hev2 : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ × ℝ in 𝓝 (0, 2 * p * q - r,
      1 / ((1 - p ^ 2) * (1 - q ^ 2)), -(1 / 2) / (1 - p ^ 2), -(1 / 2) / (1 - q ^ 2)),
      dt (p + z.1 * (-(q * (r - p * q) * (1 - p ^ 2))))
        (q + z.1 * (-(p * (r - p * q) * (1 - q ^ 2)))) z.2.1 ≠ 0 := by
    refine ContinuousAt.eventually_ne ?_ ?_
    · refine Continuous.continuousAt ?_
      unfold dt
      fun_prop
    · have h5 : dt (p + 0 * (-(q * (r - p * q) * (1 - p ^ 2))))
          (q + 0 * (-(p * (r - p * q) * (1 - q ^ 2)))) (2 * p * q - r) =
          (1 - p ^ 2) * (1 - q ^ 2) - (r - p * q) ^ 2 := by unfold dt; ring
      change dt (p + 0 * (-(q * (r - p * q) * (1 - p ^ 2))))
          (q + 0 * (-(p * (r - p * q) * (1 - q ^ 2)))) (2 * p * q - r) ≠ 0
      rw [h5]
      exact hD.ne'
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and hev2)
  refine ⟨δ, hδ, fun x u d1 d2 d3 hx hxδ hu he h2 h3 hF _ _ hC heq => ?_⟩
  have hca : ca p q r x = p + x * (-(q * (r - p * q) * (1 - p ^ 2))) := by unfold ca; ring
  have hcb : cb p q r x = q + x * (-(p * (r - p * q) * (1 - q ^ 2))) := by unfold cb; ring
  rw [hca, hcb] at hF hC heq
  have hz := hball (y := (x, u, x * d1, d2, d3)) (by
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨by rw [sub_zero, abs_of_pos hx]; exact hxδ, hu, he, h2, h3⟩)
  exact hz.1 (JJ_zero p q r d1 d2 d3 _ _ x u hx.ne' hz.2 hF hC heq)

/-- The two terms of the tie function at x = 0, after the critical equation fixes `l`. -/
theorem G0_form (D g m l : ℝ) (hm : m ^ 2 < D) (hmg : m * g < D)
    (hl : l * (D - m * g) = -(D + m ^ 2)) :
    (m - g) ^ 2 * l / (D - m ^ 2) + 2 * m * (m - g) / (D - m ^ 2) =
      (m ^ 2 - g ^ 2) / (D - m * g) := by
  have h1 : D - m ^ 2 ≠ 0 := by linarith
  have h2 : D - m * g ≠ 0 := by linarith
  rw [← add_div, div_eq_div_iff h1 h2]
  linear_combination (m - g) ^ 2 * hl

theorem mul_lt_of_sq_lt (D g m : ℝ) (hg : g ^ 2 < D) (hm : m ^ 2 < D) : m * g < D := by
  nlinarith [sq_nonneg (m - g)]

theorem G0_neg (D g m : ℝ) (hg : g ^ 2 < D) (hm : m ^ 2 < D) (h : g * (m + g) < 0) :
    (m ^ 2 - g ^ 2) / (D - m * g) + Real.log ((D - m ^ 2) / (D - g ^ 2)) < 0 := by
  have h1 : 0 < D - m ^ 2 := by linarith
  have h2 : 0 < D - g ^ 2 := by linarith
  have h3 : 0 < D - m * g := by linarith [mul_lt_of_sq_lt D g m hg hm]
  have hne : m ≠ g := by
    rintro rfl
    nlinarith [sq_nonneg m]
  have hsq : 0 < (m - g) ^ 2 := by
    have := sub_ne_zero.2 hne
    positivity
  have h4 := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  have h5 : (m ^ 2 - g ^ 2) / (D - m * g) + ((D - m ^ 2) / (D - g ^ 2) - 1) =
      g * (m + g) * (m - g) ^ 2 / ((D - m * g) * (D - g ^ 2)) := by
    field_simp
    ring
  have h6 : g * (m + g) * (m - g) ^ 2 / ((D - m * g) * (D - g ^ 2)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h hsq)
      (mul_pos h3 h2)
  linarith

theorem G0_pos (D g m : ℝ) (hg : g ^ 2 < D) (hm : m ^ 2 < D) (h : m * (m + g) < 0) :
    0 < (m ^ 2 - g ^ 2) / (D - m * g) + Real.log ((D - m ^ 2) / (D - g ^ 2)) := by
  have h1 : 0 < D - m ^ 2 := by linarith
  have h2 : 0 < D - g ^ 2 := by linarith
  have h3 : 0 < D - m * g := by linarith [mul_lt_of_sq_lt D g m hg hm]
  have hne : m ≠ g := by
    rintro rfl
    nlinarith [sq_nonneg m]
  have hsq : 0 < (m - g) ^ 2 := by
    have := sub_ne_zero.2 hne
    positivity
  have h4 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  have h4' : Real.log ((D - m ^ 2) / (D - g ^ 2)) = -Real.log ((D - g ^ 2) / (D - m ^ 2)) := by
    rw [← Real.log_inv, inv_div]
  have h5 : (m ^ 2 - g ^ 2) / (D - m * g) - ((D - g ^ 2) / (D - m ^ 2) - 1) =
      -(m * (m + g)) * (m - g) ^ 2 / ((D - m * g) * (D - m ^ 2)) := by
    field_simp
    ring
  have h6 : 0 < -(m * (m + g)) * (m - g) ^ 2 / ((D - m * g) * (D - m ^ 2)) :=
    div_pos (mul_pos (by linarith) hsq) (mul_pos h3 h1)
  rw [h4']
  linarith

noncomputable def al (p q r : ℝ) : ℝ := -(q * (r - p * q) * (1 - p ^ 2))

noncomputable def be (p q r : ℝ) : ℝ := -(p * (r - p * q) * (1 - q ^ 2))

theorem ca_eq (p q r x : ℝ) : ca p q r x = p + x * al p q r := by unfold ca al; ring

theorem cb_eq (p q r x : ℝ) : cb p q r x = q + x * be p q r := by unfold cb be; ring

theorem ca_zero (p q r : ℝ) : ca p q r 0 = p := by unfold ca; ring

theorem cb_zero (p q r : ℝ) : cb p q r 0 = q := by unfold cb; ring

noncomputable def R1 (p q r a b u : ℝ) : ℝ :=
  dt a b u * (b * u - a) - ((1 - u ^ 2) * L2 a b u 1 p q + (b * u - a) * L2 a b u p 1 r +
    (a * u - b) * L2 a b u q r 1)

noncomputable def R2 (p q r a b u : ℝ) : ℝ :=
  dt a b u * (a * u - b) - ((1 - u ^ 2) * L3 a b u 1 p q + (b * u - a) * L3 a b u p 1 r +
    (a * u - b) * L3 a b u q r 1)

theorem EA_form (p q r d1 d2 d3 α β x u : ℝ) :
    EA p q r d1 d2 d3 (p + x * α) (q + x * β) u =
      (L1 (p + x * α) (q + x * β) u 1 p q * kA (p + x * α) (q + x * β) u α β) * (x * d1) +
        (L1 (p + x * α) (q + x * β) u p 1 r * L2 (p + x * α) (q + x * β) u p 1 r) * d2 +
        (L1 (p + x * α) (q + x * β) u q r 1 * L2 (p + x * α) (q + x * β) u q r 1) * d3 -
        R1 p q r (p + x * α) (q + x * β) u := by
  unfold EA R1
  linear_combination (d1 * L1 (p + x * α) (q + x * β) u 1 p q) * L2s p q α β x u

theorem EB_form (p q r d1 d2 d3 α β x u : ℝ) :
    EB p q r d1 d2 d3 (p + x * α) (q + x * β) u =
      (L1 (p + x * α) (q + x * β) u 1 p q * kB (p + x * α) (q + x * β) u α β) * (x * d1) +
        (L1 (p + x * α) (q + x * β) u p 1 r * L3 (p + x * α) (q + x * β) u p 1 r) * d2 +
        (L1 (p + x * α) (q + x * β) u q r 1 * L3 (p + x * α) (q + x * β) u q r 1) * d3 -
        R2 p q r (p + x * α) (q + x * β) u := by
  unfold EB R2
  linear_combination (d1 * L1 (p + x * α) (q + x * β) u 1 p q) * L3s p q α β x u

/-- 3x3 determinant -/
noncomputable def det3 (a b c d e f g h i : ℝ) : ℝ :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

theorem cramer3 (a b c d e f g h i s1 s2 s3 : ℝ) (hD : det3 a b c d e f g h i ≠ 0) :
    a * (det3 s1 b c s2 e f s3 h i / det3 a b c d e f g h i) +
      b * (det3 a s1 c d s2 f g s3 i / det3 a b c d e f g h i) +
      c * (det3 a b s1 d e s2 g h s3 / det3 a b c d e f g h i) = s1 ∧
    d * (det3 s1 b c s2 e f s3 h i / det3 a b c d e f g h i) +
      e * (det3 a s1 c d s2 f g s3 i / det3 a b c d e f g h i) +
      f * (det3 a b s1 d e s2 g h s3 / det3 a b c d e f g h i) = s2 ∧
    g * (det3 s1 b c s2 e f s3 h i / det3 a b c d e f g h i) +
      h * (det3 a s1 c d s2 f g s3 i / det3 a b c d e f g h i) +
      i * (det3 a b s1 d e s2 g h s3 / det3 a b c d e f g h i) = s3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, div_eq_iff hD]
    unfold det3
    ring

theorem cramer3_uniq (a b c d e f g h i s1 s2 s3 X Y Z : ℝ)
    (h1 : a * X + b * Y + c * Z = s1) (h2 : d * X + e * Y + f * Z = s2)
    (h3 : g * X + h * Y + i * Z = s3) :
    det3 s1 b c s2 e f s3 h i = X * det3 a b c d e f g h i ∧
    det3 a s1 c d s2 f g s3 i = Y * det3 a b c d e f g h i ∧
    det3 a b s1 d e s2 g h s3 = Z * det3 a b c d e f g h i := by
  subst h1 h2 h3
  unfold det3
  refine ⟨?_, ?_, ?_⟩ <;> ring

noncomputable def m11 (p q r x u : ℝ) : ℝ :=
  L1 (ca p q r x) (cb p q r x) u 1 p q * kA (ca p q r x) (cb p q r x) u (al p q r) (be p q r)

noncomputable def m21 (p q r x u : ℝ) : ℝ :=
  L1 (ca p q r x) (cb p q r x) u 1 p q * kB (ca p q r x) (cb p q r x) u (al p q r) (be p q r)

noncomputable def m31 (p q r x u : ℝ) : ℝ :=
  x * (kA (ca p q r x) (cb p q r x) u (al p q r) (be p q r) *
    kB (ca p q r x) (cb p q r x) u (al p q r) (be p q r))

noncomputable def m12 (p q r x u : ℝ) : ℝ :=
  L1 (ca p q r x) (cb p q r x) u p 1 r * L2 (ca p q r x) (cb p q r x) u p 1 r

noncomputable def m22 (p q r x u : ℝ) : ℝ :=
  L1 (ca p q r x) (cb p q r x) u p 1 r * L3 (ca p q r x) (cb p q r x) u p 1 r

noncomputable def m32 (p q r x u : ℝ) : ℝ :=
  L2 (ca p q r x) (cb p q r x) u p 1 r * L3 (ca p q r x) (cb p q r x) u p 1 r

noncomputable def m13 (p q r x u : ℝ) : ℝ :=
  L1 (ca p q r x) (cb p q r x) u q r 1 * L2 (ca p q r x) (cb p q r x) u q r 1

noncomputable def m23 (p q r x u : ℝ) : ℝ :=
  L1 (ca p q r x) (cb p q r x) u q r 1 * L3 (ca p q r x) (cb p q r x) u q r 1

noncomputable def m33 (p q r x u : ℝ) : ℝ :=
  L2 (ca p q r x) (cb p q r x) u q r 1 * L3 (ca p q r x) (cb p q r x) u q r 1

noncomputable def s1 (p q r x u : ℝ) : ℝ := R1 p q r (ca p q r x) (cb p q r x) u

noncomputable def s2 (p q r x u : ℝ) : ℝ := R2 p q r (ca p q r x) (cb p q r x) u

noncomputable def s3 (p q r x u : ℝ) : ℝ := R3 p q r (ca p q r x) (cb p q r x) u

noncomputable def Dl (p q r x u : ℝ) : ℝ :=
  det3 (m11 p q r x u) (m12 p q r x u) (m13 p q r x u) (m21 p q r x u) (m22 p q r x u)
    (m23 p q r x u) (m31 p q r x u) (m32 p q r x u) (m33 p q r x u)

noncomputable def N1 (p q r x u : ℝ) : ℝ :=
  det3 (s1 p q r x u) (m12 p q r x u) (m13 p q r x u) (s2 p q r x u) (m22 p q r x u)
    (m23 p q r x u) (s3 p q r x u) (m32 p q r x u) (m33 p q r x u)

noncomputable def N2 (p q r x u : ℝ) : ℝ :=
  det3 (m11 p q r x u) (s1 p q r x u) (m13 p q r x u) (m21 p q r x u) (s2 p q r x u)
    (m23 p q r x u) (m31 p q r x u) (s3 p q r x u) (m33 p q r x u)

noncomputable def N3 (p q r x u : ℝ) : ℝ :=
  det3 (m11 p q r x u) (m12 p q r x u) (s1 p q r x u) (m21 p q r x u) (m22 p q r x u)
    (s2 p q r x u) (m31 p q r x u) (m32 p q r x u) (s3 p q r x u)

/-- the tie function, continuous up to x = 0 -/
noncomputable def GG (p q r x u : ℝ) : ℝ :=
  (x * (N1 p q r x u / Dl p q r x u) *
      Q1 (ca p q r x) (cb p q r x) u (al p q r) (be p q r) +
    N2 p q r x u / Dl p q r x u * W2 p r (ca p q r x) (cb p q r x) u +
    N3 p q r x u / Dl p q r x u * W2 q r (cb p q r x) (ca p q r x) u +
    C0 p q r (ca p q r x) (cb p q r x) u) / dt (ca p q r x) (cb p q r x) u +
  Real.log (dt (ca p q r x) (cb p q r x) u) - Real.log (dt p q r)

/-- Away from x = 0 the Cramer solution satisfies the critical equations, and FF = GG. -/
theorem at_point (p q r x u : ℝ) (hx : x ≠ 0) (hD : Dl p q r x u ≠ 0)
    (hd : 0 < dt (ca p q r x) (cb p q r x) u) :
    FF p q r (N1 p q r x u / (x * Dl p q r x u)) (x * N2 p q r x u / (x * Dl p q r x u))
      (x * N3 p q r x u / (x * Dl p q r x u)) (ca p q r x) (cb p q r x) u = GG p q r x u ∧
    EA p q r (N1 p q r x u / (x * Dl p q r x u)) (x * N2 p q r x u / (x * Dl p q r x u))
      (x * N3 p q r x u / (x * Dl p q r x u)) (ca p q r x) (cb p q r x) u = 0 ∧
    EB p q r (N1 p q r x u / (x * Dl p q r x u)) (x * N2 p q r x u / (x * Dl p q r x u))
      (x * N3 p q r x u / (x * Dl p q r x u)) (ca p q r x) (cb p q r x) u = 0 ∧
    EC p q r (N1 p q r x u / (x * Dl p q r x u)) (x * N2 p q r x u / (x * Dl p q r x u))
      (x * N3 p q r x u / (x * Dl p q r x u)) (ca p q r x) (cb p q r x) u = 0 := by
  have h1 : x * (N1 p q r x u / (x * Dl p q r x u)) = N1 p q r x u / Dl p q r x u := by
    field_simp
  have h2 : x * N2 p q r x u / (x * Dl p q r x u) = N2 p q r x u / Dl p q r x u :=
    mul_div_mul_left _ _ hx
  have h3 : x * N3 p q r x u / (x * Dl p q r x u) = N3 p q r x u / Dl p q r x u :=
    mul_div_mul_left _ _ hx
  obtain ⟨c1, c2, c3⟩ := cramer3 (m11 p q r x u) (m12 p q r x u) (m13 p q r x u) (m21 p q r x u)
    (m22 p q r x u) (m23 p q r x u) (m31 p q r x u) (m32 p q r x u) (m33 p q r x u)
    (s1 p q r x u) (s2 p q r x u) (s3 p q r x u) hD
  change m11 p q r x u * (N1 p q r x u / Dl p q r x u) +
    m12 p q r x u * (N2 p q r x u / Dl p q r x u) +
    m13 p q r x u * (N3 p q r x u / Dl p q r x u) = s1 p q r x u at c1
  change m21 p q r x u * (N1 p q r x u / Dl p q r x u) +
    m22 p q r x u * (N2 p q r x u / Dl p q r x u) +
    m23 p q r x u * (N3 p q r x u / Dl p q r x u) = s2 p q r x u at c2
  change m31 p q r x u * (N1 p q r x u / Dl p q r x u) +
    m32 p q r x u * (N2 p q r x u / Dl p q r x u) +
    m33 p q r x u * (N3 p q r x u / Dl p q r x u) = s3 p q r x u at c3
  unfold m11 m12 m13 s1 at c1
  unfold m21 m22 m23 s2 at c2
  unfold m31 m32 m33 s3 at c3
  have hd' := hd.ne'
  unfold GG
  rw [h2, h3]
  rw [ca_eq, cb_eq] at c1 c2 c3 hd' ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [FF_form p q r _ _ _ _ _ x u hd', h1]
  · rw [EA_form, h1]
    linear_combination c1
  · rw [EB_form, h1]
    linear_combination c2
  · rw [EC_form, h1]
    linear_combination c3

def PF (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ, ∀ b : Fin 2 → ℝ, MvPolynomial.eval b P = f (b 0) (b 1)

theorem PF.const (c : ℝ) : PF fun _ _ => c := ⟨MvPolynomial.C c, fun b => by simp⟩

theorem PF.fst : PF fun x _ => x := ⟨MvPolynomial.X 0, fun b => by simp⟩

theorem PF.snd : PF fun _ u => u := ⟨MvPolynomial.X 1, fun b => by simp⟩

theorem PF.add {f g : ℝ → ℝ → ℝ} (hf : PF f) (hg : PF g) : PF fun x u => f x u + g x u := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun b => by rw [map_add, hP, hQ]⟩

theorem PF.sub {f g : ℝ → ℝ → ℝ} (hf : PF f) (hg : PF g) : PF fun x u => f x u - g x u := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P - Q, fun b => by rw [map_sub, hP, hQ]⟩

theorem PF.mul {f g : ℝ → ℝ → ℝ} (hf : PF f) (hg : PF g) : PF fun x u => f x u * g x u := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun b => by rw [map_mul, hP, hQ]⟩

theorem PF.neg {f : ℝ → ℝ → ℝ} (hf : PF f) : PF fun x u => -f x u := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨-P, fun b => by rw [map_neg, hP]⟩

theorem PF.pow {f : ℝ → ℝ → ℝ} (hf : PF f) (n : ℕ) : PF fun x u => f x u ^ n := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P ^ n, fun b => by rw [map_pow, hP]⟩

theorem PF.cont {f : ℝ → ℝ → ℝ} (hf : PF f) : Continuous fun b : Fin 2 → ℝ => f (b 0) (b 1) := by
  obtain ⟨P, hP⟩ := hf
  exact (MvPolynomial.continuous_eval P).congr hP

theorem pf_ca (p q r : ℝ) : PF fun x _ => ca p q r x := by
  unfold ca
  exact (PF.const p).sub (PF.fst.mul (PF.const _))

theorem pf_cb (p q r : ℝ) : PF fun x _ => cb p q r x := by
  unfold cb
  exact (PF.const q).sub (PF.fst.mul (PF.const _))

/-- the entries of adj T -/
theorem pf_J (p q r : ℝ) :
    (PF fun _ u => 1 - u ^ 2) ∧ (PF fun x _ => 1 - cb p q r x ^ 2) ∧
    (PF fun x _ => 1 - ca p q r x ^ 2) ∧ (PF fun x u => cb p q r x * u - ca p q r x) ∧
    (PF fun x u => ca p q r x * u - cb p q r x) ∧
    (PF fun x u => ca p q r x * cb p q r x - u) :=
  ⟨(PF.const 1).sub (PF.snd.pow 2), (PF.const 1).sub ((pf_cb p q r).pow 2),
    (PF.const 1).sub ((pf_ca p q r).pow 2), ((pf_cb p q r).mul PF.snd).sub (pf_ca p q r),
    ((pf_ca p q r).mul PF.snd).sub (pf_cb p q r), ((pf_ca p q r).mul (pf_cb p q r)).sub PF.snd⟩

theorem pf_L1 (p q r z1 z2 z3 : ℝ) :
    PF fun x u => L1 (ca p q r x) (cb p q r x) u z1 z2 z3 := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := pf_J p q r
  unfold L1
  exact ((j1.mul (PF.const z1)).add (j4.mul (PF.const z2))).add (j5.mul (PF.const z3))

theorem pf_L2 (p q r z1 z2 z3 : ℝ) :
    PF fun x u => L2 (ca p q r x) (cb p q r x) u z1 z2 z3 := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := pf_J p q r
  unfold L2
  exact ((j4.mul (PF.const z1)).add (j2.mul (PF.const z2))).add (j6.mul (PF.const z3))

theorem pf_L3 (p q r z1 z2 z3 : ℝ) :
    PF fun x u => L3 (ca p q r x) (cb p q r x) u z1 z2 z3 := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := pf_J p q r
  unfold L3
  exact ((j5.mul (PF.const z1)).add (j6.mul (PF.const z2))).add (j3.mul (PF.const z3))

theorem pf_kA (p q r α β : ℝ) : PF fun x u => kA (ca p q r x) (cb p q r x) u α β := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := pf_J p q r
  unfold kA
  exact ((j2.mul (PF.const α)).add (j6.mul (PF.const β))).neg

theorem pf_kB (p q r α β : ℝ) : PF fun x u => kB (ca p q r x) (cb p q r x) u α β := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := pf_J p q r
  unfold kB
  exact ((j6.mul (PF.const α)).add (j3.mul (PF.const β))).neg

theorem pf_Q1 (p q r α β : ℝ) : PF fun x u => Q1 (ca p q r x) (cb p q r x) u α β := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := pf_J p q r
  unfold Q1
  exact (((PF.const _).mul j2).add ((PF.const _).mul j3)).add ((PF.const _).mul j6)

theorem pf_dt (p q r : ℝ) : PF fun x u => dt (ca p q r x) (cb p q r x) u := by
  have ha := pf_ca p q r
  have hb := pf_cb p q r
  unfold dt
  exact ((((PF.const 1).add ((((PF.const 2).mul ha).mul hb).mul PF.snd)).sub (ha.pow 2)).sub
    (hb.pow 2)).sub (PF.snd.pow 2)

theorem pf_W2 (p q r : ℝ) : PF fun x u => W2 p r (ca p q r x) (cb p q r x) u := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := pf_J p q r
  have ha := (pf_ca p q r).sub (PF.const p)
  have hu := PF.snd.sub (PF.const r)
  unfold W2
  exact (((ha.pow 2).mul j1).add ((hu.pow 2).mul j3)).add
    ((((PF.const 2).mul ha).mul hu).mul j5)

theorem pf_W3 (p q r : ℝ) : PF fun x u => W2 q r (cb p q r x) (ca p q r x) u := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := pf_J p q r
  have hb := (pf_cb p q r).sub (PF.const q)
  have hu := PF.snd.sub (PF.const r)
  unfold W2
  exact (((hb.pow 2).mul j1).add ((hu.pow 2).mul j2)).add
    ((((PF.const 2).mul hb).mul hu).mul j4)

theorem pf_C0 (p q r : ℝ) : PF fun x u => C0 p q r (ca p q r x) (cb p q r x) u := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := pf_J p q r
  have ha := pf_ca p q r
  have hb := pf_cb p q r
  have hd := pf_dt p q r
  unfold C0 trS
  exact ((((((PF.const 3).sub (ha.pow 2)).sub (hb.pow 2)).sub (PF.snd.pow 2)).add
    ((PF.const (2 * p)).mul j4)).add ((PF.const (2 * q)).mul j5)).add
    ((PF.const (2 * r)).mul j6) |>.sub ((PF.const 3).mul hd)

theorem pf_s1 (p q r : ℝ) : PF (s1 p q r) := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := pf_J p q r
  exact ((pf_dt p q r).mul j4).sub (((j1.mul (pf_L2 p q r 1 p q)).add
    (j4.mul (pf_L2 p q r p 1 r))).add (j5.mul (pf_L2 p q r q r 1)))

theorem pf_s2 (p q r : ℝ) : PF (s2 p q r) := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := pf_J p q r
  exact ((pf_dt p q r).mul j5).sub (((j1.mul (pf_L3 p q r 1 p q)).add
    (j4.mul (pf_L3 p q r p 1 r))).add (j5.mul (pf_L3 p q r q r 1)))

theorem pf_s3 (p q r : ℝ) : PF (s3 p q r) := by
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := pf_J p q r
  exact ((pf_dt p q r).mul j6).sub (((j4.mul (pf_L3 p q r 1 p q)).add
    (j2.mul (pf_L3 p q r p 1 r))).add (j6.mul (pf_L3 p q r q r 1)))

theorem pf_det3 {a b c d e f g h i : ℝ → ℝ → ℝ} (ha : PF a) (hb : PF b) (hc : PF c) (hd : PF d)
    (he : PF e) (hf : PF f) (hg : PF g) (hh : PF h) (hi : PF i) :
    PF fun x u => det3 (a x u) (b x u) (c x u) (d x u) (e x u) (f x u) (g x u) (h x u) (i x u) := by
  unfold det3
  exact ((ha.mul ((he.mul hi).sub (hf.mul hh))).sub (hb.mul ((hd.mul hi).sub (hf.mul hg)))).add
    (hc.mul ((hd.mul hh).sub (he.mul hg)))

theorem pf_all (p q r : ℝ) :
    PF (Dl p q r) ∧ PF (N1 p q r) ∧ PF (N2 p q r) ∧ PF (N3 p q r) := by
  have h11 : PF (m11 p q r) := (pf_L1 p q r 1 p q).mul (pf_kA p q r _ _)
  have h21 : PF (m21 p q r) := (pf_L1 p q r 1 p q).mul (pf_kB p q r _ _)
  have h31 : PF (m31 p q r) := PF.fst.mul ((pf_kA p q r _ _).mul (pf_kB p q r _ _))
  have h12 : PF (m12 p q r) := (pf_L1 p q r p 1 r).mul (pf_L2 p q r p 1 r)
  have h22 : PF (m22 p q r) := (pf_L1 p q r p 1 r).mul (pf_L3 p q r p 1 r)
  have h32 : PF (m32 p q r) := (pf_L2 p q r p 1 r).mul (pf_L3 p q r p 1 r)
  have h13 : PF (m13 p q r) := (pf_L1 p q r q r 1).mul (pf_L2 p q r q r 1)
  have h23 : PF (m23 p q r) := (pf_L1 p q r q r 1).mul (pf_L3 p q r q r 1)
  have h33 : PF (m33 p q r) := (pf_L2 p q r q r 1).mul (pf_L3 p q r q r 1)
  have k1 := pf_s1 p q r
  have k2 := pf_s2 p q r
  have k3 := pf_s3 p q r
  exact ⟨pf_det3 h11 h12 h13 h21 h22 h23 h31 h32 h33, pf_det3 k1 h12 h13 k2 h22 h23 k3 h32 h33,
    pf_det3 h11 k1 h13 h21 k2 h23 h31 k3 h33, pf_det3 h11 h12 k1 h21 h22 k2 h31 h32 k3⟩

theorem GG_cont (p q r : ℝ) (b : Fin 2 → ℝ) (hD : Dl p q r (b 0) (b 1) ≠ 0)
    (hd : 0 < dt (ca p q r (b 0)) (cb p q r (b 0)) (b 1)) :
    ContinuousAt (fun b : Fin 2 → ℝ => GG p q r (b 0) (b 1)) b := by
  obtain ⟨hDl, h1, h2, h3⟩ := pf_all p q r
  have c0 := hDl.cont.continuousAt (x := b)
  have c1 := (h1.cont.continuousAt (x := b)).div c0 hD
  have c2 := (h2.cont.continuousAt (x := b)).div c0 hD
  have c3 := (h3.cont.continuousAt (x := b)).div c0 hD
  have cx := PF.fst.cont.continuousAt (x := b)
  have cQ := (pf_Q1 p q r (al p q r) (be p q r)).cont.continuousAt (x := b)
  have cW := (pf_W2 p q r).cont.continuousAt (x := b)
  have cV := (pf_W3 p q r).cont.continuousAt (x := b)
  have cC := (pf_C0 p q r).cont.continuousAt (x := b)
  have cd := (pf_dt p q r).cont.continuousAt (x := b)
  exact ((((((cx.mul c1).mul cQ).add (c2.mul cW)).add (c3.mul cV)).add cC).div cd hd.ne').add
    (cd.log hd.ne') |>.sub continuousAt_const

theorem Dl_zero (p q g : ℝ) : Dl p q (p * q + g) 0 (p * q - g) =
    8 * (1 - p ^ 2) * (1 - q ^ 2) * g ^ 3 * ((1 - p ^ 2) * (1 - q ^ 2) + g ^ 2) * p * q *
      ((1 - p ^ 2) * (1 - q ^ 2) - g ^ 2) ^ 3 := by
  have a1 : L1 p q (p * q - g) 1 p q = (1 - p ^ 2) * (1 - q ^ 2) - g ^ 2 := by unfold L1; ring
  have a2 : kA p q (p * q - g) (al p q (p * q + g)) (be p q (p * q + g)) =
      g * (1 - q ^ 2) * (q * (1 - p ^ 2) + p * g) := by unfold kA al be; ring
  have a3 : kB p q (p * q - g) (al p q (p * q + g)) (be p q (p * q + g)) =
      g * (1 - p ^ 2) * (p * (1 - q ^ 2) + q * g) := by unfold kB al be; ring
  have a4 : L1 p q (p * q - g) p 1 (p * q + g) = -2 * g * (q * (1 - p ^ 2) + p * g) := by
    unfold L1; ring
  have a5 : L2 p q (p * q - g) p 1 (p * q + g) = (1 - p ^ 2) * (1 - q ^ 2) + g ^ 2 := by
    unfold L2; ring
  have a6 : L3 p q (p * q - g) p 1 (p * q + g) = 2 * g * (1 - p ^ 2) := by unfold L3; ring
  have a7 : L1 p q (p * q - g) q (p * q + g) 1 = -2 * g * (p * (1 - q ^ 2) + q * g) := by
    unfold L1; ring
  have a8 : L2 p q (p * q - g) q (p * q + g) 1 = 2 * g * (1 - q ^ 2) := by unfold L2; ring
  have a9 : L3 p q (p * q - g) q (p * q + g) 1 = (1 - p ^ 2) * (1 - q ^ 2) + g ^ 2 := by
    unfold L3; ring
  have key : (q * (1 - p ^ 2) + p * g) * (p * (1 - q ^ 2) + q * g) *
      ((1 - p ^ 2) * (1 - q ^ 2) + g ^ 2) - g * ((1 - q ^ 2) * (q * (1 - p ^ 2) + p * g) ^ 2 +
      (1 - p ^ 2) * (p * (1 - q ^ 2) + q * g) ^ 2) =
      p * q * ((1 - p ^ 2) * (1 - q ^ 2) - g ^ 2) ^ 2 := by ring
  unfold Dl m11 m12 m13 m21 m22 m23 m31 m32 m33 det3
  rw [ca_zero, cb_zero, a1, a2, a3, a4, a5, a6, a7, a8, a9]
  generalize q * (1 - p ^ 2) + p * g = P at key ⊢
  generalize p * (1 - q ^ 2) + q * g = Q at key ⊢
  generalize 1 - p ^ 2 = A at key ⊢
  generalize 1 - q ^ 2 = B at key ⊢
  linear_combination (8 * A * B * g ^ 3 * (A * B + g ^ 2) * (A * B - g ^ 2)) * key

/-- the limits of x d1, d2, d3 -/
theorem N_zero (p q g X Y Z : ℝ) (hA : 1 - p ^ 2 ≠ 0) (hB : 1 - q ^ 2 ≠ 0)
    (hX : X * ((1 - p ^ 2) * (1 - q ^ 2)) = 1) (hY : 2 * (1 - p ^ 2) * Y = -1)
    (hZ : 2 * (1 - q ^ 2) * Z = -1) :
    N1 p q (p * q + g) 0 (p * q - g) = X * Dl p q (p * q + g) 0 (p * q - g) ∧
    N2 p q (p * q + g) 0 (p * q - g) = Y * Dl p q (p * q + g) 0 (p * q - g) ∧
    N3 p q (p * q + g) 0 (p * q - g) = Z * Dl p q (p * q + g) 0 (p * q - g) := by
  have h1 : (1 - q ^ 2) * X = -2 * Y := by
    refine mul_left_cancel₀ hA ?_
    linear_combination hX + hY
  have h2 : (1 - p ^ 2) * X = -2 * Z := by
    refine mul_left_cancel₀ hB ?_
    linear_combination hX + hZ
  have b1 : L1 p q (p * q - g) 1 p q = (1 - p ^ 2) * (1 - q ^ 2) - g ^ 2 := by unfold L1; ring
  have b2 : kA p q (p * q - g) (al p q (p * q + g)) (be p q (p * q + g)) =
      g * (1 - q ^ 2) * (q * (1 - p ^ 2) + p * g) := by unfold kA al be; ring
  have b3 : kB p q (p * q - g) (al p q (p * q + g)) (be p q (p * q + g)) =
      g * (1 - p ^ 2) * (p * (1 - q ^ 2) + q * g) := by unfold kB al be; ring
  have b4 : L1 p q (p * q - g) p 1 (p * q + g) = -2 * g * (q * (1 - p ^ 2) + p * g) := by
    unfold L1; ring
  have b5 : L2 p q (p * q - g) p 1 (p * q + g) = (1 - p ^ 2) * (1 - q ^ 2) + g ^ 2 := by
    unfold L2; ring
  have b6 : L3 p q (p * q - g) p 1 (p * q + g) = 2 * g * (1 - p ^ 2) := by unfold L3; ring
  have b7 : L1 p q (p * q - g) q (p * q + g) 1 = -2 * g * (p * (1 - q ^ 2) + q * g) := by
    unfold L1; ring
  have b8 : L2 p q (p * q - g) q (p * q + g) 1 = 2 * g * (1 - q ^ 2) := by unfold L2; ring
  have b9 : L3 p q (p * q - g) q (p * q + g) 1 = (1 - p ^ 2) * (1 - q ^ 2) + g ^ 2 := by
    unfold L3; ring
  have t1 : R1 p q (p * q + g) p q (p * q - g) =
      2 * g ^ 2 * (p * (1 - q ^ 2) + q * g) + 2 * g * (1 - q ^ 2) * (q * (1 - p ^ 2) + p * g) := by
    unfold R1 L2 dt; ring
  have t2 : R2 p q (p * q + g) p q (p * q - g) =
      2 * g ^ 2 * (q * (1 - p ^ 2) + p * g) + 2 * g * (1 - p ^ 2) * (p * (1 - q ^ 2) + q * g) := by
    unfold R2 L3 dt; ring
  have t3 : R3 p q (p * q + g) p q (p * q - g) =
      -2 * g * ((1 - p ^ 2) * (1 - q ^ 2) + g ^ 2) := by
    unfold R3 L3 dt; ring
  refine cramer3_uniq _ _ _ _ _ _ _ _ _ _ _ _ X Y Z ?_ ?_ ?_
  · unfold m11 m12 m13 s1
    rw [ca_zero, cb_zero, b1, b2, b4, b5, b7, b8, t1]
    linear_combination (g * (q * (1 - p ^ 2) + p * g) * ((1 - p ^ 2) * (1 - q ^ 2) - g ^ 2)) * h1 -
      (2 * (1 - q ^ 2) * g * (q * (1 - p ^ 2) + p * g)) * hY -
      (2 * g ^ 2 * (p * (1 - q ^ 2) + q * g)) * hZ
  · unfold m21 m22 m23 s2
    rw [ca_zero, cb_zero, b1, b3, b4, b6, b7, b9, t2]
    linear_combination (g * (p * (1 - q ^ 2) + q * g) * ((1 - p ^ 2) * (1 - q ^ 2) - g ^ 2)) * h2 -
      (2 * (1 - p ^ 2) * g * (p * (1 - q ^ 2) + q * g)) * hZ -
      (2 * g ^ 2 * (q * (1 - p ^ 2) + p * g)) * hY
  · unfold m31 m32 m33 s3
    rw [ca_zero, cb_zero, b5, b6, b8, b9, t3]
    linear_combination (g * ((1 - p ^ 2) * (1 - q ^ 2) + g ^ 2)) * hY +
      (g * ((1 - p ^ 2) * (1 - q ^ 2) + g ^ 2)) * hZ

/-- the tie function at x = 0 -/
theorem GG_zero (p q r u : ℝ) (hD : Dl p q r 0 u ≠ 0) (hur : u ≠ r)
    (hg : (r - p * q) ^ 2 < (1 - p ^ 2) * (1 - q ^ 2))
    (hm : (u - p * q) ^ 2 < (1 - p ^ 2) * (1 - q ^ 2)) :
    GG p q r 0 u = ((u - p * q) ^ 2 - (r - p * q) ^ 2) /
        ((1 - p ^ 2) * (1 - q ^ 2) - (u - p * q) * (r - p * q)) +
      Real.log (((1 - p ^ 2) * (1 - q ^ 2) - (u - p * q) ^ 2) /
        ((1 - p ^ 2) * (1 - q ^ 2) - (r - p * q) ^ 2)) := by
  obtain ⟨-, -, c3⟩ := cramer3 (m11 p q r 0 u) (m12 p q r 0 u) (m13 p q r 0 u) (m21 p q r 0 u)
    (m22 p q r 0 u) (m23 p q r 0 u) (m31 p q r 0 u) (m32 p q r 0 u) (m33 p q r 0 u)
    (s1 p q r 0 u) (s2 p q r 0 u) (s3 p q r 0 u) hD
  change m31 p q r 0 u * (N1 p q r 0 u / Dl p q r 0 u) +
    m32 p q r 0 u * (N2 p q r 0 u / Dl p q r 0 u) +
    m33 p q r 0 u * (N3 p q r 0 u / Dl p q r 0 u) = s3 p q r 0 u at c3
  have h1 : m31 p q r 0 u = 0 := by unfold m31; ring
  have h2 : m32 p q r 0 u = ((1 - p ^ 2) * (1 - q ^ 2) - (u - p * q) * (r - p * q)) *
      ((1 - p ^ 2) * (r - u)) := by
    unfold m32; rw [ca_zero, cb_zero]; unfold L2 L3; ring
  have h3 : m33 p q r 0 u = ((1 - q ^ 2) * (r - u)) *
      ((1 - p ^ 2) * (1 - q ^ 2) - (u - p * q) * (r - p * q)) := by
    unfold m33; rw [ca_zero, cb_zero]; unfold L2 L3; ring
  have h4 : s3 p q r 0 u = -(r - u) * ((1 - p ^ 2) * (1 - q ^ 2) + (u - p * q) ^ 2) := by
    unfold s3; rw [ca_zero, cb_zero]; unfold R3 L3 dt; ring
  have h5 : dt p q u = (1 - p ^ 2) * (1 - q ^ 2) - (u - p * q) ^ 2 := by unfold dt; ring
  have h6 : dt p q r = (1 - p ^ 2) * (1 - q ^ 2) - (r - p * q) ^ 2 := by unfold dt; ring
  have h7 : W2 p r p q u = (1 - p ^ 2) * (u - r) ^ 2 := by unfold W2; ring
  have h8 : W2 q r q p u = (1 - q ^ 2) * (u - r) ^ 2 := by unfold W2; ring
  have h9 : C0 p q r p q u = 2 * (u - r) * (u - p * q) := by unfold C0 trS dt; ring
  rw [h1, h2, h3, h4] at c3
  unfold GG
  rw [ca_zero, cb_zero, h5, h6, h7, h8, h9]
  generalize N1 p q r 0 u / Dl p q r 0 u = X at *
  generalize N2 p q r 0 u / Dl p q r 0 u = Y at *
  generalize N3 p q r 0 u / Dl p q r 0 u = Z at *
  have hl : ((1 - p ^ 2) * Y + (1 - q ^ 2) * Z) *
      ((1 - p ^ 2) * (1 - q ^ 2) - (u - p * q) * (r - p * q)) =
      -((1 - p ^ 2) * (1 - q ^ 2) + (u - p * q) ^ 2) := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hur.symm) ?_
    linear_combination c3
  have hmg := mul_lt_of_sq_lt _ _ _ hg hm
  rw [← G0_form ((1 - p ^ 2) * (1 - q ^ 2)) (r - p * q) (u - p * q) _ hm hmg hl,
    Real.log_div (by linarith) (by linarith), ← add_div, ← add_sub_assoc]
  congr 3
  ring

theorem sign_change' (f : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ c ∈ Set.Ioo a b, f c = 0 ∧ ∃ᶠ t in 𝓝 c, t ∈ Set.Icc a b ∧ f t < 0 := by
  have hc : ContinuousOn (fun t => f (-t)) (Set.Icc (-b) (-a)) := by
    refine hf.comp continuous_neg.continuousOn fun t ht => ?_
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨c, hc1, hc2, hc3⟩ := sign_change (fun t => f (-t)) (-b) (-a) (by linarith) hc
    (by simpa using hb) (by simpa using ha)
  refine ⟨-c, ⟨by linarith [hc1.2], by linarith [hc1.1]⟩, hc2, ?_⟩
  have ht : Tendsto (fun t : ℝ => -t) (𝓝 c) (𝓝 (-c)) := continuous_neg.tendsto c
  refine ht.frequently (hc3.mono fun t ht' => ?_)
  exact ⟨⟨by linarith [ht'.1.2], by linarith [ht'.1.1]⟩, ht'.2⟩

theorem box (u0 : ℝ) {P : (Fin 2 → ℝ) → Prop} (h : ∀ᶠ b in 𝓝 (![0, u0] : Fin 2 → ℝ), P b) :
    ∃ η : ℝ, 0 < η ∧ ∀ x u : ℝ, |x| < η → |u - u0| < η → P ![x, u] := by
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨η, hη, fun x u hx hu => hb ?_⟩
  rw [dist_pi_lt_iff hη]
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simpa [Real.dist_eq] using hx
  · simpa [Real.dist_eq] using hu

/-- everything that holds near (0, 2pq - r) -/
theorem near (p q r ε : ℝ) (h : Good p q r) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x u : ℝ, |x| < η → |u - (2 * p * q - r)| < η →
      Dl p q r x u ≠ 0 ∧ 0 < dt (ca p q r x) (cb p q r x) u ∧
      ca p q r x ^ 2 < 1 ∧ cb p q r x ^ 2 < 1 ∧ u ^ 2 < 1 ∧
      |N1 p q r x u / Dl p q r x u - 1 / ((1 - p ^ 2) * (1 - q ^ 2))| < ε ∧
      |N2 p q r x u / Dl p q r x u - -(1 / 2) / (1 - p ^ 2)| < ε ∧
      |N3 p q r x u / Dl p q r x u - -(1 / 2) / (1 - q ^ 2)| < ε := by
  have hA : 0 < 1 - p ^ 2 := by linarith [h.hp]
  have hB : 0 < 1 - q ^ 2 := by linarith [h.hq]
  have hW : 0 < (1 - p ^ 2) * (1 - q ^ 2) - (r - p * q) ^ 2 := by
    have h1 := h.hd
    unfold dt at h1
    linarith [show (1 - p ^ 2) * (1 - q ^ 2) - (r - p * q) ^ 2 =
      1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2 by ring]
  have e1 : p * q + (r - p * q) = r := by ring
  have e2 : p * q - (r - p * q) = 2 * p * q - r := by ring
  have hD0 : Dl p q r 0 (2 * p * q - r) ≠ 0 := by
    have h1 := Dl_zero p q (r - p * q)
    rw [e1, e2] at h1
    rw [h1]
    have h2 : (1 - p ^ 2) * (1 - q ^ 2) + (r - p * q) ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (mul_pos hA hB) (sq_nonneg _)).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) hA.ne') hB.ne') (pow_ne_zero _ h.g0)) h2) h.p0) h.q0)
      (pow_ne_zero _ hW.ne')
  obtain ⟨n1, n2, n3⟩ := N_zero p q (r - p * q) (1 / ((1 - p ^ 2) * (1 - q ^ 2)))
    (-(1 / 2) / (1 - p ^ 2)) (-(1 / 2) / (1 - q ^ 2)) hA.ne' hB.ne' (by field_simp)
    (by field_simp) (by field_simp)
  rw [e1, e2] at n1 n2 n3
  have hdt : dt p q (2 * p * q - r) = (1 - p ^ 2) * (1 - q ^ 2) - (r - p * q) ^ 2 := by
    unfold dt; ring
  have hu2 : (2 * p * q - r) ^ 2 < 1 := by
    have h1 : 0 < (1 - p ^ 2) * (1 - (2 * p * q - r) ^ 2) := by
      have h2 : (1 - p ^ 2) * (1 - (2 * p * q - r) ^ 2) =
          (1 - p ^ 2) * (1 - q ^ 2) - (r - p * q) ^ 2 + (q - p * (2 * p * q - r)) ^ 2 := by ring
      rw [h2]
      have := sq_nonneg (q - p * (2 * p * q - r))
      linarith
    have h3 := (mul_pos_iff_of_pos_left hA).1 h1
    linarith
  obtain ⟨hDl, h1, h2, h3⟩ := pf_all p q r
  have c0 := hDl.cont.continuousAt (x := ![0, 2 * p * q - r])
  have c1 := (h1.cont.continuousAt (x := ![0, 2 * p * q - r])).div c0 hD0
  have c2 := (h2.cont.continuousAt (x := ![0, 2 * p * q - r])).div c0 hD0
  have c3 := (h3.cont.continuousAt (x := ![0, 2 * p * q - r])).div c0 hD0
  have f0 := c0.eventually_ne hD0
  have f1 : ∀ᶠ b : Fin 2 → ℝ in 𝓝 ![0, 2 * p * q - r],
      0 < dt (ca p q r (b 0)) (cb p q r (b 0)) (b 1) := by
    refine ((pf_dt p q r).cont.continuousAt (x := ![0, 2 * p * q - r])).eventually_const_lt ?_
    change 0 < dt (ca p q r 0) (cb p q r 0) (2 * p * q - r)
    rw [ca_zero, cb_zero, hdt]
    exact hW
  have f2 : ∀ᶠ b : Fin 2 → ℝ in 𝓝 ![0, 2 * p * q - r], ca p q r (b 0) ^ 2 < 1 := by
    refine (((pf_ca p q r).pow 2).cont.continuousAt
      (x := ![0, 2 * p * q - r])).eventually_lt_const ?_
    change ca p q r 0 ^ 2 < 1
    rw [ca_zero]
    exact h.hp
  have f3 : ∀ᶠ b : Fin 2 → ℝ in 𝓝 ![0, 2 * p * q - r], cb p q r (b 0) ^ 2 < 1 := by
    refine (((pf_cb p q r).pow 2).cont.continuousAt
      (x := ![0, 2 * p * q - r])).eventually_lt_const ?_
    change cb p q r 0 ^ 2 < 1
    rw [cb_zero]
    exact h.hq
  have f4 : ∀ᶠ b : Fin 2 → ℝ in 𝓝 ![0, 2 * p * q - r], b 1 ^ 2 < 1 :=
    ((PF.snd.pow 2).cont.continuousAt (x := ![0, 2 * p * q - r])).eventually_lt_const hu2
  have near1 : ∀ (F : (Fin 2 → ℝ) → ℝ) (L : ℝ), ContinuousAt F ![0, 2 * p * q - r] →
      F ![0, 2 * p * q - r] = L → ∀ᶠ b in 𝓝 (![0, 2 * p * q - r] : Fin 2 → ℝ), |F b - L| < ε := by
    intro F L hF hL
    subst hL
    have := hF.eventually (Metric.ball_mem_nhds _ hε)
    exact this.mono fun b hb => by rwa [← Real.dist_eq]
  have g1 := near1 _ (1 / ((1 - p ^ 2) * (1 - q ^ 2))) c1 (by
    change N1 p q r 0 (2 * p * q - r) / Dl p q r 0 (2 * p * q - r) = _
    rw [n1]; exact mul_div_cancel_right₀ _ hD0)
  have g2 := near1 _ (-(1 / 2) / (1 - p ^ 2)) c2 (by
    change N2 p q r 0 (2 * p * q - r) / Dl p q r 0 (2 * p * q - r) = _
    rw [n2]; exact mul_div_cancel_right₀ _ hD0)
  have g3 := near1 _ (-(1 / 2) / (1 - q ^ 2)) c3 (by
    change N3 p q r 0 (2 * p * q - r) / Dl p q r 0 (2 * p * q - r) = _
    rw [n3]; exact mul_div_cancel_right₀ _ hD0)
  obtain ⟨η, hη, hb⟩ := box _ (f0.and (f1.and (f2.and (f3.and (f4.and (g1.and (g2.and g3)))))))
  exact ⟨η, hη, fun x u hx hu => hb x u hx hu⟩

/-- a zero of the tie function for some small x > 0, with negative values next to it -/
theorem tie (p q r η ε : ℝ) (h : Good p q r) (hη : 0 < η) (hε : 0 < ε)
    (hb : ∀ x u : ℝ, |x| < η → |u - (2 * p * q - r)| < η →
      Dl p q r x u ≠ 0 ∧ 0 < dt (ca p q r x) (cb p q r x) u) :
    ∃ x u : ℝ, 0 < x ∧ x < ε ∧ x < η ∧ |u - (2 * p * q - r)| < ε ∧ |u - (2 * p * q - r)| < η ∧
      GG p q r x u = 0 ∧
      ∃ᶠ t in 𝓝 u, |t - (2 * p * q - r)| < η ∧ GG p q r x t < 0 := by
  have hg0 := abs_pos.2 h.g0
  obtain ⟨κ, hκ, k1, k2, k3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ < η ∧ κ < ε ∧ κ < |r - p * q| := by
    have h0 : 0 < min η (min ε |r - p * q|) := lt_min hη (lt_min hε hg0)
    have h1 := min_le_left η (min ε |r - p * q|)
    have h2 := (min_le_right η (min ε |r - p * q|)).trans (min_le_left _ _)
    have h3 := (min_le_right η (min ε |r - p * q|)).trans (min_le_right _ _)
    exact ⟨min η (min ε |r - p * q|) / 2, half_pos h0, by linarith, by linarith, by linarith⟩
  have hW : (r - p * q) ^ 2 < (1 - p ^ 2) * (1 - q ^ 2) := by
    have h1 := h.hd
    unfold dt at h1
    linarith [show (1 - p ^ 2) * (1 - q ^ 2) - (r - p * q) ^ 2 =
      1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2 by ring]
  -- value at x = 0
  have hval : ∀ w : ℝ, |w| = κ →
      (w * (r - p * q) < 0 → GG p q r 0 (2 * p * q - r + w) < 0) ∧
      (0 < w * (r - p * q) → 0 < GG p q r 0 (2 * p * q - r + w)) := by
    intro w hw
    have hwη : |2 * p * q - r + w - (2 * p * q - r)| < η := by
      rw [add_sub_cancel_left, hw]; exact k1
    obtain ⟨b1, b2⟩ := hb 0 (2 * p * q - r + w) (by rw [abs_zero]; exact hη) hwη
    rw [ca_zero, cb_zero] at b2
    have hm : (2 * p * q - r + w - p * q) ^ 2 < (1 - p ^ 2) * (1 - q ^ 2) := by
      unfold dt at b2
      linarith [show (1 - p ^ 2) * (1 - q ^ 2) - (2 * p * q - r + w - p * q) ^ 2 =
        1 + 2 * p * q * (2 * p * q - r + w) - p ^ 2 - q ^ 2 - (2 * p * q - r + w) ^ 2 by ring]
    have hwg : |w| < |r - p * q| := by rw [hw]; exact k3
    have hsq : w ^ 2 < (r - p * q) ^ 2 := sq_lt_sq.2 hwg
    have hur : 2 * p * q - r + w ≠ r := by
      intro h1
      have h2 : w = 2 * (r - p * q) := by linarith
      rw [h2] at hsq
      nlinarith [sq_nonneg (r - p * q)]
    rw [GG_zero p q r _ b1 hur hW hm]
    constructor
    · intro hs
      refine G0_neg _ _ _ hW hm ?_
      linarith [show (r - p * q) * (2 * p * q - r + w - p * q + (r - p * q)) =
        w * (r - p * q) by ring]
    · intro hs
      refine G0_pos _ _ _ hW hm ?_
      have h1 : w ^ 2 < w * (r - p * q) := by
        rw [← sq_abs w, ← abs_of_pos hs, abs_mul, sq]
        exact mul_lt_mul_of_pos_left hwg (by rw [hw]; exact hκ)
      linarith [show (2 * p * q - r + w - p * q) * (2 * p * q - r + w - p * q + (r - p * q)) =
        w ^ 2 - w * (r - p * q) by ring]
  -- continuity in x at the two end points
  have hcont : ∀ u : ℝ, |u - (2 * p * q - r)| < η → ContinuousAt (fun t => GG p q r t u) 0 := by
    intro u hu
    obtain ⟨b1, b2⟩ := hb 0 u (by rw [abs_zero]; exact hη) hu
    have h1 : Continuous fun t : ℝ => (![t, u] : Fin 2 → ℝ) :=
      continuous_pi (Fin.forall_fin_two.2 ⟨continuous_id, continuous_const⟩)
    exact ContinuousAt.comp (f := fun t : ℝ => (![t, u] : Fin 2 → ℝ))
      (g := fun b : Fin 2 → ℝ => GG p q r (b 0) (b 1)) (x := (0 : ℝ))
      (GG_cont p q r ![0, u] b1 b2) h1.continuousAt
  have hp1 : |κ| = κ := abs_of_pos hκ
  have hp2 : |-κ| = κ := by rw [abs_neg, hp1]
  have ep : |2 * p * q - r + κ - (2 * p * q - r)| < η := by
    rw [add_sub_cancel_left, hp1]; exact k1
  have em : |2 * p * q - r + -κ - (2 * p * q - r)| < η := by
    rw [add_sub_cancel_left, hp2]; exact k1
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 (min η ε) :=
    Ioo_mem_nhdsGT (lt_min hη hε)
  have hab : 2 * p * q - r + -κ < 2 * p * q - r + κ := by linarith
  have hin : ∀ t ∈ Set.Icc (2 * p * q - r + -κ) (2 * p * q - r + κ),
      |t - (2 * p * q - r)| ≤ κ := by
    intro t ht
    rw [abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hon : ∀ x : ℝ, 0 < x → x < η → ContinuousOn (fun t => GG p q r x t)
      (Set.Icc (2 * p * q - r + -κ) (2 * p * q - r + κ)) := by
    intro x hx hxη t ht
    obtain ⟨b1, b2⟩ := hb x t (by rw [abs_of_pos hx]; exact hxη) ((hin t ht).trans_lt k1)
    have h1 : Continuous fun t : ℝ => (![x, t] : Fin 2 → ℝ) :=
      continuous_pi (Fin.forall_fin_two.2 ⟨continuous_const, continuous_id⟩)
    exact (ContinuousAt.comp (f := fun t : ℝ => (![x, t] : Fin 2 → ℝ))
      (g := fun b : Fin 2 → ℝ => GG p q r (b 0) (b 1)) (x := t)
      (GG_cont p q r ![x, t] b1 b2) h1.continuousAt).continuousWithinAt
  have fin : ∀ x c : ℝ, 0 < x → x < min η ε →
      c ∈ Set.Ioo (2 * p * q - r + -κ) (2 * p * q - r + κ) → GG p q r x c = 0 →
      (∃ᶠ t in 𝓝 c, t ∈ Set.Icc (2 * p * q - r + -κ) (2 * p * q - r + κ) ∧ GG p q r x t < 0) →
      ∃ x u : ℝ, 0 < x ∧ x < ε ∧ x < η ∧ |u - (2 * p * q - r)| < ε ∧
        |u - (2 * p * q - r)| < η ∧ GG p q r x u = 0 ∧
        ∃ᶠ t in 𝓝 u, |t - (2 * p * q - r)| < η ∧ GG p q r x t < 0 := by
    intro x c hx hxm hc h0 hfr
    have h1 := hin c ⟨hc.1.le, hc.2.le⟩
    exact ⟨x, c, hx, hxm.trans_le (min_le_right _ _), hxm.trans_le (min_le_left _ _),
      h1.trans_lt k2, h1.trans_lt k1, h0,
      hfr.mono fun t ht => ⟨(hin t ht.1).trans_lt k1, ht.2⟩⟩
  rcases lt_or_gt_of_ne h.g0 with hneg | hpos
  · have v1 := (hval κ hp1).1 (mul_neg_of_pos_of_neg hκ hneg)
    have v2 := (hval (-κ) hp2).2 (mul_pos_of_neg_of_neg (neg_neg_of_pos hκ) hneg)
    have w1 := ((hcont _ ep).eventually_lt_const v1).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have w2 := ((hcont _ em).eventually_const_lt v2).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    obtain ⟨x, ⟨x1, x2⟩, x3⟩ := ((w1.and w2).and hsmall).exists
    obtain ⟨c, c1, c2, c3⟩ := sign_change (fun t => GG p q r x t) _ _ hab
      (hon x x3.1 (x3.2.trans_le (min_le_left _ _))) x2 x1
    exact fin x c x3.1 x3.2 c1 c2 c3
  · have v1 := (hval κ hp1).2 (mul_pos hκ hpos)
    have v2 := (hval (-κ) hp2).1 (mul_neg_of_neg_of_pos (neg_neg_of_pos hκ) hpos)
    have w1 := ((hcont _ ep).eventually_const_lt v1).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have w2 := ((hcont _ em).eventually_lt_const v2).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    obtain ⟨x, ⟨x1, x2⟩, x3⟩ := ((w1.and w2).and hsmall).exists
    obtain ⟨c, c1, c2, c3⟩ := sign_change' (fun t => GG p q r x t) _ _ hab
      (hon x x3.1 (x3.2.trans_le (min_le_left _ _))) x2 x1
    exact fin x c x3.1 x3.2 c1 c2 c3

theorem curve (p q r : ℝ) (h : Good p q r) :
    ∃ D1 D2 D3 Δ : MvPolynomial (Fin 2) ℝ, ∀ ε : ℝ, 0 < ε → ∃ x u d1 d2 d3 : ℝ,
      0 < x ∧ x < ε ∧ |u - (2 * p * q - r)| < ε ∧
      MvPolynomial.eval ![x, u] Δ ≠ 0 ∧
      d1 = MvPolynomial.eval ![x, u] D1 / MvPolynomial.eval ![x, u] Δ ∧
      d2 = MvPolynomial.eval ![x, u] D2 / MvPolynomial.eval ![x, u] Δ ∧
      d3 = MvPolynomial.eval ![x, u] D3 / MvPolynomial.eval ![x, u] Δ ∧
      |x * d1 - 1 / ((1 - p ^ 2) * (1 - q ^ 2))| < ε ∧
      |d2 - -(1 / 2) / (1 - p ^ 2)| < ε ∧ |d3 - -(1 / 2) / (1 - q ^ 2)| < ε ∧
      0 < dt (ca p q r x) (cb p q r x) u ∧
      FF p q r d1 d2 d3 (ca p q r x) (cb p q r x) u = 0 ∧
      EA p q r d1 d2 d3 (ca p q r x) (cb p q r x) u = 0 ∧
      EB p q r d1 d2 d3 (ca p q r x) (cb p q r x) u = 0 ∧
      EC p q r d1 d2 d3 (ca p q r x) (cb p q r x) u = 0 ∧
      ∃ᶠ b in 𝓝 (![x, u] : Fin 2 → ℝ), MvPolynomial.eval b Δ ≠ 0 ∧
        ca p q r (b 0) ^ 2 < 1 ∧ cb p q r (b 0) ^ 2 < 1 ∧ b 1 ^ 2 < 1 ∧
        0 < dt (ca p q r (b 0)) (cb p q r (b 0)) (b 1) ∧
        FF p q r (MvPolynomial.eval b D1 / MvPolynomial.eval b Δ)
          (MvPolynomial.eval b D2 / MvPolynomial.eval b Δ)
          (MvPolynomial.eval b D3 / MvPolynomial.eval b Δ)
          (ca p q r (b 0)) (cb p q r (b 0)) (b 1) < 0 := by
  obtain ⟨⟨P0, hP0⟩, ⟨P1, hP1⟩, ⟨P2, hP2⟩, ⟨P3, hP3⟩⟩ := pf_all p q r
  have v0 : ∀ x u : ℝ, MvPolynomial.eval ![x, u] (MvPolynomial.X 0 * P0) =
      x * Dl p q r x u := by
    intro x u; rw [map_mul, hP0, MvPolynomial.eval_X]; rfl
  have v1 : ∀ x u : ℝ, MvPolynomial.eval ![x, u] P1 = N1 p q r x u := by
    intro x u; rw [hP1]; rfl
  have v2 : ∀ x u : ℝ, MvPolynomial.eval ![x, u] (MvPolynomial.X 0 * P2) =
      x * N2 p q r x u := by
    intro x u; rw [map_mul, hP2, MvPolynomial.eval_X]; rfl
  have v3 : ∀ x u : ℝ, MvPolynomial.eval ![x, u] (MvPolynomial.X 0 * P3) =
      x * N3 p q r x u := by
    intro x u; rw [map_mul, hP3, MvPolynomial.eval_X]; rfl
  refine ⟨P1, MvPolynomial.X 0 * P2, MvPolynomial.X 0 * P3, MvPolynomial.X 0 * P0,
    fun ε hε => ?_⟩
  obtain ⟨η, hη, hb⟩ := near p q r ε h hε
  obtain ⟨x, u, hx, hxε, hxη, huε, huη, h0, hfr⟩ := tie p q r η ε h hη hε
    fun x u hx hu => ⟨(hb x u hx hu).1, (hb x u hx hu).2.1⟩
  have hxa : |x| < η := by rw [abs_of_pos hx]; exact hxη
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb x u hxa huη
  obtain ⟨t1, t2, t3, t4⟩ := at_point p q r x u hx.ne' b1 b2
  have z1 : x * (N1 p q r x u / (x * Dl p q r x u)) = N1 p q r x u / Dl p q r x u := by
    have := hx.ne'
    field_simp
  refine ⟨x, u, N1 p q r x u / (x * Dl p q r x u), x * N2 p q r x u / (x * Dl p q r x u),
    x * N3 p q r x u / (x * Dl p q r x u), hx, hxε, huε, ?_, ?_, ?_, ?_, ?_, ?_, ?_, b2, ?_,
    t2, t3, t4, ?_⟩
  · rw [v0]; exact mul_ne_zero hx.ne' b1
  · rw [v0, v1]
  · rw [v0, v2]
  · rw [v0, v3]
  · rw [z1]; exact b6
  · rw [mul_div_mul_left _ _ hx.ne']; exact b7
  · rw [mul_div_mul_left _ _ hx.ne']; exact b8
  · rw [t1]; exact h0
  · have hc : Continuous fun t : ℝ => (![x, t] : Fin 2 → ℝ) :=
      continuous_pi (Fin.forall_fin_two.2 ⟨continuous_const, continuous_id⟩)
    refine (hc.tendsto u).frequently (hfr.mono fun t ht => ?_)
    obtain ⟨d1, d2, d3, d4, d5, _⟩ := hb x t hxa ht.1
    obtain ⟨y1, _⟩ := at_point p q r x t hx.ne' d1 d2
    rw [v0, v1, v2, v3]
    refine ⟨mul_ne_zero hx.ne' d1, d3, d4, d5, d2, ?_⟩
    change FF p q r (N1 p q r x t / (x * Dl p q r x t)) (x * N2 p q r x t / (x * Dl p q r x t))
      (x * N3 p q r x t / (x * Dl p q r x t)) (ca p q r x) (cb p q r x) t < 0
    rw [y1]
    exact ht.2

/-- The cell without the factor n / 2. -/
theorem mem_logVor {m : ℕ} (n : ℕ) (hn : 0 < n) (Θ : Set (Matrix (Fin m) (Fin m) ℝ))
    (Sig S : Matrix (Fin m) (Fin m) ℝ) :
    S ∈ logVor n Θ Sig ↔ S.PosDef ∧ ∀ T ∈ Θ,
      0 ≤ Real.log T.det + (S * T⁻¹).trace - (Real.log Sig.det + (S * Sig⁻¹).trace) := by
  have hn' : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  refine and_congr_right fun _ => forall₂_congr fun T _ => ?_
  have h : logLik n Sig S - logLik n T S = (n : ℝ) / 2 *
      (Real.log T.det + (S * T⁻¹).trace - (Real.log Sig.det + (S * Sig⁻¹).trace)) := by
    unfold logLik
    ring
  rw [← sub_nonneg, h]
  exact mul_nonneg_iff_of_pos_left hn'

noncomputable def mk3 (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, a, b; a, 1, c; b, c, 1]

/-- `Sigma + Sigma diag(d) Sigma` -/
noncomputable def Sd (p q r d1 d2 d3 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + d1 + d2 * p ^ 2 + d3 * q ^ 2, p + d1 * p + d2 * p + d3 * q * r,
      q + d1 * q + d2 * p * r + d3 * q;
    p + d1 * p + d2 * p + d3 * q * r, 1 + d1 * p ^ 2 + d2 + d3 * r ^ 2,
      r + d1 * p * q + d2 * r + d3 * r;
    q + d1 * q + d2 * p * r + d3 * q, r + d1 * p * q + d2 * r + d3 * r,
      1 + d1 * q ^ 2 + d2 * r ^ 2 + d3]

theorem elliptope_form (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S ∈ elliptope) :
    S = mk3 (S 0 1) (S 0 2) (S 1 2) := by
  have hsym : ∀ i j, S j i = S i j := fun i j => by simpa using hS.1.isHermitian.apply i j
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mk3, hS.2 0, hS.2 1, hS.2 2, hsym 0 1, hsym 0 2, hsym 1 2]

theorem det_mk3 (a b c : ℝ) : (mk3 a b c).det = dt a b c := by
  unfold mk3 dt
  rw [Matrix.det_fin_three]
  simp
  ring

theorem trace_adj (p q r d1 d2 d3 a b c : ℝ) :
    (Sd p q r d1 d2 d3 * (mk3 a b c).adjugate).trace = TR p q r d1 d2 d3 a b c := by
  unfold mk3 Sd TR adj trS
  rw [Matrix.adjugate_fin_three_of, Matrix.trace_fin_three]
  simp [Matrix.mul_apply, Fin.sum_univ_three]
  ring

theorem trace_inv (p q r d1 d2 d3 a b c : ℝ) :
    (Sd p q r d1 d2 d3 * (mk3 a b c)⁻¹).trace = TR p q r d1 d2 d3 a b c / dt a b c := by
  rw [Matrix.inv_def, det_mk3, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.trace_smul,
    trace_adj, smul_eq_mul, div_eq_inv_mul]

theorem TR_self (p q r d1 d2 d3 : ℝ) :
    TR p q r d1 d2 d3 p q r = (d1 + d2 + d3 + 3) * dt p q r := by
  unfold TR adj trS dt; ring

theorem FF_mat (p q r d1 d2 d3 a b c : ℝ) (hd : 0 < dt p q r) :
    Real.log (mk3 a b c).det + (Sd p q r d1 d2 d3 * (mk3 a b c)⁻¹).trace -
      (Real.log (mk3 p q r).det + (Sd p q r d1 d2 d3 * (mk3 p q r)⁻¹).trace) =
      FF p q r d1 d2 d3 a b c := by
  rw [trace_inv, trace_inv, det_mk3, det_mk3, TR_self, mul_div_assoc, div_self hd.ne', mul_one]
  unfold FF; ring

theorem form_mk3 (a b c : ℝ) (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (Matrix.mulVec (mk3 a b c) x) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * a * x 0 * x 1 +
      2 * b * x 0 * x 2 + 2 * c * x 1 * x 2 := by
  simp [mk3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem form_Sd (p q r d1 d2 d3 : ℝ) (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (Matrix.mulVec (Sd p q r d1 d2 d3) x) = QS p q r d1 d2 d3 (x 0) (x 1) (x 2) := by
  unfold QS
  simp [Sd, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem elliptope_dt (a b c : ℝ) (h : mk3 a b c ∈ elliptope) :
    a ^ 2 < 1 ∧ b ^ 2 < 1 ∧ c ^ 2 < 1 ∧ 0 < dt a b c := by
  have hd := h.1.det_pos
  rw [det_mk3] at hd
  have h1 : (![-a, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h0 => by simpa using congrFun h0 1
  have h2 : (![-b, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h0 => by simpa using congrFun h0 2
  have h3 : (![0, -c, 1] : Fin 3 → ℝ) ≠ 0 := fun h0 => by simpa using congrFun h0 2
  have f1 := h.1.dotProduct_mulVec_pos h1
  have f2 := h.1.dotProduct_mulVec_pos h2
  have f3 := h.1.dotProduct_mulVec_pos h3
  rw [form_mk3] at f1 f2 f3
  change 0 < (-a) ^ 2 + 1 ^ 2 + 0 ^ 2 + 2 * a * (-a) * 1 + 2 * b * (-a) * 0 + 2 * c * 1 * 0 at f1
  change 0 < (-b) ^ 2 + 0 ^ 2 + 1 ^ 2 + 2 * a * (-b) * 0 + 2 * b * (-b) * 1 + 2 * c * 0 * 1 at f2
  change 0 < 0 ^ 2 + (-c) ^ 2 + 1 ^ 2 + 2 * a * 0 * (-c) + 2 * b * 0 * 1 + 2 * c * (-c) * 1 at f3
  exact ⟨by nlinarith, by nlinarith, by nlinarith, hd⟩

theorem mk3_mem (a b c : ℝ) (ha : a ^ 2 < 1) (hd : 0 < dt a b c) : mk3 a b c ∈ elliptope := by
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_, fun i => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mk3]
  · rw [form_mk3]
    have hA : 0 < 1 - a ^ 2 := by linarith
    by_contra hcon
    apply hx
    have e : (1 - a ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * a * x 0 * x 1 +
        2 * b * x 0 * x 2 + 2 * c * x 1 * x 2) =
        (1 - a ^ 2) * (x 0 + a * x 1 + b * x 2) ^ 2 +
          ((1 - a ^ 2) * x 1 + (c - a * b) * x 2) ^ 2 + dt a b c * x 2 ^ 2 := by
      unfold dt; ring
    have e0 := mul_nonpos_of_nonneg_of_nonpos hA.le (not_lt.1 hcon)
    rw [e] at e0
    have n1 : 0 ≤ (1 - a ^ 2) * (x 0 + a * x 1 + b * x 2) ^ 2 := mul_nonneg hA.le (sq_nonneg _)
    have n2 := sq_nonneg ((1 - a ^ 2) * x 1 + (c - a * b) * x 2)
    have n3 : 0 ≤ dt a b c * x 2 ^ 2 := mul_nonneg hd.le (sq_nonneg _)
    have z3 : dt a b c * x 2 ^ 2 = 0 := by linarith
    have x2 : x 2 = 0 := by
      rcases mul_eq_zero.1 z3 with h | h
      · exact absurd h hd.ne'
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
    have z2 : ((1 - a ^ 2) * x 1 + (c - a * b) * x 2) ^ 2 = 0 := by linarith
    have x1 : x 1 = 0 := by
      have h := pow_eq_zero_iff two_ne_zero |>.1 z2
      rw [x2, mul_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hA.ne'
    have z1 : (1 - a ^ 2) * (x 0 + a * x 1 + b * x 2) ^ 2 = 0 := by linarith
    have x0 : x 0 = 0 := by
      have h := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 z1).resolve_left hA.ne')
      rw [x2, x1] at h
      linarith
    funext i
    fin_cases i
    · exact x0
    · exact x1
    · exact x2
  · fin_cases i <;> simp [mk3]

theorem Sd_posDef (p q r d1 d2 d3 η : ℝ) (hη : 0 < η)
    (h : ∀ g1 g2 g3 : ℝ, η * (g1 ^ 2 + g2 ^ 2 + g3 ^ 2) ≤ QS p q r d1 d2 d3 g1 g2 g3) :
    (Sd p q r d1 d2 d3).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Sd]
  · rw [form_Sd]
    refine lt_of_lt_of_le (mul_pos hη ?_) (h _ _ _)
    by_contra hcon
    apply hx
    have n0 := sq_nonneg (x 0)
    have n1 := sq_nonneg (x 1)
    have n2 := sq_nonneg (x 2)
    have z0 : x 0 ^ 2 = 0 := by linarith
    have z1 : x 1 ^ 2 = 0 := by linarith
    have z2 : x 2 ^ 2 = 0 := by linarith
    funext i
    fin_cases i
    · exact pow_eq_zero_iff two_ne_zero |>.1 z0
    · exact pow_eq_zero_iff two_ne_zero |>.1 z1
    · exact pow_eq_zero_iff two_ne_zero |>.1 z2

/-- functions of two variables that are given by polynomials -/
def IsPol (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ, ∀ y, MvPolynomial.eval y P = f y

theorem IsPol.const (c : ℝ) : IsPol fun _ => c := ⟨MvPolynomial.C c, fun y => by simp⟩

theorem IsPol.coord (i : Fin 2) : IsPol fun y => y i := ⟨MvPolynomial.X i, fun y => by simp⟩

theorem IsPol.ev (P : MvPolynomial (Fin 2) ℝ) : IsPol fun y => MvPolynomial.eval y P :=
  ⟨P, fun _ => rfl⟩

theorem IsPol.add {f g : (Fin 2 → ℝ) → ℝ} (hf : IsPol f) (hg : IsPol g) :
    IsPol fun y => f y + g y := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun y => by rw [map_add, hP, hQ]⟩

theorem IsPol.sub {f g : (Fin 2 → ℝ) → ℝ} (hf : IsPol f) (hg : IsPol g) :
    IsPol fun y => f y - g y := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P - Q, fun y => by rw [map_sub, hP, hQ]⟩

theorem IsPol.mul {f g : (Fin 2 → ℝ) → ℝ} (hf : IsPol f) (hg : IsPol g) :
    IsPol fun y => f y * g y := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun y => by rw [map_mul, hP, hQ]⟩

theorem IsPol.pow {f : (Fin 2 → ℝ) → ℝ} (hf : IsPol f) (n : ℕ) :
    IsPol fun y => f y ^ n := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P ^ n, fun y => by rw [map_pow, hP]⟩

theorem isPol_ca (p q r : ℝ) : IsPol fun y => ca p q r (y 0) := by
  unfold ca
  exact (IsPol.const _).sub ((IsPol.coord 0).mul (IsPol.const _))

theorem isPol_cb (p q r : ℝ) : IsPol fun y => cb p q r (y 0) := by
  unfold cb
  exact (IsPol.const _).sub ((IsPol.coord 0).mul (IsPol.const _))

theorem isPol_dt {a b c : (Fin 2 → ℝ) → ℝ} (ha : IsPol a) (hb : IsPol b) (hc : IsPol c) :
    IsPol fun y => dt (a y) (b y) (c y) := by
  unfold dt
  exact ((((IsPol.const 1).add ((((IsPol.const 2).mul ha).mul hb).mul hc)).sub (ha.pow 2)).sub
    (hb.pow 2)).sub (hc.pow 2)

theorem isPol_adj {a b c : (Fin 2 → ℝ) → ℝ} (ha : IsPol a) (hb : IsPol b) (hc : IsPol c)
    (z1 z2 z3 : ℝ) : IsPol fun y => adj (a y) (b y) (c y) z1 z2 z3 := by
  unfold adj
  exact (((((IsPol.const _).mul ((IsPol.const 1).sub (hc.pow 2))).add
    ((IsPol.const _).mul ((IsPol.const 1).sub (hb.pow 2)))).add
    ((IsPol.const _).mul ((IsPol.const 1).sub (ha.pow 2)))).add
    ((IsPol.const (2 * z1 * z2)).mul ((hb.mul hc).sub ha))).add
    ((IsPol.const (2 * z1 * z3)).mul ((ha.mul hc).sub hb)) |>.add
    ((IsPol.const (2 * z2 * z3)).mul ((ha.mul hb).sub hc))

theorem isPol_trS {a b c : (Fin 2 → ℝ) → ℝ} (ha : IsPol a) (hb : IsPol b) (hc : IsPol c)
    (p q r : ℝ) : IsPol fun y => trS p q r (a y) (b y) (c y) := by
  unfold trS
  exact (((((IsPol.const 3).sub (ha.pow 2)).sub (hb.pow 2)).sub (hc.pow 2)).add
    ((IsPol.const (2 * p)).mul ((hb.mul hc).sub ha))).add
    ((IsPol.const (2 * q)).mul ((ha.mul hc).sub hb)) |>.add
    ((IsPol.const (2 * r)).mul ((ha.mul hb).sub hc))

theorem Sd_apply (p q r d1 d2 d3 : ℝ) (i j : Fin 3) :
    mk3 p q r i j + d1 * (mk3 p q r i 0 * mk3 p q r 0 j) + d2 * (mk3 p q r i 1 * mk3 p q r 1 j) +
      d3 * (mk3 p q r i 2 * mk3 p q r 2 j) = Sd p q r d1 d2 d3 i j := by
  fin_cases i <;> fin_cases j
  · change 1 + d1 * (1 * 1) + d2 * (p * p) +
        d3 * (q * q) = 1 + d1 + d2 * p ^ 2 + d3 * q ^ 2
    ring
  · change p + d1 * (1 * p) + d2 * (p * 1) +
        d3 * (q * r) = p + d1 * p + d2 * p + d3 * q * r
    ring
  · change q + d1 * (1 * q) + d2 * (p * r) +
        d3 * (q * 1) = q + d1 * q + d2 * p * r + d3 * q
    ring
  · change p + d1 * (p * 1) + d2 * (1 * p) +
        d3 * (r * q) = p + d1 * p + d2 * p + d3 * q * r
    ring
  · change 1 + d1 * (p * p) + d2 * (1 * 1) +
        d3 * (r * r) = 1 + d1 * p ^ 2 + d2 + d3 * r ^ 2
    ring
  · change r + d1 * (p * q) + d2 * (1 * r) +
        d3 * (r * 1) = r + d1 * p * q + d2 * r + d3 * r
    ring
  · change q + d1 * (q * 1) + d2 * (r * p) +
        d3 * (1 * q) = q + d1 * q + d2 * p * r + d3 * q
    ring
  · change r + d1 * (q * p) + d2 * (r * 1) +
        d3 * (1 * r) = r + d1 * p * q + d2 * r + d3 * r
    ring
  · change 1 + d1 * (q * q) + d2 * (r * r) +
        d3 * (1 * 1) = 1 + d1 * q ^ 2 + d2 * r ^ 2 + d3
    ring

/-- entries of `Sd` over a common denominator -/
theorem isPol_Sd (p q r : ℝ) (D1 D2 D3 E : MvPolynomial (Fin 2) ℝ) :
    ∃ g : Fin 3 × Fin 3 → MvPolynomial (Fin 2) ℝ, ∀ y, MvPolynomial.eval y E ≠ 0 →
      (Matrix.of fun i j => MvPolynomial.eval y (g (i, j)) / MvPolynomial.eval y E) =
        Sd p q r (MvPolynomial.eval y D1 / MvPolynomial.eval y E)
          (MvPolynomial.eval y D2 / MvPolynomial.eval y E)
          (MvPolynomial.eval y D3 / MvPolynomial.eval y E) := by
  refine ⟨fun i => MvPolynomial.C (mk3 p q r i.1 i.2) * E +
    D1 * MvPolynomial.C (mk3 p q r i.1 0 * mk3 p q r 0 i.2) +
    D2 * MvPolynomial.C (mk3 p q r i.1 1 * mk3 p q r 1 i.2) +
    D3 * MvPolynomial.C (mk3 p q r i.1 2 * mk3 p q r 2 i.2), fun y hy => ?_⟩
  have key : ∀ s d1 d2 d3 t1 t2 t3 e : ℝ, e ≠ 0 →
      (s * e + d1 * t1 + d2 * t2 + d3 * t3) / e =
        s + d1 / e * t1 + d2 / e * t2 + d3 / e * t3 := by
    intro s d1 d2 d3 t1 t2 t3 e he
    field_simp
  ext i j
  rw [Matrix.of_apply, ← Sd_apply, ← key _ _ _ _ _ _ _ _ hy]
  simp only [map_add, map_mul, MvPolynomial.eval_C]

theorem tendsto_of_lt {a e : ℕ → ℝ} {L : ℝ} (h : ∀ n, |a n - L| < e n)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto a atTop (𝓝 L) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) he)
  rw [Real.dist_eq]
  exact (h n).le

theorem key (n : ℕ) (hn : 0 < n) (p q r : ℝ) (h : Good p q r) :
    ¬ IsSemialgebraic {v : Fin 3 × Fin 3 → ℝ |
      (Matrix.of fun i j => v (i, j)) ∈ logVor n elliptope (mk3 p q r)} := by
  obtain ⟨D1, D2, D3, E, hcv⟩ := curve p q r h
  obtain ⟨δ, hδ, hdet⟩ := det_ne p q r h
  have hpA : 0 < 1 - p ^ 2 := by linarith [h.hp]
  have hqB : 0 < 1 - q ^ 2 := by linarith [h.hq]
  have hdu : dt p q (2 * p * q - r) = dt p q r := by unfold dt; ring
  obtain ⟨e, he, heδ, he0⟩ : ∃ e : ℕ → ℝ, (∀ k, 0 < e k) ∧ (∀ k, e k ≤ δ) ∧
      Tendsto e atTop (𝓝 0) := by
    refine ⟨fun k => min δ (1 / ((k : ℝ) + 1)), fun k => lt_min hδ (by positivity),
      fun k => min_le_left _ _, ?_⟩
    exact squeeze_zero (fun k => (lt_min hδ (by positivity)).le) (fun k => min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose x u d1 d2 d3 hx0 hxe hue hE e1 e2 e3 hxd hd2 hd3 hdT hF hA hB hC hout using
    fun k : ℕ => hcv (e k) (he k)
  have hne : ∀ k, dt (ca p q r (x k)) (cb p q r (x k)) (u k) ≠ dt p q r := fun k =>
    hdet (x k) (u k) (d1 k) (d2 k) (d3 k) (hx0 k) ((hxe k).trans_le (heδ k))
      ((hue k).trans_le (heδ k)) ((hxd k).trans_le (heδ k)) ((hd2 k).trans_le (heδ k))
      ((hd3 k).trans_le (heδ k)) (hF k) (hA k) (hB k) (hC k)
  have tx : Tendsto x atTop (𝓝 0) := squeeze_zero (fun k => (hx0 k).le) (fun k => (hxe k).le) he0
  have tu := tendsto_of_lt hue he0
  have t2 := tendsto_of_lt hd2 he0
  have t3 := tendsto_of_lt hd3 he0
  have txd := tendsto_of_lt hxd he0
  have t1 : Tendsto d1 atTop atTop := by
    have hinv : Tendsto (fun k => (x k)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨tx, Eventually.of_forall fun k => hx0 k⟩)
    have hK : 0 < 1 / ((1 - p ^ 2) * (1 - q ^ 2)) := by positivity
    refine (txd.pos_mul_atTop hK hinv).congr fun k => ?_
    have := (hx0 k).ne'
    change x k * d1 k * (x k)⁻¹ = d1 k
    field_simp
  have ta : Tendsto (fun k => ca p q r (x k)) atTop (𝓝 p) := by
    have h1 : Tendsto (fun k => p - x k * (q * (r - p * q) * (1 - p ^ 2))) atTop
        (𝓝 (p - 0 * (q * (r - p * q) * (1 - p ^ 2)))) := (tx.mul_const _).const_sub _
    rw [zero_mul, sub_zero] at h1
    exact h1
  have tb : Tendsto (fun k => cb p q r (x k)) atTop (𝓝 q) := by
    have h1 : Tendsto (fun k => q - x k * (p * (r - p * q) * (1 - q ^ 2))) atTop
        (𝓝 (q - 0 * (p * (r - p * q) * (1 - q ^ 2)))) := (tx.mul_const _).const_sub _
    rw [zero_mul, sub_zero] at h1
    exact h1
  have tdt : Tendsto (fun k => dt (ca p q r (x k)) (cb p q r (x k)) (u k)) atTop
      (𝓝 (dt p q r)) := by
    have hcont : Continuous (fun x : ℝ × ℝ × ℝ => dt x.1 x.2.1 x.2.2) := by
      unfold dt; fun_prop
    have h1 := (hcont.tendsto (p, q, 2 * p * q - r)).comp (ta.prodMk_nhds (tb.prodMk_nhds tu))
    simp only [hdu] at h1
    exact h1
  have tlog : Tendsto (fun k => Real.log (dt (ca p q r (x k)) (cb p q r (x k)) (u k)) -
      Real.log (dt p q r)) atTop (𝓝 0) := by
    have h1 := (tdt.log h.hd.ne').sub_const (Real.log (dt p q r))
    rw [sub_self] at h1
    exact h1
  have hglue := glue p q r h d1 d2 d3 _ _ u t1 t2 t3 ta tb tu hF hA hB hC
  obtain ⟨M, η, ε, hη, hε, hQ⟩ := QS_lower p q r (1 / 2) hpA hqB h.hd (by norm_num) (by norm_num)
  have hPD : ∀ᶠ k in atTop, (Sd p q r (d1 k) (d2 k) (d3 k)).PosDef := by
    have l2 := (Metric.tendsto_nhds.1 t2) ε hε
    have l3 := (Metric.tendsto_nhds.1 t3) ε hε
    filter_upwards [l2, l3, t1.eventually_ge_atTop M] with k h2 h3 h1
    rw [Real.dist_eq] at h2 h3
    refine Sd_posDef p q r _ _ _ η hη fun g1 g2 g3 => ?_
    refine (hQ (d2 k) (d3 k) h2.le (by rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact h3.le) g1 g2 g3).trans ?_
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (g1 + p * g2 + q * g3))
    unfold QS
    linarith
  have hlogb : ∀ᶠ k in atTop, Real.log (dt (ca p q r (x k)) (cb p q r (x k)) (u k)) -
      Real.log (dt p q r) ∈ Set.Icc (-1 : ℝ) 1 :=
    tlog.eventually_mem (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨N0, hN⟩ := eventually_atTop.1 (hglue.and (hPD.and hlogb))
  -- polynomials
  have pa := isPol_ca p q r
  have pb := isPol_cb p q r
  have pu : IsPol fun y => y 1 := IsPol.coord 1
  have pdt := isPol_dt pa pb pu
  obtain ⟨DP, hDP⟩ := (IsPol.const (dt p q r)⁻¹).mul pdt
  obtain ⟨MP, hMP⟩ := (IsPol.ev E).mul pdt
  obtain ⟨NP, hNP⟩ := ((((IsPol.ev D1).add (IsPol.ev D2)).add (IsPol.ev D3)).add
    ((IsPol.const 3).mul (IsPol.ev E))).mul pdt |>.sub
    (((((IsPol.ev D1).mul (isPol_adj pa pb pu 1 p q)).add
      ((IsPol.ev D2).mul (isPol_adj pa pb pu p 1 r))).add
      ((IsPol.ev D3).mul (isPol_adj pa pb pu q r 1))).add
      ((IsPol.ev E).mul (isPol_trS pa pb pu p q r)))
  obtain ⟨g, hg⟩ := isPol_Sd p q r D1 D2 D3 E
  have hval : ∀ k, MvPolynomial.eval ![x k, u k] NP / MvPolynomial.eval ![x k, u k] MP =
      Real.log (dt (ca p q r (x k)) (cb p q r (x k)) (u k)) - Real.log (dt p q r) := by
    intro k
    have h1 := hF k
    have c0 : (![x k, u k] : Fin 2 → ℝ) 0 = x k := rfl
    have c1 : (![x k, u k] : Fin 2 → ℝ) 1 = u k := rfl
    have hT := (hdT k).ne'
    have hE' := hE k
    have n1 := hNP ![x k, u k]
    have n2 := hMP ![x k, u k]
    simp only [c0, c1] at n1 n2
    rw [n1, n2]
    unfold FF at h1
    have h2 : Real.log (dt (ca p q r (x k)) (cb p q r (x k)) (u k)) - Real.log (dt p q r) =
        (d1 k + d2 k + d3 k + 3) - TR p q r (d1 k) (d2 k) (d3 k) (ca p q r (x k))
          (cb p q r (x k)) (u k) / dt (ca p q r (x k)) (cb p q r (x k)) (u k) := by linarith
    rw [h2, e1 k, e2 k, e3 k]
    unfold TR
    generalize dt (ca p q r (x k)) (cb p q r (x k)) (u k) = T at hT ⊢
    generalize MvPolynomial.eval ![x k, u k] E = Y at hE' ⊢
    field_simp
    try ring
  refine not_semialg _ g E DP NP MP {y | ∃ k, N0 ≤ k ∧ y = ![x k, u k]} ?_ ?_ ?_ ?_ ?_ (-1) 1 ?_ ?_
  · rintro y ⟨k, _, rfl⟩
    exact hE k
  · rintro y ⟨k, hk, rfl⟩
    change (Matrix.of fun i j => MvPolynomial.eval ![x k, u k] (g (i, j)) /
      MvPolynomial.eval ![x k, u k] E) ∈ logVor n elliptope (mk3 p q r)
    rw [hg _ (hE k), ← e1 k, ← e2 k, ← e3 k, mem_logVor n hn]
    refine ⟨(hN k hk).2.1, fun T hT => ?_⟩
    have hf := elliptope_form T hT
    have hT' := hT
    rw [hf] at hT' ⊢
    rw [FF_mat _ _ _ _ _ _ _ _ _ h.hd]
    obtain ⟨m1, m2, m3, m4⟩ := elliptope_dt _ _ _ hT'
    exact (hN k hk).1 _ _ _ m1 m2 m3 m4
  · rintro y ⟨k, _, rfl⟩
    refine (hout k).mono ?_
    rintro b ⟨b0, b1, _, _, b4, b5⟩ hmem
    change (Matrix.of fun i j => MvPolynomial.eval b (g (i, j)) /
      MvPolynomial.eval b E) ∈ logVor n elliptope (mk3 p q r) at hmem
    rw [hg _ b0, mem_logVor n hn] at hmem
    have h1 := hmem.2 _ (mk3_mem _ _ _ b1 b4)
    rw [FF_mat _ _ _ _ _ _ _ _ _ h.hd] at h1
    linarith
  · rintro y ⟨k, _, rfl⟩
    rw [hMP]
    exact mul_ne_zero (hE k) (hdT k).ne'
  · intro hfin
    have h0 := hfin.isClosed.mem_of_tendsto tlog (by
      filter_upwards [eventually_ge_atTop N0] with k hk
      exact ⟨_, ⟨k, hk, rfl⟩, hval k⟩)
    obtain ⟨_, ⟨k, _, rfl⟩, hk⟩ := h0
    simp only at hk
    rw [hval k] at hk
    exact hne k (Real.log_injOn_pos (Set.mem_Ioi.2 (hdT k)) (Set.mem_Ioi.2 h.hd) (by linarith))
  · rintro y ⟨k, hk, rfl⟩
    rw [hval k]
    exact (hN k hk).2.2
  · rintro y ⟨k, _, rfl⟩
    have h1 := hDP ![x k, u k]
    rw [hval k, Real.exp_sub, Real.exp_log (hdT k), Real.exp_log h.hd, div_eq_inv_mul]
    exact h1

theorem final : ∀ n : ℕ, 0 < n →
    ∃ p : MvPolynomial (Fin 3) ℝ, p ≠ 0 ∧ ∀ Sig ∈ elliptope,
      MvPolynomial.eval ![Sig 0 1, Sig 0 2, Sig 1 2] p ≠ 0 →
      ¬ IsSemialgebraic {v : Fin 3 × Fin 3 → ℝ |
        (Matrix.of fun i j => v (i, j)) ∈ logVor n elliptope Sig} := by
  intro n hn
  refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1 *
    (MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1), ?_, ?_⟩
  · intro h
    have h1 := congrArg (MvPolynomial.eval ![(1 : ℝ), 1, 2]) h
    simp at h1
    try norm_num at h1
  · intro Sig hSig h
    have h1 : Sig 0 1 * Sig 0 2 * (Sig 1 2 - Sig 0 1 * Sig 0 2) ≠ 0 := by
      intro h0
      apply h
      simpa using h0
    have h2 := mul_ne_zero_iff.1 h1
    have h3 := mul_ne_zero_iff.1 h2.1
    have hf := elliptope_form Sig hSig
    have hm := hSig
    rw [hf] at hm
    obtain ⟨m1, m2, m3, m4⟩ := elliptope_dt _ _ _ hm
    have hk := key n hn _ _ _ ⟨m1, m2, m3, m4, h3.1, h3.2, h2.2⟩
    rw [← hf] at hk
    exact hk

end P2203

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_01487_c2.main := P2203.final
