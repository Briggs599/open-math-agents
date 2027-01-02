import OMAStatements.S_arxiv_2511_22346_c2
import Mathlib

/-! The statement is false. Take the thirteen cells below (rows from the top)

    .##.
    .###
    ##.#
    #.##
    .##.

Comparing the coefficients of degree 0 and 1 gives the exponent `e = 25 - 13 = 12` (25 vertices, 13
cells). But every inner 2-minor has an interior vertex in each of its two terms, where the interior
vertices are the 12 points `1 ≤ x ≤ 3`, `1 ≤ y ≤ 4`. So sending the interior vertices to 0 maps the
ring onto a polynomial ring in the 13 outer vertices, and the Hilbert function is at least
`(m + 12).choose 12`. That is too large for a pole of order 12 at `1`. -/

namespace RookCE

/-- Thirteen cells with two holes. -/
def P : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (1, 0), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (2, 3), (2, 4), (3, 1), (3, 2),
    (3, 3)}

/-- Coefficients of the switching rook polynomial. -/
theorem rook_coeff (Q : Finset (ℕ × ℕ)) (i : ℕ) (hi : i < Q.card + 1) :
    (OMA.S_arxiv_2511_22346_c2.switchingRook Q).coeff i =
      (Nat.card (Quot (OMA.S_arxiv_2511_22346_c2.Switch Q i)) : ℤ) := by
  unfold OMA.S_arxiv_2511_22346_c2.switchingRook
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single i]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
  · intro j _ hj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (fun h => hj h.symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

theorem P_card : P.card = 13 := by decide +kernel

theorem r0 : (OMA.S_arxiv_2511_22346_c2.switchingRook P).coeff 0 = 1 := by
  rw [rook_coeff P 0 (by rw [P_card]; norm_num)]
  have hs : Subsingleton (OMA.S_arxiv_2511_22346_c2.Placement P 0) :=
    ⟨fun F G => Subtype.ext
      ((Finset.card_eq_zero.1 F.2.2.1).trans (Finset.card_eq_zero.1 G.2.2.1).symm)⟩
  have hq : Subsingleton (Quot (OMA.S_arxiv_2511_22346_c2.Switch P 0)) :=
    ⟨fun a b => by
      obtain ⟨a', rfl⟩ := Quot.exists_rep a
      obtain ⟨b', rfl⟩ := Quot.exists_rep b
      rw [hs.elim a' b']⟩
  have hn : Nonempty (Quot (OMA.S_arxiv_2511_22346_c2.Switch P 0)) :=
    ⟨Quot.mk _ ⟨∅, Finset.empty_subset _, rfl,
      fun c hc => absurd hc (Finset.notMem_empty c)⟩⟩
  rw [Nat.card_unique, Nat.cast_one]

/-- One rook cannot be switched. -/
theorem no_switch (F G : OMA.S_arxiv_2511_22346_c2.Placement P 1) :
    ¬ OMA.S_arxiv_2511_22346_c2.Switch P 1 F G := by
  rintro ⟨i, m, k, l, hik, -, -, h1, h2, -⟩
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 F.2.2.1
  rw [hc, Finset.mem_singleton] at h1 h2
  have h3 : ((i, m) : ℕ × ℕ) = (k, l) := h1.trans h2.symm
  have h4 : i = k := congrArg Prod.fst h3
  omega

/-- The placement of one rook on a cell. -/
def one (c : {c // c ∈ P}) : OMA.S_arxiv_2511_22346_c2.Placement P 1 :=
  ⟨{c.1}, Finset.singleton_subset_iff.2 c.2, Finset.card_singleton _, fun a ha b hb hab =>
    absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab⟩

theorem one_bij : Function.Bijective
    (fun c : {c // c ∈ P} => Quot.mk (OMA.S_arxiv_2511_22346_c2.Switch P 1) (one c)) := by
  constructor
  · intro a b hab
    have h1 := congrArg (Quot.lift (fun F : OMA.S_arxiv_2511_22346_c2.Placement P 1 => F.1)
      (fun F G h => absurd h (no_switch F G))) hab
    have h2 : ({a.1} : Finset (ℕ × ℕ)) = {b.1} := h1
    exact Subtype.ext (Finset.singleton_injective h2)
  · intro q
    obtain ⟨F, rfl⟩ := Quot.exists_rep q
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 F.2.2.1
    have hm : c ∈ P := F.2.1 (by rw [hc]; exact Finset.mem_singleton_self c)
    refine ⟨⟨c, hm⟩, ?_⟩
    exact congrArg (Quot.mk _) (Subtype.ext hc.symm)

theorem r1 : (OMA.S_arxiv_2511_22346_c2.switchingRook P).coeff 1 = 13 := by
  have h : Nat.card (Quot (OMA.S_arxiv_2511_22346_c2.Switch P 1)) = 13 := by
    rw [← Nat.card_congr (Equiv.ofBijective _ one_bij), Nat.card_eq_fintype_card,
      Fintype.card_coe, P_card]
  exact (rook_coeff P 1 (by rw [P_card]; norm_num)).trans
    ((congrArg (Nat.cast : ℕ → ℤ) h).trans (by norm_num))

theorem vertices_card : (OMA.S_arxiv_2511_22346_c2.vertices P).card = 25 := by decide +kernel

/-- The forms of degree one are spanned by the 25 vertices. -/
theorem h1 (K : Type) [Field K] : OMA.S_arxiv_2511_22346_c2.hilbert K P 1 ≤ 25 := by
  unfold OMA.S_arxiv_2511_22346_c2.hilbert
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
  refine (finrank_range_le_card (R := K) _).trans ?_
  rw [Fintype.card_coe, vertices_card]

end RookCE

namespace RookCE
section L1
open MvPolynomial OMA.S_arxiv_2511_22346_c2

/-- If `φ` kills `I` and has the variables of `τ` in its range, the Hilbert function of the quotient by
`I` is at least that of the polynomial ring in `τ`. -/
theorem low_gen {σ τ : Type} [Finite σ] [Fintype τ] [DecidableEq τ] (K : Type) [Field K]
    (I : Ideal (MvPolynomial σ K)) (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (hI : ∀ f : MvPolynomial σ K, f ∈ I → φ f = 0) (j : τ → σ) (hj : ∀ t, φ (X (j t)) = X t) (m : ℕ) :
    Fintype.card (Sym τ m) ≤ Module.finrank K ((homogeneousSubmodule σ K m).map
      (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  have hfin : Module.Finite K ((homogeneousSubmodule σ K m).map
      (Ideal.Quotient.mkₐ K I).toLinearMap) :=
    Module.Finite.iff_fg.2 ((homogeneousSubmodule_fg σ K m).map _)
  have hdeg : ∀ s : Sym τ m, (Multiset.toFinsupp s.1).degree = m := by
    intro s
    have h1 := Multiset.toFinsupp_sum_eq s.1
    rw [s.2] at h1
    exact h1
  have hmem : ∀ s : Sym τ m, rename j (monomial (Multiset.toFinsupp s.1) (1 : K)) ∈
      homogeneousSubmodule σ K m := fun s =>
    (mem_homogeneousSubmodule m _).2
      (isHomogeneous_monomial (1 : K) (hdeg s)).rename_isHomogeneous
  have hφ : ∀ p : MvPolynomial τ K, φ (rename j p) = p := by
    intro p
    have h1 : φ.comp (rename j) = AlgHom.id K (MvPolynomial τ K) := by
      refine MvPolynomial.algHom_ext fun t => ?_
      rw [AlgHom.comp_apply, rename_X, hj, AlgHom.id_apply]
    have h2 := DFunLike.congr_fun h1 p
    rwa [AlgHom.comp_apply, AlgHom.id_apply] at h2
  let b : Sym τ m → ((homogeneousSubmodule σ K m).map (Ideal.Quotient.mkₐ K I).toLinearMap) :=
    fun s => ⟨(Ideal.Quotient.mkₐ K I).toLinearMap (rename j (monomial (Multiset.toFinsupp s.1) 1)),
      Submodule.mem_map_of_mem (hmem s)⟩
  let g : ((homogeneousSubmodule σ K m).map (Ideal.Quotient.mkₐ K I).toLinearMap) →ₗ[K]
      MvPolynomial τ K := (Ideal.Quotient.liftₐ I φ hI).toLinearMap ∘ₗ Submodule.subtype _
  have hgb : (g ∘ b : Sym τ m → MvPolynomial τ K) =
      fun s => monomial (Multiset.toFinsupp s.1) (1 : K) := by
    funext s
    have h1 := DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I φ hI)
      (rename j (monomial (Multiset.toFinsupp s.1) (1 : K)))
    exact h1.trans (hφ _)
  have hli : LinearIndependent K (fun s : Sym τ m => monomial (Multiset.toFinsupp s.1) (1 : K)) := by
    have h1 := (basisMonomials τ K).linearIndependent
    rw [coe_basisMonomials] at h1
    exact h1.comp (fun s : Sym τ m => Multiset.toFinsupp s.1)
      fun s t h => Subtype.ext (Multiset.toFinsupp.injective h)
  have hb : LinearIndependent K b := by
    refine LinearIndependent.of_comp g ?_
    rw [hgb]
    exact hli
  exact hb.fintype_card_le_finrank

/-- the outer vertices -/
def T : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (0, 3), (1, 0), (1, 5), (2, 0), (2, 5), (3, 0), (3, 5),
  (4, 1), (4, 2), (4, 3), (4, 4)}

theorem T_sub : ∀ v ∈ T, v ∈ vertices P := by decide +kernel

theorem T_diag : ∀ a ∈ T, ∀ b ∈ T, a.1 < b.1 → a.2 < b.2 → ∃ r ∈ Finset.range 4, ∃ s ∈ Finset.range 5,
    a.1 ≤ r ∧ r < b.1 ∧ a.2 ≤ s ∧ s < b.2 ∧ (r, s) ∉ P := by decide +kernel

theorem T_anti : ∀ c ∈ T, ∀ e ∈ T, c.1 < e.1 → e.2 < c.2 → ∃ r ∈ Finset.range 4, ∃ s ∈ Finset.range 5,
    c.1 ≤ r ∧ r < e.1 ∧ e.2 ≤ s ∧ s < c.2 ∧ (r, s) ∉ P := by decide +kernel

/-- inner vertices go to zero -/
noncomputable def toOuter (K : Type) [Field K] :
    MvPolynomial {v // v ∈ vertices P} K →ₐ[K] MvPolynomial {v // v ∈ T} K :=
  aeval fun v => if h : v.1 ∈ T then X ⟨v.1, h⟩ else 0

theorem toOuter_X (K : Type) [Field K] (v : {v // v ∈ vertices P}) :
    toOuter K (X v) = if h : v.1 ∈ T then X ⟨v.1, h⟩ else 0 := by
  unfold toOuter
  rw [aeval_X]

theorem toOuter_mul (K : Type) [Field K] (v w : {v // v ∈ vertices P})
    (h : ¬ (v.1 ∈ T ∧ w.1 ∈ T)) : toOuter K (X v * X w) = 0 := by
  rw [map_mul, toOuter_X, toOuter_X]
  by_cases h1 : v.1 ∈ T
  · rw [dif_neg (fun h2 : w.1 ∈ T => h ⟨h1, h2⟩), mul_zero]
  · rw [dif_neg h1, zero_mul]

theorem toOuter_ideal (K : Type) [Field K] (f : MvPolynomial {v // v ∈ vertices P} K)
    (hf : f ∈ minorIdeal K P) : toOuter K f = 0 := by
  have h1 : minorIdeal K P ≤ RingHom.ker (toOuter K) := by
    unfold minorIdeal
    rw [Ideal.span_le]
    rintro f ⟨a, b, c, e, i, j, k, l, hik, hjl, hin, ha, hb, hc, he, rfl⟩
    show toOuter K (X a * X b - X c * X e) = 0
    rw [map_sub, toOuter_mul, toOuter_mul, sub_zero]
    · rintro ⟨h1, h2⟩
      rw [hc] at h1
      rw [he] at h2
      obtain ⟨r, _, s, _, h3, h4, h5, h6, h7⟩ := T_anti _ h1 _ h2 hik hjl
      exact h7 (hin r s h3 h4 h5 h6)
    · rintro ⟨h1, h2⟩
      rw [ha] at h1
      rw [hb] at h2
      obtain ⟨r, _, s, _, h3, h4, h5, h6, h7⟩ := T_diag _ h1 _ h2 hik hjl
      exact h7 (hin r s h3 h4 h5 h6)
  exact h1 hf

/-- L1: the ring has at least the Hilbert function of a polynomial ring in 13 variables -/
theorem hlow (K : Type) [Field K] : ∀ m, (m + 12).choose 12 ≤ hilbert K P m := by
  intro m
  have h1 := low_gen K (minorIdeal K P) (toOuter K) (toOuter_ideal K)
    (fun t : {v // v ∈ T} => (⟨t.1, T_sub t.1 t.2⟩ : {v // v ∈ vertices P}))
    (fun t => by rw [toOuter_X, dif_pos t.2]) m
  have hT : Fintype.card {v // v ∈ T} = 13 := by
    rw [Fintype.card_coe]
    decide +kernel
  rw [Sym.card_sym_eq_choose, hT] at h1
  have h2 : (13 + m - 1).choose m = (m + 12).choose 12 := by
    rw [show 13 + m - 1 = m + 12 by omega]
    exact Nat.choose_symm_add
  rw [h2] at h1
  exact h1

end L1
end RookCE

namespace RookGrowth

open PowerSeries in
theorem c0 (φ ψ : PowerSeries ℤ) : coeff 0 (φ * ψ) = coeff 0 φ * coeff 0 ψ := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]

open PowerSeries in
theorem c1 (φ ψ : PowerSeries ℤ) :
    coeff 1 (φ * ψ) = coeff 0 φ * coeff 1 ψ + coeff 1 φ * coeff 0 ψ := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

open PowerSeries in
theorem base : coeff 0 (1 - X : PowerSeries ℤ) = 1 ∧ coeff 1 (1 - X : PowerSeries ℤ) = -1 := by
  constructor
  · rw [map_sub, coeff_one, coeff_X]
    norm_num
  · rw [map_sub, coeff_one, coeff_X]
    norm_num

open PowerSeries in
theorem pw (e : ℕ) : coeff 0 ((1 - X : PowerSeries ℤ) ^ e) = 1 ∧
    coeff 1 ((1 - X : PowerSeries ℤ) ^ e) = -(e : ℤ) := by
  induction e with
  | zero =>
    rw [pow_zero, coeff_one, coeff_one]
    norm_num
  | succ e ih =>
    rw [pow_succ, c0, c1, ih.1, ih.2, base.1, base.2]
    constructor
    · norm_num
    · push_cast
      ring

/-- A function that grows at least like a polynomial of degree 12 has no Hilbert series with a pole
of order at most 12 at `1`. -/
theorem growth (H : ℕ → ℕ) (r : Polynomial ℤ) (e : ℕ)
    (hE : PowerSeries.mk (fun m => (H m : ℤ)) * (1 - PowerSeries.X) ^ e = (r : PowerSeries ℤ))
    (r0 : r.coeff 0 = 1) (r1 : r.coeff 1 = 13) (h1 : H 1 ≤ 25)
    (hlow : ∀ m, (m + 12).choose 12 ≤ H m) : False := by
  have a0 := congrArg (PowerSeries.coeff 0) hE
  have a1 := congrArg (PowerSeries.coeff 1) hE
  rw [c0, (pw e).1, PowerSeries.coeff_mk, Polynomial.coeff_coe, r0, mul_one] at a0
  rw [c1, (pw e).1, (pw e).2, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Polynomial.coeff_coe, r1,
    a0] at a1
  have he : e ≤ 12 := by
    have h2 : (H 1 : ℤ) ≤ 25 := by exact_mod_cast h1
    have h3 : (e : ℤ) ≤ 12 := by linarith
    exact_mod_cast h3
  obtain ⟨f, hf⟩ : ∃ f, e + f = 12 := ⟨12 - e, by omega⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℤ, p = r * (1 - Polynomial.X) ^ f := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : PowerSeries ℤ, A = PowerSeries.mk (fun m => (H m : ℤ)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : PowerSeries ℤ,
      G = PowerSeries.mk (fun n => ((11 + n).choose 11 : ℤ)) := ⟨_, rfl⟩
  have hinv : (1 - PowerSeries.X : PowerSeries ℤ) ^ 12 * G = 1 := by
    have h2 := (PowerSeries.invOneSubPow ℤ 12).inv_val
    rw [hG]
    exact h2
  have hp' : (p : PowerSeries ℤ) = (r : PowerSeries ℤ) * (1 - PowerSeries.X) ^ f := by
    rw [hp, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X]
  have hAG : A = (p : PowerSeries ℤ) * G := by
    rw [hp', ← hE, ← hA, mul_assoc A, ← pow_add, hf, mul_assoc, hinv, mul_one]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).natAbs :=
    ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = p.natDegree + 12 * R := ⟨_, rfl⟩
  have up : (H m : ℤ) ≤ (R : ℤ) * ((11 + m).choose 11 : ℤ) := by
    have h2 : (H m : ℤ) = PowerSeries.coeff m A := by rw [hA, PowerSeries.coeff_mk]
    rw [h2, hAG, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h3 : (R : ℤ) = ∑ i ∈ Finset.range m.succ, ((p.coeff i).natAbs : ℤ) := by
      rw [hR, Nat.cast_sum]
      refine Finset.sum_subset (fun i hi => ?_) (fun i _ hi => ?_)
      · rw [Finset.mem_range] at hi ⊢
        omega
      · rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        rfl
    rw [h3, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Polynomial.coeff_coe, hG, PowerSeries.coeff_mk]
    have h4 : ((11 + (m - i)).choose 11 : ℤ) ≤ ((11 + m).choose 11 : ℤ) := by
      exact_mod_cast Nat.choose_le_choose 11 (by omega)
    have h5 : p.coeff i ≤ ((p.coeff i).natAbs : ℤ) := Int.le_natAbs
    have h6 : (0 : ℤ) ≤ ((11 + (m - i)).choose 11 : ℤ) := by positivity
    have h7 : (0 : ℤ) ≤ ((p.coeff i).natAbs : ℤ) := by positivity
    exact (mul_le_mul_of_nonneg_right h5 h6).trans (mul_le_mul_of_nonneg_left h4 h7)
  have up' : H m ≤ R * (11 + m).choose 11 := by exact_mod_cast up
  have low := hlow m
  have id1 := Nat.add_one_mul_choose_eq (m + 11) 11
  have hc : 0 < (m + 11).choose 11 := Nat.choose_pos (by omega)
  rw [add_comm 11 m] at up'
  have id2 : (m + 12) * (m + 11).choose 11 = (m + 12).choose 12 * 12 := id1
  have h8 : (m + 12) * (m + 11).choose 11 ≤ 12 * R * (m + 11).choose 11 := by
    rw [id2]
    calc (m + 12).choose 12 * 12 ≤ (R * (m + 11).choose 11) * 12 :=
          Nat.mul_le_mul_right 12 (low.trans up')
      _ = 12 * R * (m + 11).choose 11 := by ring
  have h9 := Nat.le_of_mul_le_mul_right h8 hc
  omega

end RookGrowth

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2511_22346_c2.main) := by
  intro H
  obtain ⟨e, hE⟩ := H ℚ RookCE.P
  exact RookGrowth.growth (OMA.S_arxiv_2511_22346_c2.hilbert ℚ RookCE.P) _ e hE RookCE.r0 RookCE.r1
    (RookCE.h1 ℚ) (RookCE.hlow ℚ)
