import OMAStatements.S_how_many_ordered_quadruples_are_needed_to_cover_every_rankin_p_0034
import Mathlib

/-!
Proof of `25 ≤ f(4) ≤ 60`.

Upper bound: an explicit family of 60 oriented quadruples on 27 vertices. Vertices `0, 1, 2` form
a base triple; for each of its six orderings `π_j` there is a vertex `a_j = 3 + j` and the edge
`(π_j, a_j)`. For each insertion slot `i` of `a_j` into `π_j` there is a vertex `b_{j,i}` and three
edges obtained from the inserted quadruple by replacing its entry in slot 0, 2 or 3 by `b_{j,i}`.
Given an order, the base triple is increasing along some `π_j`; either `(π_j, a_j)` is increasing,
or `a_j` lies in a slot `i` and the inserted quadruple is increasing; then wherever `b_{j,i}` lies,
one of the three replaced quadruples is increasing.

Lower bound: each edge is increasing in exactly `m!/24` of the `m!` orders (fibres of `Tuple.sort`),
so a family with Property O and at most 24 edges has exactly 24 edges and exactly one increasing edge
in every order. Fix an edge `e₁`, move its vertices to the four lowest ranks, and run through the 24
orders that permute these four ranks. `e₁` is increasing in exactly one of them; any other edge
misses one of the four lowest ranks, and a direct count shows it is increasing in a multiple of 4 of
them. Summing gives `24 ≡ 1 (mod 4)`, a contradiction.
-/

namespace OMA.quad_cover_proof

open OMA.S_how_many_ordered_quadruples_are_needed_to_cover_every_rankin_p_0034
open Finset
open scoped Nat

lemma sm4 {α : Type*} [Preorder α] (g : Fin 4 → α) (h0 : g 0 < g 1) (h1 : g 1 < g 2)
    (h2 : g 2 < g 3) : StrictMono g := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  exacts [h0, h1, h2]

/-! ## The upper bound -/

def πv : Fin 6 → Fin 3 → Fin 27 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

def av : Fin 6 → Fin 27 := ![3, 4, 5, 6, 7, 8]

def bv : Fin 6 → Fin 3 → Fin 27 :=
  ![![9, 10, 11], ![12, 13, 14], ![15, 16, 17], ![18, 19, 20], ![21, 22, 23], ![24, 25, 26]]

def baseF (j : Fin 6) : Fin 4 → Fin 27 := ![πv j 0, πv j 1, πv j 2, av j]

def insF (j : Fin 6) : Fin 3 → Fin 4 → Fin 27 :=
  ![![av j, πv j 0, πv j 1, πv j 2], ![πv j 0, av j, πv j 1, πv j 2],
    ![πv j 0, πv j 1, av j, πv j 2]]

def extF (j : Fin 6) (i : Fin 3) : Fin 3 → Fin 4 → Fin 27 :=
  ![![bv j i, insF j i 1, insF j i 2, insF j i 3],
    ![insF j i 0, insF j i 1, bv j i, insF j i 3],
    ![insF j i 0, insF j i 1, insF j i 2, bv j i]]

lemma baseF_inj : ∀ j, Function.Injective (baseF j) := by decide +kernel

lemma extF_inj : ∀ j i l, Function.Injective (extF j i l) := by decide +kernel

lemma av_ne_πv : ∀ j k, av j ≠ πv j k := by decide +kernel

lemma bv_ne_insF : ∀ j i k, bv j i ≠ insF j i k := by decide +kernel

def baseE (j : Fin 6) : Fin 4 ↪ Fin 27 := ⟨baseF j, baseF_inj j⟩

def extE (x : Fin 6 × Fin 3 × Fin 3) : Fin 4 ↪ Fin 27 :=
  ⟨extF x.1 x.2.1 x.2.2, extF_inj x.1 x.2.1 x.2.2⟩

def E60 : Finset (Fin 4 ↪ Fin 27) := univ.image baseE ∪ univ.image extE

lemma E60_card : E60.card = 60 := by decide +kernel

lemma bb : ∀ j j' : Fin 6, univ.image (baseF j) = univ.image (baseF j') → j = j' := by
  decide +kernel

lemma be : ∀ (j : Fin 6) (x : Fin 6 × Fin 3 × Fin 3),
    univ.image (baseF j) ≠ univ.image (extF x.1 x.2.1 x.2.2) := by
  decide +kernel

lemma ee : ∀ x x' : Fin 6 × Fin 3 × Fin 3,
    univ.image (extF x.1 x.2.1 x.2.2) = univ.image (extF x'.1 x'.2.1 x'.2.2) → x = x' := by
  decide +kernel

lemma E60_oriented : IsOriented E60 := by
  intro e₁ h₁ e₂ h₂ hr
  have hr' : univ.image (⇑e₁) = univ.image (⇑e₂) := by
    rw [← Finset.coe_inj]
    simpa using hr
  simp only [E60, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h₁ h₂
  rcases h₁ with ⟨j, rfl⟩ | ⟨x, rfl⟩ <;> rcases h₂ with ⟨j', rfl⟩ | ⟨x', rfl⟩
  · exact congrArg baseE (bb j j' hr')
  · exact absurd hr' (be j x')
  · exact absurd hr'.symm (be j' x)
  · exact congrArg extE (ee x x' hr')

lemma baseE_mem (j : Fin 6) : baseE j ∈ E60 :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma extE_mem (x : Fin 6 × Fin 3 × Fin 3) : extE x ∈ E60 :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma step3 (σ : Equiv.Perm (Fin 27)) (j : Fin 6) (i : Fin 3)
    (h0 : σ (insF j i 0) < σ (insF j i 1)) (h1 : σ (insF j i 1) < σ (insF j i 2))
    (h2 : σ (insF j i 2) < σ (insF j i 3)) :
    ∃ e ∈ E60, StrictMono (fun k => σ (e k)) := by
  have hb : ∀ k, σ (bv j i) ≠ σ (insF j i k) := fun k => σ.injective.ne (bv_ne_insF j i k)
  rcases lt_or_gt_of_ne (hb 1) with c | c
  · exact ⟨extE (j, i, 0), extE_mem _, sm4 (fun k => σ (extE (j, i, 0) k)) c h1 h2⟩
  · rcases lt_or_gt_of_ne (hb 3) with d | d
    · exact ⟨extE (j, i, 1), extE_mem _, sm4 (fun k => σ (extE (j, i, 1) k)) h0 c d⟩
    · exact ⟨extE (j, i, 2), extE_mem _, sm4 (fun k => σ (extE (j, i, 2) k)) h0 h1 (h2.trans d)⟩

lemma step2 (σ : Equiv.Perm (Fin 27)) (j : Fin 6)
    (h0 : σ (πv j 0) < σ (πv j 1)) (h1 : σ (πv j 1) < σ (πv j 2)) :
    ∃ e ∈ E60, StrictMono (fun k => σ (e k)) := by
  have ha : ∀ k, σ (av j) ≠ σ (πv j k) := fun k => σ.injective.ne (av_ne_πv j k)
  rcases lt_or_gt_of_ne (ha 2) with c | c
  · rcases lt_or_gt_of_ne (ha 1) with d | d
    · rcases lt_or_gt_of_ne (ha 0) with f | f
      · exact step3 σ j 0 f h0 h1
      · exact step3 σ j 1 f d h1
    · exact step3 σ j 2 h0 d c
  · exact ⟨baseE j, baseE_mem j, sm4 (fun k => σ (baseE j k)) h0 h1 c⟩

lemma propO : PropertyO E60 := by
  intro σ
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h02 with b | b <;>
    rcases lt_or_gt_of_ne h12 with c | c
  · exact step2 σ 0 a c
  · exact step2 σ 1 b c
  · exact absurd (lt_trans b (lt_trans a c)) (lt_irrefl _)
  · exact step2 σ 4 b a
  · exact step2 σ 2 a b
  · exact absurd (lt_trans a (lt_trans b c)) (lt_irrefl _)
  · exact step2 σ 3 c b
  · exact step2 σ 5 c a

/-! ## Finite pattern counts (all kernel-checked) -/

/-- The 24 permutations of `Fin 4`, as tables. -/
def Lf : Fin 24 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1],
    ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0],
    ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0],
    ![3, 0, 1, 2], ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]

lemma Lf_inj : ∀ k, Function.Injective (Lf k) := by decide +kernel

/-- Comparison of two coded positions: `some a` is one of the four lowest ranks (its relative order
is given by the table `t`), `none` is a higher rank. -/
def Rb (t : Fin 4 → Fin 4) : Option (Fin 4) → Option (Fin 4) → Bool
  | some a, some b => decide (t a < t b)
  | some _, none => true
  | none, some _ => false
  | none, none => true

lemma pattern4 : ∀ a b c d : Option (Fin 4), (a = none ∨ b = none ∨ c = none ∨ d = none) →
    4 ∣ (univ.filter (fun k : Fin 24 =>
      ∀ i j : Fin 4, i < j → Rb (Lf k) (![a, b, c, d] i) (![a, b, c, d] j) = true)).card := by
  decide +kernel

lemma pattern_id : (univ.filter (fun k : Fin 24 =>
    ∀ i j : Fin 4, i < j → Rb (Lf k) (some i) (some j) = true)).card = 1 := by
  decide +kernel

lemma pattern (u : Fin 4 → Option (Fin 4)) (hu : ∃ i, u i = none) :
    4 ∣ (univ.filter (fun k : Fin 24 => ∀ i j : Fin 4, i < j → Rb (Lf k) (u i) (u j) = true)).card := by
  have hu' : u = ![u 0, u 1, u 2, u 3] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨i, hi⟩ := hu
  rw [hu']
  apply pattern4
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr hi))

/-- The permutation of `Fin 4` with table `Lf k`. -/
noncomputable def L (k : Fin 24) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (Lf k) (Finite.injective_iff_bijective.mp (Lf_inj k))

/-! ## The lower bound -/

section Lower

variable {m : ℕ}

/-- Acting by the table `t` on the four lowest ranks, fixing the others. -/
def Tm (hm : 4 ≤ m) (t : Fin 4 → Fin 4) (y : Fin m) : Fin m :=
  if h : y.val < 4 then Fin.castLE hm (t ⟨y.val, h⟩) else y

/-- The code of a rank: `some r` for the four lowest ranks, `none` otherwise. -/
def codeV (y : Fin m) : Option (Fin 4) :=
  if h : y.val < 4 then some ⟨y.val, h⟩ else none

lemma T_lt_iff (hm : 4 ≤ m) (t : Fin 4 → Fin 4) (x y : Fin m) :
    Tm hm t x < Tm hm t y ↔
      (Rb t (codeV x) (codeV y) = true ∧ (codeV x = none → codeV y = none → x < y)) := by
  by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4
  · have e1 : Tm hm t x = Fin.castLE hm (t ⟨x.val, hx⟩) := by rw [Tm, dif_pos hx]
    have e2 : Tm hm t y = Fin.castLE hm (t ⟨y.val, hy⟩) := by rw [Tm, dif_pos hy]
    have c1 : codeV x = some ⟨x.val, hx⟩ := by rw [codeV, dif_pos hx]
    have c2 : codeV y = some ⟨y.val, hy⟩ := by rw [codeV, dif_pos hy]
    rw [e1, e2, c1, c2, Fin.castLE_lt_castLE_iff]
    simp [Rb]
  · have e1 : Tm hm t x = Fin.castLE hm (t ⟨x.val, hx⟩) := by rw [Tm, dif_pos hx]
    have e2 : Tm hm t y = y := by rw [Tm, dif_neg hy]
    have c1 : codeV x = some ⟨x.val, hx⟩ := by rw [codeV, dif_pos hx]
    have c2 : codeV y = none := by rw [codeV, dif_neg hy]
    rw [e1, e2, c1, c2]
    have hb : (t ⟨x.val, hx⟩).val < 4 := (t ⟨x.val, hx⟩).isLt
    have hlt : Fin.castLE hm (t ⟨x.val, hx⟩) < y := by
      rw [Fin.lt_def]
      show (t ⟨x.val, hx⟩).val < y.val
      omega
    simp [Rb, hlt]
  · have e1 : Tm hm t x = x := by rw [Tm, dif_neg hx]
    have e2 : Tm hm t y = Fin.castLE hm (t ⟨y.val, hy⟩) := by rw [Tm, dif_pos hy]
    have c1 : codeV x = none := by rw [codeV, dif_neg hx]
    have c2 : codeV y = some ⟨y.val, hy⟩ := by rw [codeV, dif_pos hy]
    rw [e1, e2, c1, c2]
    have hb : (t ⟨y.val, hy⟩).val < 4 := (t ⟨y.val, hy⟩).isLt
    have hlt : ¬ x < Fin.castLE hm (t ⟨y.val, hy⟩) := by
      rw [Fin.lt_def]
      show ¬ x.val < (t ⟨y.val, hy⟩).val
      omega
    simp [Rb, hlt]
  · have e1 : Tm hm t x = x := by rw [Tm, dif_neg hx]
    have e2 : Tm hm t y = y := by rw [Tm, dif_neg hy]
    have c1 : codeV x = none := by rw [codeV, dif_neg hx]
    have c2 : codeV y = none := by rw [codeV, dif_neg hy]
    rw [e1, e2, c1, c2]
    simp [Rb]

lemma sm_T_iff (hm : 4 ≤ m) (t : Fin 4 → Fin 4) (f : Fin 4 → Fin m) :
    StrictMono (fun i => Tm hm t (f i)) ↔
      ((∀ i j : Fin 4, i < j → Rb t (codeV (f i)) (codeV (f j)) = true) ∧
       (∀ i j : Fin 4, i < j → codeV (f i) = none → codeV (f j) = none → f i < f j)) := by
  constructor
  · intro h
    exact ⟨fun i j hij => ((T_lt_iff hm t _ _).1 (h hij)).1,
      fun i j hij => ((T_lt_iff hm t _ _).1 (h hij)).2⟩
  · rintro ⟨h1, h2⟩ i j hij
    exact (T_lt_iff hm t _ _).2 ⟨h1 i j hij, h2 i j hij⟩

lemma O_apply (hm : 4 ≤ m) (e1 : Fin 4 ↪ Fin m) (σ0 : Equiv.Perm (Fin m))
    (hσ0 : ∀ i, σ0 (e1 i) = Fin.castLE hm i) (τ : Equiv.Perm (Fin 4)) (x : Fin m) :
    (σ0 * τ.viaFintypeEmbedding e1) x = Tm hm τ (σ0 x) := by
  rw [Equiv.Perm.mul_apply]
  by_cases hx : x ∈ Set.range e1
  · obtain ⟨i, rfl⟩ := hx
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image, hσ0, hσ0]
    have h : (Fin.castLE hm i).val < 4 := i.isLt
    rw [Tm, dif_pos h]
    try rfl
  · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hx]
    have h : ¬ (σ0 x).val < 4 := by
      intro h
      apply hx
      refine ⟨⟨(σ0 x).val, h⟩, ?_⟩
      apply σ0.injective
      rw [hσ0]
      exact Fin.ext rfl
    rw [Tm, dif_neg h]

lemma exists_sigma0 (hm : 4 ≤ m) (e1 : Fin 4 ↪ Fin m) :
    ∃ σ0 : Equiv.Perm (Fin m), ∀ i, σ0 (e1 i) = Fin.castLE hm i := by
  classical
  let ψ : {x // x ∈ Set.range e1} ≃ {x // x ∈ Set.range (Fin.castLEEmb hm)} :=
    e1.toEquivRange.symm.trans (Fin.castLEEmb hm).toEquivRange
  refine ⟨Equiv.extendSubtype ψ, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem ψ (e1 i) (Set.mem_range_self i)]
  have h1 : e1.toEquivRange.symm ⟨e1 i, Set.mem_range_self i⟩ = i := by
    rw [Equiv.symm_apply_eq]
    rfl
  show ((Fin.castLEEmb hm).toEquivRange (e1.toEquivRange.symm ⟨e1 i, Set.mem_range_self i⟩)).val =
    Fin.castLE hm i
  rw [h1]
  rfl

open Classical

/-- The order `σ0` followed by the `k`-th permutation of the four lowest ranks. -/
noncomputable def Od (σ0 : Equiv.Perm (Fin m)) (e1 : Fin 4 ↪ Fin m) (k : Fin 24) :
    Equiv.Perm (Fin m) :=
  σ0 * (L k).viaFintypeEmbedding e1

/-- Number of edges of `E` increasing in the order `σ`. -/
noncomputable def cnt (E : Finset (Fin 4 ↪ Fin m)) (σ : Equiv.Perm (Fin m)) : ℕ :=
  (E.filter fun e => StrictMono fun i => σ (e i)).card

lemma count_cons (e : Fin 4 ↪ Fin m) :
    24 * (univ.filter (fun σ : Equiv.Perm (Fin m) => StrictMono (fun i => σ (e i)))).card
      = m ! := by
  have key : ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin 4)),
      Tuple.sort (fun i => σ (e i)) = τ ↔ StrictMono (fun i => σ (e (τ i))) := by
    intro σ τ
    have hinj : Function.Injective (fun i => σ (e i)) := σ.injective.comp e.injective
    rw [eq_comm, Tuple.eq_sort_iff]
    constructor
    · rintro ⟨hm, -⟩
      exact hm.strictMono_of_injective (hinj.comp τ.injective)
    · intro hs
      refine ⟨hs.monotone, fun a b hab hfab => ?_⟩
      exact absurd (τ.injective (hinj hfab)) (ne_of_lt hab)
  have hC : ∀ τ : Equiv.Perm (Fin 4),
      (univ.filter (fun σ : Equiv.Perm (Fin m) => StrictMono (fun i => σ (e (τ i))))).card =
      (univ.filter (fun σ : Equiv.Perm (Fin m) => StrictMono (fun i => σ (e i)))).card := by
    intro τ
    obtain ⟨ρ, hρe⟩ : ∃ ρ : Equiv.Perm (Fin m), ∀ i, ρ (e (τ i)) = e i :=
      ⟨τ⁻¹.viaFintypeEmbedding e, fun i => by
        rw [Equiv.Perm.viaFintypeEmbedding_apply_image]; simp⟩
    refine Finset.card_nbij' (fun σ => σ * ρ⁻¹) (fun σ => σ * ρ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have h : (fun k => (σ * ρ⁻¹) (e k)) = fun k => σ (e (τ k)) := by
        funext k
        rw [Equiv.Perm.mul_apply, ← hρe k]
        exact congrArg σ (ρ.symm_apply_apply _)
      rw [h]
      exact hσ
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have h : (fun k => (σ * ρ) (e (τ k))) = fun k => σ (e k) := by
        funext k
        rw [Equiv.Perm.mul_apply, hρe k]
      rw [h]
      exact hσ
    · intro σ _
      simp
    · intro σ _
      simp
  have hsum : (univ : Finset (Equiv.Perm (Fin m))).card =
      ∑ _τ : Equiv.Perm (Fin 4),
        (univ.filter (fun σ : Equiv.Perm (Fin m) => StrictMono (fun i => σ (e i)))).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin m) => Tuple.sort (fun i => σ (e i))) (t := univ)
      (by intro x _; exact Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← hC τ]
    exact congrArg Finset.card (Finset.filter_congr fun σ _ => key σ τ)
  have h1 : (univ : Finset (Equiv.Perm (Fin m))).card = m ! := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have h2 : (univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [h1, Finset.sum_const, h2, smul_eq_mul] at hsum
  omega

lemma dvd_filter_and (p : Fin 24 → Prop) (q : Prop) [DecidablePred p]
    [DecidablePred (fun k => p k ∧ q)]
    (h : 4 ∣ (univ.filter p).card) : 4 ∣ (univ.filter (fun k => p k ∧ q)).card := by
  by_cases hq : q
  · have hf : univ.filter (fun k => p k ∧ q) = univ.filter p :=
      Finset.filter_congr (fun k _ => and_iff_left hq)
    rw [hf]
    exact h
  · have hf : univ.filter (fun k => p k ∧ q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ hk
      exact hq hk.2
    rw [hf, Finset.card_empty]
    exact dvd_zero 4

theorem lower (m : ℕ) (E : Finset (Fin 4 ↪ Fin m)) (hO : IsOriented E) (hP : PropertyO E) :
    25 ≤ E.card := by
  by_contra hlt
  push_neg at hlt
  have hN1 : ∀ σ, 1 ≤ cnt E σ := by
    intro σ
    obtain ⟨e, he, hs⟩ := hP σ
    unfold cnt
    exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hs⟩⟩
  have hdc : ∑ σ : Equiv.Perm (Fin m), cnt E σ = ∑ e ∈ E,
      (univ.filter (fun σ : Equiv.Perm (Fin m) => StrictMono (fun i => σ (e i)))).card := by
    simp only [cnt, Finset.card_filter]
    exact Finset.sum_comm
  have h24 : 24 * ∑ σ : Equiv.Perm (Fin m), cnt E σ = E.card * m ! := by
    rw [hdc, Finset.mul_sum, Finset.sum_congr rfl (fun e _ => count_cons e), Finset.sum_const,
      smul_eq_mul]
  have hfact : (∑ _σ : Equiv.Perm (Fin m), (1 : ℕ)) = m ! := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  have hge : m ! ≤ ∑ σ : Equiv.Perm (Fin m), cnt E σ := by
    rw [← hfact]
    exact Finset.sum_le_sum fun σ _ => hN1 σ
  have hpos : 0 < m ! := Nat.factorial_pos m
  have hE24 : E.card = 24 := by
    have hle : 24 * m ! ≤ E.card * m ! := by
      rw [← h24]
      exact Nat.mul_le_mul_left 24 hge
    have h' := Nat.le_of_mul_le_mul_right hle hpos
    omega
  have hsumeq : ∑ σ : Equiv.Perm (Fin m), cnt E σ = m ! := by
    have h' : 24 * ∑ σ : Equiv.Perm (Fin m), cnt E σ = 24 * m ! := by rw [h24, hE24]
    omega
  have hone : ∀ σ, cnt E σ = 1 := by
    have heq : ∑ _σ : Equiv.Perm (Fin m), (1 : ℕ) = ∑ σ : Equiv.Perm (Fin m), cnt E σ := by
      rw [hsumeq, hfact]
    intro σ
    exact ((Finset.sum_eq_sum_iff_of_le (fun σ _ => hN1 σ)).1 heq σ (Finset.mem_univ _)).symm
  obtain ⟨e1, he1, -⟩ := hP 1
  have hm : 4 ≤ m := by simpa using Fintype.card_le_of_embedding e1
  obtain ⟨σ0, hσ0⟩ := exists_sigma0 hm e1
  have hOd : ∀ k x, Od σ0 e1 k x = Tm hm (Lf k) (σ0 x) := fun k x =>
    O_apply hm e1 σ0 hσ0 (L k) x
  have hsum24 : ∑ k : Fin 24, cnt E (Od σ0 e1 k) = 24 := by
    simp [hone]
  have hdc2 : ∑ k : Fin 24, cnt E (Od σ0 e1 k) = ∑ e ∈ E,
      (univ.filter (fun k : Fin 24 => StrictMono (fun i => Od σ0 e1 k (e i)))).card := by
    simp only [cnt, Finset.card_filter]
    exact Finset.sum_comm
  -- the edge `e₁` is increasing in exactly one of the 24 orders
  have hc1 : (univ.filter (fun k : Fin 24 => StrictMono (fun i => Od σ0 e1 k (e1 i)))).card = 1 := by
    have hiff1 : ∀ k : Fin 24, StrictMono (fun i => Od σ0 e1 k (e1 i)) ↔
        ∀ i j : Fin 4, i < j → Rb (Lf k) (some i) (some j) = true := by
      intro k
      have hfun : (fun i => Od σ0 e1 k (e1 i)) = fun i => Fin.castLE hm (Lf k i) := by
        funext i
        rw [hOd, hσ0]
        have h : (Fin.castLE hm i).val < 4 := i.isLt
        rw [Tm, dif_pos h]
        try rfl
      rw [hfun]
      constructor
      · intro hs i j hij
        have h' : Fin.castLE hm (Lf k i) < Fin.castLE hm (Lf k j) := hs hij
        rw [Fin.castLE_lt_castLE_iff] at h'
        simp [Rb, h']
      · intro h i j hij
        have h' := h i j hij
        simp only [Rb, decide_eq_true_eq] at h'
        exact (Fin.castLE_lt_castLE_iff hm).2 h'
    rw [Finset.filter_congr (fun k _ => hiff1 k)]
    exact pattern_id
  -- every other edge is increasing in a multiple of 4 of them
  have hdiv : ∀ e ∈ E, e ≠ e1 →
      4 ∣ (univ.filter (fun k : Fin 24 => StrictMono (fun i => Od σ0 e1 k (e i)))).card := by
    intro e he hne
    have hnone : ∃ i, codeV (σ0 (e i)) = none := by
      by_contra hcon
      push_neg at hcon
      have hlt4 : ∀ i, (σ0 (e i)).val < 4 := by
        intro i
        by_contra h
        exact hcon i (by rw [codeV, dif_neg h])
      apply hne
      apply hO e he e1 he1
      have hg : ∀ i, e1 ⟨(σ0 (e i)).val, hlt4 i⟩ = e i := by
        intro i
        apply σ0.injective
        rw [hσ0]
        exact Fin.ext rfl
      have ginj : Function.Injective (fun i => (⟨(σ0 (e i)).val, hlt4 i⟩ : Fin 4)) := by
        intro a b hab
        simp only [Fin.mk.injEq] at hab
        exact e.injective (σ0.injective (Fin.ext hab))
      have gsurj := Finite.injective_iff_surjective.mp ginj
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, hg i⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := gsurj i
        refine ⟨j, ?_⟩
        rw [← hg j]
        exact congrArg e1 hj
    have hiff : ∀ k : Fin 24, StrictMono (fun i => Od σ0 e1 k (e i)) ↔
        ((∀ i j : Fin 4, i < j → Rb (Lf k) (codeV (σ0 (e i))) (codeV (σ0 (e j))) = true) ∧
         (∀ i j : Fin 4, i < j → codeV (σ0 (e i)) = none → codeV (σ0 (e j)) = none →
            σ0 (e i) < σ0 (e j))) := by
      intro k
      have hfun : (fun i => Od σ0 e1 k (e i)) = fun i => Tm hm (Lf k) (σ0 (e i)) := by
        funext i
        exact hOd k (e i)
      rw [hfun]
      exact sm_T_iff hm (Lf k) (fun i => σ0 (e i))
    rw [Finset.filter_congr (fun k _ => hiff k)]
    exact dvd_filter_and _ _ (pattern (fun i => codeV (σ0 (e i))) hnone)
  have htot : ∑ e ∈ E,
      (univ.filter (fun k : Fin 24 => StrictMono (fun i => Od σ0 e1 k (e i)))).card = 24 := by
    rw [← hdc2]
    exact hsum24
  have hsplit := Finset.add_sum_erase E
    (fun e => (univ.filter (fun k : Fin 24 => StrictMono (fun i => Od σ0 e1 k (e i)))).card) he1
  try simp only at hsplit
  have h4 : 4 ∣ ∑ e ∈ E.erase e1,
      (univ.filter (fun k : Fin 24 => StrictMono (fun i => Od σ0 e1 k (e i)))).card :=
    Finset.dvd_sum (fun e he => hdiv e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he))
  omega

end Lower

theorem solve : 25 ≤ f4 ∧ f4 ≤ 60 := by
  constructor
  · unfold f4
    apply le_csInf
    · exact ⟨60, 27, E60, E60_oriented, propO, E60_card⟩
    · rintro n ⟨m, E, hO, hP, rfl⟩
      exact lower m E hO hP
  · unfold f4
    apply Nat.sInf_le
    exact ⟨27, E60, E60_oriented, propO, E60_card⟩

end OMA.quad_cover_proof

theorem OMA.solution :
    type_of% @OMA.S_how_many_ordered_quadruples_are_needed_to_cover_every_rankin_p_0034.main :=
  OMA.quad_cover_proof.solve
