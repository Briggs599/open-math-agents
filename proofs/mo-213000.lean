import OMAStatements.S_mo_213000
import Mathlib

namespace OMA.SUpq

open Matrix OMA.S_mo_213000 Topology

/-! ### Counting components -/

theorem card_cc {X : Type*} [TopologicalSpace X] {n : ℕ} (κ : X → Fin n) (hc : Continuous κ)
    (hs : Function.Surjective κ) (hp : ∀ r, IsPreconnected (κ ⁻¹' {r})) :
    Nat.card (ConnectedComponents X) = n := by
  have hb : Function.Bijective hc.connectedComponentsLift := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      rw [Continuous.connectedComponentsLift_apply_coe,
        Continuous.connectedComponentsLift_apply_coe] at hab
      rw [ConnectedComponents.coe_eq_coe']
      exact (hp (κ y)).subset_connectedComponent (x := y) rfl hab
    · intro r
      obtain ⟨x, hx⟩ := hs r
      exact ⟨x, by rw [Continuous.connectedComponentsLift_apply_coe, hx]⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_fin]

/-! ### Complex lines avoiding finitely many points -/

theorem line_joined {X : Type*} [TopologicalSpace X] {S : Set X} (γ : ℂ → X) (hγ : Continuous γ)
    {F : Set ℂ} (hF : F.Finite) (h0 : (0 : ℂ) ∉ F) (h1 : (1 : ℂ) ∉ F) (h : ∀ z ∉ F, γ z ∈ S) :
    JoinedIn S (γ 0) (γ 1) := by
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  obtain ⟨p, hp⟩ := (hF.countable.isPathConnected_compl_of_one_lt_rank hr).joinedIn 0 h0 1 h1
  exact ⟨p.map hγ, fun t => h _ (hp t)⟩

theorem det_finite {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) (z₀ : ℂ)
    (h : (A + z₀ • B).det ≠ 0) : {z : ℂ | (A + z • B).det = 0}.Finite := by
  let P : Polynomial ℂ := (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C).det
  have e : ∀ z, P.eval z = (A + z • B).det := by
    intro z
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
    exact mul_comm _ _
  have hP : P ≠ 0 := by
    intro h0
    apply h
    rw [← e, h0, Polynomial.eval_zero]
  refine (Polynomial.finite_setOfPred_isRoot hP).subset fun z hz => ?_
  show P.eval z = 0
  rw [e]
  exact hz

/-! ### Indefinite forms -/

section
variable {ι : Type*} [Fintype ι]

/-- the form with signs `s` -/
noncomputable def Q (s : ι → ℝ) (w : ι → ℂ) : ℝ := ∑ i, s i * ‖w i‖ ^ 2

theorem Q_neg (s : ι → ℝ) (w : ι → ℂ) : Q (fun i => -s i) w = -Q s w := by
  unfold Q
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => neg_mul _ _

theorem Q_zero (s : ι → ℝ) : Q s 0 = 0 := by
  unfold Q
  exact Finset.sum_eq_zero fun i _ => by simp

theorem Q_smul (s : ι → ℝ) (c : ℂ) (w : ι → ℂ) : Q s (c • w) = ‖c‖ ^ 2 * Q s w := by
  unfold Q
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  ring

theorem Q_cont (s : ι → ℝ) : Continuous (Q s) := by
  unfold Q
  fun_prop

variable {n : Type*} [Fintype n]

/-- there are `r` independent directions in which the pulled back form is positive -/
def Ps (s : ι → ℝ) (B : Matrix ι n ℂ) (r : ℕ) : Prop :=
  ∃ C : Matrix n (Fin r) ℂ, ∀ a : Fin r → ℂ, a ≠ 0 → 0 < Q s (B *ᵥ (C *ᵥ a))

theorem Ps_disj {s : ι → ℝ} {B : Matrix ι n ℂ} {r t : ℕ} {C : Matrix n (Fin r) ℂ}
    {D : Matrix n (Fin t) ℂ} (hC : ∀ a : Fin r → ℂ, a ≠ 0 → 0 < Q s (B *ᵥ (C *ᵥ a)))
    (hD : ∀ a : Fin t → ℂ, a ≠ 0 → 0 < Q (fun i => -s i) (B *ᵥ (D *ᵥ a)))
    {a : Fin r → ℂ} {b : Fin t → ℂ} (h : C *ᵥ a + D *ᵥ b = 0) : a = 0 ∧ b = 0 := by
  have h1 : C *ᵥ a = (-1 : ℂ) • (D *ᵥ b) := by
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_left h
  have h2 : Q s (B *ᵥ (C *ᵥ a)) = Q s (B *ᵥ (D *ᵥ b)) := by
    rw [h1, Matrix.mulVec_smul, Q_smul]
    simp
  have hb : b = 0 := by
    by_contra hb
    have h3 := hD b hb
    rw [Q_neg, ← h2] at h3
    by_cases ha : a = 0
    · rw [ha, Matrix.mulVec_zero, Matrix.mulVec_zero, Q_zero, neg_zero] at h3
      exact lt_irrefl _ h3
    · linarith [hC a ha]
  refine ⟨?_, hb⟩
  by_contra ha
  have h3 := hC a ha
  rw [h2, hb, Matrix.mulVec_zero, Matrix.mulVec_zero, Q_zero] at h3
  exact lt_irrefl _ h3

theorem pair_inj {s : ι → ℝ} {B : Matrix ι n ℂ} {r t : ℕ} {C : Matrix n (Fin r) ℂ}
    {D : Matrix n (Fin t) ℂ} (hC : ∀ a : Fin r → ℂ, a ≠ 0 → 0 < Q s (B *ᵥ (C *ᵥ a)))
    (hD : ∀ a : Fin t → ℂ, a ≠ 0 → 0 < Q (fun i => -s i) (B *ᵥ (D *ᵥ a))) :
    Function.Injective (C.mulVecLin.coprod D.mulVecLin) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, b⟩ hab
  obtain ⟨h1, h2⟩ := Ps_disj hC hD (a := a) (b := b) hab
  rw [h1, h2]
  rfl

theorem Ps_le {s : ι → ℝ} {B : Matrix ι n ℂ} {r t : ℕ} (h : Ps s B r)
    (h' : Ps (fun i => -s i) B t) : r + t ≤ Fintype.card n := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  have h := LinearMap.finrank_le_finrank_of_injective (pair_inj hC hD)
  simpa using h

theorem Ps_open (s : ι → ℝ) (r : ℕ) : IsOpen {B : Matrix ι n ℂ | Ps s B r} := by
  rw [isOpen_iff_mem_nhds]
  rintro B ⟨C, hC⟩
  have hcont : Continuous (fun z : Matrix ι n ℂ × (Fin r → ℂ) => Q s (z.1 *ᵥ (C *ᵥ z.2))) :=
    (Q_cont s).comp (continuous_fst.matrix_mulVec (continuous_const.matrix_mulVec continuous_snd))
  have h := (isCompact_sphere (0 : Fin r → ℂ) 1).eventually_forall_of_forall_eventually
    (x₀ := B) (P := fun B a => 0 < Q s (B *ᵥ (C *ᵥ a))) (fun a ha => by
      refine (hcont.isOpen_preimage _ isOpen_Ioi).mem_nhds (x := (B, a)) (hC a ?_)
      rintro rfl
      simp at ha)
  filter_upwards [h] with B' h'
  refine ⟨C, fun a ha => ?_⟩
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  have h1 := h' ((‖a‖ : ℂ)⁻¹ • a) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)])
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Q_smul] at h1
  exact pos_of_mul_pos_right h1 (sq_nonneg _)

theorem Ps_mul [DecidableEq n] {s : ι → ℝ} {B : Matrix ι n ℂ} {r : ℕ} {u v : Matrix n n ℂ}
    (h : u * v = 1) (hB : Ps s B r) : Ps s (B * u) r := by
  obtain ⟨C, hC⟩ := hB
  refine ⟨v * C, fun a ha => ?_⟩
  have e : (B * u) *ᵥ ((v * C) *ᵥ a) = B *ᵥ (C *ᵥ a) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc B u v, h,
      Matrix.mul_one]
  rw [e]
  exact hC a ha

/-- signature `(r, t)` -/
def Sg (s : ι → ℝ) (r t : ℕ) : Set (Matrix ι n ℂ) := {B | Ps s B r ∧ Ps (fun i => -s i) B t}

theorem Sg_open (s : ι → ℝ) (r t : ℕ) : IsOpen (Sg s r t : Set (Matrix ι n ℂ)) :=
  (Ps_open s r).inter (Ps_open _ t)

theorem Sg_uniq {s : ι → ℝ} {B : Matrix ι n ℂ} {r t r' t' : ℕ} (h : B ∈ Sg s r t)
    (h' : B ∈ Sg s r' t') (h1 : r + t = Fintype.card n) (h2 : r' + t' = Fintype.card n) :
    r = r' := by
  have a := Ps_le h.1 h'.2
  have b := Ps_le h'.1 h.2
  omega

theorem Sg_mul [DecidableEq n] {s : ι → ℝ} {B : Matrix ι n ℂ} {r t : ℕ} {u v : Matrix n n ℂ}
    (h : u * v = 1) (hB : B ∈ Sg s r t) : B * u ∈ (Sg s r t : Set (Matrix ι n ℂ)) :=
  ⟨Ps_mul h hB.1, Ps_mul h hB.2⟩

end

/-! ### The matrices of a given signature are path connected -/

section
variable {ι : Type*} [Fintype ι] {r t : ℕ} {s : ι → ℝ}

/-- standard position: positive on the first block of columns, negative on the second -/
def Std (s : ι → ℝ) (D : Matrix ι (Fin r ⊕ Fin t) ℂ) : Prop :=
  (∀ a : Fin r → ℂ, a ≠ 0 → 0 < Q s (D *ᵥ Sum.elim a 0)) ∧
  ∀ b : Fin t → ℂ, b ≠ 0 → 0 < Q (fun i => -s i) (D *ᵥ Sum.elim 0 b)

theorem Std.sg {D : Matrix ι (Fin r ⊕ Fin t) ℂ} (h : Std s D) : D ∈ Sg s r t := by
  refine ⟨⟨fromRows 1 0, fun a ha => ?_⟩, ⟨fromRows 0 1, fun a ha => ?_⟩⟩
  · rw [fromRows_mulVec, one_mulVec, zero_mulVec]
    exact h.1 a ha
  · rw [fromRows_mulVec, one_mulVec, zero_mulVec]
    exact h.2 a ha

theorem left_inv {κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι] {D : Matrix ι κ ℂ}
    (h : ∀ v, D *ᵥ v = 0 → v = 0) : ∃ L : Matrix κ ι ℂ, L * D = 1 := by
  obtain ⟨g, hg⟩ := D.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have e : LinearMap.toMatrix' D.mulVecLin = D := LinearMap.toMatrix'_toLin' D
  rw [← LinearMap.toMatrix'_id, ← hg, LinearMap.toMatrix'_comp, e]

theorem inj_of_det {κ : Type*} [Fintype κ] [DecidableEq κ] {D : Matrix ι κ ℂ} {L : Matrix κ ι ℂ}
    (h : (L * D).det ≠ 0) (v : κ → ℂ) (hv : D *ᵥ v = 0) : v = 0 := by
  by_contra h0
  refine h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, h0, ?_⟩)
  rw [← mulVec_mulVec, hv, mulVec_zero]

/-- every matrix of signature `(r,t)` can be moved to standard position -/
theorem to_std {B : Matrix ι (Fin r ⊕ Fin t) ℂ} (hB : B ∈ Sg s r t) :
    ∃ D, Std s D ∧ JoinedIn (Sg s r t) B D := by
  obtain ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩ := id hB
  set u : Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) ℂ := fromCols C C' with hu
  have hdet : u.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [hu, ← Sum.elim_comp_inl_inr v, fromCols_mulVec_sumElim] at hv'
    obtain ⟨h1, h2⟩ := Ps_disj hC hC' hv'
    apply hv
    rw [← Sum.elim_comp_inl_inr v, h1, h2]
    exact Sum.elim_zero_zero
  refine ⟨B * u, ⟨fun a ha => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [← mulVec_mulVec, hu, fromCols_mulVec_sumElim, mulVec_zero, add_zero]
    exact hC a ha
  · rw [← mulVec_mulVec, hu, fromCols_mulVec_sumElim, mulVec_zero, zero_add]
    exact hC' b hb
  · have h1 : (1 + (0 : ℂ) • (u - 1)).det ≠ 0 := by simp
    have h := line_joined (S := Sg s r t) (fun z : ℂ => B * (1 + z • (u - 1)))
      (by fun_prop) (det_finite 1 (u - 1) 0 h1) (fun h => h1 h)
      (fun h => hdet (by
        have h : (1 + (1 : ℂ) • (u - 1)).det = 0 := h
        rwa [one_smul, add_sub_cancel] at h))
      (fun z hz => Sg_mul (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hz)) hB)
    simpa using h

/-- entry `(i, l)` is allowed to survive -/
def Ok (s : ι → ℝ) (i : ι) : Fin r ⊕ Fin t → Prop
  | .inl _ => s i = 1
  | .inr _ => s i = -1

open Classical in
noncomputable def shr (s : ι → ℝ) (D : Matrix ι (Fin r ⊕ Fin t) ℂ) (x : ℝ) :
    Matrix ι (Fin r ⊕ Fin t) ℂ := Matrix.of fun i l => if Ok s i l then D i l else (x : ℂ) * D i l

theorem shr_inl (hs : ∀ i, s i = 1 ∨ s i = -1) (D : Matrix ι (Fin r ⊕ Fin t) ℂ) (x : ℝ)
    (a : Fin r → ℂ) (i : ι) : (shr s D x *ᵥ Sum.elim a 0) i =
      if s i = 1 then (D *ᵥ Sum.elim a 0) i else (x : ℂ) * (D *ᵥ Sum.elim a 0) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero, shr, Matrix.of_apply, Ok]
  by_cases h : s i = 1
  · simp [h]
  · simp only [h, ↓reduceIte, Finset.mul_sum, mul_assoc]

theorem shr_inr (hs : ∀ i, s i = 1 ∨ s i = -1) (D : Matrix ι (Fin r ⊕ Fin t) ℂ) (x : ℝ)
    (a : Fin t → ℂ) (i : ι) : (shr s D x *ᵥ Sum.elim 0 a) i =
      if s i = -1 then (D *ᵥ Sum.elim 0 a) i else (x : ℂ) * (D *ᵥ Sum.elim 0 a) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, zero_add, shr, Matrix.of_apply, Ok]
  by_cases h : s i = -1
  · simp [h]
  · simp only [h, ↓reduceIte, Finset.mul_sum, mul_assoc]

theorem shr_std (hs : ∀ i, s i = 1 ∨ s i = -1) {D : Matrix ι (Fin r ⊕ Fin t) ℂ} (hD : Std s D)
    {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Std s (shr s D x) := by
  have hx : x ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have key : ∀ (y : ℂ), ‖(x : ℂ) * y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    intro y
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (sq_nonneg _) hx
  refine ⟨fun a ha => (hD.1 a ha).trans_le ?_, fun a ha => (hD.2 a ha).trans_le ?_⟩
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [shr_inl hs]
    rcases hs i with h | h
    · rw [if_pos h]
    · rw [if_neg (by rw [h]; norm_num), h]
      linarith [key ((D *ᵥ Sum.elim a 0) i)]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [shr_inr hs]
    show -s i * _ ≤ -s i * _
    rcases hs i with h | h
    · rw [if_neg (by rw [h]; norm_num), h]
      linarith [key ((D *ᵥ Sum.elim 0 a) i)]
    · rw [if_pos h]

/-- block support and injectivity -/
def Blk (s : ι → ℝ) (D : Matrix ι (Fin r ⊕ Fin t) ℂ) : Prop :=
  (∀ i l, ¬ Ok s i l → D i l = 0) ∧ ∀ v, D *ᵥ v = 0 → v = 0

theorem blk_inl {D : Matrix ι (Fin r ⊕ Fin t) ℂ} (h : ∀ i l, ¬ Ok s i l → D i l = 0)
    (a : Fin r → ℂ) {i : ι} (hi : s i ≠ 1) : (D *ᵥ Sum.elim a 0) i = 0 := by
  show ∑ l, D i l * (Sum.elim a 0 : Fin r ⊕ Fin t → ℂ) l = 0
  refine Finset.sum_eq_zero fun l _ => ?_
  cases l with
  | inl l => rw [h i (.inl l) hi, zero_mul]
  | inr l => exact mul_zero _

theorem blk_inr {D : Matrix ι (Fin r ⊕ Fin t) ℂ} (h : ∀ i l, ¬ Ok s i l → D i l = 0)
    (a : Fin t → ℂ) {i : ι} (hi : s i ≠ -1) : (D *ᵥ Sum.elim 0 a) i = 0 := by
  show ∑ l, D i l * (Sum.elim 0 a : Fin r ⊕ Fin t → ℂ) l = 0
  refine Finset.sum_eq_zero fun l _ => ?_
  cases l with
  | inl l => exact mul_zero _
  | inr l => rw [h i (.inr l) hi, zero_mul]

theorem Blk.std (hs : ∀ i, s i = 1 ∨ s i = -1) {D : Matrix ι (Fin r ⊕ Fin t) ℂ} (h : Blk s D) :
    Std s D := by
  have key : ∀ (e : ι → ℝ) (w : ι → ℂ), (∀ i, e i ≠ 1 → w i = 0) → w ≠ 0 → 0 < Q e w := by
    intro e w h1 h2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h2
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : e j = 1
      · rw [hj, one_mul]; positivity
      · rw [h1 j hj, norm_zero]; simp
    · have h3 : e i = 1 := by
        by_contra h3
        exact hi (h1 i h3)
      have : 0 < ‖w i‖ := norm_pos_iff.2 hi
      rw [h3, one_mul]; positivity
  constructor
  · intro a ha
    refine key s _ (fun i hi => blk_inl h.1 a hi) fun h0 => ha ?_
    have := h.2 _ h0
    funext j
    exact congrFun this (.inl j)
  · intro a ha
    refine key _ _ (fun i hi => blk_inr h.1 a fun h2 => hi (by rw [h2, neg_neg])) fun h0 => ha ?_
    have := h.2 _ h0
    funext j
    exact congrFun this (.inr j)

theorem shr_blk (hs : ∀ i, s i = 1 ∨ s i = -1) {D : Matrix ι (Fin r ⊕ Fin t) ℂ} (hD : Std s D) :
    Blk s (shr s D 0) := by
  have h1 : ∀ i l, ¬ Ok s i l → shr s D 0 i l = 0 := by
    intro i l h
    simp [shr, h]
  refine ⟨h1, fun v hv => ?_⟩
  have h2 := shr_std hs hD le_rfl zero_le_one
  have e : v = Sum.elim (v ∘ Sum.inl) (0 : Fin t → ℂ) + Sum.elim (0 : Fin r → ℂ) (v ∘ Sum.inr) := by
    funext l
    cases l <;> simp
  have h3 : ∀ i, (shr s D 0 *ᵥ Sum.elim (v ∘ Sum.inl) 0) i +
      (shr s D 0 *ᵥ Sum.elim 0 (v ∘ Sum.inr)) i = 0 := by
    intro i
    rw [e, mulVec_add] at hv
    exact congrFun hv i
  have h4 : shr s D 0 *ᵥ Sum.elim (v ∘ Sum.inl) 0 = 0 ∧
      shr s D 0 *ᵥ Sum.elim 0 (v ∘ Sum.inr) = 0 := by
    constructor <;> funext i <;> rcases hs i with h | h
    · have := h3 i
      rw [blk_inr h1 _ (by rw [h]; norm_num), add_zero] at this
      exact this
    · exact blk_inl h1 _ (by rw [h]; norm_num)
    · exact blk_inr h1 _ (by rw [h]; norm_num)
    · have := h3 i
      rw [blk_inl h1 _ (by rw [h]; norm_num), zero_add] at this
      exact this
  have h5 : v ∘ Sum.inl = 0 := by
    by_contra h
    have := h2.1 _ h
    rw [h4.1, Q_zero] at this
    exact lt_irrefl _ this
  have h6 : v ∘ Sum.inr = 0 := by
    by_contra h
    have := h2.2 _ h
    rw [h4.2, Q_zero] at this
    exact lt_irrefl _ this
  rw [e, h5, h6]
  simp

theorem shr_one (D : Matrix ι (Fin r ⊕ Fin t) ℂ) : shr s D 1 = D := by
  ext i l
  simp [shr]

theorem to_blk (hs : ∀ i, s i = 1 ∨ s i = -1) {D : Matrix ι (Fin r ⊕ Fin t) ℂ} (hD : Std s D) :
    ∃ E, Blk s E ∧ JoinedIn (Sg s r t) D E := by
  refine ⟨_, shr_blk hs hD, ?_⟩
  have hc : Continuous (shr s D) := by
    refine continuous_matrix fun i l => ?_
    simp only [shr, Matrix.of_apply]
    split_ifs
    · exact continuous_const
    · exact Complex.continuous_ofReal.mul continuous_const
  have h : JoinedIn (Sg s r t) (shr s D 0) (shr s D 1) := by
    refine ⟨⟨⟨fun x : unitInterval => shr s D x, hc.comp continuous_subtype_val⟩, by simp, by simp⟩,
      fun x => (shr_std hs hD x.2.1 x.2.2).sg⟩
  rw [shr_one] at h
  exact h.symm

theorem blk_joined [DecidableEq ι] (hs : ∀ i, s i = 1 ∨ s i = -1)
    {D E : Matrix ι (Fin r ⊕ Fin t) ℂ} (hD : Blk s D) (hE : Blk s E) : JoinedIn (Sg s r t) D E := by
  obtain ⟨K, hK⟩ := left_inv hD.2
  obtain ⟨L, hL⟩ := left_inv hE.2
  have h0 : (K * D + (0 : ℂ) • (K * (E - D))).det ≠ 0 := by simp [hK]
  have h := line_joined (S := Sg s r t) (fun z : ℂ => D + z • (E - D)) (by fun_prop)
    (F := {z | (K * D + z • (K * (E - D))).det = 0} ∩ {z | (L * D + z • (L * (E - D))).det = 0})
    ((det_finite _ _ 0 h0).inter_of_left _) (fun h => h0 h.1) (fun h => by
      have h := h.2
      rw [Set.mem_setOf_eq, one_smul, ← Matrix.mul_add, add_sub_cancel, hL, det_one] at h
      exact one_ne_zero h) (fun z hz => ?_)
  · simpa using h
  · have hsup : ∀ i l, ¬ Ok s i l → (D + z • (E - D)) i l = 0 := by
      intro i l h
      simp [hD.1 i l h, hE.1 i l h]
    refine (Blk.std hs ⟨hsup, ?_⟩).sg
    by_cases h1 : (K * D + z • (K * (E - D))).det = 0
    · have h2 : (L * D + z • (L * (E - D))).det ≠ 0 := fun h2 => hz ⟨h1, h2⟩
      refine inj_of_det (L := L) ?_
      rwa [Matrix.mul_add, Matrix.mul_smul]
    · refine inj_of_det (L := K) ?_
      rwa [Matrix.mul_add, Matrix.mul_smul]

theorem sg_joined_sum [DecidableEq ι] (hs : ∀ i, s i = 1 ∨ s i = -1)
    {B B' : Matrix ι (Fin r ⊕ Fin t) ℂ} (h : B ∈ Sg s r t) (h' : B' ∈ Sg s r t) :
    JoinedIn (Sg s r t) B B' := by
  obtain ⟨D, hD, j1⟩ := to_std h
  obtain ⟨E, hE, j2⟩ := to_blk hs hD
  obtain ⟨D', hD', j1'⟩ := to_std h'
  obtain ⟨E', hE', j2'⟩ := to_blk hs hD'
  exact (j1.trans j2).trans ((blk_joined hs hE hE').trans (j1'.trans j2').symm)

theorem sg_reindex {n n' : Type*} [Fintype n] [Fintype n'] (e : n' ≃ n) {B : Matrix ι n ℂ}
    (h : B ∈ Sg s r t) : B.submatrix id e ∈ (Sg s r t : Set (Matrix ι n' ℂ)) := by
  have key : ∀ (s : ι → ℝ) (r : ℕ), Ps s B r → Ps s (B.submatrix id e) r := by
    rintro s r ⟨C, hC⟩
    refine ⟨C.submatrix e id, fun a ha => ?_⟩
    have : B.submatrix id e *ᵥ (C.submatrix e id *ᵥ a) = B *ᵥ (C *ᵥ a) := by
      rw [submatrix_mulVec_equiv]
      have h2 : (C.submatrix e id *ᵥ a) ∘ e.symm = C *ᵥ a := by
        funext j
        show C.submatrix e id (e.symm j) ⬝ᵥ a = C j ⬝ᵥ a
        congr 1
        funext l
        simp
      rw [h2]
      rfl
    rw [this]
    exact hC a ha
  exact ⟨key _ _ h.1, key _ _ h.2⟩

theorem sg_joined [DecidableEq ι] (hs : ∀ i, s i = 1 ∨ s i = -1) {n : Type*} [Fintype n]
    (hn : r + t = Fintype.card n) {B B' : Matrix ι n ℂ} (h : B ∈ Sg s r t) (h' : B' ∈ Sg s r t) :
    JoinedIn (Sg s r t) B B' := by
  have e : Fin r ⊕ Fin t ≃ n := Fintype.equivOfCardEq (by simpa using hn)
  obtain ⟨p, hp⟩ := sg_joined_sum hs (sg_reindex e h) (sg_reindex e h')
  have hc : Continuous (fun D : Matrix ι (Fin r ⊕ Fin t) ℂ => D.submatrix id e.symm) :=
    continuous_id.matrix_submatrix id e.symm
  have := (JoinedIn.map (F := Sg s r t) ⟨p, hp⟩ hc).mono (V := Sg s r t) (by
    rintro _ ⟨D, hD, rfl⟩
    exact sg_reindex e.symm hD)
  simpa using this

end

/-! ### Diagonalisation -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℝ}

/-- the diagonal matrix of the signs -/
def Dg {ι : Type*} [DecidableEq ι] (s : ι → ℝ) : Matrix ι ι ℂ := diagonal fun i => (s i : ℂ)

theorem Dg_h (s : ι → ℝ) : (Dg s).IsHermitian := by
  unfold Dg Matrix.IsHermitian
  rw [diagonal_conjTranspose]
  congr 1
  funext i
  exact Complex.conj_ofReal _

theorem polar (x y : ι → ℂ) : (star (x - y) ⬝ᵥ (Dg s *ᵥ (x + y))).re = Q s x - Q s y := by
  simp only [Dg, mulVec_diagonal, dotProduct, Complex.re_sum, Q, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, Pi.sub_apply, Pi.add_apply, Complex.star_def, Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem Q_re (x : ι → ℂ) : Q s x = (star x ⬝ᵥ (Dg s *ᵥ x)).re := by
  have h := polar (s := s) x 0
  rw [sub_zero, add_zero, Q_zero, sub_zero] at h
  exact h.symm

theorem adj {κ : Type*} [Fintype κ] (B : Matrix ι κ ℂ) (w v : κ → ℂ) :
    star (B *ᵥ w) ⬝ᵥ (Dg s *ᵥ (B *ᵥ v)) = star w ⬝ᵥ ((Bᴴ * Dg s * B) *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

variable {n : Type*} [Fintype n]

theorem form_diag {P : Type*} [Fintype P] [DecidableEq P] {B : Matrix ι n ℂ} {C : Matrix n P ℂ}
    {l : P → ℝ} (h : (B * C)ᴴ * Dg s * (B * C) = Dg l) (a : P → ℂ) :
    Q s (B *ᵥ (C *ᵥ a)) = Q l a := by
  rw [mulVec_mulVec, Q_re, adj, h, ← Q_re]

theorem posQ {P : Type*} [Fintype P] {l : P → ℝ} (h : ∀ i, 0 < l i) (a : P → ℂ) (ha : a ≠ 0) :
    0 < Q l a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have h1 : 0 < ‖a i‖ := norm_pos_iff.2 hi
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (h i) (pow_pos h1 2)⟩

theorem Ps_of {P : Type*} [Fintype P] {B : Matrix ι n ℂ} (C : Matrix n P ℂ)
    (h : ∀ a : P → ℂ, a ≠ 0 → 0 < Q s (B *ᵥ (C *ᵥ a))) : Ps s B (Fintype.card P) := by
  refine ⟨C.submatrix id (Fintype.equivFin P).symm, fun a ha => ?_⟩
  have e : C.submatrix id (Fintype.equivFin P).symm *ᵥ a = C *ᵥ (a ∘ (Fintype.equivFin P)) := by
    rw [submatrix_mulVec_equiv]
    rfl
  rw [e]
  refine h _ fun h0 => ha (funext fun i => ?_)
  have h1 := congrFun h0 ((Fintype.equivFin P).symm i)
  simpa using h1

theorem spec [DecidableEq n] (B : Matrix ι n ℂ) (h : (Bᴴ * Dg s * B).det ≠ 0) :
    ∃ p q, p + q = Fintype.card n ∧ B ∈ Sg s p q ∧
      ∃ c : ℝ, 0 < c ∧ (Bᴴ * Dg s * B).det = (((-1) ^ q * c : ℝ) : ℂ) := by
  classical
  have hS : (Bᴴ * Dg s * B).IsHermitian := isHermitian_conjTranspose_mul_mul B (Dg_h s)
  have hd := hS.det_eq_prod_eigenvalues
  obtain ⟨l, hle⟩ : ∃ l : n → ℝ, hS.eigenvalues = l := ⟨_, rfl⟩
  have hU0 := hS.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hU0
  obtain ⟨U, hUe⟩ : ∃ U : Matrix n n ℂ, (hS.eigenvectorUnitary : Matrix n n ℂ) = U := ⟨_, rfl⟩
  have hU : Uᴴ * (Bᴴ * Dg s * B) * U = Dg l := by
    rw [← hUe, ← hle]
    exact hU0
  rw [hle] at hd
  have hl : ∀ i, l i ≠ 0 := by
    intro i h0
    apply h
    rw [hd]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; exact Complex.ofReal_zero)
  have key : ∀ (p : n → Prop) [DecidablePred p] (a : {i // p i} → ℂ),
      Q s (B *ᵥ (U.submatrix id Subtype.val *ᵥ a)) = Q (fun i : {i // p i} => l i.1) a := by
    intro p _ a
    let v : {i // p i} → n := Subtype.val
    show Q s (B *ᵥ (U.submatrix id v *ᵥ a)) = _
    refine form_diag ?_ a
    have h1 : (B * U.submatrix id v)ᴴ * Dg s * (B * U.submatrix id v) =
        (U.submatrix id v)ᴴ * (Bᴴ * Dg s * B) * U.submatrix id v := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [h1]
    ext i j
    have h2 : ((U.submatrix id v)ᴴ * (Bᴴ * Dg s * B) * U.submatrix id v) i j =
        (Uᴴ * (Bᴴ * Dg s * B) * U) i.1 j.1 := rfl
    rw [h2, hU]
    simp only [Dg, diagonal_apply, Subtype.ext_iff]
  refine ⟨Fintype.card {i // 0 < l i}, Fintype.card {i // ¬ 0 < l i}, ?_,
    ⟨Ps_of (U.submatrix id Subtype.val) fun a ha => ?_,
      Ps_of (U.submatrix id Subtype.val) fun a ha => ?_⟩, ∏ i, |l i|,
    Finset.prod_pos fun i _ => abs_pos.2 (hl i), ?_⟩
  · have h1 := Fintype.card_subtype_compl (fun i => 0 < l i)
    have h2 := Fintype.card_subtype_le (fun i => 0 < l i)
    omega
  · rw [key (fun i => 0 < l i)]
    exact posQ (fun i => i.2) a ha
  · rw [Q_neg, key (fun i => ¬ 0 < l i), ← Q_neg]
    exact posQ (fun i => neg_pos.2 (lt_of_le_of_ne (not_lt.1 i.2) (hl _))) a ha
  · have h5 : ∀ i, l i = (if 0 < l i then 1 else -1) * |l i| := by
      intro i
      split_ifs with h
      · rw [abs_of_pos h, one_mul]
      · rw [abs_of_nonpos (not_lt.1 h)]
        ring
    have h6 : ∏ i, l i = (-1) ^ Fintype.card {i // ¬ 0 < l i} * ∏ i, |l i| := by
      calc ∏ i, l i = ∏ i, (if 0 < l i then (1 : ℝ) else -1) * |l i| :=
            Finset.prod_congr rfl fun i _ => h5 i
        _ = _ := by
            rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, one_mul,
              Finset.prod_const, Fintype.card_subtype]
    rw [← h6, hd]
    exact (map_prod Complex.ofRealHom _ _).symm

theorem nd [DecidableEq n] {B : Matrix ι n ℂ} {r t : ℕ} (h : B ∈ Sg s r t)
    (hn : r + t = Fintype.card n) : (Bᴴ * Dg s * B).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨⟨C, hC⟩, ⟨D, hD⟩⟩ := h
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using hn)).1
    (pair_inj hC hD)
  obtain ⟨⟨a, b⟩, hab⟩ := hs v
  have hab : C *ᵥ a + D *ᵥ b = v := hab
  have h1 := polar (s := s) (B *ᵥ (C *ᵥ a)) (B *ᵥ (D *ᵥ b))
  rw [← mulVec_sub, ← mulVec_add, hab, adj, hv', dotProduct_zero, Complex.zero_re] at h1
  have ha : a = 0 := by
    by_contra ha
    have h3 := hC a ha
    by_cases hb : b = 0
    · rw [hb, mulVec_zero, mulVec_zero, Q_zero] at h1
      linarith
    · have h4 := hD b hb
      rw [Q_neg] at h4
      linarith
  have hb : b = 0 := by
    by_contra hb
    have h4 := hD b hb
    rw [ha, mulVec_zero, mulVec_zero, Q_zero] at h1
    rw [Q_neg] at h4
    linarith
  exact hv (by rw [← hab, ha, hb, mulVec_zero, mulVec_zero, add_zero])

theorem sg_inj [DecidableEq n] {B : Matrix ι n ℂ} {r t : ℕ} (h : B ∈ Sg s r t)
    (hn : r + t = Fintype.card n) (v : n → ℂ) (hv : B *ᵥ v = 0) : v = 0 :=
  inj_of_det (L := Bᴴ * Dg s) (nd h hn) v hv

theorem sg_pos [DecidableEq n] {B : Matrix ι n ℂ} {r t : ℕ} (h : B ∈ Sg s (2 * r) (2 * t))
    (hn : 2 * r + 2 * t = Fintype.card n) :
    ∃ c : ℝ, 0 < c ∧ (Bᴴ * Dg s * B).det = (c : ℂ) := by
  obtain ⟨p, q, h1, h2, c, hc, h3⟩ := spec B (nd h hn)
  have h4 := Sg_uniq h h2 hn h1
  have h5 : q = 2 * t := by omega
  refine ⟨c, hc, ?_⟩
  rw [h3, h5, pow_mul]
  norm_num

theorem sg_ex [DecidableEq n] {m : ℕ} {B : Matrix ι n ℂ} (h : (Bᴴ * Dg s * B).det = 1)
    (hn : 2 * m = Fintype.card n) : ∃ r ≤ m, B ∈ Sg s (2 * r) (2 * (m - r)) := by
  obtain ⟨p, q, h1, h2, c, hc, h3⟩ := spec B (by rw [h]; exact one_ne_zero)
  rw [h] at h3
  have h4 : (-1 : ℝ) ^ q * c = 1 := by exact_mod_cast h3.symm
  have h5 : Even q := by
    by_contra h5
    rw [Nat.not_even_iff_odd] at h5
    rw [h5.neg_one_pow] at h4
    linarith
  obtain ⟨k, hk⟩ := h5
  have e1 : p = 2 * (m - k) := by omega
  have e2 : q = 2 * (m - (m - k)) := by omega
  refine ⟨m - k, by omega, ?_⟩
  rw [← e1, ← e2]
  exact h2

end

/-! ### Invertible matrices whose last columns have a given signature -/

section
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {s : α ⊕ β → ℝ}
  {r t : ℕ}

theorem compl {B : Matrix (α ⊕ β) β ℂ} (h : ∀ v, B *ᵥ v = 0 → v = 0) :
    ∃ A : Matrix (α ⊕ β) α ℂ, (fromCols A B).det ≠ 0 := by
  obtain ⟨L, hL⟩ := left_inv h
  have hr : Module.finrank ℂ (LinearMap.ker L.mulVecLin) = Fintype.card α := by
    have h1 := L.mulVecLin.finrank_range_add_finrank_ker
    have h2 : LinearMap.range L.mulVecLin = ⊤ := LinearMap.range_eq_top.2 fun v =>
      ⟨B *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, hL, one_mulVec]⟩
    rw [h2, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum] at h1
    omega
  let E : (α → ℂ) ≃ₗ[ℂ] LinearMap.ker L.mulVecLin :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hr, Module.finrank_fintype_fun_eq_card])
  let K : Matrix (α ⊕ β) α ℂ :=
    LinearMap.toMatrix' ((LinearMap.ker L.mulVecLin).subtype ∘ₗ E.toLinearMap)
  have hK : ∀ a, K *ᵥ a = (E a).1 := fun a => LinearMap.toMatrix'_mulVec _ _
  refine ⟨K, fun h0 => ?_⟩
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [← Sum.elim_comp_inl_inr v, fromCols_mulVec_sumElim, hK] at hv'
  have h1 : L *ᵥ (E (v ∘ Sum.inl)).1 = 0 := (E (v ∘ Sum.inl)).2
  have h2 : v ∘ Sum.inr = 0 := by
    have h3 := congrArg (fun w => L *ᵥ w) hv'
    simp only [mulVec_add, h1, mulVec_mulVec, hL, one_mulVec, mulVec_zero, zero_add] at h3
    exact h3
  rw [h2, mulVec_zero, add_zero] at hv'
  have h3 : v ∘ Sum.inl = 0 := E.map_eq_zero_iff.1 (Subtype.ext hv')
  apply hv
  rw [← Sum.elim_comp_inl_inr v, h2, h3]
  exact Sum.elim_zero_zero

/-- invertible matrices whose last columns have signature `(r, t)` -/
def Ug (s : α ⊕ β → ℝ) (r t : ℕ) : Set (Matrix (α ⊕ β) (α ⊕ β) ℂ) :=
  {g | g.det ≠ 0 ∧ g.toCols₂ ∈ (Sg s r t : Set (Matrix (α ⊕ β) β ℂ))}

theorem cont_cols (A : Matrix (α ⊕ β) α ℂ) :
    Continuous fun B : Matrix (α ⊕ β) β ℂ => fromCols A B := by
  refine continuous_matrix fun i j => ?_
  cases j with
  | inl j => exact continuous_const
  | inr j => exact continuous_id.matrix_elem i j

theorem fib {A A' : Matrix (α ⊕ β) α ℂ} {B : Matrix (α ⊕ β) β ℂ} (hB : B ∈ Sg s r t)
    (h : (fromCols A B).det ≠ 0) (h' : (fromCols A' B).det ≠ 0) :
    JoinedIn (Ug s r t) (fromCols A B) (fromCols A' B) := by
  have h0 : (fromCols A B + (0 : ℂ) • (fromCols A' B - fromCols A B)).det ≠ 0 := by
    rwa [zero_smul, add_zero]
  have h1 : (fromCols A B + (1 : ℂ) • (fromCols A' B - fromCols A B)).det ≠ 0 := by
    rwa [one_smul, add_sub_cancel]
  have j := line_joined (S := Ug s r t)
    (fun z : ℂ => fromCols A B + z • (fromCols A' B - fromCols A B)) (by fun_prop)
    (det_finite _ _ 0 h0) (fun h => h0 h) (fun h => h1 h) (fun z hz => ⟨hz, by
      have e : (fromCols A B + z • (fromCols A' B - fromCols A B)).toCols₂ = B := by
        ext i j
        simp [toCols₂]
      rw [e]
      exact hB⟩)
  simpa using j

theorem loc (hn : r + t = Fintype.card β) {B : Matrix (α ⊕ β) β ℂ} (hB : B ∈ Sg s r t) :
    ∀ᶠ B' in 𝓝 B, ∀ A A', (fromCols A B).det ≠ 0 → (fromCols A' B').det ≠ 0 →
      JoinedIn (Ug s r t) (fromCols A B) (fromCols A' B') := by
  obtain ⟨A₀, hA₀⟩ := compl (sg_inj hB hn)
  let W : Set (Matrix (α ⊕ β) β ℂ) := Sg s r t ∩ {B' | (fromCols A₀ B').det ≠ 0}
  have hW : IsOpen W :=
    (Sg_open s r t).inter (isOpen_ne_fun (cont_cols A₀).matrix_det continuous_const)
  have hc : Continuous fun z : Matrix (α ⊕ β) β ℂ × ℝ => B + (z.2 : ℂ) • (z.1 - B) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).smul
      (continuous_fst.sub continuous_const))
  have h := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (x₀ := B) (P := fun B' x => B + (x : ℂ) • (B' - B) ∈ W) (fun x _ =>
      (hc.isOpen_preimage _ hW).mem_nhds (x := (B, x)) (by
        show B + (x : ℂ) • (B - B) ∈ W
        rw [sub_self, smul_zero, add_zero]
        exact ⟨hB, hA₀⟩))
  filter_upwards [h] with B' h' A A' hA hA'
  have hc' : Continuous fun x : unitInterval => B + ((x : ℝ) : ℂ) • (B' - B) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).smul
      continuous_const)
  have j : JoinedIn W B B' := ⟨⟨⟨_, hc'⟩, by simp, by simp⟩, fun x => h' x x.2⟩
  have j' : JoinedIn (Ug s r t) (fromCols A₀ B) (fromCols A₀ B') :=
    (j.map (cont_cols A₀)).mono (by
      rintro _ ⟨D, hD, rfl⟩
      exact ⟨hD.2, hD.1⟩)
  have hB' : B' ∈ W := by simpa using h' 1 ⟨zero_le_one, le_rfl⟩
  exact (fib hB hA hA₀).trans (j'.trans (fib hB'.1 hB'.2 hA'))

theorem ug_joined (hs : ∀ i, s i = 1 ∨ s i = -1) (hn : r + t = Fintype.card β)
    {g g' : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hg : g ∈ Ug s r t) (hg' : g' ∈ Ug s r t) :
    JoinedIn (Ug s r t) g g' := by
  have hp : IsPreconnected (Sg s r t : Set (Matrix (α ⊕ β) β ℂ)) := by
    have h : IsPathConnected (Sg s r t : Set (Matrix (α ⊕ β) β ℂ)) :=
      ⟨_, hg.2, fun _ h => sg_joined hs hn hg.2 h⟩
    exact h.isConnected.isPreconnected
  have h := hp.induction₂ (fun B B' => ∀ A A', (fromCols A B).det ≠ 0 →
      (fromCols A' B').det ≠ 0 → JoinedIn (Ug s r t) (fromCols A B) (fromCols A' B'))
    (fun B hB => (loc hn hB).filter_mono nhdsWithin_le_nhds)
    (fun B₁ B₂ B₃ _ h2 _ j1 j2 A A' hA hA' => by
      obtain ⟨A₀, hA₀⟩ := compl (sg_inj h2 hn)
      exact (j1 A A₀ hA hA₀).trans (j2 A₀ A' hA₀ hA'))
    (fun B₁ B₂ _ _ j A A' hA hA' => (j A' A hA' hA).symm) hg.2 hg'.2 g.toCols₁ g'.toCols₁
  rw [fromCols_toCols, fromCols_toCols] at h
  exact h hg.1 hg'.1

theorem ug_pre (hs : ∀ i, s i = 1 ∨ s i = -1) (hn : r + t = Fintype.card β) :
    IsPreconnected (Ug s r t) := by
  rcases (Ug s r t).eq_empty_or_nonempty with h | ⟨g, hg⟩
  · rw [h]
    exact isPreconnected_empty
  · have h : IsPathConnected (Ug s r t) := ⟨g, hg, fun _ h => ug_joined hs hn hg h⟩
    exact h.isConnected.isPreconnected

end

/-! ### Normalising a matrix -/

theorem root {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 0 < N) :
    (c ^ (-(1 / (2 * (N : ℝ))))) ^ (2 * N) = c⁻¹ := by
  have h : (N : ℝ) ≠ 0 := by positivity
  have e : -(1 / (2 * (N : ℝ))) * ((2 * N : ℕ) : ℝ) = -1 := by
    push_cast
    field_simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, e, Real.rpow_neg_one]

section
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem cols_mul (g : Matrix (α ⊕ β) (α ⊕ β) ℂ) (A : Matrix α α ℂ) (C : Matrix β α ℂ)
    (D : Matrix β β ℂ) : (g * fromBlocks A 0 C D).toCols₂ = g.toCols₂ * D := by
  ext i j
  simp [toCols₂, Matrix.mul_apply, Fintype.sum_sum_type]

variable (s : α ⊕ β → ℝ)

/-- the Gram matrix -/
def Gm (g : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Matrix (α ⊕ β) (α ⊕ β) ℂ := gᴴ * Dg s * g

theorem Gm_mul (g h : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Gm s (g * h) = hᴴ * (Gm s g * h) := by
  simp only [Gm, conjTranspose_mul, Matrix.mul_assoc]

/-- the lower right block of the Gram matrix -/
def Sc (g : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Matrix β β ℂ := (Gm s g).toBlocks₂₂

theorem Sc_eq (g : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Sc s g = g.toCols₂ᴴ * Dg s * g.toCols₂ := rfl

/-- the elimination matrix -/
noncomputable def Tm (g : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  fromBlocks 1 0 (-(((Sc s g).det⁻¹ • (Sc s g).adjugate) * (Gm s g).toBlocks₂₁)) 1

noncomputable def dd (g : Matrix (α ⊕ β) (α ⊕ β) ℂ) : ℝ :=
  (Sc s g).det.re ^ (-(1 / (2 * (Fintype.card β : ℝ))))

/-- the scaling matrix -/
noncomputable def Dm (a₀ : α) (g : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  fromBlocks (diagonal (Function.update 1 a₀ (g.det * (dd s g : ℂ) ^ Fintype.card β)⁻¹)) 0 0
    ((dd s g : ℂ) • 1)

noncomputable def Rm (a₀ : α) (g : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  g * Tm s g * Dm s a₀ g

variable {s} {a₀ : α} {g : Matrix (α ⊕ β) (α ⊕ β) ℂ} {c : ℝ}

theorem dd_pos (hc : 0 < c) (h : (Sc s g).det = (c : ℂ)) : 0 < dd s g := by
  unfold dd
  rw [h, Complex.ofReal_re]
  exact Real.rpow_pos_of_pos hc _

theorem Rm_det (hg : g.det ≠ 0) (hc : 0 < c) (h : (Sc s g).det = (c : ℂ)) :
    (Rm s a₀ g).det = 1 := by
  have h1 : (dd s g : ℂ) ≠ 0 := by exact_mod_cast (dd_pos hc h).ne'
  have h2 : (diagonal (Function.update (1 : α → ℂ) a₀
      (g.det * (dd s g : ℂ) ^ Fintype.card β)⁻¹)).det =
      (g.det * (dd s g : ℂ) ^ Fintype.card β)⁻¹ := by
    rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ a₀)]
    simp
  have h3 : g.det * (dd s g : ℂ) ^ Fintype.card β ≠ 0 := mul_ne_zero hg (pow_ne_zero _ h1)
  rw [Rm, Tm, Dm, det_mul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, h2, det_smul,
    det_one, det_one, mul_one, mul_one, mul_one, mul_comm _ ((dd s g : ℂ) ^ Fintype.card β),
    ← mul_assoc, mul_inv_cancel₀ h3]

theorem tri (P₁ : Matrix α α ℂ) (P₂ : Matrix α β ℂ) (S : Matrix β β ℂ) (T : Matrix β α ℂ)
    (D : Matrix α α ℂ) (E : Matrix β β ℂ) :
    ∃ P Q', (fromBlocks 1 0 T 1 * fromBlocks D 0 0 E)ᴴ *
      (fromBlocks P₁ P₂ 0 S * fromBlocks D 0 0 E) = fromBlocks P Q' 0 (Eᴴ * (S * E)) := by
  refine ⟨Dᴴ * (P₁ * D), Dᴴ * (P₂ * E) + Dᴴ * Tᴴ * (S * E), ?_⟩
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

theorem Rm_Gm (hN : 0 < Fintype.card β) (hc : 0 < c) (h : (Sc s g).det = (c : ℂ)) :
    ∃ P Q' V, Gm s (Rm s a₀ g) = fromBlocks P Q' 0 V ∧ V.det = 1 := by
  have h0 : (Sc s g).det ≠ 0 := by
    rw [h]
    exact_mod_cast hc.ne'
  have h1 : Gm s g = fromBlocks (Gm s g).toBlocks₁₁ (Gm s g).toBlocks₁₂ (Gm s g).toBlocks₂₁
    (Sc s g) := (fromBlocks_toBlocks _).symm
  have h2 : Sc s g * ((Sc s g).det⁻¹ • (Sc s g).adjugate) = 1 := by
    rw [Matrix.mul_smul, mul_adjugate, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have h3 : Gm s g * Tm s g = fromBlocks ((Gm s g).toBlocks₁₁ + (Gm s g).toBlocks₁₂ *
      -(((Sc s g).det⁻¹ • (Sc s g).adjugate) * (Gm s g).toBlocks₂₁)) (Gm s g).toBlocks₁₂ 0
      (Sc s g) := by
    conv_lhs => rw [h1, Tm]
    rw [fromBlocks_multiply, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc (Sc s g), h2]
    simp
  obtain ⟨P, Q', hb⟩ := tri ((Gm s g).toBlocks₁₁ + (Gm s g).toBlocks₁₂ *
      -(((Sc s g).det⁻¹ • (Sc s g).adjugate) * (Gm s g).toBlocks₂₁)) (Gm s g).toBlocks₁₂ (Sc s g)
      (-(((Sc s g).det⁻¹ • (Sc s g).adjugate) * (Gm s g).toBlocks₂₁))
      (diagonal (Function.update 1 a₀ (g.det * (dd s g : ℂ) ^ Fintype.card β)⁻¹))
      ((dd s g : ℂ) • 1)
  refine ⟨P, Q', _, Eq.trans ?_ hb, ?_⟩
  · have e : Rm s a₀ g = g * (Tm s g * Dm s a₀ g) := Matrix.mul_assoc _ _ _
    rw [← h3, e, Gm_mul, ← Matrix.mul_assoc (Gm s g)]
    rfl
  · rw [det_mul, det_mul, det_conjTranspose, det_smul, det_one, mul_one, h, star_pow,
      Complex.star_def, Complex.conj_ofReal]
    have h4 := root hc hN
    have h5 : dd s g ^ (2 * Fintype.card β) = c⁻¹ := by
      rw [← h4, dd, h, Complex.ofReal_re]
    have h6 : dd s g ^ Fintype.card β * (c * dd s g ^ Fintype.card β) = 1 := by
      have : dd s g ^ Fintype.card β * (c * dd s g ^ Fintype.card β) =
        c * dd s g ^ (2 * Fintype.card β) := by ring
      rw [this, h5, mul_inv_cancel₀ hc.ne']
    exact_mod_cast h6

theorem Rm_cols : (Rm s a₀ g).toCols₂ = g.toCols₂ * ((dd s g : ℂ) • (1 : Matrix β β ℂ)) := by
  rw [Rm, Dm, cols_mul, Tm, cols_mul, Matrix.mul_one]

theorem Rm_id (h1 : (Gm s g).toBlocks₂₁ = 0) (h2 : (Sc s g).det = 1) (h3 : g.det = 1) :
    Rm s a₀ g = g := by
  have h4 : dd s g = 1 := by
    rw [dd, h2, Complex.one_re, Real.one_rpow]
  rw [Rm, Tm, Dm, h1, h3, h4, Matrix.mul_zero, neg_zero, fromBlocks_one, Matrix.mul_one,
    Complex.ofReal_one, one_pow, mul_one, inv_one, one_smul]
  have h5 : Function.update (1 : α → ℂ) a₀ 1 = 1 := Function.update_eq_self a₀ (1 : α → ℂ)
  rw [h5]
  have h6 : diagonal (1 : α → ℂ) = 1 := diagonal_one
  rw [h6, fromBlocks_one, Matrix.mul_one]

theorem Rm_cont {S : Set (Matrix (α ⊕ β) (α ⊕ β) ℂ)}
    (hS : ∀ g ∈ S, g.det ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ (Sc s g).det = (c : ℂ)) (a₀ : α) :
    Continuous fun g : S => Rm s a₀ g.1 := by
  have c0 : Continuous fun g : S => g.1 := continuous_subtype_val
  have c1 : Continuous fun g : S => Gm s g.1 :=
    (c0.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul c0
  have c2 : Continuous fun g : S => Sc s g.1 :=
    continuous_matrix fun i j => c1.matrix_elem (Sum.inr i) (Sum.inr j)
  have c3 : Continuous fun g : S => (Gm s g.1).toBlocks₂₁ :=
    continuous_matrix fun i j => c1.matrix_elem (Sum.inr i) (Sum.inl j)
  have n1 : ∀ g : S, (Sc s g.1).det ≠ 0 := by
    intro g
    obtain ⟨-, c, hc, h⟩ := hS g.1 g.2
    rw [h]
    exact_mod_cast hc.ne'
  have c4 : Continuous fun g : S => Tm s g.1 :=
    continuous_const.matrix_fromBlocks continuous_const
      (((c2.matrix_det.inv₀ n1).smul c2.matrix_adjugate).matrix_mul c3).neg continuous_const
  have c5 : Continuous fun g : S => dd s g.1 :=
    (Complex.continuous_re.comp c2.matrix_det).rpow_const fun g => Or.inl (by
      obtain ⟨-, c, hc, h⟩ := hS g.1 g.2
      show (Sc s g.1).det.re ≠ 0
      rw [h, Complex.ofReal_re]
      exact hc.ne')
  have c6 : Continuous fun g : S => (dd s g.1 : ℂ) := Complex.continuous_ofReal.comp c5
  have c7 : Continuous fun g : S => (g.1.det * (dd s g.1 : ℂ) ^ Fintype.card β)⁻¹ :=
    (c0.matrix_det.mul (c6.pow _)).inv₀ fun g => by
      obtain ⟨h0, c, hc, h⟩ := hS g.1 g.2
      have h1 : (dd s g.1 : ℂ) ≠ 0 := by exact_mod_cast (dd_pos hc h).ne'
      exact mul_ne_zero h0 (pow_ne_zero _ h1)
  have c8 : Continuous fun g : S => Dm s a₀ g.1 :=
    (Continuous.matrix_diagonal (continuous_const.update a₀ c7)).matrix_fromBlocks
      continuous_const continuous_const (c6.smul continuous_const)
  exact (c0.matrix_mul c4).matrix_mul c8

end

/-! ### The homogeneous space -/

section
variable {m : ℕ}

/-- the signs of `J` -/
def sg (m : ℕ) : Idx m → ℝ := Sum.elim (Sum.elim (fun _ => 1) (fun _ => -1)) (fun _ => -1)

theorem sg_sign (i : Idx m) : sg m i = 1 ∨ sg m i = -1 := by
  rcases i with (i | i) | i
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

theorem J_eq (m : ℕ) : S_mo_213000.J m = Dg (sg m) := by
  unfold S_mo_213000.J Dg
  congr 1
  funext i
  rcases i with (i | i) | i <;> simp [sg]

theorem mem_HC {x : GC m} : x ∈ HC m ↔ ∃ (a : Matrix (Fin (2 * m) ⊕ Fin (2 * m)) _ ℂ)
    (b : Matrix (Fin (2 * m)) _ ℂ), a.det = 1 ∧ b.det = 1 ∧ x.1 = fromBlocks a 0 0 b := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨a.1, b.1, a.2, b.2, rfl⟩
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext h.symm⟩

theorem J_sq (m : ℕ) : S_mo_213000.J m * S_mo_213000.J m = 1 := by
  rw [S_mo_213000.J, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rcases i with (i | i) | i <;> simp

theorem J_det (m : ℕ) : (S_mo_213000.J m).det = 1 := by
  simp [S_mo_213000.J, det_diagonal, Fintype.prod_sum_type]

def jG (m : ℕ) : GC m := ⟨S_mo_213000.J m, J_det m⟩

theorem jG_mem (m : ℕ) : jG m ∈ HC m := by
  refine mem_HC.2 ⟨diagonal (Sum.elim (fun _ => 1) (fun _ => -1)), diagonal fun _ => -1, ?_, ?_, ?_⟩
  · simp [det_diagonal, Fintype.prod_sum_type]
  · simp [det_diagonal]
  · exact (fromBlocks_diagonal _ _).symm

def gH (g : GC m) : GC m := ⟨g.1ᴴ, by rw [det_conjTranspose, g.2, star_one]⟩

theorem sigma_eq (g : GC m) : sigma m g = jG m * (gH g)⁻¹ * jG m := by
  apply Subtype.ext
  show S_mo_213000.J m * (g.1ᴴ)⁻¹ * S_mo_213000.J m = S_mo_213000.J m * ((gH g)⁻¹ : GC m).1 * S_mo_213000.J m
  have h : (g.1ᴴ).det = 1 := (gH g).2
  have h1 : ((gH g)⁻¹ : GC m).1 = (g.1ᴴ).adjugate := rfl
  rw [h1, Matrix.inv_def, h, Ring.inverse_one, one_smul]

theorem real_iff (g : GC m) : g⁻¹ * sigma m g ∈ HC m ↔ gH g * jG m * g ∈ HC m := by
  have hj : jG m * jG m = 1 := Subtype.ext (J_sq m)
  have e : g⁻¹ * sigma m g = (gH g * jG m * g)⁻¹ * jG m := by
    have h : (jG m)⁻¹ = jG m := inv_eq_of_mul_eq_one_left hj
    rw [sigma_eq, _root_.mul_inv_rev, _root_.mul_inv_rev, h]
    simp only [mul_assoc]
  rw [e, (HC m).mul_mem_cancel_right (jG_mem m)]
  exact (HC m).inv_mem_iff

theorem gram (g : GC m) : (gH g * jG m * g).1 = Gm (sg m) g.1 := by
  show g.1ᴴ * S_mo_213000.J m * g.1 = g.1ᴴ * Dg (sg m) * g.1
  rw [J_eq]

theorem crit1 {g : GC m} (h : g⁻¹ * sigma m g ∈ HC m) :
    (Gm (sg m) g.1).toBlocks₂₁ = 0 ∧ (Sc (sg m) g.1).det = 1 := by
  obtain ⟨a, b, -, hb, h⟩ := mem_HC.1 ((real_iff g).1 h)
  rw [gram] at h
  unfold Sc
  rw [h, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  exact ⟨rfl, hb⟩

theorem crit2 {g : GC m} {P Q' V} (h : Gm (sg m) g.1 = fromBlocks P Q' 0 V) (hV : V.det = 1) :
    g⁻¹ * sigma m g ∈ HC m := by
  have h1 : (Gm (sg m) g.1)ᴴ = Gm (sg m) g.1 :=
    isHermitian_conjTranspose_mul_mul g.1 (Dg_h (sg m))
  rw [h, fromBlocks_conjTranspose, fromBlocks_inj] at h1
  have h2 : Q' = 0 := by rw [← h1.2.1, conjTranspose_zero]
  have h3 : (Gm (sg m) g.1).det = 1 := by
    rw [← gram]
    exact (gH g * jG m * g).2
  rw [h2] at h
  rw [h, det_fromBlocks_zero₂₁, hV, mul_one] at h3
  exact (real_iff g).2 (mem_HC.2 ⟨P, V, h3, hV, by rw [gram, h]⟩)

/-- cosets whose last columns have `2r` positive directions -/
def Cl (m r : ℕ) : Set (GC m ⧸ HC m) :=
  (QuotientGroup.mk : GC m → GC m ⧸ HC m) ''
    {g | g.1.toCols₂ ∈ (Sg (sg m) (2 * r) (2 * (m - r)) : Set (Matrix (Idx m) (Fin (2 * m)) ℂ))}

theorem Cl_open (m r : ℕ) : IsOpen (Cl m r) := by
  refine QuotientGroup.isOpenMap_coe _ ((Sg_open _ _ _).preimage ?_)
  have h : Continuous fun g : GC m => g.1 := continuous_subtype_val
  exact continuous_matrix fun i j => h.matrix_elem i (Sum.inr j)

theorem Cl_iff {r : ℕ} {g : GC m} : (g : GC m ⧸ HC m) ∈ Cl m r ↔
    g.1.toCols₂ ∈ (Sg (sg m) (2 * r) (2 * (m - r)) : Set (Matrix (Idx m) (Fin (2 * m)) ℂ)) := by
  refine ⟨?_, fun h => ⟨g, h, rfl⟩⟩
  rintro ⟨g', h', e⟩
  obtain ⟨a, b, -, hb, h⟩ := mem_HC.1 (QuotientGroup.eq.1 e)
  have e1 : g.1 = g'.1 * fromBlocks a 0 0 b := by
    rw [← h]
    exact congrArg Subtype.val (mul_inv_cancel_left g' g).symm
  rw [e1, cols_mul]
  exact Sg_mul (Matrix.mul_nonsing_inv b (by rw [hb]; exact isUnit_one)) h'

theorem card_eq {r : ℕ} (hr : r ≤ m) : 2 * r + 2 * (m - r) = Fintype.card (Fin (2 * m)) := by
  rw [Fintype.card_fin]
  omega

theorem Cl_uniq {r r' : ℕ} (hr : r ≤ m) (hr' : r' ≤ m) {x : GC m ⧸ HC m} (h : x ∈ Cl m r)
    (h' : x ∈ Cl m r') : r = r' := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have := Sg_uniq (Cl_iff.1 h) (Cl_iff.1 h') (card_eq hr) (card_eq hr')
  omega

theorem cover (x : XR m) : ∃ r : Fin (m + 1), x.1 ∈ Cl m r := by
  obtain ⟨_, g, rfl, hg⟩ := x
  obtain ⟨r, hr, h⟩ := sg_ex (B := g.1.toCols₂) (crit1 hg).2 (Fintype.card_fin _).symm
  exact ⟨⟨r, by omega⟩, Cl_iff.2 h⟩

theorem ug_ok {r : ℕ} (hr : r ≤ m) : ∀ g ∈ (Ug (sg m) (2 * r) (2 * (m - r)) :
    Set (Matrix (Idx m) (Idx m) ℂ)), g.det ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ (Sc (sg m) g).det = (c : ℂ) :=
  fun _ hg => ⟨hg.1, sg_pos hg.2 (card_eq hr)⟩

theorem Rg_det (hm : 0 < m) {r : ℕ} (hr : r ≤ m)
    (g : (Ug (sg m) (2 * r) (2 * (m - r)) : Set (Matrix (Idx m) (Idx m) ℂ))) :
    (Rm (sg m) (Sum.inl ⟨0, by omega⟩) g.1).det = 1 := by
  obtain ⟨h, c, hc, h'⟩ := ug_ok hr g.1 g.2
  exact Rm_det h hc h'

/-- the normalisation as a map to the group -/
noncomputable def Rg (hm : 0 < m) {r : ℕ} (hr : r ≤ m)
    (g : (Ug (sg m) (2 * r) (2 * (m - r)) : Set (Matrix (Idx m) (Idx m) ℂ))) : GC m :=
  ⟨Rm (sg m) (Sum.inl ⟨0, by omega⟩) g.1, Rg_det hm hr g⟩

theorem Rg_real (hm : 0 < m) {r : ℕ} (hr : r ≤ m) (g) :
    (Rg hm hr g)⁻¹ * sigma m (Rg hm hr g) ∈ HC m := by
  obtain ⟨h, c, hc, h'⟩ := ug_ok hr g.1 g.2
  obtain ⟨P, Q', V, h1, h2⟩ := Rm_Gm (a₀ := (Sum.inl ⟨0, by omega⟩ : Fin (2 * m) ⊕ Fin (2 * m)))
    (by rw [Fintype.card_fin]; omega) hc h'
  exact crit2 (g := Rg hm hr g) h1 h2

/-- the normalisation as a map to the real points -/
noncomputable def Ph (hm : 0 < m) {r : ℕ} (hr : r ≤ m)
    (g : (Ug (sg m) (2 * r) (2 * (m - r)) : Set (Matrix (Idx m) (Idx m) ℂ))) : XR m :=
  ⟨QuotientGroup.mk (Rg hm hr g), Rg hm hr g, rfl, Rg_real hm hr g⟩

theorem Ph_cont (hm : 0 < m) {r : ℕ} (hr : r ≤ m) : Continuous (Ph hm hr) := by
  have h1 : Continuous (Rg hm hr) := Continuous.subtype_mk (Rm_cont (ug_ok hr) _) _
  have h2 : Continuous (QuotientGroup.mk : GC m → GC m ⧸ HC m) := continuous_quotient_mk'
  exact Continuous.subtype_mk (h2.comp h1) _

theorem Ph_mem (hm : 0 < m) {r : ℕ} (hr : r ≤ m) (g) : (Ph hm hr g).1 ∈ Cl m r := by
  refine Cl_iff.2 ?_
  show (Rm (sg m) (Sum.inl ⟨0, by omega⟩) g.1).toCols₂ ∈ _
  rw [Rm_cols]
  obtain ⟨h, c, hc, h'⟩ := ug_ok hr g.1 g.2
  have h1 : (dd (sg m) g.1 : ℂ) ≠ 0 := by exact_mod_cast (dd_pos hc h').ne'
  refine Sg_mul (v := (dd (sg m) g.1 : ℂ)⁻¹ • 1) ?_ g.2.2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ h1, one_smul]

theorem Ph_surj (hm : 0 < m) {r : ℕ} (hr : r ≤ m) {x : XR m} (hx : x.1 ∈ Cl m r) :
    x ∈ Set.range (Ph hm hr) := by
  obtain ⟨_, g, rfl, hg⟩ := x
  have h := Cl_iff.1 hx
  have h1 : g.1.det ≠ 0 := by
    rw [g.2]
    exact one_ne_zero
  refine ⟨⟨g.1, h1, h⟩, Subtype.ext ?_⟩
  exact congrArg (QuotientGroup.mk : GC m → GC m ⧸ HC m)
    (Subtype.ext (Rm_id (crit1 hg).1 (crit1 hg).2 g.2))

/-- a standard representative -/
theorem ug_ne {r : ℕ} (hr : r ≤ m) : (Ug (sg m) (2 * r) (2 * (m - r)) :
    Set (Matrix (Idx m) (Idx m) ℂ)).Nonempty := by
  let f : Fin (2 * r) ⊕ Fin (2 * (m - r)) → Idx m := Sum.elim
    (fun l => .inl (.inl (Fin.castLE (by omega) l))) (fun l => .inr (Fin.castLE (by omega) l))
  have hf : Function.Injective f := by
    rintro (a | a) (b | b) h
    · have h1 := Fin.castLE_injective _ (Sum.inl_injective (Sum.inl_injective h))
      rw [h1]
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · have h1 := Fin.castLE_injective _ (Sum.inr_injective h)
      rw [h1]
  let D : Matrix (Idx m) (Fin (2 * r) ⊕ Fin (2 * (m - r))) ℂ :=
    Matrix.of fun i l => if i = f l then 1 else 0
  have hD : Blk (sg m) D := by
    constructor
    · intro i l h
      refine if_neg ?_
      rintro rfl
      cases l with
      | inl l => exact h rfl
      | inr l => exact h rfl
    · intro v hv
      funext l
      have h1 : (D *ᵥ v) (f l) = v l := by
        show ∑ l', (if f l = f l' then (1 : ℂ) else 0) * v l' = v l
        rw [Finset.sum_eq_single l]
        · rw [if_pos rfl, one_mul]
        · intro l' _ h
          rw [if_neg fun h' => h (hf h').symm, zero_mul]
        · exact fun h => absurd (Finset.mem_univ l) h
      rw [← h1, hv]
      rfl
  have e : Fin (2 * m) ≃ Fin (2 * r) ⊕ Fin (2 * (m - r)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have h := sg_reindex e (hD.std sg_sign).sg
  obtain ⟨A, hA⟩ := compl (sg_inj h (card_eq hr))
  exact ⟨fromCols A _, hA, h⟩

theorem count (hm : 0 < m) : Nat.card (ConnectedComponents (XR m)) = m + 1 := by
  choose κ hκ using cover (m := m)
  have e : ∀ r, κ ⁻¹' {r} = {x : XR m | x.1 ∈ Cl m r} := by
    intro r
    ext x
    constructor
    · intro h
      have h : κ x = r := h
      rw [← h]
      exact hκ x
    · intro h
      exact Fin.ext (Cl_uniq (Nat.lt_succ_iff.1 (κ x).2) (Nat.lt_succ_iff.1 r.2) (hκ x) h)
  refine card_cc κ (continuous_discrete_rng.2 fun r => ?_) (fun r => ?_) (fun r => ?_)
  · rw [e]
    exact (Cl_open m r).preimage continuous_subtype_val
  · obtain ⟨g, hg⟩ := ug_ne (Nat.lt_succ_iff.1 r.2)
    refine ⟨Ph hm (Nat.lt_succ_iff.1 r.2) ⟨g, hg⟩, ?_⟩
    have h := Ph_mem hm (Nat.lt_succ_iff.1 r.2) ⟨g, hg⟩
    have h1 : Ph hm (Nat.lt_succ_iff.1 r.2) ⟨g, hg⟩ ∈ κ ⁻¹' {r} := by
      rw [e]
      exact h
    exact h1
  · have h : κ ⁻¹' {r} = Set.range (Ph hm (Nat.lt_succ_iff.1 r.2)) := by
      rw [e]
      ext x
      constructor
      · exact fun h => Ph_surj hm _ h
      · rintro ⟨g, rfl⟩
        exact Ph_mem hm _ g
    rw [h]
    have : PreconnectedSpace (Ug (sg m) (2 * r.1) (2 * (m - r.1)) :
        Set (Matrix (Idx m) (Idx m) ℂ)) :=
      Subtype.preconnectedSpace (ug_pre sg_sign (card_eq (Nat.lt_succ_iff.1 r.2)))
    exact isPreconnected_range (Ph_cont hm _)

end

end OMA.SUpq

theorem OMA.solution : type_of% @OMA.S_mo_213000.main := fun _ hm => OMA.SUpq.count hm
