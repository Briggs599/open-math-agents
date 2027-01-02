import OMAStatements.S_arxiv_2602_04034_c2
import Mathlib

/-!
Both directions of the conjecture.

"Only if": let a prime p divide both orders. The functions killed by any d successive differences
form a clonoid for every d. These clonoids are pairwise different: compose a product of d
coordinate functionals A → ℤ/p with an embedding ℤ/p → B.

"If": let the orders be coprime and t = |A| + 1. In arity at least t², split t² variables into t
blocks of t. For every point some block lies in the span of the earlier blocks. There the exchanges
(x_i, x_j) ↦ (x_i + x_j - u, u), averaged over the combinations u of the earlier blocks, act
diagonally on the characters of A^t, and two coordinates of a character agree, as t > |A|. So a
product of operators "identity minus average" vanishes there. Each exchange depends on one variable
less. By induction on the spans, every function is a combination of substitutions through one
variable less. So a clonoid is determined by its functions of one fixed arity.
-/

namespace P260204034

open OMA.S_arxiv_2602_04034_c2

/-! ### Averages over exchanges of two coordinates -/

section Key

variable {A G M : Type} [AddCommGroup A] [AddCommGroup G] [Fintype G] [AddCommGroup M] {t : ℕ}

def sh (i j : Fin t) (a : A) : Fin t → A := Pi.single i a - Pi.single j a

def op (φ : G →+ A) (ij : Fin t × Fin t) (g : (Fin t → A) → M) (z : Fin t → A) : M :=
  Fintype.card G • g z - ∑ u : G, g (z + sh ij.1 ij.2 (φ u))

def ops (φ : G →+ A) : List (Fin t × Fin t) → ((Fin t → A) → M) → ((Fin t → A) → M)
  | [], g => g
  | ij :: L, g => op φ ij (ops φ L g)

theorem ops_sum {W M' : Type} [Fintype W] [AddCommGroup M'] (φ : G →+ A) (β : W → M' →+ M)
    (K : W → (Fin t → A) → M') (L : List (Fin t × Fin t)) :
    ∀ z, ops φ L (fun z => ∑ w, β w (K w z)) z = ∑ w, β w (ops φ L (K w) z) := by
  induction L with
  | nil => intro z; rfl
  | cons ij L ih =>
    intro z
    show Fintype.card G • ops φ L (fun z => ∑ w, β w (K w z)) z
        - ∑ u : G, ops φ L (fun z => ∑ w, β w (K w z)) (z + sh ij.1 ij.2 (φ u))
      = ∑ w, β w (Fintype.card G • ops φ L (K w) z
        - ∑ u : G, ops φ L (K w) (z + sh ij.1 ij.2 (φ u)))
    simp only [ih, map_sub, map_nsmul, map_sum, Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) Finset.smul_sum Finset.sum_comm

theorem ops_hom {M' : Type} [AddCommGroup M'] (φ : G →+ A) (β : M' →+ M)
    (K : (Fin t → A) → M') (L : List (Fin t × Fin t)) (z : Fin t → A) :
    ops φ L (fun z => β (K z)) z = β (ops φ L K z) := by
  have h := ops_sum (W := Fin 1) φ (fun _ => β) (fun _ => K) L z
  simp only [Fin.sum_univ_one] at h
  exact h

theorem ops_char (φ : G →+ A) (ψ : AddChar (Fin t → A) ℂ) (L : List (Fin t × Fin t)) :
    ∃ c : ℂ, (∀ z, ops φ L (fun z => ψ z) z = c * ψ z) ∧
      ((∃ ij ∈ L, ∀ a : A, ψ (sh ij.1 ij.2 a) = 1) → c = 0) := by
  induction L with
  | nil => exact ⟨1, fun z => (one_mul _).symm, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | cons ij L ih =>
    obtain ⟨c, hc, h0⟩ := ih
    refine ⟨c * ((Fintype.card G : ℂ) - ∑ u : G, ψ (sh ij.1 ij.2 (φ u))), ?_, ?_⟩
    · intro z
      show Fintype.card G • ops φ L (fun z => ψ z) z
          - ∑ u : G, ops φ L (fun z => ψ z) (z + sh ij.1 ij.2 (φ u)) = _
      simp only [hc]
      have h1 : ∑ u : G, c * ψ (z + sh ij.1 ij.2 (φ u))
          = c * ψ z * ∑ u : G, ψ (sh ij.1 ij.2 (φ u)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [AddChar.map_add_eq_mul, mul_assoc]
      rw [h1, nsmul_eq_mul]
      ring
    · rintro ⟨ij', hm, h⟩
      rcases List.mem_cons.1 hm with rfl | hm'
      · have h1 : ∑ u : G, ψ (sh ij'.1 ij'.2 (φ u)) = (Fintype.card G : ℂ) := by
          rw [Finset.sum_congr rfl (fun u _ => h (φ u))]
          simp
        rw [h1, sub_self, mul_zero]
      · rw [h0 ⟨ij', hm', h⟩, zero_mul]

theorem char_zero [Finite A] (ht : Nat.card A < t) (φ : G →+ A) (L : List (Fin t × Fin t))
    (hL : ∀ i j, i ≠ j → (i, j) ∈ L) (ψ : AddChar (Fin t → A) ℂ) (z : Fin t → A) :
    ops φ L (fun z => ψ z) z = 0 := by
  classical
  haveI : Fintype A := Fintype.ofFinite A
  obtain ⟨c, hc, h0⟩ := ops_char φ ψ L
  have hcard : Fintype.card (AddChar A ℂ) < Fintype.card (Fin t) := by
    rw [AddChar.card_eq, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact ht
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun l : Fin t => ψ.compAddMonoidHom (AddMonoidHom.single (fun _ : Fin t => A) l)) hcard
  have he' : ∀ a : A, ψ (Pi.single i a) = ψ (Pi.single j a) := fun a =>
    DFunLike.congr_fun he a
  have h1 : c = 0 := h0 ⟨(i, j), hL i j hij, fun a => by
    show ψ (Pi.single i a - Pi.single j a) = 1
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, he' a, ← AddChar.map_add_eq_mul,
      add_neg_cancel, AddChar.map_zero_eq_one]⟩
  rw [hc, h1, zero_mul]

theorem delta_zero [Finite A] (ht : Nat.card A < t) (φ : G →+ A) (L : List (Fin t × Fin t))
    (hL : ∀ i j, i ≠ j → (i, j) ∈ L) [DecidableEq (Fin t → A)] (w z : Fin t → A) :
    ops φ L (fun z => if z = w then (1 : ℤ) else 0) z = 0 := by
  haveI : Fintype (Fin t → A) := Fintype.ofFinite _
  have h1 : ops φ L (fun z => (Int.castAddHom ℂ) (if z = w then (1 : ℤ) else 0)) z = 0 := by
    have h2 : (fun z : Fin t → A => (Int.castAddHom ℂ) (if z = w then (1 : ℤ) else 0))
        = fun z => ∑ ψ : AddChar (Fin t → A) ℂ,
          (AddMonoidHom.mulLeft ((Fintype.card (Fin t → A) : ℂ)⁻¹ * ψ (-w))) (ψ z) := by
      funext z
      have h3 : ∀ ψ : AddChar (Fin t → A) ℂ,
          (AddMonoidHom.mulLeft ((Fintype.card (Fin t → A) : ℂ)⁻¹ * ψ (-w))) (ψ z)
            = (Fintype.card (Fin t → A) : ℂ)⁻¹ * ψ (z - w) := by
        intro ψ
        show ((Fintype.card (Fin t → A) : ℂ)⁻¹ * ψ (-w)) * ψ z = _
        rw [mul_assoc, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
      rw [Finset.sum_congr rfl (fun ψ _ => h3 ψ), ← Finset.mul_sum, AddChar.sum_apply_eq_ite]
      by_cases hz : z = w
      · rw [if_pos hz, if_pos (sub_eq_zero.2 hz),
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
        simp
      · rw [if_neg hz, if_neg (fun h => hz (sub_eq_zero.1 h)), mul_zero]
        simp
    rw [h2]
    refine (ops_sum φ (fun ψ : AddChar (Fin t → A) ℂ =>
      AddMonoidHom.mulLeft ((Fintype.card (Fin t → A) : ℂ)⁻¹ * ψ (-w))) (fun ψ z => ψ z) L z).trans
      (Finset.sum_eq_zero fun ψ _ => ?_)
    exact (congrArg _ (char_zero ht φ L hL ψ z)).trans (map_zero _)
  rw [ops_hom φ (Int.castAddHom ℂ)] at h1
  exact Int.cast_eq_zero.1 h1

theorem key [Finite A] (ht : Nat.card A < t) (φ : G →+ A) (L : List (Fin t × Fin t))
    (hL : ∀ i j, i ≠ j → (i, j) ∈ L) (g : (Fin t → A) → M) (z : Fin t → A) :
    ops φ L g z = 0 := by
  classical
  haveI : Fintype (Fin t → A) := Fintype.ofFinite _
  have h2 : g = fun z => ∑ w : Fin t → A,
      (zmultiplesHom M (g w)) (if z = w then (1 : ℤ) else 0) := by
    funext z
    rw [Finset.sum_eq_single z]
    · rw [if_pos rfl, zmultiplesHom_apply, one_zsmul]
    · intro w _ hw
      rw [if_neg (Ne.symm hw), map_zero]
    · intro h
      exact absurd (Finset.mem_univ z) h
  rw [h2]
  refine (ops_sum φ (fun w => zmultiplesHom M (g w))
    (fun w z => if z = w then (1 : ℤ) else 0) L z).trans (Finset.sum_eq_zero fun w _ => ?_)
  exact (congrArg _ (delta_zero ht φ L hL w z)).trans (map_zero _)

end Key

/-! ### Linear substitutions -/

section Lin

variable {R A : Type} [Ring R] [AddCommGroup A] [Module R A]

def LF {n : ℕ} (h : (Fin n → A) → A) : Prop := ∃ c : Fin n → R, ∀ y, h y = ∑ j, c j • y j

theorem LF.coord {n : ℕ} (q : Fin n) : LF (R := R) (fun y : Fin n → A => y q) := by
  classical
  refine ⟨fun j => if j = q then 1 else 0, fun y => ?_⟩
  rw [Finset.sum_eq_single q]
  · show y q = (if q = q then (1 : R) else 0) • y q
    rw [if_pos rfl, one_smul]
  · intro j _ hj
    show (if j = q then (1 : R) else 0) • y j = 0
    rw [if_neg hj, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ q) h

theorem LF.zero {n : ℕ} : LF (R := R) (fun _ : Fin n → A => (0 : A)) :=
  ⟨fun _ => 0, fun y => by simp⟩

theorem LF.add {n : ℕ} {f g : (Fin n → A) → A} (hf : LF (R := R) f) (hg : LF (R := R) g) :
    LF (R := R) (fun y => f y + g y) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨fun j => c j + d j, fun y => by
    simp only [hc, hd, add_smul, Finset.sum_add_distrib]⟩

theorem LF.smul {n : ℕ} {f : (Fin n → A) → A} (r : R) (hf : LF (R := R) f) :
    LF (R := R) (fun y => r • f y) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨fun j => r * c j, fun y => by simp only [hc, mul_smul, Finset.smul_sum]⟩

theorem LF.sub {n : ℕ} {f g : (Fin n → A) → A} (hf : LF (R := R) f) (hg : LF (R := R) g) :
    LF (R := R) (fun y => f y - g y) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨fun j => c j - d j, fun y => by
    simp only [hc, hd, sub_smul, Finset.sum_sub_distrib]⟩

theorem LF.sum {n : ℕ} {W : Type} (s : Finset W) (f : W → (Fin n → A) → A)
    (hf : ∀ w, LF (R := R) (f w)) : LF (R := R) (fun y => ∑ w ∈ s, f w y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : (fun y : Fin n → A => ∑ w ∈ (∅ : Finset W), f w y) = fun _ => 0 := by
      funext y
      exact Finset.sum_empty
    rw [h]
    exact LF.zero
  | insert a s ha ih =>
    have h : (fun y : Fin n → A => ∑ w ∈ insert a s, f w y)
        = fun y => f a y + ∑ w ∈ s, f w y := by
      funext y
      exact Finset.sum_insert ha
    rw [h]
    exact (hf a).add ih

end Lin

/-! ### Closure properties of clonoids -/

section Clonoid

variable {R S A B : Type} [Ring R] [Ring S] [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module S B] {C : Family A B}

theorem cl_add (hC : IsClonoid R S C) {k : ℕ} {f g : (Fin (k + 1) → A) → B} (hf : f ∈ C k)
    (hg : g ∈ C k) : (fun x => f x + g x) ∈ C k := by
  have h := hC.1 1 k (fun i => if i = 0 then f else g)
    (by
      intro i
      show (if i = 0 then f else g) ∈ C k
      by_cases hi : i = 0
      · rw [if_pos hi]
        exact hf
      · rw [if_neg hi]
        exact hg) (fun _ => 1)
  have h2 : (fun x => ∑ i : Fin (1 + 1), (1 : S) • (if i = 0 then f else g) x)
      = fun x => f x + g x := by
    funext x
    refine (Fin.sum_univ_two (fun i : Fin 2 => (1 : S) • (if i = 0 then f else g) x)).trans ?_
    show (1 : S) • (if (0 : Fin 2) = 0 then f else g) x
      + (1 : S) • (if (1 : Fin 2) = 0 then f else g) x = f x + g x
    rw [if_pos rfl, if_neg (show ¬ ((1 : Fin 2) = 0) by decide), one_smul, one_smul]
  rw [← h2]
  exact h

theorem cl_smul (hC : IsClonoid R S C) {k : ℕ} {f : (Fin (k + 1) → A) → B} (hf : f ∈ C k)
    (s : S) : (fun x => s • f x) ∈ C k := by
  have h := hC.1 0 k (fun _ => f) (fun _ => hf) (fun _ => s)
  have h2 : (fun x => ∑ _i : Fin (0 + 1), s • f x) = fun x => s • f x := by
    funext x
    exact Fin.sum_univ_one (fun _ => s • f x)
  rw [← h2]
  exact h

theorem cl_nsmul (hC : IsClonoid R S C) {k : ℕ} {f : (Fin (k + 1) → A) → B} (hf : f ∈ C k)
    (n : ℕ) : (fun x => n • f x) ∈ C k := by
  have h := cl_smul hC hf (n : S)
  simp only [Nat.cast_smul_eq_nsmul] at h
  exact h

theorem cl_neg (hC : IsClonoid R S C) {k : ℕ} {f : (Fin (k + 1) → A) → B} (hf : f ∈ C k) :
    (fun x => - f x) ∈ C k := by
  have h := cl_smul hC hf (-1 : S)
  simp only [neg_smul, one_smul] at h
  exact h

theorem cl_zero (hC : IsClonoid R S C) {k : ℕ} {f : (Fin (k + 1) → A) → B} (hf : f ∈ C k) :
    (fun _ => (0 : B)) ∈ C k := by
  have h := cl_smul hC hf (0 : S)
  simp only [zero_smul] at h
  exact h

theorem cl_sum (hC : IsClonoid R S C) {k : ℕ} {W : Type} (s : Finset W)
    (f : W → (Fin (k + 1) → A) → B) (h0 : (fun _ => (0 : B)) ∈ C k) (hf : ∀ w, f w ∈ C k) :
    (fun x => ∑ w ∈ s, f w x) ∈ C k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : (fun x => ∑ w ∈ (∅ : Finset W), f w x) = fun _ => 0 := by
      funext x
      exact Finset.sum_empty
    rw [h]
    exact h0
  | insert a s ha ih =>
    have h : (fun x => ∑ w ∈ insert a s, f w x) = fun x => f a x + ∑ w ∈ s, f w x := by
      funext x
      exact Finset.sum_insert ha
    rw [h]
    exact cl_add hC (hf a) ih

theorem cl_sub_sum (hC : IsClonoid R S C) {k : ℕ} {W : Type} [Fintype W] (c : ℕ)
    {f : (Fin (k + 1) → A) → B} {g : W → (Fin (k + 1) → A) → B} (hf : f ∈ C k)
    (hg : ∀ w, g w ∈ C k) : (fun x => c • f x - ∑ w, g w x) ∈ C k := by
  have h := cl_add hC (cl_nsmul hC hf c)
    (cl_neg hC (cl_sum hC Finset.univ g (cl_zero hC hf) hg))
  simp only [← sub_eq_add_neg] at h
  exact h

theorem cl_comp (hC : IsClonoid R S C) {k n : ℕ} {f : (Fin (k + 1) → A) → B} (hf : f ∈ C k)
    (T : (Fin (n + 1) → A) → (Fin (k + 1) → A)) (hT : ∀ i, LF (R := R) (fun y => T y i)) :
    (fun y => f (T y)) ∈ C n := by
  choose r hr using hT
  have h := hC.2 k n f hf r
  have h2 : (fun y => f (T y)) = fun x => f (fun i => ∑ j, r i j • x j) := by
    funext y
    exact congrArg f (funext fun i => hr i y)
  rw [h2]
  exact h

/-- All substitutions with one variable less are in `C`. -/
def J (R : Type) [Ring R] [Module R A] (C : Family A B) {k : ℕ}
    (f : (Fin (k + 1 + 1) → A) → B) : Prop :=
  ∀ T : (Fin (k + 1) → A) → (Fin (k + 1 + 1) → A), (∀ i, LF (R := R) (fun y => T y i)) →
    (fun y => f (T y)) ∈ C k

theorem J_zero (hC : IsClonoid R S C) {k : ℕ} {f : (Fin (k + 1 + 1) → A) → B} (hf : J R C f) :
    (fun _ => (0 : B)) ∈ C (k + 1) := by
  have h1 : (fun _ => (0 : B)) ∈ C k := cl_zero hC (hf (fun _ _ => 0) (fun _ => LF.zero))
  exact cl_comp hC h1 (fun _ _ => 0) (fun _ => LF.zero)

end Clonoid

/-! ### Blocks of coordinates -/

section Blocks

variable {R A Q I M : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup Q] [Fintype Q]
  [DecidableEq I] [AddCommGroup M] {t : ℕ}

/-- The combinations of the coordinates in the blocks before `a`. -/
def phi (ev : Q →+ A →+ A) (pos : Fin t × Fin t → I) (a : Fin t) (x : I → A) :
    (Fin t × Fin t → Q) →+ A where
  toFun U := ∑ p, if p.1 < a then ev (U p) (x (pos p)) else 0
  map_zero' := by
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h : p.1 < a
    · rw [if_pos h]
      exact DFunLike.congr_fun (map_zero ev) (x (pos p))
    · rw [if_neg h]
  map_add' U V := by
    show (∑ p, if p.1 < a then ev ((U + V) p) (x (pos p)) else 0)
      = (∑ p, if p.1 < a then ev (U p) (x (pos p)) else 0)
        + ∑ p, if p.1 < a then ev (V p) (x (pos p)) else 0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1 < a
    · rw [if_pos h, if_pos h, if_pos h]
      exact DFunLike.congr_fun (map_add ev (U p) (V p)) (x (pos p))
    · rw [if_neg h, if_neg h, if_neg h, add_zero]

theorem phi_apply (ev : Q →+ A →+ A) (pos : Fin t × Fin t → I) (a : Fin t) (x : I → A)
    (U : Fin t × Fin t → Q) :
    phi ev pos a x U = ∑ p, if p.1 < a then ev (U p) (x (pos p)) else 0 := rfl

theorem phi_congr (ev : Q →+ A →+ A) (pos : Fin t × Fin t → I) (a : Fin t) {x y : I → A}
    (h : ∀ p, p.1 < a → x (pos p) = y (pos p)) (U : Fin t × Fin t → Q) :
    phi ev pos a x U = phi ev pos a y U := by
  rw [phi_apply, phi_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 < a
  · rw [if_pos hp, if_pos hp, h p hp]
  · rw [if_neg hp, if_neg hp]

variable (R) in
/-- The submodule generated by the coordinates in the blocks before `b`. -/
def Hs (pos : Fin t × Fin t → I) (b : ℕ) (x : I → A) : Submodule R A :=
  Submodule.span R {y | ∃ p : Fin t × Fin t, p.1.val < b ∧ x (pos p) = y}

theorem mem_Hs (pos : Fin t × Fin t → I) {b : ℕ} (x : I → A) (p : Fin t × Fin t)
    (hp : p.1.val < b) : x (pos p) ∈ Hs R pos b x :=
  Submodule.subset_span ⟨p, hp, rfl⟩

theorem Hs_mono (pos : Fin t × Fin t → I) {b c : ℕ} (h : b ≤ c) (x : I → A) :
    Hs R pos b x ≤ Hs R pos c x := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  exact mem_Hs pos x p (lt_of_lt_of_le hp h)

theorem phi_mem (ev : Q →+ A →+ A) (hrep : ∀ q, ∃ r : R, ∀ a, ev q a = r • a)
    (pos : Fin t × Fin t → I) (a : Fin t) (x : I → A) (U : Fin t × Fin t → Q) :
    phi ev pos a x U ∈ Hs R pos a.val x := by
  rw [phi_apply]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : p.1 < a
  · rw [if_pos hp]
    obtain ⟨r, hr⟩ := hrep (U p)
    rw [hr]
    exact Submodule.smul_mem _ r (mem_Hs pos x p hp)
  · rw [if_neg hp]
    exact Submodule.zero_mem _

theorem exists_phi (ev : Q →+ A →+ A) (hrep : ∀ q, ∃ r : R, ∀ a, ev q a = r • a)
    (hsurj : ∀ r : R, ∃ q, ∀ a, ev q a = r • a)
    (pos : Fin t × Fin t → I) (a : Fin t) (x : I → A) {y : A} (hy : y ∈ Hs R pos a.val x) :
    y ∈ (phi ev pos a x).range := by
  classical
  unfold Hs at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨q, hq⟩ := hsurj 1
    refine AddMonoidHom.mem_range.2 ⟨fun p' => if p' = p then q else 0, ?_⟩
    rw [phi_apply, Finset.sum_eq_single p]
    · have hp' : p.1 < a := hp
      rw [if_pos hp', if_pos rfl, hq, one_smul]
    · intro p' _ hne
      rw [if_neg hne, map_zero]
      exact ite_self _
    · intro h
      exact absurd (Finset.mem_univ p) h
  | zero => exact AddSubgroup.zero_mem _
  | add y z _ _ hy hz => exact AddSubgroup.add_mem _ hy hz
  | smul r y _ hy =>
    obtain ⟨U, hU⟩ := AddMonoidHom.mem_range.1 hy
    have h1 : ∀ q : Q, ∃ q' : Q, ∀ a, ev q' a = r • ev q a := by
      intro q
      obtain ⟨s, hs⟩ := hrep q
      obtain ⟨q', hq'⟩ := hsurj (r * s)
      exact ⟨q', fun a => by rw [hq', hs, mul_smul]⟩
    choose m hm using h1
    refine AddMonoidHom.mem_range.2 ⟨fun p => m (U p), ?_⟩
    rw [← hU, phi_apply, phi_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 < a
    · rw [if_pos hp, if_pos hp, hm]
    · rw [if_neg hp, if_neg hp, smul_zero]

/-- Exchange inside block `a`: the coordinates `i`, `j` become `x_i + x_j - φ(U)` and `φ(U)`. -/
def mv (ev : Q →+ A →+ A) (pos : Fin t × Fin t → I) (a i j : Fin t) (U : Fin t × Fin t → Q)
    (x : I → A) : I → A := fun q =>
  if q = pos (a, i) then x (pos (a, i)) + x (pos (a, j)) - phi ev pos a x U
  else if q = pos (a, j) then phi ev pos a x U else x q

theorem Hs_mv (ev : Q →+ A →+ A) (hrep : ∀ q, ∃ r : R, ∀ a, ev q a = r • a)
    (pos : Fin t × Fin t → I) (hpos : Function.Injective pos) (a i j : Fin t)
    (U : Fin t × Fin t → Q) (x : I → A) (b : ℕ) :
    Hs R pos b (mv ev pos a i j U x) ≤ Hs R pos b x := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  show mv ev pos a i j U x (pos p) ∈ Hs R pos b x
  unfold mv
  by_cases h1 : pos p = pos (a, i)
  · have h1' : p = (a, i) := hpos h1
    have hab : a.val < b := by
      rw [h1'] at hp
      exact hp
    rw [if_pos h1]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (mem_Hs pos x (a, i) hab)
      (mem_Hs pos x (a, j) hab)) (Hs_mono pos hab.le x (phi_mem ev hrep pos a x U))
  · rw [if_neg h1]
    by_cases h2 : pos p = pos (a, j)
    · have h2' : p = (a, j) := hpos h2
      have hab : a.val < b := by
        rw [h2'] at hp
        exact hp
      rw [if_pos h2]
      exact Hs_mono pos hab.le x (phi_mem ev hrep pos a x U)
    · rw [if_neg h2]
      exact mem_Hs pos x p hp

def rop (ev : Q →+ A →+ A) (pos : Fin t × Fin t → I) (a : Fin t) (ij : Fin t × Fin t)
    (f : (I → A) → M) (x : I → A) : M :=
  Fintype.card (Fin t × Fin t → Q) • f x - ∑ U, f (mv ev pos a ij.1 ij.2 U x)

def rops (ev : Q →+ A →+ A) (pos : Fin t × Fin t → I) (a : Fin t) :
    List (Fin t × Fin t) → ((I → A) → M) → ((I → A) → M)
  | [], f => f
  | ij :: L, f => rop ev pos a ij (rops ev pos a L f)

theorem rops_vanish (ev : Q →+ A →+ A) (pos : Fin t × Fin t → I) (a : Fin t)
    (Z : (I → A) → Prop) (hZ : ∀ x, Z x → ∀ i j U, Z (mv ev pos a i j U x))
    (f : (I → A) → M) (hf : ∀ x, Z x → f x = 0) (L : List (Fin t × Fin t)) :
    ∀ x, Z x → rops ev pos a L f x = 0 := by
  induction L with
  | nil => exact hf
  | cons ij L ih =>
    intro x hx
    show Fintype.card (Fin t × Fin t → Q) • rops ev pos a L f x
      - ∑ U, rops ev pos a L f (mv ev pos a ij.1 ij.2 U x) = 0
    rw [ih x hx, smul_zero, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun U _ => ih _ (hZ x hx _ _ U)

/-- Replace the block `a` of `x` by `z`. -/
noncomputable def ins (pos : Fin t × Fin t → I) (a : Fin t) (x : I → A) (z : Fin t → A) : I → A :=
  Function.extend (fun l => pos (a, l)) z x

theorem block_inj (pos : Fin t × Fin t → I) (hpos : Function.Injective pos) (a : Fin t) :
    Function.Injective (fun l => pos (a, l)) := fun l m h => congrArg Prod.snd (hpos h)

theorem ins_block (pos : Fin t × Fin t → I) (hpos : Function.Injective pos) (a : Fin t)
    (x : I → A) (z : Fin t → A) (l : Fin t) : ins pos a x z (pos (a, l)) = z l :=
  (block_inj pos hpos a).extend_apply z x l

theorem ins_other (pos : Fin t × Fin t → I) (a : Fin t) (x : I → A) (z : Fin t → A) (q : I)
    (hq : ¬ ∃ l, pos (a, l) = q) : ins pos a x z q = x q :=
  Function.extend_apply' z x q hq

theorem phi_ins (ev : Q →+ A →+ A) (pos : Fin t × Fin t → I) (hpos : Function.Injective pos)
    (a : Fin t) (x : I → A) (z : Fin t → A) (U : Fin t × Fin t → Q) :
    phi ev pos a (ins pos a x z) U = phi ev pos a x U := by
  refine phi_congr ev pos a (fun p hp => ins_other pos a x z _ ?_) U
  rintro ⟨l, hl⟩
  have h : (a, l) = p := hpos hl
  rw [← h] at hp
  exact lt_irrefl _ hp

theorem sh_fst {i j : Fin t} (hij : i ≠ j) (z : Fin t → A) (b : A) :
    (z + sh i j b) i = z i + b := by
  show z i + ((Pi.single i b : Fin t → A) i - (Pi.single j b : Fin t → A) i) = _
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_zero]

theorem sh_snd {i j : Fin t} (hij : i ≠ j) (z : Fin t → A) (b : A) :
    (z + sh i j b) j = z j - b := by
  show z j + ((Pi.single i b : Fin t → A) j - (Pi.single j b : Fin t → A) j) = _
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, zero_sub, sub_eq_add_neg]

theorem sh_other {i j l : Fin t} (hi : l ≠ i) (hj : l ≠ j) (z : Fin t → A) (b : A) :
    (z + sh i j b) l = z l := by
  show z l + ((Pi.single i b : Fin t → A) l - (Pi.single j b : Fin t → A) l) = _
  rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, sub_zero, add_zero]

theorem mv_ins (ev : Q →+ A →+ A) (pos : Fin t × Fin t → I) (hpos : Function.Injective pos)
    (a : Fin t) (x : I → A) (z : Fin t → A) {i j : Fin t} (hij : i ≠ j)
    (U₀ : Fin t × Fin t → Q) (hU₀ : phi ev pos a x U₀ = z j) (U : Fin t × Fin t → Q) :
    mv ev pos a i j U (ins pos a x z)
      = ins pos a x (z + sh i j (phi ev pos a x (U₀ - U))) := by
  have hb : phi ev pos a x (U₀ - U) = z j - phi ev pos a x U := by
    rw [map_sub, hU₀]
  rw [hb]
  funext q
  unfold mv
  rw [phi_ins ev pos hpos, ins_block pos hpos, ins_block pos hpos]
  by_cases h1 : q = pos (a, i)
  · rw [if_pos h1, h1, ins_block pos hpos, sh_fst hij, add_sub_assoc]
  · rw [if_neg h1]
    by_cases h2 : q = pos (a, j)
    · rw [if_pos h2, h2, ins_block pos hpos, sh_snd hij, sub_sub_cancel]
    · rw [if_neg h2]
      by_cases h3 : ∃ l, pos (a, l) = q
      · obtain ⟨l, rfl⟩ := h3
        rw [ins_block pos hpos, ins_block pos hpos]
        exact (sh_other (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h])) z _).symm
      · rw [ins_other pos a x z q h3, ins_other pos a x _ q h3]

theorem rops_ins (ev : Q →+ A →+ A) (pos : Fin t × Fin t → I) (hpos : Function.Injective pos)
    (a : Fin t) (x : I → A) (f : (I → A) → M) (L : List (Fin t × Fin t))
    (hL : ∀ ij ∈ L, ij.1 ≠ ij.2) :
    ∀ z : Fin t → A, (∀ l, z l ∈ (phi ev pos a x).range) →
      rops ev pos a L f (ins pos a x z)
        = ops (phi ev pos a x) L (fun z' => f (ins pos a x z')) z := by
  induction L with
  | nil => intro z _; rfl
  | cons ij L ih =>
    intro z hz
    have ih' := ih (fun ij h => hL ij (List.mem_cons_of_mem _ h))
    have hij : ij.1 ≠ ij.2 := hL ij List.mem_cons_self
    obtain ⟨U₀, hU₀⟩ := AddMonoidHom.mem_range.1 (hz ij.2)
    show Fintype.card (Fin t × Fin t → Q) • rops ev pos a L f (ins pos a x z)
        - ∑ U, rops ev pos a L f (mv ev pos a ij.1 ij.2 U (ins pos a x z))
      = Fintype.card (Fin t × Fin t → Q)
          • ops (phi ev pos a x) L (fun z' => f (ins pos a x z')) z
        - ∑ U, ops (phi ev pos a x) L (fun z' => f (ins pos a x z'))
            (z + sh ij.1 ij.2 (phi ev pos a x U))
    rw [ih' z hz]
    refine congrArg₂ (· - ·) rfl ?_
    have h1 : ∀ U, rops ev pos a L f (mv ev pos a ij.1 ij.2 U (ins pos a x z))
        = (fun V => ops (phi ev pos a x) L (fun z' => f (ins pos a x z'))
            (z + sh ij.1 ij.2 (phi ev pos a x V))) ((Equiv.subLeft U₀) U) := by
      intro U
      rw [mv_ins ev pos hpos a x z hij U₀ hU₀ U]
      refine ih' _ fun l => ?_
      have hr : phi ev pos a x (U₀ - U) ∈ (phi ev pos a x).range :=
        AddMonoidHom.mem_range.2 ⟨_, rfl⟩
      by_cases hl : l = ij.1
      · rw [hl, sh_fst hij]
        exact AddSubgroup.add_mem _ (hz _) hr
      · by_cases hl' : l = ij.2
        · rw [hl', sh_snd hij]
          exact AddSubgroup.sub_mem _ (hz _) hr
        · rw [sh_other hl hl']
          exact hz l
    exact (Finset.sum_congr rfl (fun U _ => h1 U)).trans
      (Equiv.sum_comp (Equiv.subLeft U₀) (fun V => ops (phi ev pos a x) L
        (fun z' => f (ins pos a x z')) (z + sh ij.1 ij.2 (phi ev pos a x V))))

/-- If the block `a` of `x` lies in the span of the earlier blocks, the product of all exchanges
vanishes at `x`. -/
theorem rops_kill [Finite A] (ht : Nat.card A < t) (ev : Q →+ A →+ A)
    (hrep : ∀ q, ∃ r : R, ∀ a, ev q a = r • a) (hsurj : ∀ r : R, ∃ q, ∀ a, ev q a = r • a)
    (pos : Fin t × Fin t → I) (hpos : Function.Injective pos) (a : Fin t) (f : (I → A) → M)
    (L : List (Fin t × Fin t)) (hL : ∀ ij ∈ L, ij.1 ≠ ij.2) (hL' : ∀ i j, i ≠ j → (i, j) ∈ L)
    (x : I → A) (hx : Hs R pos (a.val + 1) x = Hs R pos a.val x) :
    rops ev pos a L f x = 0 := by
  have h1 : ins pos a x (fun l => x (pos (a, l))) = x := by
    funext q
    by_cases h3 : ∃ l, pos (a, l) = q
    · obtain ⟨l, rfl⟩ := h3
      exact ins_block pos hpos a x _ l
    · exact ins_other pos a x _ q h3
  have h2 := rops_ins ev pos hpos a x f L hL (fun l => x (pos (a, l))) (fun l => by
    refine exists_phi ev hrep hsurj pos a x ?_
    rw [← hx]
    exact mem_Hs pos x (a, l) (Nat.lt_succ_self _))
  rw [h1] at h2
  rw [h2]
  exact key ht _ L hL' _ _

/-- Some block lies in the span of the earlier blocks. -/
theorem exists_stable [Finite A] (ht : Nat.card A < t) (pos : Fin t × Fin t → I) (x : I → A) :
    ∃ b, b < t ∧ Hs R pos (b + 1) x = Hs R pos b x := by
  by_contra hne
  have h1 : ∀ b, b ≤ t → b + 1 ≤ ((Hs R pos b x : Submodule R A) : Set A).ncard := by
    intro b
    induction b with
    | zero =>
      intro _
      have h2 : ((Hs R pos 0 x : Submodule R A) : Set A).Nonempty := ⟨0, Submodule.zero_mem _⟩
      exact (Set.ncard_pos (Set.toFinite _)).2 h2
    | succ b ih =>
      intro hb
      have h2 := ih (by omega)
      have h3 : Hs R pos b x ≠ Hs R pos (b + 1) x := fun h => hne ⟨b, by omega, h.symm⟩
      have h4 : ((Hs R pos b x : Submodule R A) : Set A)
          ⊂ ((Hs R pos (b + 1) x : Submodule R A) : Set A) :=
        SetLike.coe_ssubset_coe.2 (lt_of_le_of_ne (Hs_mono pos (Nat.le_succ b) x) h3)
      have h5 := Set.ncard_lt_ncard h4 (Set.toFinite _)
      omega
  have h2 := h1 t le_rfl
  have h3 := Set.ncard_le_ncard (Set.subset_univ ((Hs R pos t x : Submodule R A) : Set A))
    (Set.toFinite _)
  rw [Set.ncard_univ] at h3
  omega

end Blocks

/-! ### The reduction of the number of variables -/

section Reduction

variable {R S A B Q : Type} [Ring R] [Ring S] [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module S B] [AddCommGroup Q] [Fintype Q] {C : Family A B} {t : ℕ}

theorem phi_LF (ev : Q →+ A →+ A) (hrep : ∀ q, ∃ r : R, ∀ a, ev q a = r • a) {I : Type}
    [DecidableEq I] (pos : Fin t × Fin t → I) (a : Fin t) {n : ℕ} (p : I → Fin n)
    (U : Fin t × Fin t → Q) :
    LF (R := R) (fun y : Fin n → A => phi ev pos a (fun q => y (p q)) U) := by
  refine LF.sum Finset.univ
    (fun (p' : Fin t × Fin t) (y : Fin n → A) =>
      if p'.1 < a then ev (U p') (y (p (pos p'))) else 0) fun p' => ?_
  by_cases h : p'.1 < a
  · obtain ⟨r, hr⟩ := hrep (U p')
    have h1 : (fun y : Fin n → A => if p'.1 < a then ev (U p') (y (p (pos p'))) else 0)
        = fun y => r • y (p (pos p')) := by
      funext y
      rw [if_pos h, hr]
    rw [h1]
    exact LF.smul r (LF.coord _)
  · have h1 : (fun y : Fin n → A => if p'.1 < a then ev (U p') (y (p (pos p'))) else 0)
        = fun _ => 0 := by
      funext y
      rw [if_neg h]
    rw [h1]
    exact LF.zero

theorem mv_cl (hC : IsClonoid R S C) (ev : Q →+ A →+ A)
    (hrep : ∀ q, ∃ r : R, ∀ a, ev q a = r • a) {k : ℕ} (pos : Fin t × Fin t → Fin (k + 1 + 1))
    (hpos : Function.Injective pos) (a : Fin t) {i j : Fin t} (hij : i ≠ j)
    (U : Fin t × Fin t → Q) {f : (Fin (k + 1 + 1) → A) → B} (hf : J R C f) :
    (fun x => f (mv ev pos a i j U x)) ∈ C (k + 1) := by
  have hne : pos (a, i) ≠ pos (a, j) := fun h => hij (congrArg Prod.snd (hpos h))
  obtain ⟨p, hp⟩ : ∃ p : Fin (k + 1 + 1) → Fin (k + 1),
      ∀ q, q ≠ pos (a, j) → (pos (a, j)).succAbove (p q) = q := by
    have h : ∀ q, ∃ l : Fin (k + 1), q ≠ pos (a, j) → (pos (a, j)).succAbove l = q := by
      intro q
      by_cases hq : q = pos (a, j)
      · exact ⟨0, fun h => absurd hq h⟩
      · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hq
        exact ⟨l, fun _ => hl⟩
    exact ⟨fun q => (h q).choose, fun q => (h q).choose_spec⟩
  let T : (Fin (k + 1) → A) → (Fin (k + 1 + 1) → A) := fun y q =>
    if q = pos (a, i) then y (p (pos (a, i))) - phi ev pos a (fun q => y (p q)) U
    else if q = pos (a, j) then phi ev pos a (fun q => y (p q)) U else y (p q)
  let N : (Fin (k + 1 + 1) → A) → (Fin (k + 1) → A) := fun x l =>
    x ((pos (a, j)).succAbove l)
      + (if (pos (a, j)).succAbove l = pos (a, i) then x (pos (a, j)) else 0)
  have hT : ∀ q, LF (R := R) (fun y => T y q) := by
    intro q
    by_cases h1 : q = pos (a, i)
    · have h2 : (fun y => T y q)
          = fun y => y (p (pos (a, i))) - phi ev pos a (fun q => y (p q)) U := by
        funext y
        exact if_pos h1
      rw [h2]
      exact LF.sub (LF.coord _) (phi_LF ev hrep pos a p U)
    · by_cases h3 : q = pos (a, j)
      · have h2 : (fun y => T y q) = fun y => phi ev pos a (fun q => y (p q)) U := by
          funext y
          exact (if_neg h1).trans (if_pos h3)
        rw [h2]
        exact phi_LF ev hrep pos a p U
      · have h2 : (fun y => T y q) = fun y => y (p q) := by
          funext y
          exact (if_neg h1).trans (if_neg h3)
        rw [h2]
        exact LF.coord _
  have hN : ∀ l, LF (R := R) (fun x => N x l) := by
    intro l
    by_cases h1 : (pos (a, j)).succAbove l = pos (a, i)
    · have h2 : (fun x => N x l)
          = fun x => x ((pos (a, j)).succAbove l) + x (pos (a, j)) := by
        funext x
        exact congrArg (x ((pos (a, j)).succAbove l) + ·) (if_pos h1)
      rw [h2]
      exact LF.add (LF.coord _) (LF.coord _)
    · have h2 : (fun x => N x l) = fun x => x ((pos (a, j)).succAbove l) + 0 := by
        funext x
        exact congrArg (x ((pos (a, j)).succAbove l) + ·) (if_neg h1)
      rw [h2]
      exact LF.add (LF.coord _) LF.zero
  have h1 : (fun y => f (T y)) ∈ C k := hf T hT
  have h2 : (fun x => f (T (N x))) ∈ C (k + 1) := cl_comp hC h1 N hN
  have h3 : ∀ x, T (N x) = mv ev pos a i j U x := by
    intro x
    have hNp : ∀ q, q ≠ pos (a, j) → q ≠ pos (a, i) → N x (p q) = x q := by
      intro q hj hi
      show x ((pos (a, j)).succAbove (p q))
        + (if (pos (a, j)).succAbove (p q) = pos (a, i) then x (pos (a, j)) else 0) = x q
      rw [hp q hj, if_neg hi, add_zero]
    have hNi : N x (p (pos (a, i))) = x (pos (a, i)) + x (pos (a, j)) := by
      show x ((pos (a, j)).succAbove (p (pos (a, i))))
        + (if (pos (a, j)).succAbove (p (pos (a, i))) = pos (a, i) then x (pos (a, j)) else 0) = _
      rw [hp _ hne, if_pos rfl]
    have hφ : phi ev pos a (fun q => N x (p q)) U = phi ev pos a x U := by
      refine phi_congr ev pos a (fun p' hp' => ?_) U
      refine hNp _ (fun h => ?_) (fun h => ?_)
      · rw [hpos h] at hp'
        exact lt_irrefl _ hp'
      · rw [hpos h] at hp'
        exact lt_irrefl _ hp'
    funext q
    show (if q = pos (a, i) then N x (p (pos (a, i))) - phi ev pos a (fun q => N x (p q)) U
      else if q = pos (a, j) then phi ev pos a (fun q => N x (p q)) U else N x (p q))
      = (if q = pos (a, i) then x (pos (a, i)) + x (pos (a, j)) - phi ev pos a x U
        else if q = pos (a, j) then phi ev pos a x U else x q)
    rw [hφ, hNi]
    by_cases h4 : q = pos (a, i)
    · rw [if_pos h4, if_pos h4]
    · rw [if_neg h4, if_neg h4]
      by_cases h5 : q = pos (a, j)
      · rw [if_pos h5, if_pos h5]
      · rw [if_neg h5, if_neg h5, hNp q h5 h4]
  have h4 : (fun x => f (mv ev pos a i j U x)) = fun x => f (T (N x)) := by
    funext x
    rw [h3 x]
  rw [h4]
  exact h2

theorem unscale [Finite B] (hC : IsClonoid R S C) {k c : ℕ} (hc : c.Coprime (Nat.card B))
    {f : (Fin (k + 1) → A) → B} (h : (fun x => c • f x) ∈ C k) : f ∈ C k := by
  have h1 := cl_smul hC h ((Nat.gcdA c (Nat.card B) : ℤ) : S)
  have h2 : (fun x => ((Nat.gcdA c (Nat.card B) : ℤ) : S) • (c • f x)) = f := by
    funext x
    have h3 := Nat.gcd_eq_gcd_ab c (Nat.card B)
    rw [hc.gcd_eq_one] at h3
    have h4 : (Nat.card B : ℤ) • f x = 0 := by
      rw [natCast_zsmul]
      exact card_nsmul_eq_zero'
    have h5 : f x = ((1 : ℕ) : ℤ) • f x := by
      rw [Nat.cast_one, one_zsmul]
    have h6 : ((1 : ℕ) : ℤ) • f x = ((c : ℤ) * Nat.gcdA c (Nat.card B)
        + (Nat.card B : ℤ) * Nat.gcdB c (Nat.card B)) • f x := congrArg (· • f x) h3
    rw [← h5, add_smul, mul_comm (Nat.card B : ℤ), mul_smul _ (Nat.card B : ℤ), h4, smul_zero,
      add_zero, mul_comm] at h6
    calc ((Nat.gcdA c (Nat.card B) : ℤ) : S) • (c • f x)
        = Nat.gcdA c (Nat.card B) • (c • f x) := by rw [Int.cast_smul_eq_zsmul]
      _ = (Nat.gcdA c (Nat.card B) * (c : ℤ)) • f x := by rw [← natCast_zsmul, smul_smul]
      _ = f x := h6.symm
  rw [h2] at h1
  exact h1

theorem rop_step [Finite B] (hC : IsClonoid R S C) (ev : Q →+ A →+ A)
    (hrep : ∀ q, ∃ r : R, ∀ a, ev q a = r • a) {k : ℕ} (pos : Fin t × Fin t → Fin (k + 1 + 1))
    (hpos : Function.Injective pos)
    (hcop : (Fintype.card (Fin t × Fin t → Q)).Coprime (Nat.card B)) (a : Fin t)
    (ij : Fin t × Fin t) (hij : ij.1 ≠ ij.2) {f : (Fin (k + 1 + 1) → A) → B} (hf : J R C f) :
    J R C (rop ev pos a ij f) ∧ (rop ev pos a ij f ∈ C (k + 1) → f ∈ C (k + 1)) := by
  have hm := fun U => mv_cl hC ev hrep pos hpos a hij U hf
  constructor
  · intro T hT
    exact cl_sub_sum hC (Fintype.card (Fin t × Fin t → Q)) (hf T hT)
      (fun U => cl_comp hC (hm U) T hT)
  · intro h
    refine unscale hC hcop ?_
    have h1 := cl_add hC h (cl_sum hC Finset.univ
      (fun U x => f (mv ev pos a ij.1 ij.2 U x)) (J_zero hC hf) hm)
    have h2 : (fun x => rop ev pos a ij f x + ∑ U, f (mv ev pos a ij.1 ij.2 U x))
        = fun x => Fintype.card (Fin t × Fin t → Q) • f x := by
      funext x
      exact sub_add_cancel _ _
    rw [← h2]
    exact h1

theorem rops_step [Finite B] (hC : IsClonoid R S C) (ev : Q →+ A →+ A)
    (hrep : ∀ q, ∃ r : R, ∀ a, ev q a = r • a) {k : ℕ} (pos : Fin t × Fin t → Fin (k + 1 + 1))
    (hpos : Function.Injective pos)
    (hcop : (Fintype.card (Fin t × Fin t → Q)).Coprime (Nat.card B)) (a : Fin t)
    {f : (Fin (k + 1 + 1) → A) → B} (hf : J R C f) (L : List (Fin t × Fin t))
    (hL : ∀ ij ∈ L, ij.1 ≠ ij.2) :
    J R C (rops ev pos a L f) ∧ (rops ev pos a L f ∈ C (k + 1) → f ∈ C (k + 1)) := by
  induction L with
  | nil => exact ⟨hf, fun h => h⟩
  | cons ij L ih =>
    obtain ⟨h1, h2⟩ := ih (fun ij h => hL ij (List.mem_cons_of_mem _ h))
    obtain ⟨h3, h4⟩ := rop_step hC ev hrep pos hpos hcop a ij (hL ij List.mem_cons_self) h1
    exact ⟨h3, fun h => h2 (h4 h)⟩

/-- In high arity, a function is in `C` if all its substitutions with one variable less are. -/
theorem descend [Finite A] [Finite B] (hC : IsClonoid R S C) (ht : Nat.card A < t)
    (ev : Q →+ A →+ A) (hrep : ∀ q, ∃ r : R, ∀ a, ev q a = r • a)
    (hsurj : ∀ r : R, ∃ q, ∀ a, ev q a = r • a) {k : ℕ}
    (pos : Fin t × Fin t → Fin (k + 1 + 1)) (hpos : Function.Injective pos)
    (hcop : (Fintype.card (Fin t × Fin t → Q)).Coprime (Nat.card B))
    (f : (Fin (k + 1 + 1) → A) → B) (hf : J R C f) : f ∈ C (k + 1) := by
  classical
  let w : (Fin (k + 1 + 1) → A) → ℕ := fun x =>
    ∑ b ∈ Finset.range (t + 1), ((Hs R pos b x : Submodule R A) : Set A).ncard
  have hwW : ∀ x, w x ≤ ∑ _b ∈ Finset.range (t + 1), Nat.card A := by
    intro x
    refine Finset.sum_le_sum fun b _ => ?_
    have h3 := Set.ncard_le_ncard (Set.subset_univ ((Hs R pos b x : Submodule R A) : Set A))
      (Set.toFinite _)
    rw [Set.ncard_univ] at h3
    exact h3
  generalize (∑ _b ∈ Finset.range (t + 1), Nat.card A) = W at hwW
  have hle : ∀ (a i j : Fin t) U x b,
      ((Hs R pos b (mv ev pos a i j U x) : Submodule R A) : Set A).ncard
        ≤ ((Hs R pos b x : Submodule R A) : Set A).ncard := fun a i j U x b =>
    Set.ncard_le_ncard (Hs_mv ev hrep pos hpos a i j U x b) (Set.toFinite _)
  have hwle : ∀ (a i j : Fin t) U x, w (mv ev pos a i j U x) ≤ w x := fun a i j U x =>
    Finset.sum_le_sum fun b _ => hle a i j U x b
  have hweq : ∀ (a i j : Fin t) U x, w (mv ev pos a i j U x) = w x → ∀ b, b < t + 1 →
      Hs R pos b (mv ev pos a i j U x) = Hs R pos b x := by
    intro a i j U x h b hb
    have h1 := (Finset.sum_eq_sum_iff_of_le (fun b _ => hle a i j U x b)).1 h b
      (Finset.mem_range.2 hb)
    exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le
      (Hs_mv ev hrep pos hpos a i j U x b) h1.ge (Set.toFinite _))
  let L : List (Fin t × Fin t) :=
    (Finset.univ.filter (fun p : Fin t × Fin t => p.1 ≠ p.2)).toList
  have hL : ∀ ij ∈ L, ij.1 ≠ ij.2 := fun ij h =>
    (Finset.mem_filter.1 (Finset.mem_toList.1 h)).2
  have hL' : ∀ i j, i ≠ j → (i, j) ∈ L := fun i j h =>
    Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have E : ∀ r n, W + 1 ≤ n + r → ∀ f : (Fin (k + 1 + 1) → A) → B, J R C f →
      (∀ x, w x < n → f x = 0) → f ∈ C (k + 1) := by
    intro r
    induction r with
    | zero =>
      intro n hn f hJ hv
      have h1 : f = fun _ => 0 := by
        funext x
        have h2 := hwW x
        exact hv x (by omega)
      rw [h1]
      exact J_zero hC hJ
    | succ r ih =>
      intro n hn f hJ hv
      have E2 : ∀ r' s, t ≤ s + r' → ∀ f : (Fin (k + 1 + 1) → A) → B, J R C f →
          (∀ x, (w x < n ∨ (w x = n ∧ ∃ b, b < s ∧ b < t ∧
            Hs R pos (b + 1) x = Hs R pos b x)) → f x = 0) → f ∈ C (k + 1) := by
        intro r'
        induction r' with
        | zero =>
          intro s hs f hJ hv
          refine ih (n + 1) (by omega) f hJ fun x hx => hv x ?_
          rcases Nat.lt_or_ge (w x) n with h | h
          · exact Or.inl h
          · obtain ⟨b, hb, he⟩ := exists_stable (R := R) ht pos x
            exact Or.inr ⟨by omega, b, by omega, hb, he⟩
        | succ r' ihr =>
          intro s hs f hJ hv
          by_cases hst : s < t
          · obtain ⟨hJ', hb⟩ := rops_step hC ev hrep pos hpos hcop ⟨s, hst⟩ hJ L hL
            refine hb (ihr (s + 1) (by omega) _ hJ' fun x hx => ?_)
            have hZ : ∀ x, (w x < n ∨ (w x = n ∧ ∃ b, b < s ∧ b < t ∧
                Hs R pos (b + 1) x = Hs R pos b x)) →
                rops ev pos ⟨s, hst⟩ L f x = 0 := by
              refine rops_vanish ev pos ⟨s, hst⟩ (fun x => w x < n ∨ (w x = n ∧ ∃ b, b < s ∧
                b < t ∧ Hs R pos (b + 1) x = Hs R pos b x)) ?_ f hv L
              intro x hx i j U
              have h1 := hwle ⟨s, hst⟩ i j U x
              rcases hx with hx | ⟨hx, b, hbs, hbt, he⟩
              · exact Or.inl (lt_of_le_of_lt h1 hx)
              · rcases Nat.lt_or_ge (w (mv ev pos ⟨s, hst⟩ i j U x)) n with h | h
                · exact Or.inl h
                · have h2 : w (mv ev pos ⟨s, hst⟩ i j U x) = w x :=
                    le_antisymm h1 (hx.le.trans h)
                  have h3 := hweq ⟨s, hst⟩ i j U x h2
                  refine Or.inr ⟨h2.trans hx, b, hbs, hbt, ?_⟩
                  rw [h3 (b + 1) (by omega), h3 b (by omega), he]
            rcases hx with hx | ⟨hx, b, hbs, hbt, he⟩
            · exact hZ x (Or.inl hx)
            · rcases Nat.lt_or_ge b s with h | h
              · exact hZ x (Or.inr ⟨hx, b, h, hbt, he⟩)
              · have hbs' : b = s := by omega
                rw [hbs'] at he
                exact rops_kill ht ev hrep hsurj pos hpos ⟨s, hst⟩ f L hL hL' x he
          · exact ihr s (by omega) f hJ hv
      refine E2 t 0 (by omega) f hJ fun x hx => ?_
      rcases hx with hx | ⟨_, b, hb, _⟩
      · exact hv x hx
      · exact absurd hb (Nat.not_lt_zero b)
  exact E (W + 1) 0 (by omega) f hf (fun x hx => absurd hx (Nat.not_lt_zero _))

theorem card_coprime {G : Type} [AddCommGroup G] [Fintype G] {n m : ℕ} (h : ∀ g : G, n • g = 0)
    (hnm : n.Coprime m) : (Fintype.card G).Coprime m := by
  refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card p h1
  have h3 : p ∣ n := by
    rw [← hg]
    exact addOrderOf_dvd_of_nsmul_eq_zero (h g)
  exact Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, h3, h2⟩ hnm

/-- A clonoid is determined by its functions of one sufficiently large arity. -/
theorem determined [Finite A] [Finite B] (hcop : (Nat.card A).Coprime (Nat.card B))
    {K : ℕ} (hK : (Nat.card A + 1) * (Nat.card A + 1) ≤ K) {C C' : Family A B}
    (hC : IsClonoid R S C) (hC' : IsClonoid R S C') (h : C K = C' K) : ∀ k, C k ⊆ C' k := by
  classical
  have retract : ∀ k, k ≤ K → C k ⊆ C' k := by
    intro k hk f hf
    have h1 : (fun x : Fin (K + 1) → A => f (fun i => x (Fin.castLE (by omega) i))) ∈ C K :=
      cl_comp hC hf (fun x i => x (Fin.castLE (by omega) i)) (fun i => LF.coord _)
    rw [h] at h1
    have h2 := cl_comp hC' h1
      (fun (y : Fin (k + 1) → A) (q : Fin (K + 1)) =>
        if hq : q.val < k + 1 then y ⟨q.val, hq⟩ else 0) (fun q => by
          show LF (R := R) (fun y : Fin (k + 1) → A =>
            if hq : q.val < k + 1 then y ⟨q.val, hq⟩ else 0)
          by_cases hq : q.val < k + 1
          · have h3 : (fun y : Fin (k + 1) → A => if hq : q.val < k + 1 then y ⟨q.val, hq⟩ else 0)
                = fun y => y ⟨q.val, hq⟩ := by
              funext y
              exact dif_pos hq
            rw [h3]
            exact LF.coord _
          · have h3 : (fun y : Fin (k + 1) → A => if hq : q.val < k + 1 then y ⟨q.val, hq⟩ else 0)
                = fun _ => 0 := by
              funext y
              exact dif_neg hq
            rw [h3]
            exact LF.zero)
    have h4 : f = fun y : Fin (k + 1) → A => f (fun i =>
        if hq : (Fin.castLE (by omega : k + 1 ≤ K + 1) i).val < k + 1 then
          y ⟨(Fin.castLE (by omega : k + 1 ≤ K + 1) i).val, hq⟩ else 0) := by
      funext y
      refine congrArg f (funext fun i => ?_)
      split_ifs with hq
      · rfl
      · exact absurd i.isLt hq
    rw [h4]
    exact h2
  let P : Subring (AddMonoid.End A) := (Module.toAddMonoidEnd R A).range
  haveI : Finite (AddMonoid.End A) :=
    Finite.of_injective (fun f : AddMonoid.End A => (f : A → A)) DFunLike.coe_injective
  haveI : Fintype P := Fintype.ofFinite P
  let ev : P →+ A →+ A :=
    { toFun := fun q => (q.1 : AddMonoid.End A)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hrep : ∀ q, ∃ r : R, ∀ a, ev q a = r • a := by
    intro q
    obtain ⟨r, hr⟩ := RingHom.mem_range.1 q.2
    exact ⟨r, fun a => (DFunLike.congr_fun hr a).symm⟩
  have hsurj : ∀ r : R, ∃ q, ∀ a, ev q a = r • a := fun r =>
    ⟨⟨Module.toAddMonoidEnd R A r, RingHom.mem_range.2 ⟨r, rfl⟩⟩, fun _ => rfl⟩
  have htor : ∀ q : P, Nat.card A • q = 0 := by
    intro q
    refine Subtype.ext (DFunLike.ext _ _ fun a => ?_)
    let e : P →+ A :=
      { toFun := fun q => ev q a
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact (map_nsmul e (Nat.card A) q).trans card_nsmul_eq_zero'
  have hcop' : (Fintype.card (Fin (Nat.card A + 1) × Fin (Nat.card A + 1) → P)).Coprime
      (Nat.card B) := card_coprime (fun g => funext fun p => htor (g p)) hcop
  intro k
  induction k with
  | zero => exact retract 0 (Nat.zero_le _)
  | succ k ih =>
    by_cases hk : k + 1 ≤ K
    · exact retract (k + 1) hk
    · intro f hf
      have hkk : (Nat.card A + 1) * (Nat.card A + 1) ≤ k + 1 + 1 :=
        hK.trans (by omega)
      exact descend hC' (Nat.lt_succ_self _) ev hrep hsurj
        (fun p => Fin.castLE hkk (finProdFinEquiv p))
        ((Fin.castLE_injective hkk).comp finProdFinEquiv.injective) hcop' f
        (fun T hT => ih (cl_comp hC hf T hT))

theorem finite_side (R S A B : Type) [Ring R] [Ring S] [AddCommGroup A] [Module R A] [Finite A]
    [AddCommGroup B] [Module S B] [Finite B] (hcop : (Nat.card A).Coprime (Nat.card B)) :
    {C : Family A B | IsClonoid R S C}.Finite := by
  refine Set.Finite.of_injOn (f := fun C : Family A B => C ((Nat.card A + 1) * (Nat.card A + 1)))
    (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ (Set.toFinite _)
  intro C hC C' hC' h
  funext k
  exact Set.Subset.antisymm (determined hcop le_rfl hC hC' h k)
    (determined hcop le_rfl hC' hC h.symm k)

end Reduction

/-! ### Infinitely many clonoids when the orders have a common prime factor -/

section Inf

def Poly {X B : Type} [AddCommGroup X] [AddCommGroup B] : ℕ → (X → B) → Prop
  | 0, f => ∀ x, f x = 0
  | d + 1, f => ∀ h, Poly d (fun x => f (x + h) - f x)

variable {X X' B B' : Type} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup B] [AddCommGroup B']

theorem poly_congr {d : ℕ} {f g : X → B} (h : ∀ x, f x = g x) (hf : Poly d f) : Poly d g := by
  have e : f = g := funext h
  rw [← e]
  exact hf

theorem poly_add (d : ℕ) : ∀ {f g : X → B}, Poly d f → Poly d g → Poly d (fun x => f x + g x) := by
  induction d with
  | zero =>
    intro f g hf hg x
    show f x + g x = 0
    rw [hf x, hg x, add_zero]
  | succ d ih =>
    intro f g hf hg h
    refine poly_congr (fun x => ?_) (ih (hf h) (hg h))
    exact (add_sub_add_comm _ _ _ _).symm

theorem poly_zero (d : ℕ) : Poly d (fun _ : X => (0 : B)) := by
  induction d with
  | zero => intro x; rfl
  | succ d ih =>
    intro h
    refine poly_congr (fun x => ?_) ih
    exact (sub_self (0 : B)).symm

theorem poly_mono (d : ℕ) : ∀ {f : X → B}, Poly d f → Poly (d + 1) f := by
  induction d with
  | zero =>
    intro f hf h x
    show f (x + h) - f x = 0
    rw [hf (x + h), hf x, sub_zero]
  | succ d ih =>
    intro f hf h
    exact ih (hf h)

theorem poly_map (β : B →+ B') (d : ℕ) : ∀ {f : X → B}, Poly d f → Poly d (fun x => β (f x)) := by
  induction d with
  | zero =>
    intro f hf x
    show β (f x) = 0
    rw [hf x, map_zero]
  | succ d ih =>
    intro f hf h
    refine poly_congr (fun x => ?_) (ih (hf h))
    exact map_sub β _ _

theorem poly_inj (β : B →+ B') (hβ : Function.Injective β) (d : ℕ) :
    ∀ {f : X → B}, Poly d (fun x => β (f x)) → Poly d f := by
  induction d with
  | zero =>
    intro f hf x
    exact hβ ((hf x).trans (map_zero β).symm)
  | succ d ih =>
    intro f hf h
    refine ih (poly_congr (fun x => ?_) (hf h))
    exact (map_sub β _ _).symm

theorem poly_comp (φ : X' →+ X) (d : ℕ) :
    ∀ {f : X → B}, Poly d f → Poly d (fun x => f (φ x)) := by
  induction d with
  | zero =>
    intro f hf x
    exact hf (φ x)
  | succ d ih =>
    intro f hf h
    refine poly_congr (fun x => ?_) (ih (hf (φ h)))
    show f (φ x + φ h) - f (φ x) = f (φ (x + h)) - f (φ x)
    rw [map_add]

theorem poly_sum (d : ℕ) {W : Type} (s : Finset W) (f : W → X → B) (hf : ∀ w, Poly d (f w)) :
    Poly d (fun x => ∑ w ∈ s, f w x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine poly_congr (fun x => ?_) (poly_zero d)
    exact (Finset.sum_empty (f := fun w => f w x)).symm
  | insert a s ha ih =>
    refine poly_congr (fun x => ?_) (poly_add d (hf a) ih)
    exact (Finset.sum_insert (f := fun w => f w x) ha).symm

theorem poly_mul {F : Type} [CommRing F] (g : X →+ F) (d : ℕ) :
    ∀ {f : X → F}, Poly d f → Poly (d + 1) (fun x => f x * g x) := by
  induction d with
  | zero =>
    intro f hf h x
    show f (x + h) * g (x + h) - f x * g x = 0
    rw [hf (x + h), hf x, zero_mul, zero_mul, sub_zero]
  | succ d ih =>
    intro f hf h
    have h1 := ih (hf h)
    have h2 : Poly (d + 1) (fun x => f x * g h) := poly_map (AddMonoidHom.mulRight (g h)) _ hf
    have h3 : Poly (d + 1) (fun x => (f (x + h) - f x) * g h) :=
      poly_mono d (poly_map (AddMonoidHom.mulRight (g h)) d (hf h))
    refine poly_congr (fun x => ?_) (poly_add _ h1 (poly_add _ h2 h3))
    show (f (x + h) - f x) * g x + (f x * g h + (f (x + h) - f x) * g h)
      = f (x + h) * g (x + h) - f x * g x
    rw [map_add]
    ring

variable {A F I : Type} [AddCommGroup A] [CommRing F] [DecidableEq I]

theorem prod_upper (π : A →+ F) (s : Finset I) :
    Poly (s.card + 1) (fun x : I → A => ∏ i ∈ s, π (x i)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro h x
    show ∏ i ∈ (∅ : Finset I), π ((x + h) i) - ∏ i ∈ (∅ : Finset I), π (x i) = 0
    rw [Finset.prod_empty, Finset.prod_empty, sub_self]
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    refine poly_congr (fun x => ?_)
      (poly_mul (π.comp (Pi.evalAddMonoidHom (fun _ : I => A) a)) (s.card + 1) ih)
    exact (mul_comm _ _).trans (Finset.prod_insert (f := fun i => π (x i)) ha).symm

theorem prod_lower [Nontrivial F] (π : A →+ F) (a₀ : A) (h₀ : π a₀ = 1) (s : Finset I) :
    ¬ Poly s.card (fun x : I → A => ∏ i ∈ s, π (x i)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro h
    have h1 : ∏ i ∈ (∅ : Finset I), π ((0 : I → A) i) = 0 := h 0
    rw [Finset.prod_empty] at h1
    exact one_ne_zero h1
  | insert a s ha ih =>
    intro h
    rw [Finset.card_insert_of_notMem ha] at h
    refine ih (poly_congr (fun x => ?_) (h (Pi.single a a₀)))
    show ∏ i ∈ insert a s, π ((x + (Pi.single a a₀ : I → A)) i) - ∏ i ∈ insert a s, π (x i) = _
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 : ∏ i ∈ s, π ((x + (Pi.single a a₀ : I → A)) i) = ∏ i ∈ s, π (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
    rw [h1, Pi.add_apply, Pi.single_eq_same, map_add, h₀]
    ring

theorem dual_one {K V : Type} [Field K] [AddCommGroup V] [Module K V] (v : V) (hv : v ≠ 0) :
    ∃ φ : V →+ K, φ v = 1 := by
  have h : ∃ φ : V →ₗ[K] K, φ v ≠ 0 := Module.Projective.exists_dual_ne_zero K hv
  obtain ⟨φ, hφ⟩ := h
  exact ⟨(AddMonoidHom.mulLeft (φ v)⁻¹).comp φ.toAddMonoidHom, inv_mul_cancel₀ hφ⟩

theorem functional_of_subgroup {A : Type} [AddCommGroup A] (p : ℕ) [Fact p.Prime]
    (N : AddSubgroup A) (hN : ∀ x, p • x ∈ N) (a : A) (ha : a ∉ N) :
    ∃ (π : A →+ ZMod p) (a : A), π a = 1 := by
  letI m : Module (ZMod p) (A ⧸ N) := QuotientAddGroup.zmodModule hN
  have hv : (QuotientAddGroup.mk' N a) ≠ 0 := by
    intro h
    exact ha ((QuotientAddGroup.eq_zero_iff a).1 h)
  have h : ∃ φ : (A ⧸ N) →+ ZMod p, φ (QuotientAddGroup.mk' N a) = 1 := by
    first
      | exact dual_one (K := ZMod p) _ hv
      | exact @dual_one (ZMod p) (A ⧸ N) _ _ m _ hv
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.comp (QuotientAddGroup.mk' N), a, hφ⟩

theorem exists_functional {A : Type} [AddCommGroup A] [Finite A] (p : ℕ) [Fact p.Prime]
    (hp : p ∣ Nat.card A) : ∃ (π : A →+ ZMod p) (a : A), π a = 1 := by
  haveI : Fintype A := Fintype.ofFinite A
  obtain ⟨b, hb⟩ := exists_prime_addOrderOf_dvd_card (G := A) p
    (by rwa [← Nat.card_eq_fintype_card])
  let T : A →+ A := DistribSMul.toAddMonoidHom A p
  have hT : ∀ x, T x = p • x := fun _ => rfl
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hb
    exact (Fact.out : p.Prime).one_lt.ne hb
  have hns : ¬ Function.Surjective T := by
    intro hs
    have hi : Function.Injective T := Finite.injective_iff_surjective.2 hs
    refine hb0 (hi ?_)
    rw [hT, map_zero, ← hb, addOrderOf_nsmul_eq_zero]
  have hex : ∃ a : A, a ∉ T.range := by
    by_contra h
    exact hns fun y => AddMonoidHom.mem_range.1 (not_not.1 fun hy => h ⟨y, hy⟩)
  obtain ⟨a, ha⟩ := hex
  exact functional_of_subgroup p T.range (fun x => AddMonoidHom.mem_range.2 ⟨x, hT x⟩) a ha

theorem exists_embedding {B : Type} [AddCommGroup B] [Finite B] (p : ℕ) [Fact p.Prime]
    (hp : p ∣ Nat.card B) : ∃ β : ZMod p →+ B, Function.Injective β := by
  haveI : Fintype B := Fintype.ofFinite B
  obtain ⟨b, hb⟩ := exists_prime_addOrderOf_dvd_card (G := B) p
    (by rwa [← Nat.card_eq_fintype_card])
  have h0 : zmultiplesHom B b (p : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, ← hb, addOrderOf_nsmul_eq_zero]
  refine ⟨ZMod.lift p ⟨zmultiplesHom B b, h0⟩, (ZMod.lift_injective p).2 fun m hm => ?_⟩
  have h1 : m • b = 0 := hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hb]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.2 h1

theorem infinite_side (R S A B : Type) [Ring R] [Ring S] [AddCommGroup A] [Module R A] [Finite A]
    [AddCommGroup B] [Module S B] [Finite B]
    (h : {C : Family A B | IsClonoid R S C}.Finite) : (Nat.card A).Coprime (Nat.card B) := by
  by_contra hn
  obtain ⟨p, hp, hA, hB⟩ := Nat.Prime.not_coprime_iff_dvd.1 hn
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨π, a₀, h₀⟩ := exists_functional (A := A) p hA
  obtain ⟨β, hβ⟩ := exists_embedding (B := B) p hB
  let D : ℕ → Family A B := fun d k => {f | Poly d f}
  have hD : ∀ d, IsClonoid R S (D d) := by
    intro d
    constructor
    · intro n k f hf s
      exact poly_sum d Finset.univ (fun i x => s i • f i x)
        (fun i => poly_map (DistribSMul.toAddMonoidHom B (s i)) d (hf i))
    · intro k n f hf r
      let φ : (Fin (n + 1) → A) →+ (Fin (k + 1) → A) :=
        { toFun := fun x i => ∑ j, r i j • x j
          map_zero' := by
            funext i
            simp
          map_add' := fun x y => by
            funext i
            simp [smul_add, Finset.sum_add_distrib] }
      exact poly_comp φ d hf
  have hlt : ∀ d, D d < D (d + 1) := by
    intro d
    refine lt_of_le_of_ne (fun k f hf => poly_mono d hf) fun he => ?_
    let s : Finset (Fin (d + 1)) := Finset.univ.erase 0
    have hs : s.card = d := by
      show (Finset.univ.erase (0 : Fin (d + 1))).card = d
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
    have h1 : Poly (d + 1) (fun x : Fin (d + 1) → A => β (∏ i ∈ s, π (x i))) := by
      have h2 := prod_upper π s
      rw [hs] at h2
      exact poly_map β _ h2
    have h3 : (fun x : Fin (d + 1) → A => β (∏ i ∈ s, π (x i))) ∈ D d d := by
      rw [he]
      exact h1
    have h3' : Poly d (fun x : Fin (d + 1) → A => β (∏ i ∈ s, π (x i))) := h3
    have h4 := poly_inj β hβ d h3'
    have h5 := prod_lower π a₀ h₀ s
    rw [hs] at h5
    exact h5 h4
  exact Set.infinite_of_injective_forall_mem (strictMono_nat_of_lt_succ hlt).injective hD h

end Inf

end P260204034

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034_c2.main := by
  intro R S A B _ _ _ _ _ _ _ _
  exact ⟨P260204034.infinite_side R S A B, P260204034.finite_side R S A B⟩
