import OMAStatements.S_mo_126277
import Mathlib

/-!
# Proof of mo-126277

(1) Partial sums of a nonnegative series are monotone, so they dominate the first term.
(2) The axioms of the structure `OMA.S_mo_126277.Field` make its carrier a field in the sense
of Mathlib (with the inverse modified at `0`); in that field `charSum` is an ordinary finite sum,
and Dedekind's independence of characters follows by the usual induction: comparing the
relation at `b * a` with `χ_last b` times the relation at `a` gives a shorter relation.
(3) A nonzero leading coefficient therefore forces some value of the constant term to be
nonzero.
-/

namespace OMA.mo_126277_proof

section Algebra

variable (F : OMA.S_mo_126277.Field)

lemma add_zero' (x : F.K) : F.add x F.zero = x := by
  rw [F.add_comm]
  exact F.zero_add x

lemma mul_one' (x : F.K) : F.mul x F.one = x := by
  rw [F.mul_comm]
  exact F.one_mul x

lemma right_distrib' (x y z : F.K) :
    F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]

lemma add_left_cancel' {a b c : F.K} (h : F.add a b = F.add a c) : b = c := by
  have h2 := congrArg (F.add (F.neg a)) h
  rwa [← F.add_assoc, ← F.add_assoc, F.neg_add, F.zero_add, F.zero_add] at h2

lemma mul_zero' (x : F.K) : F.mul x F.zero = F.zero := by
  apply add_left_cancel' F (a := F.mul x F.zero)
  rw [← F.left_distrib, F.zero_add, add_zero']

lemma zero_mul' (x : F.K) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm]
  exact mul_zero' F x

/-- The inverse, modified at `0` to follow Mathlib's convention. -/
noncomputable def inv' (x : F.K) : F.K := by
  classical
  exact if x = F.zero then F.zero else F.inv x

lemma inv'_of_ne {x : F.K} (hx : x ≠ F.zero) : inv' F x = F.inv x := by
  unfold inv'
  exact if_neg hx

lemma inv'_zero : inv' F F.zero = F.zero := by
  unfold inv'
  exact if_pos rfl

/-- The carrier of the structure as a Mathlib field. -/
@[reducible] noncomputable def toField : Field F.K where
  add := F.add
  zero := F.zero
  neg := F.neg
  mul := F.mul
  one := F.one
  inv := inv' F
  nsmul := @nsmulRec F.K ⟨F.zero⟩ ⟨F.add⟩
  zsmul := @zsmulRec F.K ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec F.K ⟨F.zero⟩ ⟨F.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := add_zero' F
  neg_add_cancel := F.neg_add
  add_comm := F.add_comm
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := mul_one' F
  zero_mul := zero_mul' F
  mul_zero := mul_zero' F
  left_distrib := F.left_distrib
  right_distrib := right_distrib' F
  mul_comm := F.mul_comm
  exists_pair_ne := ⟨F.zero, F.one, F.zero_ne_one⟩
  mul_inv_cancel := by
    intro a ha
    have ha' : a ≠ F.zero := ha
    show F.mul a (inv' F a) = F.one
    rw [inv'_of_ne F ha', F.mul_comm]
    exact F.inv_mul a ha'
  inv_zero := inv'_zero F
  nnqsmul := _
  qsmul := _

end Algebra

attribute [local instance] toField

/-- `charSum` is the ordinary finite sum in the Mathlib field structure. -/
lemma charSum_eq (M : OMA.S_mo_126277.Monoid) (F : OMA.S_mo_126277.Field) :
    ∀ (n : ℕ) (c : Fin n → F.K) (χ : Fin n → OMA.S_mo_126277.Character M F) (a : M.M),
      OMA.S_mo_126277.charSum M F n c χ a = ∑ i : Fin n, c i * (χ i).toFun a := by
  intro n
  induction n with
  | zero =>
    intro c χ a
    rw [Fin.sum_univ_zero]
    rfl
  | succ n ih =>
    intro c χ a
    rw [Fin.sum_univ_castSucc]
    simp only [OMA.S_mo_126277.charSum]
    rw [ih]
    rfl

/-- Dedekind's independence of characters for the structures of the statement. -/
theorem dedekind (M : OMA.S_mo_126277.Monoid) (F : OMA.S_mo_126277.Field) :
    ∀ (n : ℕ) (c : Fin n → F.K) (χ : Fin n → OMA.S_mo_126277.Character M F),
      OMA.S_mo_126277.PairwiseDistinct χ →
      (∀ a : M.M, OMA.S_mo_126277.charSum M F n c χ a = F.zero) →
      ∀ i : Fin n, c i = F.zero := by
  have hmul : ∀ x y : F.K, F.mul x y = x * y := fun _ _ => rfl
  have hzero : F.zero = (0 : F.K) := rfl
  have hone : F.one = (1 : F.K) := rfl
  intro n
  induction n with
  | zero =>
    intro c χ _ _ i
    exact i.elim0
  | succ n ih =>
    intro c χ hd hz
    have hsum : ∀ a : M.M, ∑ i : Fin (n + 1), c i * (χ i).toFun a = 0 := by
      intro a
      have h := hz a
      rw [charSum_eq M F] at h
      exact h
    have hchar : ∀ (i : Fin (n + 1)) (x y : M.M),
        (χ i).toFun (M.mul x y) = (χ i).toFun x * (χ i).toFun y := by
      intro i x y
      rw [(χ i).map_mul, hmul]
    have hdist : OMA.S_mo_126277.PairwiseDistinct (fun j : Fin n => χ (Fin.castSucc j)) := by
      intro i j hij
      exact hd _ _ (fun h => hij (Fin.castSucc_injective _ h))
    have hlow : ∀ j : Fin n, c (Fin.castSucc j) = 0 := by
      intro j
      obtain ⟨b, hb⟩ := hd (Fin.castSucc j) (Fin.last n) (Fin.castSucc_ne_last j)
      have hrel : ∀ a : M.M, OMA.S_mo_126277.charSum M F n
          (fun i => c (Fin.castSucc i) *
            ((χ (Fin.castSucc i)).toFun b - (χ (Fin.last n)).toFun b))
          (fun i => χ (Fin.castSucc i)) a = F.zero := by
        intro a
        rw [charSum_eq M F]
        show (∑ i : Fin n, c (Fin.castSucc i) *
              ((χ (Fin.castSucc i)).toFun b - (χ (Fin.last n)).toFun b) *
              (χ (Fin.castSucc i)).toFun a) = 0
        have h1 := hsum (M.mul b a)
        have h2 := hsum a
        rw [Fin.sum_univ_castSucc] at h1 h2
        simp only [hchar] at h1
        have e1 : (∑ i : Fin n, c (Fin.castSucc i) *
              ((χ (Fin.castSucc i)).toFun b - (χ (Fin.last n)).toFun b) *
              (χ (Fin.castSucc i)).toFun a) =
            (∑ i : Fin n, c (Fin.castSucc i) *
              ((χ (Fin.castSucc i)).toFun b * (χ (Fin.castSucc i)).toFun a)) -
            (χ (Fin.last n)).toFun b *
              ∑ i : Fin n, c (Fin.castSucc i) * (χ (Fin.castSucc i)).toFun a := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
        rw [e1]
        linear_combination h1 - (χ (Fin.last n)).toFun b * h2
      have hj : c (Fin.castSucc j) *
          ((χ (Fin.castSucc j)).toFun b - (χ (Fin.last n)).toFun b) = 0 :=
        ih _ _ hdist hrel j
      have hne : (χ (Fin.castSucc j)).toFun b - (χ (Fin.last n)).toFun b ≠ 0 :=
        sub_ne_zero.mpr hb
      exact (mul_eq_zero.mp hj).resolve_right hne
    have hlast : c (Fin.last n) = 0 := by
      have h2 := hsum M.one
      rw [Fin.sum_univ_castSucc] at h2
      simp only [hlow, zero_mul, Finset.sum_const_zero, zero_add] at h2
      have h1 : (χ (Fin.last n)).toFun M.one ≠ 0 := by
        rw [(χ (Fin.last n)).map_one, hone]
        exact one_ne_zero
      exact (mul_eq_zero.mp h2).resolve_right h1
    intro i
    rw [hzero]
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast j => exact hlow j

end OMA.mo_126277_proof

theorem OMA.solution : type_of% @OMA.S_mo_126277.main := by
  refine ⟨?_, fun M F n c χ hd hz => OMA.mo_126277_proof.dedekind M F n c χ hd hz, ?_⟩
  · intro f hf h0
    have key : ∀ N : ℕ, N ≥ 1 → OMA.S_mo_126277.partialSumNat f N ≥ f 0 := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp [OMA.S_mo_126277.partialSumNat]
      | succ N hN ih =>
        have hfN := hf N
        simp only [OMA.S_mo_126277.partialSumNat]
        omega
    refine ⟨key, fun L hL => ?_⟩
    have h1 := hL 1 le_rfl
    have h2 := key 1 le_rfl
    omega
  · intro M F m E
    by_contra h
    push_neg at h
    exact E.leading_ne_zero (OMA.mo_126277_proof.dedekind M F (m + 1) E.coeff E.char
      E.distinct h ⟨0, Nat.zero_lt_succ m⟩)
