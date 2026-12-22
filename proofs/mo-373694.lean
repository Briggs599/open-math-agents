import OMAStatements.S_mo_373694


namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

section MODL
variable {A : AssocRing} (M : LeftMod A)

theorem m_add_zero (x : M.M) : M.add x M.zero = x := by rw [M.add_comm, M.zero_add]

theorem m_cancel {a b c : M.M} (h : M.add a c = M.add b c) : a = b := by
  have h2 := congrArg (fun z => M.add z (M.neg c)) h
  simp only [M.add_assoc] at h2
  rw [M.add_comm c (M.neg c), M.add_left_neg, m_add_zero, m_add_zero] at h2
  exact h2

theorem m_neg_unique (a b : M.M) (h : M.add a b = M.zero) : b = M.neg a := by
  calc b = M.add (M.add (M.neg a) a) b := by rw [M.add_left_neg, M.zero_add]
    _ = M.neg a := by rw [M.add_assoc, h, m_add_zero]

theorem m_smul_zero (r : A.R) : M.smul r M.zero = M.zero := by
  apply m_cancel M (c := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, M.zero_add]

theorem m_smul_neg (r : A.R) (x : M.M) : M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply m_neg_unique
  rw [← M.smul_add, M.add_comm, M.add_left_neg, m_smul_zero]

end MODL

theorem hom_zero {A : AssocRing} {M N : LeftMod A} (f : LeftModHom A M N) : f.toFun M.zero = N.zero := by
  apply m_cancel N (c := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, N.zero_add]

theorem hom_neg {A : AssocRing} {M N : LeftMod A} (f : LeftModHom A M N) (x : M.M) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply m_neg_unique
  rw [← f.map_add, M.add_comm, M.add_left_neg, hom_zero]

theorem lmh_ext {A : AssocRing} {M N : LeftMod A} (f g : LeftModHom A M N) (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; funext x; exact h x

section ADJ
variable (R S : AssocRing) (B : Bimod R S) (N : LeftMod S) (M : LeftMod R)

def toAdjF (φ : LeftModHom R (naivePullback R S B N) M) : LeftModHom S N (rightAdjoint R S B M) where
  toFun n :=
    { toFun := fun b => φ.toFun (pureTensor b n)
      map_add := fun b1 b2 => by
        show φ.toFun (Quotient.mk _ (.pure (B.add b1 b2) n)) = _
        rw [Quotient.sound (TensorRel.add_left b1 b2 n)]
        exact φ.map_add (pureTensor b1 n) (pureTensor b2 n)
      map_smul := fun r b => φ.map_smul r (pureTensor b n) }
  map_add n1 n2 := by
    apply lmh_ext; intro b
    show φ.toFun (Quotient.mk _ (.pure b (N.add n1 n2))) = _
    rw [Quotient.sound (TensorRel.add_right b n1 n2)]
    exact φ.map_add (pureTensor b n1) (pureTensor b n2)
  map_smul s n := by
    apply lmh_ext; intro b
    show φ.toFun (Quotient.mk _ (.pure b (N.smul s n))) = φ.toFun (Quotient.mk _ (.pure (B.rsmul b s) n))
    rw [Quotient.sound (TensorRel.symm (TensorRel.smul_mid b s n))]

def evalE (ψ : LeftModHom S N (rightAdjoint R S B M)) : TensorExpr R S B N → M.M
  | .zero => M.zero
  | .pure b n => (ψ.toFun n).toFun b
  | .add x y => M.add (evalE ψ x) (evalE ψ y)
  | .neg x => M.neg (evalE ψ x)

theorem evalE_resp (ψ : LeftModHom S N (rightAdjoint R S B M)) (x y : TensorExpr R S B N)
    (h : TensorRel R S B N x y) : evalE R S B N M ψ x = evalE R S B N M ψ y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => show M.add _ _ = M.add _ _; rw [ih1, ih2]
  | neg_congr _ ih => show M.neg _ = M.neg _; rw [ih]
  | add_assoc _ _ _ => exact M.add_assoc _ _ _
  | zero_add _ => exact M.zero_add _
  | add_comm _ _ => exact M.add_comm _ _
  | add_left_neg _ => exact M.add_left_neg _
  | add_left b1 b2 n => exact (ψ.toFun n).map_add b1 b2
  | add_right b n1 n2 => show (ψ.toFun (N.add n1 n2)).toFun b = _; rw [ψ.map_add]; rfl
  | smul_mid b s n => show (ψ.toFun n).toFun (B.rsmul b s) = (ψ.toFun (N.smul s n)).toFun b; rw [ψ.map_smul]; rfl

def ofAdjF (ψ : LeftModHom S N (rightAdjoint R S B M)) : LeftModHom R (naivePullback R S B N) M where
  toFun := Quotient.lift (evalE R S B N M ψ) (evalE_resp R S B N M ψ)
  map_add x y := by
    induction x using Quotient.inductionOn with | _ e1 =>
    induction y using Quotient.inductionOn with | _ e2 =>
    rfl
  map_smul r x := by
    induction x using Quotient.inductionOn with | _ e =>
    show evalE R S B N M ψ (tensorExprSmul r e) = M.smul r (evalE R S B N M ψ e)
    induction e with
    | zero => exact (m_smul_zero M r).symm
    | pure b n => exact (ψ.toFun n).map_smul r b
    | add x y ihx ihy => show M.add _ _ = M.smul r (M.add _ _); rw [ihx, ihy, M.smul_add]
    | neg x ih => show M.neg _ = M.smul r (M.neg _); rw [ih, m_smul_neg]

theorem part1a : ∃ (toAdj : LeftModHom R (naivePullback R S B N) M → LeftModHom S N (rightAdjoint R S B M))
        (ofAdj : LeftModHom S N (rightAdjoint R S B M) → LeftModHom R (naivePullback R S B N) M),
        (∀ φ, ofAdj (toAdj φ) = φ) ∧
        (∀ ψ, toAdj (ofAdj ψ) = ψ) ∧
        (∀ φ b n, ((toAdj φ).toFun n).toFun b = φ.toFun (pureTensor b n)) := by
  refine ⟨toAdjF R S B N M, ofAdjF R S B N M, fun φ => ?_, fun ψ => ?_, fun _ _ _ => rfl⟩
  · apply lmh_ext; intro x
    induction x using Quotient.inductionOn with | _ e =>
    show evalE R S B N M (toAdjF R S B N M φ) e = φ.toFun (Quotient.mk _ e)
    induction e with
    | zero => exact (hom_zero φ).symm
    | pure b n => rfl
    | add x y ihx ihy =>
      show M.add _ _ = _; rw [ihx, ihy]; exact (φ.map_add (Quotient.mk _ x) (Quotient.mk _ y)).symm
    | neg x ih =>
      show M.neg _ = _; rw [ih]; exact (hom_neg φ (Quotient.mk _ x)).symm
  · apply lmh_ext; intro n
    apply lmh_ext; intro b
    rfl

end ADJ
end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

theorem part1b (R S : AssocRing) (B : Bimod R S) (M1 M2 M3 : LeftMod R)
       (u : LeftModHom R M1 M2) (v : LeftModHom R M2 M3)
      (hu : ∀ x y, u.toFun x = u.toFun y → x = y)
      (huv : ∀ x, v.toFun (u.toFun x) = M3.zero) :
      (∀ (ψ : LeftModHom R B.toLeftMod M1) (ψ' : LeftModHom R B.toLeftMod M1),
        (rightAdjointMap B u).toFun ψ = (rightAdjointMap B u).toFun ψ' → ψ = ψ') ∧
      (∀ (ψ : LeftModHom R B.toLeftMod M1),
        (rightAdjointMap B v).toFun ((rightAdjointMap B u).toFun ψ) =
          (rightAdjoint R S B M3).zero) ∧
      (∀ (sec : (y : M2.M) → v.toFun y = M3.zero → { x : M1.M // u.toFun x = y })
         (φ : LeftModHom R B.toLeftMod M2),
        (rightAdjointMap B v).toFun φ = (rightAdjoint R S B M3).zero →
        ∃ ψ : LeftModHom R B.toLeftMod M1, (rightAdjointMap B u).toFun ψ = φ) := by
  refine ⟨fun ψ ψ' h => ?_, fun ψ => ?_, fun sec φ hφ => ?_⟩
  · apply lmh_ext; intro b
    apply hu
    exact congrArg (fun f : LeftModHom R B.toLeftMod M2 => f.toFun b) h
  · apply lmh_ext; intro b; exact huv _
  · have hz : ∀ b, v.toFun (φ.toFun b) = M3.zero := fun b =>
      congrArg (fun f : LeftModHom R B.toLeftMod M3 => f.toFun b) hφ
    refine ⟨{ toFun := fun b => (sec (φ.toFun b) (hz b)).val
              map_add := fun x y => hu _ _ (by
                rw [u.map_add, (sec _ _).2, (sec _ _).2, (sec _ _).2]; exact φ.map_add x y)
              map_smul := fun r x => hu _ _ (by
                rw [u.map_smul, (sec _ _).2, (sec _ _).2]; exact φ.map_smul r x) }, ?_⟩
    apply lmh_ext; intro b
    exact (sec _ _).2

theorem part4a : (∀ f : Nat → Int, ∀ n : Nat,
        (zEndComp weylD weylT).toFun f n - (zEndComp weylT weylD).toFun f n = f n) ∧
     (∀ f : Nat → Int,
        (∀ n, weylD.toFun f n = 0) ↔ (∀ n, f (n + 1) = 0)) := by
  refine ⟨fun f n => ?_, fun f => ⟨fun h n => ?_, fun h n => ?_⟩⟩
  · show ((n + 1 : Nat) : Int) * (weylT.toFun f (n + 1)) - weylT.toFun (fun k => ((k + 1 : Nat) : Int) * f (k + 1)) n = f n
    cases n with
    | zero => show ((0 + 1 : Nat) : Int) * f 0 - 0 = f 0; simp
    | succ k =>
      show ((k + 1 + 1 : Nat) : Int) * f (k + 1) - ((k + 1 : Nat) : Int) * f (k + 1) = f (k + 1)
      have e : ((k + 1 + 1 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
      rw [e, Int.add_mul, Int.one_mul]; omega
  · have := h n
    change ((n + 1 : Nat) : Int) * f (n + 1) = 0 at this
    rcases Int.mul_eq_zero.mp this with h1 | h1
    · omega
    · exact h1
  · show ((n + 1 : Nat) : Int) * f (n + 1) = 0
    rw [h n, Int.mul_zero]

end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

def zRingId : RingHom intRing intRing where
  toFun x := x
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

def S1 : RelDiffSys 1 where
  DY := intRing
  DX := intRing
  incl := zRingId
  deriv _ := (2 : Int)
  deriv_comm _ _ := rfl
  deriv_incl_comm _ p := Int.mul_comm 2 p

def Zmod : LeftMod intRing where
  M := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

def M1 : LeftMod S1.DX := Zmod

theorem coinv_iff (m1 m2 : Int) : CoinvarRel S1 M1 m1 m2 ↔ (m1 - m2) % 2 = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨t, ht⟩ : ∃ t : Int, t = c ⟨0, Nat.zero_lt_one⟩ := ⟨c ⟨0, Nat.zero_lt_one⟩, rfl⟩
    have e : m1 + -m2 = 0 + 2 * t := by
      rw [ht]; exact hc
    omega
  · intro h
    refine ⟨fun _ => ((m1 - m2) / 2 : Int), ?_⟩
    show m1 + -m2 = (if h : 0 < 1 then (0 : Int) + 2 * ((m1 - m2) / 2) else 0)
    rw [dif_pos (by decide)]
    omega

def dbl : LeftModHom S1.DX M1 M1 where
  toFun x := Int.mul 2 x
  map_add x y := Int.mul_add 2 x y
  map_smul r x := by
    obtain ⟨a, rfl⟩ : ∃ t : Int, t = r := ⟨r, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ t : Int, t = x := ⟨x, rfl⟩
    show (2 : Int) * (a * b) = a * (2 * b)
    rw [← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc]

theorem part4b : ∃ (S1 : RelDiffSys 1) (M1 : LeftMod S1.DX) (qF : M1.M → Int),
        S1.DY = intRing ∧
        (∀ m : M1.M, M1.smul (S1.deriv ⟨0, Nat.zero_lt_one⟩) m = M1.zero → m = M1.zero) ∧
        (∀ m1 m2 : M1.M, qF m1 = qF m2 ↔ CoinvarRel S1 M1 m1 m2) ∧
        (∃ a b : M1.M, qF a ≠ qF b) ∧
        (∃ alpha : LeftModHom S1.DX M1 M1,
          (∀ x y, alpha.toFun x = alpha.toFun y → x = y) ∧
          (∃ x y : M1.M, ¬ CoinvarRel S1 M1 x y ∧
            CoinvarRel S1 M1 (alpha.toFun x) (alpha.toFun y))) := by
  refine ⟨S1, M1, fun m => Int.emod m 2, rfl, fun m hm => ?_, fun m1 m2 => ?_,
    ⟨Int.ofNat 0, Int.ofNat 1, by decide⟩, ⟨dbl, fun x y h => ?_, ⟨Int.ofNat 0, Int.ofNat 1, ?_, ?_⟩⟩⟩
  · obtain ⟨t, rfl⟩ : ∃ t : Int, t = m := ⟨m, rfl⟩
    have h2 : (2 : Int) * t = 0 := hm
    show t = (0 : Int)
    omega
  · obtain ⟨a, rfl⟩ : ∃ t : Int, t = m1 := ⟨m1, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ t : Int, t = m2 := ⟨m2, rfl⟩
    rw [coinv_iff]
    show a % 2 = b % 2 ↔ (a - b) % 2 = 0
    omega
  · obtain ⟨a, rfl⟩ : ∃ t : Int, t = x := ⟨x, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ t : Int, t = y := ⟨y, rfl⟩
    have h2 : (2 : Int) * a = 2 * b := h
    show a = b
    omega
  · rw [coinv_iff]; decide
  · rw [show CoinvarRel S1 M1 (dbl.toFun (Int.ofNat 0)) (dbl.toFun (Int.ofNat 1)) = CoinvarRel S1 M1 (0 : Int) (2 : Int) from rfl,
      coinv_iff]; decide

end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

section CNT
variable {d : Nat}

theorem cb_setFalse (v : Fin d → Bool) (i : Fin d) : ∀ k,
    countTrueBelow (setFalse v i) k + (if i.val < k ∧ v i = true then 1 else 0) = countTrueBelow v k := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    show ((if h : k < d then (if setFalse v i ⟨k, h⟩ then 1 else 0) else 0) + countTrueBelow (setFalse v i) k) + _ =
      (if h : k < d then (if v ⟨k, h⟩ then 1 else 0) else 0) + countTrueBelow v k
    generalize countTrueBelow (setFalse v i) k = A at ih ⊢
    generalize countTrueBelow v k = Bc at ih ⊢
    by_cases hk : k < d
    · rw [dif_pos hk, dif_pos hk]
      by_cases he : (⟨k, hk⟩ : Fin d) = i
      · have hi : i.val = k := by rw [← he]
        have e1 : setFalse v i ⟨k, hk⟩ = false := by unfold setFalse; rw [if_pos he]
        have h6 : (if setFalse v i ⟨k, hk⟩ = true then 1 else 0) = 0 := by rw [e1]; rfl
        have h4 : (if i.val < k ∧ v i = true then 1 else 0) = 0 := if_neg (by omega)
        rw [h6]; rw [h4] at ih
        by_cases hv : v i = true
        · have h3 : (if i.val < k + 1 ∧ v i = true then 1 else 0) = 1 := if_pos ⟨by omega, hv⟩
          have h5 : (if v ⟨k, hk⟩ = true then 1 else 0) = 1 := by rw [he, if_pos hv]
          rw [h3, h5]; omega
        · have h3 : (if i.val < k + 1 ∧ v i = true then 1 else 0) = 0 := if_neg (fun h => hv h.2)
          have h5 : (if v ⟨k, hk⟩ = true then 1 else 0) = 0 := by rw [he, if_neg hv]
          rw [h3, h5]; omega
      · have e1 : setFalse v i ⟨k, hk⟩ = v ⟨k, hk⟩ := by unfold setFalse; rw [if_neg he]
        rw [e1]
        have hne : i.val ≠ k := fun h => he (Fin.ext h.symm)
        have h3 : (if i.val < k + 1 ∧ v i = true then 1 else 0) = (if i.val < k ∧ v i = true then 1 else 0) := by
          by_cases hc : i.val < k ∧ v i = true
          · rw [if_pos hc, if_pos ⟨by omega, hc.2⟩]
          · rw [if_neg hc, if_neg (fun h => hc ⟨by omega, h.2⟩)]
        rw [h3]; omega
    · rw [dif_neg hk, dif_neg hk]
      have := i.isLt
      have h3 : (if i.val < k + 1 ∧ v i = true then 1 else 0) = (if i.val < k ∧ v i = true then 1 else 0) := by
        by_cases hc : i.val < k ∧ v i = true
        · rw [if_pos hc, if_pos ⟨by omega, hc.2⟩]
        · rw [if_neg hc, if_neg (fun h => hc ⟨by omega, h.2⟩)]
      rw [h3]; omega

theorem bw_setFalse (v : Fin d → Bool) (i : Fin d) (hv : v i = true) :
    bitWeight (setFalse v i) + 1 = bitWeight v := by
  have := cb_setFalse v i d
  rw [if_pos ⟨i.isLt, hv⟩] at this
  exact this

theorem cb_mono (v : Fin d → Bool) : ∀ a b, a ≤ b → countTrueBelow v a ≤ countTrueBelow v b := by
  intro a b hab
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hab) with h | h
    · have := ih (by omega)
      show _ ≤ _ + countTrueBelow v b; omega
    · subst h; exact Nat.le_refl _

theorem cb_strict (v : Fin d → Bool) (i : Fin d) (hv : v i = true) (b : Nat) (hb : i.val < b) :
    countTrueBelow v i.val + 1 ≤ countTrueBelow v b := by
  have h1 : countTrueBelow v (i.val + 1) = 1 + countTrueBelow v i.val := by
    show (if h : i.val < d then (if v ⟨i.val, h⟩ then 1 else 0) else 0) + _ = _
    rw [dif_pos i.isLt]
    have : (⟨i.val, i.isLt⟩ : Fin d) = i := rfl
    rw [this, if_pos hv]
  have h2 := cb_mono v (i.val + 1) b hb
  omega

theorem setFalse_comm (v : Fin d → Bool) (i j : Fin d) : setFalse (setFalse v i) j = setFalse (setFalse v j) i := by
  funext k; unfold setFalse
  by_cases h1 : k = j <;> by_cases h2 : k = i <;> simp [h1, h2]

end CNT
end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

section SGN
variable {A : AssocRing} (M : LeftMod A)

theorem m_neg_neg (x : M.M) : M.neg (M.neg x) = x := (m_neg_unique M (M.neg x) x (M.add_left_neg x)).symm

theorem m_neg_zero : M.neg M.zero = M.zero := (m_neg_unique M M.zero M.zero (m_add_zero M _)).symm

theorem m_neg_add (x y : M.M) : M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply Eq.symm; apply m_neg_unique
  rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc, M.add_comm y, M.add_left_neg,
    m_add_zero, M.add_comm, M.add_left_neg]

theorem as_zero (n : Nat) : applySign M n M.zero = M.zero := by
  unfold applySign; split
  · rfl
  · exact m_neg_zero M

theorem as_succ (n : Nat) (x : M.M) : applySign M (n + 1) x = M.neg (applySign M n x) := by
  unfold applySign
  by_cases h : n % 2 = 0
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h, m_neg_neg]

theorem as_smul (r : A.R) (n : Nat) (x : M.M) : M.smul r (applySign M n x) = applySign M n (M.smul r x) := by
  unfold applySign; split
  · rfl
  · exact m_smul_neg M r x

theorem as_neg (n : Nat) (x : M.M) : applySign M n (M.neg x) = M.neg (applySign M n x) := by
  unfold applySign; split <;> rfl

theorem as_comm (n m : Nat) (x : M.M) : applySign M n (applySign M m x) = applySign M m (applySign M n x) := by
  unfold applySign
  by_cases h1 : n % 2 = 0 <;> by_cases h2 : m % 2 = 0 <;> simp [h1, h2]

theorem as_add (n : Nat) (x y : M.M) : applySign M n (M.add x y) = M.add (applySign M n x) (applySign M n y) := by
  unfold applySign; split
  · rfl
  · exact m_neg_add M x y

variable {d : Nat}

theorem sm_congr (f g : Fin d → M.M) (h : ∀ i, f i = g i) : ∀ k, sumMod M f k = sumMod M g k := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    show (if h : k < d then M.add (sumMod M f k) (f ⟨k, h⟩) else sumMod M f k) =
      (if h : k < d then M.add (sumMod M g k) (g ⟨k, h⟩) else sumMod M g k)
    by_cases hk : k < d
    · rw [dif_pos hk, dif_pos hk, ih, h]
    · rw [dif_neg hk, dif_neg hk, ih]

theorem sm_zero (f : Fin d → M.M) (h : ∀ i, f i = M.zero) : ∀ k, sumMod M f k = M.zero := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    show (if h : k < d then M.add (sumMod M f k) (f ⟨k, h⟩) else sumMod M f k) = M.zero
    by_cases hk : k < d
    · rw [dif_pos hk, ih, h, M.zero_add]
    · rw [dif_neg hk, ih]

theorem sm_add (f g : Fin d → M.M) : ∀ k, sumMod M (fun i => M.add (f i) (g i)) k = M.add (sumMod M f k) (sumMod M g k) := by
  intro k; induction k with
  | zero => exact (M.zero_add M.zero).symm
  | succ k ih =>
    show (if h : k < d then M.add (sumMod M _ k) (M.add (f ⟨k, h⟩) (g ⟨k, h⟩)) else sumMod M _ k) =
      M.add (if h : k < d then M.add (sumMod M f k) (f ⟨k, h⟩) else sumMod M f k)
        (if h : k < d then M.add (sumMod M g k) (g ⟨k, h⟩) else sumMod M g k)
    by_cases hk : k < d
    · rw [dif_pos hk, dif_pos hk, dif_pos hk, ih]
      rw [M.add_assoc, M.add_assoc, ← M.add_assoc (sumMod M g k), M.add_comm (sumMod M g k) (f _), M.add_assoc]
    · rw [dif_neg hk, dif_neg hk, dif_neg hk, ih]

theorem sm_map (φ : M.M → M.M) (hz : φ M.zero = M.zero) (ha : ∀ x y, φ (M.add x y) = M.add (φ x) (φ y))
    (f : Fin d → M.M) : ∀ k, φ (sumMod M f k) = sumMod M (fun i => φ (f i)) k := by
  intro k; induction k with
  | zero => exact hz
  | succ k ih =>
    show φ (if h : k < d then M.add (sumMod M f k) (f ⟨k, h⟩) else sumMod M f k) =
      (if h : k < d then M.add (sumMod M _ k) (φ (f ⟨k, h⟩)) else sumMod M _ k)
    by_cases hk : k < d
    · rw [dif_pos hk, dif_pos hk, ha, ih]
    · rw [dif_neg hk, dif_neg hk, ih]

theorem sm_double (F : Fin d → Fin d → M.M) (hd : ∀ i, F i i = M.zero)
    (ha : ∀ i j, M.add (F i j) (F j i) = M.zero) :
    ∀ n, n ≤ d → sumMod M (fun i => sumMod M (fun j => F i j) n) n = M.zero := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hnd : n < d := hn
    show (if h : n < d then M.add (sumMod M (fun i => sumMod M (fun j => F i j) (n + 1)) n)
      (sumMod M (fun j => F ⟨n, h⟩ j) (n + 1)) else _) = M.zero
    rw [dif_pos hnd]
    have e1 : ∀ i : Fin d, sumMod M (fun j => F i j) (n + 1) = M.add (sumMod M (fun j => F i j) n) (F i ⟨n, hnd⟩) := by
      intro i; show (if h : n < d then _ else _) = _; rw [dif_pos hnd]
    rw [sm_congr M _ _ e1 n, sm_add M, ih (by omega), M.zero_add, e1, hd, m_add_zero]
    rw [← sm_add M]
    exact sm_zero M _ (fun i => by rw [M.add_comm]; exact ha _ _) n

end SGN
end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

section DSQ
variable {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (p : Nat) (ω : DRForm S M p) (v : Fin d → Bool)

def Fd (i j : Fin d) : M.M :=
  if v i then applySign M (countTrueBelow v i.val) (M.smul (S.deriv i)
    (if setFalse v i j then applySign M (countTrueBelow (setFalse v i) j.val)
      (M.smul (S.deriv j) (ω.coeff (setFalse (setFalse v i) j))) else M.zero)) else M.zero

theorem sf_self (i : Fin d) : setFalse v i i = false := by unfold setFalse; rw [if_pos rfl]
theorem sf_ne (i j : Fin d) (h : j ≠ i) : setFalse v i j = v j := by unfold setFalse; rw [if_neg h]

theorem Fd_diag (i : Fin d) : Fd S M p ω v i i = M.zero := by
  unfold Fd
  rw [sf_self]
  by_cases hv : v i = true
  · rw [if_pos hv, if_neg (by decide), m_smul_zero, as_zero]
  · rw [if_neg hv]

theorem smul_comm_d (i j : Fin d) (x : M.M) :
    M.smul (S.deriv j) (M.smul (S.deriv i) x) = M.smul (S.deriv i) (M.smul (S.deriv j) x) := by
  rw [← M.mul_smul, ← M.mul_smul, S.deriv_comm]

theorem Fd_pair (i j : Fin d) (hij : i.val < j.val) :
    M.add (Fd S M p ω v i j) (Fd S M p ω v j i) = M.zero := by
  have hne : j ≠ i := fun h => by rw [h] at hij; exact Nat.lt_irrefl _ hij
  have hne' : i ≠ j := fun h => hne h.symm
  unfold Fd
  rw [sf_ne v i j hne, sf_ne v j i hne']
  by_cases hvi : v i = true <;> by_cases hvj : v j = true
  · rw [if_pos hvi, if_pos hvj, if_pos hvj, if_pos hvi]
    have c1 := cb_setFalse v i j.val
    rw [if_pos ⟨hij, hvi⟩] at c1
    have c2 := cb_setFalse v j i.val
    rw [if_neg (fun h => Nat.lt_asymm hij h.1), Nat.add_zero] at c2
    have c3 := cb_strict v i hvi j.val hij
    rw [c2, setFalse_comm v j i]
    generalize countTrueBelow v i.val = a at *
    generalize hb : countTrueBelow (setFalse v i) j.val = b' at *
    have hbj : countTrueBelow v j.val = b' + 1 := by omega
    rw [hbj, as_smul, as_smul, smul_comm_d, as_succ, as_comm M (b') a]
    rw [M.add_comm, M.add_left_neg]
  · rw [if_pos hvi, if_neg hvj, if_neg (by simpa using hvj), m_smul_zero, as_zero, M.zero_add]
  · rw [if_neg hvi, if_pos hvj, if_neg (by simpa using hvi), m_smul_zero, as_zero, M.zero_add]
  · rw [if_neg hvi, if_neg hvj, M.zero_add]

theorem Fd_anti (i j : Fin d) : M.add (Fd S M p ω v i j) (Fd S M p ω v j i) = M.zero := by
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact Fd_pair S M p ω v i j h
  · have : i = j := Fin.ext h
    subst this; rw [Fd_diag, M.zero_add]
  · rw [M.add_comm]; exact Fd_pair S M p ω v j i h

end DSQ

theorem dr_ext {d : Nat} {S : RelDiffSys d} {M : LeftMod S.DX} {q : Nat} (a b : DRForm S M q)
    (h : ∀ v, a.coeff v = b.coeff v) : a = b := by
  cases a; cases b; congr 1; funext v; exact h v

theorem d_sq {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (p : Nat) (ω : DRForm S M p) :
    dDRFun S M (p + 1) (dDRFun S M p ω) = drZero S M (p + 2) := by
  apply dr_ext; intro v
  show (if bitWeight v = p + 1 + 1 then sumMod M (fun i => if v i then applySign M (countTrueBelow v i.val)
    (M.smul (S.deriv i) ((dDRFun S M p ω).coeff (setFalse v i))) else M.zero) d else M.zero) = M.zero
  by_cases hw : bitWeight v = p + 1 + 1
  · rw [if_pos hw]
    have hG : ∀ i, (if v i then applySign M (countTrueBelow v i.val)
        (M.smul (S.deriv i) ((dDRFun S M p ω).coeff (setFalse v i))) else M.zero) =
        sumMod M (fun j => Fd S M p ω v i j) d := by
      intro i
      by_cases hv : v i = true
      · rw [if_pos hv]
        have hb : bitWeight (setFalse v i) = p + 1 := by have := bw_setFalse v i hv; omega
        show applySign M _ (M.smul _ (if bitWeight (setFalse v i) = p + 1 then sumMod M _ d else M.zero)) = _
        rw [if_pos hb, sm_map M (M.smul (S.deriv i)) (m_smul_zero M _) (M.smul_add _) _ d,
          sm_map M (applySign M _) (as_zero M _) (as_add M _) _ d]
        apply sm_congr; intro j
        unfold Fd; rw [if_pos hv]
      · rw [if_neg hv]; symm; apply sm_zero; intro j
        unfold Fd; rw [if_neg hv]
    rw [sm_congr M _ _ hG d]
    exact sm_double M (Fd S M p ω v) (Fd_diag S M p ω v) (Fd_anti S M p ω v) d (Nat.le_refl d)
  · rw [if_neg hw]

end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

section DLIN
variable {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX)

theorem d_add (k : Nat) (ω1 ω2 : DRForm S M k) :
    dDRFun S M k ((drMod S M k).add ω1 ω2) = (drMod S M (k + 1)).add (dDRFun S M k ω1) (dDRFun S M k ω2) := by
  apply dr_ext; intro v
  show (if bitWeight v = k + 1 then sumMod M (fun i => if v i then applySign M (countTrueBelow v i.val)
      (M.smul (S.deriv i) (M.add (ω1.coeff (setFalse v i)) (ω2.coeff (setFalse v i)))) else M.zero) d else M.zero) =
    M.add (if bitWeight v = k + 1 then sumMod M (fun i => if v i then applySign M (countTrueBelow v i.val)
      (M.smul (S.deriv i) (ω1.coeff (setFalse v i))) else M.zero) d else M.zero)
      (if bitWeight v = k + 1 then sumMod M (fun i => if v i then applySign M (countTrueBelow v i.val)
      (M.smul (S.deriv i) (ω2.coeff (setFalse v i))) else M.zero) d else M.zero)
  by_cases hw : bitWeight v = k + 1
  · rw [if_pos hw, if_pos hw, if_pos hw, ← sm_add]
    apply sm_congr; intro i
    by_cases hv : v i = true
    · rw [if_pos hv, if_pos hv, if_pos hv, M.smul_add, as_add]
    · rw [if_neg hv, if_neg hv, if_neg hv, M.zero_add]
  · rw [if_neg hw, if_neg hw, if_neg hw, M.zero_add]

theorem d_smul (k : Nat) (r : S.DY.R) (ω : DRForm S M k) :
    dDRFun S M k ((drMod S M k).smul r ω) = (drMod S M (k + 1)).smul r (dDRFun S M k ω) := by
  apply dr_ext; intro v
  show (if bitWeight v = k + 1 then sumMod M (fun i => if v i then applySign M (countTrueBelow v i.val)
      (M.smul (S.deriv i) (M.smul (S.incl.toFun r) (ω.coeff (setFalse v i)))) else M.zero) d else M.zero) =
    M.smul (S.incl.toFun r) (if bitWeight v = k + 1 then sumMod M (fun i => if v i then applySign M (countTrueBelow v i.val)
      (M.smul (S.deriv i) (ω.coeff (setFalse v i))) else M.zero) d else M.zero)
  by_cases hw : bitWeight v = k + 1
  · rw [if_pos hw, if_pos hw, sm_map M (M.smul (S.incl.toFun r)) (m_smul_zero M _) (M.smul_add _) _ d]
    apply sm_congr; intro i
    by_cases hv : v i = true
    · rw [if_pos hv, if_pos hv, as_smul, ← M.mul_smul, ← M.mul_smul, S.deriv_incl_comm]
    · rw [if_neg hv, if_neg hv, m_smul_zero]
  · rw [if_neg hw, if_neg hw, m_smul_zero]

theorem d_zero (k : Nat) : dDRFun S M k (drZero S M k) = drZero S M (k + 1) := by
  have h := d_add S M k (drZero S M k) (drZero S M k)
  have e : (drMod S M k).add (drZero S M k) (drZero S M k) = drZero S M k := (drMod S M k).zero_add _
  rw [e] at h
  exact m_cancel (drMod S M (k + 1)) (h.symm.trans ((drMod S M (k + 1)).zero_add _).symm)

theorem d_neg (k : Nat) (ω : DRForm S M k) :
    dDRFun S M k ((drMod S M k).neg ω) = (drMod S M (k + 1)).neg (dDRFun S M k ω) := by
  apply m_neg_unique (drMod S M (k + 1))
  have h1 := d_add S M k ω ((drMod S M k).neg ω)
  have h2 : (drMod S M k).add ω ((drMod S M k).neg ω) = (drMod S M k).zero :=
    ((drMod S M k).add_comm _ _).trans ((drMod S M k).add_left_neg ω)
  rw [h2] at h1
  exact h1.symm.trans (d_zero S M k)

theorem rel_of_eq (k : Nat) (a b : DRCycle S M k) (h : a.val = b.val) : DRBoundaryRel S M k a b := by
  cases k with
  | zero => exact h
  | succ j =>
    refine ⟨drZero S M j, ?_⟩
    exact (congrArg (fun x => (drMod S M (j + 1)).add x ((drMod S M (j + 1)).neg b.val)) h).trans
      (((drMod S M (j + 1)).add_comm _ _).trans (((drMod S M (j + 1)).add_left_neg _).trans (d_zero S M j).symm))

end DLIN
end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

section GM
variable {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (k : Nat)

theorem ga1 {A : AssocRing} (N : LeftMod A) (x x' y : N.M) :
    N.add (N.add x y) (N.neg (N.add x' y)) = N.add x (N.neg x') := by
  rw [m_neg_add, N.add_assoc, ← N.add_assoc y, N.add_comm y (N.neg x'), N.add_assoc, N.add_comm y, N.add_left_neg,
    m_add_zero]

def cAdd (a b : DRCycle S M k) : DRCycle S M k :=
  ⟨(drMod S M k).add a.val b.val, (d_add S M k a.val b.val).trans (by
    rw [a.2, b.2]; exact (drMod S M (k + 1)).zero_add _)⟩

def cNeg (a : DRCycle S M k) : DRCycle S M k :=
  ⟨(drMod S M k).neg a.val, (d_neg S M k a.val).trans (by rw [a.2]; exact m_neg_zero (drMod S M (k + 1)))⟩

def cSmul (r : S.DY.R) (a : DRCycle S M k) : DRCycle S M k :=
  ⟨(drMod S M k).smul r a.val, (d_smul S M k r a.val).trans (by rw [a.2]; exact m_smul_zero (drMod S M (k + 1)) r)⟩

def cZero : DRCycle S M k := ⟨drZero S M k, d_zero S M k⟩

theorem rel_add_left (a a' b : DRCycle S M k) (h : DRBoundaryRel S M k a a') :
    DRBoundaryRel S M k (cAdd S M k a b) (cAdd S M k a' b) := by
  cases k with
  | zero => exact congrArg (fun x => (drMod S M 0).add x b.val) h
  | succ j =>
    obtain ⟨η, hη⟩ := h
    exact ⟨η, (ga1 (drMod S M (j + 1)) a.val a'.val b.val).trans hη⟩

theorem rel_add_right (a b b' : DRCycle S M k) (h : DRBoundaryRel S M k b b') :
    DRBoundaryRel S M k (cAdd S M k a b) (cAdd S M k a b') := by
  cases k with
  | zero => exact congrArg (fun x => (drMod S M 0).add a.val x) h
  | succ j =>
    obtain ⟨η, hη⟩ := h
    refine ⟨η, Eq.trans ?_ hη⟩
    show (drMod S M (j + 1)).add ((drMod S M (j + 1)).add a.val b.val) ((drMod S M (j + 1)).neg ((drMod S M (j + 1)).add a.val b'.val)) = _
    rw [(drMod S M (j + 1)).add_comm a.val b.val, (drMod S M (j + 1)).add_comm a.val b'.val]
    exact ga1 (drMod S M (j + 1)) b.val b'.val a.val

theorem rel_neg (a a' : DRCycle S M k) (h : DRBoundaryRel S M k a a') :
    DRBoundaryRel S M k (cNeg S M k a) (cNeg S M k a') := by
  cases k with
  | zero => exact congrArg (fun x => (drMod S M 0).neg x) h
  | succ j =>
    obtain ⟨η, hη⟩ := h
    refine ⟨(drMod S M j).neg η, ?_⟩
    rw [d_neg, ← hη]
    show (drMod S M (j + 1)).add ((drMod S M (j + 1)).neg a.val) ((drMod S M (j + 1)).neg ((drMod S M (j + 1)).neg a'.val)) =
      (drMod S M (j + 1)).neg ((drMod S M (j + 1)).add a.val ((drMod S M (j + 1)).neg a'.val))
    exact (m_neg_add (drMod S M (j + 1)) a.val ((drMod S M (j + 1)).neg a'.val)).symm

theorem rel_smul (r : S.DY.R) (a a' : DRCycle S M k) (h : DRBoundaryRel S M k a a') :
    DRBoundaryRel S M k (cSmul S M k r a) (cSmul S M k r a') := by
  cases k with
  | zero => exact congrArg (fun x => (drMod S M 0).smul r x) h
  | succ j =>
    obtain ⟨η, hη⟩ := h
    refine ⟨(drMod S M j).smul r η, ?_⟩
    rw [d_smul, ← hη]
    show (drMod S M (j + 1)).add ((drMod S M (j + 1)).smul r a.val) ((drMod S M (j + 1)).neg ((drMod S M (j + 1)).smul r a'.val)) =
      (drMod S M (j + 1)).smul r ((drMod S M (j + 1)).add a.val ((drMod S M (j + 1)).neg a'.val))
    exact (((drMod S M (j + 1)).smul_add r a.val ((drMod S M (j + 1)).neg a'.val)).trans
      (congrArg ((drMod S M (j + 1)).add ((drMod S M (j + 1)).smul r a.val)) (m_smul_neg (drMod S M (j + 1)) r a'.val))).symm

def qAdd : drCohomCarrier S M k → drCohomCarrier S M k → drCohomCarrier S M k :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk _ (cAdd S M k a b))
      (fun b b' h => Quot.sound (rel_add_right S M k a b b' h)))
    (fun a a' h => by
      funext y
      induction y using Quot.ind with | _ b =>
      exact Quot.sound (rel_add_left S M k a a' b h))

def qNeg : drCohomCarrier S M k → drCohomCarrier S M k :=
  Quot.lift (fun a => Quot.mk _ (cNeg S M k a)) (fun a a' h => Quot.sound (rel_neg S M k a a' h))

def qSmul (r : S.DY.R) : drCohomCarrier S M k → drCohomCarrier S M k :=
  Quot.lift (fun a => Quot.mk _ (cSmul S M k r a)) (fun a a' h => Quot.sound (rel_smul S M k r a a' h))

theorem qeq (a b : DRCycle S M k) (h : a.val = b.val) :
    (Quot.mk _ a : drCohomCarrier S M k) = Quot.mk _ b := Quot.sound (rel_of_eq S M k a b h)

def gmMod : LeftMod S.DY where
  M := drCohomCarrier S M k
  zero := Quot.mk _ (cZero S M k)
  add := qAdd S M k
  neg := qNeg S M k
  smul := qSmul S M k
  add_assoc x y z := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact qeq S M k _ _ ((drMod S M k).add_assoc a.val b.val c.val)
  zero_add x := by
    induction x using Quot.ind with | _ a =>
    exact qeq S M k _ _ ((drMod S M k).zero_add a.val)
  add_comm x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact qeq S M k _ _ ((drMod S M k).add_comm a.val b.val)
  add_left_neg x := by
    induction x using Quot.ind with | _ a =>
    exact qeq S M k _ _ ((drMod S M k).add_left_neg a.val)
  smul_add r x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact qeq S M k _ _ ((drMod S M k).smul_add r a.val b.val)
  add_smul r s x := by
    induction x using Quot.ind with | _ a =>
    exact qeq S M k _ _ ((drMod S M k).add_smul r s a.val)
  mul_smul r s x := by
    induction x using Quot.ind with | _ a =>
    exact qeq S M k _ _ ((drMod S M k).mul_smul r s a.val)
  one_smul x := by
    induction x using Quot.ind with | _ a =>
    exact qeq S M k _ _ ((drMod S M k).one_smul a.val)

theorem gm_exists : ∃ H : LeftMod S.DY, IsGaussManinCohom S M k H :=
  ⟨gmMod S M k, fun x => x, fun x => x, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

end GM

theorem part2 : ∀ (d : Nat) (S : RelDiffSys d) (M : LeftMod S.DX) (k : Nat),
      (∀ ω : DRForm S M k, dDRFun S M (k + 1) (dDRFun S M k ω) = drZero S M (k + 2)) ∧
      (∀ ω1 ω2 : DRForm S M k,
        dDRFun S M k ((drMod S M k).add ω1 ω2) =
          (drMod S M (k + 1)).add (dDRFun S M k ω1) (dDRFun S M k ω2)) ∧
      (∀ (r : S.DY.R) (ω : DRForm S M k),
        dDRFun S M k ((drMod S M k).smul r ω) =
          (drMod S M (k + 1)).smul r (dDRFun S M k ω)) ∧
      (∃ H : LeftMod S.DY, IsGaussManinCohom S M k H) :=
  fun _ S M k => ⟨d_sq S M k, d_add S M k, d_smul S M k, gm_exists S M k⟩

end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

section RG
variable (R : AssocRing)

theorem r_add_zero (a : R.R) : R.add a R.zero = a := by rw [R.add_comm, R.zero_add]
theorem r_cancel {a b c : R.R} (h : R.add a c = R.add b c) : a = b := by
  have h2 := congrArg (fun z => R.add z (R.neg c)) h
  simp only [R.add_assoc] at h2
  rw [R.add_comm c (R.neg c), R.add_left_neg, r_add_zero, r_add_zero] at h2
  exact h2
theorem r_neg_unique (a b : R.R) (h : R.add a b = R.zero) : b = R.neg a := by
  calc b = R.add (R.add (R.neg a) a) b := by rw [R.add_left_neg, R.zero_add]
    _ = R.neg a := by rw [R.add_assoc, h, r_add_zero]
theorem r_mul_zero (a : R.R) : R.mul a R.zero = R.zero := by
  apply r_cancel R (c := R.mul a R.zero); rw [← R.left_distrib, R.zero_add, R.zero_add]
theorem r_zero_mul (a : R.R) : R.mul R.zero a = R.zero := by
  apply r_cancel R (c := R.mul R.zero a); rw [← R.right_distrib, R.zero_add, R.zero_add]
theorem r_mul_neg (a b : R.R) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply r_neg_unique; rw [← R.left_distrib, R.add_comm, R.add_left_neg, r_mul_zero]
theorem r_neg_mul (a b : R.R) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply r_neg_unique; rw [← R.right_distrib, R.add_comm, R.add_left_neg, r_zero_mul]
theorem r_neg_add (x y : R.R) : R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  apply Eq.symm; apply r_neg_unique
  rw [R.add_assoc, ← R.add_assoc y, R.add_comm y (R.neg x), R.add_assoc, R.add_comm y, R.add_left_neg,
    r_add_zero, R.add_comm, R.add_left_neg]
theorem r_neg_neg (x : R.R) : R.neg (R.neg x) = x := (r_neg_unique R (R.neg x) x (R.add_left_neg x)).symm
theorem r_sub_self (x : R.R) : R.add x (R.neg x) = R.zero := by rw [R.add_comm, R.add_left_neg]

variable {d : Nat}

theorem sr_congr (f g : Fin d → R.R) (h : ∀ i, f i = g i) : ∀ k, sumRing R f k = sumRing R g k := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    show (if h : k < d then R.add (sumRing R f k) (f ⟨k, h⟩) else sumRing R f k) =
      (if h : k < d then R.add (sumRing R g k) (g ⟨k, h⟩) else sumRing R g k)
    by_cases hk : k < d
    · rw [dif_pos hk, dif_pos hk, ih, h]
    · rw [dif_neg hk, dif_neg hk, ih]

theorem sr_add (f g : Fin d → R.R) : ∀ k, sumRing R (fun i => R.add (f i) (g i)) k = R.add (sumRing R f k) (sumRing R g k) := by
  intro k; induction k with
  | zero => exact (R.zero_add R.zero).symm
  | succ k ih =>
    show (if h : k < d then R.add (sumRing R _ k) (R.add (f ⟨k, h⟩) (g ⟨k, h⟩)) else sumRing R _ k) =
      R.add (if h : k < d then R.add (sumRing R f k) (f ⟨k, h⟩) else sumRing R f k)
        (if h : k < d then R.add (sumRing R g k) (g ⟨k, h⟩) else sumRing R g k)
    by_cases hk : k < d
    · rw [dif_pos hk, dif_pos hk, dif_pos hk, ih]
      rw [R.add_assoc, R.add_assoc, ← R.add_assoc (sumRing R g k), R.add_comm (sumRing R g k) (f _), R.add_assoc]
    · rw [dif_neg hk, dif_neg hk, dif_neg hk, ih]

theorem sr_map (φ : R.R → R.R) (hz : φ R.zero = R.zero) (ha : ∀ x y, φ (R.add x y) = R.add (φ x) (φ y))
    (f : Fin d → R.R) : ∀ k, φ (sumRing R f k) = sumRing R (fun i => φ (f i)) k := by
  intro k; induction k with
  | zero => exact hz
  | succ k ih =>
    show φ (if h : k < d then R.add (sumRing R f k) (f ⟨k, h⟩) else sumRing R f k) =
      (if h : k < d then R.add (sumRing R _ k) (φ (f ⟨k, h⟩)) else sumRing R _ k)
    by_cases hk : k < d
    · rw [dif_pos hk, dif_pos hk, ha, ih]
    · rw [dif_neg hk, dif_neg hk, ih]

theorem sr_zero (f : Fin d → R.R) (h : ∀ i, f i = R.zero) : ∀ k, sumRing R f k = R.zero := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    show (if h : k < d then R.add (sumRing R f k) (f ⟨k, h⟩) else sumRing R f k) = R.zero
    by_cases hk : k < d
    · rw [dif_pos hk, ih, h, R.zero_add]
    · rw [dif_neg hk, ih]

end RG

section TB
variable {d : Nat} (S : RelDiffSys d)

theorem I_zero : InRelLeftIdeal S S.DX.zero :=
  ⟨fun _ => S.DX.zero, (sr_zero S.DX _ (fun i => r_zero_mul S.DX _) d).symm⟩

theorem I_add (x y : S.DX.R) (hx : InRelLeftIdeal S x) (hy : InRelLeftIdeal S y) : InRelLeftIdeal S (S.DX.add x y) := by
  obtain ⟨c, rfl⟩ := hx; obtain ⟨c', rfl⟩ := hy
  refine ⟨fun i => S.DX.add (c i) (c' i), ?_⟩
  rw [← sr_add]; apply sr_congr; intro i; exact (S.DX.right_distrib _ _ _).symm

theorem I_lmul (r x : S.DX.R) (hx : InRelLeftIdeal S x) : InRelLeftIdeal S (S.DX.mul r x) := by
  obtain ⟨c, rfl⟩ := hx
  refine ⟨fun i => S.DX.mul r (c i), ?_⟩
  rw [sr_map S.DX (S.DX.mul r) (r_mul_zero _ r) (S.DX.left_distrib r)]
  apply sr_congr; intro i; exact (S.DX.mul_assoc _ _ _).symm

theorem I_neg (x : S.DX.R) (hx : InRelLeftIdeal S x) : InRelLeftIdeal S (S.DX.neg x) := by
  have := I_lmul S (S.DX.neg S.DX.one) x hx
  rw [r_neg_mul, S.DX.one_mul] at this; exact this

theorem I_rmul (x : S.DX.R) (p : S.DY.R) (hx : InRelLeftIdeal S x) : InRelLeftIdeal S (S.DX.mul x (S.incl.toFun p)) := by
  obtain ⟨c, rfl⟩ := hx
  refine ⟨fun i => S.DX.mul (c i) (S.incl.toFun p), ?_⟩
  rw [sr_map S.DX (fun z => S.DX.mul z (S.incl.toFun p)) (r_zero_mul _ _) (fun a b => S.DX.right_distrib a b _)]
  apply sr_congr; intro i
  show S.DX.mul (S.DX.mul (c i) (S.deriv i)) (S.incl.toFun p) = S.DX.mul (S.DX.mul (c i) (S.incl.toFun p)) (S.deriv i)
  rw [S.DX.mul_assoc, S.deriv_incl_comm, ← S.DX.mul_assoc]

theorem tr_refl (a : S.DX.R) : TransferRel S a a := by
  unfold TransferRel; rw [r_sub_self]; exact I_zero S

theorem tr_symm (a b : S.DX.R) (h : TransferRel S a b) : TransferRel S b a := by
  unfold TransferRel at *
  have := I_neg S _ h
  rw [r_neg_add, r_neg_neg, S.DX.add_comm] at this; exact this

theorem tr_trans (a b c : S.DX.R) (h1 : TransferRel S a b) (h2 : TransferRel S b c) : TransferRel S a c := by
  unfold TransferRel at *
  have := I_add S _ _ h1 h2
  rw [S.DX.add_assoc, ← S.DX.add_assoc (S.DX.neg b), S.DX.add_left_neg, S.DX.zero_add] at this; exact this

end TB
end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

section TB2
variable {d : Nat} (S : RelDiffSys d)

abbrev TQ := Quot (TransferRel S)

theorem rga1 (x x' y : S.DX.R) : S.DX.add (S.DX.add x y) (S.DX.neg (S.DX.add x' y)) = S.DX.add x (S.DX.neg x') := by
  rw [r_neg_add, S.DX.add_assoc, ← S.DX.add_assoc y, S.DX.add_comm y (S.DX.neg x'), S.DX.add_assoc, S.DX.add_comm y,
    S.DX.add_left_neg, r_add_zero]

theorem tq_eq (a b : S.DX.R) (h : a = b) : (Quot.mk _ a : TQ S) = Quot.mk _ b := by rw [h]

def tqAdd : TQ S → TQ S → TQ S :=
  Quot.lift (fun a => Quot.lift (fun b => (Quot.mk _ (S.DX.add a b) : TQ S))
      (fun b b' h => Quot.sound (by
        unfold TransferRel at *
        rw [S.DX.add_comm a b, S.DX.add_comm a b', rga1]
        exact h)))
    (fun a a' h => by
      funext y; induction y using Quot.ind with | _ b =>
      apply Quot.sound
      unfold TransferRel at *
      rw [rga1]
      exact h)

def tqNeg : TQ S → TQ S :=
  Quot.lift (fun a => (Quot.mk _ (S.DX.neg a) : TQ S)) (fun a a' h => Quot.sound (by
    unfold TransferRel at *
    have := I_neg S _ h
    rw [r_neg_add] at this; exact this))

def tqL (r : S.DX.R) : TQ S → TQ S :=
  Quot.lift (fun a => (Quot.mk _ (S.DX.mul r a) : TQ S)) (fun a a' h => Quot.sound (by
    unfold TransferRel at *
    have := I_lmul S r _ h
    rw [S.DX.left_distrib, r_mul_neg] at this; exact this))

def tqR (p : S.DY.R) : TQ S → TQ S :=
  Quot.lift (fun a => (Quot.mk _ (S.DX.mul a (S.incl.toFun p)) : TQ S)) (fun a a' h => Quot.sound (by
    unfold TransferRel at *
    have := I_rmul S _ p h
    rw [S.DX.right_distrib, r_neg_mul] at this; exact this))

def transB : Bimod S.DX S.DY where
  B := TQ S
  zero := Quot.mk _ S.DX.zero
  add := tqAdd S
  neg := tqNeg S
  lsmul := tqL S
  rsmul x p := tqR S p x
  add_assoc x y z := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact tq_eq S _ _ (S.DX.add_assoc a b c)
  zero_add x := by induction x using Quot.ind with | _ a => exact tq_eq S _ _ (S.DX.zero_add a)
  add_comm x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact tq_eq S _ _ (S.DX.add_comm a b)
  add_left_neg x := by induction x using Quot.ind with | _ a => exact tq_eq S _ _ (S.DX.add_left_neg a)
  lsmul_add r x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact tq_eq S _ _ (S.DX.left_distrib r a b)
  add_lsmul r1 r2 x := by induction x using Quot.ind with | _ a => exact tq_eq S _ _ (S.DX.right_distrib r1 r2 a)
  mul_lsmul r1 r2 x := by induction x using Quot.ind with | _ a => exact tq_eq S _ _ (S.DX.mul_assoc r1 r2 a)
  one_lsmul x := by induction x using Quot.ind with | _ a => exact tq_eq S _ _ (S.DX.one_mul a)
  rsmul_add x y s := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact tq_eq S _ _ (S.DX.right_distrib a b _)
  add_rsmul x s1 s2 := by
    induction x using Quot.ind with | _ a =>
    exact tq_eq S _ _ (by rw [S.incl.map_add, S.DX.left_distrib])
  rsmul_mul x s1 s2 := by
    induction x using Quot.ind with | _ a =>
    exact tq_eq S _ _ (by rw [S.incl.map_mul, S.DX.mul_assoc])
  rsmul_one x := by
    induction x using Quot.ind with | _ a =>
    exact tq_eq S _ _ (by rw [S.incl.map_one, S.DX.mul_one])
  lr_comm r x s := by
    induction x using Quot.ind with | _ a =>
    exact tq_eq S _ _ (S.DX.mul_assoc r a _).symm

theorem tq_exact (a b : S.DX.R) (h : (Quot.mk _ a : TQ S) = Quot.mk _ b) : TransferRel S a b := by
  let P : TQ S → Prop := Quot.lift (fun x => TransferRel S a x) (fun x y hxy => propext
    ⟨fun h1 => tr_trans S _ _ _ h1 hxy, fun h1 => tr_trans S _ _ _ h1 (tr_symm S _ _ hxy)⟩)
  have h1 : P (Quot.mk _ a) := tr_refl S a
  rw [h] at h1; exact h1

end TB2
end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

section SING
variable {d : Nat}

theorem sm_single {A : AssocRing} (M : LeftMod A) (f : Fin d → M.M) (i : Fin d) (h : ∀ j, j ≠ i → f j = M.zero) :
    ∀ k, sumMod M f k = if i.val < k then f i else M.zero := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    show (if h : k < d then M.add (sumMod M f k) (f ⟨k, h⟩) else sumMod M f k) = _
    rw [ih]
    by_cases hk : k < d
    · rw [dif_pos hk]
      by_cases hki : k = i.val
      · have : (⟨k, hk⟩ : Fin d) = i := Fin.ext hki
        rw [this, if_neg (by omega), if_pos (by omega), M.zero_add]
      · rw [h ⟨k, hk⟩ (fun e => hki (congrArg Fin.val e)), m_add_zero]
        by_cases hik : i.val < k
        · rw [if_pos hik, if_pos (by omega)]
        · rw [if_neg hik, if_neg (by omega)]
    · rw [dif_neg hk]
      have := i.isLt
      by_cases hik : i.val < k
      · rw [if_pos hik, if_pos (by omega)]
      · rw [if_neg hik, if_neg (by omega)]

theorem sr_single (R : AssocRing) (f : Fin d → R.R) (i : Fin d) (h : ∀ j, j ≠ i → f j = R.zero) :
    ∀ k, sumRing R f k = if i.val < k then f i else R.zero := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    show (if h : k < d then R.add (sumRing R f k) (f ⟨k, h⟩) else sumRing R f k) = _
    rw [ih]
    by_cases hk : k < d
    · rw [dif_pos hk]
      by_cases hki : k = i.val
      · have : (⟨k, hk⟩ : Fin d) = i := Fin.ext hki
        rw [this, if_neg (by omega), if_pos (by omega), R.zero_add]
      · rw [h ⟨k, hk⟩ (fun e => hki (congrArg Fin.val e)), r_add_zero]
        by_cases hik : i.val < k
        · rw [if_pos hik, if_pos (by omega)]
        · rw [if_neg hik, if_neg (by omega)]
    · rw [dif_neg hk]
      have := i.isLt
      by_cases hik : i.val < k
      · rw [if_pos hik, if_pos (by omega)]
      · rw [if_neg hik, if_neg (by omega)]

def evec (i : Fin d) : Fin d → Bool := fun j => decide (j = i)
def allF : Fin d → Bool := fun _ => false

theorem cb_evec (i : Fin d) : ∀ k, countTrueBelow (evec i) k = if i.val < k then 1 else 0 := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    show (if h : k < d then (if evec i ⟨k, h⟩ then 1 else 0) else 0) + countTrueBelow (evec i) k = _
    rw [ih]
    by_cases hk : k < d
    · rw [dif_pos hk]
      by_cases hki : k = i.val
      · have : evec i ⟨k, hk⟩ = true := by unfold evec; simp [hki]
        rw [if_pos this, if_neg (by omega), if_pos (by omega)]
      · have : evec i ⟨k, hk⟩ = false := by
          unfold evec; simp only [decide_eq_false_iff_not]; exact fun e => hki (congrArg Fin.val e)
        rw [this]
        show 0 + (if i.val < k then 1 else 0) = _
        by_cases hik : i.val < k
        · rw [if_pos hik, if_pos (by omega)]
        · rw [if_neg hik, if_neg (by omega)]
    · rw [dif_neg hk]
      have := i.isLt
      by_cases hik : i.val < k
      · rw [if_pos hik, if_pos (by omega)]
      · rw [if_neg hik, if_neg (by omega)]

theorem cb_zero_all (v : Fin d → Bool) : ∀ k, countTrueBelow v k = 0 → ∀ j : Fin d, j.val < k → v j = false := by
  intro k; induction k with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro h j hj
    have h' : (if h : k < d then (if v ⟨k, h⟩ then 1 else 0) else 0) + countTrueBelow v k = 0 := h
    by_cases hjk : j.val = k
    · have hk : k < d := hjk ▸ j.isLt
      rw [dif_pos hk] at h'
      have : (⟨k, hk⟩ : Fin d) = j := Fin.ext hjk.symm
      rw [this] at h'
      cases hv : v j
      · rfl
      · rw [hv] at h'; simp at h'
    · exact ih (by omega) j (by omega)

theorem bw0 (v : Fin d → Bool) (h : bitWeight v = 0) : v = allF := by
  funext j; exact cb_zero_all v d h j j.isLt

theorem bw_allF : bitWeight (allF : Fin d → Bool) = 0 := by
  unfold bitWeight
  suffices ∀ k, countTrueBelow (allF : Fin d → Bool) k = 0 from this d
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    show (if h : k < d then (if allF ⟨k, h⟩ then 1 else 0) else 0) + countTrueBelow allF k = 0
    rw [ih]; by_cases hk : k < d
    · rw [dif_pos hk]; rfl
    · rw [dif_neg hk]

theorem sf_evec (i : Fin d) : setFalse (evec i) i = allF := by
  funext j; unfold setFalse evec allF
  by_cases h : j = i
  · rw [if_pos h]
  · rw [if_neg h]; simp [h]

end SING
end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

section H0
variable {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX)

theorem m_zero_smul (x : M.M) : M.smul S.DX.zero x = M.zero := by
  apply m_cancel M (c := M.smul S.DX.zero x)
  rw [← M.add_smul, S.DX.zero_add, M.zero_add]

theorem smul_sum (f : Fin d → S.DX.R) (m : M.M) : ∀ k, M.smul (sumRing S.DX f k) m = sumMod M (fun i => M.smul (f i) m) k := by
  intro k; induction k with
  | zero => exact m_zero_smul S M m
  | succ k ih =>
    show M.smul (if h : k < d then S.DX.add (sumRing S.DX f k) (f ⟨k, h⟩) else sumRing S.DX f k) m =
      (if h : k < d then M.add (sumMod M _ k) (M.smul (f ⟨k, h⟩) m) else sumMod M _ k)
    by_cases hk : k < d
    · rw [dif_pos hk, dif_pos hk, M.add_smul, ih]
    · rw [dif_neg hk, dif_neg hk, ih]

theorem deriv_in_I (i : Fin d) : TransferRel S (S.deriv i) S.DX.zero := by
  refine ⟨fun j => if j = i then S.DX.one else S.DX.zero, ?_⟩
  rw [sr_single S.DX _ i (fun j hj => by dsimp only; rw [if_neg hj, r_zero_mul]) d, if_pos i.isLt]
  dsimp only
  rw [if_pos rfl, S.DX.one_mul]
  have : S.DX.neg S.DX.zero = S.DX.zero := (r_neg_unique S.DX S.DX.zero S.DX.zero (r_add_zero _ _)).symm
  rw [this, r_add_zero]

/-- the cycle condition for degree-0 cycles -/
theorem cyc0_kill (z : DRCycle S M 0) (i : Fin d) : M.smul (S.deriv i) (z.val.coeff allF) = M.zero := by
  have h := congrArg (fun ω : DRForm S M (0 + 1) => ω.coeff (evec i)) z.2
  change (if bitWeight (evec i) = 0 + 1 then sumMod M (fun j => if evec i j then applySign M (countTrueBelow (evec i) j.val)
      (M.smul (S.deriv j) (z.val.coeff (setFalse (evec i) j))) else M.zero) d else M.zero) = M.zero at h
  have hb : bitWeight (evec i) = 0 + 1 := by unfold bitWeight; rw [cb_evec, if_pos i.isLt]
  rw [if_pos hb, sm_single M _ i (fun j hj => by
    have : evec i j = false := by unfold evec; simp only [decide_eq_false_iff_not]; exact hj
    rw [if_neg (by rw [this]; decide)]) d, if_pos i.isLt] at h
  have hi : evec i i = true := by unfold evec; simp
  rw [if_pos hi, cb_evec, if_neg (Nat.lt_irrefl _), sf_evec] at h
  exact h

def homOf (z : DRCycle S M 0) : LeftModHom S.DX (transB S).toLeftMod M where
  toFun := Quot.lift (fun x => M.smul x (z.val.coeff allF)) (fun x x' h => by
    obtain ⟨c, hc⟩ := h
    have e : M.smul (S.DX.add x (S.DX.neg x')) (z.val.coeff allF) = M.zero := by
      rw [hc, smul_sum, sm_zero M _ (fun j => by rw [M.mul_smul, cyc0_kill, m_smul_zero])]
    rw [M.add_smul] at e
    have e2 : M.smul (S.DX.neg x') (z.val.coeff allF) = M.neg (M.smul x' (z.val.coeff allF)) := by
      apply m_neg_unique; rw [← M.add_smul, r_sub_self, m_zero_smul]
    rw [e2] at e
    have := congrArg (fun w => M.add w (M.smul x' (z.val.coeff allF))) e
    simp only [M.add_assoc, M.add_left_neg, m_add_zero, M.zero_add] at this
    exact this)
  map_add x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact M.add_smul a b _
  map_smul r x := by
    induction x using Quot.ind with | _ a =>
    exact M.mul_smul r a _

def cyc0 (φ : LeftModHom S.DX (transB S).toLeftMod M) : DRCycle S M 0 :=
  ⟨⟨fun v => if bitWeight v = 0 then φ.toFun (Quot.mk _ S.DX.one) else M.zero, fun v hv => by
      show (if bitWeight v = 0 then _ else M.zero) = M.zero
      rw [if_neg hv]⟩, by
    apply dr_ext; intro v
    show (if bitWeight v = 0 + 1 then sumMod M (fun i => if v i then applySign M (countTrueBelow v i.val)
      (M.smul (S.deriv i) (if bitWeight (setFalse v i) = 0 then φ.toFun (Quot.mk _ S.DX.one) else M.zero)) else M.zero) d
      else M.zero) = M.zero
    by_cases hw : bitWeight v = 0 + 1
    · rw [if_pos hw]
      apply sm_zero; intro i
      by_cases hv : v i = true
      · rw [if_pos hv]
        have hb : bitWeight (setFalse v i) = 0 := by have := bw_setFalse v i hv; omega
        rw [if_pos hb]
        have k1 : M.smul (S.deriv i) (φ.toFun (Quot.mk _ S.DX.one)) = M.zero := by
          have e1 := φ.map_smul (S.deriv i) (Quot.mk (TransferRel S) S.DX.one)
          have e2 : (transB S).toLeftMod.smul (S.deriv i) (Quot.mk (TransferRel S) S.DX.one) = (transB S).toLeftMod.zero := by
            show (Quot.mk _ (S.DX.mul (S.deriv i) S.DX.one) : TQ S) = Quot.mk _ S.DX.zero
            rw [S.DX.mul_one]; exact Quot.sound (deriv_in_I S i)
          rw [e2, hom_zero] at e1; exact e1.symm
        rw [k1, as_zero]
      · rw [if_neg hv]
    · rw [if_neg hw]⟩

theorem part3H0 : IsGaussManinCohom S M 0 (rightAdjoint S.DX S.DY (transB S) M) := by
  refine ⟨fun φ => Quot.mk _ (cyc0 S M φ),
    Quot.lift (fun z => homOf S M z) (fun z z' h => by
      apply lmh_ext; intro x
      induction x using Quot.ind with | _ a =>
      show M.smul a (z.val.coeff allF) = M.smul a (z'.val.coeff allF)
      have h' : z.val = z'.val := h
      rw [h']), fun (φ : LeftModHom S.DX (transB S).toLeftMod M) => ?_, fun y => ?_, fun _ => ?_, fun r z1 z2 _ _ => ⟨?_, ?_⟩⟩
  · apply lmh_ext; intro x
    induction x using Quot.ind with | _ a =>
    show M.smul a (if bitWeight (allF : Fin d → Bool) = 0 then φ.toFun (Quot.mk _ S.DX.one) else M.zero) = φ.toFun (Quot.mk _ a)
    rw [if_pos bw_allF]
    have e1 := φ.map_smul a (Quot.mk (TransferRel S) S.DX.one)
    have e2 : (transB S).toLeftMod.smul a (Quot.mk (TransferRel S) S.DX.one) = Quot.mk (TransferRel S) a := by
      show (Quot.mk _ (S.DX.mul a S.DX.one) : TQ S) = _
      rw [S.DX.mul_one]
    rw [e2] at e1; exact e1.symm
  · induction y using Quot.ind with | _ z =>
    apply Quot.sound
    show (cyc0 S M (homOf S M z)).val = z.val
    apply dr_ext; intro v
    show (if bitWeight v = 0 then M.smul S.DX.one (z.val.coeff allF) else M.zero) = z.val.coeff v
    by_cases hv : bitWeight v = 0
    · rw [if_pos hv, M.one_smul, bw0 v hv]
    · rw [if_neg hv, z.val.support v hv]
  · apply lmh_ext; intro x
    induction x using Quot.ind with | _ a =>
    exact m_smul_zero M a
  · apply lmh_ext; intro x
    induction x using Quot.ind with | _ a =>
    exact (M.smul_add a _ _).symm
  · apply lmh_ext; intro x
    induction x using Quot.ind with | _ a =>
    show M.smul (S.DX.mul a (S.incl.toFun r)) (z1.val.coeff allF) = M.smul a (M.smul (S.incl.toFun r) (z1.val.coeff allF))
    exact M.mul_smul _ _ _

end H0
end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

section TOP
variable {d : Nat}

def allT : Fin d → Bool := fun _ => true

theorem cb_le (v : Fin d → Bool) : ∀ k, countTrueBelow v k ≤ k := by
  intro k; induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    show (if h : k < d then (if v ⟨k, h⟩ then 1 else 0) else 0) + countTrueBelow v k ≤ k + 1
    have : (if h : k < d then (if v ⟨k, h⟩ = true then 1 else 0) else 0) ≤ 1 := by
      split
      · split <;> omega
      · omega
    omega

theorem cb_allT : ∀ k, k ≤ d → countTrueBelow (allT : Fin d → Bool) k = k := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    show (if h : k < d then (if allT ⟨k, h⟩ then 1 else 0) else 0) + countTrueBelow allT k = k + 1
    rw [dif_pos (by omega), ih (by omega)]; show 1 + k = k + 1; omega

theorem bw_allT : bitWeight (allT : Fin d → Bool) = d := cb_allT d (Nat.le_refl d)

theorem cb_full (v : Fin d → Bool) : ∀ k, k ≤ d → countTrueBelow v k = k → ∀ j : Fin d, j.val < k → v j = true := by
  intro k; induction k with
  | zero => intro _ _ j hj; omega
  | succ k ih =>
    intro hk h j hj
    have h' : (if h : k < d then (if v ⟨k, h⟩ then 1 else 0) else 0) + countTrueBelow v k = k + 1 := h
    rw [dif_pos (by omega)] at h'
    have hle := cb_le v k
    by_cases hv : v ⟨k, by omega⟩ = true
    · rw [if_pos hv] at h'
      by_cases hjk : j.val = k
      · have : j = ⟨k, by omega⟩ := Fin.ext hjk
        rw [this]; exact hv
      · exact ih (by omega) (by omega) j (by omega)
    · rw [if_neg hv] at h'; omega

theorem bwd (v : Fin d → Bool) (h : bitWeight v = d) : v = allT := by
  funext j; exact cb_full v d (Nat.le_refl d) h j j.isLt

theorem bw_le (v : Fin d → Bool) : bitWeight v ≤ d := cb_le v d

theorem as_as {A : AssocRing} (M : LeftMod A) (n : Nat) (x : M.M) : applySign M n (applySign M n x) = x := by
  unfold applySign; split
  · rfl
  · exact m_neg_neg M x

end TOP

section FS
variable {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX)

theorem D_zero : InDerivIm S M M.zero := ⟨fun _ => M.zero, (sm_zero M _ (fun _ => m_smul_zero M _) d).symm⟩

theorem D_add (x y : M.M) (hx : InDerivIm S M x) (hy : InDerivIm S M y) : InDerivIm S M (M.add x y) := by
  obtain ⟨c, rfl⟩ := hx; obtain ⟨c', rfl⟩ := hy
  refine ⟨fun i => M.add (c i) (c' i), ?_⟩
  rw [← sm_add]; apply sm_congr; intro i; exact (M.smul_add _ _ _).symm

theorem D_neg (x : M.M) (hx : InDerivIm S M x) : InDerivIm S M (M.neg x) := by
  obtain ⟨c, rfl⟩ := hx
  refine ⟨fun i => M.neg (c i), ?_⟩
  rw [sm_map M (M.neg) (m_neg_zero M) (m_neg_add M)]
  apply sm_congr; intro i; exact (m_smul_neg M _ _).symm

theorem D_smul (p : S.DY.R) (x : M.M) (hx : InDerivIm S M x) : InDerivIm S M (M.smul (S.incl.toFun p) x) := by
  obtain ⟨c, rfl⟩ := hx
  refine ⟨fun i => M.smul (S.incl.toFun p) (c i), ?_⟩
  rw [sm_map M (M.smul (S.incl.toFun p)) (m_smul_zero M _) (M.smul_add _)]
  apply sm_congr; intro i
  show M.smul (S.incl.toFun p) (M.smul (S.deriv i) (c i)) = M.smul (S.deriv i) (M.smul (S.incl.toFun p) (c i))
  rw [← M.mul_smul, ← M.mul_smul, S.deriv_incl_comm]

theorem cr_refl (a : M.M) : CoinvarRel S M a a := by
  unfold CoinvarRel; rw [M.add_comm, M.add_left_neg]; exact D_zero S M

theorem cr_symm (a b : M.M) (h : CoinvarRel S M a b) : CoinvarRel S M b a := by
  unfold CoinvarRel at *
  have := D_neg S M _ h
  rw [m_neg_add, m_neg_neg, M.add_comm] at this; exact this

theorem cr_trans (a b c : M.M) (h1 : CoinvarRel S M a b) (h2 : CoinvarRel S M b c) : CoinvarRel S M a c := by
  unfold CoinvarRel at *
  have := D_add S M _ _ h1 h2
  rw [M.add_assoc, ← M.add_assoc (M.neg b), M.add_left_neg, M.zero_add] at this; exact this

abbrev CQ := Quot (CoinvarRel S M)

theorem cq_eq (a b : M.M) (h : a = b) : (Quot.mk _ a : CQ S M) = Quot.mk _ b := by rw [h]

theorem cga1 (x x' y : M.M) : M.add (M.add x y) (M.neg (M.add x' y)) = M.add x (M.neg x') := ga1 M x x' y

def cqAdd : CQ S M → CQ S M → CQ S M :=
  Quot.lift (fun a => Quot.lift (fun b => (Quot.mk _ (M.add a b) : CQ S M))
      (fun b b' h => Quot.sound (by
        unfold CoinvarRel at *
        rw [M.add_comm a b, M.add_comm a b', cga1]; exact h)))
    (fun a a' h => by
      funext y; induction y using Quot.ind with | _ b =>
      apply Quot.sound; unfold CoinvarRel at *; rw [cga1]; exact h)

def cqNeg : CQ S M → CQ S M :=
  Quot.lift (fun a => (Quot.mk _ (M.neg a) : CQ S M)) (fun a a' h => Quot.sound (by
    unfold CoinvarRel at *
    have := D_neg S M _ h
    rw [m_neg_add] at this; exact this))

def cqSmul (p : S.DY.R) : CQ S M → CQ S M :=
  Quot.lift (fun a => (Quot.mk _ (M.smul (S.incl.toFun p) a) : CQ S M)) (fun a a' h => Quot.sound (by
    unfold CoinvarRel at *
    have := D_smul S M p _ h
    rw [M.smul_add, m_smul_neg] at this; exact this))

def fSharp : LeftMod S.DY where
  M := CQ S M
  zero := Quot.mk _ M.zero
  add := cqAdd S M
  neg := cqNeg S M
  smul := cqSmul S M
  add_assoc x y z := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact cq_eq S M _ _ (M.add_assoc a b c)
  zero_add x := by induction x using Quot.ind with | _ a => exact cq_eq S M _ _ (M.zero_add a)
  add_comm x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact cq_eq S M _ _ (M.add_comm a b)
  add_left_neg x := by induction x using Quot.ind with | _ a => exact cq_eq S M _ _ (M.add_left_neg a)
  smul_add r x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact cq_eq S M _ _ (M.smul_add _ a b)
  add_smul r s x := by
    induction x using Quot.ind with | _ a => exact cq_eq S M _ _ (by rw [S.incl.map_add, M.add_smul])
  mul_smul r s x := by
    induction x using Quot.ind with | _ a => exact cq_eq S M _ _ (by rw [S.incl.map_mul, M.mul_smul])
  one_smul x := by
    induction x using Quot.ind with | _ a => exact cq_eq S M _ _ (by rw [S.incl.map_one, M.one_smul])

theorem cq_exact (a b : M.M) (h : (Quot.mk _ a : CQ S M) = Quot.mk _ b) : CoinvarRel S M a b := by
  let P : CQ S M → Prop := Quot.lift (fun x => CoinvarRel S M a x) (fun x y hxy => propext
    ⟨fun h1 => cr_trans S M _ _ _ h1 hxy, fun h1 => cr_trans S M _ _ _ h1 (cr_symm S M _ _ hxy)⟩)
  have h1 : P (Quot.mk _ a) := cr_refl S M a
  rw [h] at h1; exact h1

end FS
end OMA.S_mo_373694.P
namespace OMA.S_mo_373694.P
open OMA.S_mo_373694

def topCyc {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (m : M.M) : DRCycle S M d :=
  ⟨⟨fun v => if bitWeight v = d then m else M.zero, fun v hv => by
      show (if bitWeight v = d then m else M.zero) = M.zero
      rw [if_neg hv]⟩, by
    apply dr_ext; intro v
    show (if bitWeight v = d + 1 then _ else M.zero) = M.zero
    rw [if_neg (by have := bw_le v; omega)]⟩

theorem m_eq_of_sub {A : AssocRing} (M : LeftMod A) (x y : M.M) (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h2 := congrArg (fun w => M.add w y) h
  simp only [M.add_assoc, M.add_left_neg, m_add_zero, M.zero_add] at h2
  exact h2

theorem L1zero (S : RelDiffSys 0) (M : LeftMod S.DX) (m m' : M.M) (h : CoinvarRel S M m m') :
    DRBoundaryRel S M 0 (topCyc S M m) (topCyc S M m') := by
  obtain ⟨c, hc⟩ := h
  have : m = m' := m_eq_of_sub M m m' hc
  subst this; rfl

theorem L1succ (j : Nat) (S : RelDiffSys (j + 1)) (M : LeftMod S.DX) (m m' : M.M) (h : CoinvarRel S M m m') :
    DRBoundaryRel S M (j + 1) (topCyc S M m) (topCyc S M m') := by
  obtain ⟨c, hc⟩ := h
  let η : DRForm S M j := ⟨fun v => if bitWeight v = j then
      sumMod M (fun i => if v i then M.zero else applySign M i.val (c i)) (j + 1) else M.zero, fun v hv => by
    show (if bitWeight v = j then _ else M.zero) = M.zero
    rw [if_neg hv]⟩
  refine ⟨η, ?_⟩
  apply dr_ext; intro v
  show M.add (if bitWeight v = j + 1 then m else M.zero) (M.neg (if bitWeight v = j + 1 then m' else M.zero)) =
    (if bitWeight v = j + 1 then sumMod M (fun i => if v i then applySign M (countTrueBelow v i.val)
      (M.smul (S.deriv i) (η.coeff (setFalse v i))) else M.zero) (j + 1) else M.zero)
  by_cases hw : bitWeight v = j + 1
  · rw [if_pos hw, if_pos hw, if_pos hw, hc]
    have hv := bwd v hw
    subst hv
    apply sm_congr; intro i
    have hT : (allT : Fin (j + 1) → Bool) i = true := rfl
    rw [if_pos hT, cb_allT i.val (Nat.le_of_lt i.isLt)]
    have hb : bitWeight (setFalse allT i) = j := by have := bw_setFalse allT i hT; omega
    show _ = applySign M i.val (M.smul (S.deriv i) (if bitWeight (setFalse allT i) = j then
      sumMod M (fun k => if setFalse allT i k then M.zero else applySign M k.val (c k)) (j + 1) else M.zero))
    rw [if_pos hb, sm_single M _ i (fun k hk => by rw [sf_ne _ i k hk]; rfl) (j + 1), if_pos i.isLt, sf_self]
    show M.smul (S.deriv i) (c i) = applySign M i.val (M.smul (S.deriv i) (applySign M i.val (c i)))
    rw [as_smul, as_as]
  · rw [if_neg hw, if_neg hw, if_neg hw, m_neg_zero, M.zero_add]

theorem L1 : ∀ {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (m m' : M.M), CoinvarRel S M m m' →
    DRBoundaryRel S M d (topCyc S M m) (topCyc S M m')
  | 0, S, M, m, m', h => L1zero S M m m' h
  | j + 1, S, M, m, m', h => L1succ j S M m m' h

theorem L2succ (j : Nat) (S : RelDiffSys (j + 1)) (M : LeftMod S.DX) (z z' : DRCycle S M (j + 1))
    (h : DRBoundaryRel S M (j + 1) z z') : CoinvarRel S M (z.val.coeff allT) (z'.val.coeff allT) := by
  obtain ⟨η, hη⟩ := h
  have h2 := congrArg (fun ω : DRForm S M (j + 1) => ω.coeff allT) hη
  change M.add (z.val.coeff allT) (M.neg (z'.val.coeff allT)) =
    (if bitWeight (allT : Fin (j + 1) → Bool) = j + 1 then sumMod M (fun i => if (allT : Fin (j + 1) → Bool) i then
      applySign M (countTrueBelow (allT : Fin (j + 1) → Bool) i.val)
      (M.smul (S.deriv i) (η.coeff (setFalse allT i))) else M.zero) (j + 1) else M.zero) at h2
  rw [if_pos bw_allT] at h2
  refine ⟨fun i => applySign M i.val (η.coeff (setFalse allT i)), h2.trans ?_⟩
  apply sm_congr; intro i
  have hT : (allT : Fin (j + 1) → Bool) i = true := rfl
  rw [if_pos hT, cb_allT i.val (Nat.le_of_lt i.isLt), as_smul]

theorem L2 : ∀ {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (z z' : DRCycle S M d),
    DRBoundaryRel S M d z z' → CoinvarRel S M (z.val.coeff allT) (z'.val.coeff allT)
  | 0, S, M, z, z', h => by
    have h' : z.val = z'.val := h
    rw [h']; exact cr_refl S M _
  | j + 1, S, M, z, z', h => L2succ j S M z z' h

section P3
variable {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX)

theorem part3Hd : IsGaussManinCohom S M d (fSharp S M) := by
  refine ⟨Quot.lift (fun m => Quot.mk _ (topCyc S M m)) (fun m m' h => Quot.sound (L1 S M m m' h)),
    Quot.lift (fun z => (Quot.mk _ (z.val.coeff allT) : CQ S M)) (fun z z' h => Quot.sound (L2 S M z z' h)),
    fun x => ?_, fun y => ?_, fun _ => rfl, fun r z1 z2 _ _ => ⟨rfl, rfl⟩⟩
  · induction x using Quot.ind with | _ m =>
    show (Quot.mk _ (if bitWeight (allT : Fin d → Bool) = d then m else M.zero) : CQ S M) = Quot.mk _ m
    rw [if_pos bw_allT]
  · induction y using Quot.ind with | _ z =>
    apply Quot.sound
    apply rel_of_eq
    apply dr_ext; intro v
    show (if bitWeight v = d then z.val.coeff allT else M.zero) = z.val.coeff v
    by_cases hv : bitWeight v = d
    · rw [if_pos hv, bwd v hv]
    · rw [if_neg hv, z.val.support v hv]

def idIso (N : LeftMod S.DY) : LeftModIso S.DY N N :=
  ⟨⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

theorem gmShift (k : Nat) (hk : k ≤ d) :
    ∃ (toGM : drCohomCarrier S M k → gmCohomCarrier S M ((k : Int) - (d : Int)))
      (ofGM : gmCohomCarrier S M ((k : Int) - (d : Int)) → drCohomCarrier S M k),
      (∀ x, ofGM (toGM x) = x) ∧ (∀ y, toGM (ofGM y) = y) := by
  have h : gmDegree d ((k : Int) - (d : Int)) = some k := by
    unfold gmDegree; rw [if_pos (by omega)]; congr 1; omega
  unfold gmCohomCarrier; rw [h]
  exact ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

end P3

theorem part3 : ∀ (d : Nat) (S : RelDiffSys d) (M : LeftMod S.DX),
      ∃ (B : Bimod S.DX S.DY)
        (qB : S.DX.R → B.B)
        (H0 Hd Fsharp : LeftMod S.DY),
        (∀ r1 r2, qB r1 = qB r2 ↔ TransferRel S r1 r2) ∧
        (∀ r x, B.lsmul r (qB x) = qB (S.DX.mul r x)) ∧
        (∀ x p, B.rsmul (qB x) p = qB (S.DX.mul x (S.incl.toFun p))) ∧
        IsGaussManinCohom S M 0 H0 ∧
        IsGaussManinCohom S M d Hd ∧
        (∃ qF : M.M → Fsharp.M,
          (∀ m1 m2, qF m1 = qF m2 ↔ CoinvarRel S M m1 m2) ∧
          (∀ m1 m2, Fsharp.add (qF m1) (qF m2) = qF (M.add m1 m2)) ∧
          (∀ p m, Fsharp.smul p (qF m) = qF (M.smul (S.incl.toFun p) m))) ∧
        Nonempty (LeftModIso S.DY (rightAdjoint S.DX S.DY B M) H0) ∧
        Nonempty (LeftModIso S.DY Fsharp Hd) ∧
        (∀ k : Nat, k ≤ d →
          ∃ (toGM : drCohomCarrier S M k → gmCohomCarrier S M ((k : Int) - (d : Int)))
            (ofGM : gmCohomCarrier S M ((k : Int) - (d : Int)) → drCohomCarrier S M k),
            (∀ x, ofGM (toGM x) = x) ∧ (∀ y, toGM (ofGM y) = y)) :=
  fun _ S M => ⟨transB S, fun r => Quot.mk _ r, rightAdjoint S.DX S.DY (transB S) M, fSharp S M, fSharp S M,
    fun r1 r2 => ⟨tq_exact S r1 r2, Quot.sound⟩, fun _ _ => rfl, fun _ _ => rfl, part3H0 S M, part3Hd S M,
    ⟨fun m => Quot.mk _ m, fun m1 m2 => ⟨cq_exact S M m1 m2, Quot.sound⟩, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨idIso S _⟩, ⟨idIso S _⟩, gmShift S M⟩

theorem main' : type_of% @OMA.S_mo_373694.main :=
  ⟨fun R S B N M => part1a R S B N M, fun R S B M1 M2 M3 u v hu huv => part1b R S B M1 M2 M3 u v hu huv,
   part2, part3, ⟨part4a.1, part4a.2, part4b⟩⟩

end OMA.S_mo_373694.P

theorem OMA.solution : type_of% @OMA.S_mo_373694.main := OMA.S_mo_373694.P.main'
