import OMAStatements.S_mo_269864


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section F
variable (F : CharZeroField.{u})

theorem f_add_neg (a : F.Carrier) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

theorem f_add_zero (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem f_mul_one (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem f_right_distrib (a b c : F.Carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c, F.mul_comm c]

theorem f_mul_zero (a : F.Carrier) : F.mul a F.zero = F.zero := by
  have h1 := F.left_distrib a F.zero F.zero
  rw [F.zero_add] at h1
  have h2 := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h1
  rw [f_add_neg F, F.add_assoc, f_add_neg F, f_add_zero] at h2
  exact h2.symm

theorem f_zero_mul (a : F.Carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

theorem f_neg_add_cancel (a : F.Carrier) : F.add (F.neg a) a = F.zero := F.add_left_neg a

theorem f_neg_zero : F.neg F.zero = F.zero := by
  have h := f_add_neg F F.zero
  rwa [F.zero_add] at h

theorem f_neg_neg (a : F.Carrier) : F.neg (F.neg a) = a := by
  have h1 := f_add_neg F (F.neg a)
  have h2 : F.add (F.add a (F.neg a)) (F.neg (F.neg a)) = F.add F.zero a := by
    rw [F.add_assoc, h1, f_add_zero, F.zero_add]
  rwa [f_add_neg F, F.zero_add, F.zero_add] at h2

theorem f_mul_neg (a b : F.Carrier) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a (F.neg b)) (F.mul a b) = F.zero := by
    rw [← F.left_distrib, f_neg_add_cancel, f_mul_zero]
  have h2 : F.add (F.add (F.mul a (F.neg b)) (F.mul a b)) (F.neg (F.mul a b)) =
      F.add F.zero (F.neg (F.mul a b)) := by rw [h]
  rwa [F.add_assoc, f_add_neg F, f_add_zero, F.zero_add] at h2

def natC : Nat → F.Carrier
  | 0 => F.zero
  | n + 1 => F.add (natC n) F.one

def intC : Int → F.Carrier
  | Int.ofNat n => natC F n
  | Int.negSucc n => F.neg (natC F (n + 1))

def npowC (a : F.Carrier) : Nat → F.Carrier
  | 0 => F.one
  | n + 1 => F.mul (npowC a n) a

instance grindRing : Lean.Grind.CommRing F.Carrier where
  add := F.add
  mul := F.mul
  neg := F.neg
  sub a b := F.add a (F.neg b)
  natCast := ⟨natC F⟩
  ofNat n := ⟨natC F n⟩
  nsmul := ⟨fun n a => F.mul (natC F n) a⟩
  npow := ⟨fun a n => npowC F a n⟩
  intCast := ⟨intC F⟩
  zsmul := ⟨fun i a => F.mul (intC F i) a⟩
  add_zero := f_add_zero F
  add_comm := F.add_comm
  add_assoc := F.add_assoc
  mul_assoc := F.mul_assoc
  mul_one a := by
    show F.mul a (F.add F.zero F.one) = a
    rw [F.zero_add, f_mul_one]
  one_mul a := by
    show F.mul (F.add F.zero F.one) a = a
    rw [F.zero_add, F.one_mul]
  left_distrib := F.left_distrib
  right_distrib := f_right_distrib F
  zero_mul := f_zero_mul F
  mul_zero := f_mul_zero F
  pow_zero a := by
    show F.one = F.add F.zero F.one
    rw [F.zero_add]
  pow_succ _ _ := rfl
  ofNat_succ n := by
    show F.add (natC F n) F.one = F.add (natC F n) (F.add F.zero F.one)
    rw [F.zero_add]
  neg_add_cancel := f_neg_add_cancel F
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    show F.mul (intC F (-i)) a = F.neg (F.mul (intC F i) a)
    rcases i with (_ | n) | n
    · show F.mul F.zero a = F.neg (F.mul F.zero a)
      rw [f_zero_mul, f_neg_zero]
    · show F.mul (F.neg (natC F (n + 1))) a = F.neg (F.mul (natC F (n + 1)) a)
      rw [F.mul_comm, f_mul_neg, F.mul_comm]
    · show F.mul (natC F (n + 1)) a = F.neg (F.mul (F.neg (natC F (n + 1))) a)
      rw [F.mul_comm (F.neg _), f_mul_neg, f_neg_neg, F.mul_comm]
  intCast_neg i := by
    show intC F (-i) = F.neg (intC F i)
    rcases i with (_ | n) | n
    · exact (f_neg_zero F).symm
    · rfl
    · exact (f_neg_neg F _).symm
  mul_comm := F.mul_comm

theorem add_eq (a b : F.Carrier) : F.add a b = a + b := rfl
theorem mul_eq (a b : F.Carrier) : F.mul a b = a * b := rfl
theorem neg_eq (a : F.Carrier) : F.neg a = -a := rfl
theorem zero_eq : F.zero = (0 : F.Carrier) := rfl
theorem one_eq : F.one = (1 : F.Carrier) := by
  show F.one = F.add F.zero F.one
  rw [F.zero_add]

theorem mul_ne_zero' {a b : F.Carrier} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.mul a b ≠ F.zero := by
  intro h
  apply hb
  have h1 := congrArg (fun x => F.mul (F.inv a) x) h
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul, f_mul_zero] at h1
  exact h1


end F

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S
variable (F : CharZeroField.{u})

theorem castNat_eq : ∀ n : Nat, F.castNat n = natC F n
  | 0 => rfl
  | n + 1 => by
    show F.add (F.castNat n) F.one = F.add (natC F n) F.one
    rw [castNat_eq n]

theorem fs_succ (n : Nat) (f : Nat → F.Carrier) :
    fieldSum F (n + 1) f = F.add (fieldSum F n f) (f n) := rfl

theorem fs_zero : ∀ (n : Nat) (f : Nat → F.Carrier), (∀ j, j < n → f j = F.zero) →
    fieldSum F n f = F.zero
  | 0, _, _ => rfl
  | n + 1, f, h => by
    rw [fs_succ, fs_zero n f (fun j hj => h j (by omega)), h n (by omega), F.zero_add]

theorem fs_single : ∀ (n : Nat) (f : Nat → F.Carrier) (k : Nat), k < n →
    (∀ j, j < n → j ≠ k → f j = F.zero) → fieldSum F n f = f k
  | 0, _, _, hk, _ => absurd hk (by omega)
  | n + 1, f, k, hk, h => by
    rw [fs_succ]
    refine Classical.byCases (fun hkn : k = n => ?_) (fun hkn => ?_)
    · subst hkn
      rw [fs_zero F k f (fun j hj => h j (by omega) (by omega)), F.zero_add]
    · rw [fs_single n f k (by omega) (fun j hj hjk => h j (by omega) hjk), h n (by omega) (Ne.symm hkn),
        f_add_zero]

theorem mul_coeff (P Q : Weyl1 F) (a b : Nat) :
    (Weyl1.mul P Q).coeff a b =
      fieldSum F (P.bound + 1) (fun r =>
        fieldSum F (a + 1) (fun a1 =>
          fieldSum F (b + 1) (fun b1 =>
            F.mul (F.castNat (fact r * choose (b1 + r) r * choose (a - a1 + r) r))
              (F.mul (P.coeff a1 (b1 + r)) (Q.coeff (a - a1 + r) (b - b1)))))) := rfl

theorem one_coeff (a b : Nat) :
    (Weyl1.one F).coeff a b = if a = 0 ∧ b = 0 then F.one else F.zero := rfl

theorem one_coeff_ne (a b : Nat) (h : ¬ (a = 0 ∧ b = 0)) : (Weyl1.one F).coeff a b = F.zero := by
  rw [one_coeff, if_neg h]

theorem one_coeff_00 : (Weyl1.one F).coeff 0 0 = F.one := rfl

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem castNat_one : F.castNat 1 = F.one := by
  show F.add F.zero F.one = F.one; rw [F.zero_add]

theorem mul_one_coeff (P : Weyl1 F) (a b : Nat) :
    (Weyl1.mul P (Weyl1.one F)).coeff a b = P.coeff a b := by
  rw [mul_coeff]
  rw [fs_single F _ _ 0 (by omega)]
  · rw [fs_single F _ _ a (by omega)]
    · rw [fs_single F _ _ b (by omega)]
      · rw [Nat.sub_self, Nat.sub_self, Nat.add_zero, Nat.add_zero, one_coeff_00, f_mul_one,
          choose_zero, choose_zero]
        show F.mul (F.castNat 1) _ = _
        rw [castNat_one, F.one_mul]
      · intro j hj hjb
        rw [one_coeff_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
    · intro j hj hja
      apply fs_zero
      intro k hk
      rw [one_coeff_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
  · intro r hr hr0
    apply fs_zero; intro j hj
    apply fs_zero; intro k hk
    rw [one_coeff_ne F _ _ (by omega), f_mul_zero, f_mul_zero]

theorem one_mul_coeff (P : Weyl1 F) (a b : Nat) :
    (Weyl1.mul (Weyl1.one F) P).coeff a b = P.coeff a b := by
  rw [mul_coeff]
  rw [fs_single F _ _ 0 (by show 0 < 1 + 1; omega)]
  · rw [fs_single F _ _ 0 (by omega)]
    · rw [fs_single F _ _ 0 (by omega)]
      · rw [Nat.sub_zero, Nat.sub_zero, Nat.add_zero, Nat.add_zero, one_coeff_00, F.one_mul,
          choose_zero, choose_zero]
        show F.mul (F.castNat 1) _ = _
        rw [castNat_one, F.one_mul]
      · intro j hj hjb
        rw [one_coeff_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
    · intro j hj hja
      apply fs_zero
      intro k hk
      rw [one_coeff_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
  · intro r hr hr0
    apply fs_zero; intro j hj
    apply fs_zero; intro k hk
    rw [one_coeff_ne F _ _ (by omega), f_zero_mul, f_mul_zero]

end S

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S3
variable (F : CharZeroField.{u})

theorem euler_coeff (a b : Nat) :
    (Weyl1.euler F).coeff a b = if a = 1 ∧ b = 1 then F.one else F.zero := rfl

theorem euler_coeff_ne (a b : Nat) (h : ¬ (a = 1 ∧ b = 1)) : (Weyl1.euler F).coeff a b = F.zero := by
  rw [euler_coeff, if_neg h]

theorem tau_coeff (P : Weyl1 F) (a b : Nat) :
    P.tau.coeff a b = fieldSum F (P.bound + 1) (fun r =>
      F.mul (F.mul (F.negOnePow (b + r)) (F.castNat (fact r * choose (a + r) r * choose (b + r) r)))
        (P.coeff (a + r) (b + r))) := rfl

theorem tau_euler_coeff (a b : Nat) :
    (Weyl1.euler F).tau.coeff a b =
      F.neg (F.add ((Weyl1.euler F).coeff a b) ((Weyl1.one F).coeff a b)) := by
  rw [tau_coeff]
  show fieldSum F (2 + 1) _ = _
  refine Classical.byCases (fun h11 : a = 1 ∧ b = 1 => ?_) (fun h11 => ?_)
  · obtain ⟨rfl, rfl⟩ := h11
    rw [fs_single F _ _ 0 (by omega)]
    · show F.mul (F.mul (F.neg F.one) (F.castNat 1)) F.one = F.neg (F.add F.one F.zero)
      rw [castNat_one, f_mul_one, f_mul_one, f_add_zero]
    · intro j hj hj0
      show F.mul _ ((Weyl1.euler F).coeff (1 + j) (1 + j)) = F.zero
      rw [euler_coeff_ne F _ _ (by omega), f_mul_zero]
  · refine Classical.byCases (fun h00 : a = 0 ∧ b = 0 => ?_) (fun h00 => ?_)
    · obtain ⟨rfl, rfl⟩ := h00
      rw [fs_single F _ _ 1 (by omega)]
      · show F.mul (F.mul (F.neg F.one) (F.castNat 1)) F.one = F.neg (F.add F.zero F.one)
        rw [castNat_one, f_mul_one, f_mul_one, F.zero_add]
      · intro j hj hj1
        show F.mul _ ((Weyl1.euler F).coeff (0 + j) (0 + j)) = F.zero
        rw [euler_coeff_ne F _ _ (by omega), f_mul_zero]
    · rw [fs_zero]
      · rw [euler_coeff_ne F _ _ h11, one_coeff_ne F _ _ h00, F.zero_add, f_neg_zero]
      · intro j hj
        rw [euler_coeff_ne F _ _ (by omega), f_mul_zero]

theorem neg_one_mul_coeff (P : Weyl1 F) (a b : Nat) :
    (Weyl1.mul (Weyl1.neg (Weyl1.one F)) P).coeff a b = F.neg (P.coeff a b) := by
  rw [mul_coeff]
  rw [fs_single F _ _ 0 (by show 0 < 1 + 1; omega)]
  · rw [fs_single F _ _ 0 (by omega)]
    · rw [fs_single F _ _ 0 (by omega)]
      · show F.mul (F.castNat (fact 0 * choose (0 + 0) 0 * choose (a - 0 + 0) 0))
          (F.mul (F.neg F.one) (P.coeff (a - 0 + 0) (b - 0))) = _
        rw [Nat.sub_zero, Nat.sub_zero, Nat.add_zero, choose_zero, choose_zero]
        show F.mul (F.castNat 1) _ = _
        rw [castNat_one, F.one_mul, F.mul_comm, f_mul_neg, f_mul_one, Nat.add_zero]
      · intro j hj hjb
        show F.mul _ (F.mul (F.neg ((Weyl1.one F).coeff 0 (j + 0))) _) = _
        rw [one_coeff_ne F _ _ (by omega), f_neg_zero, f_zero_mul, f_mul_zero]
    · intro j hj hja
      apply fs_zero
      intro k hk
      show F.mul _ (F.mul (F.neg ((Weyl1.one F).coeff j (k + 0))) _) = _
      rw [one_coeff_ne F _ _ (by omega), f_neg_zero, f_zero_mul, f_mul_zero]
  · intro r hr hr0
    apply fs_zero; intro j hj
    apply fs_zero; intro k hk
    show F.mul _ (F.mul (F.neg ((Weyl1.one F).coeff j (k + r))) _) = _
    rw [one_coeff_ne F _ _ (by omega), f_neg_zero, f_zero_mul, f_mul_zero]

theorem evalEuler_lin_coeff (c0 c1 : F.Carrier) (a b : Nat) :
    (Weyl1.evalEuler (Poly.linear F c0 c1)).coeff a b =
      F.add (F.add F.zero (F.mul c0 ((Weyl1.one F).coeff a b)))
        (F.mul c1 ((Weyl1.euler F).coeff a b)) := by
  show F.add (F.add F.zero (F.mul c0 ((Weyl1.one F).coeff a b)))
    (F.mul c1 ((Weyl1.mul (Weyl1.euler F) (Weyl1.one F)).coeff a b)) = _
  rw [mul_one_coeff]

theorem zero_inV : (Weyl1.zero F).inV (-1) := fun _ _ h => absurd rfl h

theorem part4 : ∃ (bM bDual : Poly F),
        bM.equiv (Poly.linear F F.zero F.one) ∧
        bDual.equiv (Poly.linear F F.one F.one) ∧
        (Weyl1.euler F).isBFunction bM ∧
        (Weyl1.euler F).tau.isBFunction bDual ∧
        ¬ bM.equiv bDual := by
  refine ⟨Poly.linear F F.zero F.one, Poly.linear F F.one F.one, fun _ => rfl, fun _ => rfl,
    ⟨Weyl1.one F, Weyl1.zero F, zero_inV F, fun a b => ?_⟩,
    ⟨Weyl1.neg (Weyl1.one F), Weyl1.zero F, zero_inV F, fun a b => ?_⟩, fun h => ?_⟩
  · show _ = F.add ((Weyl1.mul (Weyl1.one F) (Weyl1.euler F)).coeff a b) F.zero
    rw [evalEuler_lin_coeff, one_mul_coeff, f_add_zero, f_zero_mul, F.zero_add, F.zero_add,
      F.one_mul]
  · show _ = F.add ((Weyl1.mul (Weyl1.neg (Weyl1.one F)) (Weyl1.euler F).tau).coeff a b) F.zero
    rw [evalEuler_lin_coeff, neg_one_mul_coeff, tau_euler_coeff, f_neg_neg, f_add_zero,
      F.zero_add, F.one_mul, F.one_mul, F.add_comm]
  · have h0 := h 0
    exact F.one_ne_zero h0.symm

end S3

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S4
variable (F : CharZeroField.{u})

theorem X_coeff (a b : Nat) :
    (Weyl1.X F).coeff a b = if a = 1 ∧ b = 0 then F.one else F.zero := rfl

theorem D_coeff (a b : Nat) :
    (Weyl1.D F).coeff a b = if a = 0 ∧ b = 1 then F.one else F.zero := rfl

theorem X_ne (a b : Nat) (h : ¬ (a = 1 ∧ b = 0)) : (Weyl1.X F).coeff a b = F.zero := by
  rw [X_coeff, if_neg h]

theorem D_ne (a b : Nat) (h : ¬ (a = 0 ∧ b = 1)) : (Weyl1.D F).coeff a b = F.zero := by
  rw [D_coeff, if_neg h]

theorem castNat_one' (n : Nat) (h : n = 1) : F.castNat n = F.one := by
  subst h; exact castNat_one F

/-- `D * X = x d + 1`. -/
theorem mulDX_coeff (a b : Nat) :
    (Weyl1.mul (Weyl1.D F) (Weyl1.X F)).coeff a b =
      F.add ((Weyl1.euler F).coeff a b) ((Weyl1.one F).coeff a b) := by
  rw [mul_coeff]
  show fieldSum F (2 + 1) _ = _
  refine Classical.byCases (fun h11 : a = 1 ∧ b = 1 => ?_) (fun h11 => ?_)
  · obtain ⟨rfl, rfl⟩ := h11
    rw [fs_single F _ _ 0 (by omega)]
    · rw [fs_single F _ _ 0 (by omega)]
      · rw [fs_single F _ _ 1 (by omega)]
        · show F.mul (F.castNat (fact 0 * choose (1 + 0) 0 * choose (1 - 0 + 0) 0))
            (F.mul F.one F.one) = F.add F.one F.zero
          rw [castNat_one' F _ (by decide), f_mul_one, f_mul_one, f_add_zero]
        · intro j hj hj1
          rw [D_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
      · intro j hj hj0
        apply fs_zero; intro k hk
        rw [D_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
    · intro r hr hr0
      apply fs_zero; intro j hj
      apply fs_zero; intro k hk
      refine Classical.byCases (fun hd : j = 0 ∧ k + r = 1 => ?_) (fun hd => ?_)
      · rw [X_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
      · rw [D_ne F _ _ hd, f_zero_mul, f_mul_zero]
  · refine Classical.byCases (fun h00 : a = 0 ∧ b = 0 => ?_) (fun h00 => ?_)
    · obtain ⟨rfl, rfl⟩ := h00
      rw [fs_single F _ _ 1 (by omega)]
      · rw [fs_single F _ _ 0 (by omega)]
        · rw [fs_single F _ _ 0 (by omega)]
          · show F.mul (F.castNat (fact 1 * choose (0 + 1) 1 * choose (0 - 0 + 1) 1))
              (F.mul F.one F.one) = F.add F.zero F.one
            rw [castNat_one' F _ (by decide), f_mul_one, f_mul_one, F.zero_add]
          · intro j hj hj0; omega
        · intro j hj hj0; omega
      · intro r hr hr1
        apply fs_zero; intro j hj
        apply fs_zero; intro k hk
        refine Classical.byCases (fun hd : j = 0 ∧ k + r = 1 => ?_) (fun hd => ?_)
        · rw [X_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
        · rw [D_ne F _ _ hd, f_zero_mul, f_mul_zero]
    · rw [fs_zero, euler_coeff_ne F _ _ h11, one_coeff_ne F _ _ h00, F.zero_add]
      intro r hr
      apply fs_zero; intro j hj
      apply fs_zero; intro k hk
      refine Classical.byCases (fun hd : j = 0 ∧ k + r = 1 => ?_) (fun hd => ?_)
      · rw [X_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
      · rw [D_ne F _ _ hd, f_zero_mul, f_mul_zero]

/-- `X * D = x d`. -/
theorem mulXD_coeff (a b : Nat) :
    (Weyl1.mul (Weyl1.X F) (Weyl1.D F)).coeff a b = (Weyl1.euler F).coeff a b := by
  rw [mul_coeff]
  show fieldSum F (2 + 1) _ = _
  refine Classical.byCases (fun h11 : a = 1 ∧ b = 1 => ?_) (fun h11 => ?_)
  · obtain ⟨rfl, rfl⟩ := h11
    rw [fs_single F _ _ 0 (by omega)]
    · rw [fs_single F _ _ 1 (by omega)]
      · rw [fs_single F _ _ 0 (by omega)]
        · show F.mul (F.castNat (fact 0 * choose (0 + 0) 0 * choose (1 - 1 + 0) 0))
            (F.mul F.one F.one) = F.one
          rw [castNat_one' F _ (by decide), f_mul_one, f_mul_one]
        · intro j hj hj1
          rw [X_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
      · intro j hj hj0
        apply fs_zero; intro k hk
        rw [X_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
    · intro r hr hr0
      apply fs_zero; intro j hj
      apply fs_zero; intro k hk
      rw [X_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
  · rw [fs_zero, euler_coeff_ne F _ _ h11]
    intro r hr
    apply fs_zero; intro j hj
    apply fs_zero; intro k hk
    refine Classical.byCases (fun hd : j = 1 ∧ k + r = 0 => ?_) (fun hd => ?_)
    · rw [D_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
    · rw [X_ne F _ _ hd, f_zero_mul, f_mul_zero]

theorem weyl_rel :
    (Weyl1.add (Weyl1.mul (Weyl1.D F) (Weyl1.X F))
        (Weyl1.neg (Weyl1.mul (Weyl1.X F) (Weyl1.D F)))).equiv (Weyl1.one F) := by
  intro a b
  show F.add ((Weyl1.mul (Weyl1.D F) (Weyl1.X F)).coeff a b)
    (F.neg ((Weyl1.mul (Weyl1.X F) (Weyl1.D F)).coeff a b)) = _
  rw [mulDX_coeff, mulXD_coeff, F.add_comm (Weyl1.euler F |>.coeff a b), F.add_assoc,
    f_add_neg, f_add_zero]

theorem tau_X : (Weyl1.X F).tau.equiv (Weyl1.X F) := by
  intro a b
  rw [tau_coeff]
  show fieldSum F (2 + 1) _ = _
  refine Classical.byCases (fun h : a = 1 ∧ b = 0 => ?_) (fun h => ?_)
  · obtain ⟨rfl, rfl⟩ := h
    rw [fs_single F _ _ 0 (by omega)]
    · show F.mul (F.mul F.one (F.castNat (fact 0 * choose (1 + 0) 0 * choose (0 + 0) 0))) F.one = F.one
      rw [castNat_one' F _ (by decide), F.one_mul, F.one_mul]
    · intro j hj hj0
      show F.mul _ ((Weyl1.X F).coeff (1 + j) (0 + j)) = F.zero
      rw [X_ne F _ _ (by omega), f_mul_zero]
  · rw [fs_zero, X_ne F _ _ h]
    intro j hj
    rw [X_ne F _ _ (by omega), f_mul_zero]

theorem tau_D : (Weyl1.D F).tau.equiv (Weyl1.neg (Weyl1.D F)) := by
  intro a b
  rw [tau_coeff]
  show fieldSum F (2 + 1) _ = F.neg ((Weyl1.D F).coeff a b)
  refine Classical.byCases (fun h : a = 0 ∧ b = 1 => ?_) (fun h => ?_)
  · obtain ⟨rfl, rfl⟩ := h
    rw [fs_single F _ _ 0 (by omega)]
    · show F.mul (F.mul (F.neg F.one) (F.castNat (fact 0 * choose (0 + 0) 0 * choose (1 + 0) 0)))
        F.one = F.neg F.one
      rw [castNat_one' F _ (by decide), f_mul_one, f_mul_one]
    · intro j hj hj0
      show F.mul _ ((Weyl1.D F).coeff (0 + j) (1 + j)) = F.zero
      rw [D_ne F _ _ (by omega), f_mul_zero]
  · rw [fs_zero, D_ne F _ _ h, f_neg_zero]
    intro j hj
    rw [D_ne F _ _ (by omega), f_mul_zero]

end S4

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (by omega) (fact_pos n)

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem choose_lt : ∀ n k : Nat, n < k → choose n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    show choose n k + choose n (k + 1) = 0
    rw [choose_lt n k (by omega), choose_lt n (k + 1) (by omega)]
  | _, 0, h => absurd h (by omega)

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    show choose n n + choose n (n + 1) = 1
    rw [choose_self n, choose_lt n (n + 1) (by omega)]

theorem choose_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_mul_fact : ∀ s n k : Nat, n + k = s →
    choose (n + k) k * fact k * fact n = fact (n + k) := by
  intro s
  induction s with
  | zero =>
    intro n k h
    have hn : n = 0 := by omega
    have hk : k = 0 := by omega
    subst hn; subst hk; rfl
  | succ s ih =>
    intro n k h
    cases k with
    | zero =>
      show choose (n + 0) 0 * 1 * fact n = fact (n + 0)
      rw [choose_zero]; simp only [Nat.add_zero, Nat.one_mul]
    | succ k =>
      cases n with
      | zero =>
        rw [Nat.zero_add, choose_self, Nat.one_mul]
        show fact (k + 1) * 1 = fact (k + 1)
        rw [Nat.mul_one]
      | succ n =>
        have e1 := ih (n + 1) k (by omega)
        have e2 := ih n (k + 1) (by omega)
        have hp : choose (n + 1 + (k + 1)) (k + 1) =
            choose (n + 1 + k) k + choose (n + (k + 1)) (k + 1) := by
          rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, choose_succ,
            show n + 1 + k = n + (k + 1) by omega]
        rw [hp, show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, fact_succ (n + 1 + k),
          fact_succ k, fact_succ n]
        rw [show n + (k + 1) = n + 1 + k by omega] at e2 ⊢
        rw [fact_succ n] at e1
        rw [fact_succ k] at e2
        clear ih h hp
        grind

theorem cmf (n k : Nat) : choose (n + k) k * fact k * fact n = fact (n + k) :=
  choose_mul_fact (n + k) n k rfl

theorem kfact (a b r s : Nat) :
    fact r * fact s * choose (a + r) r * choose (b + r) r * choose (a + r + s) s *
      choose (b + r + s) s =
    choose (a + (r + s)) (r + s) * choose (b + (r + s)) (r + s) * fact (r + s) *
      choose (s + r) r := by
  have e1 := cmf a r
  have e2 := cmf (a + r) s
  have e3 := cmf b r
  have e4 := cmf (b + r) s
  have e5 := cmf a (r + s)
  have e6 := cmf b (r + s)
  have e7 := cmf s r
  have ha := fact_pos a
  have hb := fact_pos b
  have hr := fact_pos r
  have hs := fact_pos s
  have hpos : 0 < fact r * fact s * fact a * fact b :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr hs) ha) hb
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [show a + (r + s) = a + r + s by omega, show b + (r + s) = b + r + s by omega] at *
  rw [show s + r = r + s by omega] at e7
  grind

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S6
variable (F : CharZeroField.{u})

theorem natC_add' (a : Nat) : ∀ b : Nat, natC F (a + b) = F.add (natC F a) (natC F b)
  | 0 => by show natC F a = F.add (natC F a) F.zero; rw [f_add_zero]
  | b + 1 => by
    show F.add (natC F (a + b)) F.one = F.add (natC F a) (F.add (natC F b) F.one)
    rw [natC_add' a b, F.add_assoc]

theorem natC_mul' (a : Nat) : ∀ b : Nat, natC F (a * b) = F.mul (natC F a) (natC F b)
  | 0 => by show F.zero = F.mul (natC F a) F.zero; rw [f_mul_zero]
  | b + 1 => by
    rw [Nat.mul_succ, natC_add', natC_mul' a b]
    show _ = F.mul (natC F a) (F.add (natC F b) F.one)
    rw [F.left_distrib, f_mul_one]

theorem castNat_mul (a b : Nat) : F.castNat (a * b) = F.mul (F.castNat a) (F.castNat b) := by
  rw [castNat_eq, castNat_eq, castNat_eq, natC_mul']

theorem castNat_zero : F.castNat 0 = F.zero := rfl

theorem negOnePow_add (m : Nat) : ∀ n : Nat,
    F.negOnePow (m + n) = F.mul (F.negOnePow m) (F.negOnePow n)
  | 0 => by show F.negOnePow m = F.mul _ F.one; rw [f_mul_one]
  | n + 1 => by
    show F.neg (F.negOnePow (m + n)) = F.mul (F.negOnePow m) (F.neg (F.negOnePow n))
    rw [negOnePow_add m n, f_mul_neg]

theorem negOnePow_sq : ∀ n : Nat, F.mul (F.negOnePow n) (F.negOnePow n) = F.one
  | 0 => by show F.mul F.one F.one = F.one; rw [F.one_mul]
  | n + 1 => by
    show F.mul (F.neg (F.negOnePow n)) (F.neg (F.negOnePow n)) = F.one
    rw [f_mul_neg, F.mul_comm, f_mul_neg, f_neg_neg, negOnePow_sq n]

theorem fs_congr : ∀ (n : Nat) (f g : Nat → F.Carrier), (∀ j, j < n → f j = g j) →
    fieldSum F n f = fieldSum F n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    rw [fs_succ, fs_succ, fs_congr n f g (fun j hj => h j (by omega)), h n (by omega)]

theorem fs_trunc (m : Nat) : ∀ (n : Nat) (f : Nat → F.Carrier), m ≤ n →
    (∀ j, m ≤ j → j < n → f j = F.zero) → fieldSum F n f = fieldSum F m f
  | 0, f, h, _ => by
    have : m = 0 := by omega
    subst this; rfl
  | n + 1, f, h, hz => by
    refine Classical.byCases (fun hm : m = n + 1 => ?_) (fun hm => ?_)
    · rw [hm]
    · rw [fs_succ, fs_trunc m n f (by omega) (fun j h1 h2 => hz j h1 (by omega)),
        hz n (by omega) (by omega), f_add_zero]

theorem fs_add : ∀ (n : Nat) (f g : Nat → F.Carrier),
    fieldSum F n (fun j => F.add (f j) (g j)) = F.add (fieldSum F n f) (fieldSum F n g)
  | 0, _, _ => by show F.zero = F.add F.zero F.zero; rw [F.zero_add]
  | n + 1, f, g => by
    rw [fs_succ, fs_succ, fs_succ, fs_add n f g]
    simp only [add_eq]
    grind

theorem fs_mul_left (c : F.Carrier) : ∀ (n : Nat) (f : Nat → F.Carrier),
    fieldSum F n (fun j => F.mul c (f j)) = F.mul c (fieldSum F n f)
  | 0, _ => by show F.zero = F.mul c F.zero; rw [f_mul_zero]
  | n + 1, f => by
    rw [fs_succ, fs_succ, fs_mul_left c n f, F.left_distrib]

theorem fs_shift : ∀ (n : Nat) (f : Nat → F.Carrier),
    fieldSum F (n + 1) f = F.add (f 0) (fieldSum F n (fun j => f (j + 1)))
  | 0, f => by
    show F.add F.zero (f 0) = F.add (f 0) F.zero
    rw [F.zero_add, f_add_zero]
  | n + 1, f => by
    rw [fs_succ, fs_shift n f, fs_succ, F.add_assoc]

/-- triangle reindexing. -/
theorem fs_triangle : ∀ (N : Nat) (H : Nat → Nat → F.Carrier),
    fieldSum F N (fun r => fieldSum F (N - r) (fun s => H r s)) =
      fieldSum F N (fun t => fieldSum F (t + 1) (fun r => H r (t - r)))
  | 0, _ => rfl
  | N + 1, H => by
    have e1 : fieldSum F (N + 1) (fun r => fieldSum F (N + 1 - r) (fun s => H r s)) =
        F.add (fieldSum F N (fun r => fieldSum F (N - r) (fun s => H r s)))
          (fieldSum F (N + 1) (fun r => H r (N - r))) := by
      have e2 : ∀ r, r < N + 1 → fieldSum F (N + 1 - r) (fun s => H r s) =
          F.add (fieldSum F (N - r) (fun s => H r s)) (H r (N - r)) := by
        intro r hr
        rw [show N + 1 - r = (N - r) + 1 by omega, fs_succ]
      rw [fs_congr F _ _ _ e2, fs_add]
      have e3 : fieldSum F (N + 1) (fun r => fieldSum F (N - r) (fun s => H r s)) =
          fieldSum F N (fun r => fieldSum F (N - r) (fun s => H r s)) := by
        rw [fs_succ, Nat.sub_self]
        exact f_add_zero F _
      rw [e3]
    rw [e1, fs_triangle N H]
    rfl

/-- alternating binomial sum. -/
theorem alt_sum : ∀ t : Nat,
    fieldSum F (t + 1) (fun r => F.mul (F.negOnePow (t - r)) (F.castNat (choose t r))) =
      if t = 0 then F.one else F.zero
  | 0 => by
    show F.add F.zero (F.mul F.one (F.castNat 1)) = F.one
    rw [castNat_one, F.one_mul, F.zero_add]
  | t + 1 => by
    rw [if_neg (by omega)]
    rw [fs_shift]
    have hs : ∀ j, j < t + 1 →
        F.mul (F.negOnePow (t + 1 - (j + 1))) (F.castNat (choose (t + 1) (j + 1))) =
          F.add (F.mul (F.negOnePow (t - j)) (F.castNat (choose t j)))
            (F.mul (F.negOnePow (t - j)) (F.castNat (choose t (j + 1)))) := by
      intro j hj
      rw [show t + 1 - (j + 1) = t - j by omega, choose_succ, castNat_eq, natC_add', ← castNat_eq,
        ← castNat_eq, F.left_distrib]
    rw [fs_congr F _ _ _ hs, fs_add]
    -- second sum: shift index
    have h2 : fieldSum F (t + 1) (fun j => F.mul (F.negOnePow (t - j)) (F.castNat (choose t (j + 1)))) =
        F.add (F.neg (fieldSum F (t + 1) (fun r => F.mul (F.negOnePow (t - r)) (F.castNat (choose t r)))))
          (F.negOnePow t) := by
      have e3 := fs_shift F (t + 1) (fun r => F.mul (F.negOnePow (t + 1 - r)) (F.castNat (choose t r)))
      have e4 : fieldSum F (t + 1 + 1) (fun r => F.mul (F.negOnePow (t + 1 - r)) (F.castNat (choose t r))) =
          fieldSum F (t + 1) (fun r => F.mul (F.negOnePow (t + 1 - r)) (F.castNat (choose t r))) := by
        rw [fs_succ, choose_lt t (t + 1) (by omega), castNat_zero, f_mul_zero, f_add_zero]
      rw [e4] at e3
      have e5 : fieldSum F (t + 1) (fun r => F.mul (F.negOnePow (t + 1 - r)) (F.castNat (choose t r))) =
          F.neg (fieldSum F (t + 1) (fun r => F.mul (F.negOnePow (t - r)) (F.castNat (choose t r)))) := by
        have : ∀ r, r < t + 1 → F.mul (F.negOnePow (t + 1 - r)) (F.castNat (choose t r)) =
            F.mul (F.neg F.one) (F.mul (F.negOnePow (t - r)) (F.castNat (choose t r))) := by
          intro r hr
          rw [show t + 1 - r = (t - r) + 1 by omega]
          show F.mul (F.neg (F.negOnePow (t - r))) _ = _
          simp only [mul_eq, neg_eq, one_eq]
          grind
        rw [fs_congr F _ _ _ this, fs_mul_left, F.mul_comm, f_mul_neg, f_mul_one]
      rw [e5] at e3
      have e6 : F.mul (F.negOnePow (t + 1 - 0)) (F.castNat (choose t 0)) = F.neg (F.negOnePow t) := by
        rw [choose_zero, castNat_one, f_mul_one]; rfl
      rw [e6] at e3
      have e7 : fieldSum F (t + 1) (fun j => F.mul (F.negOnePow (t + 1 - (j + 1))) (F.castNat (choose t (j + 1)))) =
          fieldSum F (t + 1) (fun j => F.mul (F.negOnePow (t - j)) (F.castNat (choose t (j + 1)))) := by
        apply fs_congr; intro j hj; rw [show t + 1 - (j + 1) = t - j by omega]
      rw [e7] at e3
      simp only [add_eq, neg_eq] at e3 ⊢
      grind
    rw [h2]
    have e8 : F.mul (F.negOnePow (t + 1 - 0)) (F.castNat (choose (t + 1) 0)) = F.neg (F.negOnePow t) := by
      rw [choose_zero, castNat_one, f_mul_one]; rfl
    rw [e8]
    simp only [add_eq, neg_eq, zero_eq]
    grind

end S6

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S7
variable (F : CharZeroField.{u})

/-- the diagonal weight `C(a+t,t) C(b+t,t) t!`. -/
def Mw (a b t : Nat) : Nat := choose (a + t) t * choose (b + t) t * fact t

theorem tau_tau (P : Weyl1 F) : P.tau.tau.equiv P := by
  intro a b
  let T : Nat → Nat → F.Carrier := fun r s =>
    F.mul (F.mul (F.negOnePow s) (F.castNat (Mw a b (r + s) * choose (s + r) r)))
      (P.coeff (a + (r + s)) (b + (r + s)))
  have step1 : P.tau.tau.coeff a b =
      fieldSum F (P.bound + 1) (fun r => fieldSum F (P.bound + 1 - r) (fun s => T r s)) := by
    rw [tau_coeff]
    show fieldSum F (P.bound + 1) _ = _
    apply fs_congr
    intro r hr
    rw [tau_coeff, ← fs_mul_left]
    rw [fs_trunc F (P.bound + 1 - r) (P.bound + 1) _ (by omega)]
    · apply fs_congr
      intro s hs
      show F.mul (F.mul (F.negOnePow (b + r)) (F.castNat (fact r * choose (a + r) r * choose (b + r) r)))
          (F.mul (F.mul (F.negOnePow (b + r + s))
            (F.castNat (fact s * choose (a + r + s) s * choose (b + r + s) s)))
            (P.coeff (a + r + s) (b + r + s))) = T r s
      have hk := kfact a b r s
      have hX : fact r * choose (a + r) r * choose (b + r) r *
          (fact s * choose (a + r + s) s * choose (b + r + s) s) = Mw a b (r + s) * choose (s + r) r := by
        unfold Mw
        rw [← hk]
        rw [Nat.mul_comm (fact r) (fact s)]
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      have hsq := negOnePow_sq F (b + r)
      have hna := negOnePow_add F (b + r) s
      have hcm := castNat_mul F (fact r * choose (a + r) r * choose (b + r) r)
        (fact s * choose (a + r + s) s * choose (b + r + s) s)
      rw [hX] at hcm
      show _ = F.mul (F.mul (F.negOnePow s) (F.castNat (Mw a b (r + s) * choose (s + r) r)))
        (P.coeff (a + (r + s)) (b + (r + s)))
      rw [hcm, hna, ← Nat.add_assoc a r s, ← Nat.add_assoc b r s]
      simp only [mul_eq] at hsq ⊢
      rw [one_eq] at hsq
      grind
    · intro s h1 h2
      rw [P.zero_above (a + r + s) (b + r + s) (Or.inl (by omega)), f_mul_zero, f_mul_zero]
  rw [step1, fs_triangle]
  have step2 : ∀ t, t < P.bound + 1 →
      fieldSum F (t + 1) (fun r => T r (t - r)) =
        F.mul (F.mul (F.castNat (Mw a b t)) (P.coeff (a + t) (b + t)))
          (if t = 0 then F.one else F.zero) := by
    intro t ht
    rw [← alt_sum F t, ← fs_mul_left]
    apply fs_congr
    intro r hr
    show F.mul (F.mul (F.negOnePow (t - r)) (F.castNat (Mw a b (r + (t - r)) * choose (t - r + r) r)))
        (P.coeff (a + (r + (t - r))) (b + (r + (t - r)))) = _
    rw [show r + (t - r) = t by omega, show t - r + r = t by omega, castNat_mul]
    simp only [mul_eq]
    grind
  rw [fs_congr F _ _ _ step2]
  rw [fs_single F _ _ 0 (by omega)]
  · rw [if_pos rfl, f_mul_one]
    show F.mul (F.castNat (choose (a + 0) 0 * choose (b + 0) 0 * fact 0)) _ = _
    rw [choose_zero, choose_zero]
    show F.mul (F.castNat 1) _ = _
    rw [castNat_one, F.one_mul]
    rfl
  · intro j hj hj0
    rw [if_neg hj0, f_mul_zero]

end S7

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S8
variable (F : CharZeroField.{u})

theorem fs_ne_zero : ∀ (n : Nat) (f : Nat → F.Carrier), fieldSum F n f ≠ F.zero →
    ∃ j, j < n ∧ f j ≠ F.zero := by
  intro n f h
  refine Classical.byContradiction fun hn => h (fs_zero F n f fun j hj => ?_)
  exact Classical.byContradiction fun hj0 => hn ⟨j, hj, hj0⟩

theorem tau_inV (P : Weyl1 F) (k : Int) (h : P.inV k) : P.tau.inV k := by
  intro a b hab
  rw [tau_coeff] at hab
  obtain ⟨r, _, hr⟩ := fs_ne_zero F _ _ hab
  have hp : P.coeff (a + r) (b + r) ≠ F.zero := by
    intro h0; apply hr; rw [h0, f_mul_zero]
  have := h (a + r) (b + r) hp
  omega

end S8

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S9
variable (F : CharZeroField.{u})

theorem castNat_add (a b : Nat) : F.castNat (a + b) = F.add (F.castNat a) (F.castNat b) := by
  rw [castNat_eq, castNat_eq, castNat_eq, natC_add']

theorem castInt_natsub (p q : Nat) :
    F.castInt ((p : Int) - (q : Int)) = F.add (F.castNat p) (F.neg (F.castNat q)) := by
  refine Classical.byCases (fun hle : q ≤ p => ?_) (fun hlt => ?_)
  · have e : (p : Int) - (q : Int) = ((p - q : Nat) : Int) := by omega
    rw [e]
    show F.castNat (p - q) = _
    have e2 : F.castNat p = F.add (F.castNat (p - q)) (F.castNat q) := by
      rw [← castNat_add, Nat.sub_add_cancel hle]
    rw [e2, F.add_assoc, f_add_neg, f_add_zero]
  · have e : (p : Int) - (q : Int) = Int.negSucc (q - p - 1) := by
      rw [Int.negSucc_eq]; omega
    rw [e]
    show F.neg (F.castNat (q - p - 1 + 1)) = _
    have e2 : F.castNat q = F.add (F.castNat (q - p - 1 + 1)) (F.castNat p) := by
      rw [← castNat_add, show q - p - 1 + 1 + p = q by omega]
    rw [e2]
    simp only [add_eq, neg_eq]
    grind

theorem int_decomp (i : Int) : ∃ p q : Nat, i = (p : Int) - (q : Int) :=
  ⟨i.toNat, (-i).toNat, by omega⟩

theorem castInt_add (i j : Int) : F.castInt (i + j) = F.add (F.castInt i) (F.castInt j) := by
  obtain ⟨p, q, rfl⟩ := int_decomp i
  obtain ⟨r, s, rfl⟩ := int_decomp j
  have e : (p : Int) - q + (r - s) = ((p + r : Nat) : Int) - ((q + s : Nat) : Int) := by omega
  rw [e, castInt_natsub, castInt_natsub, castInt_natsub, castNat_add, castNat_add]
  simp only [add_eq, neg_eq]
  grind

theorem castInt_mul (i j : Int) : F.castInt (i * j) = F.mul (F.castInt i) (F.castInt j) := by
  obtain ⟨p, q, rfl⟩ := int_decomp i
  obtain ⟨r, s, rfl⟩ := int_decomp j
  have e : ((p : Int) - q) * (r - s) = ((p * r + q * s : Nat) : Int) - ((p * s + q * r : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [e, castInt_natsub, castInt_natsub, castInt_natsub, castNat_add, castNat_add, castNat_mul,
    castNat_mul, castNat_mul, castNat_mul]
  simp only [add_eq, neg_eq, mul_eq]
  grind

theorem castInt_one : F.castInt 1 = F.one := castNat_one F

theorem castInt_neg (i : Int) : F.castInt (-i) = F.neg (F.castInt i) := by
  have h := castInt_add F (-i) i
  rw [Int.add_left_neg] at h
  have h0 : F.castInt 0 = F.zero := rfl
  rw [h0] at h
  simp only [add_eq, neg_eq, zero_eq] at h ⊢
  grind

theorem part3_arith : ∀ (n : Nat) (w : Fin n → Int) (m : Fin n → Int) (α : Fin n → F.Carrier),
    fieldFinSum F n (fun i => F.mul (F.castInt (w i)) (F.add (F.neg (α i)) (F.castInt (m i - 1)))) =
      F.add
        (F.neg (fieldFinSum F n (fun i => F.mul (F.castInt (w i)) (α i))))
        (F.add (F.neg (F.castInt (intFinSum n w)))
          (F.castInt (intFinSum n (fun i => w i * m i))))
  | 0, w, m, α => by
    show F.zero = F.add (F.neg F.zero) (F.add (F.neg (F.castInt 0)) (F.castInt 0))
    have h0 : F.castInt 0 = F.zero := rfl
    rw [h0, f_neg_zero, F.zero_add, F.zero_add]
  | n + 1, w, m, α => by
    have ih := part3_arith n (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    show F.add (fieldFinSum F n _) _ =
      F.add (F.neg (F.add (fieldFinSum F n _) _))
        (F.add (F.neg (F.castInt (intFinSum n _ + _))) (F.castInt (intFinSum n _ + _)))
    rw [ih]
    dsimp only
    have hm : F.castInt (m ⟨n, Nat.lt_succ_self n⟩ - 1) =
        F.add (F.castInt (m ⟨n, Nat.lt_succ_self n⟩)) (F.neg F.one) := by
      rw [Int.sub_eq_add_neg, castInt_add, castInt_neg, castInt_one]
    rw [hm, castInt_add, castInt_add, castInt_mul]
    clear ih hm
    simp only [add_eq, neg_eq, mul_eq, one_eq]
    grind

end S9

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S10
variable (F : CharZeroField.{u})

/-- truncation of a sum to any larger range when the extra terms vanish. -/
theorem fs_ext_bound (n1 n2 : Nat) (f : Nat → F.Carrier) (N : Nat) (h1 : N ≤ n1) (h2 : N ≤ n2)
    (hz : ∀ j, N ≤ j → f j = F.zero) : fieldSum F n1 f = fieldSum F n2 f := by
  rw [fs_trunc F N n1 f h1 (fun j hj _ => hz j hj), fs_trunc F N n2 f h2 (fun j hj _ => hz j hj)]

theorem tau_coeff_bound (P : Weyl1 F) (B : Nat) (hB : P.bound ≤ B) (a b : Nat) :
    P.tau.coeff a b = fieldSum F (B + 1) (fun r =>
      F.mul (F.mul (F.negOnePow (b + r)) (F.castNat (fact r * choose (a + r) r * choose (b + r) r)))
        (P.coeff (a + r) (b + r))) := by
  rw [tau_coeff]
  apply fs_ext_bound F _ _ _ P.bound (by omega) (by omega)
  intro j hj
  rw [P.zero_above (a + j) (b + j) (Or.inl (by omega)), f_mul_zero]

theorem tau_congr (P Q : Weyl1 F) (h : P.equiv Q) : P.tau.equiv Q.tau := by
  intro a b
  rw [tau_coeff_bound F P (P.bound + Q.bound) (by omega), tau_coeff_bound F Q (P.bound + Q.bound) (by omega)]
  apply fs_congr
  intro r _
  rw [h (a + r) (b + r)]

theorem tau_add (P Q : Weyl1 F) : (Weyl1.add P Q).tau.equiv (Weyl1.add P.tau Q.tau) := by
  intro a b
  have hb : (Weyl1.add P Q).bound = max P.bound Q.bound := rfl
  rw [tau_coeff_bound F _ (P.bound + Q.bound) (by rw [hb]; omega)]
  show _ = F.add (P.tau.coeff a b) (Q.tau.coeff a b)
  rw [tau_coeff_bound F P (P.bound + Q.bound) (by omega), tau_coeff_bound F Q (P.bound + Q.bound) (by omega),
    ← fs_add]
  apply fs_congr
  intro r _
  show F.mul _ (F.add (P.coeff (a + r) (b + r)) (Q.coeff (a + r) (b + r))) = _
  rw [F.left_distrib]

theorem mul_coeff_bound (P Q : Weyl1 F) (B : Nat) (hB : P.bound ≤ B) (a b : Nat) :
    (Weyl1.mul P Q).coeff a b =
      fieldSum F (B + 1) (fun r =>
        fieldSum F (a + 1) (fun a1 =>
          fieldSum F (b + 1) (fun b1 =>
            F.mul (F.castNat (fact r * choose (b1 + r) r * choose (a - a1 + r) r))
              (F.mul (P.coeff a1 (b1 + r)) (Q.coeff (a - a1 + r) (b - b1)))))) := by
  rw [mul_coeff]
  apply fs_ext_bound F _ _ _ P.bound (by omega) (by omega)
  intro r hr
  apply fs_zero; intro a1 _
  apply fs_zero; intro b1 _
  rw [P.zero_above a1 (b1 + r) (Or.inr (by omega)), f_zero_mul, f_mul_zero]

theorem mul_congr_left (P P' Q : Weyl1 F) (h : P.equiv P') : (Weyl1.mul P Q).equiv (Weyl1.mul P' Q) := by
  intro a b
  rw [mul_coeff_bound F P Q (P.bound + P'.bound) (by omega),
    mul_coeff_bound F P' Q (P.bound + P'.bound) (by omega)]
  apply fs_congr; intro r _
  apply fs_congr; intro a1 _
  apply fs_congr; intro b1 _
  rw [h a1 (b1 + r)]

theorem mul_congr_right (P Q Q' : Weyl1 F) (h : Q.equiv Q') : (Weyl1.mul P Q).equiv (Weyl1.mul P Q') := by
  intro a b
  rw [mul_coeff, mul_coeff]
  apply fs_congr; intro r _
  apply fs_congr; intro a1 _
  apply fs_congr; intro b1 _
  rw [h (a - a1 + r) (b - b1)]

theorem mul_add_left (P P' Q : Weyl1 F) :
    (Weyl1.mul (Weyl1.add P P') Q).equiv (Weyl1.add (Weyl1.mul P Q) (Weyl1.mul P' Q)) := by
  intro a b
  have hb : (Weyl1.add P P').bound = max P.bound P'.bound := rfl
  rw [mul_coeff_bound F _ Q (P.bound + P'.bound) (by rw [hb]; omega)]
  show _ = F.add ((Weyl1.mul P Q).coeff a b) ((Weyl1.mul P' Q).coeff a b)
  rw [mul_coeff_bound F P Q (P.bound + P'.bound) (by omega),
    mul_coeff_bound F P' Q (P.bound + P'.bound) (by omega), ← fs_add]
  apply fs_congr; intro r _
  rw [← fs_add]
  apply fs_congr; intro a1 _
  rw [← fs_add]
  apply fs_congr; intro b1 _
  show F.mul _ (F.mul (F.add (P.coeff a1 (b1 + r)) (P'.coeff a1 (b1 + r))) _) = _
  rw [f_right_distrib, F.left_distrib]

theorem mul_add_right (P Q Q' : Weyl1 F) :
    (Weyl1.mul P (Weyl1.add Q Q')).equiv (Weyl1.add (Weyl1.mul P Q) (Weyl1.mul P Q')) := by
  intro a b
  show _ = F.add ((Weyl1.mul P Q).coeff a b) ((Weyl1.mul P Q').coeff a b)
  rw [mul_coeff, mul_coeff, mul_coeff, ← fs_add]
  apply fs_congr; intro r _
  rw [← fs_add]
  apply fs_congr; intro a1 _
  rw [← fs_add]
  apply fs_congr; intro b1 _
  show F.mul _ (F.mul _ (F.add (Q.coeff (a - a1 + r) (b - b1)) (Q'.coeff (a - a1 + r) (b - b1)))) = _
  rw [F.left_distrib, F.left_distrib]

end S10

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S11
variable (F : CharZeroField.{u})

theorem tau_scale (c : F.Carrier) (P : Weyl1 F) : (Weyl1.scale c P).tau.equiv (Weyl1.scale c P.tau) := by
  intro a b
  rw [tau_coeff_bound F (Weyl1.scale c P) P.bound (Nat.le_refl _)]
  show _ = F.mul c (P.tau.coeff a b)
  rw [tau_coeff_bound F P P.bound (Nat.le_refl _), ← fs_mul_left]
  apply fs_congr
  intro r _
  show F.mul _ (F.mul c (P.coeff (a + r) (b + r))) = _
  simp only [mul_eq, neg_eq, one_eq]
  grind

theorem tau_neg (P : Weyl1 F) : (Weyl1.neg P).tau.equiv (Weyl1.neg P.tau) := by
  intro a b
  have hP : P.tau.equiv P.tau := fun _ _ => rfl
  rw [tau_coeff_bound F (Weyl1.neg P) P.bound (Nat.le_refl _)]
  show _ = F.neg (P.tau.coeff a b)
  rw [tau_coeff_bound F P P.bound (Nat.le_refl _)]
  have hneg : ∀ x : F.Carrier, F.neg x = F.mul (F.neg F.one) x := fun x => by simp only [mul_eq, neg_eq, one_eq]; grind
  rw [hneg, ← fs_mul_left]
  apply fs_congr
  intro r _
  show F.mul _ (F.neg (P.coeff (a + r) (b + r))) = _
  simp only [mul_eq, neg_eq, one_eq]
  grind

theorem mul_scale_left (c : F.Carrier) (P Q : Weyl1 F) :
    (Weyl1.mul (Weyl1.scale c P) Q).equiv (Weyl1.scale c (Weyl1.mul P Q)) := by
  intro a b
  rw [mul_coeff_bound F (Weyl1.scale c P) Q P.bound (Nat.le_refl _)]
  show _ = F.mul c ((Weyl1.mul P Q).coeff a b)
  rw [mul_coeff_bound F P Q P.bound (Nat.le_refl _), ← fs_mul_left]
  apply fs_congr; intro r _
  rw [← fs_mul_left]
  apply fs_congr; intro a1 _
  rw [← fs_mul_left]
  apply fs_congr; intro b1 _
  show F.mul _ (F.mul (F.mul c (P.coeff a1 (b1 + r))) _) = _
  simp only [mul_eq, neg_eq, one_eq]
  grind

theorem mul_scale_right (c : F.Carrier) (P Q : Weyl1 F) :
    (Weyl1.mul P (Weyl1.scale c Q)).equiv (Weyl1.scale c (Weyl1.mul P Q)) := by
  intro a b
  show _ = F.mul c ((Weyl1.mul P Q).coeff a b)
  rw [mul_coeff, mul_coeff, ← fs_mul_left]
  apply fs_congr; intro r _
  rw [← fs_mul_left]
  apply fs_congr; intro a1 _
  rw [← fs_mul_left]
  apply fs_congr; intro b1 _
  show F.mul _ (F.mul _ (F.mul c (Q.coeff (a - a1 + r) (b - b1)))) = _
  simp only [mul_eq, neg_eq, one_eq]
  grind

end S11

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S12
variable (F : CharZeroField.{u})

/-- left multiplication by x shifts the x-exponent. -/
theorem mulX_left_coeff (Q : Weyl1 F) (a b : Nat) :
    (Weyl1.mul (Weyl1.X F) Q).coeff (a + 1) b = Q.coeff a b := by
  rw [mul_coeff]
  show fieldSum F (2 + 1) _ = _
  rw [fs_single F _ _ 0 (by omega)]
  · rw [fs_single F _ _ 1 (by omega)]
    · rw [fs_single F _ _ 0 (by omega)]
      · show F.mul (F.castNat (fact 0 * choose (0 + 0) 0 * choose (a + 1 - 1 + 0) 0))
          (F.mul F.one (Q.coeff (a + 1 - 1 + 0) (b - 0))) = _
        rw [castNat_one' F _ (by rw [choose_zero, choose_zero]; rfl), F.mul_comm, f_mul_one,
          F.mul_comm, f_mul_one]
        congr 1
      · intro j hj hj1
        rw [X_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
    · intro j hj hj0
      apply fs_zero; intro k hk
      rw [X_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
  · intro r hr hr0
    apply fs_zero; intro j hj
    apply fs_zero; intro k hk
    rw [X_ne F _ _ (by omega), f_zero_mul, f_mul_zero]

theorem mulX_left_coeff_zero (Q : Weyl1 F) (b : Nat) :
    (Weyl1.mul (Weyl1.X F) Q).coeff 0 b = F.zero := by
  rw [mul_coeff]
  apply fs_zero; intro r _
  apply fs_zero; intro j hj
  apply fs_zero; intro k _
  rw [X_ne F _ _ (by omega), f_zero_mul, f_mul_zero]

end S12

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S13
variable (F : CharZeroField.{u})

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by rw [choose_succ, choose_zero, choose_one n]; omega

/-- left multiplication by d: d x^a d^b = x^a d^(b+1) + a x^(a-1) d^b. -/
theorem mulD_left_coeff (Q : Weyl1 F) (a b : Nat) :
    (Weyl1.mul (Weyl1.D F) Q).coeff a (b + 1) =
      F.add (Q.coeff a b) (F.mul (F.castNat (a + 1)) (Q.coeff (a + 1) (b + 1))) := by
  rw [mul_coeff]
  show fieldSum F (2 + 1) _ = _
  rw [fs_succ, fs_succ, fs_succ]
  have h0 : fieldSum F 0 (fun _ => F.zero) = F.zero := rfl
  -- r = 2 term vanishes
  have e2 : fieldSum F (a + 1) (fun a1 => fieldSum F (b + 1 + 1) (fun b1 =>
      F.mul (F.castNat (fact 2 * choose (b1 + 2) 2 * choose (a - a1 + 2) 2))
        (F.mul ((Weyl1.D F).coeff a1 (b1 + 2)) (Q.coeff (a - a1 + 2) (b + 1 - b1))))) = F.zero := by
    apply fs_zero; intro j _
    apply fs_zero; intro k _
    rw [D_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
  -- r = 1 term: only a1 = 0, b1 = 0
  have e1 : fieldSum F (a + 1) (fun a1 => fieldSum F (b + 1 + 1) (fun b1 =>
      F.mul (F.castNat (fact 1 * choose (b1 + 1) 1 * choose (a - a1 + 1) 1))
        (F.mul ((Weyl1.D F).coeff a1 (b1 + 1)) (Q.coeff (a - a1 + 1) (b + 1 - b1))))) =
      F.mul (F.castNat (a + 1)) (Q.coeff (a + 1) (b + 1)) := by
    rw [fs_single F _ _ 0 (by omega)]
    · rw [fs_single F _ _ 0 (by omega)]
      · show F.mul (F.castNat (fact 1 * choose (0 + 1) 1 * choose (a - 0 + 1) 1))
          (F.mul F.one (Q.coeff (a - 0 + 1) (b + 1 - 0))) = _
        rw [choose_one, choose_one, F.mul_comm F.one, f_mul_one]
        congr 2
        show (1 * 1) * (a - 0 + 1) = a + 1
        omega
      · intro k _ hk
        rw [D_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
    · intro j _ hj
      apply fs_zero; intro k _
      rw [D_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
  -- r = 0 term: only a1 = 0, b1 = 1
  have e0 : fieldSum F (a + 1) (fun a1 => fieldSum F (b + 1 + 1) (fun b1 =>
      F.mul (F.castNat (fact 0 * choose (b1 + 0) 0 * choose (a - a1 + 0) 0))
        (F.mul ((Weyl1.D F).coeff a1 (b1 + 0)) (Q.coeff (a - a1 + 0) (b + 1 - b1))))) =
      Q.coeff a b := by
    rw [fs_single F _ _ 0 (by omega)]
    · rw [fs_single F _ _ 1 (by omega)]
      · show F.mul (F.castNat (fact 0 * choose (1 + 0) 0 * choose (a - 0 + 0) 0))
          (F.mul F.one (Q.coeff (a - 0 + 0) (b + 1 - 1))) = _
        rw [castNat_one' F _ (by rw [choose_zero, choose_zero]; rfl), F.mul_comm, f_mul_one,
          F.mul_comm, f_mul_one]
        congr 1 <;> omega
      · intro k _ hk
        rw [D_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
    · intro j _ hj
      apply fs_zero; intro k _
      rw [D_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
  rw [e2, e1, e0, f_add_zero]
  show F.add (F.add F.zero _) _ = _
  rw [F.zero_add]

end S13

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S14
variable (F : CharZeroField.{u})

/-- right multiplication by x: x^a d^b x = x^(a+1) d^b + b x^a d^(b-1). -/
theorem mulX_right_coeff (Q : Weyl1 F) (a b : Nat) :
    (Weyl1.mul Q (Weyl1.X F)).coeff (a + 1) b =
      F.add (Q.coeff a b) (F.mul (F.castNat (b + 1)) (Q.coeff (a + 1) (b + 1))) := by
  rw [mul_coeff_bound F Q (Weyl1.X F) (Q.bound + 2) (by omega)]
  rw [fs_trunc F 2 _ _ (by omega)]
  · rw [fs_succ, fs_succ]
    have e1 : fieldSum F (a + 1 + 1) (fun a1 => fieldSum F (b + 1) (fun b1 =>
        F.mul (F.castNat (fact 1 * choose (b1 + 1) 1 * choose (a + 1 - a1 + 1) 1))
          (F.mul (Q.coeff a1 (b1 + 1)) ((Weyl1.X F).coeff (a + 1 - a1 + 1) (b - b1))))) =
        F.mul (F.castNat (b + 1)) (Q.coeff (a + 1) (b + 1)) := by
      rw [fs_single F _ _ (a + 1) (by omega)]
      · rw [fs_single F _ _ b (by omega)]
        · show F.mul (F.castNat (fact 1 * choose (b + 1) 1 * choose (a + 1 - (a + 1) + 1) 1))
            (F.mul (Q.coeff (a + 1) (b + 1)) ((Weyl1.X F).coeff (a + 1 - (a + 1) + 1) (b - b))) = _
          rw [choose_one, choose_one, X_coeff]
          rw [if_pos (by omega), f_mul_one,
            show fact 1 * (b + 1) * (a + 1 - (a + 1) + 1) = b + 1 by show 1 * (b + 1) * (a + 1 - (a + 1) + 1) = b + 1; rw [Nat.sub_self, Nat.zero_add, Nat.mul_one, Nat.one_mul]]
        · intro k _ hk
          rw [X_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
      · intro j _ hj
        apply fs_zero; intro k _
        rw [X_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
    have e0 : fieldSum F (a + 1 + 1) (fun a1 => fieldSum F (b + 1) (fun b1 =>
        F.mul (F.castNat (fact 0 * choose (b1 + 0) 0 * choose (a + 1 - a1 + 0) 0))
          (F.mul (Q.coeff a1 (b1 + 0)) ((Weyl1.X F).coeff (a + 1 - a1 + 0) (b - b1))))) =
        Q.coeff a b := by
      rw [fs_single F _ _ a (by omega)]
      · rw [fs_single F _ _ b (by omega)]
        · show F.mul (F.castNat (fact 0 * choose (b + 0) 0 * choose (a + 1 - a + 0) 0))
            (F.mul (Q.coeff a (b + 0)) ((Weyl1.X F).coeff (a + 1 - a + 0) (b - b))) = _
          rw [X_coeff, if_pos (by omega), f_mul_one,
            castNat_one' F _ (by rw [choose_zero, choose_zero]; rfl), F.mul_comm, f_mul_one]
          rfl
        · intro k _ hk
          rw [X_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
      · intro j _ hj
        apply fs_zero; intro k _
        rw [X_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
    rw [e1, e0]
    show F.add (F.add F.zero _) _ = _
    rw [F.zero_add]
  · intro r hr _
    apply fs_zero; intro j _
    apply fs_zero; intro k _
    rw [X_ne F _ _ (by omega), f_mul_zero, f_mul_zero]

end S14

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S15
variable (F : CharZeroField.{u})

/-- right multiplication by d: x^a d^b d = x^a d^(b+1). -/
theorem mulD_right_coeff (Q : Weyl1 F) (a b : Nat) :
    (Weyl1.mul Q (Weyl1.D F)).coeff a (b + 1) = Q.coeff a b := by
  rw [mul_coeff]
  rw [fs_single F _ _ 0 (by omega)]
  · rw [fs_single F _ _ a (by omega)]
    · rw [fs_single F _ _ b (by omega)]
      · show F.mul (F.castNat (fact 0 * choose (b + 0) 0 * choose (a - a + 0) 0))
          (F.mul (Q.coeff a (b + 0)) ((Weyl1.D F).coeff (a - a + 0) (b + 1 - b))) = _
        rw [D_coeff, if_pos (by omega), f_mul_one,
          castNat_one' F _ (by rw [choose_zero, choose_zero]; rfl), F.mul_comm, f_mul_one]
        rfl
      · intro k _ hk
        rw [D_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
    · intro j _ hj
      apply fs_zero; intro k _
      rw [D_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
  · intro r _ hr
    apply fs_zero; intro j _
    apply fs_zero; intro k _
    rw [D_ne F _ _ (by omega), f_mul_zero, f_mul_zero]

theorem mulD_right_coeff_zero (Q : Weyl1 F) (a : Nat) :
    (Weyl1.mul Q (Weyl1.D F)).coeff a 0 = F.zero := by
  rw [mul_coeff]
  apply fs_zero; intro r _
  apply fs_zero; intro j _
  apply fs_zero; intro k _
  rw [D_ne F _ _ (by omega), f_mul_zero, f_mul_zero]

theorem mulX_right_coeff_zero (Q : Weyl1 F) (b : Nat) :
    (Weyl1.mul Q (Weyl1.X F)).coeff 0 b = F.mul (F.castNat (b + 1)) (Q.coeff 0 (b + 1)) := by
  rw [mul_coeff_bound F Q (Weyl1.X F) (Q.bound + 2) (by omega)]
  rw [fs_single F _ _ 1 (by omega)]
  · rw [fs_single F _ _ 0 (by omega)]
    · rw [fs_single F _ _ b (by omega)]
      · show F.mul (F.castNat (fact 1 * choose (b + 1) 1 * choose (0 - 0 + 1) 1))
          (F.mul (Q.coeff 0 (b + 1)) ((Weyl1.X F).coeff (0 - 0 + 1) (b - b))) = _
        rw [choose_one, choose_one, X_coeff, if_pos (by omega), f_mul_one,
          show fact 1 * (b + 1) * (0 - 0 + 1) = b + 1 by
            show 1 * (b + 1) * (0 - 0 + 1) = b + 1; rw [Nat.sub_self, Nat.zero_add, Nat.mul_one, Nat.one_mul]]
      · intro k _ hk
        rw [X_ne F _ _ (by omega), f_mul_zero, f_mul_zero]
    · intro j hj _
      have : j = 0 := by omega
      subst this; contradiction
  · intro r _ hr
    apply fs_zero; intro j hj
    apply fs_zero; intro k _
    rw [X_ne F _ _ (by omega), f_mul_zero, f_mul_zero]

end S15

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

theorem shiftfact (b t : Nat) :
    fact (t + 1) * choose (b + t + 1) (t + 1) = (b + 1) * (fact t * choose (b + t + 1) t) := by
  have h1 := cmf b (t + 1)
  have h2 := cmf (b + 1) t
  rw [show b + (t + 1) = b + t + 1 by omega] at h1
  rw [show b + 1 + t = b + t + 1 by omega, fact_succ b] at h2
  apply Nat.eq_of_mul_eq_mul_right (fact_pos b)
  grind

theorem tauX_nat (a b t : Nat) :
    fact (t + 1) * choose (a + 1 + (t + 1)) (t + 1) * choose (b + (t + 1)) (t + 1) =
      fact (t + 1) * choose (a + (t + 1)) (t + 1) * choose (b + (t + 1)) (t + 1) +
        (b + 1) * (fact t * choose (a + 1 + t) t * choose (b + 1 + t) t) := by
  have hp := choose_succ (a + t + 1) t
  have hs := shiftfact b t
  rw [show a + 1 + (t + 1) = a + t + 1 + 1 by omega, hp, show a + (t + 1) = a + t + 1 by omega,
    show a + 1 + t = a + t + 1 by omega, show b + (t + 1) = b + t + 1 by omega,
    show b + 1 + t = b + t + 1 by omega]
  grind

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S17
variable (F : CharZeroField.{u})

theorem tau_mulX_succ (Q : Weyl1 F) (a b : Nat) :
    (Weyl1.mul (Weyl1.X F) Q).tau.coeff (a + 1) b =
      F.add (Q.tau.coeff a b) (F.mul (F.castNat (b + 1)) (Q.tau.coeff (a + 1) (b + 1))) := by
  have hb : (Weyl1.mul (Weyl1.X F) Q).bound = 2 + Q.bound := rfl
  rw [tau_coeff_bound F _ (Q.bound + 2) (by rw [hb]; omega),
    tau_coeff_bound F Q (Q.bound + 2) (by omega) a b,
    tau_coeff_bound F Q (Q.bound + 1) (by omega) (a + 1) (b + 1),
    fs_shift F (Q.bound + 2), fs_shift F (Q.bound + 2), ← fs_mul_left, F.add_assoc, ← fs_add]
  congr 1
  · show F.mul _ ((Weyl1.mul (Weyl1.X F) Q).coeff (a + 1 + 0) (b + 0)) = _
    rw [mulX_left_coeff, choose_zero, choose_zero, choose_zero]
    rfl
  · apply fs_congr
    intro t _
    show F.mul _ ((Weyl1.mul (Weyl1.X F) Q).coeff (a + 1 + (t + 1)) (b + (t + 1))) = _
    rw [show a + 1 + (t + 1) = (a + (t + 1)) + 1 by omega, mulX_left_coeff,
      show a + 1 + t = a + (t + 1) by omega, show b + 1 + t = b + (t + 1) by omega]
    have hn := tauX_nat a b t
    rw [show a + 1 + t = a + (t + 1) by omega, show b + 1 + t = b + (t + 1) by omega,
      show a + 1 + (t + 1) = a + (t + 1) + 1 by omega] at hn
    rw [hn, castNat_add, castNat_mul F (b + 1)]
    simp only [mul_eq, add_eq]
    grind

theorem tau_mulX_zero (Q : Weyl1 F) (b : Nat) :
    (Weyl1.mul (Weyl1.X F) Q).tau.coeff 0 b =
      F.mul (F.castNat (b + 1)) (Q.tau.coeff 0 (b + 1)) := by
  have hb : (Weyl1.mul (Weyl1.X F) Q).bound = 2 + Q.bound := rfl
  rw [tau_coeff_bound F _ (Q.bound + 2) (by rw [hb]; omega),
    tau_coeff_bound F Q (Q.bound + 1) (by omega) 0 (b + 1),
    fs_shift F (Q.bound + 2), ← fs_mul_left]
  show F.add (F.mul _ ((Weyl1.mul (Weyl1.X F) Q).coeff (0 + 0) (b + 0))) _ = _
  rw [show (0 : Nat) + 0 = 0 from rfl, mulX_left_coeff_zero, f_mul_zero, F.zero_add]
  apply fs_congr
  intro t _
  show F.mul _ ((Weyl1.mul (Weyl1.X F) Q).coeff (0 + (t + 1)) (b + (t + 1))) = _
  rw [show 0 + (t + 1) = (0 + t) + 1 by omega, mulX_left_coeff,
    show b + 1 + t = b + (t + 1) by omega]
  have hs := shiftfact b t
  simp only [Nat.zero_add]
  rw [show b + (t + 1) = b + t + 1 by omega, choose_self, choose_self, Nat.mul_one, Nat.mul_one, hs,
    castNat_mul F (b + 1)]
  simp only [mul_eq]
  grind

end S17

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S18
variable (F : CharZeroField.{u})

/-- anti-homomorphism on the generator x: tau(x Q) = tau(Q) x. -/
theorem tau_mulX (Q : Weyl1 F) :
    (Weyl1.mul (Weyl1.X F) Q).tau.equiv (Weyl1.mul Q.tau (Weyl1.X F)) := by
  intro a b
  cases a with
  | zero => rw [tau_mulX_zero, mulX_right_coeff_zero]
  | succ a => rw [tau_mulX_succ, mulX_right_coeff]

end S18

end OMA.S_mo_269864.D211B



namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

theorem absorb (a t : Nat) :
    fact (t + 1) * choose (a + t + 1) (t + 1) = (a + t + 1) * (fact t * choose (a + t) t) := by
  have h1 := cmf a (t + 1)
  have h2 := cmf a t
  have h3 := fact_succ (a + t)
  rw [show a + (t + 1) = a + t + 1 by omega] at h1
  apply Nat.eq_of_mul_eq_mul_right (fact_pos a)
  grind

theorem tauD_nat (a b t : Nat) :
    fact (t + 1) * choose (a + t + 1) (t + 1) * choose (b + t + 1 + 1) (t + 1) =
      fact (t + 1) * choose (a + t + 1) (t + 1) * choose (b + t + 1) (t + 1) +
        (a + t + 1) * (fact t * choose (a + t) t * choose (b + t + 1) t) := by
  have hp := choose_succ (b + t + 1) t
  have hs := absorb a t
  rw [hp]
  grind

section S19
variable (F : CharZeroField.{u})

theorem tau_mulD_succ (Q : Weyl1 F) (a b : Nat) :
    (Weyl1.mul (Weyl1.D F) Q).tau.coeff a (b + 1) = F.neg (Q.tau.coeff a b) := by
  have hb : (Weyl1.mul (Weyl1.D F) Q).bound = 2 + Q.bound := rfl
  rw [tau_coeff_bound F _ (Q.bound + 2) (by rw [hb]; omega),
    tau_coeff_bound F Q (Q.bound + 2) (by omega) a b]
  have hneg : ∀ x : F.Carrier, F.neg x = F.mul (F.neg F.one) x := fun x => by
    simp only [mul_eq, neg_eq, one_eq]; grind
  rw [hneg, ← fs_mul_left]
  -- split each LHS term via the left d-action
  have e : ∀ r, r < Q.bound + 2 + 1 →
      F.mul (F.mul (F.negOnePow (b + 1 + r))
        (F.castNat (fact r * choose (a + r) r * choose (b + 1 + r) r)))
        ((Weyl1.mul (Weyl1.D F) Q).coeff (a + r) (b + 1 + r)) =
      F.add (F.mul (F.mul (F.negOnePow (b + 1 + r))
          (F.castNat (fact r * choose (a + r) r * choose (b + 1 + r) r))) (Q.coeff (a + r) (b + r)))
        (F.mul (F.mul (F.negOnePow (b + 1 + r))
          (F.castNat (fact r * choose (a + r) r * choose (b + 1 + r) r)))
          (F.mul (F.castNat (a + r + 1)) (Q.coeff (a + r + 1) (b + r + 1)))) := by
    intro r _
    rw [show b + 1 + r = (b + r) + 1 by omega, mulD_left_coeff, F.left_distrib]
  rw [fs_congr F _ _ _ e, fs_add, fs_succ F (Q.bound + 2) (fun r => F.mul _ (F.mul (F.castNat (a + r + 1)) _))]
  rw [Q.zero_above (a + (Q.bound + 2) + 1) _ (Or.inl (by omega)), f_mul_zero, f_mul_zero, f_add_zero]
  rw [fs_shift F (Q.bound + 2) (fun r => F.mul _ (Q.coeff (a + r) (b + r))), F.add_assoc, ← fs_add,
    fs_shift F (Q.bound + 2)]
  congr 1
  · show F.mul (F.mul (F.negOnePow (b + 1 + 0)) _) _ = F.mul _ (F.mul (F.mul (F.negOnePow (b + 0)) _) _)
    show F.mul (F.mul (F.neg (F.negOnePow (b + 0))) _) _ = _
    rw [choose_zero, choose_zero, choose_zero]
    clear e hneg hb
    simp only [mul_eq, neg_eq, one_eq]
    grind
  · apply fs_congr
    intro t _
    have hn := tauD_nat a b t
    simp only [show a + (t + 1) = a + t + 1 by omega, show b + 1 + (t + 1) = b + t + 1 + 1 by omega,
      show b + (t + 1) = b + t + 1 by omega, show b + 1 + t = b + t + 1 by omega]
    show F.add (F.mul (F.mul (F.neg (F.negOnePow (b + t + 1))) _) _) _ = _
    rw [hn, castNat_add, castNat_mul F (a + t + 1)]
    simp only [mul_eq, neg_eq, one_eq, add_eq]
    grind

end S19

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S20
variable (F : CharZeroField.{u})

theorem mulD_left_coeff_zero (Q : Weyl1 F) (a : Nat) :
    (Weyl1.mul (Weyl1.D F) Q).coeff a 0 = F.mul (F.castNat (a + 1)) (Q.coeff (a + 1) 0) := by
  rw [mul_coeff]
  show fieldSum F (2 + 1) _ = _
  rw [fs_single F _ _ 1 (by omega)]
  · rw [fs_single F _ _ 0 (by omega)]
    · rw [fs_single F _ _ 0 (by omega)]
      · show F.mul (F.castNat (fact 1 * choose (0 + 1) 1 * choose (a - 0 + 1) 1))
          (F.mul F.one (Q.coeff (a - 0 + 1) (0 - 0))) = _
        rw [choose_one, choose_one, F.mul_comm F.one, f_mul_one]
        rw [show fact 1 * (0 + 1) * (a - 0 + 1) = a + 1 by
          show 1 * (0 + 1) * (a - 0 + 1) = a + 1; omega]
        rfl
      · intro k hk _
        omega
    · intro j _ hj
      apply fs_zero; intro k _
      rw [D_ne F _ _ (by omega), f_zero_mul, f_mul_zero]
  · intro r _ hr
    apply fs_zero; intro j _
    apply fs_zero; intro k _
    rw [D_ne F _ _ (by omega), f_zero_mul, f_mul_zero]

theorem tau_mulD_zero (Q : Weyl1 F) (a : Nat) :
    (Weyl1.mul (Weyl1.D F) Q).tau.coeff a 0 = F.zero := by
  have hb : (Weyl1.mul (Weyl1.D F) Q).bound = 2 + Q.bound := rfl
  rw [tau_coeff_bound F _ (Q.bound + 2) (by rw [hb]; omega), fs_shift]
  let h : Nat → F.Carrier := fun r =>
    F.mul (F.mul (F.negOnePow (0 + r)) (F.castNat (fact r * choose (a + r) r * choose (0 + r) r)))
      (F.mul (F.castNat (a + r + 1)) (Q.coeff (a + r + 1) r))
  let g : Nat → F.Carrier := fun t =>
    F.mul (F.mul (F.negOnePow (t + 1)) (F.castNat (fact (t + 1) * choose (a + t + 1) (t + 1) *
      choose (t + 1) (t + 1)))) (Q.coeff (a + t + 1) t)
  have e0 : F.mul (F.mul (F.negOnePow (0 + 0)) (F.castNat (fact 0 * choose (a + 0) 0 * choose (0 + 0) 0)))
      ((Weyl1.mul (Weyl1.D F) Q).coeff (a + 0) (0 + 0)) = h 0 := by
    show F.mul _ ((Weyl1.mul (Weyl1.D F) Q).coeff a 0) = _
    rw [mulD_left_coeff_zero]
  have e1 : ∀ t, t < Q.bound + 2 →
      F.mul (F.mul (F.negOnePow (0 + (t + 1))) (F.castNat (fact (t + 1) * choose (a + (t + 1)) (t + 1) *
        choose (0 + (t + 1)) (t + 1)))) ((Weyl1.mul (Weyl1.D F) Q).coeff (a + (t + 1)) (0 + (t + 1))) =
      F.add (g t) (h (t + 1)) := by
    intro t _
    rw [show 0 + (t + 1) = t + 1 by omega, show a + (t + 1) = a + t + 1 by omega, mulD_left_coeff,
      F.left_distrib]
    show _ = F.add _ (F.mul (F.mul (F.negOnePow (0 + (t + 1))) (F.castNat (fact (t + 1) *
      choose (a + (t + 1)) (t + 1) * choose (0 + (t + 1)) (t + 1))))
      (F.mul (F.castNat (a + (t + 1) + 1)) (Q.coeff (a + (t + 1) + 1) (t + 1))))
    rw [show 0 + (t + 1) = t + 1 by omega, show a + (t + 1) = a + t + 1 by omega]
    try rfl
  rw [e0, fs_congr F _ _ _ e1, fs_add, F.add_comm (fieldSum F (Q.bound + 2) g), ← F.add_assoc,
    ← fs_shift F (Q.bound + 2) h, fs_succ F _ h]
  have hN : h (Q.bound + 2) = F.zero := by
    show F.mul _ (F.mul _ (Q.coeff (a + (Q.bound + 2) + 1) (Q.bound + 2))) = _
    rw [Q.zero_above _ _ (Or.inl (by omega)), f_mul_zero, f_mul_zero]
  rw [hN, f_add_zero, F.add_comm, ← fs_add]
  apply fs_zero
  intro t _
  have hs := absorb a t
  show F.add (F.mul (F.mul (F.negOnePow (t + 1)) _) _) (F.mul (F.mul (F.negOnePow (0 + t)) _) _) = _
  simp only [Nat.zero_add]
  rw [choose_self, choose_self, Nat.mul_one, Nat.mul_one, hs,
    castNat_mul F (a + t + 1)]
  show F.add (F.mul (F.mul (F.neg (F.negOnePow t)) _) _) _ = _
  clear e0 e1 hN hb g h
  simp only [mul_eq, neg_eq, add_eq, zero_eq]
  grind

/-- anti-homomorphism on the generator d: tau(d Q) = -(tau(Q) d) = tau(Q) tau(d). -/
theorem tau_mulD (Q : Weyl1 F) :
    (Weyl1.mul (Weyl1.D F) Q).tau.equiv (Weyl1.neg (Weyl1.mul Q.tau (Weyl1.D F))) := by
  intro a b
  show _ = F.neg _
  cases b with
  | zero => rw [tau_mulD_zero, mulD_right_coeff_zero, f_neg_zero]
  | succ b => rw [tau_mulD_succ, mulD_right_coeff]

end S20

end OMA.S_mo_269864.D211B



namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S21
variable (F : CharZeroField.{u})

/-- associativity with x on the left: ((x P) Q) ~ x (P Q). -/
theorem assoc_X_succ (P Q : Weyl1 F) (a b : Nat) :
    (Weyl1.mul (Weyl1.mul (Weyl1.X F) P) Q).coeff (a + 1) b =
      (Weyl1.mul (Weyl1.X F) (Weyl1.mul P Q)).coeff (a + 1) b := by
  have hb : (Weyl1.mul (Weyl1.X F) P).bound = 2 + P.bound := rfl
  rw [mulX_left_coeff, mul_coeff_bound F _ Q (P.bound + 2) (by rw [hb]; omega),
    mul_coeff_bound F P Q (P.bound + 2) (by omega)]
  apply fs_congr; intro r _
  rw [fs_shift F (a + 1)]
  rw [fs_zero F (b + 1) _ (fun k _ => by
    show F.mul _ (F.mul ((Weyl1.mul (Weyl1.X F) P).coeff 0 (k + r)) _) = _
    rw [mulX_left_coeff_zero, f_zero_mul, f_mul_zero]), F.zero_add]
  apply fs_congr; intro j hj
  apply fs_congr; intro k _
  show F.mul (F.castNat (fact r * choose (k + r) r * choose (a + 1 - (j + 1) + r) r))
    (F.mul ((Weyl1.mul (Weyl1.X F) P).coeff (j + 1) (k + r)) (Q.coeff (a + 1 - (j + 1) + r) (b - k))) = _
  rw [mulX_left_coeff, show a + 1 - (j + 1) = a - j by omega]

theorem assoc_X_zero (P Q : Weyl1 F) (b : Nat) :
    (Weyl1.mul (Weyl1.mul (Weyl1.X F) P) Q).coeff 0 b = F.zero := by
  rw [mul_coeff]
  apply fs_zero; intro r _
  apply fs_zero; intro j hj
  apply fs_zero; intro k _
  have : j = 0 := by omega
  subst this
  rw [mulX_left_coeff_zero, f_zero_mul, f_mul_zero]

theorem assoc_X (P Q : Weyl1 F) :
    (Weyl1.mul (Weyl1.mul (Weyl1.X F) P) Q).equiv (Weyl1.mul (Weyl1.X F) (Weyl1.mul P Q)) := by
  intro a b
  cases a with
  | zero => rw [assoc_X_zero, mulX_left_coeff_zero]
  | succ a => exact assoc_X_succ F P Q a b

end S21

end OMA.S_mo_269864.D211B



namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S22
variable (F : CharZeroField.{u})

/-- associativity with d on the right: (P Q) d ~ P (Q d). -/
theorem assoc_D_right_succ (P Q : Weyl1 F) (a c : Nat) :
    (Weyl1.mul P (Weyl1.mul Q (Weyl1.D F))).coeff a (c + 1) =
      (Weyl1.mul (Weyl1.mul P Q) (Weyl1.D F)).coeff a (c + 1) := by
  rw [mulD_right_coeff, mul_coeff, mul_coeff]
  apply fs_congr; intro r _
  apply fs_congr; intro j _
  rw [fs_succ]
  rw [show F.mul (F.castNat (fact r * choose ((c + 1) + r) r * choose (a - j + r) r))
      (F.mul (P.coeff j ((c + 1) + r)) ((Weyl1.mul Q (Weyl1.D F)).coeff (a - j + r) (c + 1 - (c + 1)))) = F.zero by
    rw [Nat.sub_self, mulD_right_coeff_zero, f_mul_zero, f_mul_zero], f_add_zero]
  apply fs_congr; intro k hk
  show F.mul _ (F.mul _ ((Weyl1.mul Q (Weyl1.D F)).coeff (a - j + r) (c + 1 - k))) = _
  rw [show c + 1 - k = (c - k) + 1 by omega, mulD_right_coeff]

theorem assoc_D_right_zero (P Q : Weyl1 F) (a : Nat) :
    (Weyl1.mul P (Weyl1.mul Q (Weyl1.D F))).coeff a 0 = F.zero := by
  rw [mul_coeff]
  apply fs_zero; intro r _
  apply fs_zero; intro j _
  apply fs_zero; intro k hk
  have : k = 0 := by omega
  subst this
  show F.mul _ (F.mul _ ((Weyl1.mul Q (Weyl1.D F)).coeff (a - j + r) 0)) = _
  rw [mulD_right_coeff_zero, f_mul_zero, f_mul_zero]

theorem assoc_D_right (P Q : Weyl1 F) :
    (Weyl1.mul P (Weyl1.mul Q (Weyl1.D F))).equiv (Weyl1.mul (Weyl1.mul P Q) (Weyl1.D F)) := by
  intro a c
  cases c with
  | zero => rw [assoc_D_right_zero, mulD_right_coeff_zero]
  | succ c => exact assoc_D_right_succ F P Q a c

end S22

end OMA.S_mo_269864.D211B



namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section S23
variable (F : CharZeroField.{u})

theorem eqv_refl (P : Weyl1 F) : P.equiv P := fun _ _ => rfl

theorem eqv_symm {P Q : Weyl1 F} (h : P.equiv Q) : Q.equiv P := fun a b => (h a b).symm

theorem eqv_trans {P Q R : Weyl1 F} (h1 : P.equiv Q) (h2 : Q.equiv R) : P.equiv R :=
  fun a b => (h1 a b).trans (h2 a b)

/-- tau(Q x) ~ x tau(Q). -/
theorem tau_mulX_right (Q : Weyl1 F) :
    (Weyl1.mul Q (Weyl1.X F)).tau.equiv (Weyl1.mul (Weyl1.X F) Q.tau) := by
  have h1 : (Weyl1.mul (Weyl1.X F) Q.tau).tau.equiv (Weyl1.mul Q (Weyl1.X F)) :=
    eqv_trans F (tau_mulX F Q.tau) (mul_congr_left F _ _ _ (tau_tau F Q))
  exact eqv_trans F (eqv_symm F (tau_congr F _ _ h1)) (tau_tau F _)

/-- tau(Q d) ~ -(d tau(Q)). -/
theorem tau_mulD_right (Q : Weyl1 F) :
    (Weyl1.mul Q (Weyl1.D F)).tau.equiv (Weyl1.neg (Weyl1.mul (Weyl1.D F) Q.tau)) := by
  have h1 : (Weyl1.mul (Weyl1.D F) Q.tau).tau.equiv (Weyl1.neg (Weyl1.mul Q (Weyl1.D F))) :=
    fun a b => by
      rw [tau_mulD F Q.tau a b]
      show F.neg _ = F.neg _
      rw [mul_congr_left F _ _ _ (tau_tau F Q) a b]
  have h2 := tau_congr F _ _ h1
  have h3 := tau_neg F (Weyl1.mul Q (Weyl1.D F))
  intro a b
  have e1 := h2 a b
  have e2 := h3 a b
  have e3 := tau_tau F (Weyl1.mul (Weyl1.D F) Q.tau) a b
  rw [e3, e2] at e1
  show _ = F.neg _
  rw [e1]
  show _ = F.neg (F.neg _)
  rw [f_neg_neg]

end S23

end OMA.S_mo_269864.D211B



namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section V1
variable (F : CharZeroField.{u})

/-- monomial x^a d^b. -/
def mono (a b : Nat) : Weyl1 F where
  coeff := fun i j => if i = a ∧ j = b then F.one else F.zero
  bound := a + b + 1
  zero_above := fun i j h => by
    have : ¬ (i = a ∧ j = b) := by omega
    simp [this]

theorem mono_coeff (a b i j : Nat) :
    (mono F a b).coeff i j = if i = a ∧ j = b then F.one else F.zero := rfl

theorem mono_ne (a b i j : Nat) (h : ¬ (i = a ∧ j = b)) : (mono F a b).coeff i j = F.zero := by
  rw [mono_coeff, if_neg h]

theorem add_congr {P P' Q Q' : Weyl1 F} (h1 : P.equiv P') (h2 : Q.equiv Q') :
    (Weyl1.add P Q).equiv (Weyl1.add P' Q') := fun a b => by
  show F.add _ _ = F.add _ _
  rw [h1 a b, h2 a b]

theorem scale_congr (c : F.Carrier) {P P' : Weyl1 F} (h : P.equiv P') :
    (Weyl1.scale c P).equiv (Weyl1.scale c P') := fun a b => by
  show F.mul _ _ = F.mul _ _
  rw [h a b]

theorem neg_congr {P P' : Weyl1 F} (h : P.equiv P') :
    (Weyl1.neg P).equiv (Weyl1.neg P') := fun a b => by
  show F.neg _ = F.neg _
  rw [h a b]

theorem mul_congr {P P' Q Q' : Weyl1 F} (h1 : P.equiv P') (h2 : Q.equiv Q') :
    (Weyl1.mul P Q).equiv (Weyl1.mul P' Q') :=
  eqv_trans F (mul_congr_left F _ _ _ h1) (mul_congr_right F _ _ _ h2)

theorem mul_zero_left (Q : Weyl1 F) : (Weyl1.mul (Weyl1.zero F) Q).equiv (Weyl1.zero F) := by
  intro a b
  rw [mul_coeff]
  apply fs_zero; intro r _
  apply fs_zero; intro j _
  apply fs_zero; intro k _
  show F.mul _ (F.mul F.zero _) = F.zero
  rw [f_zero_mul, f_mul_zero]

theorem mul_zero_right (P : Weyl1 F) : (Weyl1.mul P (Weyl1.zero F)).equiv (Weyl1.zero F) := by
  intro a b
  rw [mul_coeff]
  apply fs_zero; intro r _
  apply fs_zero; intro j _
  apply fs_zero; intro k _
  show F.mul _ (F.mul _ F.zero) = F.zero
  rw [f_mul_zero, f_mul_zero]

theorem neg_eq_scale (P : Weyl1 F) : (Weyl1.neg P).equiv (Weyl1.scale (F.neg F.one) P) := by
  intro a b
  show F.neg _ = F.mul _ _
  simp only [neg_eq, mul_eq, one_eq]
  grind

theorem mul_neg_right (P Q : Weyl1 F) :
    (Weyl1.mul P (Weyl1.neg Q)).equiv (Weyl1.neg (Weyl1.mul P Q)) :=
  eqv_trans F (mul_congr_right F _ _ _ (neg_eq_scale F Q))
    (eqv_trans F (mul_scale_right F _ _ _) (eqv_symm F (neg_eq_scale F _)))

theorem mul_neg_left (P Q : Weyl1 F) :
    (Weyl1.mul (Weyl1.neg P) Q).equiv (Weyl1.neg (Weyl1.mul P Q)) :=
  eqv_trans F (mul_congr_left F _ _ _ (neg_eq_scale F P))
    (eqv_trans F (mul_scale_left F _ _ _) (eqv_symm F (neg_eq_scale F _)))

theorem weyl1Sum_coeff (f : Nat → Weyl1 F) (a b : Nat) : ∀ n : Nat,
    (weyl1Sum F n f).coeff a b = fieldSum F n (fun i => (f i).coeff a b)
  | 0 => rfl
  | n + 1 => by
    show F.add _ _ = F.add _ _
    rw [weyl1Sum_coeff f a b n]

theorem decomp (P : Weyl1 F) :
    P.equiv (weyl1Sum F P.bound (fun i => weyl1Sum F P.bound (fun j =>
      Weyl1.scale (P.coeff i j) (mono F i j)))) := by
  intro a b
  rw [weyl1Sum_coeff]
  refine Classical.byCases (fun hab : a < P.bound ∧ b < P.bound => ?_) (fun hab => ?_)
  · rw [fs_single F _ _ a hab.1]
    · rw [weyl1Sum_coeff, fs_single F _ _ b hab.2]
      · show _ = F.mul _ ((mono F a b).coeff a b)
        rw [mono_coeff, if_pos ⟨rfl, rfl⟩, f_mul_one]
      · intro j _ hj
        show F.mul _ ((mono F a j).coeff a b) = _
        rw [mono_ne F _ _ _ _ (by omega), f_mul_zero]
    · intro i _ hi
      rw [weyl1Sum_coeff]
      apply fs_zero; intro j _
      show F.mul _ ((mono F i j).coeff a b) = _
      rw [mono_ne F _ _ _ _ (by omega), f_mul_zero]
  · rw [P.zero_above a b (by omega)]
    apply Eq.symm
    apply fs_zero; intro i hi
    rw [weyl1Sum_coeff]
    apply fs_zero; intro j hj
    show F.mul _ ((mono F i j).coeff a b) = _
    rw [mono_ne F _ _ _ _ (by omega), f_mul_zero]

theorem X_mono (a b : Nat) : (Weyl1.mul (Weyl1.X F) (mono F a b)).equiv (mono F (a + 1) b) := by
  intro i j
  cases i with
  | zero => rw [mulX_left_coeff_zero, mono_ne F _ _ _ _ (by omega)]
  | succ i =>
    rw [mulX_left_coeff, mono_coeff, mono_coeff]
    by_cases h : i = a ∧ j = b
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem D_mono (b : Nat) : (Weyl1.mul (Weyl1.D F) (mono F 0 b)).equiv (mono F 0 (b + 1)) := by
  intro i j
  cases j with
  | zero => rw [mulD_left_coeff_zero, mono_ne F _ _ _ _ (by omega), f_mul_zero,
      mono_ne F _ _ _ _ (by omega)]
  | succ j =>
    rw [mulD_left_coeff, mono_ne F 0 b (i + 1) (j + 1) (by omega), f_mul_zero, f_add_zero,
      mono_coeff, mono_coeff]
    by_cases h : i = 0 ∧ j = b
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem mono00 : (mono F 0 0).equiv (Weyl1.one F) := fun _ _ => rfl

/-- induction principle over the Weyl algebra. -/
theorem weyl_ind (Pr : Weyl1 F → Prop) (hcongr : ∀ P P', P.equiv P' → Pr P → Pr P')
    (hzero : Pr (Weyl1.zero F)) (hadd : ∀ P Q, Pr P → Pr Q → Pr (Weyl1.add P Q))
    (hscale : ∀ c P, Pr P → Pr (Weyl1.scale c P)) (hD : ∀ b, Pr (mono F 0 b))
    (hX : ∀ P, Pr P → Pr (Weyl1.mul (Weyl1.X F) P)) : ∀ P, Pr P := by
  have hm : ∀ a b, Pr (mono F a b) := by
    intro a b
    induction a with
    | zero => exact hD b
    | succ a ih => exact hcongr _ _ (X_mono F a b) (hX _ ih)
  have hs : ∀ (f : Nat → Weyl1 F), (∀ i, Pr (f i)) → ∀ n, Pr (weyl1Sum F n f) := by
    intro f hf n
    induction n with
    | zero => exact hzero
    | succ n ih => exact hadd _ _ ih (hf n)
  intro P
  exact hcongr _ _ (eqv_symm F (decomp F P))
    (hs _ (fun i => hs _ (fun j => hscale _ _ (hm i j)) _) _)

theorem N1 (a r k : Nat) :
    (a + 1) * (fact r * k * choose (a + 1 + r) r) = fact (r + 1) * k * choose (a + r + 1) (r + 1) := by
  have h : (a + 1) * (fact r * choose (a + 1 + r) r) = fact (r + 1) * choose (a + r + 1) (r + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (fact_pos a)
    have h1 := cmf (a + 1) r
    have h2 := cmf a (r + 1)
    rw [fact_succ a] at h1
    rw [show a + (r + 1) = a + r + 1 by omega] at h2
    rw [show a + 1 + r = a + r + 1 by omega] at h1 ⊢
    calc (a + 1) * (fact r * choose (a + r + 1) r) * fact a
        = choose (a + r + 1) r * fact r * ((a + 1) * fact a) := by
          simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      _ = fact (a + r + 1) := h1
      _ = choose (a + r + 1) (r + 1) * fact (r + 1) * fact a := h2.symm
      _ = fact (r + 1) * choose (a + r + 1) (r + 1) * fact a := by
          simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  calc (a + 1) * (fact r * k * choose (a + 1 + r) r)
      = k * ((a + 1) * (fact r * choose (a + 1 + r) r)) := by
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    _ = k * (fact (r + 1) * choose (a + r + 1) (r + 1)) := by rw [h]
    _ = fact (r + 1) * k * choose (a + r + 1) (r + 1) := by
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

/-- closed form of d^b * Q. -/
theorem mono0_mul_coeff (b : Nat) (Q : Weyl1 F) (a c : Nat) :
    (Weyl1.mul (mono F 0 b) Q).coeff a c =
      fieldSum F (b + 1) (fun r => if b ≤ c + r then
        F.mul (F.castNat (fact r * choose b r * choose (a + r) r)) (Q.coeff (a + r) (c + r - b))
        else F.zero) := by
  rw [mul_coeff_bound F _ Q (b + 1) (by show 0 + b + 1 ≤ b + 1; omega)]
  rw [fs_trunc F (b + 1) (b + 1 + 1) _ (by omega)]
  · apply fs_congr; intro r hr
    rw [fs_single F _ _ 0 (by omega)]
    · by_cases hc : b ≤ c + r
      · rw [if_pos hc, fs_single F _ _ (b - r) (by omega)]
        · rw [mono_coeff, if_pos (by omega), F.one_mul,
            show b - r + r = b by omega, show c - (b - r) = c + r - b by omega,
            show a - 0 + r = a + r by omega]
        · intro k _ hk
          rw [mono_ne F _ _ _ _ (by omega), f_zero_mul, f_mul_zero]
      · rw [if_neg hc]
        apply fs_zero; intro k hk
        rw [mono_ne F _ _ _ _ (by omega), f_zero_mul, f_mul_zero]
    · intro j _ hj
      apply fs_zero; intro k _
      rw [mono_ne F _ _ _ _ (by omega), f_zero_mul, f_mul_zero]
  · intro r hr1 hr2
    apply fs_zero; intro j _
    apply fs_zero; intro k _
    rw [mono_ne F _ _ _ _ (by omega), f_zero_mul, f_mul_zero]

theorem castmul (n w : Nat) (q : F.Carrier) :
    F.mul (F.castNat n) (F.mul (F.castNat w) q) = F.mul (F.castNat (n * w)) q := by
  rw [castNat_mul, F.mul_assoc]

theorem comb (h k g : Nat → F.Carrier) (n : Nat)
    (e : ∀ r, r < n + 1 → g r = F.add (h r) (k r)) (hl : h n = F.zero) :
    F.add (fieldSum F n h) (fieldSum F (n + 1) k) = fieldSum F (n + 1) g := by
  rw [fs_congr F (n + 1) g _ e, fs_add, fs_succ F n h, hl, f_add_zero]

theorem D_mono0_mul (b : Nat) (Q : Weyl1 F) :
    (Weyl1.mul (Weyl1.D F) (Weyl1.mul (mono F 0 b) Q)).equiv (Weyl1.mul (mono F 0 (b + 1)) Q) := by
  intro a c
  cases c with
  | zero =>
    rw [mulD_left_coeff_zero, mono0_mul_coeff, mono0_mul_coeff]
    rw [fs_single F _ _ b (by omega), fs_single F _ _ (b + 1) (by omega)]
    · rw [if_pos (by omega), if_pos (by omega), castmul, choose_self, choose_self, N1,
        show a + 1 + b = a + (b + 1) by omega, show 0 + b - b = 0 + (b + 1) - (b + 1) by omega,
        show a + b + 1 = a + (b + 1) by omega]
    · intro j _ hj
      rw [if_neg (by omega)]
    · intro j _ hj
      rw [if_neg (by omega)]
  | succ c =>
    rw [mulD_left_coeff, mono0_mul_coeff, mono0_mul_coeff, mono0_mul_coeff]
    rw [fs_shift F (b + 1), fs_shift F b, ← fs_mul_left, F.add_assoc]
    congr 1
    · by_cases h : b ≤ c
      · rw [if_pos (by omega), if_pos (by omega), show c + 1 + 0 - (b + 1) = c + 0 - b by omega]
        simp only [choose_zero]
      · rw [if_neg (by omega), if_neg (by omega)]
    · refine comb F _ _ _ b ?_ ?_
      · intro r _

        by_cases hc : b ≤ c + r + 1
        · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), castmul, N1, choose_succ]
          simp only [show a + (r + 1) = a + r + 1 by omega, show a + 1 + r = a + r + 1 by omega,
            show c + (r + 1) - b = c + r + 1 - b by omega, show c + 1 + r - b = c + r + 1 - b by omega,
            show c + 1 + (r + 1) - (b + 1) = c + r + 1 - b by omega]
          rw [Nat.mul_add, Nat.add_mul, castNat_add, f_right_distrib, F.add_comm]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), f_mul_zero, F.zero_add]
      · skip
        by_cases hc : b ≤ c + (b + 1)
        · rw [if_pos hc, choose_lt b (b + 1) (by omega), Nat.mul_zero, Nat.zero_mul, castNat_zero,
            f_zero_mul]
        · rw [if_neg hc]

end V1

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section V2
variable (F : CharZeroField.{u})

theorem DX_comm (S : Weyl1 F) :
    (Weyl1.mul (Weyl1.D F) (Weyl1.mul (Weyl1.X F) S)).equiv
      (Weyl1.add (Weyl1.mul (Weyl1.X F) (Weyl1.mul (Weyl1.D F) S)) S) := by
  intro a c
  show _ = F.add _ _
  cases c with
  | zero =>
    rw [mulD_left_coeff_zero, mulX_left_coeff]
    cases a with
    | zero => rw [mulX_left_coeff_zero, F.zero_add, castNat_one]; rw [F.one_mul]
    | succ a =>
      rw [mulX_left_coeff, mulD_left_coeff_zero]
      show F.mul (F.add (F.castNat (a + 1)) F.one) _ = _
      simp only [add_eq, mul_eq, one_eq]
      grind
  | succ c =>
    rw [mulD_left_coeff, mulX_left_coeff]
    cases a with
    | zero => rw [mulX_left_coeff_zero, mulX_left_coeff_zero, F.zero_add, F.zero_add, castNat_one, F.one_mul]
    | succ a =>
      rw [mulX_left_coeff, mulX_left_coeff, mulD_left_coeff]
      show F.add _ (F.mul (F.add (F.castNat (a + 1)) F.one) _) = _
      simp only [add_eq, mul_eq, one_eq]
      grind

theorem assoc_D_left : ∀ P Q : Weyl1 F,
    (Weyl1.mul (Weyl1.mul (Weyl1.D F) P) Q).equiv (Weyl1.mul (Weyl1.D F) (Weyl1.mul P Q)) := by
  refine weyl_ind F (fun P => ∀ Q : Weyl1 F,
    (Weyl1.mul (Weyl1.mul (Weyl1.D F) P) Q).equiv (Weyl1.mul (Weyl1.D F) (Weyl1.mul P Q))) ?_ ?_ ?_ ?_ ?_ ?_
  · intro P P' h hP Q
    exact eqv_trans F (mul_congr_left F _ _ _ (mul_congr_right F _ _ _ (eqv_symm F h)))
      (eqv_trans F (hP Q) (mul_congr_right F _ _ _ (mul_congr_left F _ _ _ h)))
  · intro Q
    exact eqv_trans F (mul_congr_left F _ _ _ (mul_zero_right F _))
      (eqv_trans F (mul_zero_left F _) (eqv_trans F (eqv_symm F (mul_zero_right F (Weyl1.D F)))
        (mul_congr_right F _ _ _ (eqv_symm F (mul_zero_left F Q)))))
  · intro P P' hP hP' Q
    exact eqv_trans F (mul_congr_left F _ _ _ (mul_add_right F _ _ _))
      (eqv_trans F (mul_add_left F _ _ _) (eqv_trans F (add_congr F (hP Q) (hP' Q))
        (eqv_trans F (eqv_symm F (mul_add_right F _ _ _))
          (mul_congr_right F _ _ _ (eqv_symm F (mul_add_left F _ _ _))))))
  · intro c P hP Q
    exact eqv_trans F (mul_congr_left F _ _ _ (mul_scale_right F _ _ _))
      (eqv_trans F (mul_scale_left F _ _ _) (eqv_trans F (scale_congr F c (hP Q))
        (eqv_trans F (eqv_symm F (mul_scale_right F _ _ _))
          (mul_congr_right F _ _ _ (eqv_symm F (mul_scale_left F _ _ _))))))
  · intro b Q
    exact eqv_trans F (mul_congr_left F _ _ _ (D_mono F b)) (eqv_symm F (D_mono0_mul F b Q))
  · intro P hP Q
    -- (D(XP))Q ~ (X(DP) + P)Q ~ X((DP)Q) + PQ ~ X(D(PQ)) + PQ ~ D(X(PQ)) ~ D((XP)Q)
    exact eqv_trans F (mul_congr_left F _ _ _ (DX_comm F P))
      (eqv_trans F (mul_add_left F _ _ _)
        (eqv_trans F (add_congr F (eqv_trans F (assoc_X F _ _) (mul_congr_right F _ _ _ (hP Q))) (eqv_refl F _))
          (eqv_trans F (eqv_symm F (DX_comm F _))
            (mul_congr_right F _ _ _ (eqv_symm F (assoc_X F _ _))))))

theorem assoc : ∀ P Q R : Weyl1 F,
    (Weyl1.mul (Weyl1.mul P Q) R).equiv (Weyl1.mul P (Weyl1.mul Q R)) := by
  refine weyl_ind F (fun P => ∀ Q R : Weyl1 F,
    (Weyl1.mul (Weyl1.mul P Q) R).equiv (Weyl1.mul P (Weyl1.mul Q R))) ?_ ?_ ?_ ?_ ?_ ?_
  · intro P P' h hP Q R
    exact eqv_trans F (mul_congr_left F _ _ _ (mul_congr_left F _ _ _ (eqv_symm F h)))
      (eqv_trans F (hP Q R) (mul_congr_left F _ _ _ h))
  · intro Q R
    exact eqv_trans F (mul_congr_left F _ _ _ (mul_zero_left F _))
      (eqv_trans F (mul_zero_left F _) (eqv_symm F (mul_zero_left F _)))
  · intro P P' hP hP' Q R
    exact eqv_trans F (mul_congr_left F _ _ _ (mul_add_left F _ _ _))
      (eqv_trans F (mul_add_left F _ _ _) (eqv_trans F (add_congr F (hP Q R) (hP' Q R))
        (eqv_symm F (mul_add_left F _ _ _))))
  · intro c P hP Q R
    exact eqv_trans F (mul_congr_left F _ _ _ (mul_scale_left F _ _ _))
      (eqv_trans F (mul_scale_left F _ _ _) (eqv_trans F (scale_congr F c (hP Q R))
        (eqv_symm F (mul_scale_left F _ _ _))))
  · intro b
    induction b with
    | zero =>
      intro Q R
      exact eqv_trans F (mul_congr_left F _ _ _ (fun i j => one_mul_coeff F Q i j))
        (fun i j => (one_mul_coeff F _ i j).symm)
    | succ b ih =>
      intro Q R
      have hm := eqv_symm F (D_mono F b)
      exact eqv_trans F (mul_congr_left F _ _ _ (mul_congr_left F _ _ _ hm))
        (eqv_trans F (mul_congr_left F _ _ _ (assoc_D_left F _ _))
          (eqv_trans F (assoc_D_left F _ _)
            (eqv_trans F (mul_congr_right F _ _ _ (ih Q R))
              (eqv_trans F (eqv_symm F (assoc_D_left F _ _)) (mul_congr_left F _ _ _ (eqv_symm F hm))))))
  · intro P hP Q R
    exact eqv_trans F (mul_congr_left F _ _ _ (assoc_X F _ _))
      (eqv_trans F (assoc_X F _ _) (eqv_trans F (mul_congr_right F _ _ _ (hP Q R))
        (eqv_symm F (assoc_X F _ _))))

theorem tau_zero : (Weyl1.zero F).tau.equiv (Weyl1.zero F) := by
  intro a b
  rw [tau_coeff]
  apply fs_zero; intro r _
  show F.mul _ F.zero = F.zero
  rw [f_mul_zero]

theorem tau_one : (Weyl1.one F).tau.equiv (Weyl1.one F) := by
  intro a b
  rw [tau_coeff]
  show fieldSum F (1 + 1) _ = _
  rw [fs_succ, fs_succ]
  show F.add (F.add F.zero _) _ = _
  rw [F.zero_add, one_coeff_ne F (a + 1) (b + 1) (by omega), f_mul_zero, f_add_zero]
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    show F.mul (F.mul F.one (F.castNat (1 * 1 * 1))) F.one = F.one
    rw [show 1 * 1 * 1 = 1 by rfl, castNat_one, F.one_mul, F.one_mul]
  · rw [one_coeff_ne F _ _ (by omega), one_coeff_ne F _ _ h, f_mul_zero]

theorem tau_anti : ∀ P Q : Weyl1 F, (Weyl1.mul P Q).tau.equiv (Weyl1.mul Q.tau P.tau) := by
  refine weyl_ind F (fun P => ∀ Q : Weyl1 F,
    (Weyl1.mul P Q).tau.equiv (Weyl1.mul Q.tau P.tau)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro P P' h hP Q
    exact eqv_trans F (tau_congr F _ _ (mul_congr_left F _ _ _ (eqv_symm F h)))
      (eqv_trans F (hP Q) (mul_congr_right F _ _ _ (tau_congr F _ _ h)))
  · intro Q
    exact eqv_trans F (tau_congr F _ _ (mul_zero_left F _)) (eqv_trans F (tau_zero F)
      (eqv_trans F (eqv_symm F (mul_zero_right F Q.tau)) (mul_congr_right F _ _ _ (eqv_symm F (tau_zero F)))))
  · intro P P' hP hP' Q
    exact eqv_trans F (tau_congr F _ _ (mul_add_left F _ _ _))
      (eqv_trans F (tau_add F _ _) (eqv_trans F (add_congr F (hP Q) (hP' Q))
        (eqv_trans F (eqv_symm F (mul_add_right F _ _ _))
          (mul_congr_right F _ _ _ (eqv_symm F (tau_add F _ _))))))
  · intro c P hP Q
    exact eqv_trans F (tau_congr F _ _ (mul_scale_left F _ _ _))
      (eqv_trans F (tau_scale F _ _) (eqv_trans F (scale_congr F c (hP Q))
        (eqv_trans F (eqv_symm F (mul_scale_right F _ _ _))
          (mul_congr_right F _ _ _ (eqv_symm F (tau_scale F _ _))))))
  · intro b
    induction b with
    | zero =>
      intro Q
      exact eqv_trans F (tau_congr F _ _ (fun i j => one_mul_coeff F Q i j))
        (eqv_trans F (fun i j => (mul_one_coeff F _ i j).symm)
          (mul_congr_right F _ _ _ (eqv_trans F (eqv_symm F (tau_one F)) (tau_congr F _ _ (eqv_symm F (mono00 F))))))
    | succ b ih =>
      intro Q
      have hm := eqv_symm F (D_mono F b)
      -- tau((D M) Q) ~ tau(D (M Q)) ~ -(tau(MQ) D) ~ -((tau Q tau M) D) ~ -(tau Q (tau M D)) ~ tau Q (-(tau M D)) ~ tau Q tau(D M)
      exact eqv_trans F (tau_congr F _ _ (mul_congr_left F _ _ _ hm))
        (eqv_trans F (tau_congr F _ _ (assoc_D_left F _ _))
          (eqv_trans F (tau_mulD F _)
            (eqv_trans F (neg_congr F (mul_congr_left F _ _ _ (ih Q)))
              (eqv_trans F (neg_congr F (assoc F _ _ _))
                (eqv_trans F (eqv_symm F (mul_neg_right F _ _))
                  (mul_congr_right F _ _ _ (eqv_trans F (eqv_symm F (tau_mulD F _))
                    (tau_congr F _ _ (eqv_symm F hm)))))))))
  · intro P hP Q
    exact eqv_trans F (tau_congr F _ _ (assoc_X F _ _))
      (eqv_trans F (tau_mulX F _) (eqv_trans F (mul_congr_left F _ _ _ (hP Q))
        (eqv_trans F (assoc F _ _ _) (mul_congr_right F _ _ _ (eqv_symm F (tau_mulX F _))))))

end V2

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

theorem exists_max (f : Nat → Prop) (N : Nat) (hb : ∀ n, N ≤ n → ¬ f n) (n0 : Nat) (h0 : f n0) :
    ∃ m, f m ∧ ∀ n, m < n → ¬ f n := by
  induction N generalizing n0 with
  | zero => exact absurd h0 (hb n0 (Nat.zero_le _))
  | succ N ih =>
    refine Classical.byCases (fun hN : f N => ⟨N, hN, fun n hn => hb n (by omega)⟩) (fun hN => ?_)
    exact ih (fun n hn => by
      refine Classical.byCases (fun he : n = N => he ▸ hN) (fun he => hb n (by omega))) n0 h0

section V3
variable (F : CharZeroField.{u})

theorem term_zero_P (w : F.Carrier) (p q : F.Carrier) (h : p = F.zero) : F.mul w (F.mul p q) = F.zero := by
  rw [h, f_zero_mul, f_mul_zero]

theorem term_zero_Q (w : F.Carrier) (p q : F.Carrier) (h : q = F.zero) : F.mul w (F.mul p q) = F.zero := by
  rw [h, f_mul_zero, f_mul_zero]

theorem ne_zero_of_not_equiv {P : Weyl1 F} (h : ¬ P.equiv (Weyl1.zero F)) :
    ∃ a b, P.coeff a b ≠ F.zero :=
  Classical.byContradiction fun hn => h fun a b =>
    Classical.byContradiction fun hab => hn ⟨a, b, hab⟩

/-- lex-maximal nonzero coefficient. -/
theorem lexmax (P : Weyl1 F) (h : ¬ P.equiv (Weyl1.zero F)) :
    ∃ A B, P.coeff A B ≠ F.zero ∧ (∀ a b, A < a → P.coeff a b = F.zero) ∧
      (∀ b, B < b → P.coeff A b = F.zero) := by
  obtain ⟨a0, b0, h0⟩ := ne_zero_of_not_equiv F h
  obtain ⟨A, ⟨b1, hA⟩, hAm⟩ := exists_max (fun a => ∃ b, P.coeff a b ≠ F.zero) P.bound
    (fun n hn ⟨b, hb⟩ => hb (P.zero_above n b (Or.inl hn))) a0 ⟨b0, h0⟩
  obtain ⟨B, hB, hBm⟩ := exists_max (fun b => P.coeff A b ≠ F.zero) P.bound
    (fun n hn hb => hb (P.zero_above A n (Or.inr hn))) b1 hA
  refine ⟨A, B, hB, fun a b ha => ?_, fun b hb => ?_⟩
  · exact Classical.byContradiction fun hne => hAm a ha ⟨b, hne⟩
  · exact Classical.byContradiction fun hne => hBm b hb hne

theorem castNat_ne_zero_one : F.castNat (fact 0 * choose (0 + 0) 0 * choose (0 + 0) 0) = F.one := by
  show F.add F.zero F.one = F.one
  rw [F.zero_add]

theorem domain (P Q : Weyl1 F) (h : (Weyl1.mul P Q).equiv (Weyl1.zero F)) :
    P.equiv (Weyl1.zero F) ∨ Q.equiv (Weyl1.zero F) := by
  refine Classical.byContradiction fun hn => ?_
  have hP : ¬ P.equiv (Weyl1.zero F) := fun h' => hn (Or.inl h')
  have hQ : ¬ Q.equiv (Weyl1.zero F) := fun h' => hn (Or.inr h')
  obtain ⟨A1, B1, h1, hA1, hB1⟩ := lexmax F P hP
  obtain ⟨A2, B2, h2, hA2, hB2⟩ := lexmax F Q hQ
  have hc := h (A1 + A2) (B1 + B2)
  rw [mul_coeff] at hc
  rw [fs_single F _ _ 0 (by omega)] at hc
  · rw [fs_single F _ _ A1 (by omega)] at hc
    · rw [fs_single F _ _ B1 (by omega)] at hc
      · rw [show A1 + A2 - A1 + 0 = A2 by omega, show B1 + B2 - B1 = B2 by omega,
          show B1 + 0 = B1 by omega] at hc
        have e : F.castNat (fact 0 * choose B1 0 * choose A2 0) = F.one := by
          rw [choose_zero, choose_zero]; exact castNat_one F
        rw [e, F.one_mul] at hc
        exact mul_ne_zero' F h1 h2 hc
      · intro k _ hk
        by_cases hk' : B1 < k
        · exact term_zero_P F _ _ _ (hB1 _ (by omega))
        · exact term_zero_Q F _ _ _ (by rw [show A1 + A2 - A1 + 0 = A2 by omega]; exact hB2 _ (by omega))
    · intro j _ hj
      apply fs_zero; intro k _
      by_cases hj' : A1 < j
      · exact term_zero_P F _ _ _ (hA1 _ _ hj')
      · exact term_zero_Q F _ _ _ (hA2 _ _ (by omega))
  · intro r _ hr
    apply fs_zero; intro j hj
    apply fs_zero; intro k _
    by_cases hj' : A1 < j
    · exact term_zero_P F _ _ _ (hA1 _ _ hj')
    · exact term_zero_Q F _ _ _ (hA2 _ _ (by omega))

/-- degree-k homogeneous component. -/
def proj (k : Int) (P : Weyl1 F) : Weyl1 F where
  coeff := fun a b => if (b : Int) - (a : Int) = k then P.coeff a b else F.zero
  bound := P.bound
  zero_above := fun a b h => by
    by_cases hk : (b : Int) - (a : Int) = k
    · simp only [hk, if_true]; exact P.zero_above a b h
    · simp only [hk, if_false]

theorem proj_coeff (k : Int) (P : Weyl1 F) (a b : Nat) :
    (proj F k P).coeff a b = if (b : Int) - (a : Int) = k then P.coeff a b else F.zero := rfl

def homog (k : Int) (P : Weyl1 F) : Prop := ∀ a b, P.coeff a b ≠ F.zero → (b : Int) - (a : Int) = k

theorem proj_homog (k : Int) (P : Weyl1 F) : homog F k (proj F k P) := by
  intro a b h
  rw [proj_coeff] at h
  by_cases hk : (b : Int) - (a : Int) = k
  · exact hk
  · rw [if_neg hk] at h; exact absurd rfl h

theorem homog_inV {k : Int} {P : Weyl1 F} (h : homog F k P) : P.inV k :=
  fun a b hab => Int.le_of_eq (h a b hab)

theorem proj_of_homog {k : Int} {P : Weyl1 F} (h : homog F k P) : (proj F k P).equiv P := by
  intro a b
  rw [proj_coeff]
  by_cases hk : (b : Int) - (a : Int) = k
  · rw [if_pos hk]
  · rw [if_neg hk]
    exact (Classical.byContradiction fun hne => hk (h a b (Ne.symm hne)))

theorem inV_mul {i j : Int} {P Q : Weyl1 F} (hP : P.inV i) (hQ : Q.inV j) :
    (Weyl1.mul P Q).inV (i + j) := by
  intro a b hab
  rw [mul_coeff] at hab
  obtain ⟨r, _, h1⟩ := fs_ne_zero F _ _ hab
  obtain ⟨a1, ha1, h2⟩ := fs_ne_zero F _ _ h1
  obtain ⟨b1, hb1, h3⟩ := fs_ne_zero F _ _ h2
  have hp : P.coeff a1 (b1 + r) ≠ F.zero := fun h => h3 (term_zero_P F _ _ _ h)
  have hq : Q.coeff (a - a1 + r) (b - b1) ≠ F.zero := fun h => h3 (term_zero_Q F _ _ _ h)
  have e1 := hP _ _ hp
  have e2 := hQ _ _ hq
  omega

theorem inV_mono {i j : Int} {P : Weyl1 F} (h : P.inV i) (hij : i ≤ j) : P.inV j :=
  fun a b hab => Int.le_trans (h a b hab) hij

theorem inV_congr {k : Int} {P P' : Weyl1 F} (h : P.equiv P') (hP : P.inV k) : P'.inV k :=
  fun a b hab => hP a b (by rw [h a b]; exact hab)

theorem inV_add {k : Int} {P Q : Weyl1 F} (hP : P.inV k) (hQ : Q.inV k) : (Weyl1.add P Q).inV k := by
  intro a b hab
  refine Classical.byCases (fun hp : P.coeff a b = F.zero => ?_) (fun hp => hP a b hp)
  refine hQ a b (fun hq => hab ?_)
  show F.add _ _ = F.zero
  rw [hp, hq, F.zero_add]

theorem inV_neg {k : Int} {P : Weyl1 F} (hP : P.inV k) : (Weyl1.neg P).inV k := by
  intro a b hab
  refine hP a b (fun hp => hab ?_)
  show F.neg _ = F.zero
  rw [hp, f_neg_zero]

theorem inV_scale {k : Int} (c : F.Carrier) {P : Weyl1 F} (hP : P.inV k) : (Weyl1.scale c P).inV k := by
  intro a b hab
  refine hP a b (fun hp => hab ?_)
  show F.mul _ _ = F.zero
  rw [hp, f_mul_zero]

theorem homog_congr {k : Int} {P P' : Weyl1 F} (h : P.equiv P') (hP : homog F k P) : homog F k P' :=
  fun a b hab => hP a b (by rw [h a b]; exact hab)

/-- top-degree product: if P in V^i, Q in V^j then proj_(i+j)(PQ) = proj_i P * proj_j Q. -/
theorem proj_mul_top {i j : Int} {P Q : Weyl1 F} (hP : P.inV i) (hQ : Q.inV j) :
    (proj F (i + j) (Weyl1.mul P Q)).equiv (Weyl1.mul (proj F i P) (proj F j Q)) := by
  intro a b
  rw [proj_coeff]
  by_cases hk : (b : Int) - (a : Int) = i + j
  · rw [if_pos hk, mul_coeff, mul_coeff]
    apply fs_congr; intro r _
    apply fs_congr; intro a1 ha1
    apply fs_congr; intro b1 hb1
    refine Classical.byCases (fun hp : P.coeff a1 (b1 + r) = F.zero => ?_) (fun hp => ?_)
    · rw [term_zero_P F _ _ _ hp, term_zero_P F _ _ _ (by rw [proj_coeff, hp]; split <;> rfl)]
    refine Classical.byCases (fun hq : Q.coeff (a - a1 + r) (b - b1) = F.zero => ?_) (fun hq => ?_)
    · rw [term_zero_Q F _ _ _ hq, term_zero_Q F _ _ _ (by rw [proj_coeff, hq]; split <;> rfl)]
    have e1 := hP _ _ hp
    have e2 := hQ _ _ hq
    rw [proj_coeff, proj_coeff, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg hk, mul_coeff]
    apply Eq.symm
    apply fs_zero; intro r _
    apply fs_zero; intro a1 ha1
    apply fs_zero; intro b1 hb1
    refine Classical.byCases (fun hp : (b1 + r : Int) - (a1 : Int) = i => ?_) (fun hp => ?_)
    · refine Classical.byCases (fun hq : ((b - b1 : Nat) : Int) - ((a - a1 + r : Nat) : Int) = j => ?_)
        (fun hq => ?_)
      · exfalso; apply hk; omega
      · exact term_zero_Q F _ _ _ (by rw [proj_coeff, if_neg hq])
    · exact term_zero_P F _ _ _ (by rw [proj_coeff, if_neg (by push_cast; exact hp)])

/-- product of homogeneous elements is homogeneous. -/
theorem homog_mul {i j : Int} {P Q : Weyl1 F} (hP : homog F i P) (hQ : homog F j Q) :
    homog F (i + j) (Weyl1.mul P Q) := by
  intro a b hab
  rw [mul_coeff] at hab
  obtain ⟨r, _, h1⟩ := fs_ne_zero F _ _ hab
  obtain ⟨a1, ha1, h2⟩ := fs_ne_zero F _ _ h1
  obtain ⟨b1, hb1, h3⟩ := fs_ne_zero F _ _ h2
  have hp : P.coeff a1 (b1 + r) ≠ F.zero := fun h => h3 (term_zero_P F _ _ _ h)
  have hq : Q.coeff (a - a1 + r) (b - b1) ≠ F.zero := fun h => h3 (term_zero_Q F _ _ _ h)
  have e1 := hP _ _ hp
  have e2 := hQ _ _ hq
  omega

theorem tau_homog {k : Int} {P : Weyl1 F} (h : homog F k P) : homog F k P.tau := by
  intro a b hab
  rw [tau_coeff] at hab
  obtain ⟨r, _, hr⟩ := fs_ne_zero F _ _ hab
  have hp : P.coeff (a + r) (b + r) ≠ F.zero := fun h' => hr (by rw [h', f_mul_zero])
  have := h _ _ hp
  omega

end V3

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section V4
variable (F : CharZeroField.{u})

def evalAt (p : Poly F) (W : Weyl1 F) : Weyl1 F :=
  weyl1Sum F p.bound (fun k => Weyl1.scale (p.coeff k) (Weyl1.pow W k))

theorem evalEuler_eq (p : Poly F) : Weyl1.evalEuler p = evalAt F p (Weyl1.euler F) := rfl

theorem wsum_congr (n : Nat) (f g : Nat → Weyl1 F) (h : ∀ k, k < n → (f k).equiv (g k)) :
    (weyl1Sum F n f).equiv (weyl1Sum F n g) := fun a b => by
  rw [weyl1Sum_coeff, weyl1Sum_coeff]
  exact fs_congr F n _ _ (fun k hk => h k hk a b)

theorem wsum_add (n : Nat) (f g : Nat → Weyl1 F) :
    (weyl1Sum F n (fun k => Weyl1.add (f k) (g k))).equiv
      (Weyl1.add (weyl1Sum F n f) (weyl1Sum F n g)) := fun a b => by
  rw [weyl1Sum_coeff]
  show _ = F.add _ _
  rw [weyl1Sum_coeff, weyl1Sum_coeff, ← fs_add]
  rfl

theorem wsum_scale (c : F.Carrier) (n : Nat) (f : Nat → Weyl1 F) :
    (weyl1Sum F n (fun k => Weyl1.scale c (f k))).equiv (Weyl1.scale c (weyl1Sum F n f)) :=
  fun a b => by
  rw [weyl1Sum_coeff]
  show _ = F.mul _ _
  rw [weyl1Sum_coeff, ← fs_mul_left]
  rfl

theorem mul_sum_left (Y : Weyl1 F) (f : Nat → Weyl1 F) : ∀ n : Nat,
    (Weyl1.mul (weyl1Sum F n f) Y).equiv (weyl1Sum F n (fun i => Weyl1.mul (f i) Y))
  | 0 => mul_zero_left F Y
  | n + 1 => eqv_trans F (mul_add_left F _ _ _) (add_congr F (mul_sum_left Y f n) (eqv_refl F _))

theorem mul_sum_right (Y : Weyl1 F) (f : Nat → Weyl1 F) : ∀ n : Nat,
    (Weyl1.mul Y (weyl1Sum F n f)).equiv (weyl1Sum F n (fun i => Weyl1.mul Y (f i)))
  | 0 => mul_zero_right F Y
  | n + 1 => eqv_trans F (mul_add_right F _ _ _) (add_congr F (mul_sum_right Y f n) (eqv_refl F _))

theorem evalAt_bound (p : Poly F) (W : Weyl1 F) (N : Nat) (hN : p.bound ≤ N) :
    (evalAt F p W).equiv (weyl1Sum F N (fun k => Weyl1.scale (p.coeff k) (Weyl1.pow W k))) :=
  fun a b => by
  rw [evalAt, weyl1Sum_coeff, weyl1Sum_coeff]
  apply fs_ext_bound F _ _ _ p.bound (Nat.le_refl _) hN
  intro j hj
  show F.mul _ _ = _
  rw [p.zero_above j hj, f_zero_mul]

theorem evalAt_congr {p p' : Poly F} (h : p.equiv p') (W : Weyl1 F) :
    (evalAt F p W).equiv (evalAt F p' W) :=
  eqv_trans F (evalAt_bound F p W (p.bound + p'.bound) (by omega))
    (eqv_trans F (fun a b => by
      rw [weyl1Sum_coeff, weyl1Sum_coeff]
      apply fs_congr; intro k _
      show F.mul _ _ = F.mul _ _
      rw [h k])
      (eqv_symm F (evalAt_bound F p' W (p.bound + p'.bound) (by omega))))

theorem pow_congr {W W' : Weyl1 F} (h : W.equiv W') : ∀ k, (Weyl1.pow W k).equiv (Weyl1.pow W' k)
  | 0 => eqv_refl F _
  | k + 1 => mul_congr F h (pow_congr h k)

theorem evalAt_congrW (p : Poly F) {W W' : Weyl1 F} (h : W.equiv W') :
    (evalAt F p W).equiv (evalAt F p W') :=
  wsum_congr F _ _ _ (fun k _ => scale_congr F _ (pow_congr F h k))

theorem evalAt_add (p q : Poly F) (W : Weyl1 F) :
    (evalAt F (Poly.add p q) W).equiv (Weyl1.add (evalAt F p W) (evalAt F q W)) := by
  have hb : (Poly.add p q).bound = max p.bound q.bound := rfl
  refine eqv_trans F (evalAt_bound F _ W (max p.bound q.bound) (by rw [hb]; exact Nat.le_refl _))
    (eqv_trans F ?_ (add_congr F (eqv_symm F (evalAt_bound F p W (max p.bound q.bound) (Nat.le_max_left _ _)))
      (eqv_symm F (evalAt_bound F q W (max p.bound q.bound) (Nat.le_max_right _ _)))))
  refine eqv_trans F ?_ (wsum_add F _ _ _)
  apply wsum_congr; intro k _ a b
  show F.mul (F.add _ _) _ = F.add (F.mul _ _) (F.mul _ _)
  rw [f_right_distrib]

theorem evalAt_scale (c : F.Carrier) (p : Poly F) (W : Weyl1 F) :
    (evalAt F (Poly.scale c p) W).equiv (Weyl1.scale c (evalAt F p W)) := by
  refine eqv_trans F ?_ (wsum_scale F _ _ _)
  apply wsum_congr; intro k _ a b
  show F.mul (F.mul _ _) _ = F.mul _ (F.mul _ _)
  rw [F.mul_assoc]

theorem evalAt_const (c : F.Carrier) (W : Weyl1 F) :
    (evalAt F (Poly.const F c) W).equiv (Weyl1.scale c (Weyl1.one F)) := fun a b => by
  show F.add F.zero (F.mul _ _) = F.mul _ _
  rw [F.zero_add]
  rfl

theorem pow_add (W : Weyl1 F) (j : Nat) : ∀ i : Nat,
    (Weyl1.pow W (i + j)).equiv (Weyl1.mul (Weyl1.pow W i) (Weyl1.pow W j))
  | 0 => by
    rw [Nat.zero_add]
    exact fun a b => (one_mul_coeff F _ a b).symm
  | i + 1 => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    exact eqv_trans F (mul_congr_right F _ _ _ (pow_add W j i)) (eqv_symm F (assoc F _ _ _))

theorem scale_mul_scale (c d : F.Carrier) (X Y : Weyl1 F) :
    (Weyl1.mul (Weyl1.scale c X) (Weyl1.scale d Y)).equiv
      (Weyl1.scale (F.mul c d) (Weyl1.mul X Y)) :=
  eqv_trans F (mul_scale_left F _ _ _) (eqv_trans F (scale_congr F _ (mul_scale_right F _ _ _))
    (fun a b => by show F.mul _ (F.mul _ _) = F.mul _ _; rw [F.mul_assoc]))

theorem evalAt_mul (p q : Poly F) (W : Weyl1 F) :
    (evalAt F (Poly.mul p q) W).equiv (Weyl1.mul (evalAt F p W) (evalAt F q W)) := by
  have step : (Weyl1.mul (evalAt F p W) (evalAt F q W)).equiv
      (weyl1Sum F p.bound (fun i => weyl1Sum F q.bound (fun j =>
        Weyl1.scale (F.mul (p.coeff i) (q.coeff j)) (Weyl1.pow W (i + j))))) := by
    refine eqv_trans F (mul_sum_left F _ _ _) (wsum_congr F _ _ _ (fun i _ => ?_))
    refine eqv_trans F (mul_sum_right F _ _ _) (wsum_congr F _ _ _ (fun j _ => ?_))
    exact eqv_trans F (scale_mul_scale F _ _ _ _) (scale_congr F _ (eqv_symm F (pow_add F W j i)))
  refine eqv_trans F ?_ (eqv_symm F step)
  intro a b
  show (weyl1Sum F (p.bound + q.bound) _).coeff a b = _
  rw [weyl1Sum_coeff]
  simp only [weyl1Sum_coeff]
  -- RHS: extend to triangle
  have r1 : fieldSum F p.bound (fun i => fieldSum F q.bound (fun j =>
        (Weyl1.scale (F.mul (p.coeff i) (q.coeff j)) (Weyl1.pow W (i + j))).coeff a b)) =
      fieldSum F (p.bound + q.bound) (fun i => fieldSum F (p.bound + q.bound - i) (fun j =>
        F.mul (F.mul (p.coeff i) (q.coeff j)) ((Weyl1.pow W (i + j)).coeff a b))) := by
    rw [fs_ext_bound F p.bound (p.bound + q.bound) _ p.bound (Nat.le_refl _) (by omega)]
    · apply fs_congr; intro i hi
      by_cases hip : i < p.bound
      · apply fs_ext_bound F _ _ _ q.bound (Nat.le_refl _) (by omega)
        intro j hj
        show F.mul (F.mul _ _) _ = _
        rw [q.zero_above j hj, f_mul_zero, f_zero_mul]
      · rw [fs_zero F _ _ (fun j _ => by
          show F.mul (F.mul _ _) _ = _
          rw [p.zero_above i (by omega), f_zero_mul, f_zero_mul]),
          fs_zero F _ _ (fun j _ => by
          show F.mul (F.mul _ _) _ = _
          rw [p.zero_above i (by omega), f_zero_mul, f_zero_mul])]
    · intro i hi
      apply fs_zero; intro j _
      show F.mul (F.mul _ _) _ = _
      rw [p.zero_above i hi, f_zero_mul, f_zero_mul]
  rw [r1, fs_triangle]
  apply fs_congr; intro t _
  show F.mul (fieldSum F (t + 1) _) _ = _
  rw [F.mul_comm, ← fs_mul_left]
  apply fs_congr; intro r hr
  rw [show r + (t - r) = t by omega, F.mul_comm]

theorem evalAt_pow (p : Poly F) (W : Weyl1 F) : ∀ k : Nat,
    (evalAt F (Poly.pow p k) W).equiv (Weyl1.pow (evalAt F p W) k)
  | 0 => eqv_trans F (evalAt_const F _ W) (fun a b => by show F.mul F.one _ = _; rw [F.one_mul]; rfl)
  | k + 1 => eqv_trans F (evalAt_mul F _ _ W) (mul_congr_right F _ _ _ (evalAt_pow p W k))

theorem evalAt_linear (c0 c1 : F.Carrier) (W : Weyl1 F) :
    (evalAt F (Poly.linear F c0 c1) W).equiv
      (Weyl1.add (Weyl1.scale c0 (Weyl1.one F)) (Weyl1.scale c1 W)) := fun a b => by
  show F.add (F.add F.zero (F.mul c0 _)) (F.mul c1 ((Weyl1.mul W (Weyl1.one F)).coeff a b)) =
    F.add (F.mul c0 _) (F.mul c1 _)
  rw [F.zero_add, mul_one_coeff]
  rfl

theorem evalAt_polySum (W : Weyl1 F) (f : Nat → Poly F) : ∀ n : Nat,
    (evalAt F (polySum F n f) W).equiv (weyl1Sum F n (fun k => evalAt F (f k) W))
  | 0 => eqv_trans F (evalAt_const F _ W) (fun a b => by show F.mul F.zero _ = _; rw [f_zero_mul]; rfl)
  | n + 1 => eqv_trans F (evalAt_add F _ _ W) (add_congr F (evalAt_polySum W f n) (eqv_refl F _))

def linW (c0 c1 : F.Carrier) (W : Weyl1 F) : Weyl1 F :=
  Weyl1.add (Weyl1.scale c0 (Weyl1.one F)) (Weyl1.scale c1 W)

theorem evalAt_sA (p : Poly F) (c0 c1 : F.Carrier) (W : Weyl1 F) :
    (evalAt F (p.substAffine c0 c1) W).equiv (evalAt F p (linW F c0 c1 W)) := by
  refine eqv_trans F (evalAt_polySum F W _ _) (wsum_congr F _ _ _ (fun k _ => ?_))
  exact eqv_trans F (evalAt_scale F _ _ W) (scale_congr F _ (eqv_trans F (evalAt_pow F _ W k)
    (pow_congr F (evalAt_linear F c0 c1 W) k)))

end V4

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section V5
variable (F : CharZeroField.{u})

theorem tau_wsum (f : Nat → Weyl1 F) : ∀ n : Nat,
    (weyl1Sum F n f).tau.equiv (weyl1Sum F n (fun k => (f k).tau))
  | 0 => tau_zero F
  | n + 1 => eqv_trans F (tau_add F _ _) (add_congr F (tau_wsum f n) (eqv_refl F _))

theorem pow_one_eqv (W : Weyl1 F) : (Weyl1.pow W 1).equiv W := fun a b => mul_one_coeff F W a b

theorem pow_comm (W : Weyl1 F) (k : Nat) :
    (Weyl1.mul (Weyl1.pow W k) W).equiv (Weyl1.mul W (Weyl1.pow W k)) :=
  eqv_trans F (mul_congr_right F _ _ _ (eqv_symm F (pow_one_eqv F W)))
    (eqv_trans F (eqv_symm F (pow_add F W 1 k)) (eqv_refl F _))

theorem tau_pow (W : Weyl1 F) : ∀ k : Nat, (Weyl1.pow W k).tau.equiv (Weyl1.pow W.tau k)
  | 0 => tau_one F
  | k + 1 => eqv_trans F (tau_anti F _ _) (eqv_trans F (mul_congr_left F _ _ _ (tau_pow W k))
      (pow_comm F _ k))

theorem tau_evalAt (p : Poly F) (W : Weyl1 F) : (evalAt F p W).tau.equiv (evalAt F p W.tau) :=
  eqv_trans F (tau_wsum F _ _) (wsum_congr F _ _ _ (fun k _ =>
    eqv_trans F (tau_scale F _ _) (scale_congr F _ (tau_pow F W k))))

theorem tau_euler_lin : (Weyl1.euler F).tau.equiv (linW F (F.neg F.one) (F.neg F.one) (Weyl1.euler F)) :=
  fun a b => by
  rw [tau_euler_coeff]
  show _ = F.add (F.mul _ _) (F.mul _ _)
  simp only [add_eq, mul_eq, neg_eq, one_eq]
  grind

theorem part1g (b : Poly F) : (Weyl1.evalEuler b).tau.equiv
    (Weyl1.evalEuler (b.substAffine (F.neg F.one) (F.neg F.one))) :=
  eqv_trans F (tau_evalAt F b _) (eqv_trans F (evalAt_congrW F b (tau_euler_lin F))
    (eqv_symm F (evalAt_sA F b _ _ _)))

theorem tau_inj {P Q : Weyl1 F} (h : P.tau.equiv Q.tau) : P.equiv Q :=
  eqv_trans F (eqv_symm F (tau_tau F P)) (eqv_trans F (tau_congr F _ _ h) (tau_tau F Q))

theorem part1h (P : Weyl1 F) (b : Poly F) :
    P.isBFunction b ↔ P.tau.isRightBFunction (b.substAffine (F.neg F.one) (F.neg F.one)) := by
  constructor
  · rintro ⟨Q, R, hR, h⟩
    refine ⟨Q.tau, R.tau, tau_inV F R _ hR, ?_⟩
    exact eqv_trans F (eqv_symm F (part1g F b)) (eqv_trans F (tau_congr F _ _ h)
      (eqv_trans F (tau_add F _ _) (add_congr F (tau_anti F _ _) (eqv_refl F _))))
  · rintro ⟨Q, R, hR, h⟩
    refine ⟨Q.tau, R.tau, tau_inV F R _ hR, ?_⟩
    refine eqv_trans F (eqv_symm F (tau_tau F _)) (eqv_trans F (tau_congr F _ _ (part1g F b)) ?_)
    exact eqv_trans F (tau_congr F _ _ h) (eqv_trans F (tau_add F _ _)
      (add_congr F (eqv_trans F (tau_anti F _ _) (mul_congr_right F _ _ _ (tau_tau F P))) (eqv_refl F _)))

theorem sub_zero_iff (X Y : Weyl1 F) : (Weyl1.add X (Weyl1.neg Y)).equiv (Weyl1.zero F) ↔ X.equiv Y := by
  constructor
  · intro h a b
    have h1 := h a b
    change F.add (X.coeff a b) (F.neg (Y.coeff a b)) = F.zero at h1
    simp only [add_eq, neg_eq, zero_eq] at h1
    grind
  · intro h a b
    show F.add (X.coeff a b) (F.neg (Y.coeff a b)) = F.zero
    rw [h a b, f_add_neg]

theorem part2b (P R : Weyl1 F) :
    (∃ S : Weyl1 F, (Weyl1.add R (Weyl1.neg (Weyl1.mul P S))).equiv (Weyl1.zero F)) ↔
    (∃ T : Weyl1 F, (Weyl1.add R.tau (Weyl1.neg (Weyl1.mul T P.tau))).equiv (Weyl1.zero F)) := by
  constructor
  · rintro ⟨S, h⟩
    refine ⟨S.tau, (sub_zero_iff F _ _).2 ?_⟩
    exact eqv_trans F (tau_congr F _ _ ((sub_zero_iff F _ _).1 h)) (tau_anti F _ _)
  · rintro ⟨T, h⟩
    refine ⟨T.tau, (sub_zero_iff F _ _).2 ?_⟩
    refine eqv_trans F (eqv_symm F (tau_tau F R)) (eqv_trans F (tau_congr F _ _ ((sub_zero_iff F _ _).1 h)) ?_)
    exact eqv_trans F (tau_anti F _ _) (mul_congr_left F _ _ _ (tau_tau F P))

end V5

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section V6
variable (F : CharZeroField.{u})

theorem theta_XD : (Weyl1.euler F).equiv (Weyl1.mul (Weyl1.X F) (Weyl1.D F)) :=
  fun a b => (mulXD_coeff F a b).symm

theorem homog_val {k : Int} {h : Weyl1 F} (hh : homog F k h) (a b : Nat) :
    h.coeff a b = F.zero ∨ (b : Int) - (a : Int) = k :=
  Classical.byCases (fun hz : h.coeff a b = F.zero => Or.inl hz) (fun hz => Or.inr (hh a b hz))

theorem comm_coeff {k : Int} {h : Weyl1 F} (hh : homog F k h) (a b : Nat) :
    (Weyl1.mul (Weyl1.mul h (Weyl1.X F)) (Weyl1.D F)).coeff a b =
      F.add ((Weyl1.mul (Weyl1.X F) (Weyl1.mul (Weyl1.D F) h)).coeff a b)
        (F.mul (F.castInt k) (h.coeff a b)) := by
  cases b with
  | zero =>
    rw [mulD_right_coeff_zero]
    cases a with
    | zero =>
      rw [mulX_left_coeff_zero, F.zero_add]
      rcases homog_val F hh 0 0 with hz | hk
      · rw [hz, f_mul_zero]
      · rw [show k = ((0 : Nat) : Int) - ((0 : Nat) : Int) by omega, castInt_natsub, castNat_zero,
          f_add_neg, f_zero_mul]
    | succ a =>
      rw [mulX_left_coeff, mulD_left_coeff_zero]
      rcases homog_val F hh (a + 1) 0 with hz | hk
      · rw [hz, f_mul_zero, f_mul_zero, F.zero_add]
      · rw [show k = ((0 : Nat) : Int) - ((a + 1 : Nat) : Int) by omega, castInt_natsub, castNat_zero]
        simp only [add_eq, mul_eq, neg_eq, zero_eq]
        grind
  | succ b =>
    rw [mulD_right_coeff]
    cases a with
    | zero =>
      rw [mulX_right_coeff_zero, mulX_left_coeff_zero, F.zero_add]
      rcases homog_val F hh 0 (b + 1) with hz | hk
      · rw [hz, f_mul_zero, f_mul_zero]
      · rw [show k = ((b + 1 : Nat) : Int) - ((0 : Nat) : Int) by omega, castInt_natsub, castNat_zero,
          f_neg_zero, f_add_zero]
    | succ a =>
      rw [mulX_right_coeff, mulX_left_coeff, mulD_left_coeff]
      rcases homog_val F hh (a + 1) (b + 1) with hz | hk
      · rw [hz, f_mul_zero, f_mul_zero, f_mul_zero, f_add_zero, f_add_zero]
      · rw [show k = ((b + 1 : Nat) : Int) - ((a + 1 : Nat) : Int) by omega, castInt_natsub]
        simp only [add_eq, mul_eq, neg_eq, zero_eq]
        grind

/-- h theta = (theta + k) h for h homogeneous of degree k. -/
theorem theta_comm {k : Int} {h : Weyl1 F} (hh : homog F k h) :
    (Weyl1.mul h (Weyl1.euler F)).equiv
      (Weyl1.mul (linW F (F.castInt k) F.one (Weyl1.euler F)) h) := by
  refine eqv_trans F (mul_congr_right F _ _ _ (theta_XD F))
    (eqv_trans F (eqv_symm F (assoc F _ _ _)) ?_)
  intro a b
  rw [comm_coeff F hh]
  have e := mul_add_left F (Weyl1.scale (F.castInt k) (Weyl1.one F))
    (Weyl1.scale F.one (Weyl1.euler F)) h a b
  rw [linW, e]
  show _ = F.add _ _
  rw [mul_scale_left F _ _ _ a b, mul_scale_left F _ _ _ a b]
  show _ = F.add (F.mul _ _) (F.mul _ _)
  rw [one_mul_coeff, F.one_mul, F.add_comm]
  congr 1
  exact (eqv_trans F (mul_congr_left F _ _ _ (theta_XD F)) (assoc F _ _ _) a b).symm

theorem theta_pow_comm {k : Int} {h : Weyl1 F} (hh : homog F k h) : ∀ j : Nat,
    (Weyl1.mul h (Weyl1.pow (Weyl1.euler F) j)).equiv
      (Weyl1.mul (Weyl1.pow (linW F (F.castInt k) F.one (Weyl1.euler F)) j) h)
  | 0 => fun a b => by
    show (Weyl1.mul h (Weyl1.one F)).coeff a b = (Weyl1.mul (Weyl1.one F) h).coeff a b
    rw [mul_one_coeff, one_mul_coeff]
  | j + 1 => eqv_trans F (eqv_symm F (assoc F _ _ _))
      (eqv_trans F (mul_congr_left F _ _ _ (theta_comm F hh))
        (eqv_trans F (assoc F _ _ _) (eqv_trans F (mul_congr_right F _ _ _ (theta_pow_comm hh j))
          (eqv_symm F (assoc F _ _ _)))))

theorem shift_comm {k : Int} {h : Weyl1 F} (hh : homog F k h) (p : Poly F) :
    (Weyl1.mul h (Weyl1.evalEuler p)).equiv
      (Weyl1.mul (Weyl1.evalEuler (p.substAffine (F.castInt k) F.one)) h) := by
  refine eqv_trans F (mul_sum_right F _ _ _) ?_
  refine eqv_trans F ?_ (mul_congr_left F _ _ _ (eqv_symm F (evalAt_sA F p _ _ _)))
  refine eqv_trans F ?_ (eqv_symm F (mul_sum_left F _ _ _))
  apply wsum_congr; intro j _
  exact eqv_trans F (mul_scale_right F _ _ _) (eqv_trans F (scale_congr F _ (theta_pow_comm F hh j))
    (eqv_symm F (mul_scale_left F _ _ _)))

/-- theta * x^a d^a = x^(a+1) d^(a+1) + a x^a d^a. -/
theorem theta_mono (a : Nat) : (Weyl1.mul (Weyl1.euler F) (mono F a a)).equiv
    (Weyl1.add (mono F (a + 1) (a + 1)) (Weyl1.scale (F.castNat a) (mono F a a))) := by
  refine eqv_trans F (mul_congr_left F _ _ _ (theta_XD F)) (eqv_trans F (assoc F _ _ _) ?_)
  intro p q
  show _ = F.add _ (F.mul _ _)
  cases p with
  | zero =>
    rw [mulX_left_coeff_zero, mono_ne F (a + 1) (a + 1) 0 q (by omega)]
    by_cases ha : a = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := ha
      rw [castNat_zero, f_zero_mul, F.zero_add]
    · rw [mono_ne F a a 0 q (by omega), f_mul_zero, F.zero_add]
  | succ i =>
    rw [mulX_left_coeff]
    cases q with
    | zero =>
      rw [mulD_left_coeff_zero, mono_ne F a a (i + 1) 0 (by omega),
        mono_ne F (a + 1) (a + 1) (i + 1) 0 (by omega), f_mul_zero, f_mul_zero, F.zero_add]
    | succ j =>
      rw [mulD_left_coeff]
      by_cases h1 : i = a ∧ j = a
      · rw [mono_coeff F a a i j, if_pos h1, mono_ne F a a (i + 1) (j + 1) (by omega),
          mono_coeff F (a + 1) (a + 1) (i + 1) (j + 1), if_pos (by omega), f_mul_zero, f_mul_zero]
      · by_cases h2 : i + 1 = a ∧ j + 1 = a
        · rw [mono_ne F a a i j (by omega), mono_coeff F a a (i + 1) (j + 1), if_pos h2,
            mono_ne F (a + 1) (a + 1) (i + 1) (j + 1) (by omega), F.zero_add, F.zero_add, h2.1]
        · rw [mono_ne F a a i j h1, mono_ne F a a (i + 1) (j + 1) h2,
            mono_ne F (a + 1) (a + 1) (i + 1) (j + 1) (by omega), f_mul_zero, f_mul_zero, f_add_zero]

/-- falling factorial polynomial. -/
def ff : Nat → Poly F
  | 0 => Poly.const F F.one
  | a + 1 => Poly.mul (Poly.linear F (F.neg (F.castNat a)) F.one) (ff a)

theorem ff_eval : ∀ a : Nat, (Weyl1.evalEuler (ff F a)).equiv (mono F a a)
  | 0 => eqv_trans F (evalAt_const F _ _) (fun i j => by
      show F.mul F.one _ = _; rw [F.one_mul]; rfl)
  | a + 1 => by
    refine eqv_trans F (evalAt_mul F _ _ _) (eqv_trans F (mul_congr F (evalAt_linear F _ _ _) (ff_eval a)) ?_)
    refine eqv_trans F (mul_add_left F _ _ _) ?_
    refine eqv_trans F (add_congr F (eqv_trans F (mul_scale_left F _ _ _)
      (scale_congr F _ (fun i j => one_mul_coeff F _ i j)))
      (eqv_trans F (mul_scale_left F _ _ _) (scale_congr F _ (theta_mono F a)))) ?_
    intro i j
    show F.add (F.mul _ _) (F.mul F.one (F.add _ (F.mul _ _))) = _
    rw [F.one_mul]
    simp only [add_eq, mul_eq, neg_eq]
    grind

theorem diag_decomp (e : Weyl1 F) (he : homog F 0 e) :
    e.equiv (weyl1Sum F e.bound (fun a => Weyl1.scale (e.coeff a a) (mono F a a))) := by
  intro i j
  rw [weyl1Sum_coeff]
  by_cases hij : i = j ∧ i < e.bound
  · obtain ⟨rfl, hi⟩ := hij
    rw [fs_single F _ _ i hi]
    · show _ = F.mul _ _
      rw [mono_coeff, if_pos ⟨rfl, rfl⟩, f_mul_one]
    · intro a _ ha
      show F.mul _ _ = _
      rw [mono_ne F _ _ _ _ (by omega), f_mul_zero]
  · have hz : e.coeff i j = F.zero := by
      by_cases hij' : i = j
      · subst hij'; exact e.zero_above i i (Or.inl (by omega))
      · rcases homog_val F he i j with hz | hk
        · exact hz
        · exfalso; apply hij'; omega
    rw [hz]
    apply Eq.symm
    apply fs_zero; intro a ha
    show F.mul _ _ = _
    by_cases hia : i = a ∧ j = a
    · obtain ⟨rfl, rfl⟩ := hia
      exact absurd ⟨rfl, ha⟩ hij
    · rw [mono_ne F _ _ _ _ hia, f_mul_zero]

/-- every degree-0 homogeneous element is a polynomial in theta. -/
theorem homog0_eval (e : Weyl1 F) (he : homog F 0 e) :
    ∃ p : Poly F, (Weyl1.evalEuler p).equiv e := by
  refine ⟨polySum F e.bound (fun a => Poly.scale (e.coeff a a) (ff F a)), ?_⟩
  refine eqv_trans F (evalAt_polySum F _ _ _) (eqv_trans F ?_ (eqv_symm F (diag_decomp F e he)))
  apply wsum_congr; intro a _
  exact eqv_trans F (evalAt_scale F _ _ _) (scale_congr F _ (ff_eval F a))

theorem homog_add {k : Int} {P Q : Weyl1 F} (hP : homog F k P) (hQ : homog F k Q) :
    homog F k (Weyl1.add P Q) := by
  intro a b hab
  refine Classical.byCases (fun hp : P.coeff a b = F.zero => ?_) (fun hp => hP a b hp)
  refine hQ a b (fun hq => hab ?_)
  show F.add _ _ = F.zero
  rw [hp, hq, F.zero_add]

theorem homog_scale {k : Int} (c : F.Carrier) {P : Weyl1 F} (hP : homog F k P) :
    homog F k (Weyl1.scale c P) := by
  intro a b hab
  refine hP a b (fun hp => hab ?_)
  show F.mul _ _ = F.zero
  rw [hp, f_mul_zero]

theorem homog_zero (k : Int) : homog F k (Weyl1.zero F) := fun _ _ h => absurd rfl h

theorem homog_one : homog F 0 (Weyl1.one F) := by
  intro a b h
  rw [one_coeff] at h
  by_cases h' : a = 0 ∧ b = 0
  · omega
  · rw [if_neg h'] at h; exact absurd rfl h

theorem homog_euler : homog F 0 (Weyl1.euler F) := by
  intro a b h
  rw [euler_coeff] at h
  by_cases h' : a = 1 ∧ b = 1
  · omega
  · rw [if_neg h'] at h; exact absurd rfl h

theorem homog_pow {W : Weyl1 F} (hW : homog F 0 W) : ∀ k, homog F 0 (Weyl1.pow W k)
  | 0 => homog_one F
  | k + 1 => fun a b h => by
    have := homog_mul F hW (homog_pow hW k) a b h
    omega

theorem homog_wsum {k : Int} (f : Nat → Weyl1 F) (hf : ∀ i, homog F k (f i)) : ∀ n,
    homog F k (weyl1Sum F n f)
  | 0 => homog_zero F k
  | n + 1 => homog_add F (homog_wsum f hf n) (hf n)

theorem evalEuler_homog (p : Poly F) : homog F 0 (Weyl1.evalEuler p) :=
  homog_wsum F _ (fun i => homog_scale F _ (homog_pow F (homog_euler F) i)) _

end V6

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section V7
variable (F : CharZeroField.{u})

theorem proj_congr (k : Int) {X Y : Weyl1 F} (h : X.equiv Y) : (proj F k X).equiv (proj F k Y) :=
  fun a b => by rw [proj_coeff, proj_coeff, h a b]

theorem proj_add (k : Int) (X Y : Weyl1 F) :
    (proj F k (Weyl1.add X Y)).equiv (Weyl1.add (proj F k X) (proj F k Y)) := fun a b => by
  show _ = F.add _ _
  rw [proj_coeff, proj_coeff, proj_coeff]
  by_cases h : (b : Int) - (a : Int) = k
  · rw [if_pos h, if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, if_neg h, F.zero_add]

theorem proj_low {j k : Int} {X : Weyl1 F} (hX : X.inV j) (hjk : j < k) :
    (proj F k X).equiv (Weyl1.zero F) := fun a b => by
  rw [proj_coeff]
  by_cases h : (b : Int) - (a : Int) = k
  · rw [if_pos h]
    exact Classical.byContradiction fun hne => by have := hX a b hne; omega
  · rw [if_neg h]; rfl

theorem maxdeg (Q : Weyl1 F) (j0 : Int) (h : ¬ Q.inV j0) :
    ∃ k, j0 < k ∧ Q.inV k ∧ ¬ (proj F k Q).equiv (Weyl1.zero F) := by
  have hw : ∃ a b, Q.coeff a b ≠ F.zero ∧ j0 < (b : Int) - (a : Int) :=
    Classical.byContradiction fun hn => h fun a b hab =>
      Classical.byContradiction fun hlt => hn ⟨a, b, hab, by omega⟩
  obtain ⟨a0, b0, h0, hd0⟩ := hw
  obtain ⟨m, ⟨a1, b1, h1, hd1⟩, hmax⟩ := exists_max
    (fun n => ∃ a b, Q.coeff a b ≠ F.zero ∧ (b : Int) - (a : Int) = j0 + 1 + n)
    (Int.toNat ((Q.bound : Int) - j0))
    (fun n hn ⟨a, b, hab, hd⟩ => by
      have hb : b < Q.bound := Classical.byContradiction fun hb =>
        hab (Q.zero_above a b (Or.inr (by omega)))
      omega)
    (Int.toNat ((b0 : Int) - (a0 : Int) - j0 - 1)) ⟨a0, b0, h0, by omega⟩
  refine ⟨j0 + 1 + m, by omega, fun a b hab => ?_, fun hz => ?_⟩
  · by_cases hd : (b : Int) - (a : Int) ≤ j0
    · omega
    · have := hmax (Int.toNat ((b : Int) - (a : Int) - j0 - 1))
      refine Classical.byContradiction fun hlt => this (by omega) ⟨a, b, hab, by omega⟩
  · have := hz a1 b1
    rw [proj_coeff, if_pos hd1] at this
    exact h1 this

theorem lead_ne {P : Weyl1 F} {m : Int} (hP : P.hasVDeg m) : ¬ (proj F m P).equiv (Weyl1.zero F) := by
  obtain ⟨_, a, b, hab, hd⟩ := hP
  intro hz
  have := hz a b
  rw [proj_coeff, if_pos hd] at this
  exact hab this

theorem sub_proj_inV {P : Weyl1 F} {m : Int} (hP : P.inV m) :
    (Weyl1.add P (Weyl1.neg (proj F m P))).inV (m - 1) := by
  intro a b hab
  change F.add (P.coeff a b) (F.neg ((proj F m P).coeff a b)) ≠ F.zero at hab
  rw [proj_coeff] at hab
  by_cases h : (b : Int) - (a : Int) = m
  · rw [if_pos h, f_add_neg] at hab; exact absurd rfl hab
  · rw [if_neg h, f_neg_zero, f_add_zero] at hab
    have := hP a b hab
    omega

theorem decomp_lead (P u : Weyl1 F) : P.equiv (Weyl1.add u (Weyl1.add P (Weyl1.neg u))) := fun a b => by
  show _ = F.add _ (F.add _ (F.neg _))
  simp only [add_eq, neg_eq]
  grind

/-- a nonzero homogeneous element of degree k. -/
theorem homog_witness (k : Int) : ∃ g : Weyl1 F, homog F k g ∧ ¬ g.equiv (Weyl1.zero F) := by
  refine ⟨mono F (Int.toNat (-k)) (Int.toNat k), fun a b hab => ?_, fun hz => ?_⟩
  · rw [mono_coeff] at hab
    by_cases h : a = Int.toNat (-k) ∧ b = Int.toNat k
    · omega
    · rw [if_neg h] at hab; exact absurd rfl hab
  · have := hz (Int.toNat (-k)) (Int.toNat k)
    rw [mono_coeff, if_pos ⟨rfl, rfl⟩] at this
    exact F.one_ne_zero this

theorem cancel_right {A B V : Weyl1 F} (hv : ¬ V.equiv (Weyl1.zero F))
    (h : (Weyl1.mul A V).equiv (Weyl1.mul B V)) : A.equiv B := by
  have h1 : (Weyl1.mul (Weyl1.add A (Weyl1.neg B)) V).equiv (Weyl1.zero F) :=
    eqv_trans F (mul_add_left F _ _ _) (eqv_trans F (add_congr F (eqv_refl F _) (mul_neg_left F _ _))
      ((sub_zero_iff F _ _).2 h))
  rcases domain F _ _ h1 with h2 | h2
  · exact (sub_zero_iff F _ _).1 h2
  · exact absurd h2 hv

theorem cancel_left {A B V : Weyl1 F} (hv : ¬ V.equiv (Weyl1.zero F))
    (h : (Weyl1.mul V A).equiv (Weyl1.mul V B)) : A.equiv B := by
  have h1 : (Weyl1.mul V (Weyl1.add A (Weyl1.neg B))).equiv (Weyl1.zero F) :=
    eqv_trans F (mul_add_right F _ _ _) (eqv_trans F (add_congr F (eqv_refl F _) (mul_neg_right F _ _))
      ((sub_zero_iff F _ _).2 h))
  rcases domain F _ _ h1 with h2 | h2
  · exact absurd h2 hv
  · exact (sub_zero_iff F _ _).1 h2

theorem bfun_of_lead (P v u : Weyl1 F) (m : Int) (hP : P.inV m) (hu : u.equiv (proj F m P))
    (hv : v.inV (-m)) :
    (Weyl1.mul v u).equiv (Weyl1.add (Weyl1.mul v P) (Weyl1.neg (Weyl1.mul v (Weyl1.add P (Weyl1.neg u))))) ∧
    (Weyl1.neg (Weyl1.mul v (Weyl1.add P (Weyl1.neg u)))).inV (-1) := by
  constructor
  · have e : (Weyl1.mul v (Weyl1.add P (Weyl1.neg u))).equiv
        (Weyl1.add (Weyl1.mul v P) (Weyl1.neg (Weyl1.mul v u))) :=
      eqv_trans F (mul_add_right F _ _ _) (add_congr F (eqv_refl F _) (mul_neg_right F _ _))
    intro a b
    rw [show (Weyl1.add (Weyl1.mul v P) (Weyl1.neg (Weyl1.mul v (Weyl1.add P (Weyl1.neg u))))).coeff a b =
      F.add ((Weyl1.mul v P).coeff a b) (F.neg ((Weyl1.mul v (Weyl1.add P (Weyl1.neg u))).coeff a b)) from rfl,
      e a b]
    show _ = F.add _ (F.neg (F.add _ (F.neg _)))
    simp only [add_eq, neg_eq]
    grind
  · refine inV_neg F (inV_mono F (inV_mul F hv (inV_congr F (add_congr F (eqv_refl F _)
      (neg_congr F (eqv_symm F hu))) (sub_proj_inV F hP))) (by omega))

/-- core lemma: right b-function relation for P gives a shifted left b-function. -/
theorem coreL (P : Weyl1 F) (m : Int) (hP : P.hasVDeg m) (p : Poly F) (Q R : Weyl1 F)
    (hR : R.inV (-1)) (h : (Weyl1.evalEuler p).equiv (Weyl1.add (Weyl1.mul P Q) R)) :
    P.isBFunction (p.substAffine (F.castInt (-m)) F.one) := by
  have he := evalEuler_homog F p
  have hPQ : (Weyl1.mul P Q).inV 0 := by
    intro a b hab
    have hh := h a b
    change _ = F.add _ _ at hh
    by_cases hr : R.coeff a b = F.zero
    · rw [hr, f_add_zero] at hh
      have := he a b (by rw [hh]; exact hab)
      omega
    · have := hR a b hr; omega
  have hQ : Q.inV (-m) := by
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨k, hk, hQk, hpk⟩ := maxdeg F Q (-m) hn
    have h1 := proj_mul_top F hP.1 hQk
    have h2 := proj_low F hPQ (show (0 : Int) < m + k by omega)
    rcases domain F _ _ (eqv_trans F (eqv_symm F h1) h2) with h3 | h3
    · exact lead_ne F hP h3
    · exact hpk h3
  -- e = u v
  have huv : (Weyl1.evalEuler p).equiv (Weyl1.mul (proj F m P) (proj F (-m) Q)) := by
    have h1 := proj_mul_top F hP.1 hQ
    rw [show m + -m = 0 by omega] at h1
    refine eqv_trans F (eqv_symm F (proj_of_homog F he)) (eqv_trans F (proj_congr F 0 h)
      (eqv_trans F (proj_add F _ _ _) (eqv_trans F (add_congr F (eqv_refl F _)
        (proj_low F hR (by omega))) ?_)))
    exact fun a b => by
      show F.add _ F.zero = _
      rw [f_add_zero]; exact h1 a b
  have hsig := shift_comm F (proj_homog F (-m) Q) p
  refine Classical.byCases (fun hv : (proj F (-m) Q).equiv (Weyl1.zero F) => ?_) (fun hv => ?_)
  · -- sigma = 0
    obtain ⟨g, hg, hg0⟩ := homog_witness F (-m)
    have hz : (Weyl1.evalEuler p).equiv (Weyl1.zero F) :=
      eqv_trans F huv (eqv_trans F (mul_congr_right F _ _ _ hv) (mul_zero_right F _))
    have h1 := eqv_trans F (eqv_symm F (shift_comm F hg p))
      (eqv_trans F (mul_congr_right F _ _ _ hz) (mul_zero_right F _))
    rcases domain F _ _ h1 with h2 | h2
    · refine ⟨Weyl1.zero F, Weyl1.zero F, fun a b hab => absurd rfl hab, ?_⟩
      exact eqv_trans F h2 (fun a b => by
          show F.zero = F.add _ F.zero
          rw [f_add_zero, mul_zero_left F P a b]; rfl)
    · exact absurd h2 hg0
  · have hvu : (Weyl1.evalEuler (p.substAffine (F.castInt (-m)) F.one)).equiv
        (Weyl1.mul (proj F (-m) Q) (proj F m P)) := by
      refine cancel_right F hv (eqv_trans F (eqv_symm F hsig) ?_)
      exact eqv_trans F (mul_congr_right F _ _ _ huv) (eqv_symm F (assoc F _ _ _))
    obtain ⟨e1, e2⟩ := bfun_of_lead F P (proj F (-m) Q) (proj F m P) m hP.1 (eqv_refl F _)
      (homog_inV F (proj_homog F _ _))
    exact ⟨proj F (-m) Q, _, e2, eqv_trans F hvu e1⟩

theorem tau_hasVDeg {P : Weyl1 F} {m : Int} (hP : P.hasVDeg m) : P.tau.hasVDeg m := by
  refine ⟨tau_inV F P m hP.1, ?_⟩
  have hu := lead_ne F hP
  have htu : ¬ (proj F m P).tau.equiv (Weyl1.zero F) := fun hz =>
    hu (tau_inj F (eqv_trans F hz (eqv_symm F (tau_zero F))))
  obtain ⟨a, b, hab⟩ := ne_zero_of_not_equiv F htu
  have hd := tau_homog F (proj_homog F m P) a b hab
  refine ⟨a, b, ?_, hd⟩
  have e := eqv_trans F (tau_congr F _ _ (decomp_lead F P (proj F m P))) (tau_add F _ _) a b
  have hlow := tau_inV F _ _ (sub_proj_inV F hP.1)
  rw [e]
  change F.add _ _ ≠ F.zero
  by_cases hz : (Weyl1.add P (Weyl1.neg (proj F m P))).tau.coeff a b = F.zero
  · rw [hz, f_add_zero]; exact hab
  · have := hlow a b hz; omega

theorem bfun_congrW {P : Weyl1 F} {p p' : Poly F} (h : (Weyl1.evalEuler p).equiv (Weyl1.evalEuler p'))
    (hb : P.isBFunction p) : P.isBFunction p' := by
  obtain ⟨Q, R, hR, e⟩ := hb
  exact ⟨Q, R, hR, eqv_trans F (eqv_symm F h) e⟩

theorem bfun_congrP {P P' : Weyl1 F} {p : Poly F} (h : P.equiv P') (hb : P.isBFunction p) :
    P'.isBFunction p := by
  obtain ⟨Q, R, hR, e⟩ := hb
  exact ⟨Q, R, hR, eqv_trans F e (add_congr F (mul_congr_right F _ _ _ h) (eqv_refl F _))⟩

theorem linW_comp (c0 c1 e0 e1 : F.Carrier) (W : Weyl1 F) :
    (linW F c0 c1 (linW F e0 e1 W)).equiv (linW F (F.add c0 (F.mul c1 e0)) (F.mul c1 e1) W) :=
  fun a b => by
  show F.add (F.mul _ _) (F.mul _ (F.add (F.mul _ _) (F.mul _ _))) = F.add (F.mul _ _) (F.mul _ _)
  simp only [add_eq, mul_eq]
  grind

theorem sA_comp (p : Poly F) (c0 c1 e0 e1 : F.Carrier) :
    (Weyl1.evalEuler ((p.substAffine c0 c1).substAffine e0 e1)).equiv
      (Weyl1.evalEuler (p.substAffine (F.add c0 (F.mul c1 e0)) (F.mul c1 e1))) :=
  eqv_trans F (evalAt_sA F _ _ _ _) (eqv_trans F (evalAt_sA F _ _ _ _)
    (eqv_trans F (evalAt_congrW F p (linW_comp F _ _ _ _ _)) (eqv_symm F (evalAt_sA F _ _ _ _))))

/-- duality: a b-function of P gives the flipped b-function of tau P. -/
theorem flip_bfun {P : Weyl1 F} {m : Int} (hP : P.hasVDeg m) {b : Poly F} (hb : P.isBFunction b) :
    P.tau.isBFunction (b.substAffine (F.castInt (m - 1)) (F.neg F.one)) := by
  obtain ⟨Q, R, hR, e⟩ := (part1h F P b).1 hb
  have h1 := coreL F P.tau m (tau_hasVDeg F hP) _ Q R hR e
  refine bfun_congrW F (eqv_trans F (sA_comp F _ _ _ _ _) ?_) h1
  apply evalAt_congr
  intro k
  have : F.add (F.neg F.one) (F.mul (F.neg F.one) (F.castInt (-m))) = F.castInt (m - 1) := by
    rw [show m - 1 = m + -1 by omega, castInt_add, castInt_neg F 1, castInt_neg F m, castInt_one]
    simp only [add_eq, mul_eq, neg_eq, one_eq]
    grind
  rw [this, show F.mul (F.neg F.one) F.one = F.neg F.one by rw [f_mul_one]]

/-- existence of a nonzero b-function. -/
theorem bfun_exists {P : Weyl1 F} {m : Int} (hP : P.hasVDeg m) :
    ∃ p : Poly F, P.isBFunction p ∧ ¬ (Weyl1.evalEuler p).equiv (Weyl1.zero F) := by
  obtain ⟨g, hg, hg0⟩ := homog_witness F (-m)
  have he : homog F 0 (Weyl1.mul g (proj F m P)) := by
    have := homog_mul F hg (proj_homog F m P)
    rw [show -m + m = 0 by omega] at this
    exact this
  obtain ⟨p, hp⟩ := homog0_eval F _ he
  obtain ⟨e1, e2⟩ := bfun_of_lead F P g (proj F m P) m hP.1 (eqv_refl F _) (homog_inV F hg)
  refine ⟨p, ⟨g, _, e2, eqv_trans F hp e1⟩, fun hz => ?_⟩
  rcases domain F _ _ (eqv_trans F (eqv_symm F hp) hz) with h | h
  · exact hg0 h
  · exact lead_ne F hP h

end V7

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

theorem exists_min (f : Nat → Prop) (n0 : Nat) (h0 : f n0) : ∃ m, f m ∧ ∀ n, n < m → ¬ f n := by
  induction n0 using Nat.strongRecOn with
  | ind n ih =>
    refine Classical.byCases (fun hex : ∃ k, k < n ∧ f k => ?_) (fun hex => ⟨n, h0, fun k hk hfk => hex ⟨k, hk, hfk⟩⟩)
    obtain ⟨k, hk, hfk⟩ := hex
    exact ih k hk hfk

section V8
variable (F : CharZeroField.{u})

theorem pmul_coeff (p q : Poly F) (k : Nat) :
    (Poly.mul p q).coeff k = fieldSum F (k + 1) (fun j => F.mul (p.coeff j) (q.coeff (k - j))) := rfl

def smon (c : F.Carrier) (j : Nat) : Poly F where
  coeff := fun k => if k = j then c else F.zero
  bound := j + 1
  zero_above := fun k hk => by
    have : k ≠ j := by omega
    simp [this]

theorem smon_mul_coeff (c : F.Carrier) (j : Nat) (g : Poly F) (k : Nat) :
    (Poly.mul (smon F c j) g).coeff k = if j ≤ k then F.mul c (g.coeff (k - j)) else F.zero := by
  rw [pmul_coeff]
  by_cases h : j ≤ k
  · rw [if_pos h, fs_single F _ _ j (by omega)]
    · show F.mul (if j = j then c else F.zero) _ = _
      rw [if_pos rfl]
    · intro i _ hi
      show F.mul (if i = j then c else F.zero) _ = _
      rw [if_neg hi, f_zero_mul]
  · rw [if_neg h]
    apply fs_zero; intro i hi
    show F.mul (if i = j then c else F.zero) _ = _
    rw [if_neg (by omega), f_zero_mul]

theorem pmul_add_left (q1 q2 g : Poly F) :
    (Poly.mul (Poly.add q1 q2) g).equiv (Poly.add (Poly.mul q1 g) (Poly.mul q2 g)) := fun k => by
  show _ = F.add _ _
  rw [pmul_coeff, pmul_coeff, pmul_coeff, ← fs_add]
  apply fs_congr; intro j _
  show F.mul (F.add _ _) _ = _
  rw [f_right_distrib]

theorem pmul_zero_left (g : Poly F) (k : Nat) : (Poly.mul (Poly.const F F.zero) g).coeff k = F.zero := by
  rw [pmul_coeff]
  apply fs_zero; intro j _
  show F.mul (if j = 0 then F.zero else F.zero) _ = _
  split <;> rw [f_zero_mul]

theorem poly_top (b : Poly F) (N : Nat) (hN : ∀ k, N ≤ k → b.coeff k = F.zero) (k0 : Nat)
    (hk0 : b.coeff k0 ≠ F.zero) :
    ∃ t, t < N ∧ (Poly.scale (F.inv (b.coeff t)) b).isMonicOfDeg t := by
  obtain ⟨t, ht, htm⟩ := exists_max (fun k => b.coeff k ≠ F.zero) N (fun n hn h => h (hN n hn)) k0 hk0
  refine ⟨t, Classical.byContradiction fun hlt => ht (hN t (by omega)), ?_, fun k hk => ?_⟩
  · show F.mul _ _ = _
    rw [F.mul_comm, F.mul_inv_cancel _ ht]
  · show F.mul _ _ = _
    rw [Classical.byContradiction fun hne => htm k hk hne, f_mul_zero]

/-- an ideal of polynomials with a minimal monic element is generated by it. -/
theorem ideal_gen (I : Poly F → Prop) (hcongr : ∀ p p', p.equiv p' → I p → I p')
    (hadd : ∀ p q, I p → I q → I (Poly.add p q)) (hscale : ∀ c p, I p → I (Poly.scale c p))
    (hmul : ∀ q p, I p → I (Poly.mul q p)) (g : Poly F) (d : Nat) (hg : g.isMonicOfDeg d)
    (hgI : I g) (hmin : ∀ p d', I p → p.isMonicOfDeg d' → d ≤ d') :
    ∀ b, I b ↔ ∃ q, b.equiv (Poly.mul q g) := by
  intro b
  constructor
  · intro hb
    have key : ∀ N (b : Poly F), I b → (∀ k, N ≤ k → b.coeff k = F.zero) →
        ∃ q, b.equiv (Poly.mul q g) := by
      intro N
      induction N with
      | zero =>
        intro b _ hz
        exact ⟨Poly.const F F.zero, fun k => by rw [pmul_zero_left, hz k (Nat.zero_le _)]⟩
      | succ n ih =>
        intro b hb hz
        refine Classical.byCases (fun hnd : n < d => ?_) (fun hnd => ?_)
        · refine ⟨Poly.const F F.zero, fun k => ?_⟩
          rw [pmul_zero_left]
          refine Classical.byContradiction fun hk => ?_
          obtain ⟨t, ht, hmon⟩ := poly_top F b (n + 1) hz k hk
          have := hmin _ t (hscale _ _ hb) hmon
          omega
        · let c := b.coeff n
          let b' := Poly.add b (Poly.mul (smon F (F.neg c) (n - d)) g)
          have hb' : I b' := hadd _ _ hb (hmul _ _ hgI)
          have hz' : ∀ k, n ≤ k → b'.coeff k = F.zero := by
            intro k hk
            show F.add _ _ = _
            rw [smon_mul_coeff, if_pos (by omega)]
            by_cases hkn : k = n
            · subst hkn
              rw [show k - (k - d) = d by omega, hg.1, f_mul_one, f_add_neg]
            · rw [hz k (by omega), hg.2 (k - (n - d)) (by omega), f_mul_zero, F.zero_add]
          obtain ⟨q', hq'⟩ := ih b' hb' hz'
          refine ⟨Poly.add q' (smon F c (n - d)), fun k => ?_⟩
          rw [pmul_add_left F _ _ _ k]
          have e := hq' k
          change F.add _ _ = _ at e
          show _ = F.add _ _
          rw [← e, smon_mul_coeff, smon_mul_coeff]
          by_cases hk : n - d ≤ k
          · rw [if_pos hk, if_pos hk]
            simp only [add_eq, mul_eq, neg_eq]
            grind
          · rw [if_neg hk, if_neg hk, f_add_zero, f_add_zero]
    exact key b.bound b hb (fun k hk => b.zero_above k hk)
  · rintro ⟨q, hq⟩
    exact hcongr _ _ (fun k => (hq k).symm) (hmul q g hgI)

end V8

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section V9
variable (F : CharZeroField.{u})

/-! b-function ideal closure -/

theorem isB_congr {P : Weyl1 F} {p p' : Poly F} (h : p.equiv p') (hb : P.isBFunction p) :
    P.isBFunction p' := bfun_congrW F (evalAt_congr F h _) hb

theorem isB_add {P : Weyl1 F} {p q : Poly F} (hp : P.isBFunction p) (hq : P.isBFunction q) :
    P.isBFunction (Poly.add p q) := by
  obtain ⟨Q1, R1, hR1, e1⟩ := hp
  obtain ⟨Q2, R2, hR2, e2⟩ := hq
  refine ⟨Weyl1.add Q1 Q2, Weyl1.add R1 R2, inV_add F hR1 hR2, ?_⟩
  refine eqv_trans F (evalAt_add F _ _ _) (eqv_trans F (add_congr F e1 e2) ?_)
  intro a b
  show F.add (F.add _ _) (F.add _ _) = F.add _ (F.add _ _)
  rw [mul_add_left F _ _ _ a b]
  show _ = F.add (F.add _ _) _
  simp only [add_eq]
  grind

theorem isB_scale {P : Weyl1 F} (c : F.Carrier) {p : Poly F} (hp : P.isBFunction p) :
    P.isBFunction (Poly.scale c p) := by
  obtain ⟨Q, R, hR, e⟩ := hp
  refine ⟨Weyl1.scale c Q, Weyl1.scale c R, inV_scale F c hR, ?_⟩
  refine eqv_trans F (evalAt_scale F _ _ _) (eqv_trans F (scale_congr F c e) ?_)
  intro a b
  show F.mul _ (F.add _ _) = F.add _ (F.mul _ _)
  rw [mul_scale_left F _ _ _ a b]
  show _ = F.add (F.mul _ _) _
  rw [F.left_distrib]

theorem isB_mul {P : Weyl1 F} (q : Poly F) {p : Poly F} (hp : P.isBFunction p) :
    P.isBFunction (Poly.mul q p) := by
  obtain ⟨Q, R, hR, e⟩ := hp
  refine ⟨Weyl1.mul (Weyl1.evalEuler q) Q, Weyl1.mul (Weyl1.evalEuler q) R,
    inV_mono F (inV_mul F (homog_inV F (evalEuler_homog F q)) hR) (by omega), ?_⟩
  refine eqv_trans F (evalAt_mul F _ _ _) (eqv_trans F (mul_congr_right F _ _ _ e) ?_)
  exact eqv_trans F (mul_add_right F _ _ _) (add_congr F (eqv_symm F (assoc F _ _ _)) (eqv_refl F _))

theorem poly_ne_of_eval {p : Poly F} (h : ¬ (Weyl1.evalEuler p).equiv (Weyl1.zero F)) :
    ∃ k, p.coeff k ≠ F.zero :=
  Classical.byContradiction fun hn => h fun a b => by
    rw [evalEuler_eq, evalAt, weyl1Sum_coeff]
    apply fs_zero; intro k _
    show F.mul _ _ = _
    rw [Classical.byContradiction fun hk => hn ⟨k, hk⟩, f_zero_mul]

/-! coefficients of affine substitution -/

theorem polySum_coeff (f : Nat → Poly F) (k : Nat) : ∀ n,
    (polySum F n f).coeff k = fieldSum F n (fun i => (f i).coeff k)
  | 0 => by show (if k = 0 then F.zero else F.zero) = F.zero; split <;> rfl
  | n + 1 => by
    show F.add _ _ = F.add _ _
    rw [polySum_coeff f k n]

theorem lin_coeff (c0 c1 : F.Carrier) (j : Nat) :
    (Poly.linear F c0 c1).coeff j = if j = 0 then c0 else if j = 1 then c1 else F.zero := rfl

theorem Lpow_coeff (c0 c1 : F.Carrier) : ∀ k : Nat,
    (∀ n, k < n → (Poly.pow (Poly.linear F c0 c1) k).coeff n = F.zero) ∧
    (Poly.pow (Poly.linear F c0 c1) k).coeff k = fieldPow F c1 k
  | 0 => ⟨fun n hn => by
      show (if n = 0 then F.one else F.zero) = F.zero
      rw [if_neg (by omega)], rfl⟩
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := Lpow_coeff c0 c1 k
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [show Poly.pow (Poly.linear F c0 c1) (k + 1) =
        Poly.mul (Poly.linear F c0 c1) (Poly.pow (Poly.linear F c0 c1) k) from rfl, pmul_coeff]
      apply fs_zero; intro j _
      rw [lin_coeff]
      by_cases h0 : j = 0
      · rw [if_pos h0, ih1 _ (by omega), f_mul_zero]
      · rw [if_neg h0]
        by_cases h1 : j = 1
        · rw [if_pos h1, ih1 _ (by omega), f_mul_zero]
        · rw [if_neg h1, f_zero_mul]
    · rw [show Poly.pow (Poly.linear F c0 c1) (k + 1) =
        Poly.mul (Poly.linear F c0 c1) (Poly.pow (Poly.linear F c0 c1) k) from rfl, pmul_coeff]
      rw [fs_single F _ _ 1 (by omega)]
      · rw [lin_coeff, if_neg (by omega), if_pos rfl, show k + 1 - 1 = k by omega, ih2]
        rfl
      · intro j _ hj
        rw [lin_coeff]
        by_cases h0 : j = 0
        · rw [if_pos h0, ih1 _ (by omega), f_mul_zero]
        · rw [if_neg h0, if_neg hj, f_zero_mul]

theorem sA_coeff (p : Poly F) (c0 c1 : F.Carrier) (n : Nat) :
    (p.substAffine c0 c1).coeff n =
      fieldSum F p.bound (fun k => F.mul (p.coeff k) ((Poly.pow (Poly.linear F c0 c1) k).coeff n)) := by
  rw [Poly.substAffine, polySum_coeff]
  rfl

theorem sA_monic (p : Poly F) (d : Nat) (hp : p.isMonicOfDeg d) (c0 c1 : F.Carrier) :
    (p.substAffine c0 c1).coeff d = fieldPow F c1 d ∧
    ∀ n, d < n → (p.substAffine c0 c1).coeff n = F.zero := by
  have hd : d < p.bound := Classical.byContradiction fun h =>
    F.one_ne_zero (hp.1 ▸ p.zero_above d (by omega))
  constructor
  · rw [sA_coeff, fs_single F _ _ d hd]
    · rw [hp.1, F.one_mul, (Lpow_coeff F c0 c1 d).2]
    · intro k _ hk
      by_cases hkd : d < k
      · rw [hp.2 k hkd, f_zero_mul]
      · rw [(Lpow_coeff F c0 c1 k).1 d (by omega), f_mul_zero]
  · intro n hn
    rw [sA_coeff]
    apply fs_zero; intro k _
    by_cases hkd : d < k
    · rw [hp.2 k hkd, f_zero_mul]
    · rw [(Lpow_coeff F c0 c1 k).1 n (by omega), f_mul_zero]

theorem fieldPow_negone : ∀ d, fieldPow F (F.neg F.one) d = F.negOnePow d
  | 0 => rfl
  | d + 1 => by
    show F.mul (F.neg F.one) (fieldPow F (F.neg F.one) d) = F.neg (F.negOnePow d)
    rw [fieldPow_negone d]
    simp only [mul_eq, neg_eq, one_eq]
    grind

theorem flip_monic (p : Poly F) (d : Nat) (hp : p.isMonicOfDeg d) (s : Int) :
    (p.flipShift d s).isMonicOfDeg d := by
  obtain ⟨h1, h2⟩ := sA_monic F p d hp (F.castInt s) (F.neg F.one)
  constructor
  · show F.mul _ _ = _
    rw [h1, fieldPow_negone, negOnePow_sq]
  · intro n hn
    show F.mul _ _ = _
    rw [h2 n hn, f_mul_zero]

/-! evaluation at a point -/

theorem eval_bound (p : Poly F) (c : F.Carrier) (N : Nat) (hN : p.bound ≤ N) :
    p.eval c = fieldSum F N (fun k => F.mul (p.coeff k) (fieldPow F c k)) := by
  apply fs_ext_bound F _ _ _ p.bound (Nat.le_refl _) hN
  intro j hj
  rw [p.zero_above j hj, f_zero_mul]

theorem eval_congr {p p' : Poly F} (h : p.equiv p') (c : F.Carrier) : p.eval c = p'.eval c := by
  rw [eval_bound F p c (p.bound + p'.bound) (by omega), eval_bound F p' c (p.bound + p'.bound) (by omega)]
  apply fs_congr; intro k _
  rw [h k]

theorem eval_add (p q : Poly F) (c : F.Carrier) :
    (Poly.add p q).eval c = F.add (p.eval c) (q.eval c) := by
  rw [eval_bound F (Poly.add p q) c (max p.bound q.bound) (Nat.le_refl _),
    eval_bound F p c (max p.bound q.bound) (Nat.le_max_left _ _),
    eval_bound F q c (max p.bound q.bound) (Nat.le_max_right _ _), ← fs_add]
  apply fs_congr; intro k _
  show F.mul (F.add _ _) _ = _
  rw [f_right_distrib]

theorem eval_scale (a : F.Carrier) (p : Poly F) (c : F.Carrier) :
    (Poly.scale a p).eval c = F.mul a (p.eval c) := by
  show fieldSum F p.bound _ = _
  rw [Poly.eval, ← fs_mul_left]
  apply fs_congr; intro k _
  show F.mul (F.mul _ _) _ = _
  rw [F.mul_assoc]

theorem eval_const (a c : F.Carrier) : (Poly.const F a).eval c = a := by
  show F.add F.zero (F.mul a F.one) = a
  rw [F.zero_add, f_mul_one]

theorem fieldPow_add (c : F.Carrier) (j : Nat) : ∀ i,
    fieldPow F c (i + j) = F.mul (fieldPow F c i) (fieldPow F c j)
  | 0 => by rw [Nat.zero_add]; show _ = F.mul F.one _; rw [F.one_mul]
  | i + 1 => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    show F.mul c (fieldPow F c (i + j)) = F.mul (F.mul c _) _
    rw [fieldPow_add c j i, F.mul_assoc]

theorem eval_mul (p q : Poly F) (c : F.Carrier) :
    (Poly.mul p q).eval c = F.mul (p.eval c) (q.eval c) := by
  have step : F.mul (p.eval c) (q.eval c) = fieldSum F p.bound (fun i => fieldSum F q.bound (fun j =>
      F.mul (F.mul (p.coeff i) (q.coeff j)) (fieldPow F c (i + j)))) := by
    rw [Poly.eval, F.mul_comm, ← fs_mul_left]
    apply fs_congr; intro i _
    rw [Poly.eval, F.mul_comm, ← fs_mul_left]
    apply fs_congr; intro j _
    rw [fieldPow_add]
    simp only [mul_eq]
    grind
  rw [step]
  show fieldSum F (p.bound + q.bound) _ = _
  have r1 : fieldSum F p.bound (fun i => fieldSum F q.bound (fun j =>
        F.mul (F.mul (p.coeff i) (q.coeff j)) (fieldPow F c (i + j)))) =
      fieldSum F (p.bound + q.bound) (fun i => fieldSum F (p.bound + q.bound - i) (fun j =>
        F.mul (F.mul (p.coeff i) (q.coeff j)) (fieldPow F c (i + j)))) := by
    rw [fs_ext_bound F p.bound (p.bound + q.bound) _ p.bound (Nat.le_refl _) (by omega)]
    · apply fs_congr; intro i hi
      by_cases hip : i < p.bound
      · apply fs_ext_bound F _ _ _ q.bound (Nat.le_refl _) (by omega)
        intro j hj
        rw [q.zero_above j hj, f_mul_zero, f_zero_mul]
      · rw [fs_zero F _ _ (fun j _ => by rw [p.zero_above i (by omega), f_zero_mul, f_zero_mul]),
          fs_zero F _ _ (fun j _ => by rw [p.zero_above i (by omega), f_zero_mul, f_zero_mul])]
    · intro i hi
      apply fs_zero; intro j _
      rw [p.zero_above i hi, f_zero_mul, f_zero_mul]
  rw [r1, fs_triangle]
  apply fs_congr; intro t _
  show F.mul (fieldSum F (t + 1) _) _ = _
  rw [F.mul_comm, ← fs_mul_left]
  apply fs_congr; intro r hr
  rw [show r + (t - r) = t by omega, F.mul_comm]

theorem eval_pow (p : Poly F) (c : F.Carrier) : ∀ k, (Poly.pow p k).eval c = fieldPow F (p.eval c) k
  | 0 => eval_const F _ _
  | k + 1 => by
    show (Poly.mul p (Poly.pow p k)).eval c = F.mul _ _
    rw [eval_mul, eval_pow p c k]

theorem eval_linear (c0 c1 c : F.Carrier) : (Poly.linear F c0 c1).eval c = F.add c0 (F.mul c1 c) := by
  show F.add (F.add F.zero (F.mul c0 F.one)) (F.mul c1 (F.mul c F.one)) = _
  rw [F.zero_add, f_mul_one, f_mul_one]

theorem eval_polySum (f : Nat → Poly F) (c : F.Carrier) : ∀ n,
    (polySum F n f).eval c = fieldSum F n (fun k => (f k).eval c)
  | 0 => eval_const F _ _
  | n + 1 => by
    show (Poly.add _ _).eval c = F.add _ _
    rw [eval_add, eval_polySum f c n]

theorem eval_sA (p : Poly F) (c0 c1 c : F.Carrier) :
    (p.substAffine c0 c1).eval c = p.eval (F.add c0 (F.mul c1 c)) := by
  rw [Poly.substAffine, eval_polySum]
  apply fs_congr; intro k _
  rw [eval_scale, eval_pow, eval_linear]

theorem negOnePow_ne (d : Nat) (x : F.Carrier) :
    F.mul (F.negOnePow d) x = F.zero ↔ x = F.zero := by
  constructor
  · intro h
    have := congrArg (F.mul (F.negOnePow d)) h
    rw [← F.mul_assoc, negOnePow_sq, F.one_mul, f_mul_zero] at this
    exact this
  · intro h; rw [h, f_mul_zero]

theorem flip_root (p : Poly F) (d : Nat) (s : Int) (α : F.Carrier) :
    p.eval α = F.zero ↔ (p.flipShift d s).eval (F.add (F.neg α) (F.castInt s)) = F.zero := by
  show _ ↔ (Poly.scale _ _).eval _ = _
  rw [eval_scale, negOnePow_ne, eval_sA]
  have : F.add (F.castInt s) (F.mul (F.neg F.one) (F.add (F.neg α) (F.castInt s))) = α := by
    simp only [add_eq, mul_eq, neg_eq, one_eq]
    grind
  rw [this]

end V9

end OMA.S_mo_269864.D211B


namespace OMA.S_mo_269864.D211B

open OMA.S_mo_269864

universe u

section V10
variable (F : CharZeroField.{u})

theorem isB_ideal (P : Weyl1 F) (g : Poly F) (d : Nat) (hg : g.isMonicOfDeg d) (hgI : P.isBFunction g)
    (hmin : ∀ p d', P.isBFunction p → p.isMonicOfDeg d' → d ≤ d') :
    ∀ b, P.isBFunction b ↔ ∃ q, b.equiv (Poly.mul q g) :=
  ideal_gen F (fun b => P.isBFunction b) (fun _ _ h hb => isB_congr F h hb)
    (fun _ _ hp hq => isB_add F hp hq) (fun c _ hp => isB_scale F c hp) (fun q _ hp => isB_mul F q hp)
    g d hg hgI hmin

theorem flip_isB {P : Weyl1 F} {m : Int} (hP : P.hasVDeg m) {b : Poly F} (d : Nat) (hb : P.isBFunction b) :
    P.tau.isBFunction (b.flipShift d (m - 1)) :=
  isB_scale F _ (flip_bfun F hP hb)

theorem part2c (P : Weyl1 F) (m : Int) (hP : P.hasVDeg m) :
    P.tau.hasVDeg m ∧
    ∃ (d : Nat) (bM bDual : Poly F),
      bM.isMonicOfDeg d ∧
      bDual.isMonicOfDeg d ∧
      (∀ b : Poly F, P.isBFunction b ↔ ∃ q : Poly F, b.equiv (Poly.mul q bM)) ∧
      (∀ b : Poly F, P.tau.isBFunction b ↔ ∃ q : Poly F, b.equiv (Poly.mul q bDual)) ∧
      bDual.equiv (bM.flipShift d (m - 1)) ∧
      (∀ α : F.Carrier,
        bM.eval α = F.zero ↔
          bDual.eval (F.add (F.neg α) (F.castInt (m - 1))) = F.zero) := by
  refine ⟨tau_hasVDeg F hP, ?_⟩
  obtain ⟨p, hp, hp0⟩ := bfun_exists F hP
  obtain ⟨k0, hk0⟩ := poly_ne_of_eval F hp0
  obtain ⟨t, _, hmon⟩ := poly_top F p p.bound (fun k hk => p.zero_above k hk) k0 hk0
  obtain ⟨d, ⟨bM, hbM, hmonM⟩, hdmin⟩ := exists_min
    (fun n => ∃ g, P.isBFunction g ∧ g.isMonicOfDeg n) t ⟨_, isB_scale F _ hp, hmon⟩
  have hminP : ∀ g d', P.isBFunction g → g.isMonicOfDeg d' → d ≤ d' := fun g d' hg hgm =>
    Classical.byContradiction fun hlt => hdmin d' (by omega) ⟨g, hg, hgm⟩
  have hminT : ∀ g d', P.tau.isBFunction g → g.isMonicOfDeg d' → d ≤ d' := by
    intro g d' hg hgm
    have h1 := flip_isB F (tau_hasVDeg F hP) d' hg
    exact hminP _ d' (bfun_congrP F (tau_tau F P) h1) (flip_monic F g d' hgm _)
  refine ⟨d, bM, bM.flipShift d (m - 1), hmonM, flip_monic F bM d hmonM _,
    isB_ideal F P bM d hmonM hbM hminP,
    isB_ideal F P.tau _ d (flip_monic F bM d hmonM _) (flip_isB F hP d hbM) hminT,
    fun _ => rfl, fun α => flip_root F bM d (m - 1) α⟩

theorem part3 (n : Nat) (w : Fin n → Int) (P : Fin n → Weyl1 F) (m : Fin n → Int)
    (α : Fin n → F.Carrier) (hP : ∀ i : Fin n, (P i).hasVDeg (m i)) :
    (∀ i : Fin n, ∃ (d : Nat) (bM bDual : Poly F),
      bM.isMonicOfDeg d ∧ bDual.isMonicOfDeg d ∧
      (∀ b, (P i).isBFunction b ↔ ∃ q, b.equiv (Poly.mul q bM)) ∧
      (∀ b, (P i).tau.isBFunction b ↔ ∃ q, b.equiv (Poly.mul q bDual)) ∧
      (bM.eval (α i) = F.zero →
        bDual.eval (F.add (F.neg (α i)) (F.castInt (m i - 1))) = F.zero)) ∧
    fieldFinSum F n (fun i => F.mul (F.castInt (w i)) (F.add (F.neg (α i)) (F.castInt (m i - 1)))) =
      F.add
        (F.neg (fieldFinSum F n (fun i => F.mul (F.castInt (w i)) (α i))))
        (F.add (F.neg (F.castInt (intFinSum n w)))
          (F.castInt (intFinSum n (fun i => w i * m i)))) := by
  refine ⟨fun i => ?_, part3_arith F n w m α⟩
  obtain ⟨_, d, bM, bDual, h1, h2, h3, h4, _, h6⟩ := part2c F (P i) (m i) (hP i)
  exact ⟨d, bM, bDual, h1, h2, h3, h4, (h6 (α i)).1⟩

end V10

end OMA.S_mo_269864.D211B

open OMA.S_mo_269864 OMA.S_mo_269864.D211B in
theorem OMA.solution : type_of% @OMA.S_mo_269864.main := fun F =>
  ⟨weyl_rel F, tau_X F, tau_D F, tau_anti F, tau_tau F, tau_inV F, part1g F, part1h F,
    domain F, part2b F, part2c F, part3 F, part4 F⟩

