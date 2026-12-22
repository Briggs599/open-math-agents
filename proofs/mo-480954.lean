import OMAStatements.S_mo_480954

namespace OMA.S_mo_480954.Proof
open OMA.S_mo_480954

section AG
variable (A : AbGrp)

theorem ag_add_zero (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm]; exact A.zero_add a

theorem ag_add_neg (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm]; exact A.add_left_neg a

theorem ag_cancel_left {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  have h2 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

theorem ag_neg_unique {a b : A.Carrier} (h : A.add a b = A.zero) : b = A.neg a :=
  ag_cancel_left A (h.trans (ag_add_neg A a).symm)

theorem ag_neg_neg (a : A.Carrier) : A.neg (A.neg a) = a :=
  (ag_neg_unique A (A.add_left_neg a)).symm

theorem ag_neg_zero : A.neg A.zero = A.zero :=
  (ag_neg_unique A (A.zero_add A.zero)).symm

theorem ag_swap (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc a b (A.add c d), ← A.add_assoc b c d, A.add_comm b c,
      A.add_assoc c b d, ← A.add_assoc a c (A.add b d)]

theorem ag_neg_add (a b : A.Carrier) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  refine (ag_neg_unique A ?_).symm
  rw [ag_swap, ag_add_neg, ag_add_neg, A.zero_add]

theorem ag_sub_self (a : A.Carrier) : abSub A a a = A.zero := ag_add_neg A a

theorem ag_eq_of_sub {a b : A.Carrier} (h : abSub A a b = A.zero) : a = b := by
  have h1 : A.add (A.add a (A.neg b)) b = A.add A.zero b := congrArg (fun z => A.add z b) h
  rw [A.add_assoc, A.add_left_neg, ag_add_zero, A.zero_add] at h1
  exact h1

theorem ag_sub_add (a b : A.Carrier) : A.add (abSub A a b) b = a := by
  show A.add (A.add a (A.neg b)) b = a
  rw [A.add_assoc, A.add_left_neg, ag_add_zero]

theorem ag_add_sub (a b : A.Carrier) : abSub A (A.add a b) b = a := by
  show A.add (A.add a b) (A.neg b) = a
  rw [A.add_assoc, ag_add_neg, ag_add_zero]

theorem ag_sub_zero (a : A.Carrier) : abSub A a A.zero = a := by
  show A.add a (A.neg A.zero) = a
  rw [ag_neg_zero, ag_add_zero]

theorem nsm_zero (n : Nat) : abNsmul A n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => show A.add (abNsmul A n A.zero) A.zero = A.zero; rw [ih, A.zero_add]

theorem nsm_add (n : Nat) (a b : A.Carrier) :
    abNsmul A n (A.add a b) = A.add (abNsmul A n a) (abNsmul A n b) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ n ih =>
    show A.add (abNsmul A n (A.add a b)) (A.add a b) =
      A.add (A.add (abNsmul A n a) a) (A.add (abNsmul A n b) b)
    rw [ih, ag_swap]

theorem nsm_neg (n : Nat) (a : A.Carrier) : abNsmul A n (A.neg a) = A.neg (abNsmul A n a) := by
  refine ag_neg_unique A ?_
  rw [← nsm_add, ag_add_neg, nsm_zero]

theorem nsm_sub (n : Nat) (a b : A.Carrier) :
    abNsmul A n (abSub A a b) = abSub A (abNsmul A n a) (abNsmul A n b) := by
  show abNsmul A n (A.add a (A.neg b)) = A.add (abNsmul A n a) (A.neg (abNsmul A n b))
  rw [nsm_add, nsm_neg]

end AG

section Hom
variable {A B : AbGrp} (f : AbHom A B)

theorem hom_zero : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have h2 : B.add (f.toFun A.zero) B.zero = B.add (f.toFun A.zero) (f.toFun A.zero) := by
    rw [ag_add_zero]; exact h
  exact (ag_cancel_left B h2).symm

theorem hom_neg (a : A.Carrier) : f.toFun (A.neg a) = B.neg (f.toFun a) := by
  refine ag_neg_unique B ?_
  rw [← f.map_add, ag_add_neg, hom_zero]

theorem hom_sub (a b : A.Carrier) : f.toFun (abSub A a b) = abSub B (f.toFun a) (f.toFun b) := by
  show f.toFun (A.add a (A.neg b)) = B.add (f.toFun a) (B.neg (f.toFun b))
  rw [f.map_add, hom_neg]

theorem hom_nsm (n : Nat) (a : A.Carrier) : f.toFun (abNsmul A n a) = abNsmul B n (f.toFun a) := by
  induction n with
  | zero => exact hom_zero f
  | succ n ih =>
    show f.toFun (A.add (abNsmul A n a) a) = B.add (abNsmul B n (f.toFun a)) (f.toFun a)
    rw [f.map_add, ih]

theorem inj_of_ker (h : ∀ x, f.toFun x = B.zero → x = A.zero) : IsInj f := by
  intro x y hxy
  apply ag_eq_of_sub A
  apply h
  rw [hom_sub, hxy, ag_sub_self]

theorem ker_of_inj (h : IsInj f) (x : A.Carrier) (hx : f.toFun x = B.zero) : x = A.zero :=
  h _ _ (hx.trans (hom_zero f).symm)

end Hom

/-! five lemma -/
theorem five {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGrp}
    {a1 : AbHom A1 A2} {a2 : AbHom A2 A3} {a3 : AbHom A3 A4} {a4 : AbHom A4 A5}
    {b1 : AbHom B1 B2} {b2 : AbHom B2 B3} {b3 : AbHom B3 B4} {b4 : AbHom B4 B5}
    {f1 : AbHom A1 B1} {f2 : AbHom A2 B2} {f3 : AbHom A3 B3} {f4 : AbHom A4 B4}
    {f5 : AbHom A5 B5}
    (ea1 : IsExactAt a1 a2) (ea2 : IsExactAt a2 a3) (ea3 : IsExactAt a3 a4)
    (eb1 : IsExactAt b1 b2) (eb2 : IsExactAt b2 b3) (eb3 : IsExactAt b3 b4)
    (s1 : ∀ x, f2.toFun (a1.toFun x) = b1.toFun (f1.toFun x))
    (s2 : ∀ x, f3.toFun (a2.toFun x) = b2.toFun (f2.toFun x))
    (s3 : ∀ x, f4.toFun (a3.toFun x) = b3.toFun (f3.toFun x))
    (s4 : ∀ x, f5.toFun (a4.toFun x) = b4.toFun (f4.toFun x))
    (h1 : IsSurj f1) (h2 : IsBij f2) (h4 : IsBij f4) (h5 : IsInj f5) : IsBij f3 := by
  constructor
  · apply inj_of_ker
    intro c hc
    have hy : a3.toFun c = A4.zero := by
      apply ker_of_inj f4 h4.1
      rw [s3, hc, hom_zero]
    obtain ⟨b, hb⟩ := ea2.2 c hy
    have hb2 : b2.toFun (f2.toFun b) = B3.zero := by rw [← s2, hb, hc]
    obtain ⟨a', ha'⟩ := eb1.2 _ hb2
    obtain ⟨a, ha⟩ := h1 a'
    have hb' : b = a1.toFun a := h2.1 _ _ (by rw [s1, ha, ha'])
    rw [← hb, hb', ea1.1]
  · intro d
    obtain ⟨e, he⟩ := h4.2 (b3.toFun d)
    have he2 : a4.toFun e = A5.zero := by
      apply ker_of_inj f5 h5
      rw [s4, he, eb3.1]
    obtain ⟨c, hc⟩ := ea3.2 e he2
    have hd : b3.toFun (abSub B3 d (f3.toFun c)) = B4.zero := by
      rw [hom_sub, ← s3, hc, he, ag_sub_self]
    obtain ⟨g, hg⟩ := eb2.2 _ hd
    obtain ⟨h, hh⟩ := h2.2 g
    refine ⟨A3.add c (a2.toFun h), ?_⟩
    rw [f3.map_add, s2, hh, hg, B3.add_comm, ag_sub_add]

theorem tors_of_bij {A B : AbGrp} (f : AbHom A B) (h : IsBij f) : IsTorsBij f :=
  ⟨fun x y _ _ hxy => h.1 x y hxy, fun y ⟨n, hn, hy⟩ => by
    obtain ⟨x, hx⟩ := h.2 y
    refine ⟨x, ⟨n, hn, ?_⟩, hx⟩
    apply ker_of_inj f h.1
    rw [hom_nsm, hx, hy]⟩

theorem part1 : ∀ E : ExpSeqMor,
      (IsSurj E.fH1Z → IsBij E.fH1O → IsBij E.fH2Z → IsInj E.fH2O → IsBij E.fPic) ∧
      (IsSurj E.fH2Z → IsBij E.fH2O → IsBij E.fH3Z → IsInj E.fH3O →
        IsBij E.fH2Os ∧ IsTorsBij E.fH2Os) := by
  intro E
  refine ⟨fun h1 h2 h4 h5 => five E.exY1 E.exY2 E.exY3 E.exX1 E.exX2 E.exX3
      E.sq1 E.sq2 E.sq3 E.sq4 h1 h2 h4 h5, fun h1 h2 h4 h5 => ?_⟩
  have hb := five E.exY4 E.exY5 E.exY6 E.exX4 E.exX5 E.exX6
      E.sq4 E.sq5 E.sq6 E.sq7 h1 h2 h4 h5
  exact ⟨hb, tors_of_bij _ hb⟩

end OMA.S_mo_480954.Proof

namespace OMA.S_mo_480954.Proof
open OMA.S_mo_480954

theorem sub_add_sub (A : AbGrp) (a x y : A.Carrier) :
    A.add (abSub A a x) (abSub A x y) = abSub A a y := by
  show A.add (A.add a (A.neg x)) (A.add x (A.neg y)) = A.add a (A.neg y)
  rw [A.add_assoc, ← A.add_assoc (A.neg x) x, A.add_left_neg, A.zero_add]

theorem neg_sub (A : AbGrp) (x y : A.Carrier) : A.neg (abSub A x y) = abSub A y x := by
  show A.neg (A.add x (A.neg y)) = A.add y (A.neg x)
  rw [ag_neg_add, ag_neg_neg, A.add_comm]

section Gr
variable (V : FilteredAbGrp)

theorem gr_exact (a b : V.ambient.Carrier)
    (h : (Quot.mk (Gr0Rel V) a : Gr0 V) = Quot.mk (Gr0Rel V) b) : Gr0Rel V a b := by
  have hw : ∀ x y, Gr0Rel V x y → Gr0Rel V a x = Gr0Rel V a y := fun x y hxy => propext
    ⟨fun hx => by
      have := V.F1_add _ _ hx hxy
      rw [sub_add_sub] at this; exact this,
     fun hy => by
      have := V.F1_add _ _ hy (V.F1_neg _ hxy)
      rw [neg_sub, sub_add_sub] at this; exact this⟩
  have h2 := congrArg (Quot.lift (fun x => Gr0Rel V a x) hw) h
  have h3 : Gr0Rel V a a = Gr0Rel V a b := h2
  rw [← h3]
  show V.F1 (abSub V.ambient a a)
  rw [ag_sub_self]; exact V.F1_zero

end Gr

def grMap {W V : FilteredAbGrp} (T : StrictFilteredHom W V) : Gr0 W → Gr0 V :=
  Quot.lift (fun w => Quot.mk (Gr0Rel V) (T.map.toFun w)) (fun a b hab => Quot.sound (by
    show V.F1 (abSub V.ambient (T.map.toFun a) (T.map.toFun b))
    rw [← hom_sub]; exact T.pres_F1 _ hab))

theorem part2a : ∀ (W V : FilteredAbGrp) (T : StrictFilteredHom W V),
    IsBij T.map →
    ∃ (grMap : Gr0 W → Gr0 V),
      (∀ w, grMap (Quot.mk _ w) = Quot.mk _ (T.map.toFun w)) ∧
      (∀ x y, grMap x = grMap y → x = y) ∧
      (∀ y, ∃ x, grMap x = y) := by
  intro W V T hT
  refine ⟨grMap T, fun _ => rfl, fun x y hxy => ?_, fun y => ?_⟩
  · induction x using Quot.ind with
    | _ a =>
    induction y using Quot.ind with
    | _ b =>
    have h := gr_exact V _ _ hxy
    have h2 : V.F1 (T.map.toFun (abSub W.ambient a b)) := by
      rw [hom_sub]; exact h
    obtain ⟨w', hw', hTw⟩ := T.strict_F1 _ h2
    have := hT.1 _ _ hTw
    apply Quot.sound
    show W.F1 (abSub W.ambient a b)
    rw [← this]; exact hw'
  · induction y using Quot.ind with
    | _ b =>
    obtain ⟨a, ha⟩ := hT.2 b
    exact ⟨Quot.mk _ a, by rw [← ha]; rfl⟩

/-! Part 2b counterexample -/

def uAb : AbGrp where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl

def z2Ab : AbGrp where
  Carrier := Bool
  zero := false
  add := xor
  neg x := x
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_left_neg a := by cases a <;> rfl

def toU (A : AbGrp) : AbHom A uAb := ⟨fun _ => (), fun _ _ => rfl⟩

def fromU (A : AbGrp) : AbHom uAb A := ⟨fun _ => A.zero, fun _ _ => (A.zero_add A.zero).symm⟩

def idH (A : AbGrp) : AbHom A A := ⟨fun x => x, fun _ _ => rfl⟩

theorem exUU : IsExactAt (toU uAb) (toU uAb) := ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩

def cex : ExpSeqMor where
  H1Z_Y := uAb
  H1O_Y := z2Ab
  Pic_Y := z2Ab
  H2Z_Y := uAb
  H2O_Y := uAb
  H2Os_Y := uAb
  H3Z_Y := uAb
  H3O_Y := uAb
  H1Z_X := uAb
  H1O_X := uAb
  Pic_X := uAb
  H2Z_X := uAb
  H2O_X := uAb
  H2Os_X := uAb
  H3Z_X := uAb
  H3O_X := uAb
  y1 := fromU z2Ab
  y2 := idH z2Ab
  y3 := toU z2Ab
  y4 := toU uAb
  y5 := toU uAb
  y6 := toU uAb
  y7 := toU uAb
  x1 := toU uAb
  x2 := toU uAb
  x3 := toU uAb
  x4 := toU uAb
  x5 := toU uAb
  x6 := toU uAb
  x7 := toU uAb
  exY1 := ⟨fun _ => rfl, fun _ h => ⟨(), h.symm⟩⟩
  exY2 := ⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩
  exY3 := ⟨fun _ => rfl, fun _ _ => ⟨false, rfl⟩⟩
  exY4 := exUU
  exY5 := exUU
  exY6 := exUU
  exX1 := exUU
  exX2 := exUU
  exX3 := exUU
  exX4 := exUU
  exX5 := exUU
  exX6 := exUU
  fH1Z := toU uAb
  fH1O := toU z2Ab
  fPic := toU z2Ab
  fH2Z := toU uAb
  fH2O := toU uAb
  fH2Os := toU uAb
  fH3Z := toU uAb
  fH3O := toU uAb
  sq1 _ := rfl
  sq2 _ := rfl
  sq3 _ := rfl
  sq4 _ := rfl
  sq5 _ := rfl
  sq6 _ := rfl
  sq7 _ := rfl

theorem bijUU : IsBij (toU uAb) := ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩

theorem notInjZ2 : ¬ IsInj (toU z2Ab) := fun h => Bool.noConfusion (h true false rfl : (true : Bool) = false)

theorem part2b : ∃ E : ExpSeqMor,
    IsBij E.fH1Z ∧ IsBij E.fH2Z ∧ IsBij E.fH3Z ∧ ¬ IsInj E.fH1O ∧ ¬ IsInj E.fPic :=
  ⟨cex, bijUU, bijUU, bijUU, notInjZ2, notInjZ2⟩

/-! Part 3 -/

theorem part3a {A B : AbGrp} (φ : AbHom A B) (n : Nat) (h : IsModNBij φ n) :
    HasUniqNDivKerCoker φ n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx hn => h1 x hn hx, fun x hx => ?_, fun y ⟨a, ha⟩ => ?_, fun y => ?_⟩
  · obtain ⟨y, hy⟩ := h3 x ⟨B.zero, by rw [hx, nsm_zero]⟩
    have hy2 : abNsmul B n (φ.toFun y) = B.zero := by rw [← hom_nsm, hy, hx]
    obtain ⟨z, hz, hz2⟩ := h2 _ hy2
    refine ⟨abSub A y z, ?_, ?_⟩
    · rw [hom_sub, hz2, ag_sub_self]
    · rw [nsm_sub, hy, hz, ag_sub_zero]
  · obtain ⟨a1, ha1⟩ := h3 a ⟨y, ha.symm⟩
    have hd : abNsmul B n (abSub B y (φ.toFun a1)) = B.zero := by
      rw [nsm_sub, ← hom_nsm, ha1, ha, ag_sub_self]
    obtain ⟨z, _, hz⟩ := h2 _ hd
    refine ⟨A.add a1 z, ?_⟩
    rw [φ.map_add, hz, B.add_comm, ag_sub_add]
  · obtain ⟨x, y', hy'⟩ := h4 y
    exact ⟨y', x, by rw [hy', ag_sub_add]⟩

theorem part3b (n : Nat) (K : KummerMor n) (hU : IsBij K.fUmod) (h1 : IsBij K.fH1mu)
    (h2 : IsBij K.fH2mu) (hB : IsInj K.fBrTors) : IsModNBij K.fPic n := by
  refine ⟨fun x hx hfx => ?_, fun y hy => ?_, fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨h, rfl⟩ := K.k1Y_surj_tors x hx
    rw [K.sq1b] at hfx
    obtain ⟨u', hu'⟩ := K.k1X_exact.2 _ hfx
    obtain ⟨u, rfl⟩ := hU.2 u'
    have : h = K.iY1.toFun u := h1.1 _ _ (by rw [K.sq1a, hu'])
    rw [this, K.k1Y_exact.1]
  · obtain ⟨h', rfl⟩ := K.k1X_surj_tors y hy
    obtain ⟨h, rfl⟩ := h1.2 h'
    exact ⟨K.qY1.toFun h, K.k1Y_im_tors h, K.sq1b h⟩
  · have h0 : K.iX2.toFun (K.fPic.toFun x) = K.H2mu_X.zero := (K.k2X_ker _).2 hx
    rw [← K.sq2a] at h0
    exact (K.k2Y_ker x).1 (ker_of_inj _ h2.1 _ h0)
  · obtain ⟨h, hh⟩ := h2.2 (K.iX2.toFun y)
    have hq : K.qY2.toFun h = K.BrTors_Y.zero := by
      apply ker_of_inj _ hB
      rw [K.sq2b, hh, K.k2X_exact.1]
    obtain ⟨x, rfl⟩ := K.k2Y_exact.2 h hq
    refine ⟨x, (K.k2X_ker _).1 ?_⟩
    rw [hom_sub, ← K.sq2a, hh, ag_sub_self]

end OMA.S_mo_480954.Proof

namespace OMA.S_mo_480954.Proof
open OMA.S_mo_480954

theorem bez (a b : Nat) : ∃ x y : Int, x * a + y * b = (Nat.gcd a b : Int) := by
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by rw [Nat.gcd_zero_left]; omega⟩
  | H1 m n _ ih =>
    obtain ⟨x, y, h⟩ := ih
    rw [← Nat.gcd_rec] at h
    refine ⟨y - x * ((n / m : Nat) : Int), x, ?_⟩
    have hn : (n : Int) = ((n % m : Nat) : Int) + (m : Int) * ((n / m : Nat) : Int) := by
      have := Nat.mod_add_div n m
      rw [← Int.natCast_mul, ← Int.natCast_add, this]
    rw [hn, Int.sub_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm ((n / m : Nat) : Int) (m : Int)]
    omega

theorem bez1 (n p : Nat) (hc : Nat.gcd n p = 1) : ∃ a b : Int, a * n + b * p = 1 := by
  obtain ⟨a, b, h⟩ := bez n p
  rw [hc] at h
  exact ⟨a, b, h⟩

theorem intNsm (n : Nat) (x : Int) : abNsmul intAbGrp n x = (n : Int) * x := by
  induction n with
  | zero => show (0 : Int) = ((0 : Nat) : Int) * x; rw [Int.natCast_zero, Int.zero_mul]
  | succ n ih =>
    show Int.add (abNsmul intAbGrp n x) x = ((n + 1 : Nat) : Int) * x
    rw [ih, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    rfl

theorem zNsm (p : Nat) (hp : p ≥ 2) (n : Nat) (x : Fin p) :
    (abNsmul (zmodAbGrp p hp) n x).val = n * x.val % p := by
  induction n with
  | zero => show 0 = 0 * x.val % p; rw [Nat.zero_mul, Nat.zero_mod]
  | succ n ih =>
    show ((abNsmul (zmodAbGrp p hp) n x).val + x.val) % p = (n + 1) * x.val % p
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

theorem prodNsm (A B : AbGrp) (n : Nat) (z : A.Carrier × B.Carrier) :
    abNsmul (prodAbGrp A B) n z = (abNsmul A n z.1, abNsmul B n z.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (prodAbGrp A B).add (abNsmul (prodAbGrp A B) n z) z = _
    rw [ih]; rfl

theorem inv_mod (n p : Nat) (hp : p ≥ 2) (hc : Nat.gcd n p = 1) : ∃ c : Nat, n * c % p = 1 := by
  obtain ⟨a, b, h⟩ := bez1 n p hc
  have hp0 : (p : Int) ≠ 0 := by omega
  have hA := Int.emod_nonneg a hp0
  refine ⟨(a % (p : Int)).toNat, ?_⟩
  have hc' : (((a % (p : Int)).toNat : Nat) : Int) = a % (p : Int) := Int.toNat_of_nonneg hA
  apply Int.ofNat_inj.1
  rw [Int.natCast_emod, Int.natCast_mul, hc', Int.emod_def a]
  have e : (n : Int) * (a - (p : Int) * (a / (p : Int))) =
      1 + (p : Int) * (-b - (n : Int) * (a / (p : Int))) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_neg, Int.mul_left_comm (n : Int) (p : Int),
      Int.mul_comm (n : Int) a, Int.mul_comm (p : Int) b]
    omega
  rw [e, Int.add_mul_emod_self_left]
  have : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this]; rfl

theorem frobModN (p : Nat) (n : Nat) (hn : n > 0) (hc : Nat.gcd n p = 1) :
    IsModNBij (frobPicHom p) n := by
  obtain ⟨a, b, hab⟩ := bez1 n p hc
  refine ⟨fun (x : Int) h1 _ => ?_, fun (y : Int) hy => ?_, fun (x : Int) ⟨(z : Int), hz⟩ => ?_,
    fun (y : Int) => ?_⟩
  · have h : (n : Int) * x = 0 := (intNsm n x).symm.trans h1
    rcases Int.mul_eq_zero.1 h with h | h
    · omega
    · exact h
  · have h : (n : Int) * y = 0 := (intNsm n y).symm.trans hy
    rcases Int.mul_eq_zero.1 h with h | h
    · omega
    · refine ⟨(0 : Int), (intNsm n 0).trans (Int.mul_zero _), ?_⟩
      show (p : Int) * 0 = y
      rw [Int.mul_zero, h]
  · have hz' : (n : Int) * z = (p : Int) * x := (intNsm n z).symm.trans hz
    refine ⟨a * x + b * z, (intNsm _ _).trans ?_⟩
    show (n : Int) * (a * x + b * z) = x
    rw [Int.mul_add, Int.mul_left_comm (n : Int) b z, hz', Int.mul_left_comm (n : Int) a x,
      ← Int.mul_assoc b, ← Int.mul_assoc a, ← Int.add_mul]
    rw [hab, Int.one_mul]
  · refine ⟨b * y, a * y, (intNsm _ _).trans ?_⟩
    show (n : Int) * (a * y) = y + -((p : Int) * (b * y))
    have e : (a * (n : Int) + b * (p : Int)) * y = y := by rw [hab, Int.one_mul]
    rw [Int.add_mul] at e
    rw [Int.mul_left_comm, ← Int.mul_assoc (p : Int) b y, Int.mul_comm (p : Int) b]
    have e2 := Int.mul_assoc a (n : Int) y
    omega

theorem frobNotSurj (p : Nat) (hp : p ≥ 2) : ¬ IsSurj (frobPicHom p) := by
  intro h
  obtain ⟨(m : Int), hm⟩ := h (1 : Int)
  have h2 : ((p : Int) * m).natAbs = 1 := by
    have : (p : Int) * m = 1 := hm
    rw [this]; rfl
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
  have := Nat.eq_one_of_mul_eq_one_right h2
  omega

theorem cuspModN (p : Nat) (hp : p ≥ 2) (n : Nat) (hn : n > 0) (hc : Nat.gcd n p = 1) :
    IsModNBij (cuspPicHom p hp) n := by
  refine ⟨fun z h1 h2 => ?_, fun (y : Int) hy => ?_, fun z ⟨w, hw⟩ => ?_, fun (y : Int) => ?_⟩
  · obtain ⟨m, x⟩ := z
    rw [prodNsm] at h1
    have hx : (abNsmul (zmodAbGrp p hp) n x).val = 0 := congrArg (fun q => Fin.val (Prod.snd q)) h1
    have hx' : n * x.val % p = 0 := (zNsm p hp n x).symm.trans hx
    have hd : p ∣ n * x.val := Nat.dvd_of_mod_eq_zero hx'
    have hcop : Nat.Coprime p n := by
      show Nat.gcd p n = 1
      rw [Nat.gcd_comm]; exact hc
    have hx0 := Nat.eq_zero_of_dvd_of_lt (Nat.Coprime.dvd_of_dvd_mul_left hcop hd) x.isLt
    have hm : m = intAbGrp.zero := h2
    apply Prod.ext
    · exact hm
    · exact Fin.ext hx0
  · have hy' : (n : Int) * y = 0 := (intNsm n y).symm.trans hy
    rcases Int.mul_eq_zero.1 hy' with h | h
    · omega
    · exact ⟨(prodAbGrp intAbGrp (zmodAbGrp p hp)).zero, nsm_zero _ n, h.symm⟩
  · obtain ⟨m, x⟩ := z
    obtain ⟨c, hcn⟩ := inv_mod n p hp hc
    refine ⟨(w, ⟨c * x.val % p, Nat.mod_lt _ (by omega)⟩), ?_⟩
    rw [prodNsm]
    apply Prod.ext
    · exact hw
    · apply Fin.ext
      rw [zNsm]
      show n * (c * x.val % p) % p = x.val
      rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, hcn, Nat.one_mul,
        Nat.mod_eq_of_lt x.isLt]
  · refine ⟨(y, (zmodAbGrp p hp).zero), ⟨intAbGrp.zero, ?_⟩⟩
    rw [nsm_zero]
    exact (ag_sub_self intAbGrp y).symm

theorem cuspNotInj (p : Nat) (hp : p ≥ 2) : ¬ IsInj (cuspPicHom p hp) := by
  intro h
  have := h ((0 : Int), (⟨1, by omega⟩ : Fin p)) ((0 : Int), (⟨0, by omega⟩ : Fin p)) rfl
  have h2 := congrArg (fun q => Fin.val (Prod.snd q)) this
  exact Nat.one_ne_zero h2

end OMA.S_mo_480954.Proof

open OMA.S_mo_480954 OMA.S_mo_480954.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_480954.main :=
  ⟨part1, ⟨part2a, part2b⟩,
    ⟨fun φ n h => part3a φ n h, fun n K hU h1 h2 hB =>
      ⟨part3b n K hU h1 h2 hB, part3a _ n (part3b n K hU h1 h2 hB)⟩⟩,
    fun p hp => ⟨fun n hn hc => frobModN p n hn hc, frobNotSurj p hp,
      fun n hn hc => cuspModN p hp n hn hc, cuspNotInj p hp⟩⟩

