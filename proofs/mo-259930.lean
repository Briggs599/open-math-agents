import OMAStatements.S_mo_259930

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

section AG
variable (A : AbGrp)

theorem ag_add_zero (a : A.Carrier) : A.add a A.zero = a := by rw [A.add_comm]; exact A.zero_add a

theorem ag_add_neg (a : A.Carrier) : A.add a (A.neg a) = A.zero := by rw [A.add_comm]; exact A.add_left_neg a

theorem ag_cancel_left {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  have h2 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

theorem ag_eq_of_sub {a b : A.Carrier} (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 : A.add (A.add a (A.neg b)) b = A.add A.zero b := congrArg (fun z => A.add z b) h
  rw [A.add_assoc, A.add_left_neg, ag_add_zero, A.zero_add] at h1
  exact h1

theorem ag_sub_self (a : A.Carrier) : A.add a (A.neg a) = A.zero := ag_add_neg A a

end AG

section HomL
variable {A B : AbGrp} (f : AbHom A B)

theorem hom_zero : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have h2 : B.add (f.toFun A.zero) B.zero = B.add (f.toFun A.zero) (f.toFun A.zero) := by
    rw [ag_add_zero]; exact h
  exact (ag_cancel_left B h2).symm

theorem hom_neg (a : A.Carrier) : f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h : B.add (f.toFun a) (f.toFun (A.neg a)) = B.add (f.toFun a) (B.neg (f.toFun a)) := by
    rw [← f.map_add, ag_add_neg, hom_zero, ag_add_neg]
  exact ag_cancel_left B h

end HomL

/-- isomorphism from a quotient by the kernel of a split surjection -/
def quotIso (A : AbGrp) (S : SubgroupPred A) (T : AbGrp) (φ : AbHom A T) (σ : AbHom T A)
    (hφσ : ∀ t, φ.toFun (σ.toFun t) = t) (hker : ∀ x, S.mem x ↔ φ.toFun x = T.zero) :
    AbIso (QuotientAbGrp A S) T where
  toHom := ⟨fun (q : Quot (QuotientRel A S)) => Quot.lift φ.toFun (fun x y (h : S.mem (A.add x (A.neg y))) => by
      have h1 := (hker _).1 h
      rw [φ.map_add, hom_neg] at h1
      exact ag_eq_of_sub T h1) q, fun x y => by
    induction x using Quot.ind with | mk a =>
    induction y using Quot.ind with | mk b =>
    exact φ.map_add a b⟩
  invHom := ⟨fun t => (Quot.mk _ (σ.toFun t) : Quot (QuotientRel A S)), fun s t =>
    congrArg (Quot.mk _) (σ.map_add s t)⟩
  left_inv x := by
    induction x using Quot.ind with | mk a =>
    apply Quot.sound
    show S.mem (A.add (σ.toFun (φ.toFun a)) (A.neg a))
    rw [hker, φ.map_add, hom_neg, hφσ, ag_add_neg]
  right_inv t := hφσ t

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

abbrev FC := constPresheaf circleNerve IntAbGrp

def cv (c : (CechCochainGrp circleNerve FC 0).Carrier) (i : Fin 3) : Int := c i
def ce (c : (CechCochainGrp circleNerve FC 1).Carrier) (i : Fin 3) : Int := c i

theorem cd0 (c : (CechCochainGrp circleNerve FC 0).Carrier) :
    ce ((cechDelta circleNerve FC 0).toFun c) 0 = cv c 1 - cv c 0 ∧
    ce ((cechDelta circleNerve FC 0).toFun c) 1 = cv c 2 - cv c 0 ∧
    ce ((cechDelta circleNerve FC 0).toFun c) 2 = cv c 2 - cv c 1 := by
  refine ⟨?_, ?_, ?_⟩
  · show 0 + cv c 1 + -cv c 0 = _; omega
  · show 0 + cv c 2 + -cv c 0 = _; omega
  · show 0 + cv c 2 + -cv c 1 = _; omega

theorem ce_ext {c d : (CechCochainGrp circleNerve FC 1).Carrier} (h : ∀ i, ce c i = ce d i) : c = d :=
  funext fun s => h s

theorem cv_ext {c d : (CechCochainGrp circleNerve FC 0).Carrier} (h : ∀ i, cv c i = cv d i) : c = d :=
  funext fun s => h s

theorem fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

theorem circle_c2_ext (c d : (CechCochainGrp circleNerve FC 2).Carrier) : c = d :=
  funext fun s => Empty.elim s

/-- H^1 of the circle nerve -/
def circleH1 : AbIso (CechCohomGrp circleNerve FC 1) IntAbGrp := by
  refine quotIso _ _ IntAbGrp
    ⟨fun x => ce x.val 0 - ce x.val 1 + ce x.val 2, fun x y => by
      show (ce x.val 0 + ce y.val 0) - (ce x.val 1 + ce y.val 1) + (ce x.val 2 + ce y.val 2) =
        (ce x.val 0 - ce x.val 1 + ce x.val 2) + (ce y.val 0 - ce y.val 1 + ce y.val 2)
      omega⟩
    ⟨fun (t : Int) => ⟨fun s => (if (s : Fin 3).val = 0 then t else 0 : Int), circle_c2_ext _ _⟩, fun (s t : Int) => by
      apply Subtype.ext
      apply ce_ext
      intro i
      show (if i.val = 0 then s + t else 0 : Int) = (if i.val = 0 then s else 0) + (if i.val = 0 then t else 0)
      by_cases h : i.val = 0
      · rw [if_pos h, if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_neg h]; rfl⟩
    (fun (t : Int) => by
      show (if (0 : Nat) = 0 then t else 0 : Int) - (if (1 : Nat) = 0 then t else 0) + (if (2 : Nat) = 0 then t else 0) = t
      rw [if_pos rfl, if_neg (by decide), if_neg (by decide)]; omega)
    (fun x => ⟨fun ⟨b, hb⟩ => by
      obtain ⟨h0, h1, h2⟩ := cd0 b
      rw [hb] at h0 h1 h2
      show ce x.val 0 - ce x.val 1 + ce x.val 2 = 0
      omega, fun hx => ?_⟩)
  have hx : ce x.val 0 - ce x.val 1 + ce x.val 2 = 0 := hx
  let b : (CechCochainGrp circleNerve FC 0).Carrier :=
    fun s => (if (s : Fin 3).val = 0 then 0 else if (s : Fin 3).val = 1 then ce x.val 0 else ce x.val 1 : Int)
  refine ⟨b, ?_⟩
  apply ce_ext
  intro i
  obtain ⟨h0, h1, h2⟩ := cd0 b
  revert i
  apply fin3_cases
  · rw [h0]; show (if (1 : Nat) = 0 then 0 else if (1 : Nat) = 1 then ce x.val 0 else ce x.val 1 : Int) -
      (if (0 : Nat) = 0 then 0 else if (0 : Nat) = 1 then ce x.val 0 else ce x.val 1) = _
    rw [if_neg (by decide), if_pos rfl, if_pos rfl]; omega
  · rw [h1]; show (if (2 : Nat) = 0 then 0 else if (2 : Nat) = 1 then ce x.val 0 else ce x.val 1 : Int) -
      (if (0 : Nat) = 0 then 0 else if (0 : Nat) = 1 then ce x.val 0 else ce x.val 1) = _
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]; omega
  · rw [h2]; show (if (2 : Nat) = 0 then 0 else if (2 : Nat) = 1 then ce x.val 0 else ce x.val 1 : Int) -
      (if (1 : Nat) = 0 then 0 else if (1 : Nat) = 1 then ce x.val 0 else ce x.val 1) = _
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]; omega

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

def circleH2 : AbIso (CechCohomGrp circleNerve FC 2) ZeroAbGrp :=
  quotIso _ _ ZeroAbGrp ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
    ⟨fun _ => (SubgroupAbGrp (CechCochainGrp circleNerve FC 2) (cechCocycleSubgroup circleNerve FC 2)).zero,
      fun _ _ => ((SubgroupAbGrp (CechCochainGrp circleNerve FC 2) (cechCocycleSubgroup circleNerve FC 2)).zero_add _).symm⟩
    (fun _ => rfl) (fun x => ⟨fun _ => rfl, fun _ => ⟨(CechCochainGrp circleNerve FC 1).zero, circle_c2_ext _ _⟩⟩)

def circleH0 : AbIso (CechCohomGrp circleNerve FC 0) IntAbGrp := by
  refine quotIso _ _ IntAbGrp ⟨fun x => cv x.val 0, fun _ _ => rfl⟩
    ⟨fun (t : Int) => ⟨fun _ => t, ?_⟩, fun _ _ => rfl⟩ (fun _ => rfl) (fun x => ⟨fun h => ?_, fun h => ?_⟩)
  · apply ce_ext
    intro i
    obtain ⟨h0, h1, h2⟩ := cd0 (fun _ => t)
    revert i
    apply fin3_cases
    · rw [h0]; show t - t = 0; omega
    · rw [h1]; show t - t = 0; omega
    · rw [h2]; show t - t = 0; omega
  · show cv x.val 0 = 0
    have : x.val = (CechCochainGrp circleNerve FC 0).zero := h
    rw [this]; rfl
  · have h' : cv x.val 0 = 0 := h
    have hc : (cechDelta circleNerve FC 0).toFun x.val = (CechCochainGrp circleNerve FC 1).zero := x.property
    obtain ⟨h0, h1, h2⟩ := cd0 x.val
    have e0 : ce ((cechDelta circleNerve FC 0).toFun x.val) 0 = 0 := by rw [hc]; rfl
    have e1 : ce ((cechDelta circleNerve FC 0).toFun x.val) 1 = 0 := by rw [hc]; rfl
    show x.val = (CechCochainGrp circleNerve FC 0).zero
    apply cv_ext
    apply fin3_cases
    · exact h'
    · show cv x.val 1 = 0; omega
    · show cv x.val 2 = 0; omega

/-! sphere -/

abbrev FS := constPresheaf sphereNerve IntAbGrp

def sv (c : (CechCochainGrp sphereNerve FS 0).Carrier) (i : Fin 4) : Int := c i
def se (c : (CechCochainGrp sphereNerve FS 1).Carrier) (i : Fin 6) : Int := c i
def st (c : (CechCochainGrp sphereNerve FS 2).Carrier) (i : Fin 4) : Int := c i

theorem fin4_cases (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

theorem fin6_cases (P : Fin 6 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i, P i := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5

theorem sd0 (c : (CechCochainGrp sphereNerve FS 0).Carrier) :
    se ((cechDelta sphereNerve FS 0).toFun c) 0 = sv c 1 - sv c 0 ∧
    se ((cechDelta sphereNerve FS 0).toFun c) 1 = sv c 2 - sv c 0 ∧
    se ((cechDelta sphereNerve FS 0).toFun c) 2 = sv c 3 - sv c 0 ∧
    se ((cechDelta sphereNerve FS 0).toFun c) 3 = sv c 2 - sv c 1 ∧
    se ((cechDelta sphereNerve FS 0).toFun c) 4 = sv c 3 - sv c 1 ∧
    se ((cechDelta sphereNerve FS 0).toFun c) 5 = sv c 3 - sv c 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 + sv c 1 + -sv c 0 = _; omega
  · show 0 + sv c 2 + -sv c 0 = _; omega
  · show 0 + sv c 3 + -sv c 0 = _; omega
  · show 0 + sv c 2 + -sv c 1 = _; omega
  · show 0 + sv c 3 + -sv c 1 = _; omega
  · show 0 + sv c 3 + -sv c 2 = _; omega

theorem sd1 (c : (CechCochainGrp sphereNerve FS 1).Carrier) :
    st ((cechDelta sphereNerve FS 1).toFun c) 0 = se c 3 - se c 1 + se c 0 ∧
    st ((cechDelta sphereNerve FS 1).toFun c) 1 = se c 4 - se c 2 + se c 0 ∧
    st ((cechDelta sphereNerve FS 1).toFun c) 2 = se c 5 - se c 2 + se c 1 ∧
    st ((cechDelta sphereNerve FS 1).toFun c) 3 = se c 5 - se c 4 + se c 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 + se c 3 + -se c 1 + se c 0 = _; omega
  · show 0 + se c 4 + -se c 2 + se c 0 = _; omega
  · show 0 + se c 5 + -se c 2 + se c 1 = _; omega
  · show 0 + se c 5 + -se c 4 + se c 3 = _; omega

theorem sv_ext {c d : (CechCochainGrp sphereNerve FS 0).Carrier} (h : ∀ i, sv c i = sv d i) : c = d :=
  funext fun s => h s
theorem se_ext {c d : (CechCochainGrp sphereNerve FS 1).Carrier} (h : ∀ i, se c i = se d i) : c = d :=
  funext fun s => h s
theorem st_ext {c d : (CechCochainGrp sphereNerve FS 2).Carrier} (h : ∀ i, st c i = st d i) : c = d :=
  funext fun s => h s
theorem sphere_c3_ext (c d : (CechCochainGrp sphereNerve FS 3).Carrier) : c = d :=
  funext fun s => Empty.elim s

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

def sphereH0 : AbIso (CechCohomGrp sphereNerve FS 0) IntAbGrp := by
  refine quotIso _ _ IntAbGrp ⟨fun x => sv x.val 0, fun _ _ => rfl⟩
    ⟨fun (t : Int) => ⟨fun _ => t, ?_⟩, fun _ _ => rfl⟩ (fun _ => rfl) (fun x => ⟨fun h => ?_, fun h => ?_⟩)
  · apply se_ext
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := sd0 (fun _ => t)
    apply fin6_cases
    · rw [h0]; show t - t = 0; omega
    · rw [h1]; show t - t = 0; omega
    · rw [h2]; show t - t = 0; omega
    · rw [h3]; show t - t = 0; omega
    · rw [h4]; show t - t = 0; omega
    · rw [h5]; show t - t = 0; omega
  · show sv x.val 0 = 0
    have : x.val = (CechCochainGrp sphereNerve FS 0).zero := h
    rw [this]; rfl
  · have h' : sv x.val 0 = 0 := h
    have hc : (cechDelta sphereNerve FS 0).toFun x.val = (CechCochainGrp sphereNerve FS 1).zero := x.property
    obtain ⟨h0, h1, h2, _, _, _⟩ := sd0 x.val
    have e0 : se ((cechDelta sphereNerve FS 0).toFun x.val) 0 = 0 := by rw [hc]; rfl
    have e1 : se ((cechDelta sphereNerve FS 0).toFun x.val) 1 = 0 := by rw [hc]; rfl
    have e2 : se ((cechDelta sphereNerve FS 0).toFun x.val) 2 = 0 := by rw [hc]; rfl
    show x.val = (CechCochainGrp sphereNerve FS 0).zero
    apply sv_ext
    apply fin4_cases
    · exact h'
    · show sv x.val 1 = 0; omega
    · show sv x.val 2 = 0; omega
    · show sv x.val 3 = 0; omega

def sphereH1 : AbIso (CechCohomGrp sphereNerve FS 1) ZeroAbGrp := by
  refine quotIso _ _ ZeroAbGrp ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
    ⟨fun _ => (SubgroupAbGrp (CechCochainGrp sphereNerve FS 1) (cechCocycleSubgroup sphereNerve FS 1)).zero,
      fun _ _ => ((SubgroupAbGrp (CechCochainGrp sphereNerve FS 1) (cechCocycleSubgroup sphereNerve FS 1)).zero_add _).symm⟩
    (fun _ => rfl) (fun x => ⟨fun _ => rfl, fun _ => ?_⟩)
  have hc : (cechDelta sphereNerve FS 1).toFun x.val = (CechCochainGrp sphereNerve FS 2).zero := x.property
  obtain ⟨t0, t1, t2, _⟩ := sd1 x.val
  have e0 : st ((cechDelta sphereNerve FS 1).toFun x.val) 0 = 0 := by rw [hc]; rfl
  have e1 : st ((cechDelta sphereNerve FS 1).toFun x.val) 1 = 0 := by rw [hc]; rfl
  have e2 : st ((cechDelta sphereNerve FS 1).toFun x.val) 2 = 0 := by rw [hc]; rfl
  let b : (CechCochainGrp sphereNerve FS 0).Carrier :=
    fun s => ([0, se x.val 0, se x.val 1, se x.val 2].getD (s : Fin 4).val 0 : Int)
  refine ⟨b, ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := sd0 b
  apply se_ext
  apply fin6_cases
  · rw [h0]; show se x.val 0 - 0 = se x.val 0; omega
  · rw [h1]; show se x.val 1 - 0 = se x.val 1; omega
  · rw [h2]; show se x.val 2 - 0 = se x.val 2; omega
  · rw [h3]; show se x.val 1 - se x.val 0 = se x.val 3; omega
  · rw [h4]; show se x.val 2 - se x.val 0 = se x.val 4; omega
  · rw [h5]; show se x.val 2 - se x.val 1 = se x.val 5; omega

def sphereH2 : AbIso (CechCohomGrp sphereNerve FS 2) IntAbGrp := by
  refine quotIso _ _ IntAbGrp
    ⟨fun x => st x.val 0 - st x.val 1 + st x.val 2 - st x.val 3, fun x y => by
      show (st x.val 0 + st y.val 0) - (st x.val 1 + st y.val 1) + (st x.val 2 + st y.val 2) - (st x.val 3 + st y.val 3) =
        (st x.val 0 - st x.val 1 + st x.val 2 - st x.val 3) + (st y.val 0 - st y.val 1 + st y.val 2 - st y.val 3)
      omega⟩
    ⟨fun (t : Int) => ⟨fun s => ([t, 0, 0, 0].getD (s : Fin 4).val 0 : Int), sphere_c3_ext _ _⟩, fun (s t : Int) => by
      apply Subtype.ext
      apply st_ext
      apply fin4_cases
      · show s + t = s + t; rfl
      · show (0 : Int) = 0 + 0; rfl
      · show (0 : Int) = 0 + 0; rfl
      · show (0 : Int) = 0 + 0; rfl⟩
    (fun (t : Int) => by show t - 0 + 0 - 0 = t; omega)
    (fun x => ⟨fun ⟨b, hb⟩ => by
      obtain ⟨h0, h1, h2, h3⟩ := sd1 b
      rw [hb] at h0 h1 h2 h3
      show st x.val 0 - st x.val 1 + st x.val 2 - st x.val 3 = 0
      omega, fun hx => ?_⟩)
  have hx : st x.val 0 - st x.val 1 + st x.val 2 - st x.val 3 = 0 := hx
  let b : (CechCochainGrp sphereNerve FS 1).Carrier :=
    fun s => ([st x.val 1, st x.val 2, 0, st x.val 3, 0, 0].getD (s : Fin 6).val 0 : Int)
  refine ⟨b, ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := sd1 b
  apply st_ext
  apply fin4_cases
  · rw [h0]; show st x.val 3 - st x.val 2 + st x.val 1 = st x.val 0; omega
  · rw [h1]; show (0 : Int) - 0 + st x.val 1 = st x.val 1; omega
  · rw [h2]; show (0 : Int) - 0 + st x.val 2 = st x.val 2; omega
  · rw [h3]; show (0 : Int) - 0 + st x.val 3 = st x.val 3; omega

theorem part3 :
    (Nonempty (AbIso (CechCohomGrp circleNerve (constPresheaf circleNerve IntAbGrp) 1) IntAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp circleNerve (constPresheaf circleNerve IntAbGrp) 0) IntAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp circleNerve (constPresheaf circleNerve IntAbGrp) 2) ZeroAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) 2) IntAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) 1) ZeroAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) 0) IntAbGrp)) :=
  ⟨⟨circleH1⟩, ⟨circleH0⟩, ⟨circleH2⟩, ⟨sphereH2⟩, ⟨sphereH1⟩, ⟨sphereH0⟩⟩

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

section NS
variable (A : AbGrp)

def ns : Nat → (Nat → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | n + 1, g => A.add (ns n g) (g n)

theorem ns_congr (n : Nat) (f g : Nat → A.Carrier) (h : ∀ k, k < n → f k = g k) : ns A n f = ns A n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show A.add (ns A n f) (f n) = A.add (ns A n g) (g n)
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem ag_swap4 (a b c d : A.Carrier) : A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

theorem ns_add (n : Nat) (f g : Nat → A.Carrier) :
    ns A n (fun k => A.add (f k) (g k)) = A.add (ns A n f) (ns A n g) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ n ih =>
    show A.add (ns A n _) (A.add (f n) (g n)) = A.add (A.add (ns A n f) (f n)) (A.add (ns A n g) (g n))
    rw [ih, ag_swap4]

theorem ns_zero (n : Nat) (f : Nat → A.Carrier) (h : ∀ k, k < n → f k = A.zero) : ns A n f = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show A.add (ns A n f) (f n) = A.zero
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n), A.zero_add]

theorem finSum_ns (n : Nat) (f : Fin n → A.Carrier) :
    finSum A n f = ns A n (fun k => if h : k < n then f ⟨k, h⟩ else A.zero) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show A.add (finSum A n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩) =
      A.add (ns A n _) (if h : n < n + 1 then f ⟨n, h⟩ else A.zero)
    rw [ih, dif_pos (Nat.lt_succ_self n)]
    congr 1
    apply ns_congr
    intro k hk
    rw [dif_pos hk, dif_pos (Nat.lt_succ_of_lt hk)]

/-- antisymmetric double sums vanish -/
theorem ns_double (T : Nat → Nat → A.Carrier) :
    ∀ m, (∀ i j, i ≤ j → j < m → T (j + 1) i = A.neg (T i j)) →
      ns A (m + 1) (fun o => ns A m (fun n => T o n)) = A.zero := by
  intro m
  induction m with
  | zero => intro _; show A.add A.zero A.zero = A.zero; exact A.zero_add _
  | succ m ih =>
    intro h
    have e1 : ns A (m + 1 + 1) (fun o => ns A (m + 1) (fun n => T o n)) =
        A.add (ns A (m + 1) (fun o => A.add (ns A m (fun n => T o n)) (T o m))) (ns A (m + 1) (fun n => T (m + 1) n)) := rfl
    rw [e1, ns_add, ih (fun i j hij hj => h i j hij (Nat.lt_succ_of_lt hj)), A.zero_add, ← ns_add]
    apply ns_zero
    intro k hk
    rw [h k m (by omega) (Nat.lt_succ_self m), ag_add_neg]

def negHom : AbHom A A := ⟨A.neg, fun a b => by
  apply ag_cancel_left A (a := A.add a b)
  rw [ag_add_neg, ag_swap4, ag_add_neg, ag_add_neg, A.zero_add]⟩

theorem neg_neg' (a : A.Carrier) : A.neg (A.neg a) = a := by
  apply ag_cancel_left A (a := A.neg a)
  rw [ag_add_neg, A.add_left_neg]

theorem sign_succ (k : Nat) (x : A.Carrier) : signAct A (k + 1) x = A.neg (signAct A k x) := by
  unfold signAct
  by_cases h : k % 2 = 0
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h, neg_neg']

theorem sign_add (a b : Nat) (x : A.Carrier) : signAct A (a + b) x = signAct A a (signAct A b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; show _ = (if 0 % 2 = 0 then _ else _); rfl
  | succ a ih => rw [Nat.succ_add, sign_succ, ih, sign_succ]

def signHom (k : Nat) : AbHom A A := ⟨signAct A k, fun a b => by
  unfold signAct
  by_cases h : k % 2 = 0
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]; exact (negHom A).map_add a b⟩

end NS

theorem sign_hom {A B : AbGrp} (f : AbHom A B) (k : Nat) (x : A.Carrier) :
    f.toFun (signAct A k x) = signAct B k (f.toFun x) := by
  unfold signAct
  by_cases h : k % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, hom_neg]

theorem hom_finSum {A B : AbGrp} (f : AbHom A B) (n : Nat) (g : Fin n → A.Carrier) :
    f.toFun (finSum A n g) = finSum B n (fun i => f.toFun (g i)) := by
  induction n with
  | zero => exact hom_zero f
  | succ n ih =>
    show f.toFun (A.add (finSum A n _) _) = B.add (finSum B n _) _
    rw [f.map_add, ih]

theorem cast_dep {N : CoverNerve} {F : CechPresheaf N} {p : Nat} (c : (s : N.Simplex p) → (F.sec s).Carrier)
    {a b : N.Simplex p} (h : a = b) : (h ▸ c a : (F.sec b).Carrier) = c b := by
  cases h; rfl

theorem part1 (N : CoverNerve) (F : CechPresheaf N) (p : Nat) (c : (CechCochainGrp N F p).Carrier) :
    (cechDelta N F (p + 1)).toFun ((cechDelta N F p).toFun c) = (CechCochainGrp N F (p + 2)).zero := by
  funext s
  let A := F.sec s
  show finSum A (p + 3) (fun o => signAct A o.val ((F.res o s).toFun
    (finSum (F.sec (N.face o s)) (p + 2) (fun n => signAct (F.sec (N.face o s)) n.val
      ((F.res n (N.face o s)).toFun (c (N.face n (N.face o s)))))))) = A.zero
  have step : ∀ o : Fin (p + 3), signAct A o.val ((F.res o s).toFun
      (finSum (F.sec (N.face o s)) (p + 2) (fun n => signAct (F.sec (N.face o s)) n.val
        ((F.res n (N.face o s)).toFun (c (N.face n (N.face o s))))))) =
      finSum A (p + 2) (fun n => signAct A (o.val + n.val)
        ((F.res o s).toFun ((F.res n (N.face o s)).toFun (c (N.face n (N.face o s)))))) := by
    intro o
    rw [hom_finSum, show signAct A o.val = (signHom A o.val).toFun from rfl, hom_finSum]
    congr 1
    funext n
    show signAct A o.val ((F.res o s).toFun (signAct _ n.val _)) = _
    rw [sign_hom, sign_add]
  rw [show (fun o : Fin (p + 3) => signAct A o.val ((F.res o s).toFun
      (finSum (F.sec (N.face o s)) (p + 2) (fun n => signAct (F.sec (N.face o s)) n.val
        ((F.res n (N.face o s)).toFun (c (N.face n (N.face o s)))))))) =
      (fun o : Fin (p + 3) => finSum A (p + 2) (fun n => signAct A (o.val + n.val)
        ((F.res o s).toFun ((F.res n (N.face o s)).toFun (c (N.face n (N.face o s))))))) from funext step]
  let T : Nat → Nat → A.Carrier := fun o n =>
    if ho : o < p + 3 then (if hn : n < p + 2 then signAct A (o + n)
      ((F.res ⟨o, ho⟩ s).toFun ((F.res ⟨n, hn⟩ (N.face ⟨o, ho⟩ s)).toFun
        (c (N.face ⟨n, hn⟩ (N.face ⟨o, ho⟩ s))))) else A.zero) else A.zero
  have hconv : finSum A (p + 3) (fun o => finSum A (p + 2) (fun n => signAct A (o.val + n.val)
        ((F.res o s).toFun ((F.res n (N.face o s)).toFun (c (N.face n (N.face o s))))))) =
      ns A (p + 2 + 1) (fun o => ns A (p + 2) (fun n => T o n)) := by
    rw [finSum_ns]
    apply ns_congr
    intro o ho
    rw [dif_pos ho, finSum_ns]
    apply ns_congr
    intro n hn
    show _ = (if ho : o < p + 3 then (if hn : n < p + 2 then _ else _) else _)
    rw [dif_pos hn, dif_pos ho, dif_pos hn]
  rw [hconv]
  apply ns_double A T (p + 2)
  intro i j hij hj
  have hi : i < p + 2 := by omega
  show (if ho : j + 1 < p + 3 then (if hn : i < p + 2 then _ else _) else _) =
    A.neg (if ho : i < p + 3 then (if hn : j < p + 2 then _ else _) else _)
  rw [dif_pos (by omega : j + 1 < p + 3), dif_pos hi, dif_pos (by omega : i < p + 3), dif_pos hj]
  have hrc := F.res_comp ⟨i, hi⟩ ⟨j, hj⟩ hij s (c (N.face ⟨i, hi⟩ (N.face ⟨j + 1, Nat.succ_lt_succ hj⟩ s)))
  have hcast := cast_dep c (N.face_face ⟨i, hi⟩ ⟨j, hj⟩ s hij)
  rw [hcast] at hrc
  show signAct A (j + 1 + i) _ = A.neg (signAct A (i + j) _)
  rw [show j + 1 + i = (i + j) + 1 by omega, sign_succ]
  congr 2

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

def zeroHom (A B : AbGrp) : AbHom A B := ⟨fun _ => B.zero, fun _ _ => (B.zero_add B.zero).symm⟩

def ifHom (P : Prop) [inst : Decidable P] {A B A' B' : AbGrp} (f : AbHom A B) (g : AbHom A' B') :
    AbHom (@ite _ P inst A A') (@ite _ P inst B B') :=
  match inst with
  | isTrue _ => f
  | isFalse _ => g

def rowTerm (N : CoverNerve) (F : CechPresheaf N) (n p q : Nat) : AbGrp :=
  if q = n then CechCochainGrp N F p else ZeroAbGrp

def rowX (N : CoverNerve) (F : CechPresheaf N) (n : Nat) : CosimpChainComplex where
  term p q := if q = n then CechCochainGrp N F p else ZeroAbGrp
  dInt p q := zeroHom _ _
  dCosimp p q := ifHom (q = n) (cechDelta N F p) (zeroHom ZeroAbGrp ZeroAbGrp)
  dInt_sq _ _ _ := rfl
  dCosimp_sq p q x := by
    show (ifHom (q = n) (cechDelta N F (p + 1)) (zeroHom ZeroAbGrp ZeroAbGrp)).toFun
      ((ifHom (q = n) (cechDelta N F p) (zeroHom ZeroAbGrp ZeroAbGrp)).toFun x) =
      (@ite _ (q = n) (instDecidableEqNat q n) (CechCochainGrp N F (p + 2)) ZeroAbGrp).zero
    revert x
    generalize instDecidableEqNat q n = inst
    cases inst with
    | isTrue h => intro x; exact part1 N F p x
    | isFalse h => intro x; rfl
  d_comm p q x := by
    show (ifHom (q = n) (cechDelta N F p) (zeroHom ZeroAbGrp ZeroAbGrp)).toFun
      (@ite _ (q = n) (instDecidableEqNat q n) (CechCochainGrp N F p) ZeroAbGrp).zero =
      (@ite _ (q = n) (instDecidableEqNat q n) (CechCochainGrp N F (p + 1)) ZeroAbGrp).zero
    exact hom_zero _

theorem rowX_term (N : CoverNerve) (F : CechPresheaf N) (n p q : Nat) :
    (rowX N F n).term p q = if q = n then CechCochainGrp N F p else ZeroAbGrp := rfl

theorem rowX_2a (N : CoverNerve) (F : CechPresheaf N)
    (hterm : ∀ n p q, (rowX N F n).term p q = if q = n then CechCochainGrp N F p else ZeroAbGrp)
    (n p : Nat) (c : (CechCochainGrp N F p).Carrier) :
    ((rowX N F n).dCosimp p n).toFun (((hterm n p n).trans (if_pos rfl)).symm ▸ c) =
      (((hterm n (p + 1) n).trans (if_pos rfl)).symm ▸ (cechDelta N F p).toFun c) := by
  generalize ((hterm n p n).trans (if_pos rfl)).symm = e1
  generalize ((hterm n (p + 1) n).trans (if_pos rfl)).symm = e2
  revert e1 e2
  show ∀ (e1 : CechCochainGrp N F p = @ite _ (n = n) (instDecidableEqNat n n) (CechCochainGrp N F p) ZeroAbGrp)
    (e2 : CechCochainGrp N F (p + 1) = @ite _ (n = n) (instDecidableEqNat n n) (CechCochainGrp N F (p + 1)) ZeroAbGrp),
    (ifHom (n = n) (cechDelta N F p) (zeroHom ZeroAbGrp ZeroAbGrp)).toFun (e1 ▸ c) = (e2 ▸ (cechDelta N F p).toFun c)
  generalize instDecidableEqNat n n = inst
  cases inst with
  | isTrue h => intro e1 e2; rfl
  | isFalse h => exact absurd rfl h

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

theorem castT_zero (G : Nat → AbGrp) {a b : Nat} (h : a = b) : (h ▸ (G a).zero : (G b).Carrier) = (G b).zero := by
  subst h; rfl

theorem castT_add (G : Nat → AbGrp) {a b : Nat} (h : a = b) (u v : (G a).Carrier) :
    (h ▸ (G a).add u v : (G b).Carrier) = (G b).add (h ▸ u) (h ▸ v) := by
  subst h; rfl

theorem castT_sign (G : Nat → AbGrp) {a b : Nat} (h : a = b) (k : Nat) (u : (G a).Carrier) :
    (h ▸ signAct (G a) k u : (G b).Carrier) = signAct (G b) k (h ▸ u) := by
  subst h; rfl

theorem sign_zero (A : AbGrp) (k : Nat) : signAct A k A.zero = A.zero := by
  unfold signAct
  by_cases h : k % 2 = 0
  · rw [if_pos h]
  · rw [if_neg h]; exact (hom_zero (negHom A))

theorem castU_zero {U V : AbGrp} (hq : U = V) : (hq ▸ U.zero : V.Carrier) = V.zero := by cases hq; rfl
theorem castU_add {U V : AbGrp} (hq : U = V) (a b : U.Carrier) :
    (hq ▸ U.add a b : V.Carrier) = V.add (hq ▸ a) (hq ▸ b) := by cases hq; rfl
theorem castU_sign {U V : AbGrp} (hq : U = V) (k : Nat) (a : U.Carrier) :
    (hq ▸ signAct U k a : V.Carrier) = signAct V k (hq ▸ a) := by cases hq; rfl
theorem castU_dC (X : CosimpChainComplex) (p : Nat) {a b : Nat} (h : a = b) (w : (X.term p a).Carrier) :
    (congrArg (X.term (p + 1)) h ▸ (X.dCosimp p a).toFun w : (X.term (p + 1) b).Carrier) =
      (X.dCosimp p b).toFun (congrArg (X.term p) h ▸ w) := by
  subst h; rfl

section Tot
variable (N : CoverNerve) (F : CechPresheaf N) (n : Nat)

theorem tdf0 (x : (totalDegGrp (rowX N F n) 1).Carrier) :
    totalDiffFun (rowX N F n) 0 x 0 = ((rowX N F n).term 0 0).zero := rfl

theorem tdf_succ (k m : Nat) (x : (totalDegGrp (rowX N F n) (k + 1)).Carrier) :
    totalDiffFun (rowX N F n) k x (m + 1) = ((rowX N F n).term (m + 1) (k + (m + 1))).add
      ((rowX N F n).term (m + 1) (k + (m + 1))).zero
      (signAct ((rowX N F n).term (m + 1) (k + (m + 1))) (k + 1 + m)
        (((rowX N F n).dCosimp m (k + (m + 1))).toFun ((Nat.add_right_comm k 1 m) ▸ x m))) := rfl

theorem tot_zero_mem (x : (totalDegGrp (rowX N F n) 1).Carrier) :
    (totalZeroSubgroup (rowX N F n)).mem (totalDiffFun (rowX N F n) 0 x) := by
  intro m
  let X := rowX N F n
  show (X.term (m + 1) m).add (X.term (m + 1) m).zero
    (signAct (X.term (m + 1) m) m ((X.dCosimp m m).toFun
      (congrArg (X.term m) (Nat.zero_add m) ▸ totalDiffFun X 0 x m))) = (X.term (m + 1) m).zero
  cases m with
  | zero =>
    show (X.term 1 0).add (X.term 1 0).zero (signAct (X.term 1 0) 0 ((X.dCosimp 0 0).toFun (X.term 0 0).zero)) = _
    rw [hom_zero, sign_zero, (X.term 1 0).zero_add]
  | succ m =>
    rw [tdf_succ, castU_add, castU_zero, castU_sign, castU_dC X m (Nat.zero_add (m + 1)), (X.dCosimp (m + 1) (m + 1)).map_add,
      hom_zero, sign_hom, X.dCosimp_sq, sign_zero,
      (X.term (m + 1 + 1) (m + 1)).zero_add (X.term (m + 1 + 1) (m + 1)).zero, sign_zero,
      (X.term (m + 1 + 1) (m + 1)).zero_add]

end Tot

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

theorem castT_dC (X : CosimpChainComplex) (p : Nat) {a b : Nat} (h : a = b) (w : (X.term p a).Carrier) :
    (h ▸ (X.dCosimp p a).toFun w : (X.term (p + 1) b).Carrier) = (X.dCosimp p b).toFun (h ▸ w) := by
  subst h; rfl

theorem add_core (A B : AbGrp) (f : AbHom B A) (s : Nat) (u v : B.Carrier) :
    A.add A.zero (signAct A s (f.toFun (B.add u v))) =
      A.add (A.add A.zero (signAct A s (f.toFun u))) (A.add A.zero (signAct A s (f.toFun v))) := by
  rw [f.map_add, show signAct A s = (signHom A s).toFun from rfl, (signHom A s).map_add, A.zero_add, A.zero_add,
    A.zero_add]

theorem sq_core (X : CosimpChainComplex) (m : Nat) {a b : Nat} (h : a = b) (s s' : Nat) (w : (X.term m a).Carrier) :
    (X.term (m + 2) b).add (X.term (m + 2) b).zero (signAct (X.term (m + 2) b) s ((X.dCosimp (m + 1) b).toFun
      (h ▸ (X.term (m + 1) a).add (X.term (m + 1) a).zero (signAct (X.term (m + 1) a) s' ((X.dCosimp m a).toFun w))
        : (X.term (m + 1) b).Carrier))) = (X.term (m + 2) b).zero := by
  subst h
  show (X.term (m + 2) a).add (X.term (m + 2) a).zero (signAct _ s ((X.dCosimp (m + 1) a).toFun
      ((X.term (m + 1) a).add (X.term (m + 1) a).zero (signAct _ s' ((X.dCosimp m a).toFun w))))) = _
  rw [(X.term (m + 1) a).zero_add, sign_hom, X.dCosimp_sq, sign_zero, sign_zero, (X.term (m + 2) a).zero_add]

theorem zero_core (X : CosimpChainComplex) {a b : Nat} (h : a = b) (s : Nat) :
    (X.term 1 b).add (X.term 1 b).zero (signAct (X.term 1 b) s ((X.dCosimp 0 b).toFun
      (h ▸ (X.term 0 a).zero : (X.term 0 b).Carrier))) = (X.term 1 b).zero := by
  subst h
  show (X.term 1 a).add (X.term 1 a).zero (signAct _ s ((X.dCosimp 0 a).toFun (X.term 0 a).zero)) = _
  rw [hom_zero, sign_zero, (X.term 1 a).zero_add]

section Tot2
variable (N : CoverNerve) (F : CechPresheaf N) (n : Nat)

theorem tdf_add (k : Nat) (x y : (totalDegGrp (rowX N F n) (k + 1)).Carrier) (p : Nat) :
    totalDiffFun (rowX N F n) k ((totalDegGrp (rowX N F n) (k + 1)).add x y) p =
      ((rowX N F n).term p (k + p)).add (totalDiffFun (rowX N F n) k x p) (totalDiffFun (rowX N F n) k y p) := by
  let X := rowX N F n
  cases p with
  | zero => exact ((X.term 0 (k + 0)).zero_add _).symm
  | succ m =>
    rw [tdf_succ, tdf_succ, tdf_succ]
    show _ = (X.term (m + 1) (k + (m + 1))).add _ _
    have e : ((Nat.add_right_comm k 1 m) ▸ ((totalDegGrp X (k + 1)).add x y) m : (X.term m (k + m + 1)).Carrier) =
        (X.term m (k + m + 1)).add ((Nat.add_right_comm k 1 m) ▸ x m) ((Nat.add_right_comm k 1 m) ▸ y m) :=
      castT_add (fun q => X.term m q) (Nat.add_right_comm k 1 m) (x m) (y m)
    rw [e]
    exact add_core _ _ _ _ _ _

theorem tdf_sq (k : Nat) (x : (totalDegGrp (rowX N F n) (k + 1 + 1)).Carrier) (p : Nat) :
    totalDiffFun (rowX N F n) k (totalDiffFun (rowX N F n) (k + 1) x) p = ((rowX N F n).term p (k + p)).zero := by
  let X := rowX N F n
  cases p with
  | zero => rfl
  | succ m =>
    refine (tdf_succ N F n k m _).trans ?_
    cases m with
    | zero =>
      exact zero_core X (Nat.add_right_comm k 1 0) _
    | succ m =>
      exact sq_core X m (Nat.add_right_comm k 1 (m + 1)) _ _ _

end Tot2

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

def rowTot (N : CoverNerve) (F : CechPresheaf N) (n : Nat) : ChainComplex where
  deg k := totalConnDegGrp (rowX N F n) k
  d k := match k with
    | 0 => ⟨fun x => ⟨totalDiffFun (rowX N F n) 0 x, tot_zero_mem N F n x⟩, fun x y =>
        Subtype.ext (funext fun p => tdf_add N F n 0 x y p)⟩
    | m + 1 => ⟨fun x => totalDiffFun (rowX N F n) (m + 1) x, fun x y => funext fun p => tdf_add N F n (m + 1) x y p⟩
  d_sq k x := by
    cases k with
    | zero => exact Subtype.ext (funext fun p => tdf_sq N F n 0 x p)
    | succ m => exact funext fun p => tdf_sq N F n (m + 1) x p

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

def isoTrans {A B C : AbGrp} (e : AbIso A B) (f : AbIso B C) : AbIso A C where
  toHom := ⟨fun x => f.toHom.toFun (e.toHom.toFun x), fun x y => by rw [e.toHom.map_add, f.toHom.map_add]⟩
  invHom := ⟨fun z => e.invHom.toFun (f.invHom.toFun z), fun x y => by rw [f.invHom.map_add, e.invHom.map_add]⟩
  left_inv x := by show e.invHom.toFun (f.invHom.toFun (f.toHom.toFun _)) = x; rw [f.left_inv, e.left_inv]
  right_inv z := by show f.toHom.toFun (e.toHom.toFun (e.invHom.toFun _)) = z; rw [e.right_inv, f.right_inv]

def isoSymm {A B : AbGrp} (e : AbIso A B) : AbIso B A := ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

/-- quotient-to-quotient isomorphism -/
def qqIso (A A' : AbGrp) (S : SubgroupPred A) (S' : SubgroupPred A') (f : AbHom A A') (g : AbHom A' A)
    (hfg : ∀ y, f.toFun (g.toFun y) = y) (hgf : ∀ x, g.toFun (f.toFun x) = x)
    (hS : ∀ x, S.mem x → S'.mem (f.toFun x)) (hS' : ∀ y, S'.mem y → S.mem (g.toFun y)) :
    AbIso (QuotientAbGrp A S) (QuotientAbGrp A' S') where
  toHom := ⟨fun (q : Quot (QuotientRel A S)) => (Quot.lift (fun x => (Quot.mk _ (f.toFun x) : Quot (QuotientRel A' S')))
      (fun x y (h : S.mem (A.add x (A.neg y))) => Quot.sound (by
        show S'.mem (A'.add (f.toFun x) (A'.neg (f.toFun y)))
        rw [← hom_neg, ← f.map_add]; exact hS _ h)) q : Quot (QuotientRel A' S')), fun x y => by
    induction x using Quot.ind with | mk a =>
    induction y using Quot.ind with | mk b =>
    exact congrArg (Quot.mk _) (f.map_add a b)⟩
  invHom := ⟨fun (q : Quot (QuotientRel A' S')) => (Quot.lift (fun y => (Quot.mk _ (g.toFun y) : Quot (QuotientRel A S)))
      (fun x y (h : S'.mem (A'.add x (A'.neg y))) => Quot.sound (by
        show S.mem (A.add (g.toFun x) (A.neg (g.toFun y)))
        rw [← hom_neg, ← g.map_add]; exact hS' _ h)) q : Quot (QuotientRel A S)), fun x y => by
    induction x using Quot.ind with | mk a =>
    induction y using Quot.ind with | mk b =>
    exact congrArg (Quot.mk _) (g.map_add a b)⟩
  left_inv x := by
    induction x using Quot.ind with | mk a =>
    exact congrArg (Quot.mk _) (hgf a)
  right_inv y := by
    induction y using Quot.ind with | mk b =>
    exact congrArg (Quot.mk _) (hfg b)

def loopIso (C : ChainComplex) (i : Nat) : AbIso (HomologyGrp (loopComplex C) i) (HomologyGrp C (i + 1)) := by
  cases i with
  | zero =>
    refine qqIso _ _ _ _ ⟨fun z => z.val, fun _ _ => rfl⟩ ⟨fun y => ⟨y, trivial⟩, fun _ _ => rfl⟩
      (fun _ => rfl) (fun _ => rfl) (fun x ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩) (fun y ⟨w, hw⟩ => ⟨w, ?_⟩)
    exact Subtype.ext hw
  | succ m =>
    cases m with
    | zero =>
      refine qqIso _ _ _ _ ⟨fun z => ⟨z.val, congrArg Subtype.val z.property⟩, fun _ _ => rfl⟩
        ⟨fun y => ⟨y.val, Subtype.ext y.property⟩, fun _ _ => rfl⟩
        (fun _ => rfl) (fun _ => rfl) (fun x ⟨w, hw⟩ => ⟨w, hw⟩) (fun y ⟨w, hw⟩ => ⟨w, hw⟩)
    | succ m =>
      exact qqIso _ _ _ _ ⟨fun z => ⟨z.val, z.property⟩, fun _ _ => rfl⟩
        ⟨fun y => ⟨y.val, y.property⟩, fun _ _ => rfl⟩
        (fun _ => rfl) (fun _ => rfl) (fun x ⟨w, hw⟩ => ⟨w, hw⟩) (fun y ⟨w, hw⟩ => ⟨w, hw⟩)

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

theorem ite_sub {P : Prop} [inst : Decidable P] (hP : ¬ P) (A : AbGrp) (u v : (@ite _ P inst A ZeroAbGrp).Carrier) :
    u = v := by
  revert u v
  cases inst with
  | isTrue h => exact absurd h hP
  | isFalse h => intro u v; rfl

theorem term_sub (N : CoverNerve) (F : CechPresheaf N) (n p q : Nat) (hq : q ≠ n)
    (u v : ((rowX N F n).term p q).Carrier) : u = v :=
  ite_sub hq _ u v

def subZeroHom (A : AbGrp) (S : SubgroupPred A) (T : AbGrp) : AbHom T (SubgroupAbGrp A S) :=
  ⟨fun _ => (SubgroupAbGrp A S).zero, fun _ _ => ((SubgroupAbGrp A S).zero_add _).symm⟩

def totHigh (N : CoverNerve) (F : CechPresheaf N) (n i : Nat) (hi : n < i) :
    AbIso (HomologyGrp (rowTot N F n) i) ZeroAbGrp := by
  refine quotIso _ _ ZeroAbGrp ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩ (subZeroHom _ _ _) (fun _ => rfl)
    (fun x => ⟨fun _ => rfl, fun _ => ⟨((rowTot N F n).deg (i + 1)).zero, ?_⟩⟩)
  cases i with
  | zero => omega
  | succ m =>
    show (totalDiffFun (rowX N F n) (m + 1) ((totalDegGrp (rowX N F n) (m + 1 + 1)).zero) : (totalDegGrp (rowX N F n) (m + 1)).Carrier) = x.val
    funext p
    exact term_sub N F n p (m + 1 + p) (by omega) _ _

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

def toCf {P : Prop} [inst : Decidable P] (hP : P) (A : AbGrp) (u : (@ite _ P inst A ZeroAbGrp).Carrier) : A.Carrier :=
  match inst, u with
  | isTrue _, u => u
  | isFalse h, _ => absurd hP h

def ofCf {P : Prop} [inst : Decidable P] (hP : P) (A : AbGrp) (a : A.Carrier) : (@ite _ P inst A ZeroAbGrp).Carrier :=
  match inst with
  | isTrue _ => a
  | isFalse h => absurd hP h

theorem toCf_ofCf {P : Prop} [inst : Decidable P] (hP : P) (A : AbGrp) (a : A.Carrier) :
    toCf hP A (ofCf hP A a) = a := by
  cases inst with
  | isTrue h => rfl
  | isFalse h => exact absurd hP h

theorem ofCf_toCf {P : Prop} [inst : Decidable P] (hP : P) (A : AbGrp) (u : (@ite _ P inst A ZeroAbGrp).Carrier) :
    ofCf hP A (toCf hP A u) = u := by
  revert u
  cases inst with
  | isTrue h => intro u; rfl
  | isFalse h => exact absurd hP h

theorem toCf_inj {P : Prop} [inst : Decidable P] (hP : P) (A : AbGrp) {u v : (@ite _ P inst A ZeroAbGrp).Carrier}
    (h : toCf hP A u = toCf hP A v) : u = v := by
  rw [← ofCf_toCf hP A u, h, ofCf_toCf]

theorem toCf_add {P : Prop} [inst : Decidable P] (hP : P) (A : AbGrp) (u v : (@ite _ P inst A ZeroAbGrp).Carrier) :
    toCf hP A ((@ite _ P inst A ZeroAbGrp).add u v) = A.add (toCf hP A u) (toCf hP A v) := by
  revert u v
  cases inst with
  | isTrue h => intro u v; rfl
  | isFalse h => exact absurd hP h

theorem toCf_zero {P : Prop} [inst : Decidable P] (hP : P) (A : AbGrp) :
    toCf hP A (@ite _ P inst A ZeroAbGrp).zero = A.zero := by
  cases inst with
  | isTrue h => rfl
  | isFalse h => exact absurd hP h

theorem ofCf_add {P : Prop} [inst : Decidable P] (hP : P) (A : AbGrp) (a b : A.Carrier) :
    ofCf hP A (A.add a b) = (@ite _ P inst A ZeroAbGrp).add (ofCf hP A a) (ofCf hP A b) := by
  cases inst with
  | isTrue h => rfl
  | isFalse h => exact absurd hP h

theorem sign_invol (A : AbGrp) (s : Nat) (y : A.Carrier) : signAct A s (signAct A s y) = y := by
  rw [← sign_add]
  unfold signAct
  rw [if_pos (by omega)]

section Comp
variable (N : CoverNerve) (F : CechPresheaf N) (n : Nat)

/-- the only nonzero component of the Tot differential -/
theorem comp_core (r s : Nat) {a b : Nat} (e : a = b) (hb : b = n) (ha : a = n)
    (u : ((rowX N F n).term r a).Carrier) :
    toCf hb (CechCochainGrp N F (r + 1)) (((rowX N F n).term (r + 1) b).add ((rowX N F n).term (r + 1) b).zero
      (signAct ((rowX N F n).term (r + 1) b) s (((rowX N F n).dCosimp r b).toFun (e ▸ u)))) =
      signAct (CechCochainGrp N F (r + 1)) s ((cechDelta N F r).toFun (toCf ha (CechCochainGrp N F r) u)) := by
  subst e
  revert u
  show ∀ u : (@ite _ (a = n) (instDecidableEqNat a n) (CechCochainGrp N F r) ZeroAbGrp).Carrier,
    toCf hb (CechCochainGrp N F (r + 1)) ((@ite _ (a = n) (instDecidableEqNat a n) (CechCochainGrp N F (r + 1)) ZeroAbGrp).add
      (@ite _ (a = n) (instDecidableEqNat a n) (CechCochainGrp N F (r + 1)) ZeroAbGrp).zero
      (signAct _ s ((ifHom (a = n) (cechDelta N F r) (zeroHom ZeroAbGrp ZeroAbGrp)).toFun u))) =
    signAct (CechCochainGrp N F (r + 1)) s ((cechDelta N F r).toFun (toCf ha (CechCochainGrp N F r) u))
  generalize instDecidableEqNat a n = inst
  cases inst with
  | isTrue h => intro u; exact (CechCochainGrp N F (r + 1)).zero_add _
  | isFalse h => exact absurd ha h

theorem comp_val (k r : Nat) (h : k + (r + 1) = n) (h' : k + 1 + r = n)
    (x : (totalDegGrp (rowX N F n) (k + 1)).Carrier) :
    toCf h (CechCochainGrp N F (r + 1)) (totalDiffFun (rowX N F n) k x (r + 1)) =
      signAct (CechCochainGrp N F (r + 1)) (k + 1 + r) ((cechDelta N F r).toFun (toCf h' (CechCochainGrp N F r) (x r))) :=
  comp_core N F n r (k + 1 + r) (Nat.add_right_comm k 1 r) h h' (x r)

end Comp

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

section Pos
variable (N : CoverNerve) (F : CechPresheaf N) (n : Nat)

def castP (k : Nat) {a b : Nat} (e : a = b) (u : ((rowX N F n).term a (k + a)).Carrier) :
    ((rowX N F n).term b (k + b)).Carrier := e ▸ u

theorem castP_add (k : Nat) {a b : Nat} (e : a = b) (u v : ((rowX N F n).term a (k + a)).Carrier) :
    castP N F n k e (((rowX N F n).term a (k + a)).add u v) =
      ((rowX N F n).term b (k + b)).add (castP N F n k e u) (castP N F n k e v) := by
  subst e; rfl

theorem toCfT_zero (r q : Nat) (h : q = n) :
    toCf h (CechCochainGrp N F r) ((rowX N F n).term r q).zero = (CechCochainGrp N F r).zero :=
  toCf_zero h _

def PhiH (k r : Nat) (h : k + r = n) : AbHom (totalDegGrp (rowX N F n) k) (CechCochainGrp N F r) :=
  ⟨fun x => toCf h (CechCochainGrp N F r) (x r), fun x y => toCf_add h _ (x r) (y r)⟩

def PsiH (k r : Nat) (h : k + r = n) : AbHom (CechCochainGrp N F r) (totalDegGrp (rowX N F n) k) :=
  ⟨fun c p => if hp : r = p then castP N F n k hp (ofCf h (CechCochainGrp N F r) c) else ((rowX N F n).term p (k + p)).zero,
   fun c d => by
    funext p
    show (if hp : r = p then _ else _) = ((rowX N F n).term p (k + p)).add (if hp : r = p then _ else _) (if hp : r = p then _ else _)
    by_cases hp : r = p
    · rw [dif_pos hp, dif_pos hp, dif_pos hp, ofCf_add]
      exact castP_add N F n k hp _ _
    · rw [dif_neg hp, dif_neg hp, dif_neg hp, ((rowX N F n).term p (k + p)).zero_add]⟩

theorem PhiPsi (k r : Nat) (h : k + r = n) (c : (CechCochainGrp N F r).Carrier) :
    (PhiH N F n k r h).toFun ((PsiH N F n k r h).toFun c) = c := by
  show toCf h _ (if hp : r = r then castP N F n k hp (ofCf h (CechCochainGrp N F r) c) else _) = c
  refine (congrArg (toCf h (CechCochainGrp N F r)) (dif_pos rfl)).trans ?_
  exact toCf_ofCf h _ c

theorem PsiPhi (k r : Nat) (h : k + r = n) (x : (totalDegGrp (rowX N F n) k).Carrier) :
    (PsiH N F n k r h).toFun ((PhiH N F n k r h).toFun x) = x := by
  funext p
  show (if hp : r = p then _ else _) = x p
  by_cases hp : r = p
  · refine (dif_pos hp).trans ?_
    subst hp
    exact ofCf_toCf h _ (x r)
  · refine (dif_neg hp).trans ?_
    exact term_sub N F n p (k + p) (by omega) _ _

theorem totd_iff (m : Nat) (x : ((rowTot N F n).deg (m + 1)).Carrier) :
    ((rowTot N F n).d m).toFun x = ((rowTot N F n).deg m).zero ↔
      ∀ p, totalDiffFun (rowX N F n) m x p = ((rowX N F n).term p (m + p)).zero := by
  cases m with
  | zero =>
    constructor
    · intro hx p; exact congrFun (congrArg Subtype.val hx) p
    · intro hx; exact Subtype.ext (funext hx)
  | succ m =>
    constructor
    · intro hx p; exact congrFun hx p
    · intro hx; exact funext hx

theorem cyc_iff (m r : Nat) (h : m + 1 + r = n) (x : (totalDegGrp (rowX N F n) (m + 1)).Carrier) :
    (∀ p, totalDiffFun (rowX N F n) m x p = ((rowX N F n).term p (m + p)).zero) ↔
      (cechDelta N F r).toFun ((PhiH N F n (m + 1) r h).toFun x) = (CechCochainGrp N F (r + 1)).zero := by
  have h1 : m + (r + 1) = n := by omega
  have cv := comp_val N F n m r h1 h x
  constructor
  · intro hx
    rw [hx (r + 1), toCfT_zero] at cv
    have := congrArg (signAct (CechCochainGrp N F (r + 1)) (m + 1 + r)) cv
    rw [sign_invol, sign_zero] at this
    exact this.symm
  · intro hx p
    by_cases hp : p = r + 1
    · subst hp
      apply toCf_inj h1 (CechCochainGrp N F (r + 1))
      rw [cv, toCfT_zero]
      have hx' : (cechDelta N F r).toFun (toCf h (CechCochainGrp N F r) (x r)) = (CechCochainGrp N F (r + 1)).zero := hx
      refine (congrArg (signAct (CechCochainGrp N F (r + 1)) (m + 1 + r)) hx').trans ?_
      exact sign_zero _ _
    · exact term_sub N F n p (m + p) (by omega) _ _

def totIsoPos (m r : Nat) (h : m + 1 + r = n) :
    AbIso (HomologyGrp (rowTot N F n) (m + 1)) (CechCohomGrp N F r) := by
  refine qqIso _ _ _ _
    ⟨fun z => ⟨(PhiH N F n (m + 1) r h).toFun z.val,
      (cyc_iff N F n m r h z.val).1 ((totd_iff N F n m z.val).1 z.property)⟩,
      fun a b => Subtype.ext ((PhiH N F n (m + 1) r h).map_add a.val b.val)⟩
    ⟨fun c => ⟨(PsiH N F n (m + 1) r h).toFun c.val, (totd_iff N F n m _).2 ((cyc_iff N F n m r h _).2 (by
      rw [PhiPsi]; exact c.property))⟩,
      fun a b => Subtype.ext ((PsiH N F n (m + 1) r h).map_add a.val b.val)⟩
    (fun c => Subtype.ext (PhiPsi N F n (m + 1) r h c.val))
    (fun z => Subtype.ext (PsiPhi N F n (m + 1) r h z.val)) (fun z ⟨w, hw⟩ => ?_) (fun c hc => ?_)
  · have hw' : totalDiffFun (rowX N F n) (m + 1) w = z.val := hw
    cases r with
    | zero =>
      show toCf h _ (z.val 0) = (CechCochainGrp N F 0).zero
      rw [← hw']
      exact toCf_zero h _
    | succ r =>
      refine ⟨signAct (CechCochainGrp N F r) (m + 1 + 1 + r) (toCf (by omega : m + 1 + 1 + r = n) _ (w r)), ?_⟩
      show _ = toCf h _ (z.val (r + 1))
      rw [← hw', comp_val N F n (m + 1) r h (by omega) w, sign_hom]
  · cases r with
    | zero =>
      have hc' : c.val = (CechCochainGrp N F 0).zero := hc
      refine ⟨((rowTot N F n).deg (m + 1 + 1)).zero, ?_⟩
      rw [hom_zero]
      show _ = (PsiH N F n (m + 1) 0 h).toFun c.val
      rw [hc', hom_zero]; rfl
    | succ r =>
      obtain ⟨b, hb⟩ := hc
      have h2 : m + 1 + 1 + r = n := by omega
      refine ⟨(PsiH N F n (m + 1 + 1) r h2).toFun (signAct (CechCochainGrp N F r) (m + 1 + 1 + r) b), ?_⟩
      show totalDiffFun (rowX N F n) (m + 1) _ = (PsiH N F n (m + 1) (r + 1) h).toFun c.val
      funext p
      by_cases hp : p = r + 1
      · subst hp
        apply toCf_inj h (CechCochainGrp N F (r + 1))
        rw [comp_val N F n (m + 1) r h h2]
        have e1 : toCf h2 (CechCochainGrp N F r) ((PsiH N F n (m + 1 + 1) r h2).toFun
            (signAct (CechCochainGrp N F r) (m + 1 + 1 + r) b) r) = signAct _ (m + 1 + 1 + r) b :=
          PhiPsi N F n (m + 1 + 1) r h2 _
        have e2 : toCf h (CechCochainGrp N F (r + 1)) ((PsiH N F n (m + 1) (r + 1) h).toFun c.val (r + 1)) = c.val :=
          PhiPsi N F n (m + 1) (r + 1) h c.val
        rw [e1, e2, sign_hom, sign_invol, hb]
      · exact term_sub N F n p (m + 1 + p) (by omega) _ _

end Pos

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

section Zero
variable (N : CoverNerve) (F : CechPresheaf N) (n : Nat)

theorem zc (m : Nat) {a b : Nat} (e : a = b) (hb : b = n) (ha : a = n) (s : Nat)
    (u : ((rowX N F n).term m a).Carrier) :
    toCf hb (CechCochainGrp N F (m + 1)) (((rowX N F n).term (m + 1) b).add ((rowX N F n).term (m + 1) b).zero
      (signAct ((rowX N F n).term (m + 1) b) s (((rowX N F n).dCosimp m b).toFun
        (congrArg ((rowX N F n).term m) e ▸ u)))) =
      signAct (CechCochainGrp N F (m + 1)) s ((cechDelta N F m).toFun (toCf ha (CechCochainGrp N F m) u)) := by
  subst e
  exact comp_core N F n m s rfl hb ha u

theorem zcond_iff (x : (totalDegGrp (rowX N F n) 0).Carrier) (h : 0 + n = n) :
    (totalZeroSubgroup (rowX N F n)).mem x ↔
      (cechDelta N F n).toFun ((PhiH N F n 0 n h).toFun x) = (CechCochainGrp N F (n + 1)).zero := by
  have key := zc N F n n (Nat.zero_add n) rfl h n (x n)
  constructor
  · intro hx
    have e := hx n
    have e' : ((rowX N F n).term (n + 1) n).add ((rowX N F n).term (n + 1) n).zero
        (signAct ((rowX N F n).term (n + 1) n) n (((rowX N F n).dCosimp n n).toFun
          (congrArg ((rowX N F n).term n) (Nat.zero_add n) ▸ x n))) = ((rowX N F n).term (n + 1) n).zero := e
    rw [e', toCfT_zero] at key
    have := congrArg (signAct (CechCochainGrp N F (n + 1)) n) key
    rw [sign_invol, sign_zero] at this
    exact this.symm
  · intro hx m
    by_cases hm : m = n
    · subst hm
      show ((rowX N F m).term (m + 1) m).add ((rowX N F m).term (m + 1) m).zero
        (signAct ((rowX N F m).term (m + 1) m) m (((rowX N F m).dCosimp m m).toFun
          (congrArg ((rowX N F m).term m) (Nat.zero_add m) ▸ x m))) = ((rowX N F m).term (m + 1) m).zero
      apply toCf_inj (rfl : m = m) (CechCochainGrp N F (m + 1))
      rw [key, toCfT_zero]
      have hx' : (cechDelta N F m).toFun (toCf h (CechCochainGrp N F m) (x m)) = (CechCochainGrp N F (m + 1)).zero := hx
      refine (congrArg (signAct (CechCochainGrp N F (m + 1)) m) hx').trans ?_
      exact sign_zero _ _
    · exact term_sub N F n (m + 1) m hm _ _

def totIso0 : AbIso (HomologyGrp (rowTot N F n) 0) (CechCohomGrp N F n) := by
  have h : 0 + n = n := Nat.zero_add n
  refine qqIso _ _ _ _
    ⟨fun z => ⟨(PhiH N F n 0 n h).toFun z.val.val, (zcond_iff N F n z.val.val h).1 z.val.property⟩,
      fun a b => Subtype.ext ((PhiH N F n 0 n h).map_add a.val.val b.val.val)⟩
    ⟨fun c => ⟨⟨(PsiH N F n 0 n h).toFun c.val, (zcond_iff N F n _ h).2 (by rw [PhiPsi]; exact c.property)⟩, trivial⟩,
      fun a b => Subtype.ext (Subtype.ext ((PsiH N F n 0 n h).map_add a.val b.val))⟩
    (fun c => Subtype.ext (PhiPsi N F n 0 n h c.val))
    (fun z => Subtype.ext (Subtype.ext (PsiPhi N F n 0 n h z.val.val))) (fun z ⟨w, hw⟩ => ?_) (fun c hc => ?_)
  · have hw' : totalDiffFun (rowX N F n) 0 w = z.val.val := congrArg Subtype.val hw
    cases n with
    | zero =>
      show toCf h _ (z.val.val 0) = (CechCochainGrp N F 0).zero
      rw [← hw']
      exact toCf_zero h _
    | succ r =>
      refine ⟨signAct (CechCochainGrp N F r) (0 + 1 + r) (toCf (by omega : 0 + 1 + r = r + 1) _ (w r)), ?_⟩
      show _ = toCf h _ (z.val.val (r + 1))
      rw [← hw', comp_val N F (r + 1) 0 r h (by omega) w, sign_hom]
  · cases n with
    | zero =>
      have hc' : c.val = (CechCochainGrp N F 0).zero := hc
      refine ⟨((rowTot N F 0).deg 1).zero, ?_⟩
      rw [hom_zero]
      apply Subtype.ext
      show _ = (PsiH N F 0 0 0 h).toFun c.val
      rw [hc', hom_zero]; rfl
    | succ r =>
      obtain ⟨b, hb⟩ := hc
      have h2 : 0 + 1 + r = r + 1 := by omega
      refine ⟨(PsiH N F (r + 1) (0 + 1) r h2).toFun (signAct (CechCochainGrp N F r) (0 + 1 + r) b), ?_⟩
      apply Subtype.ext
      show totalDiffFun (rowX N F (r + 1)) 0 _ = (PsiH N F (r + 1) 0 (r + 1) h).toFun c.val
      funext p
      by_cases hp : p = r + 1
      · subst hp
        apply toCf_inj h (CechCochainGrp N F (r + 1))
        rw [comp_val N F (r + 1) 0 r h h2]
        have e1 : toCf h2 (CechCochainGrp N F r) ((PsiH N F (r + 1) (0 + 1) r h2).toFun
            (signAct (CechCochainGrp N F r) (0 + 1 + r) b) r) = signAct _ (0 + 1 + r) b :=
          PhiPsi N F (r + 1) (0 + 1) r h2 _
        have e2 : toCf h (CechCochainGrp N F (r + 1)) ((PsiH N F (r + 1) 0 (r + 1) h).toFun c.val (r + 1)) = c.val :=
          PhiPsi N F (r + 1) 0 (r + 1) h c.val
        rw [e1, e2, sign_hom, sign_invol, hb]
      · exact term_sub N F (r + 1) p (0 + p) (by omega) _ _

end Zero

end OMA.S_mo_259930.Proof

namespace OMA.S_mo_259930.Proof
open OMA.S_mo_259930

def isoC (N : CoverNerve) (F : CechPresheaf N) (n i : Nat) (hi : i ≤ n) :
    AbIso (HomologyGrp (rowTot N F n) i) (CechCohomGrp N F (n - i)) := by
  cases i with
  | zero => exact totIso0 N F n
  | succ m => exact totIsoPos N F n m (n - (m + 1)) (by omega)

def isoD (N : CoverNerve) (F : CechPresheaf N) (n i : Nat) :
    AbIso (HomologyGrp (loopComplex (rowTot N F (n + 1))) i) (HomologyGrp (rowTot N F n) i) := by
  refine isoTrans (loopIso (rowTot N F (n + 1)) i) ?_
  by_cases hi : i ≤ n
  · exact isoTrans (totIsoPos N F (n + 1) i (n - i) (by omega)) (isoSymm (isoC N F n i hi))
  · exact isoTrans (totHigh N F (n + 1) (i + 1) (by omega)) (isoSymm (totHigh N F n i (by omega)))

theorem part2 :
    (∀ (N : CoverNerve) (F : CechPresheaf N),
      ∃ (X : Nat → CosimpChainComplex) (Tot : Nat → ChainComplex)
        (hterm : ∀ n p q, (X n).term p q = if q = n then CechCochainGrp N F p else ZeroAbGrp)
        (hdeg : ∀ n k, (Tot n).deg k = totalConnDegGrp (X n) k),
        (∀ n p (c : (CechCochainGrp N F p).Carrier),
          ((X n).dCosimp p n).toFun
            (((hterm n p n).trans (if_pos rfl)).symm ▸ c) =
          (((hterm n (p + 1) n).trans (if_pos rfl)).symm ▸ (cechDelta N F p).toFun c)) ∧
        (∀ n (x : (totalConnDegGrp (X n) 1).Carrier) (p : Nat),
          (((hdeg n 0) ▸ ((Tot n).d 0).toFun ((hdeg n 1).symm ▸ x)).val p) =
          totalDiffFun (X n) 0 x p) ∧
        (∀ n k (x : (totalConnDegGrp (X n) (k + 2)).Carrier) (p : Nat),
          (((hdeg n (k + 1)) ▸ ((Tot n).d (k + 1)).toFun ((hdeg n (k + 2)).symm ▸ x)) p) =
          totalDiffFun (X n) (k + 1) x p) ∧
        (∀ n i, i ≤ n → Nonempty (AbIso (HomologyGrp (Tot n) i) (CechCohomGrp N F (n - i)))) ∧
        (∀ n i, n < i → Nonempty (AbIso (HomologyGrp (Tot n) i) ZeroAbGrp)) ∧
        (∀ n i, Nonempty (AbIso (HomologyGrp (loopComplex (Tot (n + 1))) i) (HomologyGrp (Tot n) i)))) :=
  fun N F => ⟨fun n => rowX N F n, fun n => rowTot N F n, fun _ _ _ => rfl, fun _ _ => rfl,
    fun n p c => rowX_2a N F (fun _ _ _ => rfl) n p c,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun n i hi => ⟨isoC N F n i hi⟩, fun n i hi => ⟨totHigh N F n i hi⟩, fun n i => ⟨isoD N F n i⟩⟩

end OMA.S_mo_259930.Proof

open OMA.S_mo_259930 OMA.S_mo_259930.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_259930.main :=
  ⟨fun N F p c => part1 N F p c, part2, part3⟩

