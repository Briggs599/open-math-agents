import OMAStatements.S_mo_104127

namespace OMA.S_mo_104127.Proof
open OMA.S_mo_104127
instance iA {Ac : Type} (A : AbGrpStruct Ac) : Std.Associative A.mul := ⟨A.mul_assoc⟩
instance iC {Ac : Type} (A : AbGrpStruct Ac) : Std.Commutative A.mul := ⟨A.mul_comm⟩
instance iI {Ac : Type} (A : AbGrpStruct Ac) : Std.LawfulIdentity A.mul A.one where
  left_id := A.one_mul
  right_id a := by rw [A.mul_comm, A.one_mul]

section
variable {Ac : Type} (A : AbGrpStruct Ac)
theorem mo1 (a : Ac) : A.mul a A.one = a := by rw [A.mul_comm, A.one_mul]
theorem canc {a b c : Ac} (h : A.mul a c = A.mul b c) : a = b := by
  have e : A.mul (A.mul a c) (A.inv c) = A.mul (A.mul b c) (A.inv c) := by rw [h]
  rw [A.mul_assoc, A.mul_assoc, A.mul_comm c, A.inv_mul_cancel, mo1, mo1] at e; exact e
theorem inv1 : A.inv A.one = A.one := by
  have := A.inv_mul_cancel A.one; rw [mo1] at this; exact this
theorem invm (a b : Ac) : A.inv (A.mul a b) = A.mul (A.inv a) (A.inv b) := by
  apply canc A (c := A.mul a b)
  have h1 := A.inv_mul_cancel a
  have h2 := A.inv_mul_cancel b
  have h3 := A.inv_mul_cancel (A.mul a b)
  have h4 := A.one_mul A.one
  grind
theorem eqi {a b : Ac} (h : A.mul a (A.inv b) = A.one) : a = b := by
  apply canc A (c := A.inv b); rw [h, A.mul_comm, A.inv_mul_cancel]
theorem invd (n d : Ac) : A.inv (A.mul n (A.inv d)) = A.mul d (A.inv n) := by
  apply canc A (c := A.mul n (A.inv d))
  rw [A.inv_mul_cancel]
  calc A.one = A.mul (A.mul (A.inv d) d) (A.mul (A.inv n) n) := by
        rw [A.inv_mul_cancel, A.inv_mul_cancel, A.one_mul]
    _ = _ := by grind
theorem L2 {a b np nr nq ns dp dr dq ds : Ac}
    (h : A.mul a (A.mul (A.mul dp dr) (A.mul nq ns)) = A.mul (A.mul (A.mul np nr) (A.mul dq ds)) b) :
    A.mul a (A.inv b) = A.mul (A.mul (A.mul np (A.inv dp)) (A.inv (A.mul nq (A.inv dq))))
      (A.mul (A.mul nr (A.inv dr)) (A.inv (A.mul ns (A.inv ds)))) := by
  rw [invd, invd]
  apply canc A (c := A.mul (A.mul b (A.mul dp dr)) (A.mul nq ns))
  calc _ = A.mul (A.mul a (A.mul (A.mul dp dr) (A.mul nq ns))) (A.mul (A.inv b) b) := by grind
    _ = A.mul (A.mul (A.mul np nr) (A.mul dq ds)) b := by rw [A.inv_mul_cancel, mo1, h]
    _ = A.mul (A.mul (A.mul (A.mul np nr) (A.mul dq ds)) b)
          (A.mul (A.mul (A.mul (A.inv dp) dp) (A.mul (A.inv dr) dr))
            (A.mul (A.mul (A.inv nq) nq) (A.mul (A.inv ns) ns))) := by
        simp only [A.inv_mul_cancel, A.one_mul, mo1]
    _ = _ := by grind
end

abbrev cg {Qc : Type} (Q : GrpStruct Qc) (g a : Qc) : Qc := Q.mul (Q.mul g a) (Q.inv g)

theorem cgg {Qc : Type} (Q : GrpStruct Qc) (g a : Qc) : Q.mul (cg Q g a) g = Q.mul g a := by
  rw [Q.mul_assoc, Q.inv_mul_cancel, Q.mul_one]

theorem cgm {Qc : Type} (Q : GrpStruct Qc) (g a b : Qc) :
    Q.mul (cg Q g a) (cg Q g b) = cg Q g (Q.mul a b) := by
  simp only [cg, Q.mul_assoc]
  rw [← Q.mul_assoc (Q.inv g) g, Q.inv_mul_cancel, Q.one_mul]

theorem cg1 {Qc : Type} (Q : GrpStruct Qc) (g : Qc) : cg Q g Q.one = Q.one := by
  rw [cg, Q.mul_one, Q.mul_inv_cancel]

theorem keyQ {Qc Ac : Type} (Q : GrpStruct Qc) (A : AbGrpStruct Ac) (ω : NormCocycle3 Q A)
    (g x y z : Qc) :
    let f := ω.f
    let c := cg Q g
    let N := fun a b => A.mul (f g a b) (f (c a) (c b) g)
    let D := fun a b => f (c a) g b
    A.mul (f x y z) (A.mul (A.mul (D y z) (D x (Q.mul y z))) (A.mul (N (Q.mul x y) z) (N x y))) =
    A.mul (A.mul (A.mul (N y z) (N x (Q.mul y z))) (A.mul (D (Q.mul x y) z) (D x y))) (f (c x) (c y) (c z)) := by
  intro f c N D
  have E1 := ω.cocycle g x y z
  have E2 := ω.cocycle (c x) g y z
  have E3 := ω.cocycle (c x) (c y) g z
  have E4 := ω.cocycle (c x) (c y) (c z) g
  rw [cgg] at E2 E3 E4
  rw [cgm] at E3 E4 E4
  simp only [N, D]
  grind

theorem ext3 {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac} {ω₁ ω₂ : NormCocycle3 Q A}
    (h : ∀ x y z, ω₁.f x y z = ω₂.f x y z) : ω₁ = ω₂ := by
  cases ω₁; cases ω₂
  have : ∀ x y, _ := fun x y => funext (h x y)
  have e := funext fun x => funext (this x)
  simp only at e; subst e; rfl

section
variable {Qc Ac : Type} (Q : GrpStruct Qc) (A : AbGrpStruct Ac)

def cmul (ω₁ ω₂ : NormCocycle3 Q A) : NormCocycle3 Q A where
  f x y z := A.mul (ω₁.f x y z) (ω₂.f x y z)
  norm1 y z := by rw [ω₁.norm1, ω₂.norm1, A.one_mul]
  norm2 x z := by rw [ω₁.norm2, ω₂.norm2, A.one_mul]
  norm3 x y := by rw [ω₁.norm3, ω₂.norm3, A.one_mul]
  cocycle x y z w := by
    have e1 := ω₁.cocycle x y z w
    have e2 := ω₂.cocycle x y z w
    grind

def cone : NormCocycle3 Q A where
  f _ _ _ := A.one
  norm1 _ _ := rfl
  norm2 _ _ := rfl
  norm3 _ _ := rfl
  cocycle _ _ _ _ := by simp only [A.one_mul]

def cinv (ω : NormCocycle3 Q A) : NormCocycle3 Q A where
  f x y z := A.inv (ω.f x y z)
  norm1 y z := by rw [ω.norm1, inv1]
  norm2 x z := by rw [ω.norm2, inv1]
  norm3 x y := by rw [ω.norm3, inv1]
  cocycle x y z w := by rw [← invm, ← invm, ← invm, ω.cocycle]

theorem M1 (a b b' : Ac) : A.mul (A.mul a b) (A.inv (A.mul a b')) = A.mul b (A.inv b') := by
  rw [invm]
  have h := A.inv_mul_cancel a
  have h2 := A.one_mul
  grind

theorem r2 (ω a b : NormCocycle3 Q A) (h : H3Rel Q A a b) :
    Quot.mk (H3Rel Q A) (cmul Q A ω a) = Quot.mk _ (cmul Q A ω b) := by
  obtain ⟨η, h⟩ := h
  exact Quot.sound ⟨η, fun x y z => by
    show A.mul (A.mul (ω.f x y z) (a.f x y z)) (A.inv (A.mul (ω.f x y z) (b.f x y z))) = _
    rw [M1]; exact h x y z⟩

theorem r1 (ω a b : NormCocycle3 Q A) (h : H3Rel Q A a b) :
    Quot.mk (H3Rel Q A) (cmul Q A a ω) = Quot.mk _ (cmul Q A b ω) := by
  obtain ⟨η, h⟩ := h
  exact Quot.sound ⟨η, fun x y z => by
    show A.mul (A.mul (a.f x y z) (ω.f x y z)) (A.inv (A.mul (b.f x y z) (ω.f x y z))) = _
    rw [A.mul_comm (a.f x y z), A.mul_comm (b.f x y z), M1]; exact h x y z⟩

def hmul : H3 Q A → H3 Q A → H3 Q A :=
  Quot.lift (fun ω₁ => Quot.lift (fun ω₂ => Quot.mk (H3Rel Q A) (cmul Q A ω₁ ω₂))
    (fun a b h => r2 Q A ω₁ a b h))
    (fun a b h => funext fun c => by
      induction c using Quot.ind with
      | mk ω => exact r1 Q A ω a b h)

theorem exI (c : H3 Q A) : ∃ d, hmul Q A d c = Quot.mk _ (cone Q A) := by
  induction c using Quot.ind with
  | mk ω => exact ⟨Quot.mk _ (cinv Q A ω), congrArg (Quot.mk _) (ext3 fun x y z =>
    A.inv_mul_cancel (ω.f x y z))⟩

noncomputable def h3G : AbGrpStruct (H3 Q A) where
  mul := hmul Q A
  one := Quot.mk _ (cone Q A)
  inv c := Classical.choose (exI Q A c)
  mul_assoc a b c := by
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact congrArg (Quot.mk _) (ext3 fun _ _ _ => A.mul_assoc _ _ _)
  one_mul a := by
    induction a using Quot.ind
    exact congrArg (Quot.mk _) (ext3 fun _ _ _ => A.one_mul _)
  mul_comm a b := by
    induction a using Quot.ind; induction b using Quot.ind
    exact congrArg (Quot.mk _) (ext3 fun _ _ _ => A.mul_comm _ _)
  inv_mul_cancel c := Classical.choose_spec (exI Q A c)
end

theorem phi1 {Hc Qc : Type} {H : GrpStruct Hc} {Q : GrpStruct Qc} (φ : GrpHom H Q) :
    φ.toFun H.one = Q.one := by
  have e := φ.map_mul H.one H.one
  rw [H.one_mul] at e
  have e2 : Q.mul (Q.mul (φ.toFun H.one) (φ.toFun H.one)) (Q.inv (φ.toFun H.one)) =
    Q.mul (φ.toFun H.one) (Q.inv (φ.toFun H.one)) := by rw [← e]
  rw [Q.mul_assoc, Q.mul_inv_cancel, Q.mul_one] at e2; exact e2

def pb {Hc Qc Ac : Type} {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (φ : GrpHom H Q) (ω : NormCocycle3 Q A) : NormCocycle3 H A where
  f x y z := ω.f (φ.toFun x) (φ.toFun y) (φ.toFun z)
  norm1 y z := by rw [phi1, ω.norm1]
  norm2 x z := by rw [phi1, ω.norm2]
  norm3 x y := by rw [phi1, ω.norm3]
  cocycle x y z w := by
    have := ω.cocycle (φ.toFun x) (φ.toFun y) (φ.toFun z) (φ.toFun w)
    simp only [φ.map_mul]; exact this

theorem pbRel {Hc Qc Ac : Type} {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (φ : GrpHom H Q) (a b : NormCocycle3 Q A) (h : H3Rel Q A a b) : H3Rel H A (pb φ a) (pb φ b) := by
  obtain ⟨η, h⟩ := h
  refine ⟨⟨fun x y => η.g (φ.toFun x) (φ.toFun y), fun y => by rw [phi1, η.norm1],
    fun x => by rw [phi1, η.norm2]⟩, fun x y z => ?_⟩
  have := h (φ.toFun x) (φ.toFun y) (φ.toFun z)
  simp only [coboundary3] at this ⊢
  simp only [φ.map_mul]; exact this

def pbH {Hc Qc Ac : Type} (H : GrpStruct Hc) (Q : GrpStruct Qc) (A : AbGrpStruct Ac)
    (φ : GrpHom H Q) : AbHom (h3G Q A) (h3G H A) where
  toFun := Quot.lift (fun ω => Quot.mk _ (pb φ ω)) (fun a b h => Quot.sound (pbRel φ a b h))
  map_mul a b := by
    induction a using Quot.ind; induction b using Quot.ind; rfl

theorem conjRel {Hc Qc Ac : Type} {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (φ ψ : GrpHom H Q) (g : Qc) (hψ : ∀ h : Hc, ψ.toFun h = Q.mul (Q.mul g (φ.toFun h)) (Q.inv g))
    (ω : NormCocycle3 Q A) : H3Rel H A (pb φ ω) (pb ψ ω) := by
  let N := fun a b => A.mul (ω.f g a b) (ω.f (cg Q g a) (cg Q g b) g)
  let D := fun a b => ω.f (cg Q g a) g b
  refine ⟨⟨fun x y => A.mul (N (φ.toFun x) (φ.toFun y)) (A.inv (D (φ.toFun x) (φ.toFun y))),
    fun y => ?_, fun x => ?_⟩, fun x y z => ?_⟩
  · simp only [N, D]; rw [phi1, cg1, ω.norm1, ω.norm1, ω.norm2, A.one_mul, inv1, A.one_mul]
  · simp only [N, D]; rw [phi1, cg1, ω.norm3, ω.norm3, ω.norm2, A.one_mul, inv1, A.one_mul]
  · have := keyQ Q A ω g (φ.toFun x) (φ.toFun y) (φ.toFun z)
    simp only [coboundary3, pb, hψ, φ.map_mul]
    exact L2 A this

theorem part1 {Hc Qc Ac : Type} (H : GrpStruct Hc) (Q : GrpStruct Qc) (A : AbGrpStruct Ac) :
      ∃ (h3Q : AbGrpStruct (H3 Q A))
        (h3H : AbGrpStruct (H3 H A))
        (pullback : GrpHom H Q → AbHom h3Q h3H),
        (∀ ω₁ ω₂ : NormCocycle3 Q A,
          ∃ ω₃ : NormCocycle3 Q A,
            (∀ x y z : Qc, ω₃.f x y z = A.mul (ω₁.f x y z) (ω₂.f x y z)) ∧
            h3Q.mul (Quot.mk (H3Rel Q A) ω₁) (Quot.mk (H3Rel Q A) ω₂) =
              Quot.mk (H3Rel Q A) ω₃) ∧
        (∀ ω₁ ω₂ : NormCocycle3 H A,
          ∃ ω₃ : NormCocycle3 H A,
            (∀ x y z : Hc, ω₃.f x y z = A.mul (ω₁.f x y z) (ω₂.f x y z)) ∧
            h3H.mul (Quot.mk (H3Rel H A) ω₁) (Quot.mk (H3Rel H A) ω₂) =
              Quot.mk (H3Rel H A) ω₃) ∧
        (∀ (φ : GrpHom H Q) (ω : NormCocycle3 Q A),
          ∃ ω' : NormCocycle3 H A,
            (∀ x y z : Hc, ω'.f x y z = ω.f (φ.toFun x) (φ.toFun y) (φ.toFun z)) ∧
            (pullback φ).toFun (Quot.mk (H3Rel Q A) ω) = Quot.mk (H3Rel H A) ω') ∧
        (∀ (φ ψ : GrpHom H Q) (g : Qc),
          (∀ h : Hc, ψ.toFun h = Q.mul (Q.mul g (φ.toFun h)) (Q.inv g)) →
          ∀ c : H3 Q A, (pullback φ).toFun c = (pullback ψ).toFun c) :=
  ⟨h3G Q A, h3G H A, pbH H Q A, fun a b => ⟨cmul Q A a b, fun _ _ _ => rfl, rfl⟩,
    fun a b => ⟨cmul H A a b, fun _ _ _ => rfl, rfl⟩, fun φ ω => ⟨pb φ ω, fun _ _ _ => rfl, rfl⟩,
    fun φ ψ g hψ c => by
      induction c using Quot.ind with
      | mk ω => exact Quot.sound (conjRel φ ψ g hψ ω)⟩
end OMA.S_mo_104127.Proof

namespace OMA.S_mo_104127.Proof
open OMA.S_mo_104127

section
variable {Ac : Type} (A : AbGrpStruct Ac)

def tG : AbGrpStruct (TwoTorsion A) where
  mul a b := ⟨A.mul a.1 b.1, by
    have h1 := a.2
    have h2 := b.2
    have : A.mul (A.mul a.1 b.1) (A.mul a.1 b.1) = A.mul (A.mul a.1 a.1) (A.mul b.1 b.1) := by grind
    rw [this, h1, h2, A.one_mul]⟩
  one := ⟨A.one, A.one_mul _⟩
  inv a := a
  mul_assoc a b c := Subtype.ext (A.mul_assoc _ _ _)
  one_mul a := Subtype.ext (A.one_mul _)
  mul_comm a b := Subtype.ext (A.mul_comm _ _)
  inv_mul_cancel a := Subtype.ext a.2

theorem tt2 (ω : NormCocycle3 z2Grp A) : A.mul (ω.f true true true) (ω.f true true true) = A.one := by
  have e := ω.cocycle true true true true
  have n1 : ω.f true (z2Grp.mul true true) true = A.one := ω.norm2 true true
  have n2 : ω.f true true (z2Grp.mul true true) = A.one := ω.norm3 true true
  have n3 : ω.f (z2Grp.mul true true) true true = A.one := ω.norm1 true true
  rw [n1, n2, n3, mo1, A.one_mul] at e; exact e

def tf (a : Ac) : Bool → Bool → Bool → Ac
  | true, true, true => a
  | _, _, _ => A.one

def oc (a : TwoTorsion A) : NormCocycle3 z2Grp A where
  f := tf A a.1
  norm1 y z := rfl
  norm2 x z := by cases x <;> rfl
  norm3 x y := by cases x <;> cases y <;> rfl
  cocycle x y z w := by
    have h := a.2
    cases x <;> cases y <;> cases z <;> cases w <;>
      simp only [tf, z2Grp, Bool.bne_true, Bool.bne_false, Bool.not_false, bne_self_eq_false, A.one_mul, mo1, h]

def toT : AbHom (h3G z2Grp A) (tG A) where
  toFun := Quot.lift (fun ω => ⟨ω.f true true true, tt2 A ω⟩) (fun a b h => by
    obtain ⟨η, h⟩ := h
    apply Subtype.ext
    have e := h true true true
    have e1 : η.g (z2Grp.mul true true) true = A.one := η.norm1 true
    have e2 : η.g true (z2Grp.mul true true) = A.one := η.norm2 true
    unfold coboundary3 at e
    rw [e1, e2, inv1, mo1, A.one_mul, A.mul_comm (η.g true true), A.inv_mul_cancel] at e
    exact eqi A e)
  map_mul a b := by
    induction a using Quot.ind; induction b using Quot.ind; rfl

def ofT : AbHom (tG A) (h3G z2Grp A) where
  toFun a := Quot.mk _ (oc A a)
  map_mul a b := congrArg (Quot.mk _) (ext3 fun x y z => by
    cases x <;> cases y <;> cases z <;> first | rfl | exact (A.one_mul _).symm)
end

theorem part2 {Ac : Type} (A : AbGrpStruct Ac) :
      ∃ (h3Z2 : AbGrpStruct (H3 z2Grp A))
        (torsGrp : AbGrpStruct (TwoTorsion A))
        (toTors : AbHom h3Z2 torsGrp)
        (ofTors : AbHom torsGrp h3Z2),
        (∀ x y : TwoTorsion A, (torsGrp.mul x y).1 = A.mul x.1 y.1) ∧
        torsGrp.one.1 = A.one ∧
        (∀ ω : NormCocycle3 z2Grp A,
          (toTors.toFun (Quot.mk (H3Rel z2Grp A) ω)).1 = ω.f true true true) ∧
        (∀ c : H3 z2Grp A, ofTors.toFun (toTors.toFun c) = c) ∧
        (∀ a : TwoTorsion A, toTors.toFun (ofTors.toFun a) = a) ∧
        (∀ ζ : Ac, ζ ≠ A.one → A.mul ζ ζ = A.one →
          (∀ a : Ac, A.mul a a = A.one → a = A.one ∨ a = ζ) →
          ∃ c0 c1 : H3 z2Grp A, c0 ≠ c1 ∧ ∀ c : H3 z2Grp A, c = c0 ∨ c = c1) := by
  have rt : ∀ c : H3 z2Grp A, (ofT A).toFun ((toT A).toFun c) = c := by
    intro c
    induction c using Quot.ind with
    | mk ω =>
      apply congrArg (Quot.mk _)
      apply ext3
      intro x y z
      cases x
      · exact (ω.norm1 _ _).symm
      cases y
      · exact (ω.norm2 _ _).symm
      cases z
      · exact (ω.norm3 _ _).symm
      rfl
  refine ⟨h3G z2Grp A, tG A, toT A, ofT A, fun _ _ => rfl, rfl, fun _ => rfl, rt,
    fun _ => rfl, fun ζ hz hzz hu => ?_⟩
  refine ⟨(ofT A).toFun ⟨A.one, A.one_mul _⟩, (ofT A).toFun ⟨ζ, hzz⟩, fun e => ?_, fun c => ?_⟩
  · have := congrArg (fun c => ((toT A).toFun c).1) e
    exact hz this.symm
  · rcases hu _ ((toT A).toFun c).2 with h | h
    · left; rw [← rt c]; exact congrArg _ (Subtype.ext h)
    · right; rw [← rt c]; exact congrArg _ (Subtype.ext h)

theorem main_proof : type_of% @OMA.S_mo_104127.main :=
  ⟨fun H Q A => part1 H Q A, fun A => part2 A⟩

end OMA.S_mo_104127.Proof

theorem OMA.solution : type_of% @OMA.S_mo_104127.main := OMA.S_mo_104127.Proof.main_proof
