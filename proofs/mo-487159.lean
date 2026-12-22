import OMAStatements.S_mo_487159
import Mathlib
namespace D266b
open OMA.S_mo_487159
section bridge
variable {k : Type} [Field k]
theorem vs_eq_zero (V : VecSpace k) (x : V.carrier) (h : x = V.add x x) : x = V.zero := by
  have h2 : V.add (V.neg x) x = V.add (V.neg x) (V.add x x) := congrArg _ h
  rw [← V.add_assoc, V.neg_add_cancel, V.zero_add] at h2
  exact h2.symm
instance instZ (V : VecSpace k) : Zero V.carrier := ⟨V.zero⟩
instance instAd (V : VecSpace k) : Add V.carrier := ⟨V.add⟩
instance instNg (V : VecSpace k) : Neg V.carrier := ⟨V.neg⟩
instance instACG (V : VecSpace k) : AddCommGroup V.carrier where
  add := V.add
  add_assoc := V.add_assoc
  zero := V.zero
  zero_add := V.zero_add
  add_zero := V.add_zero
  neg := V.neg
  neg_add_cancel := V.neg_add_cancel
  add_comm := V.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
instance instMod (V : VecSpace k) : Module k V.carrier where
  smul := V.smul
  one_smul := V.one_smul
  mul_smul := V.mul_smul
  smul_zero := fun c => show V.smul c V.zero = V.zero from vs_eq_zero V _ (by rw [← V.smul_add, V.add_zero])
  smul_add := V.smul_add
  add_smul := V.add_smul
  zero_smul := fun x => show V.smul 0 x = V.zero from vs_eq_zero V _ (by rw [← V.add_smul, add_zero])
theorem lin_zero {V W : VecSpace k} (f : LinMap V W) : f.fn V.zero = W.zero :=
  vs_eq_zero W _ (by rw [← f.map_add, V.add_zero])
def toL {V W : VecSpace k} (f : LinMap V W) : V.carrier →ₗ[k] W.carrier where
  toFun := f.fn
  map_add' := f.map_add
  map_smul' := f.map_smul
@[simp] theorem toL_apply {V W : VecSpace k} (f : LinMap V W) (x : V.carrier) :
    toL f x = f.fn x := rfl
theorem toL_comp {U V W : VecSpace k} (g : LinMap V W) (f : LinMap U V) :
    toL (linComp g f) = toL g ∘ₗ toL f := LinearMap.ext fun _ => rfl
theorem toL_add {V W : VecSpace k} (f g : LinMap V W) :
    toL (linAdd f g) = toL f + toL g := LinearMap.ext fun _ => rfl
theorem toL_smul {V W : VecSpace k} (c : k) (f : LinMap V W) :
    toL (linSmul c f) = c • toL f := LinearMap.ext fun _ => rfl
theorem toL_id (V : VecSpace k) : toL (linId V) = LinearMap.id := LinearMap.ext fun _ => rfl
theorem toL_zero (V W : VecSpace k) : toL (linZero V W) = 0 := LinearMap.ext fun _ => rfl
theorem toL_sub {V W : VecSpace k} (f g : LinMap V W) :
    toL (linSub f g) = toL f - toL g := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sub_apply, sub_eq_add_neg]
  rfl
theorem toL_pow {V : VecSpace k} (f : LinMap V V) (n : ℕ) :
    toL (linPow f n) = (toL f) ^ n := by
  induction n with
  | zero => rw [pow_zero, Module.End.one_eq_id]; exact toL_id V
  | succ n ih =>
    show toL (linComp f (linPow f n)) = _
    rw [toL_comp, ih, pow_succ', Module.End.mul_eq_comp]
def hor {M : Type} [AddCommGroup M] [Module k M] (T : Module.End k M) : List k → Module.End k M
  | [] => 0
  | c :: cs => c • 1 + T * hor T cs
theorem toL_eval {V : VecSpace k} (z : LinMap V V) (p : List k) :
    toL (linEvalPoly z p) = hor (toL z) p := by
  induction p with
  | nil => exact toL_zero V V
  | cons c cs ih =>
    show toL (linAdd (linSmul c (linId V)) (linComp z (linEvalPoly z cs))) = _
    rw [toL_add, toL_smul, toL_id, toL_comp, ih]
    simp only [hor, Module.End.one_eq_id, Module.End.mul_eq_comp]
theorem hor_comm {M : Type} [AddCommGroup M] [Module k M] (T X : Module.End k M)
    (h : Commute T X) (p : List k) : Commute (hor T p) X := by
  induction p with
  | nil => exact Commute.zero_left X
  | cons c cs ih =>
    exact Commute.add_left ((Commute.one_left X).smul_left c) (h.mul_left ih)
theorem hor_inter {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (A : Module.End k N) (B : Module.End k M) (d : M →ₗ[k] N) (h : ∀ y, A (d y) = d (B y))
    (p : List k) : ∀ x, hor A p (d x) = d (hor B p x) := by
  induction p with
  | nil => intro x; simp [hor]
  | cons c cs ih =>
    intro x
    simp only [hor, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      Module.End.mul_apply, ih, h, map_add, map_smul]
theorem pow_inter {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (A : Module.End k N) (B : Module.End k M) (d : M →ₗ[k] N) (h : ∀ y, A (d y) = d (B y))
    (m : ℕ) : ∀ x, (A ^ m) (d x) = d ((B ^ m) x) := by
  induction m with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, h]
end bridge
section basics
variable {k : Type} [Field k]
theorem vs_add_neg (V : VecSpace k) (x : V.carrier) : V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.neg_add_cancel]
def ofModule (M : Type) [AddCommGroup M] [Module k M] : VecSpace k where
  carrier := M
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := fun a => one_smul _ a
def mkLin {V W : VecSpace k} (f : V.carrier → W.carrier)
    (h1 : ∀ a b, f (V.add a b) = W.add (f a) (f b))
    (h2 : ∀ c a, f (V.smul c a) = W.smul c (f a)) : LinMap V W := ⟨f, h1, h2⟩
theorem ev_one {V : VecSpace k} (z : LinMap V V) (x : V.carrier) :
    (linEvalPoly z [1]).fn x = x := by
  show V.add (V.smul 1 x) (z.fn V.zero) = x
  rw [V.one_smul, lin_zero, V.add_zero]
end basics
theorem part2 {k : Type} [Field k] (g : LieAlg k) (M : LieMod g) (x y : g.space.carrier)
    (m : M.space.carrier) :
    M.space.add
      (M.space.add (M.act x (M.act y m)) (M.space.neg (M.act y (M.act x m))))
      (M.space.neg (M.act (g.bracket x y) m)) = M.space.zero := by
  rw [M.act_bracket]
  exact vs_add_neg M.space _
section part3
variable {k : Type} [Field k]
structure Stage (P Q : AugChainComplex k) (r : ℕ) where
  a : LinMap (P.C r) (Q.C r)
  b : LinMap (P.C (r + 1)) (Q.C (r + 1))
  h : ∀ x, (Q.d r).fn (b.fn x) = a.fn ((P.d r).fn x)
noncomputable def stages (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q)
    (φ : LinMap P.V Q.V) : ∀ r, Stage P Q r
  | 0 =>
    let f0 := L.lift_aug (linComp φ P.aug)
    let f1 := L.lift_d0 1 (linComp f0.1 (P.d 0)) (by
      intro x
      show Q.aug.fn (f0.1.fn ((P.d 0).fn x)) = Q.V.zero
      rw [f0.2]
      show φ.fn (P.aug.fn ((P.d 0).fn x)) = Q.V.zero
      rw [P.aug_d, lin_zero])
    ⟨f0.1, f1.1, f1.2⟩
  | r + 1 =>
    let s := stages P Q L φ r
    let f := L.lift_d_succ (r + 2) r (linComp s.b (P.d (r + 1))) (by
      intro x
      show (Q.d r).fn (s.b.fn ((P.d (r + 1)).fn x)) = (Q.C r).zero
      rw [s.h, P.d_sq, lin_zero])
    ⟨s.b, f.1, f.2⟩
theorem stages_zero_aug (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q)
    (φ : LinMap P.V Q.V) (x : (P.C 0).carrier) :
    Q.aug.fn ((stages P Q L φ 0).a.fn x) = φ.fn (P.aug.fn x) :=
  (L.lift_aug (linComp φ P.aug)).2 x
noncomputable def liftChain (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q)
    (φ : LinMap P.V Q.V) : ChainMap P Q where
  f := fun n => (stages P Q L φ n).a
  comm_d := fun n x => by
    show (stages P Q L φ n).a.fn ((P.d n).fn x) = (Q.d n).fn ((stages P Q L φ n).b.fn x)
    exact ((stages P Q L φ n).h x).symm
  fV := φ
  comm_aug := fun x => (stages_zero_aug P Q L φ x).symm
structure HStage (P Q : AugChainComplex k) (f g : ChainMap P Q) (n : ℕ) where
  s : LinMap (P.C n) (Q.C (n + 1))
  s' : LinMap (P.C (n + 1)) (Q.C (n + 2))
  hs' : ∀ x, (Q.C (n + 1)).add ((Q.d (n + 1)).fn (s'.fn x)) (s.fn ((P.d n).fn x)) =
    (Q.C (n + 1)).add ((f.f (n + 1)).fn x) ((Q.C (n + 1)).neg ((g.f (n + 1)).fn x))
theorem chain_sub_d (P Q : AugChainComplex k) (f g : ChainMap P Q) (n : ℕ)
    (x : (P.C (n + 1)).carrier) :
    (Q.d n).fn ((Q.C (n + 1)).add ((f.f (n + 1)).fn x) ((Q.C (n + 1)).neg ((g.f (n + 1)).fn x))) =
      (Q.C n).add ((f.f n).fn ((P.d n).fn x)) ((Q.C n).neg ((g.f n).fn ((P.d n).fn x))) := by
  have e := (toL (Q.d n)).map_sub ((f.f (n + 1)).fn x) ((g.f (n + 1)).fn x)
  simp only [toL_apply] at e
  rw [f.comm_d, g.comm_d]
  exact e
noncomputable def hs0 (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q)
    (f g : ChainMap P Q) (hfg : ∀ v, f.fV.fn v = g.fV.fn v) :
    Σ' h : LinMap (P.C 0) (Q.C 1), ∀ x, (Q.d 0).fn (h.fn x) = (linSub (f.f 0) (g.f 0)).fn x :=
  L.lift_d0 0 (linSub (f.f 0) (g.f 0)) (by
      intro x
      show Q.aug.fn ((Q.C 0).add ((f.f 0).fn x) ((Q.C 0).neg ((g.f 0).fn x))) = Q.V.zero
      have e := (toL Q.aug).map_sub ((f.f 0).fn x) ((g.f 0).fn x)
      simp only [toL_apply] at e
      have e2 : Q.aug.fn ((f.f 0).fn x) = Q.aug.fn ((g.f 0).fn x) := by
        rw [← f.comm_aug, ← g.comm_aug, hfg]
      show Q.aug.fn ((f.f 0).fn x - (g.f 0).fn x) = 0
      rw [e, e2, sub_self])
noncomputable def hstages (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q)
    (f g : ChainMap P Q) (hfg : ∀ v, f.fV.fn v = g.fV.fn v) : ∀ n, HStage P Q f g n
  | 0 =>
    let s0 := hs0 P Q L f g hfg
    let g1 := linSub (linSub (f.f 1) (g.f 1)) (linComp s0.1 (P.d 0))
    let s1 := L.lift_d_succ 1 0 g1 (by
      intro x
      show (Q.d 0).fn ((f.f 1).fn x - (g.f 1).fn x - s0.1.fn ((P.d 0).fn x)) = 0
      have e := (toL (Q.d 0)).map_sub ((f.f 1).fn x - (g.f 1).fn x) (s0.1.fn ((P.d 0).fn x))
      simp only [toL_apply] at e
      rw [e, s0.2]
      have e2 := chain_sub_d P Q f g 0 x
      show (Q.d 0).fn ((f.f 1).fn x - (g.f 1).fn x) -
        ((f.f 0).fn ((P.d 0).fn x) - (g.f 0).fn ((P.d 0).fn x)) = 0
      have e3 : (Q.d 0).fn ((f.f 1).fn x - (g.f 1).fn x) =
          (f.f 0).fn ((P.d 0).fn x) - (g.f 0).fn ((P.d 0).fn x) := e2
      rw [e3, sub_self])
    { s := s0.1
      s' := s1.1
      hs' := fun x => by
        have h := s1.2 x
        show (Q.d 1).fn (s1.1.fn x) + s0.1.fn ((P.d 0).fn x) = (f.f 1).fn x - (g.f 1).fn x
        have h' : (Q.d 1).fn (s1.1.fn x) =
            (f.f 1).fn x - (g.f 1).fn x - s0.1.fn ((P.d 0).fn x) := h
        rw [h', sub_add_cancel] }
  | n + 1 =>
    let st := hstages P Q L f g hfg n
    let gn := linSub (linSub (f.f (n + 2)) (g.f (n + 2))) (linComp st.s' (P.d (n + 1)))
    let sn := L.lift_d_succ (n + 2) (n + 1) gn (by
      intro x
      show (Q.d (n + 1)).fn ((f.f (n + 2)).fn x - (g.f (n + 2)).fn x -
        st.s'.fn ((P.d (n + 1)).fn x)) = 0
      have e := (toL (Q.d (n + 1))).map_sub ((f.f (n + 2)).fn x - (g.f (n + 2)).fn x)
        (st.s'.fn ((P.d (n + 1)).fn x))
      simp only [toL_apply] at e
      rw [e]
      have h1 := st.hs' ((P.d (n + 1)).fn x)
      rw [P.d_sq, lin_zero, (Q.C (n + 1)).add_zero] at h1
      have e2 := chain_sub_d P Q f g (n + 1) x
      have e3 : (Q.d (n + 1)).fn ((f.f (n + 2)).fn x - (g.f (n + 2)).fn x) =
          (f.f (n + 1)).fn ((P.d (n + 1)).fn x) - (g.f (n + 1)).fn ((P.d (n + 1)).fn x) := e2
      have h1' : (Q.d (n + 1)).fn (st.s'.fn ((P.d (n + 1)).fn x)) =
          (f.f (n + 1)).fn ((P.d (n + 1)).fn x) - (g.f (n + 1)).fn ((P.d (n + 1)).fn x) := h1
      rw [e3, h1', sub_self])
    { s := st.s'
      s' := sn.1
      hs' := fun x => by
        have h := sn.2 x
        show (Q.d (n + 2)).fn (sn.1.fn x) + st.s'.fn ((P.d (n + 1)).fn x) =
          (f.f (n + 2)).fn x - (g.f (n + 2)).fn x
        have h' : (Q.d (n + 2)).fn (sn.1.fn x) =
            (f.f (n + 2)).fn x - (g.f (n + 2)).fn x - st.s'.fn ((P.d (n + 1)).fn x) := h
        rw [h', sub_add_cancel] }
theorem hstages_s_succ (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q)
    (f g : ChainMap P Q) (hfg : ∀ v, f.fV.fn v = g.fV.fn v) (n : ℕ) :
    (hstages P Q L f g hfg (n + 1)).s = (hstages P Q L f g hfg n).s' := rfl
end part3
section part1
variable {k : Type} [Field k] (C : AugChainComplex k) (S : CentralSplittingData C)
def Zm (n : ℕ) : Module.End k (C.C n).carrier := toL (S.z n)
def Wm (n : ℕ) : Module.End k (C.C n).carrier := (Zm C S n - S.chi • 1) ^ S.m
def Pm (n : ℕ) : Module.End k (C.C n).carrier := hor (Zm C S n) S.b * hor (Zm C S n) S.q
def Rm (n : ℕ) : Module.End k (C.C n).carrier := hor (Zm C S n) S.a * Wm C S n
def Dm (n : ℕ) : (C.C (n + 1)).carrier →ₗ[k] (C.C n).carrier := toL (C.d n)
def Am : (C.C 0).carrier →ₗ[k] C.V.carrier := toL C.aug
theorem W_eq (n : ℕ) : toL (linPow (linSub (S.z n) (linSmul S.chi (linId (C.C n)))) S.m) =
    Wm C S n := by
  rw [toL_pow, toL_sub, toL_smul, toL_id, ← Module.End.one_eq_id]
  rfl
theorem P_eq (n : ℕ) : toL (linComp (linEvalPoly (S.z n) S.b) (linEvalPoly (S.z n) S.q)) =
    Pm C S n := by
  rw [toL_comp, toL_eval, toL_eval, ← Module.End.mul_eq_comp]
  rfl
theorem Q_eq (n : ℕ) : toL (linEvalPoly (S.z n) S.q) = hor (Zm C S n) S.q := toL_eval _ _
theorem bez (n : ℕ) : Rm C S n + Pm C S n = 1 := by
  apply LinearMap.ext
  intro x
  have h := S.bezout n x
  have e : toL (linAdd (linComp (linEvalPoly (S.z n) S.a)
      (linPow (linSub (S.z n) (linSmul S.chi (linId (C.C n)))) S.m))
      (linComp (linEvalPoly (S.z n) S.b) (linEvalPoly (S.z n) S.q))) = Rm C S n + Pm C S n := by
    rw [toL_add, P_eq, toL_comp, W_eq, toL_eval, ← Module.End.mul_eq_comp]
    rfl
  rw [← e]
  exact h
theorem ann (n : ℕ) : Wm C S n * hor (Zm C S n) S.q = 0 := by
  apply LinearMap.ext
  intro x
  have h := S.annihil n x
  have e : toL (linComp (linPow (linSub (S.z n) (linSmul S.chi (linId (C.C n)))) S.m)
      (linEvalPoly (S.z n) S.q)) = Wm C S n * hor (Zm C S n) S.q := by
    rw [toL_comp, W_eq, toL_eval, ← Module.End.mul_eq_comp]
    rfl
  rw [← e]
  exact h
theorem cZ (n : ℕ) (p : List k) : Commute (Zm C S n) (hor (Zm C S n) p) :=
  (hor_comm _ _ (Commute.refl _) p).symm
theorem cHH (n : ℕ) (p r : List k) : Commute (hor (Zm C S n) p) (hor (Zm C S n) r) :=
  hor_comm _ _ (cZ C S n r) p
theorem cHW (n : ℕ) (p : List k) : Commute (hor (Zm C S n) p) (Wm C S n) := by
  apply hor_comm
  unfold Wm
  apply Commute.pow_right
  exact (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)
theorem PR (n : ℕ) : Pm C S n * Rm C S n = 0 := by
  unfold Pm Rm
  calc hor (Zm C S n) S.b * hor (Zm C S n) S.q * (hor (Zm C S n) S.a * Wm C S n)
      = hor (Zm C S n) S.b * ((hor (Zm C S n) S.q * hor (Zm C S n) S.a) * Wm C S n) := by
        simp only [mul_assoc]
    _ = hor (Zm C S n) S.b * ((hor (Zm C S n) S.a * hor (Zm C S n) S.q) * Wm C S n) := by
        rw [(cHH C S n S.q S.a).eq]
    _ = hor (Zm C S n) S.b * (hor (Zm C S n) S.a * (Wm C S n * hor (Zm C S n) S.q)) := by
        rw [mul_assoc (hor (Zm C S n) S.a), (cHW C S n S.q).eq]
    _ = 0 := by rw [ann]; simp
theorem RP (n : ℕ) : Rm C S n * Pm C S n = 0 := by
  unfold Pm Rm
  calc hor (Zm C S n) S.a * Wm C S n * (hor (Zm C S n) S.b * hor (Zm C S n) S.q)
      = hor (Zm C S n) S.a * ((Wm C S n * hor (Zm C S n) S.b) * hor (Zm C S n) S.q) := by
        simp only [mul_assoc]
    _ = hor (Zm C S n) S.a * ((hor (Zm C S n) S.b * Wm C S n) * hor (Zm C S n) S.q) := by
        rw [(cHW C S n S.b).eq]
    _ = hor (Zm C S n) S.a * (hor (Zm C S n) S.b * (Wm C S n * hor (Zm C S n) S.q)) := by
        simp only [mul_assoc]
    _ = 0 := by rw [ann]; simp
theorem WP (n : ℕ) : Wm C S n * Pm C S n = 0 := by
  unfold Pm
  rw [← mul_assoc, ← (cHW C S n S.b).eq, mul_assoc, ann, mul_zero]
theorem QR (n : ℕ) : hor (Zm C S n) S.q * Rm C S n = 0 := by
  unfold Rm
  rw [← mul_assoc, (cHH C S n S.q S.a).eq, mul_assoc, (cHW C S n S.q).eq, ann, mul_zero]
theorem PP (n : ℕ) (x : (C.C n).carrier) : Pm C S n (Pm C S n x) = Pm C S n x := by
  have h := congrArg (fun T => (Pm C S n * T) x) (bez C S n)
  simp only [mul_add, PR, zero_add, mul_one, LinearMap.add_apply, Module.End.mul_apply] at h
  exact h
theorem RR (n : ℕ) (x : (C.C n).carrier) : Rm C S n (Rm C S n x) = Rm C S n x := by
  have h := congrArg (fun T => (Rm C S n * T) x) (bez C S n)
  simp only [mul_add, RP, add_zero, mul_one, LinearMap.add_apply, Module.End.mul_apply] at h
  exact h
theorem RPx (n : ℕ) (x : (C.C n).carrier) : Rm C S n (Pm C S n x) = 0 := by
  have := congrArg (fun T => T x) (RP C S n)
  exact this
theorem PRx (n : ℕ) (x : (C.C n).carrier) : Pm C S n (Rm C S n x) = 0 := by
  have := congrArg (fun T => T x) (PR C S n)
  exact this
theorem RPsum (n : ℕ) (x : (C.C n).carrier) : Pm C S n x + Rm C S n x = x := by
  have := congrArg (fun T => T x) (bez C S n)
  simp only [LinearMap.add_apply, Module.End.one_apply] at this
  rw [add_comm]
  exact this
theorem memP (n : ℕ) (x : (C.C n).carrier) : x ∈ LinearMap.range (Pm C S n) ↔ Pm C S n x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact PP C S n y
  · intro h
    exact ⟨x, h⟩
theorem memR (n : ℕ) (x : (C.C n).carrier) : x ∈ LinearMap.range (Rm C S n) ↔ Rm C S n x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact RR C S n y
  · intro h
    exact ⟨x, h⟩
theorem ZD (n : ℕ) (y : (C.C (n + 1)).carrier) : Zm C S n (Dm C n y) = Dm C n (Zm C S (n + 1) y) :=
  S.comm_d n y
theorem WD (n : ℕ) (y : (C.C (n + 1)).carrier) : Wm C S n (Dm C n y) = Dm C n (Wm C S (n + 1) y) := by
  unfold Wm
  apply pow_inter
  intro z
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, ZD]
theorem PD (n : ℕ) (y : (C.C (n + 1)).carrier) : Pm C S n (Dm C n y) = Dm C n (Pm C S (n + 1) y) := by
  unfold Pm
  rw [Module.End.mul_apply, Module.End.mul_apply, hor_inter _ _ _ (ZD C S n),
    hor_inter _ _ _ (ZD C S n)]
theorem RD (n : ℕ) (y : (C.C (n + 1)).carrier) : Rm C S n (Dm C n y) = Dm C n (Rm C S (n + 1) y) := by
  unfold Rm
  rw [Module.End.mul_apply, Module.End.mul_apply, WD, hor_inter _ _ _ (ZD C S n)]
theorem AW (x : (C.C 0).carrier) : Am C (Wm C S 0 x) = 0 := by
  unfold Wm
  obtain ⟨m', hm'⟩ : ∃ m', S.m = m' + 1 := ⟨S.m - 1, by have := S.hm; omega⟩
  rw [hm', pow_succ', Module.End.mul_apply]
  generalize ((Zm C S 0 - S.chi • 1) ^ m') x = y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
  have h : Am C (Zm C S 0 y) = S.chi • Am C y := S.comm_aug y
  rw [h, sub_self]
theorem AR (x : (C.C 0).carrier) : Am C (Rm C S 0 x) = 0 := by
  have e : Rm C S 0 = Wm C S 0 * hor (Zm C S 0) S.a := by
    unfold Rm
    exact (cHW C S 0 S.a).eq
  rw [e, Module.End.mul_apply, AW]
theorem AP (x : (C.C 0).carrier) : Am C (Pm C S 0 x) = Am C x := by
  have h := congrArg (Am C) (RPsum C S 0 x)
  rw [map_add, AR, add_zero] at h
  exact h
abbrev BS (n : ℕ) : Submodule k (C.C n).carrier := LinearMap.range (Pm C S n)
abbrev AS (n : ℕ) : Submodule k (C.C n).carrier := LinearMap.range (Rm C S n)
def rA (n : ℕ) (x : (C.C n).carrier) : AS C S n := ⟨Rm C S n x, LinearMap.mem_range_self _ _⟩
def pB (n : ℕ) (x : (C.C n).carrier) : BS C S n := ⟨Pm C S n x, LinearMap.mem_range_self _ _⟩
def Bcx : AugChainComplex k where
  C := fun n => ofModule (BS C S n)
  d := fun n => mkLin (V := ofModule (BS C S (n + 1))) (W := ofModule (BS C S n))
    (fun (x : BS C S (n + 1)) => (⟨Dm C n x.1, (memP C S n _).2 (by rw [PD, (memP C S (n + 1) _).1 x.2])⟩ : BS C S n))
    (fun (a b : BS C S (n + 1)) => Subtype.ext (map_add (Dm C n) a.1 b.1))
    (fun c (a : BS C S (n + 1)) => Subtype.ext (map_smul (Dm C n) c a.1))
  d_sq := fun n (x : BS C S (n + 2)) => Subtype.ext (C.d_sq n x.1)
  V := C.V
  aug := mkLin (V := ofModule (BS C S 0)) (W := C.V) (fun (x : BS C S 0) => Am C x.1)
    (fun (a b : BS C S 0) => map_add (Am C) a.1 b.1) (fun c (a : BS C S 0) => map_smul (Am C) c a.1)
  aug_d := fun (x : BS C S 1) => C.aug_d x.1
def Acx : AugChainComplex k where
  C := fun n => ofModule (AS C S n)
  d := fun n => mkLin (V := ofModule (AS C S (n + 1))) (W := ofModule (AS C S n))
    (fun (x : AS C S (n + 1)) => (⟨Dm C n x.1, (memR C S n _).2 (by rw [RD, (memR C S (n + 1) _).1 x.2])⟩ : AS C S n))
    (fun (a b : AS C S (n + 1)) => Subtype.ext (map_add (Dm C n) a.1 b.1))
    (fun c (a : AS C S (n + 1)) => Subtype.ext (map_smul (Dm C n) c a.1))
  d_sq := fun n (x : AS C S (n + 2)) => Subtype.ext (C.d_sq n x.1)
  V := C.V
  aug := linZero _ _
  aug_d := fun x => rfl
def inclB : ChainMap (Bcx C S) C where
  f := fun n => mkLin (V := ofModule (BS C S n)) (W := C.C n) (fun (x : BS C S n) => x.1)
    (fun a b => rfl) (fun c a => rfl)
  comm_d := fun n x => rfl
  fV := linId _
  comm_aug := fun x => rfl
def projB : ChainMap C (Bcx C S) where
  f := fun n => mkLin (V := C.C n) (W := ofModule (BS C S n))
    (fun x => (pB C S n x))
    (fun a b => Subtype.ext (map_add (Pm C S n) a b)) (fun c a => Subtype.ext (map_smul (Pm C S n) c a))
  comm_d := fun n x => Subtype.ext (PD C S n x)
  fV := linId _
  comm_aug := fun x => (AP C S x).symm
def inclA : ChainMap (Acx C S) C where
  f := fun n => mkLin (V := ofModule (AS C S n)) (W := C.C n) (fun (x : AS C S n) => x.1)
    (fun a b => rfl) (fun c a => rfl)
  comm_d := fun n x => rfl
  fV := linId _
  comm_aug := fun (x : AS C S 0) => by
    show C.V.zero = Am C x.1
    obtain ⟨y, hy⟩ := x.2
    rw [← hy, AR]
    rfl
def projA : ChainMap C (Acx C S) where
  f := fun n => mkLin (V := C.C n) (W := ofModule (AS C S n))
    (fun x => (rA C S n x))
    (fun a b => Subtype.ext (map_add (Rm C S n) a b)) (fun c a => Subtype.ext (map_smul (Rm C S n) c a))
  comm_d := fun n x => Subtype.ext (RD C S n x)
  fV := linZero _ _
  comm_aug := fun x => rfl
def hhom (hA : ∀ n, LinMap ((Acx C S).C n) ((Acx C S).C (n + 1))) (n : ℕ) :
    LinMap (C.C n) (C.C (n + 1)) :=
  mkLin (V := C.C n) (W := C.C (n + 1)) (fun x => Subtype.val ((hA n).fn (rA C S n x)))
    (fun a b => (congrArg (fun z => Subtype.val ((hA n).fn z))
      (Subtype.ext (map_add (Rm C S n) a b) : rA C S n ((C.C n).add a b) =
        ((Acx C S).C n).add (rA C S n a) (rA C S n b))).trans
      (congrArg Subtype.val ((hA n).map_add _ _)))
    (fun c a => (congrArg (fun z => Subtype.val ((hA n).fn z))
      (Subtype.ext (map_smul (Rm C S n) c a) : rA C S n ((C.C n).smul c a) =
        ((Acx C S).C n).smul c (rA C S n a))).trans
      (congrArg Subtype.val ((hA n).map_smul _ _)))
end part1
section part4
open Polynomial
variable (k : Type) [Field k]
def brk (x y : k × k × k) : k × k × k :=
  (2 * (x.2.1 * y.1 - x.1 * y.2.1), x.1 * y.2.2 - x.2.2 * y.1, 2 * (x.2.2 * y.2.1 - x.2.1 * y.2.2))
def sl2 : LieAlg k where
  space := ofModule (k × k × k)
  bracket := brk k
  bracket_add_left := fun (a b c : k × k × k) => by
    show brk k (a + b) c = brk k a c + brk k b c
    simp only [brk, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  bracket_add_right := fun (a b c : k × k × k) => by
    show brk k a (b + c) = brk k a b + brk k a c
    simp only [brk, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  bracket_smul_left := fun c (a b : k × k × k) => by
    show brk k (c • a) b = c • brk k a b
    simp only [brk, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  bracket_smul_right := fun c (a b : k × k × k) => by
    show brk k a (c • b) = c • brk k a b
    simp only [brk, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  bracket_self := fun (a : k × k × k) => by
    show brk k a a = ((0 : k), (0 : k), (0 : k))
    simp only [brk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  jacobi := fun (a b c : k × k × k) => by
    show brk k a (brk k b c) + brk k b (brk k c a) + brk k c (brk k a b) = ((0 : k), (0 : k), (0 : k))
    simp only [brk, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
variable {k}
def actF {M : Type} [AddCommGroup M] [Module k M] (E H F : M →ₗ[k] M) (x : k × k × k) (v : M) : M :=
  x.1 • E v + x.2.1 • H v + x.2.2 • F v
theorem aF_al {M : Type} [AddCommGroup M] [Module k M] (E H F : M →ₗ[k] M) (x y : k × k × k)
    (v : M) : actF E H F (x + y) v = actF E H F x v + actF E H F y v := by
  simp only [actF, Prod.fst_add, Prod.snd_add, add_smul]
  abel
theorem aF_ar {M : Type} [AddCommGroup M] [Module k M] (E H F : M →ₗ[k] M) (x : k × k × k)
    (u v : M) : actF E H F x (u + v) = actF E H F x u + actF E H F x v := by
  simp only [actF, map_add, smul_add]
  abel
theorem aF_sl {M : Type} [AddCommGroup M] [Module k M] (E H F : M →ₗ[k] M) (c : k)
    (x : k × k × k) (v : M) : actF E H F (c • x) v = c • actF E H F x v := by
  simp only [actF, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add]
theorem aF_sr {M : Type} [AddCommGroup M] [Module k M] (E H F : M →ₗ[k] M) (c : k)
    (x : k × k × k) (v : M) : actF E H F x (c • v) = c • actF E H F x v := by
  simp only [actF, map_smul, smul_add]
  rw [smul_comm x.1 c, smul_comm x.2.1 c, smul_comm x.2.2 c]
theorem aF_br {M : Type} [AddCommGroup M] [Module k M] (E H F : M →ₗ[k] M)
    (hHE : ∀ v, H (E v) = E (H v) + E v + E v) (hHF : ∀ v, H (F v) = F (H v) - F v - F v)
    (hEF : ∀ v, E (F v) = F (E v) + H v) (x y : k × k × k) (v : M) :
    actF E H F (brk k x y) v = actF E H F x (actF E H F y v) + -(actF E H F y (actF E H F x v)) := by
  simp only [actF, brk, map_add, map_smul, hHE, hHF, hEF]
  module
def mkMod (M : Type) [AddCommGroup M] [Module k M] (E H F : M →ₗ[k] M)
    (hHE : ∀ v, H (E v) = E (H v) + E v + E v)
    (hHF : ∀ v, H (F v) = F (H v) - F v - F v)
    (hEF : ∀ v, E (F v) = F (E v) + H v) : LieMod (sl2 k) where
  space := ofModule M
  act := actF (M := M) E H F
  act_add_left := aF_al (M := M) E H F
  act_add_right := aF_ar (M := M) E H F
  act_smul_left := aF_sl (M := M) E H F
  act_smul_right := aF_sr (M := M) E H F
  act_bracket := aF_br (M := M) E H F hHE hHF hEF
def E2 : k × k →ₗ[k] k × k where
  toFun := fun p => (p.2, 0)
  map_add' := fun p q => by ext <;> simp
  map_smul' := fun c p => by ext <;> simp
def H2 : k × k →ₗ[k] k × k where
  toFun := fun p => (p.1, -p.2)
  map_add' := fun p q => by ext <;> simp [add_comm]
  map_smul' := fun c p => by ext <;> simp
def F2 : k × k →ₗ[k] k × k where
  toFun := fun p => (0, p.1)
  map_add' := fun p q => by ext <;> simp
  map_smul' := fun c p => by ext <;> simp
theorem rel2 : (∀ v, H2 (E2 v) = E2 (H2 v) + E2 v + E2 (k := k) v) ∧
    (∀ v, H2 (F2 v) = F2 (H2 v) - F2 v - F2 (k := k) v) ∧
    (∀ v, E2 (F2 v) = F2 (E2 v) + H2 (k := k) v) := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩ <;> obtain ⟨a, b⟩ := v <;>
    simp only [E2, H2, F2, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, Prod.mk_sub_mk,
      Prod.mk.injEq] <;> refine ⟨?_, ?_⟩ <;> ring
def V1 : LieMod (sl2 k) := mkMod (k × k) E2 H2 F2 rel2.1 rel2.2.1 rel2.2.2
def E4 : (k × k) × (k × k) →ₗ[k] (k × k) × (k × k) := E2.prodMap E2
def H4 : (k × k) × (k × k) →ₗ[k] (k × k) × (k × k) := H2.prodMap H2
def F4 : (k × k) × (k × k) →ₗ[k] (k × k) × (k × k) := F2.prodMap F2
def M1 : LieMod (sl2 k) :=
  mkMod ((k × k) × (k × k)) E4 H4 F4
    (fun v => by
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := v
      simp only [E4, H4, F4, LinearMap.prodMap_apply, E2, H2, F2, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring)
    (fun v => by
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := v
      simp only [E4, H4, F4, LinearMap.prodMap_apply, E2, H2, F2, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring)
    (fun v => by
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := v
      simp only [E4, H4, F4, LinearMap.prodMap_apply, E2, H2, F2, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring)
noncomputable def Fm : k[X] →ₗ[k] k[X] := LinearMap.mulLeft k X
noncomputable def Th : k[X] →ₗ[k] k[X] := (LinearMap.mulLeft k X).comp derivative
noncomputable def Hm : k[X] →ₗ[k] k[X] := -LinearMap.id - Th - Th
noncomputable def Em : k[X] →ₗ[k] k[X] := -(derivative.comp Th)
theorem relm : (∀ v, Hm (Em v) = Em (Hm v) + Em v + Em (k := k) v) ∧
    (∀ v, Hm (Fm v) = Fm (Hm v) - Fm v - Fm (k := k) v) ∧
    (∀ v, Em (Fm v) = Fm (Em v) + Hm (k := k) v) := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩ <;>
    simp only [Em, Hm, Fm, Th, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, map_add, map_sub, map_neg, derivative_mul,
      derivative_X, derivative_neg, derivative_sub,
      derivative_add, one_mul] <;> ring
theorem casm (v : k[X]) : actF Em Hm Fm ((0 : k), (1 : k), (0 : k)) (actF Em Hm Fm ((0 : k), (1 : k), (0 : k)) v) +
    (1 + 1 : k) • actF Em Hm Fm ((0 : k), (1 : k), (0 : k)) v + ((1 + 1) * (1 + 1) : k) •
    actF Em Hm Fm ((0 : k), (0 : k), (1 : k)) (actF Em Hm Fm ((1 : k), (0 : k), (0 : k)) v) = -v := by
  simp only [actF, zero_smul, one_smul, zero_add, add_zero]
  have hH : ∀ p : k[X], Hm p = -p - X * derivative p - X * derivative p := fun p => rfl
  have hE : ∀ p : k[X], Em p = -(derivative (X * derivative p)) := fun p => rfl
  have hF : ∀ p : k[X], Fm p = X * p := fun p => rfl
  rw [hH, hH, hE, hF]
  simp only [map_sub, map_neg, derivative_mul, derivative_X, one_mul, mul_smul, add_smul, one_smul,
    smul_neg, smul_sub, smul_add]
  ring
noncomputable def Mm1 : LieMod (sl2 k) := mkMod (k[X]) Em Hm Fm relm.1 relm.2.1 relm.2.2
def zeroVS : VecSpace k := ofModule PUnit
def tc (X0 X1 : VecSpace k) : ℕ → VecSpace k
  | 0 => X0
  | 1 => X1
  | _ + 2 => zeroVS
def tcd (X0 X1 : VecSpace k) (d0 : LinMap X1 X0) : ∀ n, LinMap (tc X0 X1 (n + 1)) (tc X0 X1 n)
  | 0 => d0
  | n + 1 => linZero _ _
def TC (X0 X1 V : VecSpace k) (d0 : LinMap X1 X0) (aug : LinMap X0 V)
    (h : ∀ x, aug.fn (d0.fn x) = V.zero) : AugChainComplex k where
  C := tc X0 X1
  d := tcd X0 X1 d0
  d_sq := fun n x => by
    cases n with
    | zero => exact lin_zero d0
    | succ n => rfl
  V := V
  aug := aug
  aug_d := h
def idChain (C : AugChainComplex k) : ChainMap C C where
  f := fun n => linId _
  comm_d := fun n x => rfl
  fV := linId _
  comm_aug := fun x => rfl
end part4
end D266b
open D266b OMA.S_mo_487159 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_487159.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  intro k _ C S
  refine ⟨Bcx C S, Acx C S, inclB C S, projB C S, inclA C S, projA C S, rfl, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n (x : BS C S n)
    exact Subtype.ext ((memP C S n _).1 x.2)
  · intro n (x : AS C S n)
    exact Subtype.ext ((memR C S n _).1 x.2)
  · intro n (x : BS C S n)
    apply Subtype.ext
    show Rm C S n x.1 = 0
    obtain ⟨y, hy⟩ := x.2
    rw [← hy, RPx]
  · intro n (x : AS C S n)
    apply Subtype.ext
    show Pm C S n x.1 = 0
    obtain ⟨y, hy⟩ := x.2
    rw [← hy, PRx]
  · intro n x
    exact RPsum C S n x
  · intro n x
    show Pm C S n x = _
    rw [← P_eq]
    rfl
  · intro n (x : BS C S n)
    obtain ⟨y, hy⟩ := x.2
    refine (congrArg (fun T => T x.1) (W_eq C S n) : toL _ x.1 = Wm C S n x.1).trans ?_
    rw [← hy, ← Module.End.mul_apply, WP] <;> exact LinearMap.zero_apply _
  · intro n (x : AS C S n)
    obtain ⟨y, hy⟩ := x.2
    refine (congrArg (fun T => T x.1) (Q_eq C S n) : toL _ x.1 = hor (Zm C S n) S.q x.1).trans ?_
    rw [← hy, ← Module.End.mul_apply, QR] <;> exact LinearMap.zero_apply _
  · intro x
    exact AP C S x
  · intro (x : AS C S 0)
    show Am C x.1 = 0
    obtain ⟨y, hy⟩ := x.2
    rw [← hy, AR]
  · rintro ⟨e1, e2, e3⟩
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro v
      obtain ⟨x, hx⟩ := e1 v
      exact ⟨(pB C S 0 x), (AP C S x).trans hx⟩
    · intro (x : BS C S 0) hx
      obtain ⟨y, hy⟩ := e2 x.1 hx
      refine ⟨(pB C S 1 y), Subtype.ext ?_⟩
      show Dm C 0 (Pm C S 1 y) = x.1
      rw [← PD]
      have hy' : Dm C 0 y = x.1 := hy
      rw [hy', (memP C S 0 _).1 x.2]
    · intro n (x : BS C S (n + 1)) hx
      have hx' : Dm C n x.1 = 0 := congrArg Subtype.val hx
      obtain ⟨y, hy⟩ := e3 n x.1 hx'
      refine ⟨(pB C S (n + 2) y), Subtype.ext ?_⟩
      show Dm C (n + 1) (Pm C S (n + 2) y) = x.1
      rw [← PD]
      have hy' : Dm C (n + 1) y = x.1 := hy
      rw [hy', (memP C S (n + 1) _).1 x.2]
    · intro (x : AS C S 0)
      have hx : Am C x.1 = 0 := by
        obtain ⟨y, hy⟩ := x.2
        rw [← hy, AR]
      obtain ⟨y, hy⟩ := e2 x.1 hx
      refine ⟨(rA C S 1 y), Subtype.ext ?_⟩
      show Dm C 0 (Rm C S 1 y) = x.1
      rw [← RD]
      have hy' : Dm C 0 y = x.1 := hy
      rw [hy', (memR C S 0 _).1 x.2]
    · intro n (x : AS C S (n + 1)) hx
      have hx' : Dm C n x.1 = 0 := congrArg Subtype.val hx
      obtain ⟨y, hy⟩ := e3 n x.1 hx'
      refine ⟨(rA C S (n + 2) y), Subtype.ext ?_⟩
      show Dm C (n + 1) (Rm C S (n + 2) y) = x.1
      rw [← RD]
      have hy' : Dm C (n + 1) y = x.1 := hy
      rw [hy', (memR C S (n + 1) _).1 x.2]
  · intro hA h0 hs
    let hh := hhom C S hA
    refine ⟨⟨inclB C S, projB C S, hh, ?_, ?_, ?_, ?_, ?_⟩, fun n x => rfl, fun n x => rfl⟩
    · intro n (x : BS C S n)
      exact Subtype.ext ((memP C S n _).1 x.2)
    · intro x
      have h := congrArg Subtype.val (h0 (rA C S 0 x))
      show x + -(Pm C S 0 x) = Dm C 0 (Subtype.val ((hA 0).fn (rA C S 0 x)))
      have h' : Dm C 0 (Subtype.val ((hA 0).fn (rA C S 0 x))) = Rm C S 0 x := h
      rw [h', ← sub_eq_add_neg, sub_eq_iff_eq_add, add_comm]
      exact (RPsum C S 0 x).symm
    · intro n x
      have h := congrArg Subtype.val (hs n (rA C S (n + 1) x))
      have e : ((Acx C S).d n).fn (rA C S (n + 1) x) =
          (rA C S n (Dm C n x)) := Subtype.ext (RD C S n x).symm
      show x + -(Pm C S (n + 1) x) =
        Dm C (n + 1) (Subtype.val ((hA (n + 1)).fn (rA C S (n + 1) x))) +
          (Subtype.val ((hA n).fn (rA C S n (Dm C n x))))
      have h' : Dm C (n + 1) (Subtype.val ((hA (n + 1)).fn (rA C S (n + 1) x))) +
          (Subtype.val ((hA n).fn (((Acx C S).d n).fn (rA C S (n + 1) x)))) =
          Rm C S (n + 1) x := h
      rw [e] at h'
      rw [h', ← sub_eq_add_neg, sub_eq_iff_eq_add]
      exact ((add_comm _ _).trans (RPsum C S (n + 1) x)).symm
    · intro n (x : BS C S n)
      show (Subtype.val ((hA n).fn (rA C S n x.1))) = 0
      have e : (rA C S n x.1) = (Acx C S |>.C n).zero := by
        apply Subtype.ext
        show Rm C S n x.1 = 0
        obtain ⟨y, hy⟩ := x.2
        rw [← hy, RPx]
      first
      | (rw [e, lin_zero]; rfl)
      | rw [e, lin_zero]
    · intro n x
      apply Subtype.ext
      show Pm C S (n + 1) (Subtype.val ((hA n).fn (rA C S n x))) = 0
      obtain ⟨y, hy⟩ := (Subtype.property ((hA n).fn (rA C S n x)))
      rw [← hy, PRx]
  intro k _ g M x y m
  exact part2 g M x y m
  intro k _ P Q L
  refine ⟨fun φ => ⟨liftChain P Q L φ, fun v => rfl⟩, fun f g hfg => ?_⟩
  refine ⟨fun n => (hstages P Q L f g hfg n).s, ?_, ?_⟩
  · intro x
    show _ = (Q.d 0).fn ((hs0 P Q L f g hfg).1.fn x)
    exact ((hs0 P Q L f g hfg).2 x).symm
  · intro n x
    exact ((hstages P Q L f g hfg n).hs' x).symm
  intro k _ h2
  let d0 : LinMap (V1 (k := k)).space (M1 (k := k)).space :=
    mkLin (V := (V1 (k := k)).space) (W := (M1 (k := k)).space)
      (fun v => ((0 : k × k), (v : k × k))) (fun a b => by
        show ((0 : k × k), (a : k × k) + (b : k × k)) = ((0 : k × k), (a : k × k)) + ((0 : k × k), (b : k × k))
        simp)
      (fun c a => by
        show ((0 : k × k), c • (a : k × k)) = c • ((0 : k × k), (a : k × k))
        simp)
  let aug : LinMap (M1 (k := k)).space (V1 (k := k)).space :=
    mkLin (V := (M1 (k := k)).space) (W := (V1 (k := k)).space)
      (fun v => Prod.fst (v : (k × k) × (k × k))) (fun a b => rfl) (fun c a => rfl)
  have haug : ∀ x, aug.fn (d0.fn x) = (V1 (k := k)).space.zero := fun x => rfl
  let B := TC (M1 (k := k)).space (V1 (k := k)).space (V1 (k := k)).space d0 aug haug
  let idA : LinMap (Mm1 (k := k)).space (Mm1 (k := k)).space := linId _
  let augA : LinMap (Mm1 (k := k)).space (zeroVS (k := k)) := linZero _ _
  let A := TC (Mm1 (k := k)).space (Mm1 (k := k)).space (zeroVS (k := k)) idA augA
    (fun x => rfl)
  let three : k := 1 + 1 + 1
  let S : CentralSplittingData B :=
    { z := fun n => linSmul three (linId _)
      comm_d := fun n x => ((B.d n).map_smul three x).symm
      chi := three
      comm_aug := fun x => aug.map_smul three x
      m := 1
      hm := le_refl 1
      q := [1]
      a := []
      b := [1]
      annihil := fun n x => by
        show (linSub (linSmul three (linId _)) (linSmul three (linId _))).fn
          ((linEvalPoly (linSmul three (linId (B.C n))) [1]).fn x) = (B.C n).zero
        rw [ev_one]
        exact vs_add_neg _ _
      bezout := fun n x => by
        show (B.C n).add (B.C n).zero
          ((linEvalPoly (linSmul three (linId (B.C n))) [1]).fn
            ((linEvalPoly (linSmul three (linId (B.C n))) [1]).fn x)) = x
        rw [ev_one, ev_one, (B.C n).zero_add] }
  let sdr : ChainSDR B B :=
    { incl := idChain B
      proj := idChain B
      h := fun n => linZero _ _
      proj_incl := fun n x => rfl
      homotopy_zero := fun x => by
        show (B.C 0).add x ((B.C 0).neg x) = (B.d 0).fn (B.C 1).zero
        rw [vs_add_neg, lin_zero]
      homotopy_succ := fun n x => by
        show (B.C (n + 1)).add x ((B.C (n + 1)).neg x) =
          (B.C (n + 1)).add ((B.d (n + 1)).fn (B.C (n + 2)).zero) (B.C (n + 1)).zero
        rw [vs_add_neg, lin_zero, (B.C (n + 1)).add_zero]
      h_incl := fun n x => rfl
      proj_h := fun n x => rfl }
  have hexB : IsExactAug B := by
    refine ⟨fun v => ⟨((v : k × k), (0 : k × k)), rfl⟩, fun x hx => ⟨Prod.snd (x : (k × k) × (k × k)), ?_⟩,
      fun n x hx => ?_⟩
    · have hx' : Prod.fst (x : (k × k) × (k × k)) = 0 := hx
      show ((0 : k × k), Prod.snd (x : (k × k) × (k × k))) = (x : (k × k) × (k × k))
      exact Prod.ext hx'.symm rfl
    · cases n with
      | zero =>
        have hx' : ((0 : k × k), (x : k × k)) = 0 := hx
        have hx0 : (x : k × k) = 0 := congrArg Prod.snd hx'
        exact ⟨PUnit.unit, hx0.symm⟩
      | succ n => exact ⟨PUnit.unit, Subsingleton.elim (α := PUnit) _ _⟩
  have hacA : IsAcyclic A := by
    refine ⟨fun x => ⟨x, rfl⟩, fun n x hx => ?_⟩
    cases n with
    | zero => exact ⟨PUnit.unit, hx.symm⟩
    | succ n => exact ⟨PUnit.unit, Subsingleton.elim (α := PUnit) _ _⟩
  refine ⟨sl2 k, V1, M1, Mm1, V1, B, B, A, S, sdr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hexB, hexB,
    hacA, ⟨(1 : k[X]), (one_ne_zero : (1 : k[X]) ≠ 0)⟩, ⟨(((1 : k), (0 : k)), ((0 : k), (0 : k))), ?_⟩,
    ⟨((1 : k), (0 : k)), ?_⟩, ?_, ⟨((1 : k), (0 : k), (0 : k)), ((0 : k), (1 : k), (0 : k)),
      ((0 : k), (0 : k), (1 : k)), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show ((1 : k), (0 : k)) ≠ 0
    intro h
    have := congrArg Prod.fst h
    simp at this
  · show ((0 : k × k), ((1 : k), (0 : k))) ≠ 0
    intro h
    have := congrArg (fun p : (k × k) × (k × k) => p.2.1) h
    simp at this
  · intro n x
    show x = (linEvalPoly (linSmul three (linId (B.C n))) [1]).fn
      ((linEvalPoly (linSmul three (linId (B.C n))) [1]).fn x)
    rw [ev_one, ev_one]
  · show brk k ((0 : k), (1 : k), (0 : k)) ((1 : k), (0 : k), (0 : k)) =
      (1 + 1 : k) • (((1 : k), (0 : k), (0 : k)) : k × k × k)
    simp only [brk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · show brk k ((0 : k), (1 : k), (0 : k)) ((0 : k), (0 : k), (1 : k)) =
      -((1 + 1 : k) • (((0 : k), (0 : k), (1 : k)) : k × k × k))
    simp only [brk, Prod.smul_mk, smul_eq_mul, Prod.neg_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · show brk k ((1 : k), (0 : k), (0 : k)) ((0 : k), (0 : k), (1 : k)) = ((0 : k), (1 : k), (0 : k))
    simp only [brk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro v
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := v
    simp only [M1, mkMod, ofModule, actF, zero_smul, one_smul, zero_add, add_zero, E4, H4, F4,
      LinearMap.prodMap_apply, E2, H2, F2, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk,
      Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring
  · intro v
    simp only [Mm1, mkMod, ofModule]
    exact casm v
  · intro v
    obtain ⟨a, b⟩ := v
    simp only [V1, mkMod, ofModule, actF, zero_smul, one_smul, zero_add, add_zero, E2, H2, F2,
      LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_⟩ <;> ring
