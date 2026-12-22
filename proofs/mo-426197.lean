import OMAStatements.S_mo_426197

/-! Own proof of mo-426197 (lane D154): connections by partition of unity A_k = sum_a w_a(mc_{a k}); Cech contraction (K c)(s) = sum_a w_a c(a :: s) satisfies delta K c = c on cocycles (face/cons identities, weights additive); Deligne zig-zag omega_{p,k+1} = K(d omega_{p+1,k}) using delta d = d delta and dd = 0; String connective = K(theta), curving = K(d connective - tr); 2-patch Stokes obstruction and an explicit Int-valued witness. -/

namespace OMA.S_mo_426197.Proof
open OMA.S_mo_426197

section Alg
variable (A : AbGroup)

theorem neg_zero' : A.neg A.zero = A.zero := by
  have h := A.neg_add_cancel A.zero
  rw [A.add_zero] at h
  exact h

theorem add_neg' (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

theorem cancel_left' {a x y : A.Carrier} (h : A.add a x = A.add a y) : x = y := by
  have hx : x = A.add (A.neg a) (A.add a x) := by
    rw [← A.add_assoc, A.neg_add_cancel, A.zero_add]
  rw [hx, h, ← A.add_assoc, A.neg_add_cancel, A.zero_add]

theorem add4 (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b, A.add_comm b c, A.add_assoc c, ← A.add_assoc]

theorem neg_add' (a b : A.Carrier) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply cancel_left' A (a := A.add a b)
  rw [add_neg', add4, add_neg', add_neg', A.zero_add]

theorem neg_neg' (a : A.Carrier) : A.neg (A.neg a) = a := by
  apply cancel_left' A (a := A.neg a)
  rw [add_neg', A.neg_add_cancel]

theorem eq_of_sub_zero' {a b : A.Carrier} (h : A.add a (A.neg b) = A.zero) : a = b := by
  apply cancel_left' A (a := A.neg b)
  rw [A.add_comm, h, A.neg_add_cancel]

def IsAdd (B : AbGroup) (φ : A.Carrier → B.Carrier) : Prop :=
  φ A.zero = B.zero ∧ (∀ x y, φ (A.add x y) = B.add (φ x) (φ y)) ∧
    ∀ x, φ (A.neg x) = B.neg (φ x)

end Alg

theorem sumList_map_add {I : Type} (A : AbGroup) (f g : I → A.Carrier) (L : List I) :
    A.sumList (L.map (fun a => A.add (f a) (g a))) =
      A.add (A.sumList (L.map f)) (A.sumList (L.map g)) := by
  induction L with
  | nil => show A.zero = A.add A.zero A.zero; rw [A.zero_add]
  | cons a L ih =>
    show A.add (A.add (f a) (g a)) (A.sumList (L.map _)) =
      A.add (A.add (f a) (A.sumList (L.map f))) (A.add (g a) (A.sumList (L.map g)))
    rw [ih, add4]

theorem sumList_map_neg {I : Type} (A : AbGroup) (f : I → A.Carrier) (L : List I) :
    A.sumList (L.map (fun a => A.neg (f a))) = A.neg (A.sumList (L.map f)) := by
  induction L with
  | nil => exact (neg_zero' A).symm
  | cons a L ih =>
    show A.add (A.neg (f a)) (A.sumList (L.map _)) = A.neg (A.add (f a) (A.sumList (L.map f)))
    rw [ih, neg_add']

theorem sumList_map_zero {I : Type} (A : AbGroup) (L : List I) :
    A.sumList (L.map (fun _ => A.zero)) = A.zero := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    show A.add A.zero (A.sumList (L.map _)) = A.zero
    rw [ih, A.zero_add]

theorem isAdd_sumList {I : Type} (A B : AbGroup) (φ : A.Carrier → B.Carrier) (h : IsAdd A B φ)
    (f : I → A.Carrier) (L : List I) :
    φ (A.sumList (L.map f)) = B.sumList (L.map (fun a => φ (f a))) := by
  induction L with
  | nil => exact h.1
  | cons a L ih =>
    show φ (A.add (f a) (A.sumList (L.map f))) = B.add (φ (f a)) (B.sumList (L.map _))
    rw [h.2.1, ih]

theorem isAdd_altSum (A B : AbGroup) (φ : A.Carrier → B.Carrier) (h : IsAdd A B φ) :
    ∀ (m : Nat) (f : Fin m → A.Carrier), φ (altSum A f) = altSum B (fun r => φ (f r)) := by
  intro m
  induction m with
  | zero => intro f; exact h.1
  | succ m ih =>
    intro f
    show φ (A.add (f ⟨0, _⟩) (A.neg (altSum A (fun i => f i.succ)))) =
      B.add (φ (f ⟨0, _⟩)) (B.neg (altSum B (fun i => φ (f i.succ))))
    rw [h.2.1, h.2.2, ih]

theorem altSum_add (A : AbGroup) : ∀ (m : Nat) (f g : Fin m → A.Carrier),
    altSum A (fun r => A.add (f r) (g r)) = A.add (altSum A f) (altSum A g) := by
  intro m
  induction m with
  | zero => intro f g; show A.zero = A.add A.zero A.zero; rw [A.zero_add]
  | succ m ih =>
    intro f g
    show A.add (A.add (f ⟨0, _⟩) (g ⟨0, _⟩)) (A.neg (altSum A (fun i => A.add (f i.succ) (g i.succ)))) =
      A.add (A.add (f ⟨0, _⟩) (A.neg (altSum A (fun i => f i.succ))))
        (A.add (g ⟨0, _⟩) (A.neg (altSum A (fun i => g i.succ))))
    rw [ih, neg_add', add4]

theorem altSum_neg (A : AbGroup) : ∀ (m : Nat) (f : Fin m → A.Carrier),
    altSum A (fun r => A.neg (f r)) = A.neg (altSum A f) := by
  intro m
  induction m with
  | zero => intro f; exact (neg_zero' A).symm
  | succ m ih =>
    intro f
    show A.add (A.neg (f ⟨0, _⟩)) (A.neg (altSum A (fun i => A.neg (f i.succ)))) =
      A.neg (A.add (f ⟨0, _⟩) (A.neg (altSum A (fun i => f i.succ))))
    rw [ih, neg_add']

theorem altSum_sumList {I : Type} (A : AbGroup) (L : List I) : ∀ (m : Nat) (X : I → Fin m → A.Carrier),
    A.sumList (L.map (fun a => altSum A (X a))) =
      altSum A (fun r => A.sumList (L.map (fun a => X a r))) := by
  intro m
  induction m with
  | zero => intro X; exact sumList_map_zero A L
  | succ m ih =>
    intro X
    show A.sumList (L.map (fun a => A.add (X a ⟨0, _⟩) (A.neg (altSum A (fun i => X a i.succ))))) =
      A.add (A.sumList (L.map (fun a => X a ⟨0, _⟩)))
        (A.neg (altSum A (fun i => A.sumList (L.map (fun a => X a i.succ)))))
    rw [sumList_map_add, sumList_map_neg, ih]

/-! Part 1. -/
theorem part1 (I : Type) (ctx : Principal1BundleCtx I) : Nonempty (Principal1Conn ctx) := by
  let A : AbGroup := ctx.gAlg
  refine ⟨⟨fun k => A.sumList (ctx.pou.cover.map (fun a => ctx.pou.weight a (ctx.mcForm a k))), ?_⟩⟩
  intro j k
  have had : ∀ g, IsAdd A A (ctx.ad g) := fun g =>
    ⟨ctx.ad_zero g, ctx.ad_add g, fun x => by
      apply cancel_left' A (a := ctx.ad g x)
      rw [← ctx.ad_add, add_neg', add_neg', ctx.ad_zero]⟩
  have hw : ∀ a, IsAdd A A (ctx.pou.weight a) := fun a =>
    ⟨ctx.pou.weight_zero a, ctx.pou.weight_add a, ctx.pou.weight_neg a⟩
  rw [isAdd_sumList A A _ (had _)]
  conv => rhs; rw [← ctx.pou.sum_weight (ctx.mcForm j k)]
  rw [← sumList_map_add]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [ctx.ad_weight, ← ctx.pou.weight_add, ← ctx.mc_cocycle]

end OMA.S_mo_426197.Proof

namespace OMA.S_mo_426197.Proof
open OMA.S_mo_426197

def fcons {I : Type} {n : Nat} (a : I) (σ : Fin n → I) : Fin (n + 1) → I :=
  fun j => if h : j.val = 0 then a else σ ⟨j.val - 1, by have := j.isLt; omega⟩

theorem fcons_zero {I : Type} {n : Nat} (a : I) (σ : Fin n → I) : fcons a σ ⟨0, Nat.zero_lt_succ n⟩ = a := by
  unfold fcons
  rw [dif_pos rfl]

theorem fcons_succ {I : Type} {n : Nat} (a : I) (σ : Fin n → I) (j : Fin n) :
    fcons a σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = σ j := by
  unfold fcons
  rw [dif_neg (Nat.succ_ne_zero j.val)]
  congr 1

def Kop {I : Type} (A : AbGroup) (P : PartOfUnity I A) {q : Nat} (c : CechCochain I A (q + 1)) :
    CechCochain I A q :=
  fun σ => A.sumList (P.cover.map (fun a => P.weight a (c (fcons a σ))))

theorem face_cons_zero {I : Type} {q : Nat} (a : I) (σ : Fin (q + 2) → I) :
    (fun j : Fin (q + 2) => (fcons a σ : Fin (q + 3) → I) (face (⟨0, by omega⟩ : Fin (q + 3)) j)) = σ := by
  funext j
  have : face (⟨0, by omega⟩ : Fin (q + 3)) j = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
    unfold face
    rw [if_neg (by show ¬ j.val < 0; omega)]
  rw [this, fcons_succ]

theorem face_cons_succ {I : Type} {q : Nat} (a : I) (σ : Fin (q + 2) → I) (r : Fin (q + 2)) :
    (fun j : Fin (q + 2) => (fcons a σ : Fin (q + 3) → I) (face (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ : Fin (q + 3)) j)) =
      fcons a (fun j : Fin (q + 1) => σ (face r j)) := by
  funext j
  obtain ⟨v, hv⟩ := j
  cases v with
  | zero =>
    have : face (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ : Fin (q + 3)) (⟨0, hv⟩ : Fin (q + 2)) = ⟨0, by omega⟩ := by
      unfold face
      rw [if_pos (by show (0 : Nat) < r.val + 1; omega)]
    rw [this, fcons_zero, fcons_zero]
  | succ v =>
    have e2 : fcons a (fun j : Fin (q + 1) => σ (face r j)) ⟨v + 1, hv⟩ = σ (face r ⟨v, by omega⟩) :=
      fcons_succ a _ ⟨v, by omega⟩
    rw [e2]
    unfold face
    by_cases h : v < r.val
    · rw [if_pos (show v + 1 < r.val + 1 by omega), if_pos (show (⟨v, by omega⟩ : Fin (q + 1)).val < r.val from h)]
      exact fcons_succ a σ ⟨v, by omega⟩
    · rw [if_neg (show ¬ v + 1 < r.val + 1 by omega), if_neg (show ¬ (⟨v, by omega⟩ : Fin (q + 1)).val < r.val from h)]
      exact fcons_succ a σ ⟨v + 1, by omega⟩

theorem deltaK {I : Type} (A : AbGroup) (P : PartOfUnity I A) (q : Nat)
    (c : CechCochain I A (q + 1)) (hc : ∀ σ, cechDelta A (q + 1) c σ = A.zero) :
    ∀ σ, cechDelta A q (Kop A P c) σ = c σ := by
  intro σ
  have hw : ∀ a, IsAdd A A (P.weight a) := fun a => ⟨P.weight_zero a, P.weight_add a, P.weight_neg a⟩
  have key : ∀ a, altSum A (fun r : Fin (q + 2) => c (fcons a (fun j => σ (face r j)))) = c σ := by
    intro a
    have h := hc (fcons a σ)
    unfold cechDelta at h
    change A.add (c (fun j => (fcons a σ : Fin (q + 3) → I) (face ⟨0, by omega⟩ j)))
      (A.neg (altSum A (fun r : Fin (q + 2) =>
        c (fun j => (fcons a σ : Fin (q + 3) → I) (face ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ j))))) = A.zero at h
    rw [face_cons_zero] at h
    simp only [face_cons_succ] at h
    exact (eq_of_sub_zero' A h).symm
  show altSum A (fun r => A.sumList (P.cover.map
    (fun a => P.weight a (c (fcons a (fun j => σ (face r j))))))) = c σ
  rw [← altSum_sumList]
  conv => rhs; rw [← P.sum_weight (c σ)]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [← isAdd_altSum A A _ (hw a), key]

theorem K_zero {I : Type} (A : AbGroup) (P : PartOfUnity I A) (q : Nat) :
    ∀ σ, Kop A P (q := q) (fun _ => A.zero) σ = A.zero := by
  intro σ
  show A.sumList (P.cover.map (fun a => P.weight a A.zero)) = A.zero
  simp only [P.weight_zero]
  exact sumList_map_zero A _

theorem isAdd_d {I : Type} (ctx : CechDeRhamCtx I) (k : Nat) :
    IsAdd (ctx.forms k) (ctx.forms (k + 1)) (ctx.d k) :=
  ⟨ctx.d_zero k, ctx.d_add k, ctx.d_neg k⟩

theorem delta_d {I : Type} (ctx : CechDeRhamCtx I) (k p : Nat) (c : CechCochain I (ctx.forms k) p)
    (σ : Fin (p + 2) → I) :
    cechDelta (ctx.forms (k + 1)) p (dCochain ctx k p c) σ = ctx.d k (cechDelta (ctx.forms k) p c σ) := by
  unfold cechDelta dCochain
  rw [isAdd_altSum _ _ _ (isAdd_d ctx k)]

end OMA.S_mo_426197.Proof

namespace OMA.S_mo_426197.Proof
open OMA.S_mo_426197

def Gz {I : Type} (ctx : CechDeRhamCtx I) (m : Nat) (θ : CechCochain I (ctx.forms 1) (m + 1)) :
    (k p : Nat) → CechCochain I (ctx.forms k) p
  | 0, _ => fun _ => (ctx.forms 0).zero
  | 1, p => if h : p = m then (by subst h; exact Kop (ctx.forms 1) (ctx.pou 1) θ)
      else fun _ => (ctx.forms 1).zero
  | k + 2, p => Kop (ctx.forms (k + 2)) (ctx.pou (k + 2)) (dCochain ctx (k + 1) (p + 1) (Gz ctx m θ (k + 1) (p + 1)))

theorem Gz_top {I : Type} (ctx : CechDeRhamCtx I) (m : Nat) (θ : CechCochain I (ctx.forms 1) (m + 1)) :
    Gz ctx m θ 1 m = Kop (ctx.forms 1) (ctx.pou 1) θ := by
  simp [Gz]

theorem Gz_zig {I : Type} (ctx : CechDeRhamCtx I) (m : Nat) (θ : CechCochain I (ctx.forms 1) (m + 1))
    (hδ : ∀ σ, cechDelta (ctx.forms 1) (m + 1) θ σ = (ctx.forms 1).zero)
    (hd : ∀ σ, dCochain ctx 1 (m + 1) θ σ = (ctx.forms 2).zero) :
    ∀ k q, q + (k + 1) = m + 1 → ∀ σ,
      cechDelta (ctx.forms (k + 2)) q (dCochain ctx (k + 1) q (Gz ctx m θ (k + 1) q)) σ =
        (ctx.forms (k + 2)).zero := by
  intro k
  induction k with
  | zero =>
    intro q hq σ
    have hqm : q = m := by omega
    subst hqm
    rw [delta_d, Gz_top, deltaK (ctx.forms 1) (ctx.pou 1) q θ hδ σ]
    exact hd σ
  | succ k ih =>
    intro q hq σ
    rw [delta_d]
    show ctx.d (k + 2) (cechDelta (ctx.forms (k + 2)) q
      (Kop (ctx.forms (k + 2)) (ctx.pou (k + 2)) (dCochain ctx (k + 1) (q + 1) (Gz ctx m θ (k + 1) (q + 1)))) σ) = _
    rw [deltaK (ctx.forms (k + 2)) (ctx.pou (k + 2)) q _ (ih (q + 1) (by omega))]
    exact ctx.dd_zero (k + 1) _

theorem part2 (I : Type) (ctx : CechDeRhamCtx I) (m : Nat) (θ : CechCochain I (ctx.forms 1) (m + 1))
    (hδ : ∀ σ, cechDelta (ctx.forms 1) (m + 1) θ σ = (ctx.forms 1).zero)
    (hd : ∀ σ, dCochain ctx 1 (m + 1) θ σ = (ctx.forms 2).zero) :
    ∃ conn : DeligneNConn ctx m θ,
      (∀ σ, cechDelta (ctx.forms (m + 2)) 0 (deligneCurvature conn) σ = (ctx.forms (m + 2)).zero) ∧
      (∀ σ, dCochain ctx (m + 2) 0 (deligneCurvature conn) σ = (ctx.forms (m + 3)).zero) := by
  refine ⟨⟨fun p k _ _ => Gz ctx m θ k p, ?_, ?_⟩, ?_, ?_⟩
  · intro σ
    show cechDelta (ctx.forms 1) m (Gz ctx m θ 1 m) σ = θ σ
    rw [Gz_top]
    exact deltaK (ctx.forms 1) (ctx.pou 1) m θ hδ σ
  · intro p k h1 h2 hk σ
    cases k with
    | zero => exact absurd hk (by decide)
    | succ k =>
      show cechDelta (ctx.forms (k + 2)) p
        (Kop (ctx.forms (k + 2)) (ctx.pou (k + 2)) (dCochain ctx (k + 1) (p + 1) (Gz ctx m θ (k + 1) (p + 1)))) σ =
        dCochain ctx (k + 1) (p + 1) (Gz ctx m θ (k + 1) (p + 1)) σ
      exact deltaK _ _ p _ (Gz_zig ctx m θ hδ hd k (p + 1) (by omega)) σ
  · intro σ
    exact Gz_zig ctx m θ hδ hd m 0 (by omega) σ
  · intro σ
    exact ctx.dd_zero (m + 1) _

end OMA.S_mo_426197.Proof

namespace OMA.S_mo_426197.Proof
open OMA.S_mo_426197

theorem delta_add {I : Type} (A : AbGroup) (p : Nat) (f g : CechCochain I A p) (σ : Fin (p + 2) → I) :
    cechDelta A p (fun τ => A.add (f τ) (g τ)) σ = A.add (cechDelta A p f σ) (cechDelta A p g σ) :=
  altSum_add A _ _ _

theorem delta_neg {I : Type} (A : AbGroup) (p : Nat) (f : CechCochain I A p) (σ : Fin (p + 2) → I) :
    cechDelta A p (fun τ => A.neg (f τ)) σ = A.neg (cechDelta A p f σ) :=
  altSum_neg A _ _

theorem part3 (I : Type) (ctx : StringBundleCtx I) :
    ∃ S : String2Conn ctx,
      (∀ σ, cechDelta (ctx.cdr.forms 3) 0 (stringCurvature S) σ = (ctx.cdr.forms 3).zero) ∧
      (∀ σ, dCochain ctx.cdr 3 0 (stringCurvature S) σ = ctx.pontryagin S.conn1 σ) := by
  obtain ⟨A0⟩ := part1 I ctx.base
  let F := ctx.cdr.forms
  let conn : CechCochain I (F 1) 1 := Kop (F 1) (ctx.cdr.pou 1) (ctx.gerbeTheta A0)
  have hconn : ∀ σ, cechDelta (F 1) 1 conn σ = ctx.gerbeTheta A0 σ :=
    deltaK (F 1) (ctx.cdr.pou 1) 1 _ (ctx.delta_theta A0)
  let X : CechCochain I (F 2) 1 := fun σ => (F 2).sub (dCochain ctx.cdr 1 1 conn σ) (ctx.tr A0 σ)
  have hX : ∀ σ, cechDelta (F 2) 1 X σ = (F 2).zero := by
    intro σ
    have e1 := delta_add (F 2) 1 (dCochain ctx.cdr 1 1 conn) (fun τ => (F 2).neg (ctx.tr A0 τ)) σ
    have e2 := delta_neg (F 2) 1 (ctx.tr A0) σ
    have e3 := delta_d ctx.cdr 1 1 conn σ
    have e4 : ctx.cdr.d 1 (cechDelta (F 1) 1 conn σ) = cechDelta (F 2) 1 (ctx.tr A0) σ := by
      rw [hconn σ]
      exact ctx.d_theta A0 σ
    refine e1.trans ?_
    rw [e2, e3, e4]
    exact add_neg' (F 2) _
  let curv : CechCochain I (F 2) 0 := Kop (F 2) (ctx.cdr.pou 2) X
  have hcurv : ∀ σ, cechDelta (F 2) 0 curv σ = X σ := deltaK (F 2) (ctx.cdr.pou 2) 0 X hX
  refine ⟨⟨A0, conn, curv, hconn, hcurv⟩, ?_, ?_⟩
  · intro σ
    refine (delta_add (F 3) 0 (dCochain ctx.cdr 2 0 curv) (ctx.cs A0) σ).trans ?_
    rw [delta_d ctx.cdr 2 0 curv σ, hcurv σ]
    show (F 3).add (ctx.cdr.d 2 ((F 2).add (ctx.cdr.d 1 (conn σ)) ((F 2).neg (ctx.tr A0 σ))))
      (cechDelta (F 3) 0 (ctx.cs A0) σ) = _
    have e5 : ctx.cdr.d 2 (ctx.tr A0 σ) = cechDelta (F 3) 0 (ctx.cs A0) σ := ctx.d_tr A0 σ
    rw [ctx.cdr.d_add, ctx.cdr.d_neg, ctx.cdr.dd_zero, (F 3).zero_add, e5]
    exact (F 3).neg_add_cancel _
  · intro σ
    show ctx.cdr.d 3 ((F 3).add (ctx.cdr.d 2 (curv σ)) (ctx.cs A0 σ)) = _
    rw [ctx.cdr.d_add, ctx.cdr.dd_zero, (F 4).zero_add]
    exact ctx.d_cs A0 σ

theorem part4a (ctx : TwoPatch2Bundle) (ht : ∀ i b, ctx.tMap i b = (ctx.form2Patch i).zero)
    (hθ : ctx.int1 ctx.theta1 ≠ 0) : ¬ Nonempty (TwoPatchFakeFlat2Conn ctx) := by
  rintro ⟨C⟩
  have hd : ∀ i, ctx.d1 i (C.A i) = (ctx.form2Patch i).zero := by
    intro i
    have h := C.fake_flat i
    rw [ht, (ctx.form2Patch i).add_zero] at h
    exact h
  have h0 := ctx.stokes_false (C.A false)
  have h1 := ctx.stokes_true (C.A true)
  rw [hd, ctx.int2_zero] at h0 h1
  have hg := congrArg ctx.int1 C.gauge_law
  rw [ctx.int1_sub] at hg
  apply hθ
  rw [← hg]
  omega

def IntAb : AbGroup where
  Carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg

def bdl : TwoPatch2Bundle where
  form1Patch := fun _ => IntAb
  form1Overlap := IntAb
  form2Patch := fun _ => IntAb
  form2Gerbe := fun _ => IntAb
  res1 := fun _ (x : Int) => x
  d1 := fun _ (x : Int) => x
  tMap := fun _ _ => (0 : Int)
  theta1 := (1 : Int)
  int2 := fun i (x : Int) => if i then -x else x
  int1 := fun (x : Int) => x
  int2_zero := fun i => by cases i <;> rfl
  int1_sub := fun (x y : Int) => by show x + -y = x - y; omega
  stokes_false := fun _ => rfl
  stokes_true := fun _ => rfl

theorem part4b : ∃ ctx : TwoPatch2Bundle,
    (∀ i b, ctx.tMap i b = (ctx.form2Patch i).zero) ∧
    ctx.int1 ctx.theta1 ≠ 0 ∧
    Nonempty (TwoPatchGeneral2Conn ctx) ∧
    ¬ Nonempty (TwoPatchFakeFlat2Conn ctx) := by
  have ht : ∀ i b, bdl.tMap i b = (bdl.form2Patch i).zero := fun _ _ => rfl
  have hθ : bdl.int1 bdl.theta1 ≠ 0 := by
    show (1 : Int) ≠ 0
    decide
  refine ⟨bdl, ht, hθ, ⟨⟨fun i => (if i then (1 : Int) else 0 : Int), fun _ => (0 : Int), ?_⟩⟩,
    part4a bdl ht hθ⟩
  show (1 : Int) + -0 = 1
  decide

end OMA.S_mo_426197.Proof

open OMA.S_mo_426197 OMA.S_mo_426197.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_426197.main :=
  ⟨part1, fun I ctx m θ hδ hd => part2 I ctx m θ hδ hd, part3, part4a, part4b⟩
