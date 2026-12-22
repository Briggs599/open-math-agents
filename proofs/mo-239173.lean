import OMAStatements.S_mo_239173

namespace OMA.S_mo_239173

open Lean.Grind in
instance instACG (G : AbGroup) : Lean.Grind.AddCommGroup G.Carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  sub a b := G.add a (G.neg b)
  add_zero := G.add_zero
  add_comm := G.add_comm
  add_assoc := G.add_assoc
  neg_add_cancel := G.add_left_neg
  sub_eq_add_neg _ _ := rfl

section
variable {M : Type} [Lean.Grind.AddCommGroup M]
open Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid

def nsm (a : M) : Nat → M
  | 0 => 0
  | n + 1 => nsm a n + a

def zsm (a : M) : Int → M
  | Int.ofNat n => nsm a n
  | Int.negSucc n => -(nsm a (n + 1))

theorem nsm_add (a : M) (m n : Nat) : nsm a (m + n) = nsm a m + nsm a n := by
  induction n with
  | zero => show nsm a m = nsm a m + 0; rw [Lean.Grind.AddCommMonoid.add_zero]
  | succ n ih =>
    show nsm a (m + n) + a = nsm a m + (nsm a n + a)
    rw [ih, Lean.Grind.AddCommMonoid.add_assoc]

theorem zsm_sub (a : M) (m n : Nat) : zsm a (Int.subNatNat m n) = nsm a m + -(nsm a n) := by
  refine Int.subNatNat_elim m n (fun m n z => zsm a z = nsm a m + -(nsm a n)) ?_ ?_
  · intro i n
    show nsm a i = nsm a (n + i) + -(nsm a n)
    rw [nsm_add, Lean.Grind.AddCommMonoid.add_comm (nsm a n), Lean.Grind.AddCommMonoid.add_assoc,
      add_neg_cancel, Lean.Grind.AddCommMonoid.add_zero]
  · intro i m
    show -(nsm a (i + 1)) = nsm a m + -(nsm a (m + i + 1))
    rw [Nat.add_assoc, nsm_add a m (i + 1), neg_add, ← Lean.Grind.AddCommMonoid.add_assoc, add_neg_cancel,
      zero_add]

theorem zsm_add (a : M) (x y : Int) : zsm a (x + y) = zsm a x + zsm a y := by
  cases x with
  | ofNat p =>
    cases y with
    | ofNat q => exact nsm_add a p q
    | negSucc q => exact zsm_sub a p (q + 1)
  | negSucc p =>
    cases y with
    | ofNat q =>
      show zsm a (Int.subNatNat q (p + 1)) = -(nsm a (p + 1)) + nsm a q
      rw [zsm_sub, Lean.Grind.AddCommMonoid.add_comm]
    | negSucc q =>
      show -(nsm a (p + q + 1 + 1)) = -(nsm a (p + 1)) + -(nsm a (q + 1))
      rw [← neg_add, ← nsm_add]
      have : p + q + 1 + 1 = p + 1 + (q + 1) := by omega
      rw [this]
end

instance instAG (G : AbGroup) : Lean.Grind.IntModule G.Carrier where
  toAddCommGroup := instACG G
  nsmul := ⟨fun n a => nsm a n⟩
  zsmul := ⟨fun n a => zsm a n⟩
  zero_zsmul _ := rfl
  one_zsmul a := Lean.Grind.AddCommMonoid.zero_add a
  add_zsmul n m a := zsm_add a n m
  zsmul_natCast_eq_nsmul _ _ := rfl

end OMA.S_mo_239173

namespace OMA.S_mo_239173

theorem hm_add {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y

theorem hm_zero {A B : AbGroup} (f : AbHom A B) : f.toFun (0 : A.Carrier) = 0 := by
  have h := hm_add f 0 0
  have h0 : (0 : A.Carrier) + 0 = 0 := Lean.Grind.AddCommMonoid.add_zero 0
  rw [h0] at h
  grind

theorem hm_neg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) : f.toFun (-x) = -(f.toFun x) := by
  have h := hm_add f (-x) x
  have h0 : -x + x = 0 := Lean.Grind.AddCommGroup.neg_add_cancel x
  rw [h0, hm_zero] at h
  grind

theorem dd0 (C : ChainComplex) (n : Nat) (x : (C.grp (n + 2)).Carrier) :
    (C.d n).toFun ((C.d (n + 1)).toFun x) = 0 := C.d_comp_d n x

theorem cmc {C D : ChainComplex} (φ : ChainMap C D) (n : Nat) (x : (C.grp (n + 1)).Carrier) :
    (D.d n).toFun ((φ.f (n + 1)).toFun x) = (φ.f n).toFun ((C.d n).toFun x) := φ.comm n x

theorem quot_rel {α : Type} {r : α → α → Prop} (hr : ∀ a, r a a) (hs : ∀ a b, r a b → r b a)
    (ht : ∀ a b c, r a b → r b c → r a c) {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let f : Quot r → Prop := Quot.lift (fun x => r a x)
    (fun x y hxy => propext ⟨fun h1 => ht _ _ _ h1 hxy, fun h1 => ht _ _ _ h1 (hs _ _ hxy)⟩)
  have h2 : f (Quot.mk r a) = f (Quot.mk r b) := congrArg f h
  have h3 : r a a = r a b := h2
  exact h3 ▸ hr a

theorem hmlg_iff (C : ChainComplex) (n : Nat) (z z' : Cycle C n) :
    Quot.mk (Homologous C n) z = Quot.mk (Homologous C n) z' ↔
    ∃ b, (C.d n).toFun b = z.1 + -z'.1 := by
  constructor
  · intro h
    refine quot_rel ?_ ?_ ?_ h
    · intro a; refine ⟨0, ?_⟩; show (C.d n).toFun 0 = a.1 + -a.1
      rw [hm_zero]; grind
    · intro a b ⟨e, he⟩; refine ⟨-e, ?_⟩; show (C.d n).toFun (-e) = b.1 + -a.1
      change (C.d n).toFun e = a.1 + -b.1 at he
      rw [hm_neg, he]; grind
    · intro a b c ⟨e, he⟩ ⟨e', he'⟩; refine ⟨e + e', ?_⟩; show (C.d n).toFun (e + e') = a.1 + -c.1
      change (C.d n).toFun e = a.1 + -b.1 at he
      change (C.d n).toFun e' = b.1 + -c.1 at he'
      rw [hm_add, he, he']; grind
  · intro ⟨b, hb⟩; exact Quot.sound ⟨b, hb⟩

theorem cyc_add (C : ChainComplex) (n : Nat) (x y : (C.grp n).Carrier) :
    isCycle C n x → isCycle C n y → isCycle C n (x + y) := by
  cases n with
  | zero => intro _ _; trivial
  | succ m =>
    intro hx hy
    change (C.d m).toFun x = 0 at hx
    change (C.d m).toFun y = 0 at hy
    change (C.d m).toFun (x + y) = 0
    rw [hm_add, hx, hy]; grind

theorem cyc_neg (C : ChainComplex) (n : Nat) (x : (C.grp n).Carrier) :
    isCycle C n x → isCycle C n (-x) := by
  cases n with
  | zero => intro _; trivial
  | succ m =>
    intro hx
    change (C.d m).toFun x = 0 at hx
    change (C.d m).toFun (-x) = 0
    rw [hm_neg, hx]; grind

theorem cyc_bd (C : ChainComplex) (n : Nat) (x : (C.grp (n + 1)).Carrier) :
    isCycle C n ((C.d n).toFun x) := by
  cases n with
  | zero => trivial
  | succ m => exact dd0 C m x

theorem cyc_zero (C : ChainComplex) (n : Nat) : isCycle C n 0 := by
  cases n with
  | zero => trivial
  | succ m => exact hm_zero (C.d m)

structure MVD where
  K : ChainComplex
  P : ChainComplex
  Q : ChainComplex
  M : ChainComplex
  i : ChainMap K P
  j : ChainMap K Q
  k : ChainMap P M
  l : ChainMap Q M
  hcomm : ∀ n c, (k.f n).toFun ((i.f n).toFun c) = (l.f n).toFun ((j.f n).toFun c)
  hinj : ∀ n c, (i.f n).toFun c = 0 → (j.f n).toFun c = 0 → c = 0
  hex : ∀ n p q, (k.f n).toFun p + (l.f n).toFun q = 0 →
    ∃ c, (i.f n).toFun c = p ∧ -((j.f n).toFun c) = q
  hsurj : ∀ n w, ∃ p q, (k.f n).toFun p + (l.f n).toFun q = w

namespace MVD
variable (D : MVD)

theorem cyc_ij (n : Nat) (c : (D.K.grp n).Carrier) :
    isCycle D.P n ((D.i.f n).toFun c) → isCycle D.Q n ((D.j.f n).toFun c) → isCycle D.K n c := by
  cases n with
  | zero => intro _ _; trivial
  | succ m =>
    intro hp hq
    change (D.P.d m).toFun ((D.i.f (m + 1)).toFun c) = 0 at hp
    change (D.Q.d m).toFun ((D.j.f (m + 1)).toFun c) = 0 at hq
    change (D.K.d m).toFun c = 0
    rw [cmc] at hp hq
    exact D.hinj m _ hp hq

def Valid (n : Nat) (w : (D.M.grp (n + 1)).Carrier) (c : (D.K.grp n).Carrier) : Prop :=
  ∃ p q, (D.k.f (n + 1)).toFun p + (D.l.f (n + 1)).toFun q = w ∧
    (D.i.f n).toFun c = (D.P.d n).toFun p ∧ -((D.j.f n).toFun c) = (D.Q.d n).toFun q

theorem valid_cyc (n : Nat) (w : (D.M.grp (n + 1)).Carrier) (c : (D.K.grp n).Carrier)
    (h : D.Valid n w c) : isCycle D.K n c := by
  obtain ⟨p, q, _, h1, h2⟩ := h
  refine D.cyc_ij n c ?_ ?_
  · rw [h1]; exact cyc_bd _ _ _
  · have : (D.j.f n).toFun c = (D.Q.d n).toFun (-q) := by rw [hm_neg, ← h2]; grind
    rw [this]; exact cyc_bd _ _ _

theorem valid_ex (n : Nat) (w : (D.M.grp (n + 1)).Carrier) (hw : (D.M.d n).toFun w = 0) :
    ∃ c, D.Valid n w c := by
  obtain ⟨p, q, hpq⟩ := D.hsurj (n + 1) w
  have h0 : (D.k.f n).toFun ((D.P.d n).toFun p) + (D.l.f n).toFun ((D.Q.d n).toFun q) = 0 := by
    rw [← cmc, ← cmc, ← hm_add, hpq, hw]
  obtain ⟨c, hc1, hc2⟩ := D.hex n _ _ h0
  exact ⟨c, p, q, hpq, hc1, hc2⟩

theorem valid_uniq (n : Nat) (w w' : (D.M.grp (n + 1)).Carrier) (c c' : (D.K.grp n).Carrier)
    (h : D.Valid n w c) (h' : D.Valid n w' c')
    (hb : ∃ b, (D.M.d (n + 1)).toFun b = w + -w') : ∃ e, (D.K.d n).toFun e = c + -c' := by
  obtain ⟨p, q, hw, h1, h2⟩ := h
  obtain ⟨p', q', hw', h1', h2'⟩ := h'
  obtain ⟨b, hb⟩ := hb
  obtain ⟨pb, qb, hbb⟩ := D.hsurj (n + 2) b
  have h0 : (D.k.f (n + 1)).toFun (p + -p' + -((D.P.d (n + 1)).toFun pb)) +
      (D.l.f (n + 1)).toFun (q + -q' + -((D.Q.d (n + 1)).toFun qb)) = 0 := by
    rw [hm_add, hm_add, hm_add, hm_add, hm_neg, hm_neg, hm_neg, hm_neg, ← cmc, ← cmc]
    have e1 : (D.M.d (n + 1)).toFun ((D.k.f (n + 2)).toFun pb) +
        (D.M.d (n + 1)).toFun ((D.l.f (n + 2)).toFun qb) = w + -w' := by
      rw [← hm_add, hbb, hb]
    rw [← hw, ← hw'] at e1
    grind
  obtain ⟨e, he1, he2⟩ := D.hex (n + 1) _ _ h0
  refine ⟨e, ?_⟩
  have key : (D.K.d n).toFun e + -(c + -c') = 0 := by
    refine D.hinj n _ ?_ ?_
    · have := cmc D.i n e
      rw [hm_add, hm_neg, hm_add, hm_neg, h1, h1', ← this, he1, hm_add, hm_add, hm_neg, hm_neg, dd0]
      grind
    · have := cmc D.j n e
      have he3 : (D.j.f (n + 1)).toFun e = -(q + -q' + -((D.Q.d (n + 1)).toFun qb)) := by
        rw [← he2]; grind
      have h2a : (D.j.f n).toFun c = -((D.Q.d n).toFun q) := by rw [← h2]; grind
      have h2b : (D.j.f n).toFun c' = -((D.Q.d n).toFun q') := by rw [← h2']; grind
      rw [hm_add, hm_neg, hm_add, hm_neg, h2a, h2b, ← this, he3, hm_neg, hm_add, hm_add, hm_neg, hm_neg, dd0]
      grind
  grind

end MVD
end OMA.S_mo_239173

namespace OMA.S_mo_239173
namespace MVD
variable (D : MVD)

noncomputable def cF (n : Nat) (w : Cycle D.M (n + 1)) : Cycle D.K n :=
  ⟨Classical.choose (D.valid_ex n w.1 w.2),
   D.valid_cyc n w.1 _ (Classical.choose_spec (D.valid_ex n w.1 w.2))⟩

theorem cF_valid (n : Nat) (w : Cycle D.M (n + 1)) : D.Valid n w.1 (D.cF n w).1 :=
  Classical.choose_spec (D.valid_ex n w.1 w.2)

theorem valid_add (n : Nat) (w w' : (D.M.grp (n + 1)).Carrier) (c c' : (D.K.grp n).Carrier)
    (h : D.Valid n w c) (h' : D.Valid n w' c') : D.Valid n (w + w') (c + c') := by
  obtain ⟨p, q, hw, h1, h2⟩ := h
  obtain ⟨p', q', hw', h1', h2'⟩ := h'
  refine ⟨p + p', q + q', ?_, ?_, ?_⟩
  · rw [hm_add, hm_add, ← hw, ← hw']; grind
  · rw [hm_add, hm_add, h1, h1']
  · rw [hm_add, hm_add, ← h2, ← h2']; grind

noncomputable def conn (n : Nat) : AbHom (homologyAb D.M (n + 1)) (homologyAb D.K n) where
  toFun := Quot.lift (fun w => Quot.mk (Homologous D.K n) (D.cF n w))
    (fun w w' hb => (hmlg_iff _ _ _ _).2
      (D.valid_uniq n _ _ _ _ (D.cF_valid n w) (D.cF_valid n w') hb))
  map_add a b := by
    induction a using Quot.ind with | _ w =>
    induction b using Quot.ind with | _ w' =>
    refine (hmlg_iff _ _ _ _).2 (D.valid_uniq n _ (w.1 + w'.1) _ ((D.cF n w).1 + (D.cF n w').1)
      (D.cF_valid n _) (D.valid_add n _ _ _ _ (D.cF_valid n w) (D.cF_valid n w')) ⟨0, ?_⟩)
    show (D.M.d (n + 1)).toFun 0 = (w.1 + w'.1) + -(w.1 + w'.1)
    rw [hm_zero]; grind

theorem e1 (n : Nat) (pr : (homologyAb D.P n).Carrier × (homologyAb D.Q n).Carrier) :
    (homologyAb D.M n).add ((inducedHomologyHom D.k n).toFun pr.1)
      ((inducedHomologyHom D.l n).toFun pr.2) = (homologyAb D.M n).zero ↔
    ∃ c, ((inducedHomologyHom D.i n).toFun c,
      (homologyAb D.Q n).neg ((inducedHomologyHom D.j n).toFun c)) = pr := by
  constructor
  · obtain ⟨x, y⟩ := pr
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    intro h
    obtain ⟨m, hm⟩ := (hmlg_iff _ _ _ _).1 h
    change (D.M.d n).toFun m = ((D.k.f n).toFun p.1 + (D.l.f n).toFun q.1) + -0 at hm
    obtain ⟨pm, qm, hpm⟩ := D.hsurj (n + 1) m
    have h0 : (D.k.f n).toFun (p.1 + -((D.P.d n).toFun pm)) +
        (D.l.f n).toFun (q.1 + -((D.Q.d n).toFun qm)) = 0 := by
      have e1 : (D.M.d n).toFun ((D.k.f (n + 1)).toFun pm) +
          (D.M.d n).toFun ((D.l.f (n + 1)).toFun qm) =
          ((D.k.f n).toFun p.1 + (D.l.f n).toFun q.1) + -0 := by
        rw [← hm_add, hpm, hm]
      rw [cmc, cmc] at e1
      rw [hm_add, hm_add, hm_neg, hm_neg]
      grind
    obtain ⟨c, hc1, hc2⟩ := D.hex n _ _ h0
    have hj : (D.j.f n).toFun c = -(q.1 + -((D.Q.d n).toFun qm)) := by rw [← hc2]; grind
    have hcyc : isCycle D.K n c := by
      refine D.cyc_ij n c ?_ ?_
      · rw [hc1]; exact cyc_add _ _ _ _ p.2 (cyc_neg _ _ _ (cyc_bd _ _ _))
      · rw [hj]; exact cyc_neg _ _ _ (cyc_add _ _ _ _ q.2 (cyc_neg _ _ _ (cyc_bd _ _ _)))
    refine ⟨Quot.mk _ ⟨c, hcyc⟩, Prod.ext ?_ ?_⟩
    · refine (hmlg_iff _ _ _ _).2 ⟨-pm, ?_⟩
      show (D.P.d n).toFun (-pm) = (D.i.f n).toFun c + -p.1
      rw [hm_neg, hc1]; grind
    · refine (hmlg_iff _ _ _ _).2 ⟨-qm, ?_⟩
      show (D.Q.d n).toFun (-qm) = -((D.j.f n).toFun c) + -q.1
      rw [hm_neg, hc2]; grind
  · intro ⟨c, hc⟩
    rw [← hc]
    induction c using Quot.ind with | _ c =>
    refine (hmlg_iff _ _ _ _).2 ⟨0, ?_⟩
    show (D.M.d n).toFun 0 = ((D.k.f n).toFun ((D.i.f n).toFun c.1) +
      (D.l.f n).toFun (-((D.j.f n).toFun c.1))) + -0
    rw [hm_zero, hm_neg, D.hcomm]; grind

end MVD
end OMA.S_mo_239173

namespace OMA.S_mo_239173
namespace MVD
variable (D : MVD)

theorem e2 (n : Nat) (w : (homologyAb D.M (n + 1)).Carrier) :
    (D.conn n).toFun w = (homologyAb D.K n).zero ↔
    ∃ pr : (homologyAb D.P (n + 1)).Carrier × (homologyAb D.Q (n + 1)).Carrier,
      (homologyAb D.M (n + 1)).add ((inducedHomologyHom D.k (n + 1)).toFun pr.1)
        ((inducedHomologyHom D.l (n + 1)).toFun pr.2) = w := by
  constructor
  · induction w using Quot.ind with | _ w =>
    intro h
    obtain ⟨e, he⟩ := (hmlg_iff _ _ _ _).1 h
    obtain ⟨p, q, hw, h1, h2⟩ := D.cF_valid n w
    change (D.K.d n).toFun e = (D.cF n w).1 + -0 at he
    replace he : (D.K.d n).toFun e = (D.cF n w).1 := by rw [he]; grind
    have hp : isCycle D.P (n + 1) (p + -((D.i.f (n + 1)).toFun e)) := by
      show (D.P.d n).toFun (p + -((D.i.f (n + 1)).toFun e)) = 0
      rw [hm_add, hm_neg, cmc, he, ← h1]; grind
    have hq : isCycle D.Q (n + 1) (q + (D.j.f (n + 1)).toFun e) := by
      show (D.Q.d n).toFun (q + (D.j.f (n + 1)).toFun e) = 0
      rw [hm_add, cmc, he, ← h2]; grind
    refine ⟨(Quot.mk _ ⟨_, hp⟩, Quot.mk _ ⟨_, hq⟩), ?_⟩
    refine congrArg (Quot.mk _) (Subtype.ext ?_)
    show (D.k.f (n + 1)).toFun (p + -((D.i.f (n + 1)).toFun e)) +
      (D.l.f (n + 1)).toFun (q + (D.j.f (n + 1)).toFun e) = w.1
    rw [hm_add, hm_add, hm_neg, D.hcomm, ← hw]; grind
  · intro ⟨⟨x, y⟩, h⟩
    rw [← h]
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    refine (hmlg_iff _ _ _ _).2 (D.valid_uniq n _ ((D.k.f (n + 1)).toFun p.1 + (D.l.f (n + 1)).toFun q.1) _ 0 (D.cF_valid n _) ?_ ⟨0, ?_⟩)
    · refine ⟨p.1, q.1, rfl, ?_, ?_⟩
      · have hp : (D.P.d n).toFun p.1 = 0 := p.2
        rw [hp, hm_zero]
      · have hq : (D.Q.d n).toFun q.1 = 0 := q.2
        rw [hq, hm_zero]; grind
    · show (D.M.d (n + 1)).toFun 0 = ((D.k.f (n + 1)).toFun p.1 + (D.l.f (n + 1)).toFun q.1) +
        -((D.k.f (n + 1)).toFun p.1 + (D.l.f (n + 1)).toFun q.1)
      rw [hm_zero]; grind

theorem e3 (n : Nat) (c : (homologyAb D.K n).Carrier) :
    ((inducedHomologyHom D.i n).toFun c,
      (homologyAb D.Q n).neg ((inducedHomologyHom D.j n).toFun c)) =
      ((homologyAb D.P n).zero, (homologyAb D.Q n).zero) ↔
    ∃ w, (D.conn n).toFun w = c := by
  constructor
  · induction c using Quot.ind with | _ c =>
    intro h
    obtain ⟨p, hp⟩ := (hmlg_iff _ _ _ _).1 (congrArg Prod.fst h)
    obtain ⟨q, hq⟩ := (hmlg_iff _ _ _ _).1 (congrArg Prod.snd h)
    change (D.P.d n).toFun p = (D.i.f n).toFun c.1 + -0 at hp
    change (D.Q.d n).toFun q = -((D.j.f n).toFun c.1) + -0 at hq
    replace hp : (D.P.d n).toFun p = (D.i.f n).toFun c.1 := by rw [hp]; grind
    replace hq : (D.Q.d n).toFun q = -((D.j.f n).toFun c.1) := by rw [hq]; grind
    have hw : isCycle D.M (n + 1) ((D.k.f (n + 1)).toFun p + (D.l.f (n + 1)).toFun q) := by
      show (D.M.d n).toFun ((D.k.f (n + 1)).toFun p + (D.l.f (n + 1)).toFun q) = 0
      rw [hm_add, cmc, cmc, hp, hq, hm_neg, D.hcomm]; grind
    refine ⟨Quot.mk _ ⟨_, hw⟩, ?_⟩
    refine (hmlg_iff _ _ _ _).2 (D.valid_uniq n _ ((D.k.f (n + 1)).toFun p + (D.l.f (n + 1)).toFun q) _ c.1 (D.cF_valid n _) ?_ ⟨0, ?_⟩)
    · refine ⟨p, q, rfl, ?_, ?_⟩
      · rw [hp]
      · rw [hq]
    · show (D.M.d (n + 1)).toFun 0 = ((D.k.f (n + 1)).toFun p + (D.l.f (n + 1)).toFun q) +
        -((D.k.f (n + 1)).toFun p + (D.l.f (n + 1)).toFun q)
      rw [hm_zero]; grind
  · intro ⟨w, hw⟩
    rw [← hw]
    induction w using Quot.ind with | _ w =>
    obtain ⟨p, q, _, h1, h2⟩ := D.cF_valid n w
    refine Prod.ext ?_ ?_
    · refine (hmlg_iff _ _ _ _).2 ⟨p, ?_⟩
      show (D.P.d n).toFun p = (D.i.f n).toFun (D.cF n w).1 + -0
      rw [h1]; grind
    · refine (hmlg_iff _ _ _ _).2 ⟨q, ?_⟩
      show (D.Q.d n).toFun q = -((D.j.f n).toFun (D.cF n w).1) + -0
      rw [h2]; grind

theorem e4 (w : (homologyAb D.M 0).Carrier) :
    ∃ pr : (homologyAb D.P 0).Carrier × (homologyAb D.Q 0).Carrier,
      (homologyAb D.M 0).add ((inducedHomologyHom D.k 0).toFun pr.1)
        ((inducedHomologyHom D.l 0).toFun pr.2) = w := by
  induction w using Quot.ind with | _ w =>
  obtain ⟨p, q, h⟩ := D.hsurj 0 w.1
  refine ⟨(Quot.mk _ ⟨p, trivial⟩, Quot.mk _ ⟨q, trivial⟩), ?_⟩
  exact congrArg (Quot.mk _) (Subtype.ext h)

end MVD
end OMA.S_mo_239173

namespace OMA.S_mo_239173

section LC
variable {α β : Type} [DecidableEq α] [DecidableEq β] (A : AbGroup)

theorem lc_nil (x : α) : listCoeff A ([] : List (α × A.Carrier)) x = 0 := rfl

theorem lc_cons (p : α × A.Carrier) (l : List (α × A.Carrier)) (x : α) :
    listCoeff A (p :: l) x = if p.1 = x then p.2 + listCoeff A l x else listCoeff A l x := rfl

theorem lc_app (l₁ l₂ : List (α × A.Carrier)) (x : α) :
    listCoeff A (l₁ ++ l₂) x = listCoeff A l₁ x + listCoeff A l₂ x := by
  induction l₁ with
  | nil => show listCoeff A l₂ x = 0 + listCoeff A l₂ x; grind
  | cons p tl ih =>
    rw [List.cons_append, lc_cons, lc_cons, ih]
    split <;> grind

theorem lc_neg (l : List (α × A.Carrier)) (x : α) :
    listCoeff A (l.map (fun p => (p.1, A.neg p.2))) x = -(listCoeff A l x) := by
  induction l with
  | nil => show (0 : A.Carrier) = -0; grind
  | cons p tl ih =>
    rw [List.map_cons, lc_cons, lc_cons, ih]
    split
    · show -p.2 + -listCoeff A tl x = -(p.2 + listCoeff A tl x); grind
    · rfl

def cfAt (x : α) : FreeChain α A → A.Carrier :=
  Quot.lift (fun l => listCoeff A l x) (fun _ _ h => h x)

theorem lc_of_eq {l₁ l₂ : List (α × A.Carrier)} (h : Quot.mk (listEq A) l₁ = Quot.mk (listEq A) l₂)
    (x : α) : listCoeff A l₁ x = listCoeff A l₂ x := congrArg (cfAt A x) h

variable (f : α → β) (g : β → Option α) (hg : ∀ s a, g s = some a ↔ s = f a)
include hg

theorem lc_push_f (l : List (α × A.Carrier)) (a : α) :
    listCoeff A (l.map (fun p => (f p.1, p.2))) (f a) = listCoeff A l a := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    rw [List.map_cons, lc_cons, lc_cons, ih]
    by_cases h : p.1 = a
    · rw [if_pos h, if_pos (congrArg f h)]
    · have h2 : ¬ f p.1 = f a := by
        intro e
        have h3 := (hg (f a) p.1).2 e.symm
        have h4 := (hg (f a) a).2 rfl
        rw [h3] at h4
        exact h (Option.some.inj h4)
      rw [if_neg h, if_neg h2]

theorem lc_push_none (l : List (α × A.Carrier)) (s : β) (hs : g s = none) :
    listCoeff A (l.map (fun p => (f p.1, p.2))) s = 0 := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    rw [List.map_cons, lc_cons, ih]
    have h2 : ¬ f p.1 = s := by
      intro e
      have h3 := (hg s p.1).2 e.symm
      rw [hs] at h3
      cases h3
    rw [if_neg h2]

theorem lc_restr (l : List (β × A.Carrier)) (a : α) :
    listCoeff A (l.filterMap (fun p => (g p.1).map (fun b => (b, p.2)))) a = listCoeff A l (f a) := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    rw [List.filterMap_cons, lc_cons]
    cases hgp : g p.1 with
    | none =>
      have h2 : ¬ p.1 = f a := by
        intro e
        have h3 := (hg p.1 a).2 e
        rw [hgp] at h3
        cases h3
      rw [if_neg h2]
      exact ih
    | some b =>
      show listCoeff A ((b, p.2) :: _) a = _
      rw [lc_cons, ih]
      have hb := (hg p.1 b).1 hgp
      by_cases h : b = a
      · have : p.1 = f a := by rw [hb, h]
        rw [if_pos h, if_pos this]
      · have : ¬ p.1 = f a := by
          intro e
          have h3 := (hg p.1 a).2 e
          rw [hgp] at h3
          exact h (Option.some.inj h3)
        rw [if_neg h, if_neg this]

end LC
end OMA.S_mo_239173

namespace OMA.S_mo_239173

def fgt (H : SmallGroupoid) (P : H.Obj → Bool) : GroupoidFunctor (restrictSmallGroupoid H P) H where
  obj x := x.1
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def inc (H : SmallGroupoid) {P Q : H.Obj → Bool} (hPQ : ∀ x, P x = true → Q x = true) :
    GroupoidFunctor (restrictSmallGroupoid H P) (restrictSmallGroupoid H Q) where
  obj x := ⟨x.1, hPQ x.1 x.2⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def liftCh (H : SmallGroupoid) (P : H.Obj → Bool) (sat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y) :
    ∀ {k : Nat} {x : H.Obj} (h : P x = true), NerveChain H k x →
      NerveChain (restrictSmallGroupoid H P) k ⟨x, h⟩
  | 0, x, h, .nil _ => NerveChain.nil (G := restrictSmallGroupoid H P) ⟨x, h⟩
  | _ + 1, _, h, .cons f rest => NerveChain.cons (G := restrictSmallGroupoid H P) (y := ⟨_, (sat f) ▸ h⟩) f (liftCh H P sat _ rest)

theorem fgt_lift (H : SmallGroupoid) (P : H.Obj → Bool) (sat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y) :
    ∀ {k : Nat} {x : H.Obj} (h : P x = true) (ch : NerveChain H k x),
      mapNerveChain (fgt H P) (liftCh H P sat h ch) = ch
  | 0, _, _, .nil _ => rfl
  | _ + 1, _, h, .cons f rest => by
    show NerveChain.cons (G := H) f (mapNerveChain (fgt H P) (liftCh H P sat _ rest)) = NerveChain.cons f rest
    rw [fgt_lift H P sat _ rest]

theorem lift_fgt (H : SmallGroupoid) (P : H.Obj → Bool) (sat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y) :
    ∀ {k : Nat} {x : (restrictSmallGroupoid H P).Obj} (ch : NerveChain (restrictSmallGroupoid H P) k x),
      liftCh H P sat x.2 (mapNerveChain (fgt H P) ch) = ch
  | 0, _, .nil _ => rfl
  | _ + 1, _, .cons f rest => by
    show NerveChain.cons (G := restrictSmallGroupoid H P) f (liftCh H P sat _ (mapNerveChain (fgt H P) rest)) = NerveChain.cons f rest
    rw [lift_fgt H P sat rest]

theorem fgt_inc (H : SmallGroupoid) {P Q : H.Obj → Bool} (hPQ : ∀ x, P x = true → Q x = true) :
    ∀ {k : Nat} {x : (restrictSmallGroupoid H P).Obj} (ch : NerveChain (restrictSmallGroupoid H P) k x),
      mapNerveChain (fgt H Q) (mapNerveChain (inc H hPQ) ch) = mapNerveChain (fgt H P) ch
  | 0, _, .nil _ => rfl
  | _ + 1, _, .cons f rest => by
    show NerveChain.cons (G := H) f (mapNerveChain (fgt H Q) (mapNerveChain (inc H hPQ) rest)) =
      NerveChain.cons (G := H) f (mapNerveChain (fgt H P) rest)
    rw [fgt_inc H hPQ rest]

section S
variable {G : DeltaGroupoid}

theorem fS_eq (S : SaturatedSubgroupoid G) (n : Nat) (σ : (classifyingDeltaSet (restrictDeltaGroupoid G S)).Simplex n) :
    (inclToTotal S).map n σ = mapNerve (fgt (G.level n) (S.mem n)) σ := rfl

def gS (S : SaturatedSubgroupoid G) (n : Nat) (s : (classifyingDeltaSet G).Simplex n) :
    Option ((classifyingDeltaSet (restrictDeltaGroupoid G S)).Simplex n) :=
  if h : S.mem n s.1 = true then
    some ⟨⟨s.1, h⟩, liftCh (G.level n) (S.mem n) (S.saturated n) h s.2⟩
  else none

theorem gS_spec (S : SaturatedSubgroupoid G) (n : Nat) (s : (classifyingDeltaSet G).Simplex n)
    (ρ : (classifyingDeltaSet (restrictDeltaGroupoid G S)).Simplex n) :
    gS S n s = some ρ ↔ s = (inclToTotal S).map n ρ := by
  constructor
  · intro h
    unfold gS at h
    split at h
    · cases h
      exact congrArg (Sigma.mk s.1) (fgt_lift _ _ _ _ s.2).symm
    · cases h
  · intro h
    subst h
    obtain ⟨x, ch⟩ := ρ
    unfold gS
    split
    · exact congrArg some (congrArg (Sigma.mk x) (lift_fgt _ _ _ ch))
    · rename_i h; exact absurd x.2 h

theorem gS_none (S : SaturatedSubgroupoid G) (n : Nat) (s : (classifyingDeltaSet G).Simplex n)
    (h : S.mem n s.1 = false) : gS S n s = none := by
  unfold gS
  rw [dif_neg (by rw [h]; exact Bool.false_ne_true)]

theorem fS_root (S : SaturatedSubgroupoid G) (n : Nat)
    (ρ : (classifyingDeltaSet (restrictDeltaGroupoid G S)).Simplex n) :
    ((inclToTotal S).map n ρ).1 = ρ.1.1 := rfl

theorem fS_inj (S : SaturatedSubgroupoid G) (n : Nat)
    (ρ ρ' : (classifyingDeltaSet (restrictDeltaGroupoid G S)).Simplex n)
    (h : (inclToTotal S).map n ρ = (inclToTotal S).map n ρ') : ρ = ρ' := by
  have h1 := (gS_spec S n _ ρ).2 rfl
  have h2 := (gS_spec S n _ ρ').2 h
  rw [h1] at h2
  exact Option.some.inj h2

theorem inter_l (U V : SaturatedSubgroupoid G) (n : Nat) :
    ∀ x, (interSubgroupoid U V).mem n x = true → U.mem n x = true := by
  intro x h
  dsimp only [interSubgroupoid] at h
  cases h1 : U.mem n x
  · rw [h1] at h; cases h
  · rfl

theorem inter_r (U V : SaturatedSubgroupoid G) (n : Nat) :
    ∀ x, (interSubgroupoid U V).mem n x = true → V.mem n x = true := by
  intro x h
  dsimp only [interSubgroupoid] at h
  cases h2 : V.mem n x
  · rw [h2, Bool.and_false] at h; cases h
  · rfl

theorem comp_left (U V : SaturatedSubgroupoid G) (n : Nat)
    (σ : (classifyingDeltaSet (restrictDeltaGroupoid G (interSubgroupoid U V))).Simplex n) :
    (inclToTotal U).map n ((inclInterLeft U V).map n σ) =
      (inclToTotal (interSubgroupoid U V)).map n σ :=
  congrArg (Sigma.mk σ.1.1) (fgt_inc (G.level n) (inter_l U V n) σ.2)

theorem comp_right (U V : SaturatedSubgroupoid G) (n : Nat)
    (σ : (classifyingDeltaSet (restrictDeltaGroupoid G (interSubgroupoid U V))).Simplex n) :
    (inclToTotal V).map n ((inclInterRight U V).map n σ) =
      (inclToTotal (interSubgroupoid U V)).map n σ :=
  congrArg (Sigma.mk σ.1.1) (fgt_inc (G.level n) (inter_r U V n) σ.2)

end S
end OMA.S_mo_239173

namespace OMA.S_mo_239173

section MVC
variable {G : DeltaGroupoid} (U V : SaturatedSubgroupoid G) (A : AbGroup) (n : Nat)

theorem gS_mem (S : SaturatedSubgroupoid G) (s : (classifyingDeltaSet G).Simplex n)
    (h : gS S n s = none) : S.mem n s.1 = false := by
  cases hm : S.mem n s.1
  · rfl
  · unfold gS at h
    rw [dif_pos hm] at h
    cases h

theorem gS_some (S : SaturatedSubgroupoid G) (s : (classifyingDeltaSet G).Simplex n)
    (h : S.mem n s.1 = true) : gS S n s ≠ none := by
  intro h2
  have := gS_mem n S s h2
  rw [h] at this
  cases this

def gL (τ : (classifyingDeltaSet (restrictDeltaGroupoid G U)).Simplex n) :
    Option ((classifyingDeltaSet (restrictDeltaGroupoid G (interSubgroupoid U V))).Simplex n) :=
  gS (interSubgroupoid U V) n ((inclToTotal U).map n τ)

def gR (τ : (classifyingDeltaSet (restrictDeltaGroupoid G V)).Simplex n) :
    Option ((classifyingDeltaSet (restrictDeltaGroupoid G (interSubgroupoid U V))).Simplex n) :=
  gS (interSubgroupoid U V) n ((inclToTotal V).map n τ)

theorem gL_spec (τ : (classifyingDeltaSet (restrictDeltaGroupoid G U)).Simplex n) ρ :
    gL U V n τ = some ρ ↔ τ = (inclInterLeft U V).map n ρ := by
  unfold gL
  rw [gS_spec, ← comp_left]
  constructor
  · exact fS_inj U n _ _
  · intro h; rw [h]

theorem gR_spec (τ : (classifyingDeltaSet (restrictDeltaGroupoid G V)).Simplex n) ρ :
    gR U V n τ = some ρ ↔ τ = (inclInterRight U V).map n ρ := by
  unfold gR
  rw [gS_spec, ← comp_right]
  constructor
  · exact fS_inj V n _ _
  · intro h; rw [h]

theorem mv_comm (c : ((orbifoldChainComplex (restrictDeltaGroupoid G (interSubgroupoid U V)) A).grp n).Carrier) :
    ((deltaChainMap (inclToTotal U) A).f n).toFun (((deltaChainMap (inclInterLeft U V) A).f n).toFun c) =
    ((deltaChainMap (inclToTotal V) A).f n).toFun (((deltaChainMap (inclInterRight U V) A).f n).toFun c) := by
  induction c using Quot.ind with | _ l =>
  show Quot.mk _ ((l.map (fun p => ((inclInterLeft U V).map n p.1, p.2))).map
      (fun p => ((inclToTotal U).map n p.1, p.2))) =
    Quot.mk _ ((l.map (fun p => ((inclInterRight U V).map n p.1, p.2))).map
      (fun p => ((inclToTotal V).map n p.1, p.2)))
  rw [List.map_map, List.map_map]
  congr 2
  funext p
  show ((inclToTotal U).map n ((inclInterLeft U V).map n p.1), p.2) =
    ((inclToTotal V).map n ((inclInterRight U V).map n p.1), p.2)
  rw [comp_left, comp_right]

theorem mv_inj (c c' : ((orbifoldChainComplex (restrictDeltaGroupoid G (interSubgroupoid U V)) A).grp n).Carrier)
    (h : ((deltaChainMap (inclInterLeft U V) A).f n).toFun c = ((deltaChainMap (inclInterLeft U V) A).f n).toFun c') :
    c = c' := by
  induction c using Quot.ind with | _ l =>
  induction c' using Quot.ind with | _ l' =>
  apply Quot.sound
  intro ρ
  have h1 : listCoeff A (l.map (fun p => ((inclInterLeft U V).map n p.1, p.2))) ((inclInterLeft U V).map n ρ) =
      listCoeff A (l'.map (fun p => ((inclInterLeft U V).map n p.1, p.2))) ((inclInterLeft U V).map n ρ) :=
    lc_of_eq A h _
  rw [lc_push_f A _ _ (gL_spec U V n), lc_push_f A _ _ (gL_spec U V n)] at h1
  exact h1

end MVC
end OMA.S_mo_239173

namespace OMA.S_mo_239173

section MVC
variable {G : DeltaGroupoid} (U V : SaturatedSubgroupoid G) (A : AbGroup) (n : Nat)

theorem mv_ex (p : ((orbifoldChainComplex (restrictDeltaGroupoid G U) A).grp n).Carrier)
    (q : ((orbifoldChainComplex (restrictDeltaGroupoid G V) A).grp n).Carrier)
    (h : ((deltaChainMap (inclToTotal U) A).f n).toFun p + ((deltaChainMap (inclToTotal V) A).f n).toFun q = 0) :
    ∃ c, ((deltaChainMap (inclInterLeft U V) A).f n).toFun c = p ∧
      -(((deltaChainMap (inclInterRight U V) A).f n).toFun c) = q := by
  induction p using Quot.ind with | _ lp =>
  induction q using Quot.ind with | _ lq =>
  have h' : Quot.mk (listEq A) (lp.map (fun p => ((inclToTotal U).map n p.1, p.2)) ++
      lq.map (fun p => ((inclToTotal V).map n p.1, p.2))) = Quot.mk (listEq A) [] := h
  have hc : ∀ s, listCoeff A (lp.map (fun p => ((inclToTotal U).map n p.1, p.2))) s +
      listCoeff A (lq.map (fun p => ((inclToTotal V).map n p.1, p.2))) s = 0 := by
    intro s
    have := lc_of_eq A h' s
    rw [lc_app] at this
    exact this
  refine ⟨Quot.mk _ (lp.filterMap (fun p => (gL U V n p.1).map (fun b => (b, p.2)))), ?_, ?_⟩
  · apply Quot.sound; intro τ
    show listCoeff A ((lp.filterMap (fun p => (gL U V n p.1).map (fun b => (b, p.2)))).map
      (fun p => ((inclInterLeft U V).map n p.1, p.2))) τ = listCoeff A lp τ
    cases hτ : gL U V n τ with
    | none =>
      rw [lc_push_none A _ (gL U V n) (gL_spec U V n) _ τ hτ]
      have hW := gS_mem n (interSubgroupoid U V) _ hτ
      have hVm : V.mem n τ.1.1 = false := by
        have hU : U.mem n τ.1.1 = true := τ.1.2
        change (U.mem n τ.1.1 && V.mem n τ.1.1) = false at hW
        rw [hU, Bool.true_and] at hW; exact hW
      have hgV : gS V n ((inclToTotal U).map n τ) = none := gS_none V n _ hVm
      have := hc ((inclToTotal U).map n τ)
      rw [lc_push_f A _ _ (gS_spec U n), lc_push_none A _ _ (gS_spec V n) _ _ hgV] at this
      grind
    | some ρ =>
      rw [(gL_spec U V n τ ρ).1 hτ, lc_push_f A _ _ (gL_spec U V n), lc_restr A _ _ (gL_spec U V n)]
  · apply Quot.sound; intro τ
    show listCoeff A (((lp.filterMap (fun p => (gL U V n p.1).map (fun b => (b, p.2)))).map
      (fun p => ((inclInterRight U V).map n p.1, p.2))).map (fun p => (p.1, A.neg p.2))) τ = listCoeff A lq τ
    rw [lc_neg]
    cases hτ : gR U V n τ with
    | none =>
      rw [lc_push_none A _ (gR U V n) (gR_spec U V n) _ τ hτ]
      have hW := gS_mem n (interSubgroupoid U V) _ hτ
      have hUm : U.mem n τ.1.1 = false := by
        have hV : V.mem n τ.1.1 = true := τ.1.2
        change (U.mem n τ.1.1 && V.mem n τ.1.1) = false at hW
        rw [hV, Bool.and_true] at hW; exact hW
      have hgU : gS U n ((inclToTotal V).map n τ) = none := gS_none U n _ hUm
      have := hc ((inclToTotal V).map n τ)
      rw [lc_push_none A _ _ (gS_spec U n) _ _ hgU, lc_push_f A _ _ (gS_spec V n)] at this
      grind
    | some ρ =>
      rw [(gR_spec U V n τ ρ).1 hτ, lc_push_f A _ _ (gR_spec U V n), lc_restr A _ _ (gL_spec U V n)]
      have := hc ((inclToTotal U).map n ((inclInterLeft U V).map n ρ))
      rw [lc_push_f A _ _ (gS_spec U n)] at this
      rw [comp_left, ← comp_right U V, lc_push_f A _ _ (gS_spec V n)] at this
      grind

theorem mv_surj (hcov : IsOrbifoldCover G U V) (w : ((orbifoldChainComplex G A).grp n).Carrier) :
    ∃ p q, ((deltaChainMap (inclToTotal U) A).f n).toFun p + ((deltaChainMap (inclToTotal V) A).f n).toFun q = w := by
  induction w using Quot.ind with | _ lw =>
  let pl := lw.filterMap (fun p => (gS U n p.1).map (fun b => (b, p.2)))
  let r := lw ++ (pl.map (fun p => ((inclToTotal U).map n p.1, p.2))).map (fun p => (p.1, A.neg p.2))
  let ql := r.filterMap (fun p => (gS V n p.1).map (fun b => (b, p.2)))
  refine ⟨Quot.mk _ pl, Quot.mk _ ql, ?_⟩
  apply Quot.sound; intro s
  show listCoeff A (pl.map (fun p => ((inclToTotal U).map n p.1, p.2)) ++
    ql.map (fun p => ((inclToTotal V).map n p.1, p.2))) s = listCoeff A lw s
  rw [lc_app]
  cases hU : gS U n s with
  | none =>
    rw [lc_push_none A _ _ (gS_spec U n) _ _ hU]
    have hUm := gS_mem n U s hU
    have hVm : V.mem n s.1 = true := by
      cases hcov n s.1 with
      | inl h => rw [h] at hUm; cases hUm
      | inr h => exact h
    cases hV : gS V n s with
    | none => exact absurd hV (gS_some n V s hVm)
    | some ρ' =>
      obtain rfl := (gS_spec V n s ρ').1 hV
      rw [lc_push_f A _ _ (gS_spec V n), lc_restr A _ _ (gS_spec V n), lc_app, lc_neg,
        lc_push_none A _ _ (gS_spec U n) _ _ hU]
      grind
  | some ρ =>
    obtain rfl := (gS_spec U n s ρ).1 hU
    rw [lc_push_f A _ _ (gS_spec U n), lc_restr A _ _ (gS_spec U n)]
    cases hV : gS V n ((inclToTotal U).map n ρ) with
    | none => rw [lc_push_none A _ _ (gS_spec V n) _ _ hV]; grind
    | some ρ' =>
      have e := (gS_spec V n _ ρ').1 hV
      rw [e, lc_push_f A _ _ (gS_spec V n), lc_restr A _ _ (gS_spec V n), ← e, lc_app, lc_neg,
        lc_push_f A _ _ (gS_spec U n), lc_restr A _ _ (gS_spec U n)]
      grind

end MVC
end OMA.S_mo_239173

namespace OMA.S_mo_239173

noncomputable def mvd {G : DeltaGroupoid} (U V : SaturatedSubgroupoid G) (hcov : IsOrbifoldCover G U V)
    (A : AbGroup) : MVD where
  K := orbifoldChainComplex (restrictDeltaGroupoid G (interSubgroupoid U V)) A
  P := orbifoldChainComplex (restrictDeltaGroupoid G U) A
  Q := orbifoldChainComplex (restrictDeltaGroupoid G V) A
  M := orbifoldChainComplex G A
  i := deltaChainMap (inclInterLeft U V) A
  j := deltaChainMap (inclInterRight U V) A
  k := deltaChainMap (inclToTotal U) A
  l := deltaChainMap (inclToTotal V) A
  hcomm n c := mv_comm U V A n c
  hinj n c h _ := mv_inj U V A n c _ (h.trans (hm_zero _).symm)
  hex n p q h := mv_ex U V A n p q h
  hsurj n w := mv_surj U V A n hcov w

theorem part1 : ∀ (G : DeltaGroupoid) (U V : SaturatedSubgroupoid G) (_ : IsOrbifoldCover G U V) (A : AbGroup),
      (∀ n : Nat,
        (∀ c₁ c₂, (mvChainAlpha U V A n).toFun c₁ = (mvChainAlpha U V A n).toFun c₂ → c₁ = c₂) ∧
        (∀ p, (mvChainBeta U V A n).toFun p = ((orbifoldChainComplex G A).grp n).zero ↔
              ∃ c, (mvChainAlpha U V A n).toFun c = p) ∧
        (∀ w, ∃ p, (mvChainBeta U V A n).toFun p = w)) ∧
      ∃ conn : ∀ n : Nat,
        AbHom (orbifoldHomology G A (n + 1))
              (orbifoldHomology (restrictDeltaGroupoid G (interSubgroupoid U V)) A n),
        IsMayerVietorisLES G U V A conn := by
  intro G U V hcov A
  refine ⟨fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c1 c2 h
    exact mv_inj U V A n c1 c2 (congrArg Prod.fst h)
  · intro p
    constructor
    · intro h
      obtain ⟨c, h1, h2⟩ := mv_ex U V A n p.1 p.2 h
      exact ⟨c, Prod.ext h1 h2⟩
    · intro ⟨c, hc⟩
      rw [← hc]
      show ((deltaChainMap (inclToTotal U) A).f n).toFun (((deltaChainMap (inclInterLeft U V) A).f n).toFun c) +
        ((deltaChainMap (inclToTotal V) A).f n).toFun (-(((deltaChainMap (inclInterRight U V) A).f n).toFun c)) = 0
      rw [hm_neg, mv_comm]
      grind
  · intro w
    obtain ⟨p, q, h⟩ := mv_surj U V A n hcov w
    exact ⟨(p, q), h⟩
  · let D := mvd U V hcov A
    exact ⟨D.conn, fun n p => D.e1 n p, fun n w => D.e2 n w, fun n c => D.e3 n c, fun w => D.e4 w⟩

theorem part2 : ∀ (Γ : SmallGroup) (act : DeltaGroupAction Γ)
       (U V : InvariantSubDelta act)
       (_ : ∀ n σ, U.mem n σ = true ∨ V.mem n σ = true)
       (A : AbGroup),
      ∃ (sU sV : SaturatedSubgroupoid (actionDeltaGroupoid Γ act)),
        (∀ n σ, sU.mem n σ = U.mem n σ) ∧
        (∀ n σ, sV.mem n σ = V.mem n σ) ∧
        IsOrbifoldCover (actionDeltaGroupoid Γ act) sU sV ∧
        ∃ conn : ∀ n : Nat,
          AbHom (orbifoldHomology (actionDeltaGroupoid Γ act) A (n + 1))
                (orbifoldHomology (restrictDeltaGroupoid (actionDeltaGroupoid Γ act)
                  (interSubgroupoid sU sV)) A n),
          IsMayerVietorisLES (actionDeltaGroupoid Γ act) sU sV A conn := by
  intro Γ act U V hcov A
  let sU : SaturatedSubgroupoid (actionDeltaGroupoid Γ act) :=
    { mem := U.mem
      saturated := fun n {x y} f => by
        have h : act.act n f.1 x = y := f.2
        rw [← h]; exact (U.invariant n f.1 x).symm
      closed_face := fun i x h => U.closed_face i x h }
  let sV : SaturatedSubgroupoid (actionDeltaGroupoid Γ act) :=
    { mem := V.mem
      saturated := fun n {x y} f => by
        have h : act.act n f.1 x = y := f.2
        rw [← h]; exact (V.invariant n f.1 x).symm
      closed_face := fun i x h => V.closed_face i x h }
  have hc : IsOrbifoldCover (actionDeltaGroupoid Γ act) sU sV := fun n x => hcov n x
  exact ⟨sU, sV, fun _ _ => rfl, fun _ _ => rfl, hc, (part1 _ sU sV hc A).2⟩

end OMA.S_mo_239173

namespace OMA.S_mo_239173

section FC
variable {α : Type} [DecidableEq α] (A : AbGroup)

theorem cf_add (y : α) (a b : (freeChainAb α A).Carrier) :
    cfAt A y (a + b) = cfAt A y a + cfAt A y b := by
  induction a using Quot.ind with | _ l₁ =>
  induction b using Quot.ind with | _ l₂ =>
  exact lc_app A l₁ l₂ y

theorem cf_neg (y : α) (a : (freeChainAb α A).Carrier) :
    cfAt A y (-a) = -(cfAt A y a) := by
  induction a using Quot.ind with | _ l =>
  exact lc_neg A l y

theorem cf_zero (y : α) : cfAt A y (0 : (freeChainAb α A).Carrier) = 0 := rfl

theorem fc_ext (a b : (freeChainAb α A).Carrier) (h : ∀ y, cfAt A y a = cfAt A y b) : a = b := by
  induction a using Quot.ind with | _ l₁ =>
  induction b using Quot.ind with | _ l₂ =>
  exact Quot.sound h

theorem cf_single (y s : α) (a : A.Carrier) :
    cfAt A y (Quot.mk (listEq A) [(s, a)]) = if s = y then a else 0 := by
  show (if s = y then a + 0 else 0) = _
  split <;> grind

theorem cf_single_pos (y : α) (a : A.Carrier) :
    cfAt A y (Quot.mk (listEq A) [(y, a)]) = a := by
  rw [cf_single, if_pos rfl]

theorem cf_single_neg (y s : α) (a : A.Carrier) (h : s ≠ y) :
    cfAt A y (Quot.mk (listEq A) [(s, a)]) = 0 := by
  rw [cf_single, if_neg h]

end FC

theorem push_single {α β : Type} [DecidableEq α] [DecidableEq β] (A : AbGroup) (f : α → β) (s : α) (a : A.Carrier) :
    (mapFreeChain A f).toFun (Quot.mk (listEq A) [(s, a)]) = Quot.mk (listEq A) [(f s, a)] := rfl

theorem dB1 (X : DeltaSet) (A : AbGroup) (c : (freeChainAb (X.Simplex 2) A).Carrier) :
    (deltaBoundary X A 1).toFun c =
      ((0 + (mapFreeChain A (X.face 0)).toFun c) + -((mapFreeChain A (X.face 1)).toFun c)) +
        (mapFreeChain A (X.face 2)).toFun c := rfl

theorem dB0 (X : DeltaSet) (A : AbGroup) (c : (freeChainAb (X.Simplex 1) A).Carrier) :
    (deltaBoundary X A 0).toFun c =
      (0 + (mapFreeChain A (X.face 0)).toFun c) + -((mapFreeChain A (X.face 1)).toFun c) := rfl

theorem dB_sum (X : DeltaSet) (A : AbGroup) (n : Nat) (a b : (freeChainAb (X.Simplex (n + 1)) A).Carrier) :
    (deltaBoundary X A n).toFun (a + b) = (deltaBoundary X A n).toFun a + (deltaBoundary X A n).toFun b :=
  hm_add _ a b

-- Part 3a: H_1(pt; Z) = 0
theorem part3a : ∀ x : (homologyAb (deltaChainComplex ptDeltaSet intAb) 1).Carrier,
    x = (homologyAb (deltaChainComplex ptDeltaSet intAb) 1).zero := by
  intro x
  induction x using Quot.ind with | _ z =>
  obtain ⟨c, hc⟩ := z
  refine (hmlg_iff _ _ _ _).2 ⟨c, ?_⟩
  show (deltaBoundary ptDeltaSet intAb 1).toFun c = c + -(0 : ((deltaChainComplex ptDeltaSet intAb).grp 1).Carrier)
  have e0 : c + -(0 : ((deltaChainComplex ptDeltaSet intAb).grp 1).Carrier) = c := by grind
  rw [e0]
  refine (dB1 ptDeltaSet intAb c).trans ?_
  have hpush : ∀ (i : Fin 3) (c : (freeChainAb (ptDeltaSet.Simplex 2) intAb).Carrier),
      (mapFreeChain intAb (ptDeltaSet.face i)).toFun c = c := by
    intro i c
    induction c using Quot.ind with | _ l =>
    apply Quot.sound
    intro y
    show listCoeff intAb (l.map (fun p => (ptDeltaSet.face i p.1, p.2))) y = listCoeff intAb l y
    induction l with
    | nil => rfl
    | cons p tl ih => exact congrArg (fun t => p.2 + t) ih
  rw [hpush 0 c, hpush 1 c, hpush 2 c]
  have gen : ∀ (H : AbGroup) (x : H.Carrier), 0 + x + -x + x = x := by intro H x; grind
  exact gen _ c

end OMA.S_mo_239173

namespace OMA.S_mo_239173

abbrev GP := actionDeltaGroupoid z2Group ptZ2Action
abbrev BP := classifyingDeltaSet GP

def pe (g : Bool) : BP.Simplex 1 :=
  ⟨PUnit.unit, NerveChain.cons (G := GP.level 1) (y := PUnit.unit)
    (⟨g, rfl⟩ : (GP.level 1).Mor PUnit.unit PUnit.unit) (NerveChain.nil (G := GP.level 1) PUnit.unit)⟩

def pt2 (g h : Bool) : BP.Simplex 2 :=
  ⟨PUnit.unit, NerveChain.cons (G := GP.level 2) (y := PUnit.unit)
    (⟨g, rfl⟩ : (GP.level 2).Mor PUnit.unit PUnit.unit)
    (NerveChain.cons (G := GP.level 2) (y := PUnit.unit)
      (⟨h, rfl⟩ : (GP.level 2).Mor PUnit.unit PUnit.unit) (NerveChain.nil (G := GP.level 2) PUnit.unit))⟩

def pv : BP.Simplex 0 := ⟨PUnit.unit, NerveChain.nil (G := GP.level 0) PUnit.unit⟩

theorem pf0 (g h : Bool) : BP.face 0 (pt2 g h) = pe h := rfl
theorem pf1 (g h : Bool) : BP.face 1 (pt2 g h) = pe (xor h g) := rfl
theorem pf2 (g h : Bool) : BP.face 2 (pt2 g h) = pe g := rfl
theorem pg0 (g : Bool) : BP.face 0 (pe g) = pv := rfl
theorem pg1 (g : Bool) : BP.face 1 (pe g) = pv := rfl

theorem pv_eq (s : BP.Simplex 0) : s = pv := by
  obtain ⟨x, ch⟩ := s
  cases ch
  rfl

theorem pe_eq (s : BP.Simplex 1) : ∃ g, s = pe g := by
  obtain ⟨x, ch⟩ := s
  cases ch with
  | cons f rest =>
    cases rest
    obtain ⟨g, hg⟩ := f
    exact ⟨g, rfl⟩

theorem pt2_eq (s : BP.Simplex 2) : ∃ g h, s = pt2 g h := by
  obtain ⟨x, ch⟩ := s
  cases ch with
  | cons f rest =>
    cases rest with
    | cons f2 rest2 =>
      cases rest2
      obtain ⟨g, hg⟩ := f
      obtain ⟨h, hh⟩ := f2
      exact ⟨g, h, rfl⟩

def pval : BP.Simplex 1 → Bool
  | ⟨_, .cons f _⟩ => f.1

theorem pe_inj (g h : Bool) (e : pe g = pe h) : g = h := congrArg pval e

theorem cf_pe (g h : Bool) (a : intAb.Carrier) :
    cfAt intAb (pe g) (Quot.mk (listEq intAb) [(pe h, a)]) = if h = g then a else 0 := by
  rw [cf_single]
  by_cases hh : h = g
  · rw [if_pos hh, if_pos (congrArg pe hh)]
  · rw [if_neg hh, if_neg (fun e => hh (pe_inj _ _ e))]

theorem cf_push1 {α β : Type} [DecidableEq α] [DecidableEq β] (A : AbGroup) (f : α → β) (y : β) (s : α)
    (a : A.Carrier) :
    cfAt A y ((mapFreeChain A f).toFun (Quot.mk (listEq A) [(s, a)])) = if f s = y then a else 0 :=
  cf_single A y (f s) a

theorem ite_pe (g h : Bool) (a : intAb.Carrier) :
    (if pe h = pe g then a else 0) = if h = g then a else 0 := by
  by_cases hh : h = g
  · rw [if_pos hh, if_pos (congrArg pe hh)]
  · rw [if_neg hh, if_neg (fun e => hh (pe_inj _ _ e))]

theorem iadd (a b : intAb.Carrier) : a + b = ((a : Int) + (b : Int) : Int) := rfl
theorem ineg (a : intAb.Carrier) : -a = (-(a : Int) : Int) := rfl
theorem izero : (0 : intAb.Carrier) = (0 : Int) := rfl

theorem cf_bd_single (g' g h : Bool) (a : intAb.Carrier) :
    cfAt intAb (pe g') ((deltaBoundary BP intAb 1).toFun (Quot.mk (listEq intAb) [(pt2 g h, a)])) =
      (if h = g' then a else 0) + -(if xor h g = g' then a else 0) + (if g = g' then a else 0) := by
  refine (congrArg (cfAt intAb (pe g')) (dB1 BP intAb _)).trans ?_
  rw [cf_add, cf_add, cf_add, cf_neg, cf_zero, cf_push1, cf_push1, cf_push1,
    pf0, pf1, pf2, ite_pe, ite_pe, ite_pe]
  cases g' <;> cases g <;> cases h <;> simp <;> grind

end OMA.S_mo_239173

namespace OMA.S_mo_239173

theorem dsplit (X : DeltaSet) (A : AbGroup) (n : Nat) (p : X.Simplex (n + 1) × A.Carrier)
    (tl : List (X.Simplex (n + 1) × A.Carrier)) :
    (deltaBoundary X A n).toFun (Quot.mk (listEq A) (p :: tl)) =
      (deltaBoundary X A n).toFun (Quot.mk (listEq A) [p]) +
        (deltaBoundary X A n).toFun (Quot.mk (listEq A) tl) :=
  (deltaBoundary X A n).map_add (Quot.mk (listEq A) [p]) (Quot.mk (listEq A) tl)

theorem dnil (X : DeltaSet) (A : AbGroup) (n : Nat) (y : X.Simplex n) :
    cfAt A y ((deltaBoundary X A n).toFun (Quot.mk (listEq A) [])) = 0 := by
  have h : (deltaBoundary X A n).toFun (Quot.mk (listEq A) []) = 0 := hm_zero _
  rw [h]; rfl

def toI (x : intAb.Carrier) : Int := x

theorem par_key (a c : Int) (g h : Bool) (hc : c % 2 = 0) :
    (((if h = true then a else 0) + -(if (xor h g) = true then a else 0) + (if g = true then a else 0)) + c) % 2 = 0 := by
  cases g <;> cases h <;> simp <;> omega

theorem even_bd (b : (freeChainAb (BP.Simplex 2) intAb).Carrier) :
    toI (cfAt intAb (pe true) ((deltaBoundary BP intAb 1).toFun b)) % 2 = 0 := by
  induction b using Quot.ind with | _ l =>
  induction l with
  | nil => rw [dnil]; rfl
  | cons p tl ih =>
    rw [dsplit, cf_add]
    obtain ⟨σ, a⟩ := p
    obtain ⟨g, h, rfl⟩ := pt2_eq σ
    rw [cf_bd_single]
    exact par_key a (toI (cfAt intAb (pe true) ((deltaBoundary BP intAb 1).toFun (Quot.mk (listEq intAb) tl)))) g h ih

theorem par_key2 (u v w : Int) (h1 : w = u + -v) (h2 : w % 2 = 0) : u % 2 = v % 2 := by omega

def ppar : (homologyAb (deltaChainComplex BP intAb) 1).Carrier → Int :=
  Quot.lift (fun z => toI (cfAt intAb (pe true) z.1) % 2) (fun z z' hb => by
    obtain ⟨b, hb⟩ := hb
    have hb' : (deltaBoundary BP intAb 1).toFun b = z.1 + -z'.1 := hb
    have h1 : cfAt intAb (pe true) ((deltaBoundary BP intAb 1).toFun b) =
        cfAt intAb (pe true) z.1 + -(cfAt intAb (pe true) z'.1) := by
      rw [hb']
      exact (cf_add intAb (pe true) z.1 (-z'.1)).trans
        (congrArg (fun t => cfAt intAb (pe true) z.1 + t) (cf_neg intAb (pe true) z'.1))
    exact par_key2 (toI (cfAt intAb (pe true) z.1)) (toI (cfAt intAb (pe true) z'.1))
      (toI (cfAt intAb (pe true) ((deltaBoundary BP intAb 1).toFun b))) h1 (even_bd b))

end OMA.S_mo_239173

namespace OMA.S_mo_239173

abbrev FC1 := (freeChainAb (BP.Simplex 1) intAb).Carrier
abbrev FC2 := (freeChainAb (BP.Simplex 2) intAb).Carrier

def one' : intAb.Carrier := (1 : Int)

def cx : FC1 := Quot.mk _ [(pe true, one')]

theorem cf_cx (g : Bool) : cfAt intAb (pe g) cx = if true = g then one' else 0 := cf_pe g true one'

theorem fc_ext1 (a b : FC1) (h : ∀ g, cfAt intAb (pe g) a = cfAt intAb (pe g) b) : a = b := by
  apply fc_ext
  intro y
  obtain ⟨g, rfl⟩ := pe_eq y
  exact h g

theorem cx_cyc : isCycle (deltaChainComplex BP intAb) 1 cx := by
  show (deltaBoundary BP intAb 0).toFun cx = 0
  apply fc_ext
  intro y
  obtain rfl := pv_eq y
  refine (congrArg (cfAt intAb pv) (dB0 BP intAb _)).trans ?_
  show cfAt intAb pv (0 + (mapFreeChain intAb (BP.face 0)).toFun (Quot.mk _ [(pe true, one')]) +
    -((mapFreeChain intAb (BP.face 1)).toFun (Quot.mk _ [(pe true, one')]))) =
    cfAt intAb pv (0 : (freeChainAb (BP.Simplex 0) intAb).Carrier)
  rw [cf_add, cf_add, cf_neg, cf_zero, cf_push1, cf_push1, pg0, pg1, if_pos rfl]
  grind

def xH : (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).Carrier :=
  Quot.mk _ ⟨cx, cx_cyc⟩

theorem xH_ne : xH ≠ (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero := by
  intro h
  have h2 := congrArg ppar h
  change toI (cfAt intAb (pe true) cx) % 2 = toI (cfAt intAb (pe true) (Quot.mk (listEq intAb) [])) % 2 at h2
  rw [cf_cx, if_pos rfl] at h2
  exact absurd h2 (by decide)

theorem bd_two (g : Bool) (a b : intAb.Carrier) :
    cfAt intAb (pe g) ((deltaBoundary BP intAb 1).toFun
      (Quot.mk (listEq intAb) [(pt2 false false, a), (pt2 true true, b)])) =
    if g = true then b + b else a + -b := by
  rw [dsplit, dsplit, cf_add, cf_add, cf_bd_single, cf_bd_single, dnil]
  cases g <;> simp <;> grind

theorem xH_two : (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).add xH xH =
    (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero := by
  refine (hmlg_iff _ _ _ _).2 ⟨Quot.mk (listEq intAb) [(pt2 false false, one'), (pt2 true true, one')], ?_⟩
  show (deltaBoundary BP intAb 1).toFun _ = (cx + cx) + -(0 : FC1)
  have e : ∀ (H : AbGroup) (x : H.Carrier), x + -0 = x := by intro H x; grind
  rw [e]
  apply fc_ext1
  intro g
  rw [bd_two, cf_add, cf_cx]
  cases g <;> simp <;> grind

theorem split_key (b : Int) : ∃ m r : Int, b = m + m + r ∧ (r = 0 ∨ r = 1) :=
  ⟨b / 2, b % 2, by omega, by omega⟩

theorem xH_all (y : (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).Carrier) :
    y = (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∨ y = xH := by
  induction y using Quot.ind with | _ z =>
  obtain ⟨c0, hc⟩ := z
  obtain ⟨c, hcc⟩ : ∃ c : FC1, c = c0 := ⟨c0, rfl⟩
  subst hcc
  obtain ⟨m, r, hβ, hr⟩ : ∃ m r : intAb.Carrier, cfAt intAb (pe true) c = m + m + r ∧ (r = 0 ∨ r = one') :=
    split_key (toI (cfAt intAb (pe true) c))
  have hd : ∀ g, cfAt intAb (pe g) ((deltaBoundary BP intAb 1).toFun
      (Quot.mk (listEq intAb) [(pt2 false false, cfAt intAb (pe false) c + m), (pt2 true true, m)])) =
      if g = true then m + m else (cfAt intAb (pe false) c + m) + -m := fun g => bd_two g _ _
  have e : ∀ (H : AbGroup) (x : H.Carrier), x + -0 = x := by intro H x; grind
  cases hr with
  | inl hr0 =>
    left
    refine (hmlg_iff _ _ _ _).2 ⟨Quot.mk (listEq intAb)
      [(pt2 false false, cfAt intAb (pe false) c + m), (pt2 true true, m)], ?_⟩
    show (deltaBoundary BP intAb 1).toFun _ = c + -(0 : FC1)
    rw [e]
    apply fc_ext1
    intro g
    rw [hd]
    cases g <;> simp <;> grind
  | inr hr1 =>
    right
    refine (hmlg_iff _ _ _ _).2 ⟨Quot.mk (listEq intAb)
      [(pt2 false false, cfAt intAb (pe false) c + m), (pt2 true true, m)], ?_⟩
    show (deltaBoundary BP intAb 1).toFun _ = c + -cx
    apply fc_ext1
    intro g
    have hR : cfAt intAb (pe g) (c + -cx) = cfAt intAb (pe g) c + -(cfAt intAb (pe g) cx) :=
      (cf_add intAb (pe g) c (-cx)).trans (congrArg (fun t => cfAt intAb (pe g) c + t) (cf_neg intAb (pe g) cx))
    rw [hd, hR, cf_cx]
    cases g <;> simp <;> grind

theorem part3 :
    ((∀ x : (homologyAb (deltaChainComplex ptDeltaSet intAb) 1).Carrier,
        x = (homologyAb (deltaChainComplex ptDeltaSet intAb) 1).zero) ∧
     (∃ x : (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).Carrier,
        x ≠ (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∧
        (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).add x x =
          (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∧
        ∀ y : (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).Carrier,
          y = (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∨ y = x)) :=
  ⟨part3a, xH, xH_ne, xH_two, xH_all⟩

end OMA.S_mo_239173

namespace OMA.S_mo_239173

abbrev GC := actionDeltaGroupoid z2Group circleZ2Action

theorem circ_cover : IsOrbifoldCover GC circleCoverU circleCoverV := by
  intro n x
  cases n with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero =>
      cases x with
      | false => exact Or.inl rfl
      | true => exact Or.inr rfl
    | succ j => exact Or.inl rfl

section Gen
variable (S : SaturatedSubgroupoid GC) (h0 : ∀ b, S.mem 0 b = true)

def sv (b : Bool) : (classifyingDeltaSet (restrictDeltaGroupoid GC S)).Simplex 0 :=
  ⟨⟨b, h0 b⟩, NerveChain.nil (G := (restrictDeltaGroupoid GC S).level 0) ⟨b, h0 b⟩⟩

def se (e : Bool) (he : S.mem 1 e = true) : (classifyingDeltaSet (restrictDeltaGroupoid GC S)).Simplex 1 :=
  ⟨⟨e, he⟩, NerveChain.cons (G := (restrictDeltaGroupoid GC S).level 1) (y := ⟨e, he⟩)
    (⟨false, rfl⟩ : ((restrictDeltaGroupoid GC S).level 1).Mor ⟨e, he⟩ ⟨e, he⟩)
    (NerveChain.nil (G := (restrictDeltaGroupoid GC S).level 1) ⟨e, he⟩)⟩

theorem se_f0 (e : Bool) (he : S.mem 1 e = true) :
    (classifyingDeltaSet (restrictDeltaGroupoid GC S)).face 0 (se S e he) = sv S h0 true := rfl

theorem se_f1 (e : Bool) (he : S.mem 1 e = true) :
    (classifyingDeltaSet (restrictDeltaGroupoid GC S)).face 1 (se S e he) = sv S h0 false := rfl

theorem sv_eq (y : (classifyingDeltaSet (restrictDeltaGroupoid GC S)).Simplex 0) : ∃ b, y = sv S h0 b := by
  obtain ⟨x, ch⟩ := y
  cases ch
  exact ⟨x.1, rfl⟩

theorem sv_inj (b b' : Bool) (h : sv S h0 b = sv S h0 b') : b = b' := congrArg (fun s => s.1.1) h

theorem ite_sv (b b' : Bool) (a : intAb.Carrier) :
    (if sv S h0 b = sv S h0 b' then a else 0) = if b = b' then a else 0 := by
  by_cases hh : b = b'
  · rw [if_pos hh, if_pos (congrArg (sv S h0) hh)]
  · rw [if_neg hh, if_neg (fun e => hh (sv_inj S h0 _ _ e))]

theorem cf_se (b' e : Bool) (he : S.mem 1 e = true) (a : intAb.Carrier) :
    cfAt intAb (sv S h0 b') ((deltaBoundary (classifyingDeltaSet (restrictDeltaGroupoid GC S)) intAb 0).toFun
      (Quot.mk (listEq intAb) [(se S e he, a)])) =
    0 + (if true = b' then a else 0) + -(if false = b' then a else 0) := by
  refine (congrArg (cfAt intAb (sv S h0 b')) (dB0 _ intAb _)).trans ?_
  rw [cf_add, cf_add, cf_neg, cf_zero, cf_push1, cf_push1, se_f0 S h0, se_f1 S h0, ite_sv, ite_sv]

theorem cf_sv2 (b' : Bool) (a c : intAb.Carrier) :
    cfAt intAb (sv S h0 b') (Quot.mk (listEq intAb) [(sv S h0 false, a), (sv S h0 true, c)]) =
    (if false = b' then a else 0) + (if true = b' then c else 0) := by
  refine (cf_add intAb (sv S h0 b') (Quot.mk _ [(sv S h0 false, a)]) (Quot.mk _ [(sv S h0 true, c)])).trans ?_
  rw [cf_single, cf_single, ite_sv, ite_sv]

end Gen
end OMA.S_mo_239173

namespace OMA.S_mo_239173

abbrev CW := interSubgroupoid circleCoverU circleCoverV

def mone' : intAb.Carrier := (-1 : Int)

theorem hmo : mone' = -one' := rfl

theorem hW0 : ∀ b, CW.mem 0 b = true := fun _ => rfl
theorem hU0 : ∀ b, circleCoverU.mem 0 b = true := fun _ => rfl
theorem hV0 : ∀ b, circleCoverV.mem 0 b = true := fun _ => rfl

def zW : ((orbifoldChainComplex (restrictDeltaGroupoid GC CW) intAb).grp 0).Carrier :=
  Quot.mk _ [(sv CW hW0 false, one'), (sv CW hW0 true, mone')]

def c0 : (orbifoldHomology (restrictDeltaGroupoid GC CW) intAb 0).Carrier :=
  Quot.mk _ ⟨zW, trivial⟩

theorem dW (b : ((orbifoldChainComplex (restrictDeltaGroupoid GC CW) intAb).grp 1).Carrier) :
    ((orbifoldChainComplex (restrictDeltaGroupoid GC CW) intAb).d 0).toFun b = 0 := by
  induction b using Quot.ind with | _ l =>
  cases l with
  | nil => exact hm_zero _
  | cons p tl =>
    exfalso
    obtain ⟨⟨⟨e, he⟩, ch⟩, a⟩ := p
    cases e <;> cases he

theorem xm0 : ∀ (H : AbGroup) (x : H.Carrier), x + -0 = x := by intro H x; grind

theorem c0_ne : c0 ≠ (orbifoldHomology (restrictDeltaGroupoid GC CW) intAb 0).zero := by
  intro h
  obtain ⟨b, hb⟩ := (hmlg_iff _ _ _ _).1 h
  change ((orbifoldChainComplex (restrictDeltaGroupoid GC CW) intAb).d 0).toFun b = zW + -0 at hb
  rw [xm0, dW] at hb
  have h1 := congrArg (cfAt intAb (sv CW hW0 false)) hb
  change cfAt intAb (sv CW hW0 false) (0 : (freeChainAb ((classifyingDeltaSet (restrictDeltaGroupoid GC CW)).Simplex 0) intAb).Carrier) =
    cfAt intAb (sv CW hW0 false) (Quot.mk (listEq intAb) [(sv CW hW0 false, one'), (sv CW hW0 true, mone')]) at h1
  rw [cf_sv2] at h1
  have h2 := congrArg toI h1
  exact absurd h2 (by decide)

theorem alpha_c0 : (mvHomologyAlpha circleCoverU circleCoverV intAb 0).toFun c0 =
    (prodAb (orbifoldHomology (restrictDeltaGroupoid GC circleCoverU) intAb 0)
      (orbifoldHomology (restrictDeltaGroupoid GC circleCoverV) intAb 0)).zero := by
  refine Prod.ext ?_ ?_
  · refine (hmlg_iff _ _ _ _).2 ⟨Quot.mk (listEq intAb) [(se circleCoverU false rfl, mone')], ?_⟩
    show (deltaBoundary (classifyingDeltaSet (restrictDeltaGroupoid GC circleCoverU)) intAb 0).toFun _ =
      ((deltaChainMap (inclInterLeft circleCoverU circleCoverV) intAb).f 0).toFun zW +
        -(0 : ((deltaChainComplex (classifyingDeltaSet (restrictDeltaGroupoid GC circleCoverU)) intAb).grp 0).Carrier)
    rw [xm0]
    apply fc_ext
    intro y
    obtain ⟨b', rfl⟩ := sv_eq circleCoverU hU0 y
    refine (cf_se circleCoverU hU0 b' false rfl mone').trans ?_
    show _ = cfAt intAb (sv circleCoverU hU0 b')
      (Quot.mk (listEq intAb) [(sv circleCoverU hU0 false, one'), (sv circleCoverU hU0 true, mone')])
    rw [cf_sv2, hmo]
    cases b' <;> simp <;> grind
  · refine (hmlg_iff _ _ _ _).2 ⟨Quot.mk (listEq intAb) [(se circleCoverV true rfl, one')], ?_⟩
    show (deltaBoundary (classifyingDeltaSet (restrictDeltaGroupoid GC circleCoverV)) intAb 0).toFun _ =
      -(((deltaChainMap (inclInterRight circleCoverU circleCoverV) intAb).f 0).toFun zW) +
        -(0 : ((deltaChainComplex (classifyingDeltaSet (restrictDeltaGroupoid GC circleCoverV)) intAb).grp 0).Carrier)
    rw [xm0]
    apply fc_ext
    intro y
    obtain ⟨b', rfl⟩ := sv_eq circleCoverV hV0 y
    refine (cf_se circleCoverV hV0 b' true rfl one').trans ?_
    refine Eq.trans ?_ (cf_neg intAb (sv circleCoverV hV0 b')
      (Quot.mk (listEq intAb) [(sv circleCoverV hV0 false, one'), (sv circleCoverV hV0 true, mone')])).symm
    rw [cf_sv2, hmo]
    cases b' <;> simp <;> grind

theorem part4 :
    (IsOrbifoldCover (actionDeltaGroupoid z2Group circleZ2Action) circleCoverU circleCoverV ∧
     ∀ conn : ∀ n : Nat,
       AbHom (orbifoldHomology (actionDeltaGroupoid z2Group circleZ2Action) intAb (n + 1))
             (orbifoldHomology (restrictDeltaGroupoid (actionDeltaGroupoid z2Group circleZ2Action)
               (interSubgroupoid circleCoverU circleCoverV)) intAb n),
       IsMayerVietorisLES (actionDeltaGroupoid z2Group circleZ2Action) circleCoverU circleCoverV intAb conn →
       ∃ z : (orbifoldHomology (actionDeltaGroupoid z2Group circleZ2Action) intAb 1).Carrier,
         (conn 0).toFun z ≠
           (orbifoldHomology (restrictDeltaGroupoid (actionDeltaGroupoid z2Group circleZ2Action)
             (interSubgroupoid circleCoverU circleCoverV)) intAb 0).zero) := by
  refine ⟨circ_cover, fun conn hL => ?_⟩
  obtain ⟨w, hw⟩ := (hL.2.2.1 0 c0).1 alpha_c0
  exact ⟨w, by rw [hw]; exact c0_ne⟩

end OMA.S_mo_239173

theorem OMA.solution : type_of% @OMA.S_mo_239173.main :=
  ⟨OMA.S_mo_239173.part1, OMA.S_mo_239173.part2, OMA.S_mo_239173.part3, OMA.S_mo_239173.part4⟩
