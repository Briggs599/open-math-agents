import OMAStatements.S_mo_415320

namespace OMA.S_mo_415320.D185
open OMA.S_mo_415320
def eh {S : Cat} {a b : S.Obj} (h : a = b) : S.Hom a b := h ▸ S.id a
theorem ehs {S : Cat} {a : S.Obj} (h : a = a) : eh h = S.id a := rfl
theorem ehc {S : Cat} {a b c : S.Obj} (h1 : a = b) (h2 : b = c) : S.comp (eh h2) (eh h1) = eh (h1.trans h2) := by
  cases h1; cases h2; exact S.id_comp _
theorem ehc' {S : Cat} {z a b c : S.Obj} (h1 : a = b) (h2 : b = c) (f : S.Hom z a) :
    S.comp (eh h2) (S.comp (eh h1) f) = S.comp (eh (h1.trans h2)) f := by rw [← S.comp_assoc, ehc]
theorem oe {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (f : S.Hom a₁ b₁) (g : S.Hom a₂ b₂) :
    OverEq ha hb f g ↔ f = S.comp (eh hb.symm) (S.comp g (eh ha)) := by
  cases ha; cases hb
  show f = g ↔ f = S.comp (S.id _) (S.comp g (S.id _))
  rw [S.id_comp, S.comp_id]
theorem fo {E S : Cat} {p : Fun E S} {s : S.Obj} {x y : FiberObj p s} (u : FiberHom p x y) :
    p.map u.mor = eh (x.over.trans y.over.symm) := by
  rw [(oe _ _ _ _).1 u.over, S.id_comp, ehc]
def mkFH {E S : Cat} {p : Fun E S} {s : S.Obj} {x y : FiberObj p s} (m : E.Hom x.ob y.ob)
    (h : p.map m = eh (x.over.trans y.over.symm)) : FiberHom p x y :=
  ⟨m, (oe _ _ _ _).2 (by rw [h, S.id_comp, ehc])⟩
theorem fhx {E S : Cat} {p : Fun E S} {s : S.Obj} {x y : FiberObj p s} {u v : FiberHom p x y}
    (h : u.mor = v.mor) : u = v := by
  cases u; cases v; cases h; rfl
def fe {E S : Cat} {p : Fun E S} {s : S.Obj} {X Y : FiberObj p s} (h : X = Y) : (fiberCat p s).Hom X Y :=
  h ▸ (fiberCat p s).id X
theorem fes {E S : Cat} {p : Fun E S} {s : S.Obj} {X : FiberObj p s} (h : X = X) : fe h = (fiberCat p s).id X := rfl
theorem fec {E S : Cat} {p : Fun E S} {s : S.Obj} {X Y Z : FiberObj p s} (h1 : X = Y) (h2 : Y = Z) :
    (fiberCat p s).comp (fe h2) (fe h1) = fe (h1.trans h2) := by
  cases h1; cases h2; exact (fiberCat p s).id_comp _
theorem ehinv {S : Cat} {a b : S.Obj} (k : a = b) (m : S.Hom b a) (h : S.comp (eh k) m = S.id b) : m = eh k.symm := by
  have e : S.comp (eh k.symm) (S.comp (eh k) m) = m := by rw [ehc', ehs, S.id_comp]
  rw [← e, h, S.comp_id]
def castH {E S : Cat} {p : Fun E S} {s : S.Obj} {X X' Y Y' : FiberObj p s} (hX : X = X') (hY : Y = Y')
    (m : FiberHom p X' Y') : FiberHom p X Y := by
  subst hX; subst hY; exact m
theorem castComp {E S : Cat} {p : Fun E S} {s : S.Obj} {X X' Y Y' Z Z' : FiberObj p s} (hX : X = X') (hY : Y = Y')
    (hZ : Z = Z') (m : FiberHom p Y' Z') (n : FiberHom p X' Y') :
    (fiberCat p s).comp (castH hY hZ m) (castH hX hY n) = castH hX hZ ((fiberCat p s).comp m n) := by
  subst hX; subst hY; subst hZ; rfl
theorem castId {E S : Cat} {p : Fun E S} {s : S.Obj} {X X' : FiberObj p s} (hX : X = X') :
    castH hX hX ((fiberCat p s).id X') = (fiberCat p s).id X := by
  subst hX; rfl
theorem idm {S : Cat} {a b c : S.Obj} (A : a = b) (B : c = b) (C : a = c) : eh A = S.comp (eh B) (S.comp (S.id c) (eh C)) := by
  rw [S.id_comp, ehc]
theorem invNat {C : Cat} {Fa Fb Ga Gb : C.Obj} (Fα : C.Hom Fa Fb) (Gα : C.Hom Ga Gb) (ha : C.Hom Fa Ga) (hb : C.Hom Fb Gb)
    (ia : C.Hom Ga Fa) (ib : C.Hom Gb Fb) (n : C.comp Gα ha = C.comp hb Fα) (e1 : C.comp ha ia = C.id Ga)
    (e2 : C.comp ib hb = C.id Fb) : C.comp Fα ia = C.comp ib Gα := by
  rw [← C.id_comp (C.comp Fα ia), ← e2, C.comp_assoc, ← C.comp_assoc hb, ← n, C.comp_assoc, e1, C.comp_id]
theorem cartG {E S : Cat} {p : Fun E S} {d : S.Obj} {Z W : FiberObj p d} {y : E.Obj} {c : E.Hom W.ob y}
    (cd : CartesianData p c) (v₁ v₂ : FiberHom p Z W) (h : E.comp c v₁.mor = E.comp c v₂.mor) : v₁ = v₂ :=
  fhx (cd.factor_uniq _ (eh (Z.over.trans W.over.symm)) _ _ rfl (fo v₁) h.symm (fo v₂))
theorem cocartG {E S : Cat} {p : Fun E S} {d : S.Obj} {Z W : FiberObj p d} {y : E.Obj} {k : E.Hom y W.ob}
    (cd : CocartesianData p k) (v₁ v₂ : FiberHom p W Z) (h : E.comp v₁.mor k = E.comp v₂.mor k) : v₁ = v₂ :=
  fhx (cd.factor_uniq _ (eh (W.over.trans Z.over.symm)) _ _ rfl (fo v₁) h.symm (fo v₂))
section
variable {S : Cat} (P : BicartFib S)
theorem pbE {a b : S.Obj} (f : S.Hom a b) (y : FiberObj P.proj b) :
    P.proj.map (P.pbMor f y) = S.comp (eh y.over.symm) (S.comp f (eh (P.pbObj f y).over)) :=
  (oe _ _ _ _).1 (P.pbOver f y)
theorem pfE {a b : S.Obj} (f : S.Hom a b) (x : FiberObj P.proj a) :
    P.proj.map (P.pfMor f x) = S.comp (eh (P.pfObj f x).over.symm) (S.comp f (eh x.over)) :=
  (oe _ _ _ _).1 (P.pfOver f x)
theorem cartU {a b : S.Obj} (f : S.Hom a b) (w : FiberObj P.proj b) {z : FiberObj P.proj a}
    (v₁ v₂ : FiberHom P.proj z (P.pbObj f w))
    (h : P.total.comp (P.pbMor f w) v₁.mor = P.total.comp (P.pbMor f w) v₂.mor) : v₁ = v₂ :=
  fhx ((P.pbCart f w).factor_uniq _ (eh (z.over.trans (P.pbObj f w).over.symm)) v₁.mor v₂.mor rfl (fo v₁) h.symm (fo v₂))
theorem cocartU {a b : S.Obj} (f : S.Hom a b) (y : FiberObj P.proj a) {z : FiberObj P.proj b}
    (v₁ v₂ : FiberHom P.proj (P.pfObj f y) z)
    (h : P.total.comp v₁.mor (P.pfMor f y) = P.total.comp v₂.mor (P.pfMor f y)) : v₁ = v₂ :=
  fhx ((P.pfCocart f y).factor_uniq _ (eh ((P.pfObj f y).over.trans z.over.symm)) v₁.mor v₂.mor rfl (fo v₁) h.symm (fo v₂))
def gm {a b : S.Obj} (f : S.Hom a b) {x x' : FiberObj P.proj b} (u : FiberHom P.proj x x') :
    FiberHom P.proj (P.pbObj f x) (P.pbObj f x') :=
  mkFH ((P.pbCart f x').factor (P.total.comp u.mor (P.pbMor f x)) (eh ((P.pbObj f x).over.trans (P.pbObj f x').over.symm))
    (by rw [P.proj.map_comp, pbE, pbE, fo u]; simp only [S.comp_assoc, ehc, ehc']))
    ((P.pbCart f x').factor_over _ _ _)
theorem gmc {a b : S.Obj} (f : S.Hom a b) {x x' : FiberObj P.proj b} (u : FiberHom P.proj x x') :
    P.total.comp (P.pbMor f x') (gm P f u).mor = P.total.comp u.mor (P.pbMor f x) :=
  (P.pbCart f x').factor_comp _ _ _
def fm {a b : S.Obj} (f : S.Hom a b) {y y' : FiberObj P.proj a} (v : FiberHom P.proj y y') :
    FiberHom P.proj (P.pfObj f y) (P.pfObj f y') :=
  mkFH ((P.pfCocart f y).factor (P.total.comp (P.pfMor f y') v.mor) (eh ((P.pfObj f y).over.trans (P.pfObj f y').over.symm))
    (by rw [P.proj.map_comp, pfE, pfE, fo v]; simp only [S.comp_assoc, ehc, ehc']))
    ((P.pfCocart f y).factor_over _ _ _)
theorem fmc {a b : S.Obj} (f : S.Hom a b) {y y' : FiberObj P.proj a} (v : FiberHom P.proj y y') :
    P.total.comp (fm P f v).mor (P.pfMor f y) = P.total.comp (P.pfMor f y') v.mor :=
  (P.pfCocart f y).factor_comp _ _ _
def GF {a b : S.Obj} (f : S.Hom a b) : Fun (fiberCat P.proj b) (fiberCat P.proj a) where
  obj x := P.pbObj f x
  map u := gm P f u
  map_id x := cartU P f x _ _ ((gmc P f ((fiberCat P.proj b).id x)).trans ((P.total.id_comp _).trans (P.total.comp_id _).symm))
  map_comp {x y z} g u := by
    have e1 := gmc P f g
    have e2 := gmc P f u
    have e3 := gmc P f ((fiberCat P.proj b).comp g u)
    exact cartU P f z _ _ (e3.trans ((((P.total.comp_assoc _ _ _).trans (congrArg (P.total.comp g.mor) e2.symm)).trans
      (P.total.comp_assoc _ _ _).symm).trans ((congrArg (fun t => P.total.comp t (gm P f u).mor) e1.symm).trans
      (P.total.comp_assoc _ _ _))))
def FF {a b : S.Obj} (f : S.Hom a b) : Fun (fiberCat P.proj a) (fiberCat P.proj b) where
  obj y := P.pfObj f y
  map v := fm P f v
  map_id y := cocartU P f y _ _ ((fmc P f ((fiberCat P.proj a).id y)).trans ((P.total.comp_id _).trans (P.total.id_comp _).symm))
  map_comp {x y z} g v := by
    have e1 := fmc P f g
    have e2 := fmc P f v
    have e3 := fmc P f ((fiberCat P.proj a).comp g v)
    exact cocartU P f x _ _ (e3.trans ((((P.total.comp_assoc _ _ _).symm.trans (congrArg (fun t => P.total.comp t v.mor) e1.symm)).trans
      (P.total.comp_assoc _ _ _)).trans ((congrArg (P.total.comp (fm P f g).mor) e2.symm).trans
      (P.total.comp_assoc _ _ _).symm)))
def un {a b : S.Obj} (f : S.Hom a b) (y : FiberObj P.proj a) : FiberHom P.proj y (P.pbObj f (P.pfObj f y)) :=
  mkFH ((P.pbCart f (P.pfObj f y)).factor (P.pfMor f y) (eh (y.over.trans (P.pbObj f (P.pfObj f y)).over.symm))
    (by rw [pbE, pfE]; simp only [S.comp_assoc, ehc, ehc']))
    ((P.pbCart f (P.pfObj f y)).factor_over _ _ _)
theorem unc {a b : S.Obj} (f : S.Hom a b) (y : FiberObj P.proj a) :
    P.total.comp (P.pbMor f (P.pfObj f y)) (un P f y).mor = P.pfMor f y :=
  (P.pbCart f (P.pfObj f y)).factor_comp _ _ _
def cu {a b : S.Obj} (f : S.Hom a b) (x : FiberObj P.proj b) : FiberHom P.proj (P.pfObj f (P.pbObj f x)) x :=
  mkFH ((P.pfCocart f (P.pbObj f x)).factor (P.pbMor f x) (eh ((P.pfObj f (P.pbObj f x)).over.trans x.over.symm))
    (by rw [pbE, pfE]; simp only [S.comp_assoc, ehc, ehc']))
    ((P.pfCocart f (P.pbObj f x)).factor_over _ _ _)
theorem cuc {a b : S.Obj} (f : S.Hom a b) (x : FiberObj P.proj b) :
    P.total.comp (cu P f x).mor (P.pfMor f (P.pbObj f x)) = P.pbMor f x :=
  (P.pfCocart f (P.pbObj f x)).factor_comp _ _ _
def AD {a b : S.Obj} (f : S.Hom a b) : Adjunction (FF P f) (GF P f) where
  unit := ⟨fun y => un P f y, fun {y y'} v => cartU P f (P.pfObj f y') _ _ (by
    have e1 := gmc P f (fm P f v)
    have e2 := unc P f y
    have e3 := fmc P f v
    have e4 := unc P f y'
    calc P.total.comp (P.pbMor f (P.pfObj f y')) (P.total.comp (gm P f (fm P f v)).mor (un P f y).mor)
        = P.total.comp (P.total.comp (P.pbMor f (P.pfObj f y')) (gm P f (fm P f v)).mor) (un P f y).mor := (P.total.comp_assoc _ _ _).symm
      _ = P.total.comp (P.total.comp (fm P f v).mor (P.pbMor f (P.pfObj f y))) (un P f y).mor := by rw [e1]
      _ = P.total.comp (fm P f v).mor (P.pfMor f y) := by rw [P.total.comp_assoc, e2]
      _ = P.total.comp (P.pfMor f y') v.mor := e3
      _ = P.total.comp (P.total.comp (P.pbMor f (P.pfObj f y')) (un P f y').mor) v.mor := by rw [e4]
      _ = P.total.comp (P.pbMor f (P.pfObj f y')) (P.total.comp (un P f y').mor v.mor) := P.total.comp_assoc _ _ _)⟩
  counit := ⟨fun x => cu P f x, fun {x x'} u => cocartU P f (P.pbObj f x) _ _ (by
    have e1 := cuc P f x
    have e2 := fmc P f (gm P f u)
    have e3 := cuc P f x'
    have e4 := gmc P f u
    calc P.total.comp (P.total.comp u.mor (cu P f x).mor) (P.pfMor f (P.pbObj f x))
        = P.total.comp u.mor (P.pbMor f x) := by rw [P.total.comp_assoc, e1]
      _ = P.total.comp (P.pbMor f x') (gm P f u).mor := e4.symm
      _ = P.total.comp (P.total.comp (cu P f x').mor (P.pfMor f (P.pbObj f x'))) (gm P f u).mor := by rw [e3]
      _ = P.total.comp (cu P f x').mor (P.total.comp (fm P f (gm P f u)).mor (P.pfMor f (P.pbObj f x))) := by
        rw [e2, P.total.comp_assoc]
      _ = P.total.comp (P.total.comp (cu P f x').mor (fm P f (gm P f u)).mor) (P.pfMor f (P.pbObj f x)) :=
        (P.total.comp_assoc _ _ _).symm)⟩
  left_triangle c := cocartU P f c _ _ (by
    have e1 := fmc P f (un P f c)
    have e2 := cuc P f (P.pfObj f c)
    have e3 := unc P f c
    calc P.total.comp (P.total.comp (cu P f (P.pfObj f c)).mor (fm P f (un P f c)).mor) (P.pfMor f c)
        = P.total.comp (cu P f (P.pfObj f c)).mor (P.total.comp (P.pfMor f (P.pbObj f (P.pfObj f c))) (un P f c).mor) := by
          rw [P.total.comp_assoc, e1]
      _ = P.pfMor f c := by rw [← P.total.comp_assoc, e2, e3]
      _ = P.total.comp (P.total.id _) (P.pfMor f c) := (P.total.id_comp _).symm)
  right_triangle d := cartU P f d _ _ (by
    have e1 := gmc P f (cu P f d)
    have e2 := unc P f (P.pbObj f d)
    have e3 := cuc P f d
    calc P.total.comp (P.pbMor f d) (P.total.comp (gm P f (cu P f d)).mor (un P f (P.pbObj f d)).mor)
        = P.total.comp (cu P f d).mor (P.total.comp (P.pbMor f (P.pfObj f (P.pbObj f d))) (un P f (P.pbObj f d)).mor) := by
          rw [← P.total.comp_assoc, e1, P.total.comp_assoc]
      _ = P.pbMor f d := by rw [e2, e3]
      _ = P.total.comp (P.pbMor f d) (P.total.id _) := (P.total.comp_id _).symm)
section
variable (s : S.Obj) (x : FiberObj P.proj s)
def tg {a b : SliceObj S s} (α : SliceHom a b) :
    S.Hom (P.proj.obj (P.pbObj a.hom x).ob) (P.proj.obj (P.pbObj b.hom x).ob) :=
  S.comp (eh (P.pbObj b.hom x).over.symm) (S.comp α.mor (eh (P.pbObj a.hom x).over))
theorem tgH {a b : SliceObj S s} (α : SliceHom a b) :
    S.comp (P.proj.map (P.pbMor b.hom x)) (tg P s x α) = P.proj.map (P.pbMor a.hom x) := by
  rw [pbE, pbE, tg]
  simp only [S.comp_assoc, ehc', ehs, S.id_comp]
  rw [← S.comp_assoc b.hom, α.comm]
def tu {a b : SliceObj S s} (α : SliceHom a b) : P.total.Hom (P.pbObj a.hom x).ob (P.pbObj b.hom x).ob :=
  (P.pbCart b.hom x).factor (P.pbMor a.hom x) (tg P s x α) (tgH P s x α)
theorem tuc {a b : SliceObj S s} (α : SliceHom a b) : P.total.comp (P.pbMor b.hom x) (tu P s x α) = P.pbMor a.hom x :=
  (P.pbCart b.hom x).factor_comp _ _ _
theorem tuo {a b : SliceObj S s} (α : SliceHom a b) : P.proj.map (tu P s x α) = tg P s x α :=
  (P.pbCart b.hom x).factor_over _ _ _
theorem tuU {a b : SliceObj S s} (α : SliceHom a b) (u : P.total.Hom (P.pbObj a.hom x).ob (P.pbObj b.hom x).ob)
    (h1 : P.total.comp (P.pbMor b.hom x) u = P.pbMor a.hom x) (h2 : P.proj.map u = tg P s x α) : u = tu P s x α :=
  (P.pbCart b.hom x).factor_uniq _ _ _ _ h1 h2 (tuc P s x α) (tuo P s x α)
def cmap {a b : SliceObj S s} (α : SliceHom a b) :
    FiberHom P.proj (P.pfObj a.hom (P.pbObj a.hom x)) (P.pfObj b.hom (P.pbObj b.hom x)) :=
  mkFH ((P.pfCocart a.hom (P.pbObj a.hom x)).factor (P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (tu P s x α))
    (eh ((P.pfObj a.hom (P.pbObj a.hom x)).over.trans (P.pfObj b.hom (P.pbObj b.hom x)).over.symm))
    (by rw [P.proj.map_comp, pfE, pfE, tuo, tg]
        simp only [S.comp_assoc, ehc', ehc, ehs, S.id_comp]
        rw [← S.comp_assoc b.hom, α.comm]))
    ((P.pfCocart a.hom (P.pbObj a.hom x)).factor_over _ _ _)
theorem cmc {a b : SliceObj S s} (α : SliceHom a b) :
    P.total.comp (cmap P s x α).mor (P.pfMor a.hom (P.pbObj a.hom x)) = P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (tu P s x α) :=
  (P.pfCocart a.hom (P.pbObj a.hom x)).factor_comp _ _ _
theorem tuid (a : SliceObj S s) : tu P s x ((sliceCat S s).id a) = P.total.id _ :=
  (tuU P s x _ _ (P.total.comp_id _) (by
    rw [P.proj.map_id]; show _ = S.comp _ (S.comp (S.id _) _)
    rw [S.id_comp, ehc, ehs])).symm
theorem tucomp {a b c : SliceObj S s} (β : SliceHom b c) (α : SliceHom a b) :
    tu P s x ((sliceCat S s).comp β α) = P.total.comp (tu P s x β) (tu P s x α) :=
  (tuU P s x _ _ (by rw [← P.total.comp_assoc, tuc, tuc]) (by
    rw [P.proj.map_comp, tuo, tuo, tg, tg]; show _ = S.comp _ (S.comp (S.comp β.mor α.mor) _)
    simp only [S.comp_assoc, ehc', ehc, ehs, S.id_comp])).symm
def counF : Fun (sliceCat S s) (fiberCat P.proj s) where
  obj a := P.pfObj a.hom (P.pbObj a.hom x)
  map α := cmap P s x α
  map_id a := cocartU P a.hom (P.pbObj a.hom x) _ _ ((cmc P s x _).trans (by
    have e := tuid P s x a
    rw [e]; exact (P.total.comp_id _).trans (P.total.id_comp _).symm))
  map_comp {a b c} β α := cocartU P a.hom (P.pbObj a.hom x) _ _ ((cmc P s x _).trans (by
    have e := tucomp P s x β α
    have e1 := cmc P s x α
    have e2 := cmc P s x β
    rw [e]
    show _ = P.total.comp (P.total.comp (cmap P s x β).mor (cmap P s x α).mor) _
    calc P.total.comp (P.pfMor c.hom (P.pbObj c.hom x)) (P.total.comp (tu P s x β) (tu P s x α))
        = P.total.comp (P.total.comp (P.pfMor c.hom (P.pbObj c.hom x)) (tu P s x β)) (tu P s x α) := (P.total.comp_assoc _ _ _).symm
      _ = P.total.comp (P.total.comp (cmap P s x β).mor (P.pfMor b.hom (P.pbObj b.hom x))) (tu P s x α) := by rw [e2]
      _ = P.total.comp (cmap P s x β).mor (P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (tu P s x α)) := P.total.comp_assoc _ _ _
      _ = P.total.comp (cmap P s x β).mor (P.total.comp (cmap P s x α).mor (P.pfMor a.hom (P.pbObj a.hom x))) := by rw [e1]
      _ = _ := (P.total.comp_assoc _ _ _).symm))
def epsT : NatTrans (counF P s x) (Fun.const (sliceCat S s) (fiberCat P.proj s) x) where
  app a := cu P a.hom x
  naturality {a b} α := cocartU P a.hom (P.pbObj a.hom x) _ _ (by
    show P.total.comp (P.total.comp (P.total.id _) (cu P a.hom x).mor) _ =
      P.total.comp (P.total.comp (cu P b.hom x).mor (cmap P s x α).mor) _
    have e1 := cuc P a.hom x
    have e2 := cmc P s x α
    have e3 := cuc P b.hom x
    have e4 := tuc P s x α
    rw [P.total.id_comp, e1, P.total.comp_assoc, e2, ← P.total.comp_assoc, e3, e4])
theorem isC : IsCounitFunctor P s x (counF P s x) (epsT P s x) :=
  ⟨fun _ => rfl, fun a => cuc P a.hom x, fun {a b} α u h1 h2 => by
    have e := tuU P s x α u h1 ((oe _ _ _ _).1 h2)
    subst e
    exact cmc P s x α⟩
theorem EU {d : S.Obj} (f : S.Hom d s) {X₁ X₂ : FiberObj P.proj s}
    (h₁ : X₁ = P.pfObj f (P.pbObj f x)) (h₂ : X₂ = P.pfObj f (P.pbObj f x)) (e₁ : FiberHom P.proj X₁ x) (e₂ : FiberHom P.proj X₂ x)
    (c₁ : P.total.comp e₁.mor (Eq.ndrec (motive := fun w' => P.total.Hom (P.pbObj f x).ob w'.ob) (P.pfMor f (P.pbObj f x)) h₁.symm) = P.pbMor f x)
    (c₂ : P.total.comp e₂.mor (Eq.ndrec (motive := fun w' => P.total.Hom (P.pbObj f x).ob w'.ob) (P.pfMor f (P.pbObj f x)) h₂.symm) = P.pbMor f x) :
    (fiberCat P.proj s).comp e₂ (fe (h₁.trans h₂.symm)) = e₁ := by
  subst h₁; subst h₂
  exact ((fiberCat P.proj s).comp_id e₂).trans (cocartU P f (P.pbObj f x) e₂ e₁ (c₂.trans c₁.symm))
theorem NU {a b : S.Obj} (fa : S.Hom a s) (fb : S.Hom b s) (wa : FiberObj P.proj a) (wb : FiberObj P.proj b)
    {X₁ Y₁ X₂ Y₂ : FiberObj P.proj s}
    (ha₁ : X₁ = P.pfObj fa wa) (hb₁ : Y₁ = P.pfObj fb wb) (ha₂ : X₂ = P.pfObj fa wa) (hb₂ : Y₂ = P.pfObj fb wb)
    (m₁ : FiberHom P.proj X₁ Y₁) (m₂ : FiberHom P.proj X₂ Y₂) (u : P.total.Hom wa.ob wb.ob)
    (c₁ : P.total.comp m₁.mor (Eq.ndrec (motive := fun w' => P.total.Hom wa.ob w'.ob) (P.pfMor fa wa) ha₁.symm) =
      P.total.comp (Eq.ndrec (motive := fun w' => P.total.Hom wb.ob w'.ob) (P.pfMor fb wb) hb₁.symm) u)
    (c₂ : P.total.comp m₂.mor (Eq.ndrec (motive := fun w' => P.total.Hom wa.ob w'.ob) (P.pfMor fa wa) ha₂.symm) =
      P.total.comp (Eq.ndrec (motive := fun w' => P.total.Hom wb.ob w'.ob) (P.pfMor fb wb) hb₂.symm) u) :
    (fiberCat P.proj s).comp m₂ (fe (ha₁.trans ha₂.symm)) = (fiberCat P.proj s).comp (fe (hb₁.trans hb₂.symm)) m₁ := by
  subst ha₁; subst hb₁; subst ha₂; subst hb₂
  exact ((fiberCat P.proj s).comp_id m₂).trans ((cocartU P fa wa m₂ m₁ (c₂.trans c₁.symm)).trans
    ((fiberCat P.proj s).id_comp m₁).symm)
theorem P2b (coun₁ : Fun (sliceCat S s) (fiberCat P.proj s))
    (eps₁ : NatTrans coun₁ (Fun.const (sliceCat S s) (fiberCat P.proj s) x))
    (coun₂ : Fun (sliceCat S s) (fiberCat P.proj s))
    (eps₂ : NatTrans coun₂ (Fun.const (sliceCat S s) (fiberCat P.proj s) x))
    (H₁ : IsCounitFunctor P s x coun₁ eps₁) (H₂ : IsCounitFunctor P s x coun₂ eps₂) :
    ∃ Φ : NatIso coun₁ coun₂, ∀ a, (fiberCat P.proj s).comp (eps₂.app a) (Φ.hom.app a) = eps₁.app a := by
  obtain ⟨o₁, c₁, n₁⟩ := H₁
  obtain ⟨o₂, c₂, n₂⟩ := H₂
  have hu : ∀ {a b : SliceObj S s} (α : SliceHom a b), OverEq (P.pbObj a.hom x).over (P.pbObj b.hom x).over
      (P.proj.map (tu P s x α)) α.mor := fun α => (oe _ _ _ _).2 (tuo P s x α)
  exact ⟨⟨⟨fun a => fe ((o₁ a).trans (o₂ a).symm), fun {a b} α =>
      NU P s a.hom b.hom _ _ (o₁ a) (o₁ b) (o₂ a) (o₂ b) (coun₁.map α) (coun₂.map α) (tu P s x α)
        (n₁ α _ (tuc P s x α) (hu α)) (n₂ α _ (tuc P s x α) (hu α))⟩,
    ⟨fun a => fe ((o₂ a).trans (o₁ a).symm), fun {a b} α =>
      NU P s a.hom b.hom _ _ (o₂ a) (o₂ b) (o₁ a) (o₁ b) (coun₂.map α) (coun₁.map α) (tu P s x α)
        (n₂ α _ (tuc P s x α) (hu α)) (n₁ α _ (tuc P s x α) (hu α))⟩,
    fun a => (fec _ _).trans (fes _), fun a => (fec _ _).trans (fes _)⟩,
    fun a => EU P s x a.hom (o₁ a) (o₂ a) (eps₁.app a) (eps₂.app a) (c₁ a) (c₂ a)⟩
end
end
section
variable {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) (s : S.Obj)
theorem idl {a b : S.Obj} (A : a = b) (B : a = b) (c : a = a) : S.comp (eh A) (S.comp (S.id a) (eh c)) = eh B := by
  rw [S.id_comp, ehs, S.comp_id]
theorem idr {a b : S.Obj} (A : b = b) (H : a = b) (B : a = b) : S.comp (eh A) (S.comp (S.id b) (eh H)) = eh B := by
  rw [ehs, S.id_comp, S.id_comp]
theorem uO (y : FiberObj P.proj s) : P.proj.map (E.unitIso.hom.app y.ob) =
    eh (y.over.trans ((fiberFun E.invMor s).obj ((fiberFun E.toMor s).obj y)).over.symm) :=
  ((oe _ _ _ _).1 (E.unit_over y.ob)).trans (idl _ _ _)
theorem cO (z : FiberObj Q.proj s) : Q.proj.map (E.counitIso.hom.app z.ob) =
    eh (((fiberFun E.toMor s).obj ((fiberFun E.invMor s).obj z)).over.trans z.over.symm) :=
  ((oe _ _ _ _).1 (E.counit_over z.ob)).trans (idr _ _ _)
def uI : NatIso (Fun.id (fiberCat P.proj s)) (Fun.comp (fiberFun E.invMor s) (fiberFun E.toMor s)) where
  hom := ⟨fun (y : FiberObj P.proj s) => mkFH (E.unitIso.hom.app y.ob) (uO E s y),
    fun f => fhx (E.unitIso.hom.naturality f.mor)⟩
  inv := ⟨fun (y : FiberObj P.proj s) => mkFH (E.unitIso.inv.app y.ob) (ehinv _ _
      ((congrArg (fun t => S.comp t (P.proj.map (E.unitIso.inv.app y.ob))) (uO E s y).symm).trans
        ((P.proj.map_comp _ _).symm.trans ((congrArg P.proj.map (E.unitIso.hom_inv y.ob)).trans (P.proj.map_id _))))),
    fun f => fhx (E.unitIso.inv.naturality f.mor)⟩
  hom_inv y := fhx (E.unitIso.hom_inv y.ob)
  inv_hom y := fhx (E.unitIso.inv_hom y.ob)
def cI : NatIso (Fun.comp (fiberFun E.toMor s) (fiberFun E.invMor s)) (Fun.id (fiberCat Q.proj s)) where
  hom := ⟨fun (z : FiberObj Q.proj s) => mkFH (E.counitIso.hom.app z.ob) (cO E s z),
    fun f => fhx (E.counitIso.hom.naturality f.mor)⟩
  inv := ⟨fun (z : FiberObj Q.proj s) => mkFH (E.counitIso.inv.app z.ob) (ehinv _ _
      ((congrArg (fun t => S.comp t (Q.proj.map (E.counitIso.inv.app z.ob))) (cO E s z).symm).trans
        ((Q.proj.map_comp _ _).symm.trans ((congrArg Q.proj.map (E.counitIso.hom_inv z.ob)).trans (Q.proj.map_id _))))),
    fun f => fhx (E.counitIso.inv.naturality f.mor)⟩
  hom_inv z := fhx (E.counitIso.hom_inv z.ob)
  inv_hom z := fhx (E.counitIso.inv_hom z.ob)
def eqv : CatEquiv (fiberCat P.proj s) (fiberCat Q.proj s) := ⟨fiberFun E.toMor s, fiberFun E.invMor s, uI E s, cI E s⟩
theorem tmE {A B : P.total.Obj} (u : P.total.Hom A B) : Q.proj.map (E.toMor.toFun.map u) =
    S.comp (eh (E.toMor.comm_obj B).symm) (S.comp (P.proj.map u) (eh (E.toMor.comm_obj A))) :=
  (oe _ _ _ _).1 (E.toMor.comm_map u)
abbrev ew {d : S.Obj} (w : FiberObj P.proj d) : FiberObj Q.proj d := ⟨E.toMor.toFun.obj w.ob, (E.toMor.comm_obj w.ob).trans w.over⟩
variable (x : FiberObj P.proj s) (a : SliceObj S s)
def th : FiberHom Q.proj (ew E (P.pbObj a.hom x)) (Q.pbObj a.hom (ew E x)) :=
  mkFH ((Q.pbCart a.hom (ew E x)).factor (E.toMor.toFun.map (P.pbMor a.hom x))
      (eh ((ew E (P.pbObj a.hom x)).over.trans (Q.pbObj a.hom (ew E x)).over.symm))
      (by rw [pbE, tmE, pbE]; simp only [S.comp_assoc, ehc, ehc']))
    ((Q.pbCart a.hom (ew E x)).factor_over _ _ _)
theorem thc : Q.total.comp (Q.pbMor a.hom (ew E x)) (th E s x a).mor = E.toMor.toFun.map (P.pbMor a.hom x) :=
  (Q.pbCart a.hom (ew E x)).factor_comp _ _ _
def th' : FiberHom Q.proj (Q.pbObj a.hom (ew E x)) (ew E (P.pbObj a.hom x)) :=
  mkFH ((E.toMor.preserves_cart _ (P.pbCart a.hom x)).factor (Q.pbMor a.hom (ew E x))
      (eh ((Q.pbObj a.hom (ew E x)).over.trans (ew E (P.pbObj a.hom x)).over.symm))
      (by rw [pbE, tmE, pbE]; simp only [S.comp_assoc, ehc, ehc']))
    ((E.toMor.preserves_cart _ (P.pbCart a.hom x)).factor_over _ _ _)
theorem thc' : Q.total.comp (E.toMor.toFun.map (P.pbMor a.hom x)) (th' E s x a).mor = Q.pbMor a.hom (ew E x) :=
  (E.toMor.preserves_cart _ (P.pbCart a.hom x)).factor_comp _ _ _
theorem tht : Q.total.comp (th E s x a).mor (th' E s x a).mor = Q.total.id _ := by
  have h := cartG (Q.pbCart a.hom (ew E x)) ((fiberCat Q.proj a.dom).comp (th E s x a) (th' E s x a)) ((fiberCat Q.proj a.dom).id _)
    (by show Q.total.comp _ (Q.total.comp _ _) = Q.total.comp _ (Q.total.id _)
        rw [← Q.total.comp_assoc, thc, thc', Q.total.comp_id])
  exact congrArg FiberHom.mor h
theorem tht' : Q.total.comp (th' E s x a).mor (th E s x a).mor = Q.total.id _ := by
  have h := cartG (E.toMor.preserves_cart _ (P.pbCart a.hom x)) ((fiberCat Q.proj a.dom).comp (th' E s x a) (th E s x a))
    ((fiberCat Q.proj a.dom).id _)
    (by show Q.total.comp _ (Q.total.comp _ _) = Q.total.comp _ (Q.total.id _)
        rw [← Q.total.comp_assoc, thc', thc, Q.total.comp_id])
  exact congrArg FiberHom.mor h
def P0 : FiberHom Q.proj (ew E (P.pfObj a.hom (P.pbObj a.hom x))) (Q.pfObj a.hom (Q.pbObj a.hom (ew E x))) :=
  mkFH ((E.toMor.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x))).factor
      (Q.total.comp (Q.pfMor a.hom (Q.pbObj a.hom (ew E x))) (th E s x a).mor)
      (eh ((ew E (P.pfObj a.hom (P.pbObj a.hom x))).over.trans (Q.pfObj a.hom (Q.pbObj a.hom (ew E x))).over.symm))
      (by rw [Q.proj.map_comp, pfE, fo, tmE, pfE]; simp only [S.comp_assoc, ehc, ehc']))
    ((E.toMor.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x))).factor_over _ _ _)
theorem P0c : Q.total.comp (P0 E s x a).mor (E.toMor.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) =
    Q.total.comp (Q.pfMor a.hom (Q.pbObj a.hom (ew E x))) (th E s x a).mor :=
  (E.toMor.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x))).factor_comp _ _ _
def Q0 : FiberHom Q.proj (Q.pfObj a.hom (Q.pbObj a.hom (ew E x))) (ew E (P.pfObj a.hom (P.pbObj a.hom x))) :=
  mkFH ((Q.pfCocart a.hom (Q.pbObj a.hom (ew E x))).factor
      (Q.total.comp (E.toMor.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) (th' E s x a).mor)
      (eh ((Q.pfObj a.hom (Q.pbObj a.hom (ew E x))).over.trans (ew E (P.pfObj a.hom (P.pbObj a.hom x))).over.symm))
      (by rw [Q.proj.map_comp, pfE, fo, tmE, pfE]; simp only [S.comp_assoc, ehc, ehc']))
    ((Q.pfCocart a.hom (Q.pbObj a.hom (ew E x))).factor_over _ _ _)
theorem Q0c : Q.total.comp (Q0 E s x a).mor (Q.pfMor a.hom (Q.pbObj a.hom (ew E x))) =
    Q.total.comp (E.toMor.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) (th' E s x a).mor :=
  (Q.pfCocart a.hom (Q.pbObj a.hom (ew E x))).factor_comp _ _ _
theorem PQ : (fiberCat Q.proj s).comp (P0 E s x a) (Q0 E s x a) = (fiberCat Q.proj s).id _ :=
  cocartG (Q.pfCocart a.hom (Q.pbObj a.hom (ew E x))) _ _ (by
    show Q.total.comp (Q.total.comp _ _) _ = Q.total.comp (Q.total.id _) _
    rw [Q.total.comp_assoc, Q0c, ← Q.total.comp_assoc, P0c, Q.total.comp_assoc, tht, Q.total.comp_id, Q.total.id_comp])
theorem QP : (fiberCat Q.proj s).comp (Q0 E s x a) (P0 E s x a) = (fiberCat Q.proj s).id _ :=
  cocartG (E.toMor.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x))) _ _ (by
    show Q.total.comp (Q.total.comp _ _) _ = Q.total.comp (Q.total.id _) _
    rw [Q.total.comp_assoc, P0c, ← Q.total.comp_assoc, Q0c, Q.total.comp_assoc, tht', Q.total.comp_id, Q.total.id_comp])
theorem thr {a b : SliceObj S s} (α : SliceHom a b) :
    Q.total.comp (th E s x b).mor (E.toMor.toFun.map (tu P s x α)) = Q.total.comp (tu Q s (ew E x) α) (th E s x a).mor :=
  (Q.pbCart b.hom (ew E x)).factor_uniq (E.toMor.toFun.map (P.pbMor a.hom x)) _ _ _
    (by rw [← Q.total.comp_assoc, thc, ← E.toMor.toFun.map_comp, tuc]) rfl
    (by rw [← Q.total.comp_assoc, tuc, thc])
    (by rw [Q.proj.map_comp, Q.proj.map_comp, tuo, fo, fo, tmE, tuo, tg, tg]; simp only [S.comp_assoc, ehc, ehc'])
theorem EpsL {XP : FiberObj P.proj s} (hP : XP = P.pfObj a.hom (P.pbObj a.hom x))
    {XQ : FiberObj Q.proj s} (hQ : XQ = Q.pfObj a.hom (Q.pbObj a.hom (ew E x)))
    (eP : FiberHom P.proj XP x) (eQ : FiberHom Q.proj XQ (ew E x))
    (cP : P.total.comp eP.mor (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
      (P.pfMor a.hom (P.pbObj a.hom x)) hP.symm) = P.pbMor a.hom x)
    (cQ : Q.total.comp eQ.mor (Eq.ndrec (motive := fun w => Q.total.Hom (Q.pbObj a.hom (ew E x)).ob w.ob)
      (Q.pfMor a.hom (Q.pbObj a.hom (ew E x))) hQ.symm) = Q.pbMor a.hom (ew E x)) :
    (fiberCat Q.proj s).comp eQ (castH (congrArg (fiberFun E.toMor s).obj hP) hQ (P0 E s x a)) = (fiberFun E.toMor s).map eP := by
  subst hP; subst hQ
  exact cocartG (E.toMor.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x))) _ _ (by
    show Q.total.comp (Q.total.comp eQ.mor (P0 E s x a).mor) _ = Q.total.comp (E.toMor.toFun.map eP.mor) _
    rw [Q.total.comp_assoc, P0c, ← Q.total.comp_assoc, cQ, thc, ← E.toMor.toFun.map_comp, cP])
theorem UniqL {XP : FiberObj P.proj s} (hP : XP = P.pfObj a.hom (P.pbObj a.hom x))
    {XQ : FiberObj Q.proj s} (hQ : XQ = Q.pfObj a.hom (Q.pbObj a.hom (ew E x)))
    (ψ : FiberHom Q.proj (ew E XP) XQ)
    (h : Q.total.comp ψ.mor (Eq.ndrec (motive := fun w => Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob)
      (ew E w).ob) (E.toMor.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) hP.symm) =
      Q.total.comp (Eq.ndrec (motive := fun w => Q.total.Hom (Q.pbObj a.hom (ew E x)).ob w.ob)
        (Q.pfMor a.hom (Q.pbObj a.hom (ew E x))) hQ.symm) (th E s x a).mor) :
    ψ = castH (congrArg (fiberFun E.toMor s).obj hP) hQ (P0 E s x a) := by
  subst hP; subst hQ
  exact cocartG (E.toMor.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x))) _ _ (h.trans (P0c E s x a).symm)
theorem NatL {a b : SliceObj S s} (α : SliceHom a b)
    {XPa XPb : FiberObj P.proj s} (hPa : XPa = P.pfObj a.hom (P.pbObj a.hom x)) (hPb : XPb = P.pfObj b.hom (P.pbObj b.hom x))
    {XQa XQb : FiberObj Q.proj s} (hQa : XQa = Q.pfObj a.hom (Q.pbObj a.hom (ew E x)))
    (hQb : XQb = Q.pfObj b.hom (Q.pbObj b.hom (ew E x)))
    (mP : FiberHom P.proj XPa XPb) (mQ : FiberHom Q.proj XQa XQb)
    (cP : P.total.comp mP.mor (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
      (P.pfMor a.hom (P.pbObj a.hom x)) hPa.symm) =
      P.total.comp (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj b.hom x).ob w.ob)
      (P.pfMor b.hom (P.pbObj b.hom x)) hPb.symm) (tu P s x α))
    (cQ : Q.total.comp mQ.mor (Eq.ndrec (motive := fun w => Q.total.Hom (Q.pbObj a.hom (ew E x)).ob w.ob)
      (Q.pfMor a.hom (Q.pbObj a.hom (ew E x))) hQa.symm) =
      Q.total.comp (Eq.ndrec (motive := fun w => Q.total.Hom (Q.pbObj b.hom (ew E x)).ob w.ob)
      (Q.pfMor b.hom (Q.pbObj b.hom (ew E x))) hQb.symm) (tu Q s (ew E x) α)) :
    (fiberCat Q.proj s).comp mQ (castH (congrArg (fiberFun E.toMor s).obj hPa) hQa (P0 E s x a)) =
      (fiberCat Q.proj s).comp (castH (congrArg (fiberFun E.toMor s).obj hPb) hQb (P0 E s x b)) ((fiberFun E.toMor s).map mP) := by
  subst hPa; subst hPb; subst hQa; subst hQb
  exact cocartG (E.toMor.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x))) _ _ (by
    show Q.total.comp (Q.total.comp mQ.mor (P0 E s x a).mor) _ =
      Q.total.comp (Q.total.comp (P0 E s x b).mor (E.toMor.toFun.map mP.mor)) _
    have e1 := P0c E s x a
    have e2 := P0c E s x b
    have e3 := thr E s x α
    calc Q.total.comp (Q.total.comp mQ.mor (P0 E s x a).mor) (E.toMor.toFun.map (P.pfMor a.hom (P.pbObj a.hom x)))
        = Q.total.comp (Q.total.comp mQ.mor (Q.pfMor a.hom (Q.pbObj a.hom (ew E x)))) (th E s x a).mor := by
          rw [Q.total.comp_assoc, e1, Q.total.comp_assoc]
      _ = Q.total.comp (Q.pfMor b.hom (Q.pbObj b.hom (ew E x))) (Q.total.comp (tu Q s (ew E x) α) (th E s x a).mor) := by
          rw [cQ, Q.total.comp_assoc]
      _ = Q.total.comp (Q.total.comp (Q.pfMor b.hom (Q.pbObj b.hom (ew E x))) (th E s x b).mor)
            (E.toMor.toFun.map (tu P s x α)) := by rw [← e3, Q.total.comp_assoc]
      _ = Q.total.comp (P0 E s x b).mor (E.toMor.toFun.map (P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (tu P s x α))) := by
          rw [← e2, E.toMor.toFun.map_comp, Q.total.comp_assoc]
      _ = Q.total.comp (Q.total.comp (P0 E s x b).mor (E.toMor.toFun.map mP.mor))
            (E.toMor.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) := by
          rw [← cP, E.toMor.toFun.map_comp, Q.total.comp_assoc])
end
end OMA.S_mo_415320.D185
open OMA.S_mo_415320 OMA.S_mo_415320.D185 in
theorem OMA.solution : type_of% @OMA.S_mo_415320.main := by
  refine ⟨fun S P s' s ψ => ⟨FF P ψ, GF P ψ, fun _ => rfl, fun _ => rfl, ⟨AD P ψ⟩⟩,
    fun S P s x => ⟨⟨counF P s x, epsT P s x, isC P s x⟩, fun c₁ e₁ c₂ e₂ H₁ H₂ => P2b P s x c₁ e₁ c₂ e₂ H₁ H₂⟩,
    fun S P Q E s x counP epsP counQ epsQ HP HQ => ?_⟩
  obtain ⟨oP, cP, nP⟩ := HP
  obtain ⟨oQ, cQ, nQ⟩ := HQ
  have hom_nat : ∀ {a b : SliceObj S s} (α : SliceHom a b),
      (fiberCat Q.proj s).comp (counQ.map α) (castH (congrArg (fiberFun E.toMor s).obj (oP a)) (oQ a) (P0 E s x a)) =
      (fiberCat Q.proj s).comp (castH (congrArg (fiberFun E.toMor s).obj (oP b)) (oQ b) (P0 E s x b))
        ((fiberFun E.toMor s).map (counP.map α)) := fun {a b} α =>
    NatL E s x α (oP a) (oP b) (oQ a) (oQ b) (counP.map α) (counQ.map α)
      (nP α _ (tuc P s x α) ((oe _ _ _ _).2 (tuo P s x α)))
      (nQ α _ (tuc Q s (ew E x) α) ((oe _ _ _ _).2 (tuo Q s (ew E x) α)))
  have hi : ∀ a : SliceObj S s, (fiberCat Q.proj s).comp
      (castH (congrArg (fiberFun E.toMor s).obj (oP a)) (oQ a) (P0 E s x a))
      (castH (oQ a) (congrArg (fiberFun E.toMor s).obj (oP a)) (Q0 E s x a)) = (fiberCat Q.proj s).id _ := fun a =>
    (castComp _ _ _ _ _).trans ((congrArg (castH (oQ a) (oQ a)) (PQ E s x a)).trans (castId _))
  have ih : ∀ a : SliceObj S s, (fiberCat Q.proj s).comp
      (castH (oQ a) (congrArg (fiberFun E.toMor s).obj (oP a)) (Q0 E s x a))
      (castH (congrArg (fiberFun E.toMor s).obj (oP a)) (oQ a) (P0 E s x a)) = (fiberCat Q.proj s).id _ := fun a =>
    (castComp _ _ _ _ _).trans ((congrArg (castH _ _) (QP E s x a)).trans (castId _))
  refine ⟨⟨eqv E s, rfl⟩, ⟨⟨⟨fun a => castH (congrArg (fiberFun E.toMor s).obj (oP a)) (oQ a) (P0 E s x a), hom_nat⟩,
    ⟨fun a => castH (oQ a) (congrArg (fiberFun E.toMor s).obj (oP a)) (Q0 E s x a), fun {a b} α =>
      invNat _ _ _ _ _ _ (hom_nat α) (hi a) (ih b)⟩, hi, ih⟩,
    fun a => EpsL E s x a (oP a) (oQ a) (epsP.app a) (epsQ.app a) (cP a) (cQ a),
    fun Ψ hΨ a => UniqL E s x a (oP a) (oQ a) (Ψ.app a)
      (hΨ a (oP a) (oQ a) (th E s x a).mor (thc E s x a) ((oe _ _ _ _).2 ((fo _).trans (idm _ _ _))))⟩⟩
