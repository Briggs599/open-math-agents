import OMAStatements.S_mo_68728

namespace OMA.S_mo_68728.D185
open OMA.S_mo_68728
universe v
section
variable {C : Strict2Cat.{v}}
theorem ceT {a b : C.Obj} {f f' g g' : C.Hom a b} (e1 : f = f') (e2 : g = g') (E1 : f' = f') (E2 : g' = g')
    (t : C.TwoCell f g) : castEq E1 E2 (castEq e1 e2 t) = castEq e1 e2 t := by
  subst e1; subst e2; rfl
theorem ceC {a b : C.Obj} {f f' f'' g g' g'' : C.Hom a b} (e1 : f = f') (e2 : g = g') (h1 : f' = f'') (h2 : g' = g'')
    (t : C.TwoCell f g) : castEq h1 h2 (castEq e1 e2 t) = castEq (e1.trans h1) (e2.trans h2) t := by
  subst e1; subst e2; subst h1; subst h2; rfl
theorem ceR {a b : C.Obj} {f g : C.Hom a b} (e1 : f = f) (e2 : g = g) (t : C.TwoCell f g) : castEq e1 e2 t = t := rfl
theorem vce {a b : C.Obj} {f f' g g' h h' : C.Hom a b} (e1 : f = f') (e2 : g = g') (e3 : h = h')
    (β : C.TwoCell g h) (α : C.TwoCell f g) :
    C.str.vcomp (castEq e2 e3 β) (castEq e1 e2 α) = castEq e1 e3 (C.str.vcomp β α) := by
  subst e1; subst e2; subst e3; rfl
theorem hce {a b d : C.Obj} {g g' k k' : C.Hom b d} {f f' l l' : C.Hom a b} (e1 : g = g') (e2 : k = k') (e3 : f = f')
    (e4 : l = l') (E1 : C.str.comp1 g f = C.str.comp1 g' f') (E2 : C.str.comp1 k l = C.str.comp1 k' l')
    (β : C.TwoCell g k) (α : C.TwoCell f l) :
    C.str.hcomp (castEq e1 e2 β) (castEq e3 e4 α) = castEq E1 E2 (C.str.hcomp β α) := by
  subst e1; subst e2; subst e3; subst e4; rfl
theorem hC {a b : C.Obj} {f f' g g' : C.Hom a b} (e1 : f = f') (e2 : g = g') (t : C.TwoCell f g) :
    HEq (castEq e1 e2 t) t := by subst e1; subst e2; exact HEq.rfl
theorem hV {a b : C.Obj} {f f' g g' h h' : C.Hom a b} (e1 : f = f') (e2 : g = g') (e3 : h = h')
    {β : C.TwoCell g h} {β' : C.TwoCell g' h'} {α : C.TwoCell f g} {α' : C.TwoCell f' g'}
    (hb : HEq β β') (ha : HEq α α') : HEq (C.str.vcomp β α) (C.str.vcomp β' α') := by
  subst e1; subst e2; subst e3; cases eq_of_heq hb; cases eq_of_heq ha; exact HEq.rfl
theorem hH {a b d : C.Obj} {g g' k k' : C.Hom b d} {f f' l l' : C.Hom a b} (e1 : g = g') (e2 : k = k') (e3 : f = f')
    (e4 : l = l') {β : C.TwoCell g k} {β' : C.TwoCell g' k'} {α : C.TwoCell f l} {α' : C.TwoCell f' l'}
    (hb : HEq β β') (ha : HEq α α') : HEq (C.str.hcomp β α) (C.str.hcomp β' α') := by
  subst e1; subst e2; subst e3; subst e4; cases eq_of_heq hb; cases eq_of_heq ha; exact HEq.rfl
theorem fext {A B : Strict2Cat.{v}} (F G : Strict2Functor A B) (hO : F.mapObj = G.mapObj)
    (hH : ∀ {a b : A.Obj} (f : A.Hom a b), HEq (F.mapHom f) (G.mapHom f))
    (hT : ∀ {a b : A.Obj} {f g : A.Hom a b} (θ : A.TwoCell f g), HEq (F.mapTwo θ) (G.mapTwo θ)) : F = G := by
  cases F with
  | mk o1 h1 i1 c1 t1 d1 v1 x1 =>
    cases G with
    | mk o2 h2 i2 c2 t2 d2 v2 x2 =>
      cases hO
      have e : @h1 = @h2 := by
        funext a b f
        exact eq_of_heq (hH f)
      cases e
      have e2 : @t1 = @t2 := by
        funext a b f g θ
        exact eq_of_heq (hT θ)
      cases e2
      rfl
variable (c : C.Obj)
theorem hx {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y} (h : u.map = v.map) (hc : HEq u.cell v.cell) : u = v := by
  cases u; cases v; cases h; cases eq_of_heq hc; rfl
theorem tx {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y} {α β : LaxSliceTwoCell C c u v} (h : α.two = β.two) :
    α = β := by
  cases α; cases β; cases h; rfl
theorem wl {a b d : C.Obj} (g : C.Hom b d) {f₀ f₁ f₂ : C.Hom a b} (α₂ : C.TwoCell f₁ f₂) (α₁ : C.TwoCell f₀ f₁) :
    C.str.hcomp (C.str.id2 g) (C.str.vcomp α₂ α₁) = C.str.vcomp (C.str.hcomp (C.str.id2 g) α₂) (C.str.hcomp (C.str.id2 g) α₁) := by
  rw [← C.str.interchange, C.str.id2_vcomp]
theorem wr {a b d : C.Obj} (f : C.Hom a b) {g₀ g₁ g₂ : C.Hom b d} (β₂ : C.TwoCell g₁ g₂) (β₁ : C.TwoCell g₀ g₁) :
    C.str.hcomp (C.str.vcomp β₂ β₁) (C.str.id2 f) = C.str.vcomp (C.str.hcomp β₂ (C.str.id2 f)) (C.str.hcomp β₁ (C.str.id2 f)) := by
  rw [← C.str.interchange, C.str.id2_vcomp]
def sid2 {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) : LaxSliceTwoCell C c u u :=
  ⟨C.str.id2 u.map, by rw [C.str.hcomp_id2, C.str.id2_vcomp]⟩
def svc {X Y : LaxSliceObj C c} {u v w : LaxSliceHom C c X Y} (β : LaxSliceTwoCell C c v w) (α : LaxSliceTwoCell C c u v) :
    LaxSliceTwoCell C c u w :=
  ⟨C.str.vcomp β.two α.two, by rw [wl, C.str.vcomp_assoc, α.coh, β.coh]⟩
def shc {X Y Z : LaxSliceObj C c} {v v' : LaxSliceHom C c Y Z} {u u' : LaxSliceHom C c X Y}
    (β : LaxSliceTwoCell C c v v') (α : LaxSliceTwoCell C c u u') :
    LaxSliceTwoCell C c (laxSliceComp1 C c v u) (laxSliceComp1 C c v' u') :=
  ⟨C.str.hcomp β.two α.two, by
    have A := C.str.comp1_assoc Z.arrow v.map u.map
    have A' := C.str.comp1_assoc Z.arrow v'.map u'.map
    have hb : HEq (C.str.hcomp (C.str.id2 Z.arrow) (C.str.hcomp β.two α.two))
        (C.str.hcomp (C.str.hcomp (C.str.id2 Z.arrow) β.two) α.two) :=
      (heq_of_eq (C.str.hcomp_assoc _ _ _)).symm.trans (hC _ _ _)
    have e1 : C.str.vcomp (C.str.hcomp (C.str.hcomp (C.str.id2 Z.arrow) β.two) α.two) (C.str.hcomp v.cell (C.str.id2 u.map)) =
        C.str.hcomp v'.cell α.two := by rw [← C.str.interchange, β.coh, C.str.vcomp_id2]
    have e2 : C.str.vcomp (C.str.hcomp v'.cell (C.str.id2 u'.map)) (C.str.hcomp (C.str.id2 Y.arrow) α.two) =
        C.str.hcomp v'.cell α.two := by rw [← C.str.interchange, C.str.vcomp_id2, C.str.id2_vcomp]
    have H1 := (hV rfl A.symm A'.symm hb (hC rfl A (C.str.hcomp v.cell (C.str.id2 u.map)))).trans (heq_of_eq e1)
    have H2 := (hV rfl rfl A'.symm (hC rfl A' (C.str.hcomp v'.cell (C.str.id2 u'.map))) HEq.rfl).trans (heq_of_eq e2)
    have K := eq_of_heq (H1.trans H2.symm)
    exact (C.str.vcomp_assoc _ _ _).symm.trans ((congrArg (fun t => C.str.vcomp t u.cell) K).trans
      ((C.str.vcomp_assoc _ _ _).trans (congrArg (C.str.vcomp _) α.coh)))⟩
theorem L_idc {X Y : LaxSliceObj C c} (f : LaxSliceHom C c X Y) : laxSliceComp1 C c (laxSliceId1 C c Y) f = f := by
  have B := (C.str.comp1_id1 Y.arrow).symm
  have A := C.str.comp1_assoc Y.arrow (C.str.id1 Y.dom) f.map
  have hb : HEq (castEq rfl A (C.str.hcomp (castEq rfl B (C.str.id2 Y.arrow)) (C.str.id2 f.map))) (C.str.id2 (C.str.comp1 Y.arrow f.map)) :=
    (hC rfl A _).trans ((hH rfl B.symm rfl rfl (hC rfl B _) HEq.rfl).trans (heq_of_eq (C.str.hcomp_id2 _ _)))
  exact hx c (C.str.id1_comp1 f.map)
    ((hV rfl rfl (congrArg (C.str.comp1 Y.arrow) (C.str.id1_comp1 f.map)) hb HEq.rfl).trans (heq_of_eq (C.str.id2_vcomp _)))
theorem L_cid {X Y : LaxSliceObj C c} (v : LaxSliceHom C c X Y) : laxSliceComp1 C c v (laxSliceId1 C c X) = v := by
  have B := (C.str.comp1_id1 X.arrow).symm
  have A := C.str.comp1_assoc Y.arrow v.map (C.str.id1 X.dom)
  have hb : HEq (castEq rfl A (C.str.hcomp v.cell (C.str.id2 (C.str.id1 X.dom)))) v.cell :=
    (hC rfl A _).trans ((hC _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_right v.cell)))
  exact hx c (C.str.comp1_id1 v.map)
    ((hV rfl B.symm (congrArg (C.str.comp1 Y.arrow) (C.str.comp1_id1 v.map)) hb (hC rfl B _)).trans
      (heq_of_eq (C.str.vcomp_id2 _)))
theorem L_as {X Y Z W : LaxSliceObj C c} (w : LaxSliceHom C c Z W) (v : LaxSliceHom C c Y Z) (u : LaxSliceHom C c X Y) :
    laxSliceComp1 C c (laxSliceComp1 C c w v) u = laxSliceComp1 C c w (laxSliceComp1 C c v u) := by
  have A1 := C.str.comp1_assoc W.arrow (C.str.comp1 w.map v.map) u.map
  have A2 := C.str.comp1_assoc W.arrow w.map v.map
  have A3 := C.str.comp1_assoc W.arrow w.map (C.str.comp1 v.map u.map)
  have A4 := C.str.comp1_assoc Z.arrow v.map u.map
  have G1 : C.str.comp1 W.arrow (C.str.comp1 (C.str.comp1 w.map v.map) u.map) =
      C.str.comp1 (C.str.comp1 (C.str.comp1 W.arrow w.map) v.map) u.map := by simp only [C.str.comp1_assoc]
  have G2 : C.str.comp1 W.arrow (C.str.comp1 w.map (C.str.comp1 v.map u.map)) =
      C.str.comp1 (C.str.comp1 (C.str.comp1 W.arrow w.map) v.map) u.map := by simp only [C.str.comp1_assoc]
  have hL : HEq (laxSliceComp1 C c (laxSliceComp1 C c w v) u).cell
      (C.str.vcomp (C.str.hcomp (C.str.vcomp (C.str.hcomp w.cell (C.str.id2 v.map)) v.cell)
        (C.str.id2 u.map)) u.cell) :=
    hV rfl rfl G1 ((hC rfl A1 _).trans (hH rfl A2.symm rfl rfl (hV rfl rfl A2.symm (hC rfl A2 _) HEq.rfl) HEq.rfl)) HEq.rfl
  have eL : C.str.vcomp (C.str.hcomp (C.str.vcomp (C.str.hcomp w.cell (C.str.id2 v.map)) v.cell) (C.str.id2 u.map)) u.cell =
      C.str.vcomp (C.str.hcomp (C.str.hcomp w.cell (C.str.id2 v.map)) (C.str.id2 u.map))
        (C.str.vcomp (C.str.hcomp v.cell (C.str.id2 u.map)) u.cell) := by rw [wr, C.str.vcomp_assoc]
  have hb : HEq (castEq rfl A3 (C.str.hcomp w.cell (C.str.id2 (C.str.comp1 v.map u.map))))
      (C.str.hcomp (C.str.hcomp w.cell (C.str.id2 v.map)) (C.str.id2 u.map)) := by
    refine (hC rfl A3 _).trans ?_
    rw [← C.str.hcomp_id2]
    exact (heq_of_eq (C.str.hcomp_assoc _ _ _)).symm.trans (hC _ _ _)
  have hR : HEq (laxSliceComp1 C c w (laxSliceComp1 C c v u)).cell
      (C.str.vcomp (C.str.hcomp (C.str.hcomp w.cell (C.str.id2 v.map)) (C.str.id2 u.map))
        (C.str.vcomp (C.str.hcomp v.cell (C.str.id2 u.map)) u.cell)) :=
    hV rfl A4.symm G2 hb (hV rfl rfl A4.symm (hC rfl A4 _) HEq.rfl)
  exact hx c (C.str.comp1_assoc w.map v.map u.map) ((hL.trans (heq_of_eq eL)).trans hR.symm)
theorem castTwo {X Y : LaxSliceObj C c} {u u' v v' : LaxSliceHom C c X Y} (e1 : u = u') (e2 : v = v')
    (t : LaxSliceTwoCell C c u v) : HEq (castEq e1 e2 t).two t.two := by
  subst e1; subst e2; exact HEq.rfl
def SS : Strict2CatStruct (LaxSliceObj C c) (LaxSliceHom C c) (LaxSliceTwoCell C c) where
  id1 := laxSliceId1 C c
  comp1 := laxSliceComp1 C c
  id1_comp1 := L_idc c
  comp1_id1 := L_cid c
  comp1_assoc := L_as c
  id2 := sid2 c
  vcomp := svc c
  id2_vcomp α := tx c (C.str.id2_vcomp α.two)
  vcomp_id2 α := tx c (C.str.vcomp_id2 α.two)
  vcomp_assoc γ β α := tx c (C.str.vcomp_assoc γ.two β.two α.two)
  hcomp := shc c
  hcomp_id2 g f := tx c (C.str.hcomp_id2 g.map f.map)
  interchange β₂ β₁ α₂ α₁ := tx c (C.str.interchange β₂.two β₁.two α₂.two α₁.two)
  hcomp_id1_left α := tx c (eq_of_heq ((castTwo c _ _ _).trans ((hC _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_left α.two)))))
  hcomp_id1_right α := tx c (eq_of_heq ((castTwo c _ _ _).trans ((hC _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_right α.two)))))
  hcomp_assoc γ β α := tx c (eq_of_heq ((castTwo c _ _ _).trans ((hC _ _ _).symm.trans (heq_of_eq (C.str.hcomp_assoc γ.two β.two α.two)))))
theorem cellH {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y} (h : u = v) : HEq u.cell v.cell := by
  subst h; exact HEq.rfl
abbrev S2 : Strict2Cat.{v} := ⟨LaxSliceObj C c, LaxSliceHom C c, LaxSliceTwoCell C c, SS c⟩
theorem P3 (D : IsLocallyDiscrete C) : IsLocallyDiscrete (S2 c) ∧
    ∀ (X Y : LaxSliceObj C c),
      ∃ (toStrict : LaxSliceHom C c X Y → StrictSliceHom C c X Y)
        (ofStrict : StrictSliceHom C c X Y → LaxSliceHom C c X Y),
        (∀ u, ofStrict (toStrict u) = u) ∧ (∀ s, toStrict (ofStrict s) = s) ∧ (∀ u, (toStrict u).map = u.map) := by
  have hU : ∀ {a b : C.Obj} {f g g' : C.Hom a b} (e : g = g') (α : C.TwoCell f g) (β : C.TwoCell f g'), HEq α β := by
    intro a b f g g' e α β; subst e; exact heq_of_eq (D.2 α β)
  refine ⟨⟨fun {X Y u v} θ => hx c (D.1 θ.two) (hU (congrArg (C.str.comp1 Y.arrow) (D.1 θ.two)) _ _),
    fun α β => tx c (D.2 α.two β.two)⟩, fun X Y => ⟨fun u => ⟨u.map, (D.1 u.cell).symm⟩,
    fun t => ⟨t.map, castEq rfl t.comm.symm (C.str.id2 X.arrow)⟩, fun u => hx c rfl (heq_of_eq (D.2 _ _)),
    fun t => rfl, fun u => rfl⟩⟩
theorem P2 (X : Strict2Cat.{v}) :
    ∃ (toCone : Strict2Functor X (S2 c) → (F : Strict2Functor X C) × LaxCone X C c F)
      (ofCone : ((F : Strict2Functor X C) × LaxCone X C c F) → Strict2Functor X (S2 c)),
      (∀ K : Strict2Functor X (S2 c), ofCone (toCone K) = K) ∧
      (∀ P : (F : Strict2Functor X C) × LaxCone X C c F, toCone (ofCone P) = P) :=
  ⟨fun K => ⟨{ mapObj := fun x => (K.mapObj x).dom
               mapHom := fun h => (K.mapHom h).map
               map_id1 := fun x => congrArg LaxSliceHom.map (K.map_id1 x)
               map_comp1 := fun g f => congrArg LaxSliceHom.map (K.map_comp1 g f)
               mapTwo := fun θ => (K.mapTwo θ).two
               map_id2 := fun f => congrArg LaxSliceTwoCell.two (K.map_id2 f)
               map_vcomp := fun β α => congrArg LaxSliceTwoCell.two (K.map_vcomp β α)
               map_hcomp := fun β α => eq_of_heq ((hC _ _ _).trans ((castTwo c _ _ _).symm.trans
                 (heq_of_eq (congrArg LaxSliceTwoCell.two (K.map_hcomp β α))))) },
             { leg := fun x => (K.mapObj x).arrow
               cell := fun h => (K.mapHom h).cell
               cell_id1 := fun x => eq_of_heq ((hC _ _ _).trans ((cellH c (K.map_id1 x)).trans
                 (hC rfl (C.str.comp1_id1 (K.mapObj x).arrow).symm (C.str.id2 (K.mapObj x).arrow))))
               cell_comp1 := fun k h => eq_of_heq ((hC _ _ _).trans (cellH c (K.map_comp1 k h)))
               cell_two := fun θ => (K.mapTwo θ).coh }⟩,
   fun P => { mapObj := fun x => ⟨P.1.mapObj x, P.2.leg x⟩
              mapHom := fun h => ⟨P.1.mapHom h, P.2.cell h⟩
              map_id1 := fun x => hx c (P.1.map_id1 x) ((hC _ _ _).symm.trans ((heq_of_eq (P.2.cell_id1 x)).trans
                (hC rfl (C.str.comp1_id1 (P.2.leg x)).symm (C.str.id2 (P.2.leg x))).symm))
              map_comp1 := fun k h => hx c (P.1.map_comp1 k h) ((hC _ _ _).symm.trans (heq_of_eq (P.2.cell_comp1 k h)))
              mapTwo := fun θ => ⟨P.1.mapTwo θ, P.2.cell_two θ⟩
              map_id2 := fun f => tx c (P.1.map_id2 f)
              map_vcomp := fun β α => tx c (P.1.map_vcomp β α)
              map_hcomp := fun β α => tx c (eq_of_heq ((castTwo c _ _ _).trans ((hC _ _ _).symm.trans
                (heq_of_eq (P.1.map_hcomp β α))))) },
   fun _ => rfl, fun _ => rfl⟩
abbrev CO := LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)
abbrev oc (X : LaxSliceObj C c) : CO c := ⟨X.dom, PUnit.unit, X.arrow⟩
abbrev co (Y : CO c) : LaxSliceObj C c := ⟨Y.left, Y.hom⟩
def hc {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) (oc c X) (oc c Y) :=
  ⟨u.map, PUnit.unit, castEq (C.str.id1_comp1 X.arrow).symm rfl u.cell⟩
def hs {X Y : CO c} (u : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y) : LaxSliceHom C c (co c X) (co c Y) :=
  ⟨u.mapLeft, castEq (C.str.id1_comp1 X.hom) rfl u.cell⟩
theorem cx {X Y : CO c} {u v : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y} (h : u.mapLeft = v.mapLeft)
    (hc : HEq u.cell v.cell) : u = v := by
  cases u; cases v; cases h; cases eq_of_heq hc; rfl
theorem tcx {X Y : CO c} {u v : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y}
    {α β : LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) u v} (h : α.twoLeft = β.twoLeft) : α = β := by
  cases α; cases β; cases h; rfl
theorem rt1 {X Y : LaxSliceObj C c} (u : LaxSliceHom C c X Y) : hs c (hc c u) = u :=
  hx c rfl ((hC (C.str.id1_comp1 X.arrow) rfl (castEq (C.str.id1_comp1 X.arrow).symm rfl u.cell)).trans (hC _ rfl u.cell))
theorem rt2 {X Y : CO c} (u : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y) : hc c (hs c u) = u :=
  cx c rfl ((hC (C.str.id1_comp1 X.hom).symm rfl (castEq (C.str.id1_comp1 X.hom) rfl u.cell)).trans (hC _ rfl u.cell))
def tc {X Y : LaxSliceObj C c} {u v : LaxSliceHom C c X Y} (θ : LaxSliceTwoCell C c u v) :
    LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) (hc c u) (hc c v) :=
  ⟨θ.two, PUnit.unit, by
    have e := (C.str.id1_comp1 X.arrow).symm
    have h1 : HEq (C.str.vcomp (C.str.hcomp (C.str.id2 Y.arrow) θ.two) (castEq e rfl u.cell)) v.cell :=
      (hV e.symm rfl rfl HEq.rfl (hC e rfl u.cell)).trans (heq_of_eq θ.coh)
    have h2 : C.str.vcomp (castEq e rfl v.cell) (C.str.hcomp (C.str.id2 (C.str.id1 c)) (C.str.id2 X.arrow)) = castEq e rfl v.cell := by
      rw [C.str.hcomp_id2, C.str.vcomp_id2]
    exact eq_of_heq (h1.trans ((heq_of_eq h2).trans (hC e rfl v.cell)).symm)⟩
def ts {X Y : CO c} {u v : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y}
    (θ : LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) u v) : LaxSliceTwoCell C c (hs c u) (hs c v) :=
  ⟨θ.twoLeft, by
    have e := C.str.id1_comp1 X.hom
    have h1 : HEq (C.str.vcomp (C.str.hcomp (C.str.id2 Y.hom) θ.twoLeft) (castEq e rfl u.cell))
        (C.str.vcomp (C.str.hcomp (C.str.id2 Y.hom) θ.twoLeft) u.cell) := hV e.symm rfl rfl HEq.rfl (hC e rfl u.cell)
    have h2 : C.str.vcomp v.cell (C.str.hcomp ((const2Functor unit2Cat C c).mapTwo θ.twoRight) (C.str.id2 X.hom)) = v.cell :=
      (congrArg (C.str.vcomp v.cell) (C.str.hcomp_id2 _ _)).trans (C.str.vcomp_id2 _)
    exact eq_of_heq ((h1.trans (heq_of_eq (θ.coh.trans h2))).trans (hC e rfl v.cell).symm)⟩
theorem castTwoK {X Y : CO c} {u u' v v' : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y} (e1 : u = u') (e2 : v = v')
    (t : LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) u v) : HEq (castEq e1 e2 t).twoLeft t.twoLeft := by
  subst e1; subst e2; exact HEq.rfl
theorem KL1 {a b : CO c} (f : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) a b) :
    hc c (laxSliceComp1 C c (hs c (hc c (laxSliceId1 C c (co c b)))) (hs c f)) = f :=
  (congrArg (fun t => hc c (laxSliceComp1 C c t (hs c f))) (rt1 c _)).trans ((congrArg (hc c) (L_idc c (hs c f))).trans (rt2 c f))
theorem KL2 {a b : CO c} (f : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) a b) :
    hc c (laxSliceComp1 C c (hs c f) (hs c (hc c (laxSliceId1 C c (co c a))))) = f :=
  (congrArg (fun t => hc c (laxSliceComp1 C c (hs c f) t)) (rt1 c _)).trans ((congrArg (hc c) (L_cid c (hs c f))).trans (rt2 c f))
theorem KL3 {a b d e : CO c} (h : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) d e) (g : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) b d)
    (f : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) a b) :
    hc c (laxSliceComp1 C c (hs c (hc c (laxSliceComp1 C c (hs c h) (hs c g)))) (hs c f)) =
      hc c (laxSliceComp1 C c (hs c h) (hs c (hc c (laxSliceComp1 C c (hs c g) (hs c f))))) :=
  (congrArg (fun t => hc c (laxSliceComp1 C c t (hs c f))) (rt1 c _)).trans ((congrArg (hc c) (L_as c _ _ _)).trans
    (congrArg (fun t => hc c (laxSliceComp1 C c (hs c h) t)) (rt1 c _).symm))
def KK : Strict2CatStruct (CO c) (LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c)) (LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c)) where
  id1 X := hc c (laxSliceId1 C c (co c X))
  comp1 g f := hc c (laxSliceComp1 C c (hs c g) (hs c f))
  id1_comp1 f := KL1 c f
  comp1_id1 f := KL2 c f
  comp1_assoc h g f := KL3 c h g f
  id2 u := ⟨C.str.id2 u.mapLeft, PUnit.unit,
    ((congrArg (fun t => C.str.vcomp t u.cell) (C.str.hcomp_id2 _ _)).trans (C.str.id2_vcomp _)).trans
      (((congrArg (C.str.vcomp u.cell) (C.str.hcomp_id2 _ _)).trans (C.str.vcomp_id2 _)).symm)⟩
  vcomp {X Y} {u v w} β α := ⟨C.str.vcomp β.twoLeft α.twoLeft, PUnit.unit, by
    have ac : C.str.vcomp (C.str.hcomp (C.str.id2 Y.hom) α.twoLeft) u.cell = v.cell :=
      α.coh.trans ((congrArg (C.str.vcomp v.cell) (C.str.hcomp_id2 _ _)).trans (C.str.vcomp_id2 _))
    have bc : C.str.vcomp (C.str.hcomp (C.str.id2 Y.hom) β.twoLeft) v.cell = w.cell :=
      β.coh.trans ((congrArg (C.str.vcomp w.cell) (C.str.hcomp_id2 _ _)).trans (C.str.vcomp_id2 _))
    have e : C.str.vcomp (C.str.hcomp (C.str.id2 Y.hom) (C.str.vcomp β.twoLeft α.twoLeft)) u.cell = w.cell :=
      (congrArg (fun t => C.str.vcomp t u.cell) (wl _ _ _)).trans ((C.str.vcomp_assoc _ _ _).trans
        ((congrArg (C.str.vcomp _) ac).trans bc))
    exact e.trans (((congrArg (C.str.vcomp w.cell) (C.str.hcomp_id2 _ _)).trans (C.str.vcomp_id2 _)).symm)⟩
  id2_vcomp α := tcx c (C.str.id2_vcomp α.twoLeft)
  vcomp_id2 α := tcx c (C.str.vcomp_id2 α.twoLeft)
  vcomp_assoc γ β α := tcx c (C.str.vcomp_assoc γ.twoLeft β.twoLeft α.twoLeft)
  hcomp β α := tc c (shc c (ts c β) (ts c α))
  hcomp_id2 g f := tcx c (C.str.hcomp_id2 g.mapLeft f.mapLeft)
  interchange β₂ β₁ α₂ α₁ := tcx c (C.str.interchange β₂.twoLeft β₁.twoLeft α₂.twoLeft α₁.twoLeft)
  hcomp_id1_left α := tcx c (eq_of_heq ((castTwoK c _ _ _).trans ((hC _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_left α.twoLeft)))))
  hcomp_id1_right α := tcx c (eq_of_heq ((castTwoK c _ _ _).trans ((hC _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_right α.twoLeft)))))
  hcomp_assoc γ β α := tcx c (eq_of_heq ((castTwoK c _ _ _).trans ((hC _ _ _).symm.trans
    (heq_of_eq (C.str.hcomp_assoc γ.twoLeft β.twoLeft α.twoLeft)))))
abbrev K2 : Strict2Cat.{v} := ⟨CO c, LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c), LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c), KK c⟩
def toF : Strict2Functor (S2 c) (K2 c) where
  mapObj := oc c
  mapHom := hc c
  map_id1 _ := rfl
  map_comp1 g f := (congrArg (fun t => hc c (laxSliceComp1 C c t f)) (rt1 c g).symm).trans
    (congrArg (fun t => hc c (laxSliceComp1 C c (hs c (hc c g)) t)) (rt1 c f).symm)
  mapTwo := tc c
  map_id2 _ := tcx c rfl
  map_vcomp _ _ := tcx c rfl
  map_hcomp _ _ := tcx c (eq_of_heq (castTwoK c _ _ _))
def invF : Strict2Functor (K2 c) (S2 c) where
  mapObj := co c
  mapHom := hs c
  map_id1 _ := rt1 c _
  map_comp1 _ _ := rt1 c _
  mapTwo := ts c
  map_id2 _ := tx c rfl
  map_vcomp _ _ := tx c rfl
  map_hcomp _ _ := tx c (eq_of_heq (castTwo c _ _ _))
theorem twH {X Y : LaxSliceObj C c} {u u' v v' : LaxSliceHom C c X Y} (eu : u = u') (ev : v = v')
    (s : LaxSliceTwoCell C c u v) (t : LaxSliceTwoCell C c u' v') (h : HEq s.two t.two) : HEq s t := by
  subst eu; subst ev; exact heq_of_eq (tx c (eq_of_heq h))
theorem twHK {X Y : CO c} {u u' v v' : LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c) X Y} (eu : u = u') (ev : v = v')
    (s : LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) u v) (t : LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c) u' v')
    (h : HEq s.twoLeft t.twoLeft) : HEq s t := by
  subst eu; subst ev; exact heq_of_eq (tcx c (eq_of_heq h))
def IS : Strict2Iso (S2 c) (K2 c) where
  toFun := toF c
  invFun := invF c
  left_inv := fext _ _ rfl (fun f => heq_of_eq (rt1 c f)) (fun _ => twH c (rt1 c _) (rt1 c _) _ _ HEq.rfl)
  right_inv := fext _ _ rfl (fun f => heq_of_eq (rt2 c f)) (fun _ => twHK c (rt2 c _) (rt2 c _) _ _ HEq.rfl)
end
inductive M3 : Type where
  | one : M3
  | a : M3
  | b : M3
def m3 : M3 → M3 → M3
  | M3.one, f => f
  | M3.a, _ => M3.a
  | M3.b, _ => M3.b
def le3 : M3 → M3 → Prop
  | M3.one, M3.one => True
  | M3.a, M3.a => True
  | M3.a, M3.b => True
  | M3.b, M3.b => True
  | _, _ => False
theorem le3r (f : M3) : le3 f f := by cases f <;> trivial
theorem le3t (f g h : M3) (h1 : le3 f g) (h2 : le3 g h) : le3 f h := by
  cases f <;> cases g <;> cases h <;> first | trivial | exact h1.elim | exact h2.elim
theorem le3h (g g' f f' : M3) (h1 : le3 g g') (h2 : le3 f f') : le3 (m3 g f) (m3 g' f') := by
  cases g <;> cases g' <;> first | exact h1.elim | exact h2 | trivial
theorem m3a (h g f : M3) : m3 (m3 h g) f = m3 h (m3 g f) := by cases h <;> rfl
theorem m3r (f : M3) : m3 f M3.one = f := by cases f <;> rfl
theorem plE {p : Prop} (x y : PLift p) : x = y := by cases x; cases y; rfl
def C3 : Strict2Cat.{0} where
  Obj := Unit
  Hom _ _ := M3
  TwoCell f g := PLift (le3 f g)
  str :=
    { id1 := fun _ => M3.one
      comp1 := fun g f => m3 g f
      id1_comp1 := fun _ => rfl
      comp1_id1 := fun f => m3r f
      comp1_assoc := fun h g f => m3a h g f
      id2 := fun f => ⟨le3r f⟩
      vcomp := fun β α => ⟨le3t _ _ _ α.down β.down⟩
      id2_vcomp := fun _ => plE _ _
      vcomp_id2 := fun _ => plE _ _
      vcomp_assoc := fun _ _ _ => plE _ _
      hcomp := fun β α => ⟨le3h _ _ _ _ β.down α.down⟩
      hcomp_id2 := fun _ _ => plE _ _
      interchange := fun _ _ _ _ => plE _ _
      hcomp_id1_left := fun _ => plE _ _
      hcomp_id1_right := fun _ => plE _ _
      hcomp_assoc := fun _ _ _ => plE _ _ }
theorem P4 : ∃ (C : Strict2Cat.{0}) (c : C.Obj) (X Y : LaxSliceObj C c),
      Nonempty (LaxSliceHom C c X Y) ∧
      (StrictSliceHom C c X Y → False) ∧
      (OplaxSliceHom C c X Y → False) ∧
      Nonempty (OplaxSliceHom C c Y X) ∧
      (LaxSliceHom C c Y X → False) :=
  ⟨C3, (), ⟨(), M3.a⟩, ⟨(), M3.b⟩, ⟨⟨M3.one, ⟨trivial⟩⟩⟩,
    (fun s => by obtain ⟨h, hc⟩ := s; cases h <;> cases hc),
    (fun s => by obtain ⟨h, ⟨hc⟩⟩ := s; cases h <;> exact hc.elim),
    ⟨⟨M3.one, ⟨trivial⟩⟩⟩,
    (fun s => by obtain ⟨h, ⟨hc⟩⟩ := s; cases h <;> exact hc.elim)⟩
end OMA.S_mo_68728.D185
open OMA.S_mo_68728 OMA.S_mo_68728.D185 in
theorem OMA.solution : type_of% @OMA.S_mo_68728.main :=
  ⟨fun _ c => ⟨SS c, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => HEq.rfl, ⟨KK c, ⟨IS c⟩⟩, P2 c, P3 c⟩, P4⟩
