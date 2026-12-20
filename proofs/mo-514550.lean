import OMAStatements.S_mo_514550

namespace OMA.S_mo_514550.Proof
open OMA.S_mo_514550

theorem cone_ext {D : SmallCat} {C : Cat} {F : DiagramFunctor D C} {X Y : C.Obj}
    {θ₁ θ₂ : Cone F X Y} (h : ∀ d, θ₁.leg d = θ₂.leg d) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂
  have e := funext h
  simp only at e; subst e; rfl

theorem cocone_ext {D : SmallCat} {C : Cat} {G : OpDiagramFunctor D C} {X Y : C.Obj}
    {ψ₁ ψ₂ : Cocone G X Y} (h : ∀ d, ψ₁.leg d = ψ₂.leg d) : ψ₁ = ψ₂ := by
  cases ψ₁; cases ψ₂
  have e := funext h
  simp only at e; subst e; rfl

section
variable {D : SmallCat} {C : Cat} {F : DiagramFunctor D C} {G : OpDiagramFunctor D C}

theorem Linv_pre (L : LimitData F) {X' X Y : C.Obj} (f : C.Hom X' X) (θ : Cone F X Y) :
    (L.univ X' Y).invFun (θ.precomp f) = C.comp f ((L.univ X Y).invFun θ) := by
  have e := L.natural_left f ((L.univ X Y).invFun θ)
  rw [(L.univ X Y).right_inv] at e
  rw [← e, (L.univ X' Y).left_inv]

theorem Linv_post (L : LimitData F) {X Y Y' : C.Obj} (θ : Cone F X Y) (g : C.Hom Y Y') :
    (L.univ X Y').invFun (θ.postcomp g) = C.comp ((L.univ X Y).invFun θ) (L.limF.map g) := by
  have e := L.natural_right ((L.univ X Y).invFun θ) g
  rw [(L.univ X Y).right_inv] at e
  rw [← e, (L.univ X Y').left_inv]

theorem Kinv_pre (K : ColimitData G) {X' X Y : C.Obj} (f : C.Hom X' X) (ψ : Cocone G X Y) :
    (K.univ X' Y).invFun (ψ.precomp f) = C.comp (K.colimG.map f) ((K.univ X Y).invFun ψ) := by
  have e := K.natural_left f ((K.univ X Y).invFun ψ)
  rw [(K.univ X Y).right_inv] at e
  rw [← e, (K.univ X' Y).left_inv]

theorem Kinv_post (K : ColimitData G) {X Y Y' : C.Obj} (ψ : Cocone G X Y) (g : C.Hom Y Y') :
    (K.univ X Y').invFun (ψ.postcomp g) = C.comp ((K.univ X Y).invFun ψ) g := by
  have e := K.natural_right ((K.univ X Y).invFun ψ) g
  rw [(K.univ X Y).right_inv] at e
  rw [← e, (K.univ X Y').left_inv]

theorem Ainv_left {L R : EndoFunctor C} (A : Adjunction L R) {X' X Y : C.Obj} (f : C.Hom X' X)
    (g : C.Hom X (R.obj Y)) :
    (A.homEquiv X' Y).invFun (C.comp f g) = C.comp (L.map f) ((A.homEquiv X Y).invFun g) := by
  have e := A.natural_left f ((A.homEquiv X Y).invFun g)
  rw [(A.homEquiv X Y).right_inv] at e
  rw [← e, (A.homEquiv X' Y).left_inv]

theorem Ainv_right {L R : EndoFunctor C} (A : Adjunction L R) {X Y Y' : C.Obj}
    (g : C.Hom X (R.obj Y)) (k : C.Hom Y Y') :
    (A.homEquiv X Y').invFun (C.comp g (R.map k)) = C.comp ((A.homEquiv X Y).invFun g) k := by
  have e := A.natural_right ((A.homEquiv X Y).invFun g) k
  rw [(A.homEquiv X Y).right_inv] at e
  rw [← e, (A.homEquiv X Y').left_inv]

def adjOfStar (L : LimitData F) (K : ColimitData G) (S : StarEquiv F G) :
    Adjunction K.colimG L.limF where
  homEquiv X Y :=
    { toFun := fun h => (L.univ X Y).invFun ((S.equiv X Y).toFun ((K.univ X Y).toFun h))
      invFun := fun g => (K.univ X Y).invFun ((S.equiv X Y).invFun ((L.univ X Y).toFun g))
      left_inv := fun h => by
        rw [(L.univ X Y).right_inv, (S.equiv X Y).left_inv, (K.univ X Y).left_inv]
      right_inv := fun g => by
        rw [(K.univ X Y).right_inv, (S.equiv X Y).right_inv, (L.univ X Y).left_inv] }
  natural_left f h := by
    dsimp only
    rw [K.natural_left, S.natural_left, Linv_pre]
  natural_right h g := by
    dsimp only
    rw [K.natural_right, S.natural_right, Linv_post]

def starOfAdj (L : LimitData F) (K : ColimitData G) (A : Adjunction K.colimG L.limF) :
    StarEquiv F G where
  equiv X Y :=
    { toFun := fun ψ => (L.univ X Y).toFun ((A.homEquiv X Y).toFun ((K.univ X Y).invFun ψ))
      invFun := fun θ => (K.univ X Y).toFun ((A.homEquiv X Y).invFun ((L.univ X Y).invFun θ))
      left_inv := fun ψ => by
        rw [(L.univ X Y).left_inv, (A.homEquiv X Y).left_inv, (K.univ X Y).right_inv]
      right_inv := fun θ => by
        rw [(K.univ X Y).left_inv, (A.homEquiv X Y).right_inv, (L.univ X Y).right_inv] }
  natural_left f ψ := by
    dsimp only
    rw [Kinv_pre, A.natural_left, L.natural_left]
  natural_right ψ g := by
    dsimp only
    rw [Kinv_post, A.natural_right, L.natural_right]
end

theorem part1 : ∀ (D : SmallCat) (C : Cat) (F : DiagramFunctor D C) (G : OpDiagramFunctor D C)
       (L : LimitData F) (K : ColimitData G),
       Nonempty (StarEquiv F G) ↔ Nonempty (Adjunction K.colimG L.limF) :=
  fun _ _ _ _ L K => ⟨fun ⟨S⟩ => ⟨adjOfStar L K S⟩, fun ⟨A⟩ => ⟨starOfAdj L K A⟩⟩


def starOfAdjD {D : SmallCat} {C : Cat} (A : AdjDiagram D C) : StarEquiv A.F A.G where
  equiv X Y :=
    { toFun := fun ψ =>
        { leg := fun d => ((A.adj d).homEquiv X Y).toFun (ψ.leg d)
          comm := fun {d d'} α => (A.mate α X Y (ψ.leg d)).symm.trans
            (congrArg ((A.adj d').homEquiv X Y).toFun (ψ.comm α)) }
      invFun := fun θ =>
        { leg := fun d => ((A.adj d).homEquiv X Y).invFun (θ.leg d)
          comm := fun {d d'} α =>
            (((A.adj d').homEquiv X Y).left_inv _).symm.trans
              ((congrArg ((A.adj d').homEquiv X Y).invFun (A.mate α X Y _)).trans
                ((congrArg (fun z => ((A.adj d').homEquiv X Y).invFun (C.comp z (A.F.mapD α Y)))
                    (((A.adj d).homEquiv X Y).right_inv _)).trans
                  (congrArg ((A.adj d').homEquiv X Y).invFun (θ.comm α)))) }
      left_inv := fun ψ => cocone_ext fun d => ((A.adj d).homEquiv X Y).left_inv _
      right_inv := fun θ => cone_ext fun d => ((A.adj d).homEquiv X Y).right_inv _ }
  natural_left f ψ := cone_ext fun d => (A.adj d).natural_left f (ψ.leg d)
  natural_right ψ g := cone_ext fun d => (A.adj d).natural_right (ψ.leg d) g

theorem part2b : ∀ (D : SmallCat) (C : Cat) (F : DiagramFunctor D C)
        (Gobj : D.Obj → EndoFunctor C)
        (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d)),
        ∃ (mapD : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom ((Gobj d').obj X) ((Gobj d).obj X)),
          (∀ (d : D.Obj) (X : C.Obj), mapD (D.id d) X = C.id ((Gobj d).obj X)) ∧
          (∀ {a b c : D.Obj} (α : D.Hom a b) (β : D.Hom b c) (X : C.Obj),
            mapD (D.comp α β) X = C.comp (mapD β X) (mapD α X)) ∧
          (∀ {d d' : D.Obj} (α : D.Hom d d') {X Y : C.Obj} (f : C.Hom X Y),
            C.comp (mapD α X) ((Gobj d).map f) = C.comp ((Gobj d').map f) (mapD α Y)) ∧
          (∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
            ((adj d').homEquiv X Y).toFun (C.comp (mapD α X) h) =
              C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)) ∧
          (∀ (mapD' : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom ((Gobj d').obj X) ((Gobj d).obj X)),
            (∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
              ((adj d').homEquiv X Y).toFun (C.comp (mapD' α X) h) =
                C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)) →
            ∀ {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj),
              mapD' α X = mapD α X) := by
  intro D C F Gobj adj
  have inj : ∀ (d : D.Obj) (X Y : C.Obj) (a b : C.Hom ((Gobj d).obj X) Y),
      ((adj d).homEquiv X Y).toFun a = ((adj d).homEquiv X Y).toFun b → a = b := by
    intro d X Y a b h
    rw [← ((adj d).homEquiv X Y).left_inv a, h, ((adj d).homEquiv X Y).left_inv]
  let md : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom ((Gobj d').obj X) ((Gobj d).obj X) :=
    fun {d d'} α X => ((adj d').homEquiv X ((Gobj d).obj X)).invFun
      (C.comp (((adj d).homEquiv X ((Gobj d).obj X)).toFun (C.id _)) (F.mapD α _))
  have hmd : ∀ {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj),
      ((adj d').homEquiv X ((Gobj d).obj X)).toFun (md α X) =
        C.comp (((adj d).homEquiv X ((Gobj d).obj X)).toFun (C.id _)) (F.mapD α _) :=
    fun α X => ((adj _).homEquiv _ _).right_inv _
  have adjh : ∀ (d : D.Obj) (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
      ((adj d).homEquiv X Y).toFun h =
        C.comp (((adj d).homEquiv X ((Gobj d).obj X)).toFun (C.id _)) (F.mapC d h) := by
    intro d X Y h
    have := (adj d).natural_right (C.id ((Gobj d).obj X)) h
    rw [C.id_comp] at this; exact this
  have P : ∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
      ((adj d').homEquiv X Y).toFun (C.comp (md α X) h) =
        C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y) := by
    intro d d' α X Y h
    exact ((adj d').natural_right (md α X) h).trans
      ((congrArg (fun z => C.comp z (F.mapC d' h)) (hmd α X)).trans
        ((C.comp_assoc _ _ _).trans
          ((congrArg (C.comp _) (F.interchange α h).symm).trans
            ((C.comp_assoc _ _ _).symm.trans
              (congrArg (fun z => C.comp z (F.mapD α Y)) (adjh d X Y h).symm)))))
  refine ⟨md, fun d X => ?_, fun {a b c} α β X => ?_, fun {d d'} α X Y f => ?_, P,
    fun mapD' hP {d d'} α X => ?_⟩
  · apply inj d X
    exact (congrArg _ (C.comp_id _)).symm.trans ((P (D.id d) X _ (C.id _)).trans
      ((congrArg (C.comp _) (F.mapD_id d _)).trans (C.comp_id _)))
  · apply inj c X
    exact ((congrArg _ (C.comp_id _)).symm.trans ((P (D.comp α β) X _ (C.id _)).trans
      (congrArg (C.comp _) (F.mapD_comp α β _)))).trans
      ((C.comp_assoc _ _ _).symm.trans
        ((congrArg (fun z => C.comp z (F.mapD β _)) (hmd α X)).symm.trans (P β X _ (md α X)).symm))
  · apply inj d' X
    have nl : ((adj d).homEquiv X ((Gobj d).obj Y)).toFun ((Gobj d).map f) =
        C.comp f (((adj d).homEquiv Y ((Gobj d).obj Y)).toFun (C.id _)) :=
      (congrArg _ (C.comp_id _)).symm.trans ((adj d).natural_left f (C.id _))
    exact (P α X _ _).trans ((congrArg (fun z => C.comp z (F.mapD α _)) nl).trans
      ((C.comp_assoc _ _ _).trans ((congrArg (C.comp f) (hmd α Y)).symm.trans
        ((adj d').natural_left f (md α Y)).symm)))
  · apply inj d' X
    exact (congrArg _ (C.comp_id _)).symm.trans ((hP α X _ (C.id _)).trans
      ((P α X _ (C.id _)).symm.trans (congrArg _ (C.comp_id _))))


section
variable {D : SmallCat} (I : InitialObj D) {C : Cat} {F : DiagramFunctor D C} {G : OpDiagramFunctor D C}

theorem tid : I.toObj I.init = D.id I.init := (I.unique _ _).symm
theorem tcomp {d d' : D.Obj} (α : D.Hom d d') : D.comp (I.toObj d) α = I.toObj d' := I.unique _ _

def coneOf {X Y : C.Obj} (h : C.Hom X (F.obj I.init Y)) : Cone F X Y where
  leg d := C.comp h (F.mapD (I.toObj d) Y)
  comm α := by rw [C.comp_assoc, ← F.mapD_comp, tcomp]

def coconeOf {X Y : C.Obj} (h : C.Hom (G.obj I.init X) Y) : Cocone G X Y where
  leg d := C.comp (G.mapD (I.toObj d) X) h
  comm α := by rw [← C.comp_assoc, ← G.mapD_comp, tcomp]

theorem coneOf_leg {X Y : C.Obj} (θ : Cone F X Y) : (coneOf I (θ.leg I.init) : Cone F X Y) = θ :=
  cone_ext fun d => θ.comm (I.toObj d)

theorem coconeOf_leg {X Y : C.Obj} (ψ : Cocone G X Y) : (coconeOf I (ψ.leg I.init) : Cocone G X Y) = ψ :=
  cocone_ext fun d => ψ.comm (I.toObj d)

theorem leg_coneOf {X Y : C.Obj} (h : C.Hom X (F.obj I.init Y)) : ((coneOf I h : Cone F X Y)).leg I.init = h := by
  show C.comp h (F.mapD (I.toObj I.init) Y) = h
  rw [tid, F.mapD_id, C.comp_id]

theorem leg_coconeOf {X Y : C.Obj} (h : C.Hom (G.obj I.init X) Y) : ((coconeOf I h : Cocone G X Y)).leg I.init = h := by
  show C.comp (G.mapD (I.toObj I.init) X) h = h
  rw [tid, G.mapD_id, C.id_comp]

def adjOfStarI (S : StarEquiv F G) : Adjunction (G.eval I.init) (F.eval I.init) where
  homEquiv X Y :=
    { toFun := fun h => ((S.equiv X Y).toFun (coconeOf I h)).leg I.init
      invFun := fun k => ((S.equiv X Y).invFun (coneOf I k)).leg I.init
      left_inv := fun h =>
        (congrArg (fun θ => ((S.equiv X Y).invFun θ).leg I.init)
          (coneOf_leg I ((S.equiv X Y).toFun (coconeOf I h)))).trans
          ((congrArg (fun ψ => ψ.leg I.init) ((S.equiv X Y).left_inv (coconeOf I h))).trans
            (leg_coconeOf I h))
      right_inv := fun k =>
        (congrArg (fun ψ => ((S.equiv X Y).toFun ψ).leg I.init)
          (coconeOf_leg I ((S.equiv X Y).invFun (coneOf I k)))).trans
          ((congrArg (fun θ => θ.leg I.init) ((S.equiv X Y).right_inv (coneOf I k))).trans
            (leg_coneOf I k)) }
  natural_left {X' X Y} f h := by
    show ((S.equiv X' Y).toFun (coconeOf I (C.comp (G.mapC I.init f) h))).leg I.init =
      C.comp f (((S.equiv X Y).toFun (coconeOf I h)).leg I.init)
    have e : coconeOf I (C.comp (G.mapC I.init f) h) = (coconeOf I h).precomp f :=
      cocone_ext fun d => (C.comp_assoc _ _ _).symm.trans
        ((congrArg (fun z => C.comp z h) (G.interchange (I.toObj d) f)).trans (C.comp_assoc _ _ _))
    exact (congrArg (fun ψ => ((S.equiv X' Y).toFun ψ).leg I.init) e).trans
      (congrArg (fun θ => θ.leg I.init) (S.natural_left f (coconeOf I h)))
  natural_right {X Y Y'} h g := by
    show ((S.equiv X Y').toFun (coconeOf I (C.comp h g))).leg I.init =
      C.comp (((S.equiv X Y).toFun (coconeOf I h)).leg I.init) (F.mapC I.init g)
    have e : coconeOf I (C.comp h g) = (coconeOf I h : Cocone G X Y).postcomp g :=
      cocone_ext fun d => (C.comp_assoc _ _ _).symm
    exact (congrArg (fun ψ => ((S.equiv X Y').toFun ψ).leg I.init) e).trans
      (congrArg (fun θ => θ.leg I.init) (S.natural_right (coconeOf I h) g))

def starOfAdjI (A : Adjunction (G.eval I.init) (F.eval I.init)) : StarEquiv F G where
  equiv X Y :=
    { toFun := fun ψ => coneOf I ((A.homEquiv X Y).toFun (ψ.leg I.init))
      invFun := fun θ => coconeOf I ((A.homEquiv X Y).invFun (θ.leg I.init))
      left_inv := fun ψ =>
        (congrArg (fun k => coconeOf I ((A.homEquiv X Y).invFun k)) (leg_coneOf I _)).trans
          ((congrArg (coconeOf I) ((A.homEquiv X Y).left_inv _)).trans (coconeOf_leg I ψ))
      right_inv := fun θ =>
        (congrArg (fun k => coneOf I ((A.homEquiv X Y).toFun k)) (leg_coconeOf I _)).trans
          ((congrArg (coneOf I) ((A.homEquiv X Y).right_inv _)).trans (coneOf_leg I θ)) }
  natural_left {X' X Y} f ψ := by
    show coneOf I ((A.homEquiv X' Y).toFun (C.comp (G.mapC I.init f) (ψ.leg I.init))) =
      (coneOf I ((A.homEquiv X Y).toFun (ψ.leg I.init))).precomp f
    have e := A.natural_left f (ψ.leg I.init)
    exact (congrArg (coneOf I) e).trans (cone_ext fun d => C.comp_assoc _ _ _)
  natural_right {X Y Y'} ψ g := by
    show coneOf I ((A.homEquiv X Y').toFun (C.comp (ψ.leg I.init) g)) =
      (coneOf I ((A.homEquiv X Y).toFun (ψ.leg I.init))).postcomp g
    have e := A.natural_right (ψ.leg I.init) g
    refine (congrArg (coneOf I) e).trans (cone_ext fun d => ?_)
    show C.comp (C.comp ((A.homEquiv X Y).toFun (ψ.leg I.init)) (F.mapC I.init g)) (F.mapD (I.toObj d) Y') =
      C.comp (C.comp ((A.homEquiv X Y).toFun (ψ.leg I.init)) (F.mapD (I.toObj d) Y)) (F.mapC d g)
    exact (C.comp_assoc _ _ _).trans ((congrArg (C.comp _) (F.interchange (I.toObj d) g)).trans
      (C.comp_assoc _ _ _).symm)
end

theorem part3a : ∀ (D : SmallCat) (I : InitialObj D) (C : Cat)
        (F : DiagramFunctor D C) (G : OpDiagramFunctor D C),
        Nonempty (StarEquiv F G) ↔ Nonempty (Adjunction (G.eval I.init) (F.eval I.init)) :=
  fun _ I _ _ _ => ⟨fun ⟨S⟩ => ⟨adjOfStarI I S⟩, fun ⟨A⟩ => ⟨starOfAdjI I A⟩⟩


section
variable (P : PointedCat)

def coneS (X Y : P.cat.Obj) : Cone (pointedSpanF P) X Y where
  leg d := match d with
    | SpanObj.center => P.cat.comp (P.toZero X) (P.fromZero Y)
    | SpanObj.left => P.toZero X
    | SpanObj.right => P.toZero X
  comm α := by
    cases α with
    | id => rename_i d; cases d <;> exact P.cat.comp_id _
    | leftToCenter => rfl
    | rightToCenter => rfl

def coconeS (X Y : P.cat.Obj) : Cocone (pointedSpanG P) X Y where
  leg d := match d with
    | SpanObj.center => P.cat.comp (P.toZero X) (P.fromZero Y)
    | SpanObj.left => P.fromZero Y
    | SpanObj.right => P.fromZero Y
  comm α := by
    cases α with
    | id => rename_i d; cases d <;> exact P.cat.id_comp _
    | leftToCenter => rfl
    | rightToCenter => rfl

theorem uniqK {X Y : P.cat.Obj} (θ : Cone (pointedSpanF P) X Y) : θ = coneS P X Y := by
  have hl : θ.leg SpanObj.left = P.toZero X := P.toZero_unique _ _
  have hr : θ.leg SpanObj.right = P.toZero X := P.toZero_unique _ _
  apply cone_ext
  intro d
  cases d with
  | left => exact hl
  | right => exact hr
  | center =>
    have e := θ.comm SpanHom.leftToCenter
    exact e.symm.trans (congrArg (fun z => P.cat.comp z (P.fromZero Y)) hl)

theorem uniqC {X Y : P.cat.Obj} (ψ : Cocone (pointedSpanG P) X Y) : ψ = coconeS P X Y := by
  have hl : ψ.leg SpanObj.left = P.fromZero Y := P.fromZero_unique _ _
  have hr : ψ.leg SpanObj.right = P.fromZero Y := P.fromZero_unique _ _
  apply cocone_ext
  intro d
  cases d with
  | left => exact hl
  | right => exact hr
  | center =>
    have e := ψ.comm SpanHom.leftToCenter
    exact e.symm.trans (congrArg (fun z => P.cat.comp (P.toZero X) z) hl)

def starS : StarEquiv (pointedSpanF P) (pointedSpanG P) where
  equiv X Y :=
    { toFun := fun _ => coneS P X Y
      invFun := fun _ => coconeS P X Y
      left_inv := fun ψ => (uniqC P ψ).symm
      right_inv := fun θ => (uniqK P θ).symm }
  natural_left _ _ := (uniqK P _).symm
  natural_right _ _ := (uniqK P _).symm
end

def starD (C : Cat) : StarEquiv (discreteDiagF C) (discreteDiagG C) where
  equiv X Y :=
    { toFun := fun ψ =>
        { leg := fun d => ψ.leg d
          comm := fun α => (C.comp_id _).trans ((C.id_comp _).symm.trans (ψ.comm α)) }
      invFun := fun θ =>
        { leg := fun d => θ.leg d
          comm := fun α => (C.id_comp _).trans ((C.comp_id _).symm.trans (θ.comm α)) }
      left_inv := fun _ => cocone_ext fun _ => rfl
      right_inv := fun _ => cone_ext fun _ => rfl }
  natural_left _ _ := cone_ext fun _ => rfl
  natural_right _ _ := cone_ext fun _ => rfl

theorem rigid : ∀ (P : PointedCat) (D : SmallCat)
        (F : DiagramFunctor D P.cat) (G : OpDiagramFunctor D P.cat),
        Nonempty (StarEquiv F G) →
        (∀ X : P.cat.Obj, Nonempty (Cone F X P.zero) ∧ ∀ θ₁ θ₂ : Cone F X P.zero, θ₁ = θ₂) ∧
        (∀ Y : P.cat.Obj, Nonempty (Cocone G P.zero Y) ∧ ∀ ψ₁ ψ₂ : Cocone G P.zero Y, ψ₁ = ψ₂) := by
  intro P D F G ⟨S⟩
  have cz : ∀ X (ψ₁ ψ₂ : Cocone G X P.zero), ψ₁ = ψ₂ := fun X ψ₁ ψ₂ =>
    cocone_ext fun d => (P.toZero_unique _ _).trans (P.toZero_unique _ _).symm
  have kz : ∀ Y (θ₁ θ₂ : Cone F P.zero Y), θ₁ = θ₂ := fun Y θ₁ θ₂ =>
    cone_ext fun d => (P.fromZero_unique _ _).trans (P.fromZero_unique _ _).symm
  refine ⟨fun X => ⟨⟨(S.equiv X P.zero).toFun
      ⟨fun d => P.toZero _, fun α => P.toZero_unique _ _⟩⟩, fun θ₁ θ₂ => ?_⟩,
    fun Y => ⟨⟨(S.equiv P.zero Y).invFun ⟨fun d => P.fromZero _, fun α => P.fromZero_unique _ _⟩⟩,
      fun ψ₁ ψ₂ => ?_⟩⟩
  · rw [← (S.equiv X P.zero).right_inv θ₁, ← (S.equiv X P.zero).right_inv θ₂,
      cz X ((S.equiv X P.zero).invFun θ₁) ((S.equiv X P.zero).invFun θ₂)]
  · rw [← (S.equiv P.zero Y).left_inv ψ₁, ← (S.equiv P.zero Y).left_inv ψ₂,
      kz Y ((S.equiv P.zero Y).toFun ψ₁) ((S.equiv P.zero Y).toFun ψ₂)]


def arrI : InitialObj arrowCat where
  init := false
  toObj _ := ⟨Or.inl rfl⟩
  unique _ α := by cases α; rfl

theorem noTF (α : arrowCat.Hom true false) : False := by
  obtain ⟨h⟩ := α
  cases h with
  | inl h => cases h
  | inr h => cases h

def Fc : DiagramFunctor arrowCat typeCat where
  obj d X := match d with
    | false => X
    | true => Unit
  mapD {d d'} α X := match d, d', α with
    | false, false, _ => fun x => x
    | false, true, _ => fun _ => ()
    | true, true, _ => fun x => x
    | true, false, α => (noTF α).elim
  mapC d {_ _} f := match d with
    | false => f
    | true => fun x => x
  mapD_id d _ := by cases d <;> rfl
  mapD_comp {a b c} α β _ := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact (noTF α).elim | exact (noTF β).elim
  mapC_id d _ := by cases d <;> rfl
  mapC_comp d {_ _ _} _ _ := by cases d <;> rfl
  interchange {d d'} α {_ _} _ := by
    cases d <;> cases d' <;> first | rfl | exact (noTF α).elim

def Gc : OpDiagramFunctor arrowCat typeCat where
  obj _ X := X
  mapD _ _ := fun x => x
  mapC _ {_ _} f := f
  mapD_id _ _ := rfl
  mapD_comp _ _ _ := rfl
  mapC_id _ _ := rfl
  mapC_comp _ {_ _ _} _ _ := rfl
  interchange := @fun _ _ _ _ _ _ => rfl

def adjF : Adjunction (Gc.eval false) (Fc.eval false) where
  homEquiv X Y := ⟨fun h => h, fun h => h, fun _ => rfl, fun _ => rfl⟩
  natural_left _ _ := rfl
  natural_right _ _ := rfl

theorem ex3c : ∃ (F : DiagramFunctor arrowCat typeCat) (G : OpDiagramFunctor arrowCat typeCat),
        Nonempty (StarEquiv F G) ∧
        ¬Nonempty (Adjunction (G.eval true) (F.eval true)) := by
  refine ⟨Fc, Gc, (part3a arrowCat arrI typeCat Fc Gc).2 ⟨adjF⟩, fun ⟨A⟩ => ?_⟩
  have b := A.homEquiv Unit Empty
  exact ((b.invFun (fun _ => ())) ()).elim

def Fa : DiagramFunctor arrowCat typeCat where
  obj d X := match d with
    | false => Bool → X
    | true => X
  mapD {d d'} α X := match d, d', α with
    | false, false, _ => fun x => x
    | false, true, _ => fun φ => φ true
    | true, true, _ => fun x => x
    | true, false, α => (noTF α).elim
  mapC d {_ _} f := match d with
    | false => fun φ b => f (φ b)
    | true => f
  mapD_id d _ := by cases d <;> rfl
  mapD_comp {a b c} α β _ := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact (noTF α).elim | exact (noTF β).elim
  mapC_id d _ := by cases d <;> rfl
  mapC_comp d {_ _ _} _ _ := by cases d <;> rfl
  interchange {d d'} α {_ _} _ := by
    cases d <;> cases d' <;> first | rfl | exact (noTF α).elim

def Ga : OpDiagramFunctor arrowCat typeCat where
  obj d X := match d with
    | false => Bool × X
    | true => X
  mapD {d d'} α X := match d, d', α with
    | false, false, _ => fun x => x
    | false, true, _ => fun x => (true, x)
    | true, true, _ => fun x => x
    | true, false, α => (noTF α).elim
  mapC d {_ _} f := match d with
    | false => fun p => (p.1, f p.2)
    | true => f
  mapD_id d _ := by cases d <;> rfl
  mapD_comp {a b c} α β _ := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact (noTF α).elim | exact (noTF β).elim
  mapC_id d _ := by cases d <;> rfl
  mapC_comp d {_ _ _} _ _ := by cases d <;> rfl
  interchange {d d'} α {_ _} _ := by
    cases d <;> cases d' <;> first | rfl | exact (noTF α).elim

def adjA : ∀ d : Bool, Adjunction (Ga.eval d) (Fa.eval d)
  | false =>
    { homEquiv := fun _ _ => ⟨fun h x b => h (b, x), fun k p => k p.2 p.1, fun _ => rfl, fun _ => rfl⟩
      natural_left := fun _ _ => rfl
      natural_right := fun _ _ => rfl }
  | true =>
    { homEquiv := fun _ _ => ⟨fun h => h, fun h => h, fun _ => rfl, fun _ => rfl⟩
      natural_left := fun _ _ => rfl
      natural_right := fun _ _ => rfl }

def AA : AdjDiagram arrowCat typeCat where
  F := Fa
  G := Ga
  adj := adjA
  mate {d d'} α X Y h := by
    cases d <;> cases d' <;> first | rfl | exact (noTF α).elim

theorem binj {α β : Type} (e : Bijection α β) {a b : α} (h : e.toFun a = e.toFun b) : a = b := by
  rw [← e.left_inv a, h, e.left_inv]

theorem ex3b : ∃ (A : AdjDiagram arrowCat typeCat),
        (∃ X : Type, ¬Nonempty (Bijection (A.F.obj false X) X) ∧
          ¬Nonempty (Bijection (A.F.obj false X) Unit)) ∧
        Nonempty (StarEquiv A.F A.G) := by
  refine ⟨AA, ⟨Bool, fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩, ⟨starOfAdjD AA⟩⟩
  · have e1 : (fun b : Bool => b) ≠ (fun b => !b) := fun h => by have := congrFun h true; cases this
    have e2 : (fun b : Bool => b) ≠ (fun _ => true) := fun h => by have := congrFun h false; cases this
    have e3 : (fun b : Bool => !b) ≠ (fun _ => true) := fun h => by have := congrFun h true; cases this
    cases h1 : e.toFun (fun b : Bool => b) <;> cases h2 : e.toFun (fun b : Bool => !b) <;>
      cases h3 : e.toFun (fun _ : Bool => true)
    all_goals first
      | exact e1 (binj e (h1.trans h2.symm))
      | exact e2 (binj e (h1.trans h3.symm))
      | exact e3 (binj e (h2.trans h3.symm))
  · have e1 : (fun b : Bool => b) ≠ (fun b => !b) := fun h => by have := congrFun h true; cases this
    exact e1 (binj e rfl)

theorem main_proof : type_of% @OMA.S_mo_514550.main :=
  ⟨part1, ⟨fun _ _ A => ⟨starOfAdjD A⟩, part2b⟩, ⟨part3a, ex3b, ex3c⟩,
    ⟨fun P => ⟨starS P⟩, fun C => ⟨starD C⟩, rigid⟩⟩

end OMA.S_mo_514550.Proof

theorem OMA.solution : type_of% @OMA.S_mo_514550.main := OMA.S_mo_514550.Proof.main_proof
