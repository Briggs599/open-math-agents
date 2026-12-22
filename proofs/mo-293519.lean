import OMAStatements.S_mo_293519

namespace OMA.S_mo_293519.D230
open OMA.S_mo_293519

theorem pillar1A (C D E : Cat) (F : Functor C D) (H : Functor C E) (hF : IsWeaklySmothering F) :
    (∀ Y : D.Obj, ∃ X : C.Obj, Nonempty (Iso D (F.obj X) Y)) ∧
    (∀ (X₁ X₂ : C.Obj) (φ : Iso D (F.obj X₁) (F.obj X₂)),
      ∃ α : Iso C X₁ X₂, F.map α.hom = φ.hom ∧ Nonempty (Iso E (H.obj X₁) (H.obj X₂))) := by
  obtain ⟨hc, hfull, hes⟩ := hF
  refine ⟨hes, fun X₁ X₂ φ => ?_⟩
  obtain ⟨f, hf⟩ := hfull φ.hom
  obtain ⟨g, hg1, hg2⟩ := hc f ⟨φ.inv, by rw [hf]; exact φ.hom_inv, by rw [hf]; exact φ.inv_hom⟩
  refine ⟨⟨f, g, hg1, hg2⟩, hf, ⟨⟨H.map f, H.map g, ?_, ?_⟩⟩⟩
  · rw [← H.map_comp, hg1, H.map_id]
  · rw [← H.map_comp, hg2, H.map_id]

def unitCat : Cat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

def bzToUnit : Functor BZ2 unitCat where
  obj := fun _ => ()
  map := fun _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem bz_inv (a : Bool) : BZ2.comp (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit) a a = BZ2.id PUnit.unit := by cases a <;> rfl

theorem pillar1B : ∃ (C D : Cat) (F : Functor C D),
      IsSmothering F ∧ ¬ IsFaithful F ∧
      ∃ (X : C.Obj) (α₁ α₂ : Iso C X X),
        α₁.hom ≠ α₂.hom ∧ F.map α₁.hom = D.id (F.obj X) ∧ F.map α₂.hom = D.id (F.obj X) := by
  refine ⟨BZ2, unitCat, bzToUnit, ⟨?_, ?_, ?_⟩, ?_, PUnit.unit, ⟨false, false, rfl, rfl⟩, ⟨true, true, rfl, rfl⟩,
    fun h => Bool.noConfusion (h : false = true), rfl, rfl⟩
  · intro X Y f _
    cases X; cases Y
    exact ⟨f, bz_inv f, bz_inv f⟩
  · intro X Y g; exact ⟨false, rfl⟩
  · intro Y; exact ⟨PUnit.unit, rfl⟩
  · intro h
    have := h (X := PUnit.unit) (Y := PUnit.unit) false true rfl
    exact Bool.noConfusion (this : false = true)

/-! Pillar 3B -/

def emptyCat : Cat where
  Obj := Empty
  Hom := fun _ _ => Empty
  id := fun x => x.elim
  comp := fun f _ => f.elim
  id_comp := fun f => f.elim
  comp_id := fun f => f.elim
  comp_assoc := fun f _ _ => f.elim

def discBool : Cat where
  Obj := Bool
  Hom := fun x y => PLift (x = y)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

def constPre : Prederivator where
  cat := fun _ => discBool
  pull := fun _ => Functor.idCat discBool
  pull_id := fun _ => rfl
  pull_comp := fun _ _ => rfl

def constF (b : Bool) : Functor discBool discBool where
  obj := fun _ => b
  map := fun _ => ⟨rfl⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

open Classical in
noncomputable def Gc (J : Cat) : Functor discBool discBool :=
  if Nonempty J.Obj then constF true else constF false

def emptyToUnit : Functor emptyCat unitCat where
  obj := fun x => x.elim
  map := fun f => f.elim
  map_id := fun x => x.elim
  map_comp := fun f _ => f.elim

theorem pillar3B : ∃ (D E : Prederivator) (Gcomp : ∀ J : Cat, Functor (D.cat J) (E.cat J)),
      ¬ ∃ G : PrederivatorMor D E, ∀ J : Cat, G.comp J = Gcomp J := by
  refine ⟨constPre, constPre, Gc, ?_⟩
  rintro ⟨G, hG⟩
  have h1 : Gc emptyCat = constF false := by
    unfold Gc; rw [if_neg]; rintro ⟨x⟩; exact x.elim
  have h2 : Gc unitCat = constF true := by
    unfold Gc; rw [if_pos ⟨()⟩]
  have m := (G.comm emptyToUnit).hom.app false
  have e1 : (G.comp emptyCat).obj false = false := by rw [hG, h1]; rfl
  have e2 : (G.comp unitCat).obj false = true := by rw [hG, h2]; rfl
  have := m.down
  change (G.comp emptyCat).obj false = (G.comp unitCat).obj false at this
  rw [e1, e2] at this
  exact Bool.noConfusion this

end OMA.S_mo_293519.D230

namespace OMA.S_mo_293519.D230
open OMA.S_mo_293519

/-! Pillar 2C: a (2,1)-category with nontrivial associator `ω(a,b,c) = abc` on `Z/2`. -/

def om (f g h : Bool) : Bool := f && g && h

abbrev K3 : Cat21 where
  Obj := Unit
  Hom1 := fun _ _ => Bool
  id1 := fun _ => false
  comp1 := fun f g => xor f g
  Hom2 := fun f g => {x : Bool // f = g}
  id2 := fun _ => ⟨false, rfl⟩
  vcomp2 := fun α β => ⟨xor α.1 β.1, α.2.trans β.2⟩
  inv2 := fun α => ⟨α.1, α.2.symm⟩
  id2_vcomp2 := fun α => Subtype.ext (by cases α.1 <;> rfl)
  vcomp2_id2 := fun α => Subtype.ext (by cases α.1 <;> rfl)
  vcomp2_assoc := fun α β γ => Subtype.ext (by cases α.1 <;> cases β.1 <;> cases γ.1 <;> rfl)
  vcomp2_inv2 := fun α => Subtype.ext (by cases α.1 <;> rfl)
  inv2_vcomp2 := fun α => Subtype.ext (by cases α.1 <;> rfl)
  lwhisker := fun f _ _ α => ⟨α.1, congrArg (xor f) α.2⟩
  rwhisker := fun α g => ⟨α.1, congrArg (fun z => xor z g) α.2⟩
  lwhisker_id2 := fun _ _ => rfl
  rwhisker_id2 := fun _ _ => rfl
  lwhisker_vcomp2 := by intros; rfl
  rwhisker_vcomp2 := by intros; rfl
  interchange := fun α β => Subtype.ext (by cases α.1 <;> cases β.1 <;> rfl)
  lunit := fun f => ⟨false, by cases f <;> rfl⟩
  runit := fun f => ⟨false, by cases f <;> rfl⟩
  assoc := fun f g h => ⟨om f g h, by cases f <;> cases g <;> cases h <;> rfl⟩
  lunit_nat := fun α => Subtype.ext (by cases α.1 <;> rfl)
  runit_nat := fun α => Subtype.ext (by cases α.1 <;> rfl)
  assoc_nat_l := fun {_ _ _ _ f₁ f₂} α g h => by
    rcases α with ⟨a, he⟩
    cases he
    exact Subtype.ext (by cases a <;> cases f₁ <;> cases g <;> cases h <;> rfl)
  assoc_nat_m := fun {_ _ _ _} f {g₁ g₂} α h => by
    rcases α with ⟨a, he⟩
    cases he
    exact Subtype.ext (by cases a <;> cases f <;> cases g₁ <;> cases h <;> rfl)
  assoc_nat_r := fun {_ _ _ _} f g {h₁ h₂} α => by
    rcases α with ⟨a, he⟩
    cases he
    exact Subtype.ext (by cases a <;> cases f <;> cases g <;> cases h₁ <;> rfl)
  triangle := fun f g => Subtype.ext (by cases f <;> cases g <;> rfl)
  lunit_id1 := fun _ => rfl
  lunit_comp := fun f g => Subtype.ext (by cases f <;> cases g <;> rfl)
  runit_comp := fun f g => Subtype.ext (by cases f <;> cases g <;> rfl)
  pentagon := fun f g h k => Subtype.ext (by cases f <;> cases g <;> cases h <;> cases k <;> rfl)

theorem k3_cast_val {f g₁ g₂ : K3.Hom1 () ()} (hg : g₁ = g₂) (α : K3.Hom2 f g₁) :
    (hom2TargetCast hg α).1 = α.1 := by subst hg; rfl

def k3inv : (HoCat K3).Hom () () → Bool :=
  Quot.lift (fun f => f) (fun _ _ ⟨α⟩ => α.2)

def Ybz : Functor BZ2 (HoCat K3) where
  obj := fun _ => ()
  map := fun b => Quot.mk _ b
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem bl1 : ∀ m q : Bool, xor m q = xor q true → m = true := by decide
theorem bl2 : ∀ u a b c : Bool, xor u a = false → xor u b = false → xor c a = xor true (xor c b) → False := by decide

theorem pillar2C : ∃ K : Cat21, ¬ IsEssSurj (diaFunctor K BZ2) := by
  refine ⟨K3, fun h => ?_⟩
  obtain ⟨X, ⟨φ⟩⟩ := h Ybz
  change PsFunctor BZ2 K3 at X
  have hnat := φ.hom.naturality (X := PUnit.unit) (Y := PUnit.unit) true
  have hv := congrArg k3inv hnat
  have e1 : k3inv ((HoCat K3).comp ((underlyingDiagObj X).map (X := PUnit.unit) (Y := PUnit.unit) true)
      (φ.hom.app PUnit.unit)) = xor (X.map (a := PUnit.unit) (b := PUnit.unit) true) (k3inv (φ.hom.app PUnit.unit)) := by
    generalize φ.hom.app PUnit.unit = q
    induction q using Quot.ind; rfl
  have e2 : k3inv ((HoCat K3).comp (φ.hom.app PUnit.unit) (Ybz.map (X := PUnit.unit) (Y := PUnit.unit) true)) =
      xor (k3inv (φ.hom.app PUnit.unit)) true := by
    generalize φ.hom.app PUnit.unit = q
    induction q using Quot.ind; rfl
  have hm : X.map (a := PUnit.unit) (b := PUnit.unit) true = true := by
    have := hv
    change k3inv ((HoCat K3).comp ((underlyingDiagObj X).map true) (φ.hom.app PUnit.unit)) =
      k3inv ((HoCat K3).comp (φ.hom.app PUnit.unit) (Ybz.map true)) at this
    rw [e1, e2] at this
    exact bl1 _ _ this
  have hlu := congrArg Subtype.val (X.left_unit (a := PUnit.unit) (b := PUnit.unit) true)
  have hru := congrArg Subtype.val (X.right_unit (a := PUnit.unit) (b := PUnit.unit) true)
  have has := congrArg Subtype.val (X.assoc (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit) (d := PUnit.unit) true true true)
  rw [k3_cast_val] at hlu hru has
  change xor (X.unitIso PUnit.unit).1 (X.compIso (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit) false true).1 = false at hlu
  change xor (X.unitIso PUnit.unit).1 (X.compIso (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit) true false).1 = false at hru
  change xor (X.compIso (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit) true true).1
      (X.compIso (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit) false true).1 =
    xor (om (X.map true) (X.map true) (X.map true))
      (xor (X.compIso (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit) true true).1
        (X.compIso (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit) true false).1) at has
  have hom : om (X.map (a := PUnit.unit) (b := PUnit.unit) true) (X.map (a := PUnit.unit) (b := PUnit.unit) true)
      (X.map (a := PUnit.unit) (b := PUnit.unit) true) = true := by rw [hm]; rfl
  rw [hom] at has
  exact bl2 _ _ _ _ hlu hru has

end OMA.S_mo_293519.D230

namespace OMA.S_mo_293519.D230
open OMA.S_mo_293519

section TwoCell
variable {K : Cat21}


theorem tl {X Y : K.Obj} {f g h k : K.Hom1 X Y} {A : K.Hom2 f g} {B : K.Hom2 g h} {C : K.Hom2 f h}
    (e : (Cat21.vcomp2 _ (A) (B)) = C) (t : K.Hom2 h k) : (Cat21.vcomp2 _ (A) (((Cat21.vcomp2 _ (B) (t))))) = (Cat21.vcomp2 _ (C) (t)) := by
  rw [← K.vcomp2_assoc, e]

theorem tl3 {X Y : K.Obj} {f g h i k : K.Hom1 X Y} {A : K.Hom2 f g} {B : K.Hom2 g h} {C : K.Hom2 h i}
    {D : K.Hom2 f i} (e : (Cat21.vcomp2 _ (A) (((Cat21.vcomp2 _ (B) (C))))) = D) (t : K.Hom2 i k) : (Cat21.vcomp2 _ (A) (((Cat21.vcomp2 _ (B) (((Cat21.vcomp2 _ (C) (t)))))))) = (Cat21.vcomp2 _ (D) (t)) := by
  rw [← e, K.vcomp2_assoc, K.vcomp2_assoc]

theorem inv_unique {X Y : K.Obj} {f g : K.Hom1 X Y} {α : K.Hom2 f g} {β : K.Hom2 g f}
    (e : (Cat21.vcomp2 _ (α) (β)) = K.id2 f) : β = K.inv2 α := by
  rw [← K.id2_vcomp2 β, ← K.inv2_vcomp2 α, K.vcomp2_assoc, e, K.vcomp2_id2]

theorem inv_inv {X Y : K.Obj} {f g : K.Hom1 X Y} (α : K.Hom2 f g) : K.inv2 (K.inv2 α) = α :=
  (inv_unique (K.inv2_vcomp2 α)).symm

theorem inv_comp {X Y : K.Obj} {f g h : K.Hom1 X Y} (α : K.Hom2 f g) (β : K.Hom2 g h) :
    K.inv2 ((Cat21.vcomp2 _ (α) (β))) = (Cat21.vcomp2 _ (K.inv2 β) (K.inv2 α)) := by
  symm; apply inv_unique
  rw [K.vcomp2_assoc, tl (K.vcomp2_inv2 β), K.id2_vcomp2, K.vcomp2_inv2]

theorem inv_rw {X Y Z : K.Obj} {f₁ f₂ : K.Hom1 X Y} (α : K.Hom2 f₁ f₂) (g : K.Hom1 Y Z) :
    ((Cat21.rwhisker _ (K.inv2 α) (g))) = K.inv2 ((Cat21.rwhisker _ (α) (g))) := by
  apply inv_unique; rw [← K.rwhisker_vcomp2, K.vcomp2_inv2, K.rwhisker_id2]

theorem inv_lw {X Y Z : K.Obj} (f : K.Hom1 X Y) {g₁ g₂ : K.Hom1 Y Z} (α : K.Hom2 g₁ g₂) :
    ((Cat21.lwhisker _ (f) (K.inv2 α))) = K.inv2 ((Cat21.lwhisker _ (f) (α))) := by
  apply inv_unique; rw [← K.lwhisker_vcomp2, K.vcomp2_inv2, K.lwhisker_id2]

theorem sq_inv {X Y : K.Obj} {f g h k : K.Hom1 X Y} {P : K.Hom2 f g} {Q : K.Hom2 g k} {R : K.Hom2 f h}
    {S : K.Hom2 h k} (e : (Cat21.vcomp2 _ (P) (Q)) = (Cat21.vcomp2 _ (R) (S))) : (Cat21.vcomp2 _ (K.inv2 Q) (((Cat21.vcomp2 _ (K.inv2 P) (R))))) = K.inv2 S := by
  rw [← K.vcomp2_assoc, ← inv_comp, e, inv_comp, K.vcomp2_assoc, K.inv2_vcomp2, K.vcomp2_id2]

theorem cancel_l {X Y : K.Obj} {f g h : K.Hom1 X Y} (α : K.Hom2 f g) {β γ : K.Hom2 g h}
    (e : (Cat21.vcomp2 _ (α) (β)) = (Cat21.vcomp2 _ (α) (γ))) : β = γ := by
  rw [← K.id2_vcomp2 β, ← K.id2_vcomp2 γ, ← K.inv2_vcomp2 α, K.vcomp2_assoc, K.vcomp2_assoc, e]

theorem solve_l {X Y : K.Obj} {f g h : K.Hom1 X Y} {α : K.Hom2 f g} {β : K.Hom2 g h} {γ : K.Hom2 f h}
    (e : (Cat21.vcomp2 _ (α) (β)) = γ) : β = (Cat21.vcomp2 _ (K.inv2 α) (γ)) := by
  rw [← e, ← K.vcomp2_assoc, K.inv2_vcomp2, K.id2_vcomp2]

/-- Abstract left-unit coherence: the forced identity component is compatible with `(id, u)`. -/
theorem ALeft {A B C D : K.Obj} (x : K.Hom1 A C) (y : K.Hom1 B D) (fu : K.Hom1 A B) (gu : K.Hom1 C D)
    (fi : K.Hom1 A A) (gi : K.Hom1 C C) (φ : K.Hom2 (K.id1 A) fi) (γ : K.Hom2 (K.id1 C) gi)
    (cF : K.Hom2 (K.comp1 fi fu) fu) (hcF : (Cat21.vcomp2 _ (((Cat21.rwhisker _ (φ) (fu)))) (cF)) = K.lunit fu)
    (cG : K.Hom2 (K.comp1 gi gu) gu) (hcG : (Cat21.vcomp2 _ (((Cat21.rwhisker _ (γ) (gu)))) (cG)) = K.lunit gu)
    (n : K.Hom2 (K.comp1 fu y) (K.comp1 x gu)) :
    (Cat21.vcomp2 _ (((Cat21.rwhisker _ (cF) (y)))) (n)) =
      (Cat21.vcomp2 _ (K.assoc fi fu y) (((Cat21.vcomp2 _ (((Cat21.lwhisker _ (fi) (n)))) (((Cat21.vcomp2 _ (K.inv2 (K.assoc fi x gu)) (((Cat21.vcomp2 _ (((Cat21.rwhisker _ (((Cat21.vcomp2 _ (K.inv2 ((Cat21.rwhisker _ (φ) (x)))) (((Cat21.vcomp2 _ (K.lunit x) (((Cat21.vcomp2 _ (K.inv2 (K.runit x)) (((Cat21.lwhisker _ (x) (γ))))))))))))) (gu)))) (((Cat21.vcomp2 _ (K.assoc x gi gu) (((Cat21.lwhisker _ (x) (cG))))))))))))))))) := by
  rw [solve_l hcF, solve_l hcG]
  
  simp only [K.lwhisker_vcomp2, K.rwhisker_vcomp2, K.vcomp2_assoc]
  
  rw [tl (K.assoc_nat_m x γ gu)]; simp only [K.vcomp2_assoc]
  rw [inv_lw, tl (K.vcomp2_inv2 _), K.id2_vcomp2]
  
  rw [K.triangle, inv_rw (K.runit x) gu, K.inv2_vcomp2, K.vcomp2_id2]
  
  rw [← K.lunit_comp x gu]
  
  have R5' := sq_inv (K.assoc_nat_l φ x gu)
  rw [← inv_rw] at R5'
  rw [tl3 R5']; try simp only [K.vcomp2_assoc]
  
  have R6 : (Cat21.vcomp2 _ (((Cat21.lwhisker _ (fi) (n)))) (K.inv2 ((Cat21.rwhisker _ (φ) (K.comp1 x gu))))) = (Cat21.vcomp2 _ (K.inv2 ((Cat21.rwhisker _ (φ) (K.comp1 fu y)))) (((Cat21.lwhisker _ (K.id1 A) (n))))) := by
    apply cancel_l ((Cat21.rwhisker _ (φ) (K.comp1 fu y)))
    rw [← K.vcomp2_assoc, K.interchange, ← K.vcomp2_assoc, K.vcomp2_inv2, K.id2_vcomp2,
      K.vcomp2_assoc, K.vcomp2_inv2, K.vcomp2_id2]
  rw [tl R6]; try simp only [K.vcomp2_assoc]
  
  have R7 : (Cat21.vcomp2 _ (K.assoc fi fu y) (K.inv2 ((Cat21.rwhisker _ (φ) (K.comp1 fu y))))) = (Cat21.vcomp2 _ (K.inv2 ((Cat21.rwhisker _ (((Cat21.rwhisker _ (φ) (fu)))) (y)))) (K.assoc (K.id1 A) fu y)) := by
    apply cancel_l ((Cat21.rwhisker _ (((Cat21.rwhisker _ (φ) (fu)))) (y)))
    rw [← K.vcomp2_assoc, K.assoc_nat_l, K.vcomp2_assoc, K.vcomp2_inv2, K.vcomp2_id2,
      ← K.vcomp2_assoc, K.vcomp2_inv2, K.id2_vcomp2]
  rw [tl R7]; try simp only [K.vcomp2_assoc]
  
  rw [K.lunit_nat, ← K.vcomp2_assoc (K.assoc (K.id1 A) fu y), K.lunit_comp, inv_rw]

theorem sq_inv2 {X Y : K.Obj} {f g h k : K.Hom1 X Y} {P : K.Hom2 f g} {Q : K.Hom2 g k} {R : K.Hom2 f h}
    {S : K.Hom2 h k} (e : (Cat21.vcomp2 _ (P) (Q)) = (Cat21.vcomp2 _ (R) (S))) : (Cat21.vcomp2 _ (Q) (K.inv2 S)) = (Cat21.vcomp2 _ (K.inv2 P) (R)) := by
  apply cancel_l P
  rw [← K.vcomp2_assoc, e, K.vcomp2_assoc, K.vcomp2_inv2, K.vcomp2_id2, ← K.vcomp2_assoc, K.vcomp2_inv2,
    K.id2_vcomp2]

theorem sq_inv3 {X Y : K.Obj} {f g h k : K.Hom1 X Y} {P : K.Hom2 f g} {Q : K.Hom2 g k} {R : K.Hom2 f h}
    {S : K.Hom2 h k} (e : (Cat21.vcomp2 _ (P) (Q)) = (Cat21.vcomp2 _ (R) (S))) : (Cat21.vcomp2 _ (S) (K.inv2 Q)) = (Cat21.vcomp2 _ (K.inv2 R) (P)) := by
  apply cancel_l R
  rw [← K.vcomp2_assoc, ← e, K.vcomp2_assoc, K.vcomp2_inv2, K.vcomp2_id2, ← K.vcomp2_assoc, K.vcomp2_inv2,
    K.id2_vcomp2]

/-- Abstract right-unit coherence: the forced identity component is compatible with `(u, id)`. -/
theorem ARight {A B C D : K.Obj} (x : K.Hom1 A C) (y : K.Hom1 B D) (fu : K.Hom1 A B) (gu : K.Hom1 C D)
    (fi : K.Hom1 B B) (gi : K.Hom1 D D) (φ : K.Hom2 (K.id1 B) fi) (γ : K.Hom2 (K.id1 D) gi)
    (cF : K.Hom2 (K.comp1 fu fi) fu) (hcF : (Cat21.vcomp2 _ (((Cat21.lwhisker _ (fu) (φ)))) (cF)) = K.runit fu)
    (cG : K.Hom2 (K.comp1 gu gi) gu) (hcG : (Cat21.vcomp2 _ (((Cat21.lwhisker _ (gu) (γ)))) (cG)) = K.runit gu)
    (n : K.Hom2 (K.comp1 fu y) (K.comp1 x gu)) :
    (Cat21.vcomp2 _ (((Cat21.rwhisker _ (cF) (y)))) (n)) =
      (Cat21.vcomp2 _ (K.assoc fu fi y) (((Cat21.vcomp2 _ (((Cat21.lwhisker _ (fu) (((Cat21.vcomp2 _ (K.inv2 ((Cat21.rwhisker _ (φ) (y)))) (((Cat21.vcomp2 _ (K.lunit y) (((Cat21.vcomp2 _ (K.inv2 (K.runit y)) (((Cat21.lwhisker _ (y) (γ)))))))))))))))) (((Cat21.vcomp2 _ (K.inv2 (K.assoc fu y gi)) (((Cat21.vcomp2 _ (((Cat21.rwhisker _ (n) (gi)))) (((Cat21.vcomp2 _ (K.assoc x gu gi) (((Cat21.lwhisker _ (x) (cG))))))))))))))))) := by
  rw [solve_l hcF, solve_l hcG]
  simp only [K.lwhisker_vcomp2, K.rwhisker_vcomp2, K.vcomp2_assoc]
  rw [tl (sq_inv3 (K.assoc_nat_r fu y γ))]; try simp only [K.vcomp2_assoc]
  rw [tl (K.interchange n γ).symm]; try simp only [K.vcomp2_assoc]
  rw [tl (K.assoc_nat_r x gu γ), inv_lw x (K.lwhisker gu γ)]; try simp only [K.vcomp2_assoc]
  rw [tl (K.vcomp2_inv2 _), K.id2_vcomp2, K.runit_comp, K.runit_nat]
  have hr : (Cat21.vcomp2 _ (K.inv2 (K.assoc fu y (K.id1 D))) (K.runit (K.comp1 fu y))) = ((Cat21.lwhisker _ (fu) (K.runit y))) := by
    rw [← K.runit_comp, ← K.vcomp2_assoc, K.inv2_vcomp2, K.id2_vcomp2]
  rw [tl hr, inv_lw fu (K.runit y), tl (K.inv2_vcomp2 _), K.id2_vcomp2]
  rw [inv_lw fu (K.rwhisker φ y), tl (sq_inv2 (K.assoc_nat_m fu φ y))]; try simp only [K.vcomp2_assoc]
  rw [tl (K.triangle fu y), inv_rw]

end TwoCell

end OMA.S_mo_293519.D230

namespace OMA.S_mo_293519.D230
open OMA.S_mo_293519

section C4
variable {K : Cat21}


theorem hexact {X Y : K.Obj} {f g : K.Hom1 X Y}
    (h : (Quot.mk (Hom2Rel K X Y) f) = Quot.mk _ g) : Nonempty (K.Hom2 f g) := by
  have := congrArg (Quot.lift (fun z => Nonempty (K.Hom2 f z)) (fun a b (hab : Hom2Rel K X Y a b) => by
    obtain ⟨β⟩ := hab
    exact propext ⟨fun ⟨α⟩ => ⟨K.vcomp2 α β⟩, fun ⟨α⟩ => ⟨K.vcomp2 α (K.inv2 β)⟩⟩)) h
  exact this.mp ⟨K.id2 f⟩

theorem T1 {X Y : K.Obj} (f : K.Hom1 X Y) :
    (Cat21.vcomp2 _ (((Cat21.rwhisker _ (K.lunit (K.id1 X)) (f)))) (K.lunit f)) = (Cat21.vcomp2 _ (K.assoc (K.id1 X) (K.id1 X) f) (((Cat21.vcomp2 _ (((Cat21.lwhisker _ (K.id1 X) (K.lunit f)))) (K.lunit f))))) := by
  rw [K.lunit_nat, ← K.vcomp2_assoc, K.lunit_comp]

theorem T2 {X Y : K.Obj} (f : K.Hom1 X Y) :
    (Cat21.vcomp2 _ (((Cat21.rwhisker _ (K.lunit f) (K.id1 Y)))) (K.runit f)) = (Cat21.vcomp2 _ (K.assoc (K.id1 X) f (K.id1 Y)) (((Cat21.vcomp2 _ (((Cat21.lwhisker _ (K.id1 X) (K.runit f)))) (K.lunit f))))) := by
  rw [K.runit_nat, ← K.vcomp2_assoc, K.runit_comp]

theorem T3 {X Y : K.Obj} (f : K.Hom1 X Y) :
    (Cat21.vcomp2 _ (((Cat21.rwhisker _ (K.runit f) (K.id1 Y)))) (K.runit f)) = (Cat21.vcomp2 _ (K.assoc f (K.id1 Y) (K.id1 Y)) (((Cat21.vcomp2 _ (((Cat21.lwhisker _ (f) (K.lunit (K.id1 Y))))) (K.runit f))))) := by
  rw [← K.vcomp2_assoc, K.triangle]

/-- Modification coherence at identities is automatic for forced identity components. -/
theorem AMod {A C : K.Obj} (x x' : K.Hom1 A C) (fi : K.Hom1 A A) (gi : K.Hom1 C C)
    (φ : K.Hom2 (K.id1 A) fi) (γ : K.Hom2 (K.id1 C) gi) (m : K.Hom2 x x') :
    (Cat21.vcomp2 _ (((Cat21.vcomp2 _ (K.inv2 ((Cat21.rwhisker _ (φ) (x)))) (((Cat21.vcomp2 _ (K.lunit x) (((Cat21.vcomp2 _ (K.inv2 (K.runit x)) (((Cat21.lwhisker _ (x) (γ))))))))))))) (((Cat21.rwhisker _ (m) (gi))))) =
      (Cat21.vcomp2 _ (((Cat21.lwhisker _ (fi) (m)))) (((Cat21.vcomp2 _ (K.inv2 ((Cat21.rwhisker _ (φ) (x')))) (((Cat21.vcomp2 _ (K.lunit x') (((Cat21.vcomp2 _ (K.inv2 (K.runit x')) (((Cat21.lwhisker _ (x') (γ)))))))))))))) := by
  simp only [K.vcomp2_assoc]
  rw [← K.interchange m γ]
  rw [tl (sq_inv3 (K.runit_nat m)).symm]; simp only [K.vcomp2_assoc]
  rw [tl (K.lunit_nat m).symm]; simp only [K.vcomp2_assoc]
  rw [tl (sq_inv2 (K.interchange φ m)).symm]; simp only [K.vcomp2_assoc]

end C4

end OMA.S_mo_293519.D230

namespace OMA.S_mo_293519.D230
open OMA.S_mo_293519

section C5
variable {K : Cat21}

theorem functor_ext {C D : Cat} {F G : Functor C D} (ho : ∀ X, F.obj X = G.obj X)
    (hm : ∀ {X Y} (u : C.Hom X Y), HEq (F.map u) (G.map u)) : F = G := by
  cases F with
  | mk fo fm fi fc =>
    cases G with
    | mk go gm gi gc =>
      have e : fo = go := funext ho
      subst e
      have e2 : @fm = @gm := by
        funext X Y u; exact eq_of_heq (hm u)
      subst e2; rfl

/-! ### Strict surjectivity for `ParPair` -/

noncomputable def rep {X Y : K.Obj} (q : (HoCat K).Hom X Y) : K.Hom1 X Y := Classical.choose (Quot.exists_rep q)
theorem rep_spec {X Y : K.Obj} (q : (HoCat K).Hom X Y) : Quot.mk _ (rep q) = q := Classical.choose_spec (Quot.exists_rep q)

noncomputable def ppMap (Y : Functor ParPair (HoCat K)) : ∀ {a b : Bool}, ParHom a b → K.Hom1 (Y.obj a) (Y.obj b)
  | _, _, ParHom.id0 => K.id1 _
  | _, _, ParHom.id1 => K.id1 _
  | _, _, ParHom.d0 => rep (Y.map ParHom.d0)
  | _, _, ParHom.d1 => rep (Y.map ParHom.d1)

noncomputable def ppComp (Y : Functor ParPair (HoCat K)) : ∀ {a b c : Bool} (u : ParHom a b) (v : ParHom b c),
    K.Hom2 (K.comp1 (ppMap Y u) (ppMap Y v)) (ppMap Y (ParPair.comp u v))
  | _, _, _, ParHom.id0, ParHom.id0 => K.lunit _
  | _, _, _, ParHom.id0, ParHom.d0 => K.lunit _
  | _, _, _, ParHom.id0, ParHom.d1 => K.lunit _
  | _, _, _, ParHom.id1, ParHom.id1 => K.lunit _
  | _, _, _, ParHom.d0, ParHom.id1 => K.runit _
  | _, _, _, ParHom.d1, ParHom.id1 => K.runit _

noncomputable def ppLift (Y : Functor ParPair (HoCat K)) : PsFunctor ParPair K where
  obj := Y.obj
  map := ppMap Y
  unitIso := fun a => by cases a <;> exact K.id2 _
  compIso := ppComp Y
  left_unit := fun u => by
    cases u <;> (show K.vcomp2 (K.rwhisker (K.id2 _) _) _ = _; erw [K.rwhisker_id2, K.id2_vcomp2]; rfl)
  right_unit := fun u => by
    cases u
    · show K.vcomp2 (K.lwhisker _ (K.id2 _)) _ = _; erw [K.lwhisker_id2, K.id2_vcomp2]; exact K.lunit_id1 _
    · show K.vcomp2 (K.lwhisker _ (K.id2 _)) _ = _; erw [K.lwhisker_id2, K.id2_vcomp2]; exact K.lunit_id1 _
    · show K.vcomp2 (K.lwhisker _ (K.id2 _)) _ = _; erw [K.lwhisker_id2, K.id2_vcomp2]; rfl
    · show K.vcomp2 (K.lwhisker _ (K.id2 _)) _ = _; erw [K.lwhisker_id2, K.id2_vcomp2]; rfl
  assoc := fun u v w => by
    cases u <;> cases v <;> cases w
    · exact T1 _
    · exact T1 _
    · exact T1 _
    · exact T2 _
    · exact T2 _
    · exact T1 _
    · exact T3 _
    · exact T3 _

theorem pp_surj (Y : Functor ParPair (HoCat K)) : (diaFunctor K ParPair).obj (ppLift Y) = Y := by
  refine functor_ext (F := (diaFunctor K ParPair).obj (ppLift Y)) (G := Y) (fun _ => rfl) ?_
  intro X Z u
  apply heq_of_eq
  cases u
  · exact (Y.map_id false).symm
  · exact (Y.map_id true).symm
  · exact rep_spec _
  · exact rep_spec _

end C5

end OMA.S_mo_293519.D230

namespace OMA.S_mo_293519.D230
open OMA.S_mo_293519

section C6
variable {K : Cat21}

theorem nattrans_ext {C D : Cat} {F G : Functor C D} {α β : NatTrans F G} (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α with
  | mk a na =>
    cases β with
    | mk b nb =>
      have e : a = b := funext h
      subst e; rfl

def forcedNat {I : Cat} (F G : PsFunctor I K) (x : ∀ a, K.Hom1 (F.obj a) (G.obj a)) (a : I.Obj) :
    K.Hom2 (K.comp1 (F.map (I.id a)) (x a)) (K.comp1 (x a) (G.map (I.id a))) :=
  K.vcomp2 (K.inv2 (K.rwhisker (F.unitIso a) (x a)))
    (K.vcomp2 (K.lunit (x a)) (K.vcomp2 (K.inv2 (K.runit (x a))) (K.lwhisker (x a) (G.unitIso a))))

theorem forced_nat_id {I : Cat} (F G : PsFunctor I K) (x : ∀ a, K.Hom1 (F.obj a) (G.obj a)) (a : I.Obj) :
    K.vcomp2 (K.rwhisker (F.unitIso a) (x a)) (forcedNat F G x a) =
      K.vcomp2 (K.lunit (x a)) (K.vcomp2 (K.inv2 (K.runit (x a))) (K.lwhisker (x a) (G.unitIso a))) :=
  (tl (K.vcomp2_inv2 _) _).trans (K.id2_vcomp2 _)

def ppNat (F G : PsFunctor ParPair K) (x : ∀ a, K.Hom1 (F.obj a) (G.obj a))
    (n0 : K.Hom2 (K.comp1 (F.map ParHom.d0) (x true)) (K.comp1 (x false) (G.map ParHom.d0)))
    (n1 : K.Hom2 (K.comp1 (F.map ParHom.d1) (x true)) (K.comp1 (x false) (G.map ParHom.d1))) :
    ∀ {a b : Bool} (u : ParHom a b), K.Hom2 (K.comp1 (F.map u) (x b)) (K.comp1 (x a) (G.map u))
  | _, _, ParHom.id0 => forcedNat F G x false
  | _, _, ParHom.id1 => forcedNat F G x true
  | _, _, ParHom.d0 => n0
  | _, _, ParHom.d1 => n1

def mkNT (F G : PsFunctor ParPair K) (x : ∀ a, K.Hom1 (F.obj a) (G.obj a))
    (n0 : K.Hom2 (K.comp1 (F.map ParHom.d0) (x true)) (K.comp1 (x false) (G.map ParHom.d0)))
    (n1 : K.Hom2 (K.comp1 (F.map ParHom.d1) (x true)) (K.comp1 (x false) (G.map ParHom.d1))) :
    PsNatTrans F G where
  app := x
  nat := ppNat F G x n0 n1
  nat_id := fun a => by cases a <;> exact forced_nat_id F G x _
  nat_comp := fun u v => by
    cases u <;> cases v
    · exact ALeft _ _ _ _ _ _ _ _ _ (F.left_unit _) _ (G.left_unit _) _
    · exact ALeft _ _ _ _ _ _ _ _ _ (F.left_unit _) _ (G.left_unit _) _
    · exact ALeft _ _ _ _ _ _ _ _ _ (F.left_unit _) _ (G.left_unit _) _
    · exact ALeft _ _ _ _ _ _ _ _ _ (F.left_unit _) _ (G.left_unit _) _
    · exact ARight _ _ _ _ _ _ _ _ _ (F.right_unit _) _ (G.right_unit _) _
    · exact ARight _ _ _ _ _ _ _ _ _ (F.right_unit _) _ (G.right_unit _) _

theorem pp_full (F G : PsFunctor ParPair K) (ν : NatTrans (underlyingDiagObj F) (underlyingDiagObj G)) :
    ∃ α : PsNatTrans F G, underlyingDiagMap α = ν := by
  let x : ∀ a, K.Hom1 (F.obj a) (G.obj a) := fun a => rep (ν.app a)
  have hx : ∀ a, (Quot.mk _ (x a) : (HoCat K).Hom (F.obj a) (G.obj a)) = ν.app a := fun a => rep_spec _
  have nn : ∀ u : ParHom false true, Nonempty (K.Hom2 (K.comp1 (F.map u) (x true)) (K.comp1 (x false) (G.map u))) := by
    intro u
    apply hexact
    have h := ν.naturality u
    rw [← hx true, ← hx false] at h
    exact h
  refine ⟨mkNT F G x (Classical.choice (nn ParHom.d0)) (Classical.choice (nn ParHom.d1)), ?_⟩
  exact nattrans_ext fun a => hx a

end C6

end OMA.S_mo_293519.D230

namespace OMA.S_mo_293519.D230
open OMA.S_mo_293519

section C7
variable {K : Cat21}


theorem canc1 {X Y : K.Obj} {f g h : K.Hom1 X Y} (α : K.Hom2 f g) (t : K.Hom2 f h) : (Cat21.vcomp2 _ (α) (((Cat21.vcomp2 _ (K.inv2 α) (t))))) = t := by
  rw [tl (K.vcomp2_inv2 α), K.id2_vcomp2]
theorem canc2 {X Y : K.Obj} {f g h : K.Hom1 X Y} (α : K.Hom2 f g) (t : K.Hom2 g h) : (Cat21.vcomp2 _ (K.inv2 α) (((Cat21.vcomp2 _ (α) (t))))) = t := by
  rw [tl (K.inv2_vcomp2 α), K.id2_vcomp2]

def Uc {A B Z : K.Obj} (g : K.Hom1 B A) (θ : K.Hom1 A B) (e : K.Hom2 (K.comp1 g θ) (K.id1 B)) (P : K.Hom1 B Z) :
    K.Hom2 (K.comp1 g (K.comp1 θ P)) P :=
  (Cat21.vcomp2 _ (K.inv2 (K.assoc g θ P)) (((Cat21.vcomp2 _ (((Cat21.rwhisker _ (e) (P)))) (K.lunit P)))))

theorem LW {A B Z : K.Obj} (g : K.Hom1 B A) (θ : K.Hom1 A B) (e : K.Hom2 (K.comp1 g θ) (K.id1 B))
    {P Q : K.Hom1 B Z} (W : K.Hom2 P Q) :
    ((Cat21.lwhisker _ (g) (((Cat21.lwhisker _ (θ) (W)))))) = (Cat21.vcomp2 _ (Uc g θ e P) (((Cat21.vcomp2 _ (W) (K.inv2 (Uc g θ e Q)))))) := by
  symm; unfold Uc
  rw [inv_comp, inv_comp, inv_inv]
  simp only [K.vcomp2_assoc]
  have h1 : (Cat21.vcomp2 _ (K.lunit P) (((Cat21.vcomp2 _ (W) (K.inv2 (K.lunit Q)))))) = ((Cat21.lwhisker _ (K.id1 B) (W))) := by
    rw [← K.vcomp2_assoc, ← K.lunit_nat, K.vcomp2_assoc, K.vcomp2_inv2, K.vcomp2_id2]
  rw [tl3 h1, tl (K.interchange e W)]; simp only [K.vcomp2_assoc]
  rw [canc1, K.assoc_nat_r g θ W, canc2]

theorem lw_inj {A B Z : K.Obj} (g : K.Hom1 B A) (θ : K.Hom1 A B) (e : K.Hom2 (K.comp1 g θ) (K.id1 B))
    {P Q : K.Hom1 B Z} (W1 W2 : K.Hom2 P Q) (h : ((Cat21.lwhisker _ (θ) (W1))) = ((Cat21.lwhisker _ (θ) (W2)))) : W1 = W2 := by
  have h2 : ((Cat21.lwhisker _ (g) (((Cat21.lwhisker _ (θ) (W1)))))) = ((Cat21.lwhisker _ (g) (((Cat21.lwhisker _ (θ) (W2)))))) := by rw [h]
  rw [LW g θ e W1, LW g θ e W2] at h2
  have h3 := cancel_l _ h2
  have h4 := congrArg (fun z => (Cat21.vcomp2 _ (z) (Uc g θ e Q))) h3
  simp only [K.vcomp2_assoc, K.inv2_vcomp2, K.vcomp2_id2] at h4
  exact h4

theorem lw_surj {A B Z : K.Obj} (θ : K.Hom1 A B) (g : K.Hom1 B A) (e1 : K.Hom2 (K.comp1 g θ) (K.id1 B))
    (e2 : K.Hom2 (K.comp1 θ g) (K.id1 A)) {P Q : K.Hom1 B Z} (Y : K.Hom2 (K.comp1 θ P) (K.comp1 θ Q)) :
    ∃ X : K.Hom2 P Q, ((Cat21.lwhisker _ (θ) (X))) = Y := by
  refine ⟨(Cat21.vcomp2 _ (K.inv2 (Uc g θ e1 P)) (((Cat21.vcomp2 _ (((Cat21.lwhisker _ (g) (Y)))) (Uc g θ e1 Q))))), ?_⟩
  apply lw_inj θ g e2
  rw [LW g θ e1]
  simp only [K.vcomp2_assoc, canc1, K.vcomp2_inv2, K.vcomp2_id2]

/-- Coherence of the solved component with the modification `ε` at a nonidentity arrow. -/
theorem ACoh {A B C D : K.Obj} (θa : K.Hom1 A C) (θb : K.Hom1 B D) (ga : K.Hom1 C A) (gb : K.Hom1 D B)
    (Fd : K.Hom1 A B) (Gd : K.Hom1 C D) (n : K.Hom2 (K.comp1 Fd θb) (K.comp1 θa Gd))
    (εa : K.Hom2 (K.comp1 θa ga) (K.id1 A)) (εb : K.Hom2 (K.comp1 θb gb) (K.id1 B))
    (X : K.Hom2 (K.comp1 Gd gb) (K.comp1 ga Fd))
    (hX : ((Cat21.lwhisker _ (θa) (X))) = (Cat21.vcomp2 _ (K.inv2 (K.assoc θa Gd gb)) (((Cat21.vcomp2 _ (K.inv2 ((Cat21.rwhisker _ (n) (gb)))) (((Cat21.vcomp2 _ (K.assoc Fd θb gb) (((Cat21.vcomp2 _ (((Cat21.lwhisker _ (Fd) (εb)))) (((Cat21.vcomp2 _ (K.runit Fd) (((Cat21.vcomp2 _ (K.inv2 (K.lunit Fd)) (((Cat21.vcomp2 _ (K.inv2 ((Cat21.rwhisker _ (εa) (Fd)))) (K.assoc θa ga Fd))))))))))))))))))))) :
    (Cat21.vcomp2 _ (((Cat21.vcomp2 _ (K.inv2 (K.assoc Fd θb gb)) (((Cat21.vcomp2 _ (((Cat21.rwhisker _ (n) (gb)))) (((Cat21.vcomp2 _ (K.assoc θa Gd gb) (((Cat21.vcomp2 _ (((Cat21.lwhisker _ (θa) (X)))) (K.inv2 (K.assoc θa ga Fd)))))))))))))) (((Cat21.rwhisker _ (εa) (Fd))))) =
      (Cat21.vcomp2 _ (((Cat21.lwhisker _ (Fd) (εb)))) (((Cat21.vcomp2 _ (K.runit Fd) (K.inv2 (K.lunit Fd)))))) := by
  rw [hX]
  simp only [K.vcomp2_assoc, canc1, canc2, K.vcomp2_inv2, K.inv2_vcomp2, K.vcomp2_id2, K.id2_vcomp2]

theorem ModId {I : Cat} {F G : PsFunctor I K} (θ1 θ2 : PsNatTrans F G) (a : I.Obj) (m : K.Hom2 (θ1.app a) (θ2.app a)) :
    (Cat21.vcomp2 _ (θ1.nat (I.id a)) (((Cat21.rwhisker _ (m) (G.map (I.id a)))))) = (Cat21.vcomp2 _ (((Cat21.lwhisker _ (F.map (I.id a)) (m)))) (θ2.nat (I.id a))) := by
  rw [solve_l (θ1.nat_id a), solve_l (θ2.nat_id a)]
  exact AMod _ _ _ _ _ _ m

end C7

end OMA.S_mo_293519.D230

namespace OMA.S_mo_293519.D230
open OMA.S_mo_293519

section C8
variable {K : Cat21}

theorem pp_RI (F G : PsFunctor ParPair K) (θ : PsNatTrans F G) (g : ∀ a, K.Hom1 (G.obj a) (F.obj a))
    (ε : ∀ a, K.Hom2 (K.comp1 (θ.app a) (g a)) (K.id1 (F.obj a)))
    (ε' : ∀ a, K.Hom2 (K.comp1 (g a) (θ.app a)) (K.id1 (G.obj a))) :
    ∃ θ' : PsNatTrans G F, ((∀ a, Nonempty (K.Hom2 (K.comp1 (θ'.app a) (θ.app a)) (K.id1 (G.obj a)))) ∧
      (∀ a, Nonempty (K.Hom2 (K.comp1 (θ.app a) (θ'.app a)) (K.id1 (F.obj a))))) ∧
      ModRel F F (PsNatTrans.vcompPs θ θ') (PsNatTrans.idPs F) := by
  have hs := fun (d : ParHom false true) => lw_surj (θ.app false) (g false) (ε' false) (ε false)
    (K.vcomp2 (K.inv2 (K.assoc (θ.app false) (G.map d) (g true)))
      (K.vcomp2 (K.inv2 (K.rwhisker (θ.nat d) (g true)))
        (K.vcomp2 (K.assoc (F.map d) (θ.app true) (g true))
          (K.vcomp2 (K.lwhisker (F.map d) (ε true))
            (K.vcomp2 (K.runit (F.map d))
              (K.vcomp2 (K.inv2 (K.lunit (F.map d)))
                (K.vcomp2 (K.inv2 (K.rwhisker (ε false) (F.map d))) (K.assoc (θ.app false) (g false) (F.map d)))))))))
  obtain ⟨X0, hX0⟩ := hs ParHom.d0
  obtain ⟨X1, hX1⟩ := hs ParHom.d1
  refine ⟨mkNT G F g X0 X1, ⟨fun a => ⟨ε' a⟩, fun a => ⟨ε a⟩⟩, ⟨⟨fun a => ε a, fun u => ?_⟩⟩⟩
  cases u
  · exact ModId (PsNatTrans.vcompPs θ (mkNT G F g X0 X1)) (PsNatTrans.idPs F) false (ε false)
  · exact ModId (PsNatTrans.vcompPs θ (mkNT G F g X0 X1)) (PsNatTrans.idPs F) true (ε true)
  · exact ACoh _ _ _ _ _ _ _ _ _ X0 hX0
  · exact ACoh _ _ _ _ _ _ _ _ _ X1 hX1

theorem cat_inv_of_two {C : Cat} {X Y : C.Obj} (a : C.Hom X Y) (b : C.Hom Y X) (c : C.Hom X Y)
    (h1 : C.comp a b = C.id X) (h2 : C.comp b c = C.id Y) : C.comp b a = C.id Y := by
  have hac : a = c := by
    rw [← C.comp_id a, ← h2, ← C.comp_assoc, h1, C.id_comp]
  rw [hac, h2]

theorem pp_cons : IsConservative (diaFunctor K ParPair) := by
  intro F G f hf
  change PsFunctor ParPair K at F G
  induction f using Quot.ind with
  | mk θ =>
    obtain ⟨μ, h1, h2⟩ := hf
    let g : ∀ a, K.Hom1 (G.obj a) (F.obj a) := fun a => rep (μ.app a)
    have hg : ∀ a, (Quot.mk _ (g a) : (HoCat K).Hom (G.obj a) (F.obj a)) = μ.app a := fun a => rep_spec _
    have e1 : ∀ a, Nonempty (K.Hom2 (K.comp1 (θ.app a) (g a)) (K.id1 (F.obj a))) := by
      intro a; apply hexact
      have this : (HoCat K).comp (Quot.mk _ (θ.app a)) (μ.app a) = Quot.mk _ (K.id1 (F.obj a)) :=
        congrArg (fun t => NatTrans.app t a) h1
      rw [← hg a] at this
      exact this
    have e2 : ∀ a, Nonempty (K.Hom2 (K.comp1 (g a) (θ.app a)) (K.id1 (G.obj a))) := by
      intro a; apply hexact
      have this : (HoCat K).comp (μ.app a) (Quot.mk _ (θ.app a)) = Quot.mk _ (K.id1 (G.obj a)) :=
        congrArg (fun t => NatTrans.app t a) h2
      rw [← hg a] at this
      exact this
    obtain ⟨θ', ⟨f1, f2⟩, ⟨m1⟩⟩ := pp_RI F G θ g (fun a => Classical.choice (e1 a)) (fun a => Classical.choice (e2 a))
    obtain ⟨θ'', _, ⟨m2⟩⟩ := pp_RI G F θ' θ.app (fun a => Classical.choice (f1 a)) (fun a => Classical.choice (f2 a))
    have q1 : (CohDiag K ParPair).comp (Quot.mk _ θ) (Quot.mk _ θ') = (CohDiag K ParPair).id F :=
      Quot.sound ⟨m1⟩
    have q2 : (CohDiag K ParPair).comp (Quot.mk _ θ') (Quot.mk _ θ'') = (CohDiag K ParPair).id G :=
      Quot.sound ⟨m2⟩
    exact ⟨Quot.mk _ θ', q1, cat_inv_of_two _ _ _ q1 q2⟩

theorem pp_smoth : IsSmothering (diaFunctor K ParPair) := by
  refine ⟨pp_cons, ?_, fun Y => ⟨ppLift Y, pp_surj Y⟩⟩
  intro F G ν
  obtain ⟨α, hα⟩ := pp_full F G ν
  exact ⟨Quot.mk _ α, hα⟩

end C8

end OMA.S_mo_293519.D230

namespace OMA.S_mo_293519.D230
open OMA.S_mo_293519

section C9
variable {K : Cat21}

noncomputable def opMap (Y : Functor (Cat.op ParPair) (HoCat K)) : ∀ {a b : Bool}, ParHom b a → K.Hom1 (Y.obj a) (Y.obj b)
  | _, _, ParHom.id0 => K.id1 _
  | _, _, ParHom.id1 => K.id1 _
  | _, _, ParHom.d0 => rep (Y.map (X := true) (Y := false) ParHom.d0)
  | _, _, ParHom.d1 => rep (Y.map (X := true) (Y := false) ParHom.d1)

noncomputable def opComp (Y : Functor (Cat.op ParPair) (HoCat K)) : ∀ {a b c : Bool} (u : ParHom b a) (v : ParHom c b),
    K.Hom2 (K.comp1 (opMap Y u) (opMap Y v)) (opMap Y (ParPair.comp v u))
  | _, _, _, ParHom.id0, ParHom.id0 => K.lunit _
  | _, _, _, ParHom.id1, ParHom.id1 => K.lunit _
  | _, _, _, ParHom.id1, ParHom.d0 => K.lunit _
  | _, _, _, ParHom.id1, ParHom.d1 => K.lunit _
  | _, _, _, ParHom.d0, ParHom.id0 => K.runit _
  | _, _, _, ParHom.d1, ParHom.id0 => K.runit _

noncomputable def opLift (Y : Functor (Cat.op ParPair) (HoCat K)) : PsFunctor (Cat.op ParPair) K where
  obj := Y.obj
  map := opMap Y
  unitIso := fun a => by cases a <;> exact K.id2 _
  compIso := opComp Y
  left_unit := fun u => by
    cases u <;> (show K.vcomp2 (K.rwhisker (K.id2 _) _) _ = _; erw [K.rwhisker_id2, K.id2_vcomp2]; rfl)
  right_unit := fun u => by
    cases u
    · show K.vcomp2 (K.lwhisker _ (K.id2 _)) _ = _; erw [K.lwhisker_id2, K.id2_vcomp2]; exact K.lunit_id1 _
    · show K.vcomp2 (K.lwhisker _ (K.id2 _)) _ = _; erw [K.lwhisker_id2, K.id2_vcomp2]; exact K.lunit_id1 _
    · show K.vcomp2 (K.lwhisker _ (K.id2 _)) _ = _; erw [K.lwhisker_id2, K.id2_vcomp2]; rfl
    · show K.vcomp2 (K.lwhisker _ (K.id2 _)) _ = _; erw [K.lwhisker_id2, K.id2_vcomp2]; rfl
  assoc := fun u v w => by
    cases u <;> cases v <;> cases w
    all_goals first | exact T1 _ | exact T2 _ | exact T3 _

theorem op_surj (Y : Functor (Cat.op ParPair) (HoCat K)) : (diaFunctor K (Cat.op ParPair)).obj (opLift Y) = Y := by
  refine functor_ext (F := (diaFunctor K (Cat.op ParPair)).obj (opLift Y)) (G := Y) (fun _ => rfl) ?_
  intro X Z u
  apply heq_of_eq
  cases u
  · exact (Y.map_id false).symm
  · exact (Y.map_id true).symm
  · exact rep_spec _
  · exact rep_spec _

def opNat (F G : PsFunctor (Cat.op ParPair) K) (x : ∀ a, K.Hom1 (F.obj a) (G.obj a))
    (n0 : K.Hom2 (K.comp1 (F.map (a := true) (b := false) ParHom.d0) (x false)) (K.comp1 (x true) (G.map (a := true) (b := false) ParHom.d0)))
    (n1 : K.Hom2 (K.comp1 (F.map (a := true) (b := false) ParHom.d1) (x false)) (K.comp1 (x true) (G.map (a := true) (b := false) ParHom.d1))) :
    ∀ {a b : Bool} (u : ParHom b a), K.Hom2 (K.comp1 (F.map (a := a) (b := b) u) (x b)) (K.comp1 (x a) (G.map (a := a) (b := b) u))
  | _, _, ParHom.id0 => forcedNat F G x false
  | _, _, ParHom.id1 => forcedNat F G x true
  | _, _, ParHom.d0 => n0
  | _, _, ParHom.d1 => n1

def opNT (F G : PsFunctor (Cat.op ParPair) K) (x : ∀ a, K.Hom1 (F.obj a) (G.obj a))
    (n0 : K.Hom2 (K.comp1 (F.map (a := true) (b := false) ParHom.d0) (x false)) (K.comp1 (x true) (G.map (a := true) (b := false) ParHom.d0)))
    (n1 : K.Hom2 (K.comp1 (F.map (a := true) (b := false) ParHom.d1) (x false)) (K.comp1 (x true) (G.map (a := true) (b := false) ParHom.d1))) :
    PsNatTrans F G where
  app := x
  nat := opNat F G x n0 n1
  nat_id := fun a => by cases a <;> exact forced_nat_id F G x _
  nat_comp := fun u v => by
    cases u <;> cases v
    all_goals first
      | exact ALeft _ _ _ _ _ _ _ _ _ (F.left_unit _) _ (G.left_unit _) _
      | exact ARight _ _ _ _ _ _ _ _ _ (F.right_unit _) _ (G.right_unit _) _

theorem op_full (F G : PsFunctor (Cat.op ParPair) K) (ν : NatTrans (underlyingDiagObj F) (underlyingDiagObj G)) :
    ∃ α : PsNatTrans F G, underlyingDiagMap α = ν := by
  let x : ∀ a, K.Hom1 (F.obj a) (G.obj a) := fun a => rep (ν.app a)
  have hx : ∀ a, (Quot.mk _ (x a) : (HoCat K).Hom (F.obj a) (G.obj a)) = ν.app a := fun a => rep_spec _
  have nn : ∀ u : ParHom false true, Nonempty (K.Hom2 (K.comp1 (F.map (a := true) (b := false) u) (x false))
      (K.comp1 (x true) (G.map (a := true) (b := false) u))) := by
    intro u
    apply hexact
    have h := ν.naturality (X := true) (Y := false) u
    rw [← hx true, ← hx false] at h
    exact h
  refine ⟨opNT F G x (Classical.choice (nn ParHom.d0)) (Classical.choice (nn ParHom.d1)), ?_⟩
  exact nattrans_ext fun a => hx a

theorem op_RI (F G : PsFunctor (Cat.op ParPair) K) (θ : PsNatTrans F G) (g : ∀ a, K.Hom1 (G.obj a) (F.obj a))
    (ε : ∀ a, K.Hom2 (K.comp1 (θ.app a) (g a)) (K.id1 (F.obj a)))
    (ε' : ∀ a, K.Hom2 (K.comp1 (g a) (θ.app a)) (K.id1 (G.obj a))) :
    ∃ θ' : PsNatTrans G F, ((∀ a, Nonempty (K.Hom2 (K.comp1 (θ'.app a) (θ.app a)) (K.id1 (G.obj a)))) ∧
      (∀ a, Nonempty (K.Hom2 (K.comp1 (θ.app a) (θ'.app a)) (K.id1 (F.obj a))))) ∧
      ModRel F F (PsNatTrans.vcompPs θ θ') (PsNatTrans.idPs F) := by
  have hs := fun (d : ParHom false true) => lw_surj (θ.app true) (g true) (ε' true) (ε true)
    (K.vcomp2 (K.inv2 (K.assoc (θ.app true) (G.map (a := true) (b := false) d) (g false)))
      (K.vcomp2 (K.inv2 (K.rwhisker (θ.nat (a := true) (b := false) d) (g false)))
        (K.vcomp2 (K.assoc (F.map (a := true) (b := false) d) (θ.app false) (g false))
          (K.vcomp2 (K.lwhisker (F.map (a := true) (b := false) d) (ε false))
            (K.vcomp2 (K.runit (F.map (a := true) (b := false) d))
              (K.vcomp2 (K.inv2 (K.lunit (F.map (a := true) (b := false) d)))
                (K.vcomp2 (K.inv2 (K.rwhisker (ε true) (F.map (a := true) (b := false) d)))
                  (K.assoc (θ.app true) (g true) (F.map (a := true) (b := false) d)))))))))
  obtain ⟨X0, hX0⟩ := hs ParHom.d0
  obtain ⟨X1, hX1⟩ := hs ParHom.d1
  refine ⟨opNT G F g X0 X1, ⟨fun a => ⟨ε' a⟩, fun a => ⟨ε a⟩⟩, ⟨⟨fun a => ε a, fun u => ?_⟩⟩⟩
  cases u
  · exact ModId (PsNatTrans.vcompPs θ (opNT G F g X0 X1)) (PsNatTrans.idPs F) false (ε false)
  · exact ModId (PsNatTrans.vcompPs θ (opNT G F g X0 X1)) (PsNatTrans.idPs F) true (ε true)
  · exact ACoh _ _ _ _ _ _ _ _ _ X0 hX0
  · exact ACoh _ _ _ _ _ _ _ _ _ X1 hX1

theorem op_cons : IsConservative (diaFunctor K (Cat.op ParPair)) := by
  intro F G f hf
  change PsFunctor (Cat.op ParPair) K at F G
  induction f using Quot.ind with
  | mk θ =>
    obtain ⟨μ, h1, h2⟩ := hf
    let g : ∀ a, K.Hom1 (G.obj a) (F.obj a) := fun a => rep (μ.app a)
    have hg : ∀ a, (Quot.mk _ (g a) : (HoCat K).Hom (G.obj a) (F.obj a)) = μ.app a := fun a => rep_spec _
    have e1 : ∀ a, Nonempty (K.Hom2 (K.comp1 (θ.app a) (g a)) (K.id1 (F.obj a))) := by
      intro a; apply hexact
      have this : (HoCat K).comp (Quot.mk _ (θ.app a)) (μ.app a) = Quot.mk _ (K.id1 (F.obj a)) :=
        congrArg (fun t => NatTrans.app t a) h1
      rw [← hg a] at this
      exact this
    have e2 : ∀ a, Nonempty (K.Hom2 (K.comp1 (g a) (θ.app a)) (K.id1 (G.obj a))) := by
      intro a; apply hexact
      have this : (HoCat K).comp (μ.app a) (Quot.mk _ (θ.app a)) = Quot.mk _ (K.id1 (G.obj a)) :=
        congrArg (fun t => NatTrans.app t a) h2
      rw [← hg a] at this
      exact this
    obtain ⟨θ', ⟨f1, f2⟩, ⟨m1⟩⟩ := op_RI F G θ g (fun a => Classical.choice (e1 a)) (fun a => Classical.choice (e2 a))
    obtain ⟨θ'', _, ⟨m2⟩⟩ := op_RI G F θ' θ.app (fun a => Classical.choice (f1 a)) (fun a => Classical.choice (f2 a))
    have q1 : (CohDiag K (Cat.op ParPair)).comp (Quot.mk _ θ) (Quot.mk _ θ') = (CohDiag K (Cat.op ParPair)).id F :=
      Quot.sound ⟨m1⟩
    have q2 : (CohDiag K (Cat.op ParPair)).comp (Quot.mk _ θ') (Quot.mk _ θ'') = (CohDiag K (Cat.op ParPair)).id G :=
      Quot.sound ⟨m2⟩
    exact ⟨Quot.mk _ θ', q1, cat_inv_of_two _ _ _ q1 q2⟩

theorem op_smoth : IsSmothering (diaFunctor K (Cat.op ParPair)) := by
  refine ⟨op_cons, ?_, fun Y => ⟨opLift Y, op_surj Y⟩⟩
  intro F G ν
  obtain ⟨α, hα⟩ := op_full F G ν
  exact ⟨Quot.mk _ α, hα⟩

end C9

end OMA.S_mo_293519.D230

namespace OMA.S_mo_293519.D230
open OMA.S_mo_293519

abbrev K2 : Cat21 where
  Obj := Unit
  Hom1 := fun _ _ => Unit
  id1 := fun _ => ()
  comp1 := fun _ _ => ()
  Hom2 := fun _ _ => Bool
  id2 := fun _ => false
  vcomp2 := fun a b => xor a b
  inv2 := fun a => a
  id2_vcomp2 := fun a => by cases a <;> rfl
  vcomp2_id2 := fun a => by cases a <;> rfl
  vcomp2_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  vcomp2_inv2 := fun a => by cases a <;> rfl
  inv2_vcomp2 := fun a => by cases a <;> rfl
  lwhisker := fun _ _ _ a => a
  rwhisker := fun a _ => a
  lwhisker_id2 := fun _ _ => rfl
  rwhisker_id2 := fun _ _ => rfl
  lwhisker_vcomp2 := by intros; rfl
  rwhisker_vcomp2 := by intros; rfl
  interchange := fun a b => by cases a <;> cases b <;> rfl
  lunit := fun _ => false
  runit := fun _ => false
  assoc := fun _ _ _ => false
  lunit_nat := fun a => by cases a <;> rfl
  runit_nat := fun a => by cases a <;> rfl
  assoc_nat_l := fun a _ _ => by cases a <;> rfl
  assoc_nat_m := by intros; simp only [Bool.xor_false, Bool.false_xor]
  assoc_nat_r := by intros; simp only [Bool.xor_false, Bool.false_xor]
  triangle := fun _ _ => rfl
  lunit_id1 := fun _ => rfl
  lunit_comp := fun _ _ => rfl
  runit_comp := fun _ _ => rfl
  pentagon := fun _ _ _ _ => rfl

def F2 : PsFunctor ParPair K2 where
  obj := fun _ => ()
  map := fun _ => ()
  unitIso := fun _ => false
  compIso := fun _ _ => false
  left_unit := fun _ => rfl
  right_unit := fun _ => rfl
  assoc := fun _ _ _ => rfl

def bNat : ∀ {a b : Bool}, ParHom a b → Bool
  | _, _, ParHom.d0 => true
  | _, _, _ => false

def beta2 : PsNatTrans F2 F2 where
  app := fun _ => ()
  nat := fun u => bNat u
  nat_id := fun a => by cases a <;> rfl
  nat_comp := fun u v => by cases u <;> cases v <;> rfl

theorem bl3 : ∀ a0 a1 b0 b1 m0 m1 : Bool, xor a0 m0 = xor m1 b0 → xor a1 m0 = xor m1 b1 → xor a0 a1 = xor b0 b1 := by
  decide

def inv2B : Quot (ModRel F2 F2) → Bool :=
  Quot.lift (fun γ : PsNatTrans F2 F2 => xor (γ.nat ParHom.d0) (γ.nat ParHom.d1)) (by
    intro γ δ h
    obtain ⟨m⟩ := h
    exact bl3 _ _ _ _ _ _ (m.coherence ParHom.d0) (m.coherence ParHom.d1))

theorem pillar2B : ∃ K : Cat21, IsSmothering (diaFunctor K ParPair) ∧ ¬ IsFaithful (diaFunctor K ParPair) := by
  refine ⟨K2, pp_smoth, fun h => ?_⟩
  have e := h (X := F2) (Y := F2) (Quot.mk _ (PsNatTrans.idPs F2)) (Quot.mk _ beta2) (nattrans_ext fun _ => rfl)
  have := congrArg inv2B e
  exact Bool.noConfusion (this : false = true)

end OMA.S_mo_293519.D230

namespace OMA.S_mo_293519.D230
open OMA.S_mo_293519

theorem rec_heq' {α : Sort u} {a : α} {motive : (b : α) → a = b → Sort v} (t : motive a rfl) {b : α} (h : a = b) :
    HEq (@Eq.rec α a motive t b h) t := by cases h; rfl

theorem heq_comp {C : Cat} {p p' q q' r r' : C.Obj} (hp : p = p') (hq : q = q') (hr : r = r')
    {f : C.Hom p q} {f' : C.Hom p' q'} {g : C.Hom q r} {g' : C.Hom q' r'} (hf : HEq f f') (hg : HEq g g') :
    HEq (C.comp f g) (C.comp f' g') := by
  subst hp; subst hq; subst hr
  have e1 := eq_of_heq hf; have e2 := eq_of_heq hg
  subst e1; subst e2; rfl

theorem heq_map {C D : Cat} (H : Functor C D) {p p' q q' : C.Obj} (hp : p = p') (hq : q = q')
    {f : C.Hom p q} {f' : C.Hom p' q'} (hf : HEq f f') : HEq (H.map f) (H.map f') := by
  subst hp; subst hq
  have e1 := eq_of_heq hf
  subst e1; rfl

section Paste
variable {DA DB SA SB EA EB : Cat} (Du : Functor DB DA) (ΦA : Functor DA SA) (ΦB : Functor DB SB)
  (Su : Functor SB SA) (HA : Functor SA EA) (HB : Functor SB EB) (Eu : Functor EB EA)
  (φ : NatIso (Functor.compCat Du ΦA) (Functor.compCat ΦB Su)) (β : NatIso (Functor.compCat Su HA) (Functor.compCat HB Eu))

def pHom (X : DB.Obj) : EA.Hom (HA.obj (ΦA.obj (Du.obj X))) (Eu.obj (HB.obj (ΦB.obj X))) :=
  EA.comp (HA.map (φ.hom.app X)) (β.hom.app (ΦB.obj X))

def pInv (X : DB.Obj) : EA.Hom (Eu.obj (HB.obj (ΦB.obj X))) (HA.obj (ΦA.obj (Du.obj X))) :=
  EA.comp (β.inv.app (ΦB.obj X)) (HA.map (φ.inv.app X))

def paste : NatIso (Functor.compCat Du (Functor.compCat ΦA HA)) (Functor.compCat (Functor.compCat ΦB HB) Eu) where
  hom :=
    { app := pHom Du ΦA ΦB Su HA HB Eu φ β
      naturality := fun {X Y} f => by
        show EA.comp (HA.map (ΦA.map (Du.map f))) (EA.comp (HA.map (φ.hom.app Y)) (β.hom.app (ΦB.obj Y))) =
          EA.comp (EA.comp (HA.map (φ.hom.app X)) (β.hom.app (ΦB.obj X))) (Eu.map (HB.map (ΦB.map f)))
        have h1 : SA.comp (ΦA.map (Du.map f)) (φ.hom.app Y) = SA.comp (φ.hom.app X) (Su.map (ΦB.map f)) :=
          φ.hom.naturality f
        have h2 : EA.comp (HA.map (Su.map (ΦB.map f))) (β.hom.app (ΦB.obj Y)) =
            EA.comp (β.hom.app (ΦB.obj X)) (Eu.map (HB.map (ΦB.map f))) := β.hom.naturality (ΦB.map f)
        exact (EA.comp_assoc _ _ _).symm.trans
          ((congrArg (fun t => EA.comp t (β.hom.app (ΦB.obj Y))) (HA.map_comp _ _).symm).trans
          ((congrArg (fun t => EA.comp (HA.map t) (β.hom.app (ΦB.obj Y))) h1).trans
          ((congrArg (fun t => EA.comp t (β.hom.app (ΦB.obj Y))) (HA.map_comp _ _)).trans
          ((EA.comp_assoc _ _ _).trans
          ((congrArg (fun t => EA.comp (HA.map (φ.hom.app X)) t) h2).trans
          (EA.comp_assoc _ _ _).symm))))) }
  inv :=
    { app := pInv Du ΦA ΦB Su HA HB Eu φ β
      naturality := fun {X Y} f => by
        show EA.comp (Eu.map (HB.map (ΦB.map f))) (EA.comp (β.inv.app (ΦB.obj Y)) (HA.map (φ.inv.app Y))) =
          EA.comp (EA.comp (β.inv.app (ΦB.obj X)) (HA.map (φ.inv.app X))) (HA.map (ΦA.map (Du.map f)))
        have h1 : SA.comp (Su.map (ΦB.map f)) (φ.inv.app Y) = SA.comp (φ.inv.app X) (ΦA.map (Du.map f)) :=
          φ.inv.naturality f
        have h2 : EA.comp (Eu.map (HB.map (ΦB.map f))) (β.inv.app (ΦB.obj Y)) =
            EA.comp (β.inv.app (ΦB.obj X)) (HA.map (Su.map (ΦB.map f))) := β.inv.naturality (ΦB.map f)
        exact (EA.comp_assoc _ _ _).symm.trans
          ((congrArg (fun t => EA.comp t (HA.map (φ.inv.app Y))) h2).trans
          ((EA.comp_assoc _ _ _).trans
          ((congrArg (fun t => EA.comp (β.inv.app (ΦB.obj X)) t) (HA.map_comp _ _).symm).trans
          ((congrArg (fun t => EA.comp (β.inv.app (ΦB.obj X)) (HA.map t)) h1).trans
          ((congrArg (fun t => EA.comp (β.inv.app (ΦB.obj X)) t) (HA.map_comp _ _)).trans
          (EA.comp_assoc _ _ _).symm))))) }
  hom_inv := fun X => by
    show EA.comp (EA.comp (HA.map (φ.hom.app X)) (β.hom.app (ΦB.obj X)))
      (EA.comp (β.inv.app (ΦB.obj X)) (HA.map (φ.inv.app X))) = EA.id _
    have h1 : EA.comp (β.hom.app (ΦB.obj X)) (β.inv.app (ΦB.obj X)) = EA.id _ := β.hom_inv _
    have h2 : SA.comp (φ.hom.app X) (φ.inv.app X) = SA.id _ := φ.hom_inv X
    exact (EA.comp_assoc _ _ _).trans
      ((congrArg (fun t => EA.comp (HA.map (φ.hom.app X)) t) (EA.comp_assoc _ _ _).symm).trans
      ((congrArg (fun t => EA.comp (HA.map (φ.hom.app X)) (EA.comp t (HA.map (φ.inv.app X)))) h1).trans
      ((congrArg (fun t => EA.comp (HA.map (φ.hom.app X)) t) (EA.id_comp _)).trans
      ((HA.map_comp _ _).symm.trans ((congrArg HA.map h2).trans (HA.map_id _))))))
  inv_hom := fun X => by
    show EA.comp (EA.comp (β.inv.app (ΦB.obj X)) (HA.map (φ.inv.app X)))
      (EA.comp (HA.map (φ.hom.app X)) (β.hom.app (ΦB.obj X))) = EA.id _
    have h1 : EA.comp (β.inv.app (ΦB.obj X)) (β.hom.app (ΦB.obj X)) = EA.id _ := β.inv_hom _
    have h2 : SA.comp (φ.inv.app X) (φ.hom.app X) = SA.id _ := φ.inv_hom X
    exact (EA.comp_assoc _ _ _).trans
      ((congrArg (fun t => EA.comp (β.inv.app (ΦB.obj X)) t) (EA.comp_assoc _ _ _).symm).trans
      ((congrArg (fun t => EA.comp (β.inv.app (ΦB.obj X)) (EA.comp t (β.hom.app (ΦB.obj X)))) (HA.map_comp _ _).symm).trans
      ((congrArg (fun t => EA.comp (β.inv.app (ΦB.obj X)) (EA.comp (HA.map t) (β.hom.app (ΦB.obj X)))) h2).trans
      ((congrArg (fun t => EA.comp (β.inv.app (ΦB.obj X)) (EA.comp t (β.hom.app (ΦB.obj X)))) (HA.map_id _)).trans
      ((congrArg (fun t => EA.comp (β.inv.app (ΦB.obj X)) t) (EA.id_comp _)).trans h1)))))

end Paste



end OMA.S_mo_293519.D230

namespace OMA.S_mo_293519.D230
open OMA.S_mo_293519

theorem NM {SA SB EA EB : Cat} (Su : Functor SB SA) (HA : Functor SA EA) (HB : Functor SB EB) (Eu : Functor EB EA)
    (β : NatIso (Functor.compCat Su HA) (Functor.compCat HB Eu)) {x : SA.Obj} {y w : SB.Obj} {t : EB.Obj}
    (a : SA.Hom x (Su.obj y)) (b : SB.Hom y w) (c : EB.Hom (HB.obj w) t) :
    EA.comp (HA.map (SA.comp a (Su.map b))) (EA.comp (β.hom.app w) (Eu.map c)) =
      EA.comp (EA.comp (HA.map a) (β.hom.app y)) (Eu.map (EB.comp (HB.map b) c)) := by
  have h2 : EA.comp (HA.map (Su.map b)) (β.hom.app w) = EA.comp (β.hom.app y) (Eu.map (HB.map b)) :=
    β.hom.naturality b
  exact (congrArg (fun z => EA.comp z (EA.comp (β.hom.app w) (Eu.map c))) (HA.map_comp _ _)).trans
    ((EA.comp_assoc _ _ _).trans
    ((congrArg (fun z => EA.comp (HA.map a) z) (EA.comp_assoc _ _ _).symm).trans
    ((congrArg (fun z => EA.comp (HA.map a) (EA.comp z (Eu.map c))) h2).trans
    ((congrArg (fun z => EA.comp (HA.map a) z) (EA.comp_assoc _ _ _)).trans
    ((congrArg (fun z => EA.comp (HA.map a) (EA.comp (β.hom.app y) z)) (Eu.map_comp _ _).symm).trans
    (EA.comp_assoc _ _ _).symm)))))

section P3
variable {D E : Prederivator} {I : Cat} (Φ : PrederivatorMor D (shiftPrederivator E I)) (L : PointwiseHolim E I)

def gNat {A B : Cat} (u : Functor A B) :=
  paste (D.pull u) (Φ.comp A) (Φ.comp B) ((shiftPrederivator E I).pull u) (L.holim A) (L.holim B) (E.pull u)
    (Φ.comm u) (L.bcIso u)

def gMor : PrederivatorMor D E where
  comp := fun J => Functor.compCat (Φ.comp J) (L.holim J)
  comm := fun u => gNat Φ L u
  comm_id := fun A X => by
    apply eq_of_heq
    apply HEq.symm
    refine (rec_heq' _ _).trans ?_
    refine (rec_heq' _ _).trans ?_
    refine (rec_heq' _ _).trans ?_
    apply HEq.symm
    have hφ : HEq ((Φ.comm (Functor.idCat A)).hom.app X) ((E.cat (Cat.prod A I)).id ((Φ.comp A).obj X)) := by
      refine (heq_of_eq (Φ.comm_id A X)).trans ?_
      refine (rec_heq' _ _).trans ?_
      refine (rec_heq' _ _).trans ?_
      exact rec_heq' _ _
    have hb : HEq ((L.bcIso (Functor.idCat A)).hom.app ((Φ.comp A).obj X)) ((E.cat A).id ((L.holim A).obj ((Φ.comp A).obj X))) := by
      refine (heq_of_eq (L.bc_id A ((Φ.comp A).obj X))).trans ?_
      refine (rec_heq' _ _).trans ?_
      refine (rec_heq' _ _).trans ?_
      exact rec_heq' _ _
    have e1 := congrArg (fun F => (Φ.comp A).obj (Functor.obj F X)) (D.pull_id A)
    have e2 := congrArg (fun F => Functor.obj F ((Φ.comp A).obj X)) ((shiftPrederivator E I).pull_id A)
    have e3 := congrArg (fun F => Functor.obj F ((L.holim A).obj ((Φ.comp A).obj X))) (E.pull_id A)
    refine (heq_comp (congrArg (L.holim A).obj e1) (congrArg (L.holim A).obj e2) e3
      ((heq_map (L.holim A) e1 e2 hφ).trans (heq_of_eq ((L.holim A).map_id _))) hb).trans ?_
    exact heq_of_eq ((E.cat A).id_comp _)
  comm_comp := fun {A B C} u v X => by
    apply eq_of_heq
    apply HEq.symm
    refine (rec_heq' _ _).trans ?_
    refine (rec_heq' _ _).trans ?_
    apply HEq.symm
    have hφ : HEq ((Φ.comm (Functor.compCat u v)).hom.app X)
        ((E.cat (Cat.prod A I)).comp ((Φ.comm u).hom.app ((D.pull v).obj X))
          (((shiftPrederivator E I).pull u).map ((Φ.comm v).hom.app X))) := by
      refine (heq_of_eq (Φ.comm_comp u v X)).trans ?_
      refine (rec_heq' _ _).trans ?_
      exact rec_heq' _ _
    have hb : HEq ((L.bcIso (Functor.compCat u v)).hom.app ((Φ.comp C).obj X))
        ((E.cat A).comp ((L.bcIso u).hom.app (((shiftPrederivator E I).pull v).obj ((Φ.comp C).obj X)))
          ((E.pull u).map ((L.bcIso v).hom.app ((Φ.comp C).obj X)))) := by
      refine (heq_of_eq (L.bc_comp u v ((Φ.comp C).obj X))).trans ?_
      refine (rec_heq' _ _).trans ?_
      exact rec_heq' _ _
    have e1 := congrArg (fun F => (Φ.comp A).obj (Functor.obj F X)) (D.pull_comp u v)
    have e2 := congrArg (fun F => Functor.obj F ((Φ.comp C).obj X)) ((shiftPrederivator E I).pull_comp u v)
    have e3 := congrArg (fun F => Functor.obj F ((L.holim C).obj ((Φ.comp C).obj X))) (E.pull_comp u v)
    refine (heq_comp (congrArg (L.holim A).obj e1) (congrArg (L.holim A).obj e2) e3
      (heq_map (L.holim A) e1 e2 hφ) hb).trans ?_
    exact heq_of_eq (NM (SA := E.cat (Cat.prod A I)) (SB := E.cat (Cat.prod B I)) ((shiftPrederivator E I).pull u)
      (L.holim A) (L.holim B) (E.pull u) (L.bcIso u) ((Φ.comm u).hom.app ((D.pull v).obj X))
      ((Φ.comm v).hom.app X) ((L.bcIso v).hom.app ((Φ.comp C).obj X)))

theorem pillar3A_one : ∀ J : Cat, (gMor Φ L).comp J = Functor.compCat (Φ.comp J) (L.holim J) := fun _ => rfl

end P3

end OMA.S_mo_293519.D230

theorem OMA.solution : type_of% @OMA.S_mo_293519.main :=
  ⟨fun C D E F H hF => OMA.S_mo_293519.D230.pillar1A C D E F H hF,
    OMA.S_mo_293519.D230.pillar1B,
    fun _ => ⟨OMA.S_mo_293519.D230.pp_smoth, OMA.S_mo_293519.D230.op_smoth⟩,
    OMA.S_mo_293519.D230.pillar2B,
    OMA.S_mo_293519.D230.pillar2C,
    fun _ _ _ Φ L => ⟨OMA.S_mo_293519.D230.gMor Φ L, OMA.S_mo_293519.D230.pillar3A_one Φ L⟩,
    OMA.S_mo_293519.D230.pillar3B⟩
