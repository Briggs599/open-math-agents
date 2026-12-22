import OMAStatements.S_mo_268068

namespace OMA.S_mo_268068

/-! Own disproof. The section structure maps go `C(f) ⋙ T_j ⟶ T_i`, i.e. contravariantly in the
base, while functors out of the Grothendieck construction are covariant. Counterexample (in all
universes): `J = {0 ⟶ 1}`, `C 0 = C 1 = 2 = {⊥ ⟶ ⊤}`, `C(0 ⟶ 1)` constant at `⊥`, `D = 2`.
Then `Grothendieck C` is a 4-element chain, so any two functors `Grothendieck C ⥤ 2` are
comparable, whereas the sections `S = (id, const ⊥)` and `T = (const ⊥, id)` admit no morphism
in either direction. Comparability of objects is invariant under equivalence. -/

open CategoryTheory

universe u v w x y a b c d

/-- The order relation of the two-element chain `false < true`. -/
abbrev Rle (p q : Bool) : Prop := p = false ∨ q = true

theorem Rle_refl (p : Bool) : Rle p p := by
  cases p <;> decide

theorem Rle_trans {p q r : Bool} (h1 : Rle p q) (h2 : Rle q r) : Rle p r := by
  revert h1 h2
  cases p <;> cases q <;> cases r <;> decide

theorem and_mono (g : Bool) {p q : Bool} (h : Rle p q) : Rle (g && p) (g && q) := by
  revert h
  cases g <;> cases p <;> cases q <;> decide

/-- The two-element chain, as a type in universe `a`. -/
structure Bi2 : Type a where
  val : Bool

/-- The thin category structure on the two-element chain, with homs in universe `b`. -/
instance Bi2.cat : Category.{b} Bi2.{a} where
  Hom p q := ULift.{b} (PLift (Rle (Bi2.val p) (Bi2.val q)))
  id p := ULift.up (PLift.up (Rle_refl (Bi2.val p)))
  comp f g := ULift.up (PLift.up (Rle_trans (PLift.down (ULift.down f))
    (PLift.down (ULift.down g))))
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The two-element chain as an object of `Cat.{v, w}`. -/
abbrev T2 : Cat.{v, w} := Cat.of Bi2.{w}

/-- `g = true`: the identity; `g = false`: the constant functor at `false`. -/
def selF (g : Bool) : T2.{v, w} ⥤ T2.{v, w} where
  obj z := Bi2.mk (g && Bi2.val z)
  map f := ULift.up (PLift.up (and_mono g (PLift.down (ULift.down f))))
  map_id _ := rfl
  map_comp _ _ := rfl

theorem comp_aux (i j k z : Bool) (hf : Rle i j) (hg : Rle j k) :
    ((i || !k) && z) = ((j || !k) && ((i || !j) && z)) := by
  revert hf hg
  cases i <;> cases j <;> cases k <;> cases z <;> decide

/-- The diagram `J = {0 ⟶ 1} ⥤ Cat` with both fibres `2` and `C(0 ⟶ 1)` constant at `false`. -/
def Cfun : Bi2.{u} ⥤ Cat.{v, w} where
  obj _ := T2.{v, w}
  map {i j} _ := Cat.Hom.ofFunctor (selF.{v, w} (Bi2.val i || !Bi2.val j))
  map_id i := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun z => ?_) (h_map := fun _ _ _ => rfl)
    obtain ⟨i⟩ := i
    obtain ⟨z⟩ := z
    cases i <;> cases z <;> rfl
  map_comp {i j k} f g := by
    have hf : Rle (Bi2.val i) (Bi2.val j) := PLift.down (ULift.down f)
    have hg : Rle (Bi2.val j) (Bi2.val k) := PLift.down (ULift.down g)
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun z => ?_) (h_map := fun _ _ _ => rfl)
    exact congrArg Bi2.mk (comp_aux _ _ _ (Bi2.val z) hf hg)

/-- Any two objects of the Grothendieck construction of `Cfun` are comparable. -/
theorem grothTotal (X Y : Grothendieck Cfun.{u, v, w}) :
    Nonempty (X ⟶ Y) ∨ Nonempty (Y ⟶ X) := by
  obtain ⟨⟨i⟩, ⟨p⟩⟩ := X
  obtain ⟨⟨j⟩, ⟨q⟩⟩ := Y
  cases i <;> cases j <;> cases p <;> cases q <;>
  first
  | exact Or.inl ⟨Grothendieck.Hom.mk (ULift.up (PLift.up (by decide)))
      (ULift.up (PLift.up (by decide)))⟩
  | exact Or.inr ⟨Grothendieck.Hom.mk (ULift.up (PLift.up (by decide)))
      (ULift.up (PLift.up (by decide)))⟩

theorem bool_aux1 {p q r s : Bool} (h0 : ¬ Rle p r) (h1 : Rle p q) : Rle s q := by
  revert h0 h1
  cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem bool_aux2 {p r s : Bool} (h0 : ¬ Rle p r) (h1 : Rle s r) (q : Bool) : Rle s q := by
  revert h0 h1
  cases p <;> cases q <;> cases r <;> cases s <;> decide

/-- If all objects of `A` are comparable, so are all functors `A ⥤ 2`. -/
theorem connex_fun {A : Type c} [Category.{d} A]
    (htot : ∀ X Y : A, Nonempty (X ⟶ Y) ∨ Nonempty (Y ⟶ X))
    (F G : @Functor A _ Bi2.{a} Bi2.cat.{a, b}) :
    Nonempty (F ⟶ G) ∨ Nonempty (G ⟶ F) := by
  by_cases hFG : ∀ X, Rle (Bi2.val (F.obj X)) (Bi2.val (G.obj X))
  · exact Or.inl ⟨NatTrans.mk (fun X => ULift.up (PLift.up (hFG X))) (fun _ _ _ => rfl)⟩
  · obtain ⟨X0, hX0⟩ := not_forall.1 hFG
    have key : ∀ Y, Rle (Bi2.val (G.obj Y)) (Bi2.val (F.obj Y)) := by
      intro Y
      rcases htot X0 Y with hm | hm
      · obtain ⟨m⟩ := hm
        exact bool_aux1 hX0 (PLift.down (ULift.down (F.map m)))
      · obtain ⟨m⟩ := hm
        exact bool_aux2 hX0 (PLift.down (ULift.down (G.map m))) _
    exact Or.inr ⟨NatTrans.mk (fun Y => ULift.up (PLift.up (key Y))) (fun _ _ _ => rfl)⟩

/-- Comparability of all pairs of objects transfers along an equivalence. -/
theorem connex_transfer {A : Type a} {B : Type b} [Category.{c} A] [Category.{d} B]
    (e : A ≌ B) (hA : ∀ X Y : A, Nonempty (X ⟶ Y) ∨ Nonempty (Y ⟶ X)) (X Y : B) :
    Nonempty (X ⟶ Y) ∨ Nonempty (Y ⟶ X) := by
  rcases hA (e.inverse.obj X) (e.inverse.obj Y) with hm | hm
  · obtain ⟨m⟩ := hm
    exact Or.inl ⟨e.counitInv.app X ≫ e.functor.map m ≫ e.counit.app Y⟩
  · obtain ⟨m⟩ := hm
    exact Or.inr ⟨e.counitInv.app Y ≫ e.functor.map m ≫ e.counit.app X⟩

/-- The functor `2 ⥤ 2` used for the section fibres. -/
def liftF (g : Bool) : @Functor (T2.{v, w} : Type w) _ Bi2.{x} Bi2.cat.{x, y} where
  obj z := Bi2.mk (g && Bi2.val z)
  map f := ULift.up (PLift.up (and_mono g (PLift.down (ULift.down f))))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The section category of the counterexample. -/
abbrev SF := @SectionFamily Bi2.{u} Bi2.cat.{u, u} Cfun.{u, v, w} Bi2.{x} Bi2.cat.{x, y}

theorem sAux (i j z : Bool) (h : Rle i j) : Rle ((!j) && ((i || !j) && z)) ((!i) && z) := by
  revert h
  cases i <;> cases j <;> cases z <;> decide

theorem tAux (i j z : Bool) (h : Rle i j) : Rle (j && ((i || !j) && z)) (i && z) := by
  revert h
  cases i <;> cases j <;> cases z <;> decide

/-- The section `(id, const false)`. -/
def sS : SF.{u, v, w, x, y} where
  fib j := liftF.{v, w, x, y} (!Bi2.val j)
  hom {i j} f := NatTrans.mk
    (fun z => ULift.up (PLift.up
      (sAux (Bi2.val i) (Bi2.val j) (Bi2.val z) (PLift.down (ULift.down f)))))
    (fun _ _ _ => rfl)
  hom_id _ := NatTrans.ext (funext fun _ => rfl)
  hom_comp _ _ _ _ _ := NatTrans.ext (funext fun _ => rfl)

/-- The section `(const false, id)`. -/
def tS : SF.{u, v, w, x, y} where
  fib j := liftF.{v, w, x, y} (Bi2.val j)
  hom {i j} f := NatTrans.mk
    (fun z => ULift.up (PLift.up
      (tAux (Bi2.val i) (Bi2.val j) (Bi2.val z) (PLift.down (ULift.down f)))))
    (fun _ _ _ => rfl)
  hom_id _ := NatTrans.ext (funext fun _ => rfl)
  hom_comp _ _ _ _ _ := NatTrans.ext (funext fun _ => rfl)

theorem no_hom_sS_tS (m : sS.{u, v, w, x, y} ⟶ tS.{u, v, w, x, y}) : False := by
  have h : Rle true false := PLift.down (ULift.down
    (NatTrans.app (SectionHom.app m (Bi2.mk false)) (Bi2.mk true)))
  exact absurd h (by decide)

theorem no_hom_tS_sS (m : tS.{u, v, w, x, y} ⟶ sS.{u, v, w, x, y}) : False := by
  have h : Rle true false := PLift.down (ULift.down
    (NatTrans.app (SectionHom.app m (Bi2.mk true)) (Bi2.mk true)))
  exact absurd h (by decide)

theorem disproofAux : ¬ (type_of% @main.{u, v, w, x, y}) := by
  intro h
  obtain ⟨e⟩ := h Bi2.{u} Cfun.{u, v, w} Bi2.{x}
  rcases connex_transfer e (fun F G => connex_fun grothTotal F G) sS tS with hm | hm
  · obtain ⟨m⟩ := hm
    exact no_hom_sS_tS m
  · obtain ⟨m⟩ := hm
    exact no_hom_tS_sS m

end OMA.S_mo_268068

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268068.main) := OMA.S_mo_268068.disproofAux
