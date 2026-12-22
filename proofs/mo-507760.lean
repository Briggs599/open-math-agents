import OMAStatements.S_mo_507760

/-!
# Proof of mo-507760

* Parts 1 and 2: for `m = max j k`, the globe embeddings `C_j, C_k → C_m` and retractions
  `C_m → C_j, C_k` induce maps between the pasting squares in both directions, making
  `phi_{i,j,k}` a retract of the equal-dimension map `phi_{i,m,m}` in the arrow category of
  presheaves; a retract of a map inducing a bijection on `Hom(-, F)` does so too.
* Part 3: discrete locally posetal 2-categories (point, two points, three points) form a
  globular cell system with ambient category `posetCatCat`, over the one-object index category
  with nerve `X ↦ Obj X × Obj X`; the pair `(a, c)` of the glued three-point category is not hit.
-/
namespace OMA.mo_507760_proof
open OMA.S_mo_507760

universe u

theorem pshNat_ext {I : Cat.{0}} {F G : Presheaf I} (α β : PShNat F G)
    (h : ∀ a x, α.app a x = β.app a x) : α = β := by
  cases α with
  | mk a1 n1 =>
    cases β with
    | mk a2 n2 =>
      have : a1 = a2 := funext fun a => funext fun x => h a x
      subst this
      rfl

theorem retract_bij {I : Cat.{0}} {A B A' B' F : Presheaf I}
    (phi : PShNat A B) (psi : PShNat A' B')
    (s : PShNat A A') (s' : PShNat B B') (r : PShNat A' A) (r' : PShNat B' B)
    (hs : ∀ a x, psi.app a (s.app a x) = s'.app a (phi.app a x))
    (hr : ∀ a x, phi.app a (r.app a x) = r'.app a (psi.app a x))
    (hsr : ∀ a x, r.app a (s.app a x) = x)
    (hsr' : ∀ a x, r'.app a (s'.app a x) = x)
    (hb : IsBijective (fun (g : PShNat B' F) => pshNatComp psi g)) :
    IsBijective (fun (g : PShNat B F) => pshNatComp phi g) := by
  constructor
  · intro g1 g2 h
    have h' : pshNatComp psi (pshNatComp r' g1) = pshNatComp psi (pshNatComp r' g2) := by
      apply pshNat_ext
      intro a x
      have := congrArg (fun (t : PShNat A F) => t.app a (r.app a x)) h
      simp only [pshNatComp] at this ⊢
      rw [← hr]
      exact this
    have e := hb.1 _ _ h'
    apply pshNat_ext
    intro a y
    have := congrArg (fun (t : PShNat B' F) => t.app a (s'.app a y)) e
    simp only [pshNatComp, hsr'] at this
    exact this
  · intro h
    obtain ⟨G, hG⟩ := hb.2 (pshNatComp r h)
    refine ⟨pshNatComp s' G, ?_⟩
    apply pshNat_ext
    intro a x
    have := congrArg (fun (t : PShNat A' F) => t.app a (s.app a x)) hG
    simp only [pshNatComp, hsr] at this ⊢
    rw [← hs]
    exact this

/-- Maps between presheaf pushouts induced by maps of the legs (common apex `Z`). -/
def poMap {I : Cat.{0}} {Z X Y X' Y' : Presheaf I}
    (u : PShNat Z X) (v : PShNat Z Y) (u' : PShNat Z X') (v' : PShNat Z Y')
    (f : PShNat X X') (g : PShNat Y Y')
    (hf : ∀ a z, f.app a (u.app a z) = u'.app a z)
    (hg : ∀ a z, g.app a (v.app a z) = v'.app a z) :
    PShNat (pshPushout u v) (pshPushout u' v') :=
  pshPushoutDesc
    (pshNatComp f ⟨fun a x => Quot.mk _ (Sum.inl x), fun _ _ => rfl⟩)
    (pshNatComp g ⟨fun a y => Quot.mk _ (Sum.inr y), fun _ _ => rfl⟩)
    (fun a z => by
      show Quot.mk _ (Sum.inl (f.app a (u.app a z))) = Quot.mk _ (Sum.inr (g.app a (v.app a z)))
      rw [hf, hg]
      exact Quot.sound (PushoutRel.glue z))

section
variable {n : Nat} (S : GlobularCellSystem.{u} n)

theorem nu_comp {X Y Z : S.G.Obj} (f : S.G.Hom X Y) (g : S.G.Hom Y Z) (a : S.Upsilon.Obj) (x) :
    (S.nu.map g).app a ((S.nu.map f).app a x) = (S.nu.map (S.G.comp f g)).app a x :=
  (S.nu.map_comp f g a x).symm

theorem retract_pasting (i j k m : Fin (n + 1)) (hij : i.1 < j.1) (hik : i.1 < k.1)
    (hjm : j.1 ≤ m.1) (hkm : k.1 ≤ m.1) (him : i.1 < m.1) (F : Presheaf S.Upsilon)
    (hb : IsBijective (fun (g : PShNat (pastingMap S i m m him him).cod F) =>
      pshNatComp (pastingMap S i m m him him).hom g)) :
    IsBijective (fun (g : PShNat (pastingMap S i j k hij hik).cod F) =>
      pshNatComp (pastingMap S i j k hij hik).hom g) := by
  let P := S.cellPushout i j k hij hik
  let Q := S.cellPushout i m m him him
  have c1 : S.G.comp (S.tgtIncl i j hij) (S.G.comp (S.embed j m hjm) Q.inl) =
      S.G.comp (S.srcIncl i k hik) (S.G.comp (S.embed k m hkm) Q.inr) := by
    rw [← S.G.comp_assoc, ← S.G.comp_assoc, S.embed_tgt, S.embed_src]
    exact Q.comm
  have c2 : S.G.comp (S.tgtIncl i m him) (S.G.comp (S.retract j m hjm) P.inl) =
      S.G.comp (S.srcIncl i m him) (S.G.comp (S.retract k m hkm) P.inr) := by
    rw [← S.G.comp_assoc, ← S.G.comp_assoc, S.retract_tgt i j m hij hjm,
      S.retract_src i k m hik hkm]
    exact P.comm
  let d1 := P.desc _ _ c1
  let d2 := Q.desc _ _ c2
  have hd : S.G.comp d1 d2 = S.G.id P.apex := by
    have e1 := P.desc_uniq P.inl P.inr P.comm (S.G.comp d1 d2) (by
      rw [← S.G.comp_assoc, P.desc_inl, S.G.comp_assoc, Q.desc_inl, ← S.G.comp_assoc,
        S.retract_embed, S.G.id_comp]) (by
      rw [← S.G.comp_assoc, P.desc_inr, S.G.comp_assoc, Q.desc_inr, ← S.G.comp_assoc,
        S.retract_embed, S.G.id_comp])
    have e2 := P.desc_uniq P.inl P.inr P.comm (S.G.id P.apex) (S.G.comp_id _) (S.G.comp_id _)
    exact e1.trans e2.symm
  refine retract_bij (pastingMap S i j k hij hik).hom (pastingMap S i m m him him).hom
    (poMap _ _ _ _ (S.nu.map (S.embed j m hjm)) (S.nu.map (S.embed k m hkm)) ?_ ?_)
    (S.nu.map d1)
    (poMap _ _ _ _ (S.nu.map (S.retract j m hjm)) (S.nu.map (S.retract k m hkm)) ?_ ?_)
    (S.nu.map d2) ?_ ?_ ?_ ?_ hb
  · intro a z
    rw [nu_comp, S.embed_tgt]
  · intro a z
    rw [nu_comp, S.embed_src]
  · intro a z
    rw [nu_comp, S.retract_tgt i j m hij hjm]
  · intro a z
    rw [nu_comp, S.retract_src i k m hik hkm]
  · intro a x
    induction x using Quot.ind with
    | _ s =>
      cases s with
      | inl x =>
        show (S.nu.map Q.inl).app a ((S.nu.map (S.embed j m hjm)).app a x) =
          (S.nu.map d1).app a ((S.nu.map P.inl).app a x)
        rw [nu_comp, nu_comp, P.desc_inl]
      | inr y =>
        show (S.nu.map Q.inr).app a ((S.nu.map (S.embed k m hkm)).app a y) =
          (S.nu.map d1).app a ((S.nu.map P.inr).app a y)
        rw [nu_comp, nu_comp, P.desc_inr]
  · intro a x
    induction x using Quot.ind with
    | _ s =>
      cases s with
      | inl x =>
        show (S.nu.map P.inl).app a ((S.nu.map (S.retract j m hjm)).app a x) =
          (S.nu.map d2).app a ((S.nu.map Q.inl).app a x)
        rw [nu_comp, nu_comp, Q.desc_inl]
      | inr y =>
        show (S.nu.map P.inr).app a ((S.nu.map (S.retract k m hkm)).app a y) =
          (S.nu.map d2).app a ((S.nu.map Q.inr).app a y)
        rw [nu_comp, nu_comp, Q.desc_inr]
  · intro a x
    induction x using Quot.ind with
    | _ s =>
      cases s with
      | inl x =>
        show Quot.mk _ (Sum.inl ((S.nu.map (S.retract j m hjm)).app a
          ((S.nu.map (S.embed j m hjm)).app a x))) = Quot.mk _ (Sum.inl x)
        rw [nu_comp, S.retract_embed, S.nu.map_id]
      | inr y =>
        show Quot.mk _ (Sum.inr ((S.nu.map (S.retract k m hkm)).app a
          ((S.nu.map (S.embed k m hkm)).app a y))) = Quot.mk _ (Sum.inr y)
        rw [nu_comp, S.retract_embed, S.nu.map_id]
  · intro a x
    have := S.nu.map_comp d1 d2 a x
    rw [hd] at this
    exact this.symm.trans (S.nu.map_id P.apex a x)

theorem part1 (S00 : PShMor S.Upsilon → Prop) (hS : ∀ f, EqualDimPasting S f → S00 f)
    (i j k : Fin (n + 1)) (hij : i.1 < j.1) (hik : i.1 < k.1) :
    IsLocalEquiv S00 (pastingMap S i j k hij hik).hom := by
  intro F hF
  let m : Fin (n + 1) := if j.1 ≤ k.1 then k else j
  have hjm : j.1 ≤ m.1 := by
    show j.1 ≤ (if j.1 ≤ k.1 then k else j).1
    split <;> omega
  have hkm : k.1 ≤ m.1 := by
    show k.1 ≤ (if j.1 ≤ k.1 then k else j).1
    split <;> omega
  have him : i.1 < m.1 := by omega
  exact retract_pasting S i j k m hij hik hjm hkm him F
    (hF _ (hS _ ⟨i, m, him, rfl⟩))

theorem part2 (A : PShMor S.Upsilon → Prop) (F : Presheaf S.Upsilon) :
    IsLocal (fun f => A f ∨ EqualDimPasting S f) F ↔
      IsLocal (fun f => A f ∨ GeneralPasting S f) F := by
  constructor
  · intro h f hf
    rcases hf with hA | ⟨i, j, k, hij, hik, rfl⟩
    · exact h f (Or.inl hA)
    · let m : Fin (n + 1) := if j.1 ≤ k.1 then k else j
      have hjm : j.1 ≤ m.1 := by
        show j.1 ≤ (if j.1 ≤ k.1 then k else j).1
        split <;> omega
      have hkm : k.1 ≤ m.1 := by
        show k.1 ≤ (if j.1 ≤ k.1 then k else j).1
        split <;> omega
      have him : i.1 < m.1 := by omega
      exact retract_pasting S i j k m hij hik hjm hkm him F
        (h _ (Or.inr ⟨i, m, him, rfl⟩))
  · intro h f hf
    rcases hf with hA | ⟨i, m, him, rfl⟩
    · exact h f (Or.inl hA)
    · exact h _ (Or.inr ⟨i, m, m, him, him, rfl⟩)

end

end OMA.mo_507760_proof
namespace OMA.mo_507760_proof
open OMA.S_mo_507760

/-! ### Part 3: discrete gaunt 2-categories -/

def disc (T : Type) : PosetCat where
  Obj := T
  Hom x y := PLift (x = y)
  id1 _ := ⟨rfl⟩
  comp1 f g := ⟨f.down.trans g.down⟩
  id1_comp1 _ := rfl
  comp1_id1 _ := rfl
  comp1_assoc _ _ _ := rfl
  le2 _ _ := True
  le2_refl _ := trivial
  le2_trans _ _ := trivial
  le2_antisymm {_ _ f g} _ _ := by cases f; cases g; rfl
  comp1_mono _ _ := trivial

def dOut {T : Type} {W : PosetCat} (o : T → W.Obj) : PosetFunctor (disc T) W where
  obj := o
  map1 {x _} f := cast (congrArg (fun z => W.Hom (o x) (o z)) f.down) (W.id1 (o x))
  map1_id _ := rfl
  map1_comp f g := by
    obtain ⟨hf⟩ := f
    obtain ⟨hg⟩ := g
    subst hf
    subst hg
    exact (W.id1_comp1 _).symm
  map2 {_ _ f g} _ := by
    obtain ⟨hf⟩ := f
    obtain ⟨hg⟩ := g
    exact W.le2_refl _

theorem disc_ext {T : Type} {W : PosetCat} (F G : PosetFunctor (disc T) W)
    (h : ∀ x, F.obj x = G.obj x) : F = G := by
  cases F with
  | mk o1 m1 i1 c1 p1 =>
    cases G with
    | mk o2 m2 i2 c2 p2 =>
      have ho : o1 = o2 := funext h
      subst ho
      have hm : @m1 = @m2 := by
        funext x y f
        obtain ⟨hf⟩ := f
        subst hf
        exact (i1 x).trans (i2 x).symm
      subst hm
      rfl

inductive Three where
  | a | b | c

def inlF : Bool → Three
  | false => Three.a
  | true => Three.b

def inrF : Bool → Three
  | false => Three.b
  | true => Three.c

def CT : Nat → Type
  | 0 => Unit
  | _ + 1 => Bool

def srcF : (a b : Nat) → CT a → CT b
  | 0, 0, x => x
  | 0, _ + 1, _ => false
  | _ + 1, 0, _ => ()
  | _ + 1, _ + 1, x => x

def tgtF : (a b : Nat) → CT a → CT b
  | 0, 0, x => x
  | 0, _ + 1, _ => true
  | _ + 1, 0, _ => ()
  | _ + 1, _ + 1, x => x

def retF : (a b : Nat) → CT b → CT a
  | 0, _, _ => ()
  | _ + 1, 0, _ => false
  | _ + 1, _ + 1, x => x

def cellC (i : Fin 3) : PosetCat := disc (CT i.1)

def glueDesc {W : PosetCat} (p q : PosetFunctor (disc Bool) W) : PosetFunctor (disc Three) W :=
  dOut (fun z => match z with
    | Three.a => p.obj false
    | Three.b => p.obj true
    | Three.c => q.obj true)

def gluePO : PushoutIn posetCatCat (X := disc Bool) (Y := disc Bool) (Z := disc Unit)
    (dOut (W := disc Bool) (fun _ => true)) (dOut (W := disc Bool) (fun _ => false)) where
  apex := disc Three
  inl := dOut (W := disc Three) inlF
  inr := dOut (W := disc Three) inrF
  comm := disc_ext _ _ (fun _ => rfl)
  desc p q _ := glueDesc p q
  desc_inl p q _ := disc_ext _ _ (fun x => by cases x <;> rfl)
  desc_inr p q h := disc_ext _ _ (fun x => by
    cases x
    · exact (congrArg (fun F : PosetFunctor (disc Unit) _ => F.obj ()) h)
    · rfl)
  desc_uniq p q h k hk1 hk2 := disc_ext _ _ (fun z => by
    cases z
    · exact congrArg (fun F : PosetFunctor (disc Bool) _ => F.obj false) hk1
    · exact congrArg (fun F : PosetFunctor (disc Bool) _ => F.obj true) hk1
    · exact congrArg (fun F : PosetFunctor (disc Bool) _ => F.obj true) hk2)

def trivPO : PushoutIn posetCatCat (X := disc Bool) (Y := disc Bool) (Z := disc Bool)
    (dOut (W := disc Bool) (fun x => x)) (dOut (W := disc Bool) (fun x => x)) where
  apex := disc Bool
  inl := dOut (W := disc Bool) (fun x => x)
  inr := dOut (W := disc Bool) (fun x => x)
  comm := rfl
  desc p _ _ := p
  desc_inl p _ _ := disc_ext _ _ (fun _ => rfl)
  desc_inr p q h := disc_ext _ _ (fun x => by
    have := congrArg (fun F : PosetFunctor (disc Bool) _ => F.obj x) h
    exact this)
  desc_uniq p q h k hk1 _ := disc_ext _ _ (fun x => by
    have := congrArg (fun F : PosetFunctor (disc Bool) _ => F.obj x) hk1
    exact this)

end OMA.mo_507760_proof
namespace OMA.mo_507760_proof
open OMA.S_mo_507760

def cellPO (i j k : Fin 3) (hij : i.1 < j.1) (hik : i.1 < k.1) :
    PushoutIn posetCatCat (dOut (W := cellC j) (tgtF i.1 j.1))
      (dOut (W := cellC k) (srcF i.1 k.1)) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain ⟨k, hk⟩ := k
  have hij' : i < j := hij
  have hik' : i < k := hik
  rcases i with _ | _ | i
  · rcases j with _ | j
    · exact absurd hij' (by omega)
    rcases k with _ | k
    · exact absurd hik' (by omega)
    exact gluePO
  · rcases j with _ | _ | _ | j
    · exact absurd hij' (by omega)
    · exact absurd hij' (by omega)
    rotate_left
    · exact absurd hj (by omega)
    rcases k with _ | _ | _ | k
    · exact absurd hik' (by omega)
    · exact absurd hik' (by omega)
    rotate_left
    · exact absurd hk (by omega)
    exact trivPO
  · exact absurd hi (by omega)

def unitCat : Cat.{0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def pairNerve : NerveFunctor posetCatCat unitCat where
  obj X :=
    { obj := fun _ => X.Obj × X.Obj
      map := fun _ x => x
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  map F := { app := fun _ p => (F.obj p.1, F.obj p.2), natural := fun _ _ => rfl }
  map_id _ _ _ := rfl
  map_comp _ _ _ _ := rfl

def sys : GlobularCellSystem.{1} 2 where
  G := posetCatCat
  Upsilon := unitCat
  nu := pairNerve
  cell := cellC
  srcIncl i k _ := dOut (W := cellC k) (srcF i.1 k.1)
  tgtIncl i k _ := dOut (W := cellC k) (tgtF i.1 k.1)
  embed a b _ := dOut (W := cellC b) (srcF a.1 b.1)
  retract a b _ := dOut (W := cellC a) (retF a.1 b.1)
  retract_embed a b hab := by
    apply disc_ext
    intro x
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have hab' : a ≤ b := hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · rfl
    · exact absurd hab' (by omega)
    · rfl
  embed_src i a b hia hab := by
    apply disc_ext
    intro x
    obtain ⟨i, hi⟩ := i
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have hia' : i < a := hia
    have hab' : a ≤ b := hab
    rcases i with _ | i <;> rcases a with _ | a <;> rcases b with _ | b <;>
      first | rfl | exact absurd hia' (by omega) | exact absurd hab' (by omega)
  embed_tgt i a b hia hab := by
    apply disc_ext
    intro x
    obtain ⟨i, hi⟩ := i
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have hia' : i < a := hia
    have hab' : a ≤ b := hab
    rcases i with _ | i <;> rcases a with _ | a <;> rcases b with _ | b <;>
      first | rfl | exact absurd hia' (by omega) | exact absurd hab' (by omega)
  retract_src i a b hia hab := by
    apply disc_ext
    intro x
    obtain ⟨i, hi⟩ := i
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have hia' : i < a := hia
    have hab' : a ≤ b := hab
    rcases i with _ | i <;> rcases a with _ | a <;> rcases b with _ | b <;>
      first | rfl | exact absurd hia' (by omega) | exact absurd hab' (by omega)
  retract_tgt i a b hia hab := by
    apply disc_ext
    intro x
    obtain ⟨i, hi⟩ := i
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have hia' : i < a := hia
    have hab' : a ≤ b := hab
    rcases i with _ | i <;> rcases a with _ | a <;> rcases b with _ | b <;>
      first | rfl | exact absurd hia' (by omega) | exact absurd hab' (by omega)
  cellPushout i j k hij hik := cellPO i j k hij hik

theorem sys_not_surj :
    ¬ IsSurjAt
      (pastingMap sys ⟨0, Nat.zero_lt_succ 2⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
        Nat.zero_lt_one Nat.zero_lt_two).hom () := by
  intro h
  obtain ⟨x, hx⟩ := h (Three.a, Three.c)
  induction x using Quot.ind with
  | _ s =>
    cases s with
    | inl p =>
      obtain ⟨p1, p2⟩ := p
      have := congrArg Prod.snd hx
      revert this
      cases p2 <;> exact fun h => Three.noConfusion h
    | inr p =>
      obtain ⟨p1, p2⟩ := p
      have := congrArg Prod.fst hx
      revert this
      cases p1 <;> exact fun h => Three.noConfusion h

end OMA.mo_507760_proof

open OMA.S_mo_507760 OMA.mo_507760_proof in
theorem OMA.solution : type_of% @OMA.S_mo_507760.main := by
  refine ⟨fun n S S00 hS i j k hij hik => part1 S S00 hS i j k hij hik,
    fun n S A F => part2 S A F, ⟨sys, (), rfl, sys_not_surj, fun S00 hS => ?_⟩⟩
  exact part1 sys S00 hS _ _ _ _ _
