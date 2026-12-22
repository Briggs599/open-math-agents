import OMAStatements.S_mo_507013
/-! Own proof of mo-507013 (lane D220). -/
namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

theorem hom_eq {A B : AbGroup} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  (abHom_ext h).down

theorem iso_of_inv {A B : AbGroup} (f : AbHom A B) (g : AbHom B A)
    (h1 : ∀ x, g.toFun (f.toFun x) = x) (h2 : ∀ y, f.toFun (g.toFun y) = y) : IsAbIso f :=
  ⟨g, hom_eq h1, hom_eq h2⟩

theorem iso_comp {A B C : AbGroup} {f : AbHom A B} {g : AbHom B C} (hf : IsAbIso f) (hg : IsAbIso g) :
    IsAbIso (AbHom.comp g f) := by
  obtain ⟨f', hf1, hf2⟩ := hf
  obtain ⟨g', hg1, hg2⟩ := hg
  refine iso_of_inv _ (AbHom.comp f' g') (fun x => ?_) (fun y => ?_)
  · show f'.toFun (g'.toFun (g.toFun (f.toFun x))) = x
    have e1 := congrArg (fun m => m.toFun (f.toFun x)) hg1
    have e2 := congrArg (fun m => m.toFun x) hf1
    simp only [AbHom.comp, AbHom.id] at e1 e2
    rw [e1, e2]
  · show g.toFun (f.toFun (f'.toFun (g'.toFun y))) = y
    have e1 := congrArg (fun m => m.toFun (g'.toFun y)) hf2
    have e2 := congrArg (fun m => m.toFun y) hg2
    simp only [AbHom.comp, AbHom.id] at e1 e2
    rw [e1, e2]

theorem iso_inv_left {A B : AbGroup} {f : AbHom A B} {g : AbHom B A} (h : AbHom.comp g f = AbHom.id A) (x) :
    g.toFun (f.toFun x) = x := congrArg (fun m => m.toFun x) h

theorem iso_symm {A B : AbGroup} {f : AbHom A B} (hf : IsAbIso f) : ∃ g : AbHom B A, IsAbIso g ∧
    (∀ x, g.toFun (f.toFun x) = x) ∧ (∀ y, f.toFun (g.toFun y) = y) := by
  obtain ⟨g, h1, h2⟩ := hf
  exact ⟨g, ⟨f, h2, h1⟩, iso_inv_left h1, iso_inv_left h2⟩

theorem abIso_trans {A B C : AbGroup} (h1 : AbIso A B) (h2 : AbIso B C) : AbIso A C := by
  obtain ⟨f, hf⟩ := h1; obtain ⟨g, hg⟩ := h2; exact ⟨_, iso_comp hf hg⟩
theorem abIso_symm {A B : AbGroup} (h : AbIso A B) : AbIso B A := by
  obtain ⟨f, hf⟩ := h; obtain ⟨g, hg, _, _⟩ := iso_symm hf; exact ⟨g, hg⟩

/-! Part 1 -/
section P1
variable {X : TopSpace} (P : PSh X)

theorem sheafify_isSheaf : IsSheaf (sheafify P) := by
  intro U ι V hVU hcov
  refine ⟨fun s₁ s₂ h => ?_, fun fam hfam => ?_⟩
  · apply Subtype.ext; funext x hx
    obtain ⟨i, hi⟩ := hcov x hx
    have := congrArg (fun s => s.1 x hi) (h i)
    exact this
  · classical
    let pick : ∀ x, X.mem x U → { i // X.mem x (V i) } := fun x hx =>
      ⟨Classical.choose (hcov x hx), Classical.choose_spec (hcov x hx)⟩
    have compat : ∀ i j x (hi : X.mem x (V i)) (hj : X.mem x (V j)),
        (fam i).1 x hi = (fam j).1 x hj := by
      intro i j x hi hj
      have hij : X.mem x (X.inter (V i) (V j)) := (X.mem_inter x (V i) (V j)).2 ⟨hi, hj⟩
      have := congrArg (fun s => s.1 x hij) (hfam i j)
      exact this
    refine ⟨⟨fun x hx => (fam (pick x hx).1).1 x (pick x hx).2, fun x hx => ?_⟩, fun i => ?_⟩
    · obtain ⟨W, hWV, hxW, t, ht⟩ := (fam (pick x hx).1).2 x (pick x hx).2
      refine ⟨W, fun y hy => hVU _ y (hWV y hy), hxW, t, fun y hyW => ?_⟩
      rw [← ht y hyW]
      exact compat _ _ y _ _
    · apply Subtype.ext; funext x hx
      exact compat _ _ x _ _

/-- evaluation of a germ of a sheafified section at the point -/
def evStalk (x : X.Pt) : AbHom (stalk (sheafify P) x) (stalk P x) where
  toFun := Quot.lift (fun p => p.2.1 x p.1.2) (by
    intro p q ⟨k, h1, h2, h⟩
    have := congrArg (fun s => s.1 x k.2) h
    exact this)
  map_zero := rfl
  map_add := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    rfl
  map_neg := fun a => by
    induction a using Quot.ind with | _ p =>
    rfl

theorem stalkUnit_iso (x : X.Pt) : IsAbIso (stalkMap (sheafifyUnit P) x) := by
  refine iso_of_inv _ (evStalk P x) (fun g => ?_) (fun g => ?_)
  · induction g using Quot.ind with | _ p => rfl
  · induction g using Quot.ind with | _ p =>
    obtain ⟨⟨U, hU⟩, s⟩ := p
    obtain ⟨V, hVU, hxV, t, ht⟩ := s.2 x hU
    show (stalkMap (sheafifyUnit P) x).toFun (s.1 x hU) = _
    rw [show s.1 x hU = (stalkIn P x V hxV).toFun t from ht x hxV]
    apply Quot.sound
    refine ⟨⟨V, hxV⟩, fun _ h => h, hVU, ?_⟩
    apply Subtype.ext; funext y hy
    show (stalkIn P y V _).toFun t = s.1 y _
    exact (ht y hy).symm
end P1

theorem part1 : ∀ (X : TopSpace) (P : PSh X),
    IsSheaf (sheafify P) ∧ ∀ x : X.Pt, IsAbIso (stalkMap (sheafifyUnit P) x) :=
  fun _ P => ⟨sheafify_isSheaf P, stalkUnit_iso P⟩

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

theorem colimRel_equiv (D : DirSystem) : Equivalence (ColimRel D) := by
  refine ⟨fun p => ⟨p.1, D.le_refl _, D.le_refl _, rfl⟩, fun ⟨k, h1, h2, h⟩ => ⟨k, h2, h1, h.symm⟩, ?_⟩
  intro p q r ⟨k1, a1, b1, e1⟩ ⟨k2, a2, b2, e2⟩
  let m := D.join k1 k2
  have l1 : D.le k1 m := D.le_join_left _ _
  have l2 : D.le k2 m := D.le_join_right _ _
  refine ⟨m, D.le_trans a1 l1, D.le_trans b2 l2, ?_⟩
  rw [D.map_comp a1 l1, e1, ← D.map_comp b1 l1, D.map_comp a2 l2, e2, ← D.map_comp b2 l2]

theorem colim_exact {D : DirSystem} {p q : Σ i : D.Idx, (D.obj i).Carrier}
    (h : (Quot.mk (ColimRel D) p : (Colim D).Carrier) = Quot.mk _ q) : ColimRel D p q :=
  Quotient.exact (s := ⟨ColimRel D, colimRel_equiv D⟩) h

theorem iso_of_square {A B C D : AbGroup} (m : AbHom A B) (c1 : AbHom A C) (c2 : AbHom B D)
    (k : AbHom C D) (h1 : IsAbIso c1) (h2 : IsAbIso c2) (hk : IsAbIso k)
    (sq : ∀ x, c2.toFun (m.toFun x) = k.toFun (c1.toFun x)) : IsAbIso m := by
  obtain ⟨c1', _, c1a, c1b⟩ := iso_symm h1
  obtain ⟨c2', _, c2a, c2b⟩ := iso_symm h2
  obtain ⟨k', _, ka, kb⟩ := iso_symm hk
  refine iso_of_inv m (AbHom.comp c1' (AbHom.comp k' c2)) (fun x => ?_) (fun y => ?_)
  · show c1'.toFun (k'.toFun (c2.toFun (m.toFun x))) = x
    rw [sq, ka, c1a]
  · show m.toFun (c1'.toFun (k'.toFun (c2.toFun y))) = y
    have : c2.toFun (m.toFun (c1'.toFun (k'.toFun (c2.toFun y)))) = c2.toFun y := by
      rw [sq, c1b, kb]
    have := congrArg c2'.toFun this
    rwa [c2a, c2a] at this

theorem functor_iso (G : AbFunctor) {A B : AbGroup} {f : AbHom A B} (hf : IsAbIso f) : IsAbIso (G.map f) := by
  obtain ⟨g, h1, h2⟩ := hf
  refine iso_of_inv _ (G.map g) (fun x => ?_) (fun y => ?_)
  · rw [← G.map_comp, h1, G.map_id]
  · rw [← G.map_comp, h2, G.map_id]

section SM
variable {X : TopSpace} {A B : PSh X}

theorem stalkMap_germ (f : PShHom A B) (x : X.Pt) (U : X.Open) (hx : X.mem x U) (a : (A.sec U).Carrier) :
    (stalkMap f x).toFun ((stalkIn A x U hx).toFun a) = (stalkIn B x U hx).toFun ((f.app U).toFun a) := rfl

/-- a stalkwise isomorphism induces an isomorphism of sheafifications -/
theorem sheafifyMap_iso (f : PShHom A B) (hf : ∀ x, IsAbIso (stalkMap f x)) :
    IsPShIso (sheafifyMap f) := by
  classical
  intro U
  let g : ∀ x, AbHom (stalk B x) (stalk A x) := fun x => Classical.choose (hf x)
  have g1 : ∀ x a, (g x).toFun ((stalkMap f x).toFun a) = a := fun x a =>
    iso_inv_left (Classical.choose_spec (hf x)).1 a
  have g2 : ∀ x b, (stalkMap f x).toFun ((g x).toFun b) = b := fun x b =>
    iso_inv_left (Classical.choose_spec (hf x)).2 b
  let inv : AbHom ((sheafify B).sec U) ((sheafify A).sec U) :=
    { toFun := fun s => ⟨fun x hx => (g x).toFun (s.1 x hx), fun x hx => by
        obtain ⟨V, hVU, hxV, t, ht⟩ := s.2 x hx
        obtain ⟨⟨⟨W, hxW⟩, a⟩, hrep⟩ := Quot.exists_rep ((g x).toFun ((stalkIn B x V hxV).toFun t))
        have e : (stalkMap f x).toFun (Quot.mk _ ⟨⟨W, hxW⟩, a⟩) = (stalkIn B x V hxV).toFun t := by
          rw [hrep, g2]
        obtain ⟨⟨K, hxK⟩, hKW, hKV, hK⟩ := colim_exact e
        refine ⟨K, fun y hy => hVU y (hKV y hy), hxK, (A.res hKW).toFun a, fun y hyK => ?_⟩
        have hs : s.1 y (hVU y (hKV y hyK)) = (stalkIn B y K hyK).toFun ((B.res hKV).toFun t) := by
          rw [ht y (hKV y hyK)]; exact (stalkIn_res B hKV y hyK t).down
        show (g y).toFun (s.1 y (hVU y (hKV y hyK))) = _
        rw [hs]
        have hK' : (f.app K).toFun ((A.res hKW).toFun a) = (B.res hKV).toFun t := by
          exact (f.nat hKW a).symm.trans hK
        rw [← hK', ← stalkMap_germ, g1]⟩
      map_zero := Subtype.ext (funext fun x => funext fun hx => (g x).map_zero)
      map_add := fun s₁ s₂ => Subtype.ext (funext fun x => funext fun hx => (g x).map_add _ _)
      map_neg := fun s => Subtype.ext (funext fun x => funext fun hx => (g x).map_neg _) }
  refine iso_of_inv _ inv (fun s => ?_) (fun s => ?_)
  · apply Subtype.ext; funext x hx; exact g1 x _
  · apply Subtype.ext; funext x hx; exact g2 x _
end SM

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

section P2
variable (G : AbFunctor) {X : TopSpace} (P : PSh X)

theorem stalk_preExt_iso (hG : PreservesFilteredColims G) (x : X.Pt) :
    IsAbIso (colimComp G (nbhdDirSystem P x)) := hG _

theorem part2a (hG : PreservesFilteredColims G) (x : X.Pt) :
    AbIso (stalk (shExt G P) x) (G.obj (stalk P x)) := by
  have h1 : AbIso (stalk (preExt G P) x) (stalk (shExt G P) x) :=
    ⟨_, stalkUnit_iso (preExt G P) x⟩
  have h2 : AbIso (stalk (preExt G P) x) (G.obj (stalk P x)) :=
    ⟨colimComp G (nbhdDirSystem P x), hG _⟩
  exact abIso_trans (abIso_symm h1) h2

theorem part2b (hG : PreservesFilteredColims G) : IsPShIso (sheafifyComp G P) := by
  apply sheafifyMap_iso
  intro x
  refine iso_of_square (stalkMap (preExtMap G (sheafifyUnit P)) x)
    (colimComp G (nbhdDirSystem P x)) (colimComp G (nbhdDirSystem (sheafify P) x))
    (G.map (stalkMap (sheafifyUnit P) x)) (hG _) (hG _)
    (functor_iso G (stalkUnit_iso P x)) (fun g => ?_)
  induction g using Quot.ind with | _ p =>
  obtain ⟨⟨U, hU⟩, a⟩ := p
  show (G.map (colimIn (nbhdDirSystem (sheafify P) x) ⟨U, hU⟩)).toFun
      ((G.map ((sheafifyUnit P).app U)).toFun a) =
    (G.map (stalkMap (sheafifyUnit P) x)).toFun ((G.map (colimIn (nbhdDirSystem P x) ⟨U, hU⟩)).toFun a)
  have e : AbHom.comp (colimIn (nbhdDirSystem (sheafify P) x) ⟨U, hU⟩) ((sheafifyUnit P).app U) =
      AbHom.comp (stalkMap (sheafifyUnit P) x) (colimIn (nbhdDirSystem P x) ⟨U, hU⟩) := hom_eq (fun _ => rfl)
  exact (G.map_comp _ _ a).symm.trans ((congrArg (fun m => (G.map m).toFun a) e).trans (G.map_comp _ _ a))
end P2

theorem part2 : ∀ (G : AbFunctor), PreservesFilteredColims G →
    ∀ (X : TopSpace) (P : PSh X),
      (∀ x : X.Pt, AbIso (stalk (shExt G P) x) (G.obj (stalk P x))) ∧
      IsPShIso (sheafifyComp G P) :=
  fun G hG _ P => ⟨part2a G P hG, part2b G P hG⟩

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

section G
variable {A B : AbGroup}

theorem ab_add_cancel (A : AbGroup) {x y z : A.Carrier} (h : A.add x y = A.add x z) : y = z := by
  have := congrArg (A.add (A.neg x)) h
  rwa [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at this

theorem hom_inj_of_ker (f : AbHom A B) (h : ∀ x, f.toFun x = B.zero → x = A.zero) :
    ∀ x y, f.toFun x = f.toFun y → x = y := by
  intro x y hxy
  have h1 : f.toFun (A.add x (A.neg y)) = B.zero := by
    rw [f.map_add, f.map_neg, hxy, B.add_comm, B.add_left_neg]
  have := h _ h1
  have h2 : A.add (A.add x (A.neg y)) y = A.add A.zero y := by rw [this]
  rwa [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h2

theorem iso_of_bij (f : AbHom A B) (hinj : ∀ x y, f.toFun x = f.toFun y → x = y)
    (hsurj : ∀ y, ∃ x, f.toFun x = y) : IsAbIso f := by
  classical
  let g : B.Carrier → A.Carrier := fun y => Classical.choose (hsurj y)
  have hg : ∀ y, f.toFun (g y) = y := fun y => Classical.choose_spec (hsurj y)
  refine iso_of_inv f ⟨g, hinj _ _ (by rw [hg, f.map_zero]), fun y z => hinj _ _ (by rw [hg, f.map_add, hg, hg]),
    fun y => hinj _ _ (by rw [hg, f.map_neg, hg])⟩ (fun x => hinj _ _ (hg _)) hg
end G

/-! congruence closure of a congruence is itself -/
theorem abCong_of {G : AbGroup} {R : G.Carrier → G.Carrier → Prop}
    (hrefl : ∀ x, R x x) (hsymm : ∀ x y, R x y → R y x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hadd : ∀ x₁ x₂ y₁ y₂, R x₁ x₂ → R y₁ y₂ → R (G.add x₁ y₁) (G.add x₂ y₂))
    (hneg : ∀ x y, R x y → R (G.neg x) (G.neg y)) {x y : G.Carrier} (h : AbCong G R x y) : R x y := by
  induction h with
  | rel h => exact h
  | refl x => exact hrefl x
  | symm _ ih => exact hsymm _ _ ih
  | trans _ _ ih1 ih2 => exact htrans _ _ _ ih1 ih2
  | add_congr _ _ ih1 ih2 => exact hadd _ _ _ _ ih1 ih2
  | neg_congr _ ih => exact hneg _ _ ih

theorem abQuot_exact {G : AbGroup} {R : G.Carrier → G.Carrier → Prop}
    (hrefl : ∀ x, R x x) (hsymm : ∀ x y, R x y → R y x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hadd : ∀ x₁ x₂ y₁ y₂, R x₁ x₂ → R y₁ y₂ → R (G.add x₁ y₁) (G.add x₂ y₂))
    (hneg : ∀ x y, R x y → R (G.neg x) (G.neg y)) {x y : G.Carrier}
    (h : (Quot.mk (AbCong G R) x : (AbQuot G R).Carrier) = Quot.mk _ y) : R x y := by
  have eq : Equivalence (AbCong G R) := ⟨AbCong.refl, AbCong.symm, AbCong.trans⟩
  exact abCong_of hrefl hsymm htrans hadd hneg (Quotient.exact (s := ⟨AbCong G R, eq⟩) h)

/-! group lemmas -/
theorem ab_add4 (A : AbGroup) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]
theorem ab_neg_add (A : AbGroup) (x y : A.Carrier) : A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply ab_add_cancel A (x := A.add x y)
  rw [A.add_comm (A.add x y) (A.neg (A.add x y)), A.add_left_neg, ab_add4, A.add_comm x, A.add_left_neg,
    A.add_comm y, A.add_left_neg, A.zero_add]
theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero; rwa [A.add_zero] at h

/-! BoundaryRel is a congruence -/
section BR
variable (C : ChainCx) (n : Nat)

theorem br_refl (z : (Cycles C n).Carrier) : BoundaryRel C n z z :=
  ⟨(C.obj (n + 1)).zero, by rw [(C.d n).map_zero, (C.obj n).add_zero]⟩
theorem br_symm (z₁ z₂ : (Cycles C n).Carrier) (h : BoundaryRel C n z₁ z₂) : BoundaryRel C n z₂ z₁ := by
  obtain ⟨w, hw⟩ := h
  refine ⟨(C.obj (n + 1)).neg w, ?_⟩
  rw [hw, (C.d n).map_neg, (C.obj n).add_assoc, (C.obj n).add_comm ((C.d n).toFun w), (C.obj n).add_left_neg,
    (C.obj n).add_zero]
theorem br_trans (z₁ z₂ z₃ : (Cycles C n).Carrier) (h1 : BoundaryRel C n z₁ z₂) (h2 : BoundaryRel C n z₂ z₃) :
    BoundaryRel C n z₁ z₃ := by
  obtain ⟨w₁, hw₁⟩ := h1; obtain ⟨w₂, hw₂⟩ := h2
  refine ⟨(C.obj (n + 1)).add w₂ w₁, ?_⟩
  rw [hw₁, hw₂, (C.d n).map_add, (C.obj n).add_assoc]
theorem br_add (x₁ x₂ y₁ y₂ : (Cycles C n).Carrier) (h1 : BoundaryRel C n x₁ x₂) (h2 : BoundaryRel C n y₁ y₂) :
    BoundaryRel C n ((Cycles C n).add x₁ y₁) ((Cycles C n).add x₂ y₂) := by
  obtain ⟨w₁, hw₁⟩ := h1; obtain ⟨w₂, hw₂⟩ := h2
  refine ⟨(C.obj (n + 1)).add w₁ w₂, ?_⟩
  rw [(cycleIncl C n).map_add, (cycleIncl C n).map_add, hw₁, hw₂, (C.d n).map_add, ab_add4]
theorem br_neg (x y : (Cycles C n).Carrier) (h : BoundaryRel C n x y) :
    BoundaryRel C n ((Cycles C n).neg x) ((Cycles C n).neg y) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨(C.obj (n + 1)).neg w, ?_⟩
  rw [(cycleIncl C n).map_neg, (cycleIncl C n).map_neg, hw, (C.d n).map_neg, ab_neg_add]

theorem hom_exact {z₁ z₂ : (Cycles C n).Carrier}
    (h : (Quot.mk _ z₁ : (Homology C n).Carrier) = Quot.mk _ z₂) : BoundaryRel C n z₁ z₂ :=
  abQuot_exact (br_refl C n) (br_symm C n) (br_trans C n) (br_add C n) (br_neg C n) h
end BR

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

structure CxMap (C D : ChainCx) where
  f : ∀ n, AbHom (C.obj n) (D.obj n)
  comm : ∀ n x, (D.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((C.d n).toFun x)

section CM
variable {C D : ChainCx} (φ : CxMap C D)

def cycMap : ∀ n, AbHom (Cycles C n) (Cycles D n)
  | 0 => φ.f 0
  | n + 1 =>
    { toFun := fun z => ⟨(φ.f (n + 1)).toFun z.1, by rw [φ.comm, z.2, (φ.f n).map_zero]⟩
      map_zero := Subtype.ext (φ.f (n + 1)).map_zero
      map_add := fun a b => Subtype.ext ((φ.f (n + 1)).map_add a.1 b.1)
      map_neg := fun a => Subtype.ext ((φ.f (n + 1)).map_neg a.1) }

theorem cycMap_incl (n : Nat) (z : (Cycles C n).Carrier) :
    (cycleIncl D n).toFun ((cycMap φ n).toFun z) = (φ.f n).toFun ((cycleIncl C n).toFun z) := by
  cases n <;> rfl

def homMap (n : Nat) : AbHom (Homology C n) (Homology D n) :=
  abQuotLift (AbHom.comp (abQuotMk _ _) (cycMap φ n)) (by
    intro z₁ z₂ ⟨w, hw⟩
    apply Quot.sound
    apply AbCong.rel
    refine ⟨(φ.f (n + 1)).toFun w, ?_⟩
    rw [cycMap_incl, cycMap_incl, hw, (φ.f n).map_add, φ.comm])

theorem homMap_mk (n : Nat) (z : (Cycles C n).Carrier) :
    (homMap φ n).toFun (Quot.mk _ z) = Quot.mk _ ((cycMap φ n).toFun z) := rfl
end CM

theorem cycle_ext {C : ChainCx} (n : Nat) {z₁ z₂ : (Cycles C n).Carrier}
    (h : (cycleIncl C n).toFun z₁ = (cycleIncl C n).toFun z₂) : z₁ = z₂ := by
  cases n with
  | zero => exact h
  | succ k => exact Subtype.ext h

theorem homMap_comp_id {C D : ChainCx} (φ : CxMap C D) (ψ : CxMap D C)
    (h : ∀ n x, (ψ.f n).toFun ((φ.f n).toFun x) = x) (n : Nat) (y : (Homology C n).Carrier) :
    (homMap ψ n).toFun ((homMap φ n).toFun y) = y := by
  induction y using Quot.ind with | _ z =>
  show Quot.mk _ ((cycMap ψ n).toFun ((cycMap φ n).toFun z)) = Quot.mk _ z
  congr 1
  apply cycle_ext n
  rw [cycMap_incl, cycMap_incl, h]

/-- degreewise isomorphisms commuting with differentials give homology isomorphisms -/
theorem homology_iso_of_cx {C D : ChainCx} (φ : CxMap C D) (hφ : ∀ n, IsAbIso (φ.f n)) (n : Nat) :
    AbIso (Homology C n) (Homology D n) := by
  classical
  let g : ∀ k, AbHom (D.obj k) (C.obj k) := fun k => Classical.choose (hφ k)
  have g1 : ∀ k x, (g k).toFun ((φ.f k).toFun x) = x := fun k x => iso_inv_left (Classical.choose_spec (hφ k)).1 x
  have g2 : ∀ k y, (φ.f k).toFun ((g k).toFun y) = y := fun k y => iso_inv_left (Classical.choose_spec (hφ k)).2 y
  let ψ : CxMap D C := ⟨g, fun k y => by
    have : (φ.f k).toFun ((C.d k).toFun ((g (k + 1)).toFun y)) = (φ.f k).toFun ((g k).toFun ((D.d k).toFun y)) := by
      rw [← φ.comm, g2, g2]
    have := congrArg (g k).toFun this
    rwa [g1, g1] at this⟩
  exact ⟨homMap φ n, iso_of_inv _ (homMap ψ n) (homMap_comp_id φ ψ g1 n) (homMap_comp_id ψ φ g2 n)⟩

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

section SH
variable {X : TopSpace} (C : PShChainCx X) (x : X.Pt) (n : Nat)

def germCx (U : X.Open) (hU : X.mem x U) : CxMap (C.eval U) (stalkCx C x) :=
  ⟨fun k => stalkIn (C.obj k) x U hU, fun _ _ => rfl⟩

theorem colim_zero_of (D : DirSystem) (i : D.Idx) :
    (Quot.mk (ColimRel D) ⟨i, (D.obj i).zero⟩ : (Colim D).Carrier) = (Colim D).zero :=
  (colimIn D i).map_zero

theorem hm_res (U K : X.Open) (hKU : X.le K U) (hxK : X.mem x K) (hxU : X.mem x U)
    (h : (Homology (C.eval U) n).Carrier) :
    (homMap (germCx C x U hxU) n).toFun h =
    (homMap (germCx C x K hxK) n).toFun (((homologyPSh C n).res hKU).toFun h) := by
  induction h using Quot.ind with | _ z =>
  cases n with
  | zero =>
    show (Quot.mk _ ((stalkIn (C.obj 0) x U hxU).toFun z) : (Homology (stalkCx C x) 0).Carrier) =
      Quot.mk _ ((stalkIn (C.obj 0) x K hxK).toFun (((C.obj 0).res hKU).toFun z))
    exact congrArg (Quot.mk _) (stalkIn_res (C.obj 0) hKU x hxK z).down
  | succ k =>
    show (Quot.mk _ ((cycMap (germCx C x U hxU) (k + 1)).toFun z) : (Homology (stalkCx C x) (k + 1)).Carrier) =
      Quot.mk _ ((cycMap (germCx C x K hxK) (k + 1)).toFun ⟨((C.obj (k + 1)).res hKU).toFun z.1, _⟩)
    congr 1
    apply Subtype.ext
    exact (stalkIn_res (C.obj (k + 1)) hKU x hxK z.1).down

def stalkHom : AbHom (stalk (homologyPSh C n) x) (Homology (stalkCx C x) n) where
  toFun := Quot.lift (fun p => (homMap (germCx C x p.1.1 p.1.2) n).toFun p.2) (by
    intro ⟨⟨U, hU⟩, a⟩ ⟨⟨V, hV⟩, b⟩ ⟨⟨K, hK⟩, h1, h2, h⟩
    exact (hm_res C x n U K h1 hK hU a).trans ((congrArg _ h).trans (hm_res C x n V K h2 hK hV b).symm))
  map_zero := (homMap (germCx C x X.top (X.mem_top x)) n).map_zero
  map_add := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    obtain ⟨⟨U, hU⟩, a⟩ := p
    obtain ⟨⟨V, hV⟩, b⟩ := q
    have hW : X.mem x (X.inter U V) := (X.mem_inter x U V).2 ⟨hU, hV⟩
    have hWU : X.le (X.inter U V) U := fun y hy => ((X.mem_inter y U V).1 hy).1
    have hWV : X.le (X.inter U V) V := fun y hy => ((X.mem_inter y U V).1 hy).2
    have e := (homMap (germCx C x (X.inter U V) hW) n).map_add
      (((homologyPSh C n).res hWU).toFun a) (((homologyPSh C n).res hWV).toFun b)
    rw [← hm_res C x n U _ hWU hW hU a, ← hm_res C x n V _ hWV hW hV b] at e
    exact e
  map_neg := fun a => by
    induction a using Quot.ind with | _ p =>
    exact (homMap _ n).map_neg _

end SH

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

section SH2
variable {X : TopSpace} (C : PShChainCx X) (x : X.Pt)

theorem germ_zero_exact {P : PSh X} {U : X.Open} {hU : X.mem x U} {a : (P.sec U).Carrier}
    (h : (stalkIn P x U hU).toFun a = (stalk P x).zero) :
    ∃ K : X.Open, ∃ hKU : X.le K U, X.mem x K ∧ (P.res hKU).toFun a = (P.sec K).zero := by
  have h' : (Quot.mk _ ⟨⟨U, hU⟩, a⟩ : (stalk P x).Carrier) = Quot.mk _ ⟨⟨X.top, X.mem_top x⟩, (P.sec X.top).zero⟩ := h
  obtain ⟨⟨K, hK⟩, h1, h2, e⟩ := colim_exact h'
  refine ⟨K, h1, hK, ?_⟩
  have : (P.res h2).toFun (P.sec X.top).zero = (P.sec K).zero := (P.res h2).map_zero
  exact e.trans this

theorem stalkHom_inj (n : Nat) : ∀ g h, (stalkHom C x n).toFun g = (stalkHom C x n).toFun h → g = h := by
  apply hom_inj_of_ker
  intro g hg
  induction g using Quot.ind with | _ p =>
  obtain ⟨⟨U, hU⟩, hh⟩ := p
  induction hh using Quot.ind with | _ z =>
  have hb : BoundaryRel (stalkCx C x) n ((cycMap (germCx C x U hU) n).toFun z) (Cycles (stalkCx C x) n).zero := by
    apply hom_exact
    exact hg
  obtain ⟨w, hw⟩ := hb
  obtain ⟨⟨⟨V, hV⟩, w0⟩, rfl⟩ := Quot.exists_rep w
  rw [cycMap_incl, (cycleIncl (stalkCx C x) n).map_zero] at hw
  have hw' : (Quot.mk _ ⟨⟨U, hU⟩, (cycleIncl (C.eval U) n).toFun z⟩ : (stalk (C.obj n) x).Carrier) =
      Quot.mk _ ⟨⟨V, hV⟩, ((C.d n).app V).toFun w0⟩ := hw.trans (((stalkCx C x).obj n).zero_add _)
  obtain ⟨⟨K, hK⟩, h1, h2, e⟩ := colim_exact hw'
  -- the class of z restricted to K is zero
  have e' : ((C.obj n).res h1).toFun ((cycleIncl (C.eval U) n).toFun z) =
      ((C.d n).app K).toFun (((C.obj (n + 1)).res h2).toFun w0) :=
    e.trans ((C.d n).nat h2 w0)
  have hz : ((homologyPSh C n).res h1).toFun (Quot.mk _ z) = (Homology (C.eval K) n).zero := by
    cases n with
    | zero =>
      show (Quot.mk _ (((C.obj 0).res h1).toFun z) : (Homology (C.eval K) 0).Carrier) =
        Quot.mk _ ((C.obj 0).sec K).zero
      apply Quot.sound; apply AbCong.rel
      refine ⟨((C.obj 1).res h2).toFun w0, ?_⟩
      show ((C.obj 0).res h1).toFun z = ((C.obj 0).sec K).add ((C.obj 0).sec K).zero _
      exact e'.trans (((C.obj 0).sec K).zero_add _).symm
    | succ k =>
      show (Quot.mk _ ⟨((C.obj (k + 1)).res h1).toFun z.1, _⟩ : (Homology (C.eval K) (k + 1)).Carrier) =
        Quot.mk _ (Cycles (C.eval K) (k + 1)).zero
      apply Quot.sound; apply AbCong.rel
      refine ⟨((C.obj (k + 2)).res h2).toFun w0, ?_⟩
      show ((C.obj (k + 1)).res h1).toFun z.1 = ((C.obj (k + 1)).sec K).add ((C.obj (k + 1)).sec K).zero _
      exact e'.trans (((C.obj (k + 1)).sec K).zero_add _).symm
  have : (Quot.mk _ ⟨⟨U, hU⟩, (Quot.mk _ z : (Homology (C.eval U) n).Carrier)⟩ : (stalk (homologyPSh C n) x).Carrier)
      = Quot.mk _ ⟨⟨K, hK⟩, (Homology (C.eval K) n).zero⟩ :=
    Quot.sound ⟨⟨K, hK⟩, h1, fun _ h => h, hz.trans ((homologyPSh C n).res_id K _).symm⟩
  rw [this]
  exact colim_zero_of _ _

theorem stalkHom_surj (n : Nat) : ∀ y, ∃ g, (stalkHom C x n).toFun g = y := by
  intro y
  induction y using Quot.ind with | _ c =>
  cases n with
  | zero =>
    obtain ⟨⟨⟨U, hU⟩, a⟩, rfl⟩ := Quot.exists_rep c
    exact ⟨Quot.mk _ ⟨⟨U, hU⟩, Quot.mk _ a⟩, rfl⟩
  | succ k =>
    obtain ⟨cv, hc⟩ := c
    obtain ⟨⟨⟨U, hU⟩, a⟩, rfl⟩ := Quot.exists_rep cv
    have hd : (stalkIn (C.obj k) x U hU).toFun (((C.d k).app U).toFun a) = (stalk (C.obj k) x).zero := hc
    obtain ⟨K, hKU, hxK, hK⟩ := germ_zero_exact x hd
    have hcyc : ((C.d k).app K).toFun (((C.obj (k + 1)).res hKU).toFun a) = ((C.obj k).sec K).zero :=
      ((C.d k).nat hKU a).symm.trans hK
    refine ⟨Quot.mk _ ⟨⟨K, hxK⟩, Quot.mk _ (⟨((C.obj (k + 1)).res hKU).toFun a, hcyc⟩ : (Cycles (C.eval K) (k + 1)).Carrier)⟩, ?_⟩
    show Quot.mk _ ((cycMap (germCx C x K hxK) (k + 1)).toFun _) = _
    congr 1
    apply Subtype.ext
    exact ((stalkIn_res (C.obj (k + 1)) hKU x hxK a).down).symm

theorem stalk_homology_iso (n : Nat) : AbIso (stalk (homologyPSh C n) x) (Homology (stalkCx C x) n) :=
  ⟨stalkHom C x n, iso_of_bij _ (stalkHom_inj C x n) (stalkHom_surj C x n)⟩
end SH2

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

def colimCx (G : AbFunctor) {X : TopSpace} (C : PShChainCx X) (x : X.Pt) :
    CxMap (stalkCx (preExtCx G C) x) (G.mapCx (stalkCx C x)) where
  f := fun k => colimComp G (nbhdDirSystem (C.obj k) x)
  comm := fun k y => by
    induction y using Quot.ind with | _ p =>
    obtain ⟨⟨U, hU⟩, g⟩ := p
    show (G.map (stalkMap (C.d k) x)).toFun ((G.map (colimIn (nbhdDirSystem (C.obj (k + 1)) x) ⟨U, hU⟩)).toFun g) =
      (G.map (colimIn (nbhdDirSystem (C.obj k) x) ⟨U, hU⟩)).toFun ((G.map ((C.d k).app U)).toFun g)
    have e : AbHom.comp (stalkMap (C.d k) x) (colimIn (nbhdDirSystem (C.obj (k + 1)) x) ⟨U, hU⟩) =
        AbHom.comp (colimIn (nbhdDirSystem (C.obj k) x) ⟨U, hU⟩) ((C.d k).app U) := hom_eq (fun _ => rfl)
    exact (G.map_comp _ _ g).symm.trans ((congrArg (fun m => (G.map m).toFun g) e).trans (G.map_comp _ _ g))

theorem part3 : ∀ (G : AbFunctor), PreservesFilteredColims G →
      ∀ (X : TopSpace) (P : PSh X) (n : Nat),
        IsPShIso (sheafifyComp G ((preFreeRes P).obj n)) ∧
        (∀ x : X.Pt,
          AbIso (stalk (sheafify (homologyPSh (preExtCx G (preFreeRes P)) n)) x)
                (Homology (G.mapCx (stalkCx (preFreeRes P) x)) n)) := by
  intro G hG X P n
  refine ⟨part2b G _ hG, fun x => ?_⟩
  have h1 : AbIso (stalk (homologyPSh (preExtCx G (preFreeRes P)) n) x)
      (stalk (sheafify (homologyPSh (preExtCx G (preFreeRes P)) n)) x) := ⟨_, stalkUnit_iso _ x⟩
  have h2 := stalk_homology_iso (preExtCx G (preFreeRes P)) x n
  have h3 := homology_iso_of_cx (colimCx G (preFreeRes P) x) (fun k => hG _) n
  exact abIso_trans (abIso_symm h1) (abIso_trans h2 h3)

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

section T
variable (M : AbGroup) (D : DirSystem)

/-- germ of a pure tensor -/
def tgerm : M.Carrier → (Colim D).Carrier → (Colim ((tensorFunctor M).mapDirSystem D)).Carrier :=
  fun m => Quot.lift (fun p => (colimIn ((tensorFunctor M).mapDirSystem D) p.1).toFun (tensorPure m p.2)) (by
    intro p q ⟨k, h1, h2, h⟩
    apply Quot.sound
    refine ⟨k, h1, h2, ?_⟩
    show tensorPure m ((D.map h1).toFun p.2) = tensorPure m ((D.map h2).toFun q.2)
    rw [h])

theorem tgerm_mk (m : M.Carrier) (i : D.Idx) (a : (D.obj i).Carrier) :
    tgerm M D m (Quot.mk _ ⟨i, a⟩) = (colimIn ((tensorFunctor M).mapDirSystem D) i).toFun (tensorPure m a) := rfl

theorem tensorPure_add_left (m₁ m₂ : M.Carrier) {A : AbGroup} (a : A.Carrier) :
    tensorPure (M.add m₁ m₂) a = (TensorAb M A).add (tensorPure m₁ a) (tensorPure m₂ a) :=
  Quot.sound (.rel (.add_left m₁ m₂ a))
theorem tensorPure_add_right (m : M.Carrier) {A : AbGroup} (a₁ a₂ : A.Carrier) :
    tensorPure m (A.add a₁ a₂) = (TensorAb M A).add (tensorPure m a₁) (tensorPure m a₂) :=
  Quot.sound (.rel (.add_right m a₁ a₂))

def tinv : AbHom (TensorAb M (Colim D)) (Colim ((tensorFunctor M).mapDirSystem D)) :=
  abQuotLift (freeAbLift (fun p => tgerm M D p.1 p.2)) (by
    intro x y h
    cases h with
    | add_left m₁ m₂ c =>
      induction c using Quot.ind with | _ p =>
      show tgerm M D (M.add m₁ m₂) (Quot.mk _ p) = (Colim _).add (tgerm M D m₁ (Quot.mk _ p)) (tgerm M D m₂ (Quot.mk _ p))
      exact (congrArg (colimIn ((tensorFunctor M).mapDirSystem D) p.1).toFun (tensorPure_add_left M m₁ m₂ p.2)).trans
        ((colimIn ((tensorFunctor M).mapDirSystem D) p.1).map_add _ _)
    | add_right m c₁ c₂ =>
      induction c₁ using Quot.ind with | _ p =>
      induction c₂ using Quot.ind with | _ q =>
      show tgerm M D m ((Colim D).add (Quot.mk _ p) (Quot.mk _ q)) =
        (Colim _).add (tgerm M D m (Quot.mk _ p)) (tgerm M D m (Quot.mk _ q))
      let k := D.join p.1 q.1
      have hp : (Quot.mk (ColimRel D) p : (Colim D).Carrier) = Quot.mk _ ⟨k, (D.map (D.le_join_left p.1 q.1)).toFun p.2⟩ :=
        Quot.sound ⟨k, D.le_join_left _ _, D.le_refl _, (D.map_id _ _).symm⟩
      have hq : (Quot.mk (ColimRel D) q : (Colim D).Carrier) = Quot.mk _ ⟨k, (D.map (D.le_join_right p.1 q.1)).toFun q.2⟩ :=
        Quot.sound ⟨k, D.le_join_right _ _, D.le_refl _, (D.map_id _ _).symm⟩
      have hs : (Colim D).add (Quot.mk _ p) (Quot.mk _ q) =
          (colimIn D k).toFun ((D.obj k).add ((D.map (D.le_join_left p.1 q.1)).toFun p.2)
            ((D.map (D.le_join_right p.1 q.1)).toFun q.2)) := rfl
      rw [hs, hp, hq]
      show tgerm M D m (Quot.mk _ ⟨k, _⟩) = (Colim _).add (tgerm M D m (Quot.mk _ ⟨k, _⟩)) (tgerm M D m (Quot.mk _ ⟨k, _⟩))
      exact (congrArg (colimIn ((tensorFunctor M).mapDirSystem D) k).toFun (tensorPure_add_right M m _ _)).trans
        ((colimIn ((tensorFunctor M).mapDirSystem D) k).map_add _ _))

theorem tensor_preserves : PreservesFilteredColims (tensorFunctor M) := by
  intro D
  refine iso_of_inv _ (tinv M D) (fun y => ?_) (fun t => ?_)
  · induction y using Quot.ind with | _ p =>
    obtain ⟨i, t⟩ := p
    show (tinv M D).toFun ((tensorMapRight M (colimIn D i)).toFun t) = (colimIn ((tensorFunctor M).mapDirSystem D) i).toFun t
    exact (abHom_eq_of_tensor (AbHom.comp (tinv M D) (tensorMapRight M (colimIn D i)))
      (colimIn ((tensorFunctor M).mapDirSystem D) i) (fun m a => rfl)).down t
  · refine (abHom_eq_of_tensor (AbHom.comp (colimComp (tensorFunctor M) D) (tinv M D)) (AbHom.id _)
      (fun m c => ?_)).down t
    induction c using Quot.ind with | _ p =>
    rfl
end T

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

def prodHom {A A' B B' : AbGroup} (f : AbHom A A') (g : AbHom B B') : AbHom (ProdAb A B) (ProdAb A' B') where
  toFun := fun p => (f.toFun p.1, g.toFun p.2)
  map_zero := Prod.ext f.map_zero g.map_zero
  map_add := fun x y => Prod.ext (f.map_add _ _) (g.map_add _ _)
  map_neg := fun x => Prod.ext (f.map_neg _) (g.map_neg _)

theorem prod_iso {A A' B B' : AbGroup} {f : AbHom A A'} {g : AbHom B B'} (hf : IsAbIso f) (hg : IsAbIso g) :
    IsAbIso (prodHom f g) := by
  obtain ⟨f', f1, f2⟩ := hf; obtain ⟨g', g1, g2⟩ := hg
  exact iso_of_inv _ (prodHom f' g') (fun p => Prod.ext (iso_inv_left f1 p.1) (iso_inv_left g1 p.2))
    (fun p => Prod.ext (iso_inv_left f2 p.1) (iso_inv_left g2 p.2))

theorem tres_comp {X : TopSpace} (P : PSh X) (M : AbGroup) {U V W : X.Open} (hVU : X.le V U) (hWV : X.le W V)
    (t : (TensorAb M (P.sec U)).Carrier) :
    (tensorMapRight M (P.res (fun p hp => hVU p (hWV p hp)))).toFun t =
    (tensorMapRight M (P.res hWV)).toFun ((tensorMapRight M (P.res hVU)).toFun t) := by
  have : P.res (fun p hp => hVU p (hWV p hp)) = AbHom.comp (P.res hWV) (P.res hVU) :=
    hom_eq (P.res_comp hVU hWV)
  rw [this]; exact (tensorFunctor M).map_comp _ _ t

section LT
variable (R : TwoTermFreeRes) {X : TopSpace} (C : ZPShChainCx X) (n : Int) (x : X.Pt)

abbrev D1 := (tensorFunctor (FreeAb R.I0)).mapDirSystem (nbhdDirSystem (C.obj n) x)
abbrev D2 := (tensorFunctor (FreeAb R.I1)).mapDirSystem (nbhdDirSystem (C.obj (n - 1)) x)

def prodMap : AbHom (stalk ((preLTensorZCx R C).obj n) x) (ProdAb (Colim (D1 R C n x)) (Colim (D2 R C n x))) where
  toFun := Quot.lift (fun p => ((Quot.mk _ ⟨p.1, p.2.1⟩ : (Colim (D1 R C n x)).Carrier), (Quot.mk _ ⟨p.1, p.2.2⟩ : (Colim (D2 R C n x)).Carrier)))
    (fun p q ⟨k, h1, h2, h⟩ => Prod.ext (Quot.sound ⟨k, h1, h2, congrArg Prod.fst h⟩)
      (Quot.sound ⟨k, h1, h2, congrArg Prod.snd h⟩))
  map_zero := rfl
  map_add := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    rfl
  map_neg := fun a => by
    induction a using Quot.ind with | _ p =>
    rfl

theorem prodMap_iso : IsAbIso (prodMap R C n x) := by
  apply iso_of_bij
  · apply hom_inj_of_ker
    intro g hg
    induction g using Quot.ind with | _ p =>
    obtain ⟨⟨U, hU⟩, p1, p2⟩ := p
    have e1 : (Quot.mk _ ⟨⟨U, hU⟩, p1⟩ : (Colim (D1 R C n x)).Carrier) = Quot.mk _ ⟨⟨X.top, X.mem_top x⟩, (TensorAb _ _).zero⟩ :=
      congrArg Prod.fst hg
    have e2 : (Quot.mk _ ⟨⟨U, hU⟩, p2⟩ : (Colim (D2 R C n x)).Carrier) = Quot.mk _ ⟨⟨X.top, X.mem_top x⟩, (TensorAb _ _).zero⟩ :=
      congrArg Prod.snd hg
    obtain ⟨⟨K1, hK1⟩, a1, b1, c1⟩ := colim_exact e1
    obtain ⟨⟨K2, hK2⟩, a2, b2, c2⟩ := colim_exact e2
    have c1' : (tensorMapRight (FreeAb R.I0) ((C.obj n).res a1)).toFun p1 = (TensorAb _ _).zero :=
      c1.trans (tensorMapRight _ _).map_zero
    have c2' : (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res a2)).toFun p2 = (TensorAb _ _).zero :=
      c2.trans (tensorMapRight _ _).map_zero
    have hW : X.mem x (X.inter K1 K2) := (X.mem_inter x K1 K2).2 ⟨hK1, hK2⟩
    have w1 : X.le (X.inter K1 K2) K1 := fun y hy => ((X.mem_inter y K1 K2).1 hy).1
    have w2 : X.le (X.inter K1 K2) K2 := fun y hy => ((X.mem_inter y K1 K2).1 hy).2
    apply Quot.sound
    refine ⟨⟨X.inter K1 K2, hW⟩, fun y hy => a1 y (w1 y hy), fun _ _ => X.mem_top _, ?_⟩
    apply Prod.ext
    · exact (tres_comp (C.obj n) (FreeAb R.I0) a1 w1 p1).trans
        (((congrArg (tensorMapRight (FreeAb R.I0) ((C.obj n).res w1)).toFun c1').trans
          (tensorMapRight _ _).map_zero).trans (tensorMapRight _ _).map_zero.symm)
    · exact (tres_comp (C.obj (n - 1)) (FreeAb R.I1) a2 w2 p2).trans
        (((congrArg (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res w2)).toFun c2').trans
          (tensorMapRight _ _).map_zero).trans (tensorMapRight _ _).map_zero.symm)
  · intro y
    obtain ⟨c1, c2⟩ := y
    induction c1 using Quot.ind with | _ p =>
    induction c2 using Quot.ind with | _ q =>
    obtain ⟨⟨U, hU⟩, a⟩ := p
    obtain ⟨⟨V, hV⟩, b⟩ := q
    have hW : X.mem x (X.inter U V) := (X.mem_inter x U V).2 ⟨hU, hV⟩
    have w1 : X.le (X.inter U V) U := fun y hy => ((X.mem_inter y U V).1 hy).1
    have w2 : X.le (X.inter U V) V := fun y hy => ((X.mem_inter y U V).1 hy).2
    refine ⟨Quot.mk _ ⟨⟨X.inter U V, hW⟩, ((tensorMapRight (FreeAb R.I0) ((C.obj n).res w1)).toFun a,
      (tensorMapRight (FreeAb R.I1) ((C.obj (n - 1)).res w2)).toFun b)⟩, ?_⟩
    apply Prod.ext
    · exact Quot.sound ⟨⟨X.inter U V, hW⟩, fun _ h => h, w1,
        ((tensorFunctor (FreeAb R.I0)).mapDirSystem (nbhdDirSystem (C.obj n) x)).map_id _ _⟩
    · exact Quot.sound ⟨⟨X.inter U V, hW⟩, fun _ h => h, w2,
        ((tensorFunctor (FreeAb R.I1)).mapDirSystem (nbhdDirSystem (C.obj (n - 1)) x)).map_id _ _⟩
end LT

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

def PhiL (R : TwoTermFreeRes) {X : TopSpace} (C : ZPShChainCx X) (n : Int) (x : X.Pt) :
    AbHom (stalk ((preLTensorZCx R C).obj n) x)
      (ProdAb (TensorAb (FreeAb R.I0) (stalk (C.obj n) x)) (TensorAb (FreeAb R.I1) (stalk (C.obj (n - 1)) x))) :=
  AbHom.comp (prodHom (colimComp (tensorFunctor (FreeAb R.I0)) (nbhdDirSystem (C.obj n) x))
    (colimComp (tensorFunctor (FreeAb R.I1)) (nbhdDirSystem (C.obj (n - 1)) x))) (prodMap R C n x)

theorem PhiL_iso (R : TwoTermFreeRes) {X : TopSpace} (C : ZPShChainCx X) (n : Int) (x : X.Pt) :
    IsAbIso (PhiL R C n x) :=
  iso_comp (prodMap_iso R C n x) (prod_iso (tensor_preserves _ _) (tensor_preserves _ _))

theorem part4b (R : TwoTermFreeRes) (X : TopSpace) (C : ZPShChainCx X) (n : Int) :
    IsPShIso (sheafifyLTensorComp R C n) := by
  apply sheafifyMap_iso
  intro x
  refine iso_of_square _ (PhiL R C n x) (PhiL R (sheafifyZCx C) n x)
    (prodHom (tensorMapRight (FreeAb R.I0) (stalkMap (sheafifyUnit (C.obj n)) x))
      (tensorMapRight (FreeAb R.I1) (stalkMap (sheafifyUnit (C.obj (n - 1))) x)))
    (PhiL_iso R C n x) (PhiL_iso R (sheafifyZCx C) n x)
    (prod_iso (functor_iso (tensorFunctor _) (stalkUnit_iso _ x)) (functor_iso (tensorFunctor _) (stalkUnit_iso _ x)))
    (fun g => ?_)
  induction g using Quot.ind with | _ p =>
  obtain ⟨⟨U, hU⟩, p1, p2⟩ := p
  have e0 : AbHom.comp (colimIn (nbhdDirSystem (sheafify (C.obj n)) x) ⟨U, hU⟩) ((sheafifyUnit (C.obj n)).app U) =
      AbHom.comp (stalkMap (sheafifyUnit (C.obj n)) x) (colimIn (nbhdDirSystem (C.obj n) x) ⟨U, hU⟩) :=
    hom_eq (fun _ => rfl)
  have e1 : AbHom.comp (colimIn (nbhdDirSystem (sheafify (C.obj (n - 1))) x) ⟨U, hU⟩) ((sheafifyUnit (C.obj (n - 1))).app U) =
      AbHom.comp (stalkMap (sheafifyUnit (C.obj (n - 1))) x) (colimIn (nbhdDirSystem (C.obj (n - 1)) x) ⟨U, hU⟩) :=
    hom_eq (fun _ => rfl)
  apply Prod.ext
  · show (tensorMapRight (FreeAb R.I0) (colimIn (nbhdDirSystem (sheafify (C.obj n)) x) ⟨U, hU⟩)).toFun
        ((tensorMapRight (FreeAb R.I0) ((sheafifyUnit (C.obj n)).app U)).toFun p1) =
      (tensorMapRight (FreeAb R.I0) (stalkMap (sheafifyUnit (C.obj n)) x)).toFun
        ((tensorMapRight (FreeAb R.I0) (colimIn (nbhdDirSystem (C.obj n) x) ⟨U, hU⟩)).toFun p1)
    exact ((tensorFunctor _).map_comp _ _ p1).symm.trans
      ((congrArg (fun m => ((tensorFunctor _).map m).toFun p1) e0).trans ((tensorFunctor _).map_comp _ _ p1))
  · show (tensorMapRight (FreeAb R.I1) (colimIn (nbhdDirSystem (sheafify (C.obj (n - 1))) x) ⟨U, hU⟩)).toFun
        ((tensorMapRight (FreeAb R.I1) ((sheafifyUnit (C.obj (n - 1))).app U)).toFun p2) =
      (tensorMapRight (FreeAb R.I1) (stalkMap (sheafifyUnit (C.obj (n - 1))) x)).toFun
        ((tensorMapRight (FreeAb R.I1) (colimIn (nbhdDirSystem (C.obj (n - 1)) x) ⟨U, hU⟩)).toFun p2)
    exact ((tensorFunctor _).map_comp _ _ p2).symm.trans
      ((congrArg (fun m => ((tensorFunctor _).map m).toFun p2) e1).trans ((tensorFunctor _).map_comp _ _ p2))

theorem tensor_zero (M B : AbGroup) (hB : ∀ b : B.Carrier, b = B.zero) (t : (TensorAb M B).Carrier) :
    t = (TensorAb M B).zero :=
  (abHom_eq_of_tensor (AbHom.id _) (AbHom.zero _ _) (fun m b => by
    show tensorPure m b = _
    rw [hB b]; exact (tensorPure_zero_right m).down)).down t

theorem zobj_zero (A : AbGroup) (k : Int) (hk : k ≠ 0) : ∀ b : ((ZCxOfAb A).obj k).Carrier, b = ((ZCxOfAb A).obj k).zero := by
  have : (ZCxOfAb A).obj k = ZeroAb := if_neg hk
  rw [this]; intro b; rfl

theorem part4c (R : TwoTermFreeRes) (A : AbGroup) (n : Int) (hn : 2 ≤ n) :
    IsZeroAb (ZHomology (LTensorZCx R (ZCxOfAb A)) n) := by
  intro y
  induction y using Quot.ind with | _ z =>
  apply congrArg (Quot.mk _)
  apply Subtype.ext
  apply Prod.ext
  · exact tensor_zero _ _ (zobj_zero A n (by omega)) _
  · exact tensor_zero _ _ (zobj_zero A (n - 1) (by omega)) _

theorem part4 :
    (∀ M : AbGroup, PreservesFilteredColims (tensorFunctor M)) ∧
     (∀ (R : TwoTermFreeRes) (X : TopSpace) (C : ZPShChainCx X) (n : Int),
       IsPShIso (sheafifyLTensorComp R C n)) ∧
     (∀ (R : TwoTermFreeRes) (A : AbGroup) (n : Int), 2 ≤ n →
       IsZeroAb (ZHomology (LTensorZCx R (ZCxOfAb A)) n)) :=
  ⟨tensor_preserves, part4b, part4c⟩

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

section S
variable (D : DirSystem)

abbrev SD := sym2Functor.mapDirSystem D

/-- germ of a symmetric pure product at a common bound -/
def sg (k : D.Idx) {i j : D.Idx} (hi : D.le i k) (hj : D.le j k) (a : (D.obj i).Carrier) (b : (D.obj j).Carrier) :
    (Colim (SD D)).Carrier :=
  (colimIn (SD D) k).toFun (sym2Pure ((D.map hi).toFun a) ((D.map hj).toFun b))

theorem sg_indep (k k' : D.Idx) {i j : D.Idx} (hi : D.le i k) (hj : D.le j k) (hi' : D.le i k') (hj' : D.le j k')
    (a : (D.obj i).Carrier) (b : (D.obj j).Carrier) : sg D k hi hj a b = sg D k' hi' hj' a b := by
  apply Quot.sound
  let m := D.join k k'
  refine ⟨m, D.le_join_left _ _, D.le_join_right _ _, ?_⟩
  show sym2Pure ((D.map _).toFun ((D.map hi).toFun a)) ((D.map _).toFun ((D.map hj).toFun b)) =
    sym2Pure ((D.map _).toFun ((D.map hi').toFun a)) ((D.map _).toFun ((D.map hj').toFun b))
  rw [← D.map_comp, ← D.map_comp, ← D.map_comp, ← D.map_comp]

theorem sg_move (k : D.Idx) {i j : D.Idx} (hi : D.le i k) (hj : D.le j k) {i' : D.Idx} (hii : D.le i i')
    (hk : D.le i' k) (a : (D.obj i).Carrier) (b : (D.obj j).Carrier) :
    sg D k hi hj a b = sg D k hk hj ((D.map hii).toFun a) b := by
  unfold sg; rw [← D.map_comp]

def sgerm (c₁ c₂ : (Colim D).Carrier) : (Colim (SD D)).Carrier :=
  quotLift2 (fun p q => sg D (D.join p.1 q.1) (D.le_join_left _ _) (D.le_join_right _ _) p.2 q.2)
    (fun p q₁ q₂ ⟨k, h1, h2, h⟩ => by
      let m := D.join (D.join p.1 q₁.1) (D.join (D.join p.1 q₂.1) k)
      have l1 : D.le (D.join p.1 q₁.1) m := D.le_join_left _ _
      have l2 : D.le (D.join p.1 q₂.1) m := D.le_trans (D.le_join_left _ _) (D.le_join_right _ _)
      have lk : D.le k m := D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)
      rw [sg_indep D _ m _ _ (D.le_trans (D.le_join_left _ _) l1) (D.le_trans h1 lk),
        sg_indep D _ m _ _ (D.le_trans (D.le_join_left _ _) l1) (D.le_trans h2 lk)]
      unfold sg
      rw [D.map_comp h1 lk, D.map_comp h2 lk, h])
    (fun p₁ p₂ q ⟨k, h1, h2, h⟩ => by
      let m := D.join (D.join p₁.1 q.1) (D.join (D.join p₂.1 q.1) k)
      have l1 : D.le (D.join p₁.1 q.1) m := D.le_join_left _ _
      have lk : D.le k m := D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)
      rw [sg_indep D _ m _ _ (D.le_trans h1 lk) (D.le_trans (D.le_join_right _ _) l1),
        sg_indep D _ m _ _ (D.le_trans h2 lk) (D.le_trans (D.le_join_right _ _) l1)]
      unfold sg
      rw [D.map_comp h1 lk, D.map_comp h2 lk, h])
    c₁ c₂

theorem sgerm_mk (k : D.Idx) {i j : D.Idx} (hi : D.le i k) (hj : D.le j k) (a : (D.obj i).Carrier) (b : (D.obj j).Carrier) :
    sgerm D (Quot.mk _ ⟨i, a⟩) (Quot.mk _ ⟨j, b⟩) = sg D k hi hj a b := sg_indep D _ _ _ _ _ _ a b

theorem sym2Pure_add_left {A : AbGroup} (a₁ a₂ b : A.Carrier) :
    sym2Pure (A.add a₁ a₂) b = (Sym2Ab A).add (sym2Pure a₁ b) (sym2Pure a₂ b) := Quot.sound (.rel (.add_left a₁ a₂ b))
theorem sym2Pure_add_right {A : AbGroup} (a b₁ b₂ : A.Carrier) :
    sym2Pure a (A.add b₁ b₂) = (Sym2Ab A).add (sym2Pure a b₁) (sym2Pure a b₂) := Quot.sound (.rel (.add_right a b₁ b₂))
theorem sym2Pure_swap {A : AbGroup} (a b : A.Carrier) : sym2Pure a b = sym2Pure (A := A) b a :=
  Quot.sound (.rel (.swap a b))

/-- sum in the colimit, moved to a given bound -/
theorem colim_add_at (k : D.Idx) {i j : D.Idx} (hi : D.le i k) (hj : D.le j k) (a : (D.obj i).Carrier) (b : (D.obj j).Carrier) :
    (Colim D).add (Quot.mk _ ⟨i, a⟩) (Quot.mk _ ⟨j, b⟩) =
    Quot.mk _ ⟨k, (D.obj k).add ((D.map hi).toFun a) ((D.map hj).toFun b)⟩ := by
  apply Quot.sound
  let m := D.join (D.join i j) k
  refine ⟨m, D.le_join_left _ _, D.le_join_right _ _, ?_⟩
  show (D.map _).toFun ((D.obj _).add _ _) = (D.map _).toFun ((D.obj k).add _ _)
  rw [(D.map _).map_add, (D.map _).map_add, ← D.map_comp, ← D.map_comp, ← D.map_comp, ← D.map_comp]

def sinv : AbHom (Sym2Ab (Colim D)) (Colim (SD D)) :=
  abQuotLift (freeAbLift (fun p => sgerm D p.1 p.2)) (by
    intro x y h
    cases h with
    | add_left c₁ c₂ c =>
      induction c₁ using Quot.ind with | _ p =>
      induction c₂ using Quot.ind with | _ q =>
      induction c using Quot.ind with | _ r =>
      show sgerm D ((Colim D).add (Quot.mk _ p) (Quot.mk _ q)) (Quot.mk _ r) =
        (Colim (SD D)).add (sgerm D (Quot.mk _ p) (Quot.mk _ r)) (sgerm D (Quot.mk _ q) (Quot.mk _ r))
      let k := D.join (D.join p.1 q.1) r.1
      have hp : D.le p.1 k := D.le_trans (D.le_join_left _ _) (D.le_join_left _ _)
      have hq : D.le q.1 k := D.le_trans (D.le_join_right _ _) (D.le_join_left _ _)
      have hr : D.le r.1 k := D.le_join_right _ _
      rw [colim_add_at D k hp hq, sgerm_mk D k (D.le_refl k) hr, sgerm_mk D k hp hr, sgerm_mk D k hq hr]
      unfold sg
      rw [D.map_id, sym2Pure_add_left]; exact (colimIn (SD D) k).map_add _ _
    | add_right c c₁ c₂ =>
      induction c using Quot.ind with | _ r =>
      induction c₁ using Quot.ind with | _ p =>
      induction c₂ using Quot.ind with | _ q =>
      show sgerm D (Quot.mk _ r) ((Colim D).add (Quot.mk _ p) (Quot.mk _ q)) =
        (Colim (SD D)).add (sgerm D (Quot.mk _ r) (Quot.mk _ p)) (sgerm D (Quot.mk _ r) (Quot.mk _ q))
      let k := D.join (D.join p.1 q.1) r.1
      have hp : D.le p.1 k := D.le_trans (D.le_join_left _ _) (D.le_join_left _ _)
      have hq : D.le q.1 k := D.le_trans (D.le_join_right _ _) (D.le_join_left _ _)
      have hr : D.le r.1 k := D.le_join_right _ _
      rw [colim_add_at D k hp hq, sgerm_mk D k hr (D.le_refl k), sgerm_mk D k hr hp, sgerm_mk D k hr hq]
      unfold sg
      rw [D.map_id, sym2Pure_add_right]; exact (colimIn (SD D) k).map_add _ _
    | swap c₁ c₂ =>
      induction c₁ using Quot.ind with | _ p =>
      induction c₂ using Quot.ind with | _ q =>
      show sgerm D (Quot.mk _ p) (Quot.mk _ q) = sgerm D (Quot.mk _ q) (Quot.mk _ p)
      let k := D.join p.1 q.1
      rw [sgerm_mk D k (D.le_join_left _ _) (D.le_join_right _ _), sgerm_mk D k (D.le_join_right _ _) (D.le_join_left _ _)]
      unfold sg
      rw [sym2Pure_swap])

theorem sym2_preserves : PreservesFilteredColims sym2Functor := by
  intro D
  refine iso_of_inv _ (sinv D) (fun y => ?_) (fun t => ?_)
  · induction y using Quot.ind with | _ p =>
    obtain ⟨i, t⟩ := p
    show (sinv D).toFun ((sym2Map (colimIn D i)).toFun t) = (colimIn (SD D) i).toFun t
    exact (abHom_eq_of_sym2 (AbHom.comp (sinv D) (sym2Map (colimIn D i))) (colimIn (SD D) i)
      (fun a b => by
        show sgerm D (Quot.mk _ ⟨i, a⟩) (Quot.mk _ ⟨i, b⟩) = _
        rw [sgerm_mk D i (D.le_refl i) (D.le_refl i)]
        unfold sg
        show (colimIn (SD D) i).toFun (sym2Pure ((D.map (D.le_refl i)).toFun a) ((D.map (D.le_refl i)).toFun b)) = _
        rw [D.map_id i a, D.map_id i b])).down t
  · refine (abHom_eq_of_sym2 (AbHom.comp (colimComp sym2Functor D) (sinv D)) (AbHom.id _)
      (fun c₁ c₂ => ?_)).down t
    induction c₁ using Quot.ind with | _ p =>
    induction c₂ using Quot.ind with | _ q =>
    show (colimComp sym2Functor D).toFun (sgerm D (Quot.mk _ p) (Quot.mk _ q)) = sym2Pure (Quot.mk _ p) (Quot.mk _ q)
    rw [sgerm_mk D (D.join p.1 q.1) (D.le_join_left _ _) (D.le_join_right _ _)]
    have e1 : (Quot.mk (ColimRel D) ⟨D.join p.1 q.1, (D.map (D.le_join_left p.1 q.1)).toFun p.2⟩ : (Colim D).Carrier) =
        Quot.mk _ p := Quot.sound ⟨_, D.le_refl _, D.le_join_left _ _, D.map_id _ _⟩
    have e2 : (Quot.mk (ColimRel D) ⟨D.join p.1 q.1, (D.map (D.le_join_right p.1 q.1)).toFun q.2⟩ : (Colim D).Carrier) =
        Quot.mk _ q := Quot.sound ⟨_, D.le_refl _, D.le_join_right _ _, D.map_id _ _⟩
    show sym2Pure (A := Colim D) (Quot.mk (ColimRel D) ⟨D.join p.1 q.1, (D.map (D.le_join_left p.1 q.1)).toFun p.2⟩)
      (Quot.mk (ColimRel D) ⟨D.join p.1 q.1, (D.map (D.le_join_right p.1 q.1)).toFun q.2⟩) = _
    rw [e1, e2]
end S

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

def F2 : AbGroup where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  add_comm := by decide

theorem sym2Pure_zero_left {A : AbGroup} (b : A.Carrier) : sym2Pure A.zero b = (Sym2Ab A).zero := by
  let S := Sym2Ab A
  have h0 : sym2Pure A.zero b = S.add (sym2Pure A.zero b) (sym2Pure A.zero b) := by
    rw [← sym2Pure_add_left, A.zero_add]
  have h1 := congrArg (S.add (S.neg (sym2Pure A.zero b))) h0
  rw [S.add_left_neg, ← S.add_assoc, S.add_left_neg, S.zero_add] at h1
  exact h1.symm
theorem sym2Pure_zero_right {A : AbGroup} (a : A.Carrier) : sym2Pure a A.zero = (Sym2Ab A).zero := by
  rw [sym2Pure_swap]; exact sym2Pure_zero_left a

def phiS : AbHom (Sym2Ab F2) F2 :=
  abQuotLift (freeAbLift (B := F2) (fun p => p.1 && p.2)) (by
    intro x y h
    cases h with
    | add_left a₁ a₂ b => cases a₁ <;> cases a₂ <;> cases b <;> rfl
    | add_right a b₁ b₂ => cases a <;> cases b₁ <;> cases b₂ <;> rfl
    | swap a b => cases a <;> cases b <;> rfl)

abbrev eS : (Sym2Ab F2).Carrier := sym2Pure (A := F2) true true

theorem eS_add : (Sym2Ab F2).add eS eS = (Sym2Ab F2).zero :=
  (sym2Pure_add_left (A := F2) true true true).symm.trans (sym2Pure_zero_left (A := F2) true)

theorem eS_neg : (Sym2Ab F2).neg eS = eS := by
  apply ab_add_cancel (Sym2Ab F2) (x := eS)
  rw [(Sym2Ab F2).add_comm eS ((Sym2Ab F2).neg eS), (Sym2Ab F2).add_left_neg, eS_add]

def psiS : AbHom F2 (Sym2Ab F2) where
  toFun := fun b => match b with | true => eS | false => (Sym2Ab F2).zero
  map_zero := rfl
  map_add := fun a b => by
    cases a <;> cases b
    · exact ((Sym2Ab F2).zero_add _).symm
    · exact ((Sym2Ab F2).zero_add _).symm
    · exact ((Sym2Ab F2).add_zero _).symm
    · exact eS_add.symm
  map_neg := fun a => by
    cases a
    · exact (ab_neg_zero (Sym2Ab F2)).symm
    · exact eS_neg.symm

theorem sym2F2_rep (y : (Sym2Ab F2).Carrier) : y = psiS.toFun (phiS.toFun y) :=
  (abHom_eq_of_sym2 (AbHom.id _) (AbHom.comp psiS phiS) (fun a b => by
    cases a <;> cases b
    · exact (sym2Pure_zero_left (A := F2) false).trans (congrArg psiS.toFun (congrArg phiS.toFun (sym2Pure_zero_left (A := F2) false))).symm
    · exact (sym2Pure_zero_left (A := F2) true).trans (congrArg psiS.toFun (congrArg phiS.toFun (sym2Pure_zero_left (A := F2) true))).symm
    · exact (sym2Pure_zero_right (A := F2) true).trans (congrArg psiS.toFun (congrArg phiS.toFun (sym2Pure_zero_right (A := F2) true))).symm
    · rfl)).down y

/-- symmetric bilinear forms on F2^2 -/
def betaS (β : Bool × Bool → Bool × Bool → Bool)
    (hl : ∀ a₁ a₂ b, β (xor a₁.1 a₂.1, xor a₁.2 a₂.2) b = xor (β a₁ b) (β a₂ b))
    (hr : ∀ a b₁ b₂, β a (xor b₁.1 b₂.1, xor b₁.2 b₂.2) = xor (β a b₁) (β a b₂))
    (hs : ∀ a b, β a b = β b a) : AbHom (Sym2Ab (ProdAb F2 F2)) F2 :=
  abQuotLift (freeAbLift (B := F2) (fun p => β p.1 p.2)) (by
    intro x y h
    cases h with
    | add_left a₁ a₂ b => exact hl a₁ a₂ b
    | add_right a b₁ b₂ => exact hr a b₁ b₂
    | swap a b => exact hs a b)

def β1 := betaS (fun x y => x.1 && y.1) (by intro a b c; rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;> rcases c with ⟨_|_,_|_⟩ <;> rfl)
  (by intro a b c; rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;> rcases c with ⟨_|_,_|_⟩ <;> rfl)
  (by intro a b; rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;> rfl)
def β2 := betaS (fun x y => x.2 && y.2) (by intro a b c; rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;> rcases c with ⟨_|_,_|_⟩ <;> rfl)
  (by intro a b c; rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;> rcases c with ⟨_|_,_|_⟩ <;> rfl)
  (by intro a b; rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;> rfl)
def β3 := betaS (fun x y => xor (x.1 && y.2) (x.2 && y.1)) (by intro a b c; rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;> rcases c with ⟨_|_,_|_⟩ <;> rfl)
  (by intro a b c; rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;> rcases c with ⟨_|_,_|_⟩ <;> rfl)
  (by intro a b; rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;> rfl)

def xp (p q : Bool × Bool) : Bool × Bool := (xor p.1 q.1, xor p.2 q.2)

theorem bool3 : ∀ v0 v1 v2 : Bool × Bool, v0 ≠ (false, false) → v1 ≠ (false, false) → v2 ≠ (false, false) →
    xp v0 v1 ≠ (false, false) → xp v0 v2 ≠ (false, false) → xp v1 v2 ≠ (false, false) →
    xp (xp v0 v1) v2 ≠ (false, false) → False := by
  intro v0 v1 v2
  rcases v0 with ⟨_ | _, _ | _⟩ <;> rcases v1 with ⟨_ | _, _ | _⟩ <;> rcases v2 with ⟨_ | _, _ | _⟩ <;> simp [xp]

theorem sym2_not_additive : ¬ IsAdditiveFunctor sym2Functor := by
  intro h
  obtain ⟨f, hf⟩ := h F2 F2
  obtain ⟨f', hf1, _⟩ := hf
  let S := sym2Functor.obj (ProdAb F2 F2)
  let g : S.Carrier → Bool × Bool := fun y => (phiS.toFun (f.toFun y).1, phiS.toFun (f.toFun y).2)
  have g_add : ∀ a b, g (S.add a b) = xp (g a) (g b) := fun a b =>
    Prod.ext ((congrArg (fun z => phiS.toFun z.1) (f.map_add a b)).trans (phiS.map_add _ _))
      ((congrArg (fun z => phiS.toFun z.2) (f.map_add a b)).trans (phiS.map_add _ _))
  have g_inj0 : ∀ a, g a = (false, false) → a = S.zero := by
    intro a ha
    have h1 : (f.toFun a).1 = (Sym2Ab F2).zero :=
      (sym2F2_rep (f.toFun a).1).trans (congrArg (fun b => psiS.toFun b.1) ha)
    have h2 : (f.toFun a).2 = (Sym2Ab F2).zero :=
      (sym2F2_rep (f.toFun a).2).trans (congrArg (fun b => psiS.toFun b.2) ha)
    have e : f.toFun a = f.toFun S.zero := (Prod.ext h1 h2).trans f.map_zero.symm
    exact (iso_inv_left hf1 a).symm.trans ((congrArg f'.toFun e).trans (iso_inv_left hf1 _))
  let u1 : S.Carrier := sym2Pure (A := ProdAb F2 F2) (true, false) (true, false)
  let u2 : S.Carrier := sym2Pure (A := ProdAb F2 F2) (false, true) (false, true)
  let u3 : S.Carrier := sym2Pure (A := ProdAb F2 F2) (true, false) (false, true)
  have ne : ∀ a (β : AbHom S F2), β.toFun a = true → g a ≠ (false, false) := by
    intro a β hb hg
    have := (congrArg β.toFun (g_inj0 a hg)).symm.trans hb
    rw [β.map_zero] at this
    exact Bool.noConfusion this
  apply bool3 (g u1) (g u2) (g u3)
  · exact ne _ β1 rfl
  · exact ne _ β2 rfl
  · exact ne _ β3 rfl
  · rw [← g_add]; exact ne _ β1 rfl
  · rw [← g_add]; exact ne _ β1 rfl
  · rw [← g_add]; exact ne _ β2 rfl
  · rw [← g_add, ← g_add]; exact ne _ β1 rfl

theorem part5 : ¬ IsAdditiveFunctor sym2Functor ∧ PreservesFilteredColims sym2Functor :=
  ⟨sym2_not_additive, sym2_preserves⟩

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

theorem cp_exact : IsExactFunctor countableProdFunctor := by
  intro A B C f g ⟨hinj, ⟨hcomp, hker⟩, hsurj⟩
  refine ⟨fun a₁ a₂ h => funext fun n => hinj _ _ (congrFun h n), ⟨fun a => funext fun n => hcomp (a n), ?_⟩, ?_⟩
  · intro b hb
    exact ⟨fun n => Classical.choose (hker (b n) (congrFun hb n)),
      funext fun n => Classical.choose_spec (hker (b n) (congrFun hb n))⟩
  · intro c
    exact ⟨fun n => Classical.choose (hsurj (c n)), funext fun n => Classical.choose_spec (hsurj (c n))⟩

theorem cp_additive : IsAdditiveFunctor countableProdFunctor := by
  intro A B
  refine ⟨{ toFun := fun s => (fun n => (s n).1, fun n => (s n).2)
            map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl },
    { toFun := fun p n => (p.1 n, p.2 n), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl },
    rfl, rfl⟩

abbrev IntG : AbGroup where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

def pow2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  induction b with
  | zero => show pow2 a = pow2 a * 1; rw [Int.mul_one]
  | succ b ih => show 2 * pow2 (a + b) = pow2 a * (2 * pow2 b); rw [ih, Int.mul_left_comm]

theorem pow2_pos (a : Nat) : 0 < pow2 a := by
  induction a with
  | zero => decide
  | succ a ih => show 0 < 2 * pow2 a; exact Int.mul_pos (by decide) ih

def dblMap (i j : Nat) : AbHom IntG IntG where
  toFun := fun (a : Int) => a * pow2 (j - i)
  map_zero := Int.zero_mul _
  map_add := fun a b => Int.add_mul a b _
  map_neg := fun a => Int.neg_mul a _

abbrev DblSys : DirSystem where
  Idx := Nat
  i0 := 0
  le := fun i j => i ≤ j
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  join := max
  le_join_left := Nat.le_max_left
  le_join_right := Nat.le_max_right
  obj := fun _ => IntG
  map := fun {i j} _ => dblMap i j
  map_id := fun i x => by show x * pow2 (i - i) = x; rw [Nat.sub_self]; exact Int.mul_one x
  map_comp := fun {i j k} h1 h2 x => by
    show x * pow2 (k - i) = x * pow2 (j - i) * pow2 (k - j)
    have : k - i = (j - i) + (k - j) := by omega
    rw [this, pow2_add, Int.mul_assoc]

theorem sub_succ_aux (i k : Nat) (h : i + 1 ≤ k) : k - i = (k - (i + 1)) + 1 := by omega

theorem dbl_contra (i : Nat) (s : Int)
    (r : ColimRel DblSys ⟨i, s⟩ ⟨Nat.succ i, (1 : Int)⟩) : False := by
  obtain ⟨k, h1, h2', hk⟩ := r
  have hk' : s * pow2 (k - i) = 1 * pow2 (k - (i + 1)) := hk
  have hki : k - i = (k - (i + 1)) + 1 := sub_succ_aux i k h2'
  rw [hki] at hk'
  have hk2 : (2 * s) * pow2 (k - (i + 1)) = 1 * pow2 (k - (i + 1)) := by
    rw [← hk']; show 2 * s * pow2 (k - (i + 1)) = s * (2 * pow2 (k - (i + 1)))
    rw [Int.mul_left_comm, Int.mul_assoc]
  have := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (pow2_pos _)) hk2
  omega

theorem cp_not_preserves : ¬ PreservesFilteredColims countableProdFunctor := by
  intro h
  obtain ⟨g, _, h2⟩ := h DblSys
  let seq : (countableProdFunctor.obj (Colim DblSys)).Carrier := fun m => Quot.mk _ ⟨m, (1 : Int)⟩
  have e : ∀ n, (colimComp countableProdFunctor DblSys).toFun (g.toFun seq) n = seq n :=
    fun n => congrFun (congrArg (fun m => m.toFun seq) h2) n
  generalize g.toFun seq = z at e
  induction z using Quot.ind with | _ p =>
  obtain ⟨i, s⟩ := p
  exact dbl_contra i (s (Nat.succ i)) (colim_exact (e (Nat.succ i)))

end OMA.S_mo_507013.P220

namespace OMA.S_mo_507013.P220
open OMA.S_mo_507013

def Vk (n : Nat) : NatInfOpen := ⟨false, 0, fun m => m == n⟩
def tailOpen (k : Nat) : NatInfOpen := ⟨true, k + 1, fun _ => false⟩

theorem vk_mem (n : Nat) : NatInfSpace.mem (some n) (Vk n) := by
  simp [NatInfSpace, NatInfOpen.memBool, Vk]

theorem vk_mem_inv {n : Nat} {x : Option Nat} (h : NatInfSpace.mem x (Vk n)) : x = some n := by
  cases x with
  | none => simp [NatInfSpace, NatInfOpen.memBool, Vk] at h
  | some m => simp [NatInfSpace, NatInfOpen.memBool, Vk] at h; rw [h]

theorem tail_mem_inv {k m : Nat} (h : NatInfSpace.mem (some m) (tailOpen k)) : m ≠ k := by
  simp [NatInfSpace, NatInfOpen.memBool, tailOpen] at h; omega

def sing (n : Nat) (c : Int) : (FinSuppInt (Vk n)).Carrier :=
  ⟨fun m => if m = n then c else 0,
   ⟨n + 1, fun m hm => by
      have : m ≠ n := by omega
      simp [this]⟩,
   fun m hm => by
      by_cases h : m = n
      · subst h; simp [NatInfOpen.memBool, Vk] at hm
      · simp [h],
   fun h => absurd h (by simp [Vk])⟩

theorem sing_zero (n : Nat) : sing n 0 = (FinSuppInt (Vk n)).zero :=
  Subtype.ext (funext fun m => by show (if m = n then (0:Int) else 0) = 0; split <;> rfl)

def dval (k : Nat) : (x : Option Nat) → (stalk TailSumPSh x).Carrier
  | none => (stalk TailSumPSh none).zero
  | some n => (stalkIn TailSumPSh (some n) (Vk n) (vk_mem n)).toFun (sing n (if n = k then 1 else 0))

def delta (k : Nat) : SheafifySec TailSumPSh NatInfSpace.top :=
  ⟨fun x _ => dval k x, fun x _ => by
    cases x with
    | none =>
      refine ⟨tailOpen k, fun y _ => NatInfSpace.mem_top y, rfl, (TailSumPSh.sec (tailOpen k)).zero, ?_⟩
      intro y hy
      rw [(stalkIn TailSumPSh y (tailOpen k) hy).map_zero]
      cases y with
      | none => rfl
      | some m =>
        show (stalkIn TailSumPSh (some m) (Vk m) (vk_mem m)).toFun (sing m (if m = k then 1 else 0)) = _
        rw [if_neg (tail_mem_inv hy), sing_zero]; exact (stalkIn TailSumPSh (some m) (Vk m) (vk_mem m)).map_zero
    | some n =>
      refine ⟨Vk n, fun y _ => NatInfSpace.mem_top y, vk_mem n, sing n (if n = k then 1 else 0), ?_⟩
      intro y hy
      have := vk_mem_inv hy
      subst this
      rfl⟩

theorem germ_ne (N : Nat) :
    (stalkIn TailSumPSh (some N) (Vk N) (vk_mem N)).toFun (sing N 1) ≠ (stalk TailSumPSh (some N)).zero := by
  intro h
  obtain ⟨⟨W, hW⟩, h1, h2, hres⟩ := colim_exact h
  have hWi : W.containsInf = false := by
    cases hc : W.containsInf
    · rfl
    · have := vk_mem_inv (h1 none hc); cases this
  have hWm : W.memBool (some N) = true := hW
  have := congrArg (fun f => f.1 N) hres
  simp [TailSumPSh, nbhdDirSystem, hWi, hWm, sing, FinSuppInt] at this

theorem src_zero (z : (stalk (preExt countableProdFunctor TailSumPSh) none).Carrier) :
    z = (stalk (preExt countableProdFunctor TailSumPSh) none).zero := by
  induction z using Quot.ind with | _ p =>
  obtain ⟨⟨U, hU⟩, a⟩ := p
  have ha : a = ((preExt countableProdFunctor TailSumPSh).sec U).zero :=
    funext fun n => Subtype.ext (funext fun m => (a n).2.2.2 hU m)
  show (stalkIn (preExt countableProdFunctor TailSumPSh) none U hU).toFun a = _
  rw [ha]; exact (stalkIn _ _ _ _).map_zero

theorem cp_not_shiso : ¬ IsPShIso (sheafifyComp countableProdFunctor TailSumPSh) := by
  intro h
  obtain ⟨g, _, h2⟩ := h NatInfSpace.top
  let A := preExt countableProdFunctor (sheafify TailSumPSh)
  let T : (A.sec NatInfSpace.top).Carrier := fun k => delta k
  let σ := ((sheafifyUnit A).app NatInfSpace.top).toFun T
  have hn : NatInfSpace.mem none NatInfSpace.top := NatInfSpace.mem_top none
  have e := congrArg (fun m => (m.toFun σ).1 none hn) h2
  have lhs : (((sheafifyComp countableProdFunctor TailSumPSh).app NatInfSpace.top).toFun (g.toFun σ)).1 none hn
      = (stalk A none).zero := by
    show (stalkMap (X := NatInfSpace) (preExtMap countableProdFunctor (sheafifyUnit TailSumPSh)) none).toFun ((g.toFun σ).1 none hn) = _
    rw [src_zero ((g.toFun σ).1 none hn)]; exact (stalkMap (X := NatInfSpace) (preExtMap countableProdFunctor (sheafifyUnit TailSumPSh)) none).map_zero
  have hz : σ.1 none hn = (stalk A none).zero := e.symm.trans lhs
  obtain ⟨⟨W, hW⟩, h1, h2', hres⟩ := colim_exact hz
  have hN : NatInfSpace.mem (some W.tailStart) W := by
    have hWi : W.containsInf = true := hW
    simp [NatInfSpace, NatInfOpen.memBool, hWi]
  have e2 := congrArg (fun s => (s W.tailStart).1 (some W.tailStart) hN) hres
  have e3 : (stalkIn TailSumPSh (some W.tailStart) (Vk W.tailStart) (vk_mem W.tailStart)).toFun
      (sing W.tailStart (if W.tailStart = W.tailStart then 1 else 0)) = (stalk TailSumPSh (some W.tailStart)).zero := e2
  rw [if_pos rfl] at e3
  exact germ_ne _ e3

theorem part6 : IsExactFunctor countableProdFunctor ∧ IsAdditiveFunctor countableProdFunctor ∧
    ¬ PreservesFilteredColims countableProdFunctor ∧
    ¬ IsPShIso (sheafifyComp countableProdFunctor TailSumPSh) :=
  ⟨cp_exact, cp_additive, cp_not_preserves, cp_not_shiso⟩

end OMA.S_mo_507013.P220

open OMA.S_mo_507013 in
theorem OMA.solution : type_of% @OMA.S_mo_507013.main :=
  ⟨P220.part1, P220.part2, P220.part3, P220.part4, P220.part5, P220.part6⟩
