import OMAStatements.S_mo_468629


namespace OMA.S_mo_468629.D195

theorem later {C : SmallCat} (F : DirDiag C) {X : C.Obj} {i j k k' : F.I.Idx}
    (a : F.I.le i k) (b : F.I.le j k) (t : F.I.le k k')
    (g1 : C.Hom X (F.obj i)) (g2 : C.Hom X (F.obj j))
    (e : C.comp (F.map a) g1 = C.comp (F.map b) g2) :
    C.comp (F.map (F.I.le_trans a t)) g1 = C.comp (F.map (F.I.le_trans b t)) g2 := by
  rw [F.map_comp a t, F.map_comp b t, ← C.comp_assoc (F.map t) (F.map a) g1,
    ← C.comp_assoc (F.map t) (F.map b) g2, e]

theorem cocone_tri {C : SmallCat} {F : DirDiag C} (c : Cocone C F) {X : C.Obj} {i k : F.I.Idx}
    (a : F.I.le i k) (g : C.Hom X (F.obj i)) :
    C.comp (c.ι k) (C.comp (F.map a) g) = C.comp (c.ι i) g := by
  rw [C.comp_assoc, c.comm a]

theorem cpt_initial (C : SmallCat) (I : C.Obj) (hI : IsInitial C I) : IsCompact C I := by
  intro F c _
  constructor
  · intro f
    obtain ⟨g, _⟩ := hI (F.obj F.I.base)
    obtain ⟨f0, hf0⟩ := hI c.apex
    exact ⟨F.I.base, g, (hf0 _).trans (hf0 f).symm⟩
  · intro i j g1 g2 _
    obtain ⟨k, hik, hjk⟩ := F.I.directed i j
    obtain ⟨f0, hf0⟩ := hI (F.obj k)
    exact ⟨k, hik, hjk, (hf0 _).trans (hf0 _).symm⟩

theorem cpt_retract (C : SmallCat) (X Y : C.Obj) (hY : IsCompact C Y) (hR : IsRetract C X Y) :
    IsCompact C X := by
  obtain ⟨s, r, hrs⟩ := hR
  intro F c hc
  have H := hY F c hc
  constructor
  · intro f
    obtain ⟨i, g, e⟩ := H.1 (C.comp f r)
    refine ⟨i, C.comp g s, ?_⟩
    rw [C.comp_assoc, e, ← C.comp_assoc, hrs, C.comp_id]
  · intro i j g1 g2 e
    obtain ⟨k, hi, hj, e2⟩ := H.2 i j (C.comp g1 r) (C.comp g2 r)
      (by rw [C.comp_assoc, C.comp_assoc, e])
    refine ⟨k, hi, hj, ?_⟩
    have e3 := congrArg (fun m => C.comp m s) e2
    simp only [← C.comp_assoc, hrs, C.comp_id] at e3
    exact e3

theorem cpt_coprod (C : SmallCat) (A B S : C.Obj) (hA : IsCompact C A) (hB : IsCompact C B)
    (hS : IsBinaryCoproduct C A B S) : IsCompact C S := by
  obtain ⟨inl, inr, U⟩ := hS
  have ext : ∀ (Y : C.Obj) (h h' : C.Hom S Y), C.comp h inl = C.comp h' inl →
      C.comp h inr = C.comp h' inr → h = h' := by
    intro Y h h' e1 e2
    obtain ⟨h0, _, uq⟩ := U Y (C.comp h inl) (C.comp h inr)
    exact (uq h rfl rfl).trans (uq h' e1.symm e2.symm).symm
  intro F c hc
  constructor
  · intro f
    obtain ⟨i1, g1, e1⟩ := (hA F c hc).1 (C.comp f inl)
    obtain ⟨i2, g2, e2⟩ := (hB F c hc).1 (C.comp f inr)
    obtain ⟨k, h1, h2⟩ := F.I.directed i1 i2
    obtain ⟨h, ⟨ha, hb⟩, _⟩ := U (F.obj k) (C.comp (F.map h1) g1) (C.comp (F.map h2) g2)
    refine ⟨k, h, ext _ _ _ ?_ ?_⟩
    · rw [← C.comp_assoc, ha, cocone_tri, e1]
    · rw [← C.comp_assoc, hb, cocone_tri, e2]
  · intro i j g1 g2 e
    obtain ⟨k1, a1, b1, e1⟩ := (hA F c hc).2 i j (C.comp g1 inl) (C.comp g2 inl)
      (by rw [C.comp_assoc, C.comp_assoc, e])
    obtain ⟨k2, a2, b2, e2⟩ := (hB F c hc).2 i j (C.comp g1 inr) (C.comp g2 inr)
      (by rw [C.comp_assoc, C.comp_assoc, e])
    obtain ⟨k, t1, t2⟩ := F.I.directed k1 k2
    refine ⟨k, F.I.le_trans a1 t1, F.I.le_trans b1 t1, ext _ _ _ ?_ ?_⟩
    · rw [← C.comp_assoc, ← C.comp_assoc]
      exact later F a1 b1 t1 _ _ e1
    · rw [← C.comp_assoc, ← C.comp_assoc]
      exact later F a2 b2 t2 _ _ e2

theorem cpt_coeq (C : SmallCat) (A B Q : C.Obj) (u v : C.Hom A B) (hA : IsCompact C A)
    (hB : IsCompact C B) (hQ : IsCoequalizer C A B Q u v) : IsCompact C Q := by
  obtain ⟨pq, hpq, U⟩ := hQ
  have ext : ∀ (Y : C.Obj) (h h' : C.Hom Q Y), C.comp h pq = C.comp h' pq → h = h' := by
    intro Y h h' e1
    obtain ⟨h0, _, uq⟩ := U Y (C.comp h pq)
      (by rw [← C.comp_assoc, ← C.comp_assoc, hpq])
    exact (uq h rfl).trans (uq h' e1.symm).symm
  intro F c hc
  constructor
  · intro f
    obtain ⟨i, g, e⟩ := (hB F c hc).1 (C.comp f pq)
    obtain ⟨k, a, b, e2⟩ := (hA F c hc).2 i i (C.comp g u) (C.comp g v)
      (by rw [C.comp_assoc, C.comp_assoc, e, ← C.comp_assoc, ← C.comp_assoc, hpq])
    obtain ⟨h, hh, _⟩ := U (F.obj k) (C.comp (F.map a) g)
      (by rw [← C.comp_assoc, ← C.comp_assoc]; exact e2)
    refine ⟨k, h, ext _ _ _ ?_⟩
    rw [← C.comp_assoc, hh, cocone_tri, e]
  · intro i j g1 g2 e
    obtain ⟨k, a, b, e2⟩ := (hB F c hc).2 i j (C.comp g1 pq) (C.comp g2 pq)
      (by rw [C.comp_assoc, C.comp_assoc, e])
    refine ⟨k, a, b, ext _ _ _ ?_⟩
    rw [← C.comp_assoc, ← C.comp_assoc]
    exact e2

end OMA.S_mo_468629.D195

namespace OMA.S_mo_468629.D195

theorem cpt_pushout (C : SmallCat) (A B K P : C.Obj) (f : C.Hom K A) (g : C.Hom K B)
    (hA : IsCompact C A) (hB : IsCompact C B) (hK : IsCompact C K)
    (hP : IsPushout C A B K P f g) : IsCompact C P := by
  obtain ⟨iA, iB, hcomm, U⟩ := hP
  have ext : ∀ (Y : C.Obj) (h h' : C.Hom P Y), C.comp h iA = C.comp h' iA →
      C.comp h iB = C.comp h' iB → h = h' := by
    intro Y h h' e1 e2
    obtain ⟨h0, _, uq⟩ := U Y (C.comp h iA) (C.comp h iB)
      (by rw [← C.comp_assoc, ← C.comp_assoc, hcomm])
    exact (uq h rfl rfl).trans (uq h' e1.symm e2.symm).symm
  intro F c hc
  constructor
  · intro φ
    obtain ⟨i1, g1, e1⟩ := (hA F c hc).1 (C.comp φ iA)
    obtain ⟨i2, g2, e2⟩ := (hB F c hc).1 (C.comp φ iB)
    obtain ⟨k0, h1, h2⟩ := F.I.directed i1 i2
    obtain ⟨k, a, b, e3⟩ := (hK F c hc).2 k0 k0
      (C.comp (C.comp (F.map h1) g1) f) (C.comp (C.comp (F.map h2) g2) g)
      (by
        simp only [← C.comp_assoc]
        rw [cocone_tri, cocone_tri, C.comp_assoc, e1, C.comp_assoc (c.ι i2) g2 g, e2]
        simp only [← C.comp_assoc]
        rw [hcomm])
    obtain ⟨h, ⟨ha, hb⟩, _⟩ := U (F.obj k) (C.comp (F.map a) (C.comp (F.map h1) g1))
      (C.comp (F.map a) (C.comp (F.map h2) g2))
      (by simp only [← C.comp_assoc] at e3 ⊢; exact e3)
    refine ⟨k, h, ext _ _ _ ?_ ?_⟩
    · rw [← C.comp_assoc, ha, cocone_tri, cocone_tri, e1]
    · rw [← C.comp_assoc, hb, cocone_tri, cocone_tri, e2]
  · intro i j g1 g2 e
    obtain ⟨k1, a1, b1, e1⟩ := (hA F c hc).2 i j (C.comp g1 iA) (C.comp g2 iA)
      (by rw [C.comp_assoc, C.comp_assoc, e])
    obtain ⟨k2, a2, b2, e2⟩ := (hB F c hc).2 i j (C.comp g1 iB) (C.comp g2 iB)
      (by rw [C.comp_assoc, C.comp_assoc, e])
    obtain ⟨k, t1, t2⟩ := F.I.directed k1 k2
    refine ⟨k, F.I.le_trans a1 t1, F.I.le_trans b1 t1, ext _ _ _ ?_ ?_⟩
    · rw [← C.comp_assoc, ← C.comp_assoc]
      exact later F a1 b1 t1 _ _ e1
    · rw [← C.comp_assoc, ← C.comp_assoc]
      exact later F a2 b2 t2 _ _ e2

theorem part2 : ∀ (C : SmallCat),
      (∀ I : C.Obj, IsInitial C I → IsCompact C I) ∧
      (∀ A B S : C.Obj, IsCompact C A → IsCompact C B →
        IsBinaryCoproduct C A B S → IsCompact C S) ∧
      (∀ (A B Q : C.Obj) (u v : C.Hom A B), IsCompact C A → IsCompact C B →
        IsCoequalizer C A B Q u v → IsCompact C Q) ∧
      (∀ (A B K P : C.Obj) (f : C.Hom K A) (g : C.Hom K B),
        IsCompact C A → IsCompact C B → IsCompact C K →
        IsPushout C A B K P f g → IsCompact C P) ∧
      (∀ X Y : C.Obj, IsCompact C Y → IsRetract C X Y → IsCompact C X) :=
  fun C => ⟨cpt_initial C, cpt_coprod C, cpt_coeq C, cpt_pushout C, cpt_retract C⟩

theorem adj_inj {C D : SmallCat} (adj : Adjunction C D) {X : C.Obj} {Y : D.Obj}
    (f f' : D.Hom (adj.L.obj X) Y) (h : adj.toRight f = adj.toRight f') : f = f' := by
  rw [← adj.left_inv f, h, adj.left_inv]

theorem part1 : ∀ (C D : SmallCat) (adj : Adjunction C D),
      PreservesFilteredColimits adj.R →
      ∀ X : C.Obj, IsCompact C X → IsCompact D (adj.L.obj X) := by
  intro C D adj hR X hX F c hc
  have H := hX (mapDirDiag adj.R F) (mapCocone adj.R F c) (hR F c hc)
  constructor
  · intro f
    obtain ⟨i, g, e⟩ := H.1 (adj.toRight f)
    refine ⟨i, adj.toLeft g, adj_inj adj _ _ ?_⟩
    rw [adj.nat_right]
    erw [adj.right_inv]
    exact e
  · intro i j g1 g2 e
    obtain ⟨k, hi, hj, e2⟩ := H.2 i j (adj.toRight g1) (adj.toRight g2)
      (by
        show C.comp (adj.R.map (c.ι i)) (adj.toRight g1) =
          C.comp (adj.R.map (c.ι j)) (adj.toRight g2)
        rw [← adj.nat_right, ← adj.nat_right, e])
    refine ⟨k, hi, hj, adj_inj adj _ _ ?_⟩
    rw [adj.nat_right, adj.nat_right]
    exact e2

end OMA.S_mo_468629.D195

namespace OMA.S_mo_468629.D195

theorem closure_cpt (D : SmallCat) (P : D.Obj → Prop) (hP : ∀ Y, P Y → IsCompact D Y)
    (Y : D.Obj) (h : FinColimClosure D P Y) : IsCompact D Y := by
  induction h with
  | of_gen hY => exact hP _ hY
  | initial hI => exact cpt_initial D _ hI
  | coprod _ _ hS ihA ihB => exact cpt_coprod D _ _ _ ihA ihB hS
  | coeq _ _ hQ ihA ihB => exact cpt_coeq D _ _ _ _ _ ihA ihB hQ
  | pushout _ _ _ hP ihA ihB ihK => exact cpt_pushout D _ _ _ _ _ _ ihA ihB ihK hP

theorem part3 : ∀ (C D : SmallCat) (adj : Adjunction C D) (S : C.Obj → Prop),
      PreservesFilteredColimits adj.R →
      (∀ G : C.Obj, S G → IsCompact C G) →
      GeneratedByFilteredColimits D (FinColimClosure D (ImagePred adj.L S)) →
      ∀ X : D.Obj,
        IsCompact D X ↔ IsRetractOfClass D (FinColimClosure D (ImagePred adj.L S)) X := by
  intro C D adj S hR hS hgen X
  constructor
  · intro hX
    obtain ⟨F, c, hP, hXe, hc⟩ := hgen X
    subst hXe
    obtain ⟨i, g, e⟩ := (hX F c hc).1 (D.id c.apex)
    exact ⟨F.obj i, hP i, g, c.ι i, e⟩
  · intro ⟨Y, hY, hRet⟩
    apply cpt_retract D X Y _ hRet
    apply closure_cpt D _ _ Y hY
    intro Z ⟨G, hG, hGZ⟩
    subst hGZ
    exact part1 C D adj hR G (hS G hG)

end OMA.S_mo_468629.D195

namespace OMA.S_mo_468629.D195

theorem monHom_ext {M N : MonoidData} (f g : MonHom M N) (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  obtain ⟨f1, f2, f3⟩ := f
  obtain ⟨g1, g2, g3⟩ := g
  have e : f1 = g1 := funext h
  subst e
  rfl

section Colim
variable (F : DirDiag monCat)

def mf {i k : F.I.Idx} (h : F.I.le i k) (x : (F.obj i).Carrier) : (F.obj k).Carrier :=
  (F.map h).toFun x

theorem mf_id (i : F.I.Idx) (x : (F.obj i).Carrier) : mf F (F.I.le_refl i) x = x :=
  congrArg (fun φ => MonHom.toFun φ x) (F.map_id i)

theorem mf_comp {i j k : F.I.Idx} (h1 : F.I.le i j) (h2 : F.I.le j k) (x : (F.obj i).Carrier) :
    mf F (F.I.le_trans h1 h2) x = mf F h2 (mf F h1 x) :=
  congrArg (fun φ => MonHom.toFun φ x) (F.map_comp h1 h2)

def Rel (p q : (i : F.I.Idx) × (F.obj i).Carrier) : Prop :=
  ∃ (k : F.I.Idx) (hp : F.I.le p.1 k) (hq : F.I.le q.1 k), mf F hp p.2 = mf F hq q.2

theorem rel_mono {p q : (i : F.I.Idx) × (F.obj i).Carrier} {k K : F.I.Idx}
    (hp : F.I.le p.1 k) (hq : F.I.le q.1 k) (t : F.I.le k K)
    (e : mf F hp p.2 = mf F hq q.2) :
    mf F (F.I.le_trans hp t) p.2 = mf F (F.I.le_trans hq t) q.2 := by
  rw [mf_comp F hp t, mf_comp F hq t, e]

noncomputable def stage (i j : F.I.Idx) : F.I.Idx := Classical.choose (F.I.directed i j)

theorem stage_l (i j : F.I.Idx) : F.I.le i (stage F i j) :=
  (Classical.choose_spec (F.I.directed i j)).1

theorem stage_r (i j : F.I.Idx) : F.I.le j (stage F i j) :=
  (Classical.choose_spec (F.I.directed i j)).2

noncomputable def mulRep (p q : (i : F.I.Idx) × (F.obj i).Carrier) :
    (i : F.I.Idx) × (F.obj i).Carrier :=
  ⟨stage F p.1 q.1, (F.obj (stage F p.1 q.1)).mul (mf F (stage_l F p.1 q.1) p.2)
    (mf F (stage_r F p.1 q.1) q.2)⟩

theorem mf_mul {i k : F.I.Idx} (h : F.I.le i k) (x y : (F.obj i).Carrier) :
    mf F h ((F.obj i).mul x y) = (F.obj k).mul (mf F h x) (mf F h y) :=
  (F.map h).map_mul x y

theorem mf_one {i k : F.I.Idx} (h : F.I.le i k) : mf F h (F.obj i).one = (F.obj k).one :=
  (F.map h).map_one

theorem rel_of {p q : (i : F.I.Idx) × (F.obj i).Carrier} (hpq : F.I.le p.1 q.1)
    (e : mf F hpq p.2 = q.2) : Rel F p q :=
  ⟨q.1, hpq, F.I.le_refl _, by rw [mf_id]; exact e⟩

theorem mulRep_resp {p p' q q' : (i : F.I.Idx) × (F.obj i).Carrier}
    (hp : Rel F p p') (hq : Rel F q q') : Rel F (mulRep F p q) (mulRep F p' q') := by
  obtain ⟨kp, a1, a2, ea⟩ := hp
  obtain ⟨kq, b1, b2, eb⟩ := hq
  obtain ⟨K1, s1, s2⟩ := F.I.directed kp kq
  obtain ⟨K2, s3, s4⟩ := F.I.directed (stage F p.1 q.1) (stage F p'.1 q'.1)
  obtain ⟨K, s5, s6⟩ := F.I.directed K1 K2
  refine ⟨K, F.I.le_trans s3 s6, F.I.le_trans s4 s6, ?_⟩
  unfold mulRep
  dsimp only
  rw [mf_mul, mf_mul, ← mf_comp, ← mf_comp, ← mf_comp, ← mf_comp]
  have hA : mf F (F.I.le_trans (stage_l F p.1 q.1) (F.I.le_trans s3 s6)) p.2 =
      mf F (F.I.le_trans (stage_l F p'.1 q'.1) (F.I.le_trans s4 s6)) p'.2 := by
    have := rel_mono F a1 a2 (F.I.le_trans s1 s5) ea
    exact this
  have hB : mf F (F.I.le_trans (stage_r F p.1 q.1) (F.I.le_trans s3 s6)) q.2 =
      mf F (F.I.le_trans (stage_r F p'.1 q'.1) (F.I.le_trans s4 s6)) q'.2 := by
    have := rel_mono F b1 b2 (F.I.le_trans s2 s5) eb
    exact this
  rw [hA, hB]

end Colim

end OMA.S_mo_468629.D195

namespace OMA.S_mo_468629.D195

section Colim2
variable (F : DirDiag monCat)

theorem rel_refl (p : (i : F.I.Idx) × (F.obj i).Carrier) : Rel F p p :=
  ⟨p.1, F.I.le_refl _, F.I.le_refl _, rfl⟩

noncomputable def qmul (a b : Quot (Rel F)) : Quot (Rel F) :=
  Quot.lift (fun p => Quot.lift (fun q => Quot.mk (Rel F) (mulRep F p q))
      (fun _ _ h => Quot.sound (mulRep_resp F (rel_refl F p) h)) b)
    (fun p p' h => by
      induction b using Quot.ind with
      | _ q => exact Quot.sound (mulRep_resp F h (rel_refl F q))) a

noncomputable def ColM : MonoidData where
  Carrier := Quot (Rel F)
  one := Quot.mk (Rel F) ⟨F.I.base, (F.obj F.I.base).one⟩
  mul := qmul F
  one_mul a := by
    induction a using Quot.ind with
    | _ p =>
      apply Quot.sound
      refine ⟨stage F F.I.base p.1, F.I.le_refl _, stage_r F F.I.base p.1, ?_⟩
      unfold mulRep
      dsimp only
      rw [mf_id, mf_one, (F.obj _).one_mul]
  mul_one a := by
    induction a using Quot.ind with
    | _ p =>
      apply Quot.sound
      refine ⟨stage F p.1 F.I.base, F.I.le_refl _, stage_l F p.1 F.I.base, ?_⟩
      unfold mulRep
      dsimp only
      rw [mf_id, mf_one, (F.obj _).mul_one]
  mul_assoc a b c := by
    induction a using Quot.ind with
    | _ p =>
    induction b using Quot.ind with
    | _ q =>
    induction c using Quot.ind with
    | _ r =>
      apply Quot.sound
      obtain ⟨K, s1, s2⟩ := F.I.directed (stage F (stage F p.1 q.1) r.1)
        (stage F p.1 (stage F q.1 r.1))
      refine ⟨K, s1, s2, ?_⟩
      unfold mulRep
      dsimp only
      simp only [mf_mul, ← mf_comp]
      exact (F.obj K).mul_assoc _ _ _

noncomputable def colCocone : Cocone monCat F where
  apex := ColM F
  ι i := ⟨fun x => Quot.mk (Rel F) ⟨i, x⟩,
    Quot.sound ⟨stage F i F.I.base, stage_l F i F.I.base, stage_r F i F.I.base, by
      dsimp only
      rw [mf_one, mf_one]⟩,
    fun x y => Quot.sound ⟨stage F i i, stage_l F i i, F.I.le_refl _, by
      unfold mulRep
      dsimp only
      rw [mf_mul, mf_id]⟩⟩
  comm {i j} h := by
    apply monHom_ext
    intro x
    apply Quot.sound
    refine ⟨j, F.I.le_refl _, h, ?_⟩
    rw [mf_id]
    rfl

theorem c_comm (c : Cocone monCat F) {i k : F.I.Idx} (h : F.I.le i k) (x : (F.obj i).Carrier) :
    (c.ι k).toFun (mf F h x) = (c.ι i).toFun x :=
  congrArg (fun φ => MonHom.toFun φ x) (c.comm h)

def ImgM (c : Cocone monCat F) : MonoidData where
  Carrier := {y : c.apex.Carrier // ∃ i x, (c.ι i).toFun x = y}
  one := ⟨c.apex.one, F.I.base, (F.obj F.I.base).one, (c.ι F.I.base).map_one⟩
  mul a b := ⟨c.apex.mul a.1 b.1, by
    obtain ⟨i, x, hx⟩ := a.2
    obtain ⟨j, y, hy⟩ := b.2
    obtain ⟨k, hik, hjk⟩ := F.I.directed i j
    refine ⟨k, (F.obj k).mul (mf F hik x) (mf F hjk y), ?_⟩
    rw [(c.ι k).map_mul, c_comm, c_comm, hx, hy]⟩
  one_mul a := Subtype.ext (c.apex.one_mul a.1)
  mul_one a := Subtype.ext (c.apex.mul_one a.1)
  mul_assoc a b d := Subtype.ext (c.apex.mul_assoc a.1 b.1 d.1)

def imgCocone (c : Cocone monCat F) : Cocone monCat F where
  apex := ImgM F c
  ι i := ⟨fun x => ⟨(c.ι i).toFun x, i, x, rfl⟩, Subtype.ext (c.ι i).map_one,
    fun a b => Subtype.ext ((c.ι i).map_mul a b)⟩
  comm h := monHom_ext _ _ (fun x => Subtype.ext (c_comm F c h x))

theorem joint_surj (c : Cocone monCat F) (hc : IsColimit monCat F c) (y : c.apex.Carrier) :
    ∃ i x, (c.ι i).toFun x = y := by
  obtain ⟨m1, hm1, _⟩ := hc (imgCocone F c)
  obtain ⟨u, _, uq⟩ := hc c
  let incl : MonHom (ImgM F c) c.apex := ⟨fun z => z.1, rfl, fun _ _ => rfl⟩
  have e1 : monCat.comp incl m1 = u := uq _ (fun i => monHom_ext _ _ (fun x =>
    congrArg Subtype.val (congrArg (fun φ => MonHom.toFun φ x) (hm1 i))))
  have e2 : monCat.id c.apex = u := uq _ (fun i => monCat.id_comp _)
  have e3 := congrArg (fun φ => MonHom.toFun φ y) (e1.trans e2.symm)
  have h4 := (m1.toFun y).2
  rw [show (m1.toFun y).1 = y from e3] at h4
  exact h4

end Colim2

theorem pres : PreservesFilteredColimits freeMonAdj.R := by
  intro F c hc d
  have surj := joint_surj F c hc
  obtain ⟨m0, hm0, _⟩ := hc (colCocone F)
  let dq : Quot (Rel F) → d.apex := Quot.lift (fun p => d.ι p.1 p.2) (by
    intro p q ⟨k, hp, hq, e⟩
    have e1 := congrFun (d.comm hp) p.2
    have e2 := congrFun (d.comm hq) q.2
    exact e1.symm.trans ((congrArg (d.ι k) e).trans e2))
  have hmain : ∀ i, setCat.comp (fun y => dq (m0.toFun y)) ((mapCocone freeMonAdj.R F c).ι i) =
      d.ι i := by
    intro i
    funext x
    have h := congrArg (fun φ => MonHom.toFun φ x) (hm0 i)
    show dq (m0.toFun ((c.ι i).toFun x)) = d.ι i x
    rw [show m0.toFun ((c.ι i).toFun x) = Quot.mk (Rel F) ⟨i, x⟩ from h]
  refine ⟨fun y => dq (m0.toFun y), hmain, ?_⟩
  intro m' hm'
  funext y
  obtain ⟨i, x, rfl⟩ := surj y
  exact (congrFun (hm' i) x).trans (congrFun (hmain i) x).symm

end OMA.S_mo_468629.D195

namespace OMA.S_mo_468629.D195

theorem punit_cpt : IsCompact setCat PUnit := by
  intro F c hc
  constructor
  · intro f
    obtain ⟨m, _, uq⟩ := hc ⟨Prop, fun _ _ => True, fun _ => rfl⟩
    have e1 := uq (fun _ => True) (fun _ => rfl)
    have e2 := uq (fun y => ∃ i x, c.ι i x = y)
      (fun i => funext fun x => propext ⟨fun _ => trivial, fun _ => ⟨i, x, rfl⟩⟩)
    have h3 : ∃ i x, c.ι i x = f PUnit.unit := by
      have h := congrFun (e2.trans e1.symm) (f PUnit.unit)
      exact h ▸ trivial
    obtain ⟨i, x, hx⟩ := h3
    refine ⟨i, fun _ => x, funext fun u => ?_⟩
    cases u
    exact hx
  · intro i j g1 g2 e
    let d : Cocone setCat F :=
      { apex := ((k : F.I.Idx) × F.obj k) → Prop
        ι := fun i x p => ∃ (k : F.I.Idx) (hi : F.I.le i k) (hp : F.I.le p.1 k),
          F.map hi x = F.map hp p.2
        comm := fun {i j} h => by
          funext x p
          apply propext
          constructor
          · intro ⟨k, hj, hp, e⟩
            refine ⟨k, F.I.le_trans h hj, hp, ?_⟩
            rw [F.map_comp h hj]
            exact e
          · intro ⟨k, hi, hp, e⟩
            obtain ⟨K, a, b⟩ := F.I.directed j k
            refine ⟨K, a, F.I.le_trans hp b, ?_⟩
            have h1 := congrFun (F.map_comp h a) x
            have h2 := congrFun (F.map_comp hi b) x
            have h3 := congrFun (F.map_comp hp b) p.2
            show F.map a (F.map h x) = F.map (F.I.le_trans hp b) p.2
            rw [h3]
            show F.map a (F.map h x) = F.map b (F.map hp p.2)
            rw [← e]
            exact h1.symm.trans h2 }
    obtain ⟨m, hm, _⟩ := hc d
    have e0 := congrFun e PUnit.unit
    have h1 := congrFun (hm i) (g1 PUnit.unit)
    have h2 := congrFun (hm j) (g2 PUnit.unit)
    have h3 : d.ι i (g1 PUnit.unit) = d.ι j (g2 PUnit.unit) := by
      rw [← h1, ← h2]
      exact congrArg m e0
    have h4 : d.ι j (g2 PUnit.unit) ⟨j, g2 PUnit.unit⟩ :=
      ⟨j, F.I.le_refl j, F.I.le_refl j, rfl⟩
    rw [← h3] at h4
    obtain ⟨k, hi, hp, ek⟩ := h4
    refine ⟨k, hi, hp, funext fun u => ?_⟩
    cases u
    exact ek

def natDP : DirectedPoset where
  Idx := Nat
  le := fun a b => a ≤ b
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  base := 0
  directed := fun i j => ⟨i + j, Nat.le_add_right i j, Nat.le_add_left j i⟩

def finDiag : DirDiag setCat where
  I := natDP
  obj := fun n => {k : Nat // k < n}
  map := fun h x => ⟨x.1, Nat.lt_of_lt_of_le x.2 h⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def natCocone : Cocone setCat finDiag where
  apex := Nat
  ι := fun _ x => x.1
  comm := fun _ => rfl

theorem natColim : IsColimit setCat finDiag natCocone := by
  intro d
  refine ⟨fun (k : Nat) => d.ι (k + 1) ⟨k, Nat.lt_succ_self k⟩, ?_, ?_⟩
  · intro i
    funext x
    obtain ⟨k, hk⟩ := x
    have hle : natDP.le (k + 1) i := hk
    have h := congrFun (@Cocone.comm _ _ d (k + 1) i hle) ⟨k, Nat.lt_succ_self k⟩
    exact h.symm
  · intro m' hm'
    funext (k : Nat)
    exact congrFun (hm' (k + 1)) ⟨k, Nat.lt_succ_self k⟩

theorem nat_not_cpt : ¬ IsCompact setCat Nat := by
  intro h
  obtain ⟨i, g, e⟩ := (h finDiag natCocone natColim).1 (fun n => n)
  have h1 : (g i).1 = i := congrFun e i
  have h2 := (g i).2
  omega

end OMA.S_mo_468629.D195

namespace OMA.S_mo_468629.D195

def inclF {i j : Nat} (h : i ≤ j) (x : {k : Nat // k < i}) : {k : Nat // k < j} :=
  ⟨x.1, Nat.lt_of_lt_of_le x.2 h⟩

def finMonDiag : DirDiag monCat where
  I := natDP
  obj := fun n => freeMonObj {k : Nat // k < n}
  map := fun h => ⟨List.map (inclF h), rfl, fun _ _ => List.map_append⟩
  map_id := fun n => by
    apply monHom_ext
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (List.cons a) ih
  map_comp := fun hij hjk => by
    apply monHom_ext
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (List.cons _) ih

def monCocone : Cocone monCat finMonDiag where
  apex := freeMonObj Nat
  ι := fun _ => ⟨List.map Subtype.val, rfl, fun _ _ => List.map_append⟩
  comm := fun h => by
    apply monHom_ext
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (List.cons _) ih

theorem monColim : IsColimit monCat finMonDiag monCocone := by
  intro d
  let gk : Nat → d.apex.Carrier := fun k => (d.ι (k + 1)).toFun [⟨k, Nat.lt_succ_self k⟩]
  have hg : ∀ (n : Nat) (a : {k : Nat // k < n}), gk a.1 = (d.ι n).toFun [a] := by
    intro n a
    have hle : natDP.le (a.1 + 1) n := a.2
    have h := congrArg (fun φ => MonHom.toFun φ [⟨a.1, Nat.lt_succ_self a.1⟩])
      (@Cocone.comm _ _ d (a.1 + 1) n hle)
    exact h.symm
  refine ⟨freeMonAdj.toLeft gk, ?_, ?_⟩
  · intro n
    apply monHom_ext
    intro l
    induction l with
    | nil => exact ((d.ι n).map_one).symm
    | cons a l ih =>
      exact (congr (congrArg (MonoidData.mul d.apex) (hg n a)) ih).trans
        ((d.ι n).map_mul [a] l).symm
  · intro m' hm'
    apply monHom_ext
    intro l
    induction l with
    | nil => exact m'.map_one
    | cons k l ih =>
      have h := congrArg (fun φ => MonHom.toFun φ [⟨k, Nat.lt_succ_self k⟩]) (hm' (k + 1))
      exact (m'.map_mul [k] l).trans (congr (congrArg (MonoidData.mul d.apex) h) ih)

theorem listnat_not_cpt : ¬ IsCompact monCat (freeMonAdj.L.obj Nat) := by
  intro h
  obtain ⟨i, g, e⟩ := (h finMonDiag monCocone monColim).1 (monCat.id _)
  have h1 : List.map Subtype.val (g.toFun ([i] : List Nat)) = ([i] : List Nat) :=
    congrArg (fun φ : MonHom (freeMonObj Nat) (freeMonObj Nat) => φ.toFun ([i] : List Nat)) e
  revert h1
  generalize g.toFun [i] = l
  intro h1
  cases l with
  | nil => cases h1
  | cons x rest =>
    have h2 : x.1 = i := (List.cons.inj h1).1
    have h3 := x.2
    omega

theorem part4 : PreservesFilteredColimits freeMonAdj.R ∧
     IsCompact setCat PUnit ∧
     IsCompact monCat (freeMonAdj.L.obj PUnit) ∧
     ¬ IsCompact setCat Nat ∧
     ¬ IsCompact monCat (freeMonAdj.L.obj Nat) :=
  ⟨pres, punit_cpt, part1 setCat monCat freeMonAdj pres PUnit punit_cpt, nat_not_cpt,
    listnat_not_cpt⟩

end OMA.S_mo_468629.D195

theorem OMA.solution : type_of% @OMA.S_mo_468629.main :=
  ⟨OMA.S_mo_468629.D195.part1, OMA.S_mo_468629.D195.part2, OMA.S_mo_468629.D195.part3,
    OMA.S_mo_468629.D195.part4⟩

