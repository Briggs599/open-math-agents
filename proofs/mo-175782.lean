import OMAStatements.S_mo_175782

/-! Own proof of mo-175782. -/

namespace OMA.S_mo_175782.D191
open OMA.S_mo_175782

theorem pext {C : SmallCat} {Y Z : Presheaf C} {a b : PShHom Y Z}
    (h : ∀ c y, a.app c y = b.app c y) : a = b := by
  cases a; cases b; congr; funext c y; exact h c y

theorem isoSymm {A B : SimplicialSet} : IsSimplicialIso A B → IsSimplicialIso B A
  | ⟨f, g, h1, h2⟩ => ⟨g, f, h2, h1⟩

def smComp {A B D : SimplicialSet} (f : SimplicialMap A B) (g : SimplicialMap B D) :
    SimplicialMap A D where
  map n x := g.map n (f.map n x)
  map_face i x := by rw [f.map_face, g.map_face]
  map_degen i x := by rw [f.map_degen, g.map_degen]

theorem isoTrans {A B D : SimplicialSet} :
    IsSimplicialIso A B → IsSimplicialIso B D → IsSimplicialIso A D
  | ⟨f, g, h1, h2⟩, ⟨f', g', h1', h2'⟩ =>
    ⟨smComp f f', smComp g' g, fun n x => by simp only [smComp]; rw [h1', h1],
      fun n y => by simp only [smComp]; rw [h2, h2']⟩

theorem compatMap {A B : SimplicialSet} (f : SimplicialMap A B) {n : Nat} (k : Fin (n + 2))
    (fs : ∀ i : Fin (n + 2), i ≠ k → A.obj n) (hc : HornCompat A k fs) :
    HornCompat B k (fun i hi => f.map n (fs i hi)) := by
  cases n with
  | zero => trivial
  | succ m =>
    intro i j hij hi hj
    rw [← f.map_face, ← f.map_face, hc i j hij hi hj]

theorem kanOfIso {A B : SimplicialSet} : IsSimplicialIso A B → IsKanComplex B →
    IsKanComplex A := by
  intro ⟨f, g, h1, _⟩ hB n k fs hc
  obtain ⟨y, hy⟩ := hB n k _ (compatMap f k fs hc)
  exact ⟨g.map _ y, fun i hi => by rw [← g.map_face, hy, h1]⟩

theorem prodKan (I : Type) (F : I → SimplicialSet) (hF : ∀ i, IsKanComplex (F i)) :
    IsKanComplex (ProdSSet I F) := by
  intro n k fs hc
  have hc' : ∀ j, HornCompat (F j) k (fun i hi => fs i hi j) := by
    intro j
    cases n with
    | zero => trivial
    | succ m =>
      intro i i' h hi hj
      exact congrFun (hc i i' h hi hj) j
  exact ⟨fun j => Classical.choose (hF j n k _ (hc' j)),
    fun i hi => funext fun j => Classical.choose_spec (hF j n k _ (hc' j)) i hi⟩

theorem unitIso (A : SimplicialSet) : IsSimplicialIso (ProdSSet Unit (fun _ => A)) A :=
  ⟨⟨fun _ x => x (), fun _ _ => rfl, fun _ _ => rfl⟩,
   ⟨fun _ x _ => x, fun _ _ => rfl, fun _ _ => rfl⟩,
   fun _ x => funext fun u => by cases u; rfl, fun _ _ => rfl⟩

structure NRep {C : SmallCat} (Y : Presheaf C) (I : Type) (ci : I → C.Obj) where
  gen : ∀ i, Y.obj (ci i)
  rep : ∀ {c}, Y.obj c → Σ i, C.Hom c (ci i)
  r1 : ∀ {c} (y : Y.obj c), Y.map (rep y).2 (gen (rep y).1) = y
  r2 : ∀ {c c'} (f : C.Hom c' c) (y : Y.obj c), rep (Y.map f y) = ⟨(rep y).1, C.comp f (rep y).2⟩
  r3 : ∀ i, rep (gen i) = ⟨i, C.id _⟩

section
variable {C : SmallCat} {Y : Presheaf C} {I : Type} {ci : I → C.Obj} (R : NRep Y I ci)
  (X : SimplicialPresheaf C)

def ev {n : Nat} {c : C.Obj} (x : ∀ i, (X.obj (ci i)).obj n) (s : Σ i, C.Hom c (ci i)) :
    (X.obj c).obj n := (X.res s.2).map n (x s.1)

def psi0 (n : Nat) (x : ∀ i, (X.obj (ci i)).obj n) : PShHom Y (levelPresheaf X n) where
  app c y := ev X x (R.rep y)
  naturality f y := by
    show _ = ev X x (R.rep (Y.map f y))
    rw [R.r2]; exact (X.res_comp _ _ _ _).symm

def Psi : SimplicialMap (ProdSSet I (fun i => X.obj (ci i))) (NaiveMapSpace Y X) where
  map n x := psi0 R X n x
  map_face i x := pext fun c y => (X.res _).map_face i _
  map_degen i x := pext fun c y => (X.res _).map_degen i _

def Phi : SimplicialMap (NaiveMapSpace Y X) (ProdSSet I (fun i => X.obj (ci i))) where
  map n η i := η.app (ci i) (R.gen i)
  map_face _ _ := rfl
  map_degen _ _ := rfl

theorem psiPhi (n : Nat) (η : (NaiveMapSpace Y X).obj n) : (Psi R X).map n ((Phi R X).map n η) = η :=
  pext fun c y => (η.naturality _ _).trans (congrArg (η.app c) (R.r1 y))

include R in
theorem repIso : IsSimplicialIso (NaiveMapSpace Y X) (ProdSSet I (fun i => X.obj (ci i))) :=
  ⟨Phi R X, Psi R X, psiPhi R X, fun n x => funext fun i => by
    show ev X x (R.rep (R.gen i)) = x i
    rw [R.r3]; exact X.res_id _ _ _⟩

def strictify (α : HoCone Y X) : (NaiveMapSpace Y X).obj 0 :=
  psi0 R X 0 (fun i => α.pt (ci i) (R.gen i))

def repInv : HoConePi0 Y X → Pi0 (NaiveMapSpace Y X) :=
  Quot.lift (fun α => Quot.mk _ (strictify R X α)) (fun α β h => by
    obtain ⟨E, h1, h0, _⟩ := h
    exact Quot.sound ⟨psi0 R X 1 (fun i => E _ (R.gen i)),
      ((Psi R X).map_face _ _).symm.trans
        (congrArg (psi0 R X 0) (funext fun i => h1 _ _)),
      ((Psi R X).map_face _ _).symm.trans
        (congrArg (psi0 R X 0) (funext fun i => h0 _ _))⟩)

include R in
theorem repPi0 : ∃ inv : HoConePi0 Y X → Pi0 (NaiveMapSpace Y X),
    (∀ a, inv (naiveToHoConePi0 Y X a) = a) ∧ (∀ b, naiveToHoConePi0 Y X (inv b) = b) := by
  refine ⟨repInv R X, fun a => ?_, fun b => ?_⟩
  · induction a using Quot.ind with
    | mk η => exact congrArg (Quot.mk _) (psiPhi R X 0 η)
  · induction b using Quot.ind with
    | mk α =>
      apply Quot.sound
      let E' := fun {c : C.Obj} (s : Σ i, C.Hom c (ci i)) => α.coh s.2 (R.gen s.1)
      refine ⟨fun c y => E' (R.rep y), fun c y => α.coh_src _ _,
        fun c y => (α.coh_tgt _ _).trans (congrArg (α.pt c) (R.r1 y)), fun {c' c} u y => ?_⟩
      refine ⟨(X.obj c').degen ⟨0, Nat.zero_lt_succ 1⟩ (E' (R.rep (Y.map u y))),
        α.coh2 u (R.rep y).2 (R.gen (R.rep y).1), ?_, ?_, ?_, ?_, ?_⟩
      · exact ((X.obj c').face_degen_gt (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
          ⟨0, Nat.zero_lt_succ 0⟩ (Nat.zero_lt_succ 0) _).trans
          (congrArg ((X.obj c').degen ⟨0, Nat.zero_lt_succ 0⟩) (α.coh_src _ _))
      · exact (X.obj c').face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ _
      · exact α.coh2_d2 _ _ _
      · exact (α.coh2_d0 _ _ _).trans (congrArg (α.coh u) (R.r1 y))
      · exact ((X.obj c').face_degen_eq_right ⟨0, Nat.zero_lt_succ 1⟩ _).trans
          ((congrArg E' (R.r2 u y)).trans (α.coh2_d1 _ _ _).symm)

end

def coprodR (C : SmallCat) (I : Type) (ci : I → C.Obj) : NRep (coprodRep C I ci) I ci where
  gen i := ⟨i, C.id _⟩
  rep y := y
  r1 y := by
    cases y with
    | mk i g => show (⟨i, C.comp g (C.id _)⟩ : Σ i, C.Hom _ (ci i)) = ⟨i, g⟩; rw [C.comp_id]
  r2 _ _ := rfl
  r3 _ := rfl

def yonR (C : SmallCat) (c : C.Obj) : NRep (yoneda C c) Unit (fun _ => c) where
  gen _ := C.id c
  rep y := ⟨(), y⟩
  r1 y := C.comp_id y
  r2 _ _ := rfl
  r3 _ := rfl

theorem pre_spec {C D : SmallCat} {k : Functor C D} (hk : IsFullyFaithful k) {c c0 : C.Obj}
    (y : D.Hom (k.obj c) (k.obj c0)) : k.map (Classical.choose ((hk c c0).2 y)) = y :=
  Classical.choose_spec ((hk c c0).2 y)

noncomputable def ffR {C D : SmallCat} (k : Functor C D) (hk : IsFullyFaithful k) (c0 : C.Obj) :
    NRep (restrictPSh k (yoneda D (k.obj c0))) Unit (fun _ => c0) where
  gen _ := D.id _
  rep y := ⟨(), Classical.choose ((hk _ c0).2 y)⟩
  r1 y := (D.comp_id _).trans (pre_spec hk y)
  r2 f y := by
    show (⟨(), _⟩ : Σ _ : Unit, _) = ⟨(), _⟩
    congr 1
    apply (hk _ _).1
    exact (pre_spec hk (D.comp (k.map f) y)).trans
      ((k.map_comp _ _).trans (congrArg (D.comp (k.map f)) (pre_spec hk y))).symm
  r3 _ := by
    show (⟨(), _⟩ : Σ _ : Unit, _) = ⟨(), _⟩
    congr 1
    apply (hk _ _).1
    exact (pre_spec hk _).trans (k.map_id _).symm

theorem part1 (C : SmallCat) (X : SimplicialPresheaf C) :
    (∀ c : C.Obj, IsSimplicialIso (NaiveMapSpace (yoneda C c) X) (X.obj c)) ∧
    (∀ (I : Type) (ci : I → C.Obj),
      IsSimplicialIso (NaiveMapSpace (coprodRep C I ci) X) (ProdSSet I (fun i => X.obj (ci i))) ∧
      (IsObjectwiseKan X → IsKanComplex (NaiveMapSpace (coprodRep C I ci) X)) ∧
      (∃ inv : HoConePi0 (coprodRep C I ci) X → Pi0 (NaiveMapSpace (coprodRep C I ci) X),
        (∀ a, inv (naiveToHoConePi0 (coprodRep C I ci) X a) = a) ∧
        (∀ b, naiveToHoConePi0 (coprodRep C I ci) X (inv b) = b))) :=
  ⟨fun c => isoTrans (repIso (yonR C c) X) (unitIso _), fun I ci =>
    ⟨repIso (coprodR C I ci) X,
     fun hX => kanOfIso (repIso (coprodR C I ci) X) (prodKan _ _ fun i => hX _),
     repPi0 (coprodR C I ci) X⟩⟩

theorem part3 (C D : SmallCat) (k : Functor C D) (hk : IsFullyFaithful k)
    (X : SimplicialPresheaf C) (c0 : C.Obj) :
    IsSimplicialIso (NaiveMapSpace (restrictPSh k (yoneda D (k.obj c0))) X) (X.obj c0) ∧
    (∃ inv : HoConePi0 (restrictPSh k (yoneda D (k.obj c0))) X →
        Pi0 (NaiveMapSpace (restrictPSh k (yoneda D (k.obj c0))) X),
      (∀ a, inv (naiveToHoConePi0 (restrictPSh k (yoneda D (k.obj c0))) X a) = a) ∧
      (∀ b, naiveToHoConePi0 (restrictPSh k (yoneda D (k.obj c0))) X (inv b) = b)) :=
  ⟨isoTrans (repIso (ffR k hk c0) X) (unitIso _), repPi0 (ffR k hk c0) X⟩

theorem isoRefl (A : SimplicialSet) : IsSimplicialIso A A :=
  ⟨⟨fun _ x => x, fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ x => x, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

section
variable (C : SmallCat) {c a b : C.Obj} (u : C.Hom c a) (v : C.Hom c b) (X : SimplicialPresheaf C)

theorem glueEq : (Quot.mk (PushoutRel u v c) (Sum.inl (C.comp u (C.id a)))) =
    Quot.mk _ (Sum.inr (C.comp v (C.id b))) := by
  rw [C.comp_id, C.comp_id]
  have h := Quot.sound (PushoutRel.glue (u := u) (v := v) (C.id c))
  rwa [C.id_comp, C.id_comp] at h

def Phi4 : SimplicialMap (NaiveMapSpace (PushoutRep C u v) X) (PullbackSSet (X.res u) (X.res v)) where
  map n η := ⟨(η.app a (Quot.mk _ (Sum.inl (C.id a))), η.app b (Quot.mk _ (Sum.inr (C.id b)))),
    (η.naturality u (Quot.mk _ (Sum.inl (C.id a)))).trans ((congrArg (η.app c) (glueEq C u v)).trans
      (η.naturality v (Quot.mk _ (Sum.inr (C.id b)))).symm)⟩
  map_face _ _ := rfl
  map_degen _ _ := rfl

def pv {n : Nat} (w : (PullbackSSet (X.res u) (X.res v)).obj n) {z : C.Obj} :
    Sum (C.Hom z a) (C.Hom z b) → (X.obj z).obj n :=
  Sum.elim (fun g => (X.res g).map n w.1.1) (fun g => (X.res g).map n w.1.2)

def psi4 (n : Nat) (w : (PullbackSSet (X.res u) (X.res v)).obj n) :
    PShHom (PushoutRep C u v) (levelPresheaf X n) where
  app z q := Quot.lift (pv C u v X w) (fun _ _ h => by
    cases h with
    | glue w' =>
      show (X.res (C.comp w' u)).map n _ = (X.res (C.comp w' v)).map n _
      rw [X.res_comp, X.res_comp, w.2]) q
  naturality f q := by
    induction q using Quot.ind with
    | mk s => cases s <;> exact (X.res_comp _ _ _ _).symm

def Psi4 : SimplicialMap (PullbackSSet (X.res u) (X.res v)) (NaiveMapSpace (PushoutRep C u v) X) where
  map n w := psi4 C u v X n w
  map_face i w := pext fun z q => by
    induction q using Quot.ind with
    | mk s => cases s <;> exact (X.res _).map_face _ _
  map_degen i w := pext fun z q => by
    induction q using Quot.ind with
    | mk s => cases s <;> exact (X.res _).map_degen _ _

theorem psiPhi4 (n : Nat) (η : (NaiveMapSpace (PushoutRep C u v) X).obj n) :
    (Psi4 C u v X).map n ((Phi4 C u v X).map n η) = η := by
  apply pext; intro z q
  induction q using Quot.ind with
  | mk s =>
    cases s with
    | inl g =>
      exact (η.naturality g _).trans
        (congrArg (η.app z) (congrArg (Quot.mk _) (congrArg Sum.inl (C.comp_id g))))
    | inr g =>
      exact (η.naturality g _).trans
        (congrArg (η.app z) (congrArg (Quot.mk _) (congrArg Sum.inr (C.comp_id g))))

theorem pushIso : IsSimplicialIso (NaiveMapSpace (PushoutRep C u v) X)
    (PullbackSSet (X.res u) (X.res v)) :=
  ⟨Phi4 C u v X, Psi4 C u v X, psiPhi4 C u v X,
    fun n w => Subtype.ext (Prod.ext (X.res_id _ _ _) (X.res_id _ _ _))⟩
end

theorem fin2 (i : Fin 2) : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
  rcases i with ⟨_ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

theorem fin3 (i : Fin 3) : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
  rcases i with ⟨_ | _ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

section
variable {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T)

theorem pbKan (hS : IsKanComplex S) (hp : IsKanFibration p) :
    IsKanComplex (PullbackSSet f p) := by
  intro n k fs hc
  have c1 : HornCompat S k (fun i hi => (fs i hi).1.1) := by
    cases n with
    | zero => trivial
    | succ m => intro i j h hi hj; exact congrArg (fun z => z.1.1) (hc i j h hi hj)
  have c2 : HornCompat X k (fun i hi => (fs i hi).1.2) := by
    cases n with
    | zero => trivial
    | succ m => intro i j h hi hj; exact congrArg (fun z => z.1.2) (hc i j h hi hj)
  obtain ⟨A, hA⟩ := hS n k _ c1
  obtain ⟨B, hB1, hB2⟩ := hp n k (f.map _ A) _ c2 (fun i hi =>
    (fs i hi).2.symm.trans ((congrArg (f.map n) (hA i hi)).symm.trans (f.map_face i A)))
  exact ⟨⟨(A, B), hB1.symm⟩, fun i hi => Subtype.ext (Prod.ext (hA i hi) (hB2 i hi))⟩

theorem liftE (hp : IsKanFibration p) (e : T.obj 1) (x : X.obj 0)
    (h : T.face ⟨0, by decide⟩ e = p.map 0 x) :
    ∃ y : X.obj 1, p.map 1 y = e ∧ X.face ⟨0, by decide⟩ y = x := by
  obtain ⟨y, h1, h2⟩ := hp 0 ⟨1, by decide⟩ e (fun _ _ => x) trivial (fun i hi => by
    rcases fin2 i with rfl | rfl
    · exact h.symm
    · exact (hi rfl).elim)
  exact ⟨y, h1, h2 _ (by decide)⟩

theorem conn (hp : IsKanFibration p) (o o' : HoPullbackObj f p) (h : HoPullbackEdge f p o o')
    (y y' : X.obj 1) (hy : p.map 1 y = o.edge) (hy0 : X.face ⟨0, by decide⟩ y = o.x)
    (hy' : p.map 1 y' = o'.edge) (hy0' : X.face ⟨0, by decide⟩ y' = o'.x) :
    ∃ (e : S.obj 1) (β : X.obj 1), f.map 1 e = p.map 1 β ∧
      S.face ⟨1, by decide⟩ e = o.s ∧ S.face ⟨0, by decide⟩ e = o'.s ∧
      X.face ⟨1, by decide⟩ β = X.face ⟨1, by decide⟩ y ∧
      X.face ⟨0, by decide⟩ β = X.face ⟨1, by decide⟩ y' := by
  obtain ⟨eS, eX, σ0, σ1, hs1, hs0, hx1, hx0, a2, a0, b2, b0, d⟩ := h
  obtain ⟨θ, hθ, hθf⟩ := hp 1 ⟨1, by decide⟩ σ0 (fun i _ => if i.val = 0 then eX else y)
    (by
      intro i j hij hi hj
      rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl
      · exact (hj rfl).elim
      · exact hy0.trans hx1.symm
      · exact absurd hij (by decide)
      · exact (hi rfl).elim)
    (fun i hi => by
      rcases fin3 i with rfl | rfl | rfl
      · exact a0.symm
      · exact (hi rfl).elim
      · exact hy.trans a2.symm)
  have f0 := hθf ⟨0, by decide⟩ (by decide)
  have f2 := hθf ⟨2, by decide⟩ (by decide)
  have α1 : X.face ⟨1, by decide⟩ (X.face ⟨1, by decide⟩ θ) = X.face ⟨1, by decide⟩ y :=
    (X.face_face (n := 0) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) θ).symm.trans
      (congrArg (X.face _) f2)
  have α0 : X.face ⟨0, by decide⟩ (X.face ⟨1, by decide⟩ θ) = o'.x :=
    (X.face_face (n := 0) ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) θ).trans
      ((congrArg (X.face _) f0).trans hx0)
  obtain ⟨θ', hθ', hθf'⟩ := hp 1 ⟨2, by decide⟩ σ1
    (fun i _ => if i.val = 0 then y' else X.face ⟨1, by decide⟩ θ)
    (by
      intro i j hij hi hj
      rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl
      · exact α0.trans hy0'.symm
      · exact (hj rfl).elim
      · exact absurd hij (by decide)
      · exact (hj rfl).elim)
    (fun i hi => by
      rcases fin3 i with rfl | rfl | rfl
      · exact hy'.trans b0.symm
      · exact ((p.map_face _ θ).trans (congrArg (T.face _) hθ)).trans d
      · exact (hi rfl).elim)
  have g0 := hθf' ⟨0, by decide⟩ (by decide)
  have g1 := hθf' ⟨1, by decide⟩ (by decide)
  refine ⟨eS, X.face ⟨2, by decide⟩ θ', b2.symm.trans
      ((congrArg (T.face _) hθ').symm.trans (p.map_face _ θ').symm), hs1, hs0, ?_, ?_⟩
  · exact (X.face_face (n := 0) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) θ').trans
      ((congrArg (X.face _) g1).trans α1)
  · exact (X.face_face (n := 0) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) θ').trans
      (congrArg (X.face _) g0)

end

section
variable {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T)
  (hp : IsKanFibration p)

noncomputable def lif (o : HoPullbackObj f p) : X.obj 1 := Classical.choose (liftE p hp o.edge o.x o.tgt)

theorem lif1 (o : HoPullbackObj f p) : p.map 1 (lif f p hp o) = o.edge :=
  (Classical.choose_spec (liftE p hp o.edge o.x o.tgt)).1

theorem lif0 (o : HoPullbackObj f p) : X.face ⟨0, by decide⟩ (lif f p hp o) = o.x :=
  (Classical.choose_spec (liftE p hp o.edge o.x o.tgt)).2

noncomputable def gp0 (o : HoPullbackObj f p) : (PullbackSSet f p).obj 0 :=
  ⟨(o.s, X.face ⟨1, by decide⟩ (lif f p hp o)),
    o.src.symm.trans ((congrArg (T.face _) (lif1 f p hp o)).symm.trans (p.map_face _ _).symm)⟩

noncomputable def pbInv : HoPullbackPi0 f p → Pi0 (PullbackSSet f p) :=
  Quot.lift (fun o => Quot.mk _ (gp0 f p hp o)) (fun o o' h => by
    obtain ⟨e, β, he, h1, h0, hb1, hb0⟩ :=
      conn f p hp o o' h _ _ (lif1 f p hp o) (lif0 f p hp o) (lif1 f p hp o') (lif0 f p hp o')
    exact Quot.sound ⟨⟨(e, β), he⟩, Subtype.ext (Prod.ext h1 hb1), Subtype.ext (Prod.ext h0 hb0)⟩)

include hp in
theorem pbPi0 : ∃ inv : HoPullbackPi0 f p → Pi0 (PullbackSSet f p),
    (∀ x, inv (strictToHoPullbackPi0 f p x) = x) ∧
    (∀ y, strictToHoPullbackPi0 f p (inv y) = y) := by
  refine ⟨pbInv f p hp, fun x => ?_, fun y => ?_⟩
  · induction x using Quot.ind with
    | mk w =>
      apply Quot.sound
      let o : HoPullbackObj f p := ⟨w.val.1, w.val.2, T.degen ⟨0, Nat.zero_lt_succ 0⟩ (f.map 0 w.val.1),
        T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ _,
        (T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ _).trans w.property⟩
      exact ⟨⟨(S.degen ⟨0, by decide⟩ w.val.1, lif f p hp o),
        (f.map_degen _ _).trans (lif1 f p hp o).symm⟩,
        Subtype.ext (Prod.ext (S.face_degen_eq_right ⟨0, by decide⟩ _) rfl),
        Subtype.ext (Prod.ext (S.face_degen_eq_left ⟨0, by decide⟩ _) (lif0 f p hp o))⟩
  · induction y using Quot.ind with
    | mk o =>
      apply Quot.sound
      refine ⟨S.degen ⟨0, by decide⟩ o.s, lif f p hp o, T.degen ⟨0, by decide⟩ o.edge,
        T.degen ⟨0, by decide⟩ o.edge, S.face_degen_eq_right ⟨0, by decide⟩ _,
        S.face_degen_eq_left ⟨0, by decide⟩ _, rfl, lif0 f p hp o, ?_,
        (T.face_degen_eq_left ⟨0, by decide⟩ _).trans (lif1 f p hp o).symm, ?_,
        T.face_degen_eq_left ⟨0, by decide⟩ _, rfl⟩
      · exact (T.face_degen_gt (n := 0) ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) _).trans
          (congrArg (T.degen _) o.src)
      · exact (T.face_degen_gt (n := 0) ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) _).trans
          ((congrArg (T.degen _) o.src).trans (f.map_degen _ _).symm)
end

theorem part4 (C : SmallCat) {c a b : C.Obj} (u : C.Hom c a) (v : C.Hom c b)
    (X : SimplicialPresheaf C) :
    IsSimplicialIso (NaiveMapSpace (PushoutRep C u v) X) (PullbackSSet (X.res u) (X.res v)) ∧
    (IsObjectwiseKan X → IsKanFibration (X.res v) →
      IsKanComplex (NaiveMapSpace (PushoutRep C u v) X) ∧
      ∃ inv : HoPullbackPi0 (X.res u) (X.res v) → Pi0 (PullbackSSet (X.res u) (X.res v)),
        (∀ x, inv (strictToHoPullbackPi0 (X.res u) (X.res v) x) = x) ∧
        (∀ y, strictToHoPullbackPi0 (X.res u) (X.res v) (inv y) = y)) :=
  ⟨pushIso C u v X, fun hX hp =>
    ⟨kanOfIso (pushIso C u v X) (pbKan _ _ (hX a) hp), pbPi0 _ _ hp⟩⟩

theorem cofV {n : Nat} (i : Fin (n + 2)) (u : Fin (n + 1)) :
    (coface i u).val = if u.val < i.val then u.val else u.val + 1 := by
  unfold coface; split <;> rfl

def preI {m : Nat} (j v : Fin (m + 3)) : Fin (m + 2) :=
  ⟨if v.val < j.val then v.val else v.val - 1, by have := v.isLt; split <;> omega⟩

theorem kanIB : IsKanComplex IndiscreteBool := by
  intro n k fs hc
  have key : ∀ a b (h : a = b) (ha : a ≠ k) (hb : b ≠ k), fs a ha = fs b hb := by
    intro a b h ha hb; subst h; rfl
  cases n with
  | zero =>
    have hk := k.isLt
    have hj : (⟨1 - k.val, by omega⟩ : Fin 2) ≠ k := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    refine ⟨fun _ => fs _ hj ⟨0, by decide⟩, fun i hi => funext fun u => ?_⟩
    have hik : i.val ≠ k.val := fun h => hi (Fin.ext h)
    have := i.isLt
    rw [key i _ (Fin.ext (by dsimp only; omega)) hi hj]
    exact congrArg (fs _ hj) (Fin.ext (by have := u.isLt; show 0 = u.val; omega))
  | succ m =>
    let F : Fin (m + 3) → Fin (m + 2) → Bool := fun i => if h : i = k then fun _ => false else fs i h
    have hF : ∀ i (hi : i ≠ k), F i = fs i hi := fun i hi => dif_neg hi
    have cF : ∀ (a b : Fin (m + 2)), a.val ≤ b.val → a.castSucc ≠ k → b.succ ≠ k → ∀ w,
        F b.succ (coface a w) = F a.castSucc (coface b w) := by
      intro a b h ha hb w
      rw [hF _ ha, hF _ hb]
      exact congrFun (hc a b h ha hb) w
    have vc : ∀ i j v : Fin (m + 3), i ≠ k → j ≠ k → v ≠ i → v ≠ j → i.val < j.val →
        F i (preI i v) = F j (preI j v) := by
      intro i j v hik hjk hvi hvj hij
      have h1 : v.val ≠ i.val := fun h => hvi (Fin.ext h)
      have h2 : v.val ≠ j.val := fun h => hvj (Fin.ext h)
      have := v.isLt; have := j.isLt
      let a : Fin (m + 2) := ⟨i.val, by omega⟩
      let b : Fin (m + 2) := ⟨j.val - 1, by omega⟩
      let w : Fin (m + 1) := ⟨if v.val < i.val then v.val else if v.val < j.val then v.val - 1
        else v.val - 2, by split <;> (try split) <;> omega⟩
      have e1 : a.castSucc = i := Fin.ext rfl
      have e3 : b.succ = j := Fin.ext (by simp only [Fin.val_succ, b]; omega)
      have e2 : coface b w = preI i v := Fin.ext (by
        rw [cofV]; simp only [preI, b, w]; repeat' split
        all_goals omega)
      have e4 : coface a w = preI j v := Fin.ext (by
        rw [cofV]; simp only [preI, a, w]; repeat' split
        all_goals omega)
      have := cF a b (by simp only [a, b]; omega) (by rw [e1]; exact hik) (by rw [e3]; exact hjk) w
      rw [e1, e2, e3, e4] at this
      exact this.symm
    have vc' : ∀ i j v : Fin (m + 3), i ≠ k → j ≠ k → v ≠ i → v ≠ j →
        F i (preI i v) = F j (preI j v) := by
      intro i j v hik hjk hvi hvj
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact vc i j v hik hjk hvi hvj h
      · rw [Fin.ext h]
      · exact (vc j i v hjk hik hvj hvi h).symm
    have hk := k.isLt
    let J : Fin (m + 3) → Fin (m + 3) := fun v =>
      ⟨if 0 ≠ k.val ∧ 0 ≠ v.val then 0 else if 1 ≠ k.val ∧ 1 ≠ v.val then 1 else 2,
        by split <;> (try split) <;> omega⟩
    have hJ : ∀ v, J v ≠ k ∧ v ≠ J v := fun v => by
      constructor <;> intro h <;> have := congrArg Fin.val h <;> simp only [J] at this <;>
        split at this <;> (try split at this) <;> omega
    refine ⟨fun v => F (J v) (preI (J v) v), fun i hi => funext fun u => ?_⟩
    show F (J (coface i u)) (preI (J (coface i u)) (coface i u)) = fs i hi u
    have hv : coface i u ≠ i := fun h => by
      have := congrArg Fin.val h; rw [cofV] at this; split at this <;> omega
    have hu : preI i (coface i u) = u := Fin.ext (by
      have := u.isLt
      simp only [preI, cofV]; repeat' split
      all_goals omega)
    rw [vc' _ i _ (hJ _).1 hi (hJ _).2 hv, hu, hF i hi]

theorem kanD0 : IsKanComplex Delta0 := fun _ _ _ _ => ⟨PUnit.unit, fun _ _ => rfl⟩

def pt0 : HoPullbackObj (CounterX.res CospanHom.u) (CounterX.res CospanHom.v) :=
  ⟨PUnit.unit, PUnit.unit, fun z => decide (z.val = 1),
    funext fun u => match u with | ⟨0, _⟩ => rfl,
    funext fun u => match u with | ⟨0, _⟩ => rfl⟩

theorem part5 :
    IsFullyFaithful cospanToCone ∧ IsObjectwiseKan CounterX ∧
      (∀ n : Nat,
        (NaiveMapSpace (restrictPSh cospanToCone (yoneda ConeCat ConeObj.d)) CounterX).obj n →
          False) ∧
      (∃ p : HoPullbackPi0 (CounterX.res CospanHom.u) (CounterX.res CospanHom.v),
        ∀ q : HoPullbackPi0 (CounterX.res CospanHom.u) (CounterX.res CospanHom.v), q = p) := by
  refine ⟨fun a b => ⟨fun f g h => ?_, fun h => ?_⟩, fun x => ?_, fun n η => ?_,
    ⟨Quot.mk _ pt0, fun q => ?_⟩⟩
  · cases f <;> cases g <;> first | rfl | cases h
  · revert h; cases a <;> cases b <;> intro h <;> cases h <;>
      first | exact ⟨CospanHom.id _, rfl⟩ | exact ⟨CospanHom.u, rfl⟩ | exact ⟨CospanHom.v, rfl⟩
  · cases x
    · exact kanIB
    · exact kanD0
    · exact kanD0
  · have h1 := η.naturality (a := CospanObj.c) (b := CospanObj.a) CospanHom.u ConeHom.ad
    have h2 := η.naturality (a := CospanObj.c) (b := CospanObj.b) CospanHom.v ConeHom.bd
    have := congrFun (h1.trans h2.symm) ⟨0, Nat.zero_lt_succ n⟩
    exact Bool.noConfusion this
  · induction q using Quot.ind with
    | mk o =>
      cases o with
      | mk s x e hs ht =>
        cases s; cases x
        have : e = fun z => decide (z.val = 1) := funext fun z => match z with
          | ⟨0, _⟩ => congrFun hs ⟨0, by decide⟩
          | ⟨1, _⟩ => congrFun ht ⟨0, by decide⟩
        subst this; rfl

theorem mainProof : type_of% @OMA.S_mo_175782.main :=
  ⟨part1, fun _ _ _ _ _ => isoRefl _, part3, fun C _ _ _ u v X => part4 C u v X, part5⟩

end OMA.S_mo_175782.D191

theorem OMA.solution : type_of% @OMA.S_mo_175782.main := by
  exact OMA.S_mo_175782.D191.mainProof
