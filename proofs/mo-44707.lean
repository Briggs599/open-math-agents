import OMAStatements.S_mo_44707

namespace OMA.DC
open OMA.S_mo_44707
section
abbrev H {C : SmallCat} := C.Hom
abbrev M {C : SmallCat} {a b c} (f : C.Hom a b) (g : C.Hom b c) := C.comp f g
variable {C : SmallCat} {D : EdgeSymDoubleCat C}
theorem li {a b} (f : H a b) : M (C.id a) f = f := C.id_comp f
theorem ri {a b} (f : H a b) : M f (C.id b) = f := C.comp_id f
theorem as {a b c d : C.Obj} {f : H a b} {g : H b c} {h : H c d} {x y} (p : M f g = x) (q : M g h = y) :
    M x h = M f y := by subst p q; exact C.comp_assoc f g h
def hc {a b e c d f} {t₁ : H a b} {t₂ : H b e} {b₁ : H c d} {b₂ : H d f} {l : H a c} {m : H b d} {r : H e f} (α : D.Sq t₁ b₁ l m) (β : D.Sq t₂ b₂ m r) {t : H a e} {bt : H c f} (p : M t₁ t₂ = t) (q : M b₁ b₂ = bt) : D.Sq t bt l r := castSqCore p q rfl rfl (D.compH α β)
def vc {a b c d e f} {t : H a b} {m : H c d} {bt : H e f} {l₁ : H a c} {l₂ : H c e} {r₁ : H b d} {r₂ : H d f} (α : D.Sq t m l₁ r₁) (β : D.Sq m bt l₂ r₂) {l : H a e} {r : H b f} (p : M l₁ l₂ = l) (q : M r₁ r₂ = r) : D.Sq t bt l r :=
  castSqCore rfl rfl p q (D.compV α β)
theorem hcc {a b e c d f} {t₁ : H a b} {t₂ : H b e} {b₁ : H c d} {b₂ : H d f} {l : H a c} {m : H b d} {r : H e f} {α α' : D.Sq t₁ b₁ l m} {β β' : D.Sq t₂ b₂ m r} {t : H a e} {bt : H c f} {p : M t₁ t₂ = t} {q : M b₁ b₂ = bt} (h : α = α') (k : β = β') : hc α β p q = hc α' β' p q := by
  subst h k; rfl
theorem vcc {a b c d e f} {t : H a b} {m : H c d} {bt : H e f} {l₁ : H a c} {l₂ : H c e} {r₁ : H b d} {r₂ : H d f} {α α' : D.Sq t m l₁ r₁} {β β' : D.Sq m bt l₂ r₂} {l : H a e} {r : H b f} {p : M l₁ l₂ = l} {q : M r₁ r₂ = r} (h : α = α') (k : β = β') : vc α β p q = vc α' β' p q := by
  subst h k; rfl
variable {a b c d} {t : H a b} {bt : H c d} {l : H a c} {r : H b d}
theorem hl (α : D.Sq t bt l r) (p q) : hc (D.idH l) α p q = α := D.idH_compH α
theorem hr (α : D.Sq t bt l r) (p q) : hc α (D.idH r) p q = α := D.compH_idH α
theorem vl (α : D.Sq t bt l r) (p q) : vc (D.idV t) α p q = α := D.idV_compV α
theorem vr (α : D.Sq t bt l r) (p q) : vc α (D.idV bt) p q = α := D.compV_idV α
theorem ha {a b e g c d f h} {t₁ : H a b} {t₂ : H b e} {t₃ : H e g} {b₁ : H c d} {b₂ : H d f} {b₃ : H f h} {l : H a c} {m₁ : H b d} {m₂ : H e f} {r : H g h} (α : D.Sq t₁ b₁ l m₁) (β : D.Sq t₂ b₂ m₁ m₂) (γ : D.Sq t₃ b₃ m₂ r) {x x' y y' z w} (p : _ = x) (q : _ = x') (p' : _ = y) (q' : _ = y') (u : _ = z) (v : _ = w) (u' : _ = z) (v' : _ = w) : hc (hc α β p q) γ u v = hc α (hc β γ p' q') u' v' := by
  subst p q p' q' u' v'; exact D.compH_assoc α β γ
theorem va {a b c d e f g h} {t : H a b} {m₁ : H c d} {m₂ : H e f} {bt : H g h} {l₁ : H a c} {l₂ : H c e} {l₃ : H e g} {r₁ : H b d} {r₂ : H d f} {r₃ : H f h} (α : D.Sq t m₁ l₁ r₁) (β : D.Sq m₁ m₂ l₂ r₂) (γ : D.Sq m₂ bt l₃ r₃) {x x' y y' z w} (p : _ = x) (q : _ = x') (p' : _ = y) (q' : _ = y') (u : _ = z) (v : _ = w) (u' : _ = z) (v' : _ = w) : vc (vc α β p q) γ u v = vc α (vc β γ p' q') u' v' := by
  subst p q p' q' u' v'; exact D.compV_assoc α β γ
theorem ix {a b e c d f g h i} {t₁ : H a b} {t₂ : H b e} {m₁ : H c d} {m₂ : H d f} {b₁ : H g h} {b₂ : H h i} {l₁ : H a c} {l₂ : H c g} {c₁ : H b d} {c₂ : H d h} {r₁ : H e f} {r₂ : H f i} (α : D.Sq t₁ m₁ l₁ c₁) (β : D.Sq t₂ m₂ c₁ r₁) (γ : D.Sq m₁ b₁ l₂ c₂) (δ : D.Sq m₂ b₂ c₂ r₂) {t m bt l k r} (p : _ = t) (q : _ = m) (w : _ = bt) (x : _ = l) (y : _ = r) (z : _ = k) : vc (hc α β p q) (hc γ δ q w) x y = hc (vc α γ x z) (vc β δ z y) p w := by
  subst p q w x y z; exact D.interchange α β γ δ
theorem hv {a b e} {f : H a b} {g : H b e} {h} (p q : M f g = h) : hc (D.idV f) (D.idV g) p q = D.idV h := by subst p; exact D.idV_compH f g
def A (Γ : ConnectionPair D) {a b d} (t : H a b) (r : H b d) {k} (h : M t r = k) : D.Sq t k (C.id a) r := hc (D.idV t) (Γ.plus r) (ri t) h
def B (Γ : ConnectionPair D) {a c d} (l : H a c) (b : H c d) {k} (h : M l b = k) : D.Sq k b l (C.id d) := hc (Γ.minus l) (D.idV b) h (li b)
def th (Γ : ConnectionPair D) {k} (h : M t r = k) (h' : M l bt = k) : D.Sq t bt l r := vc (A Γ t r h) (B Γ l bt h') (li l) (ri r)
variable (Γ : ConnectionPair D)
theorem hA {a b c d} {t₁ : H a b} {t₂ : H b c} {r : H c d} {k₂ t k} (h : M t₂ r = k₂) (p : _ = t) (q : _ = k) (h' : M t r = k) : hc (D.idV t₁) (A Γ t₂ r h) p q = A Γ t r h' :=
  (ha _ _ _ p p _ _ (ri t) h' p q).symm.trans (hcc (hv _ _) rfl)
theorem hB {a b c d} {l : H a b} {b₁ : H b c} {b₂ : H c d} {k₁ b k} (h : M l b₁ = k₁) (p : _ = k) (q : _ = b) (h' : M l b = k) : hc (B Γ l b₁ h) (D.idV b₂) p q = B Γ l b h' :=
  (ha _ _ _ _ _ q q p q h' (li b)).trans (hcc rfl (hv _ _))
theorem cc {a b} (f : H a b) (p q) : hc (Γ.plus f) (Γ.minus f) p q = D.idV f :=
  Γ.cancelH f
theorem AB {a b c d} {t : H a b} {m : H b c} {b₂ : H c d} {k₁ k₂ k} (h : M t m = k₁) (h' : M m b₂ = k₂) (p : M t k₂ = k) (q : M k₁ b₂ = k) : hc (A Γ t m h) (B Γ m b₂ h') p q = D.idV k :=
  (ha (D.idV t) (Γ.plus m) (B Γ m b₂ h') (ri t) h (li k₂) h' p q p p).trans
    ((hcc rfl ((ha (Γ.plus m) (Γ.minus m) (D.idV b₂) (li m) (ri m) h' (li b₂)
      h' h' (li k₂) h').symm.trans ((hcc (cc Γ m _ _) rfl).trans (hv _ _)))).trans (hv _ _))
theorem thH {a b e c d f} {t₁ : H a b} {t₂ : H b e} {b₁ : H c d} {b₂ : H d f} {l : H a c} {m : H b d} {r : H e f} {k₁ k₂ k t bt} (h₁ : M t₁ m = k₁) (h₁' : M l b₁ = k₁) (h₂ : M t₂ r = k₂) (h₂' : M m b₂ = k₂) (p : _ = t) (q : _ = bt) (h : M t r = k) (h' : M l bt = k) : hc (th Γ h₁ h₁') (th Γ h₂ h₂') p q = th Γ h h' := by
  have x : M t₁ k₂ = k := (as p h₂).symm.trans h
  have y : M k₁ b₂ = k := (as h₁' q).trans h'
  have e₁ := vl (th Γ h₁ h₁') (li l) (li m)
  have e₂ : th Γ h₂ h₂' = vc (A Γ t₂ r h₂) (vc (B Γ m b₂ h₂') (D.idV b₂) (ri m) (ri _)) (li m) (ri r) := vcc rfl (vr _ _ _).symm
  refine (hcc e₁.symm e₂).trans ((ix _ _ _ _ p x q _ _ _).symm.trans
    (vcc (hA Γ h₂ p x h) ((ix _ _ _ _ x y q _ (ri _) _).symm.trans ?_)))
  exact (vcc (AB Γ h₁ h₂' x y) (hB Γ h₁' y q h')).trans (vl _ _ _)
theorem BA {a b c d} {l : H a b} {m : H b c} {r : H c d} {k₁ k₂ k} (h₁ : M l m = k₁) (h₂ : M m r = k₂) (u : M k₁ r = k) (v : M l k₂ = k) : vc (B Γ l m h₁) (A Γ m r h₂) (ri l) (li r) =
      vc (A Γ k₁ r u) (B Γ l k₂ v) (li l) (ri r) := by
  have e₁ : A Γ m r h₂ = hc (D.idV (C.id b)) (A Γ m r h₂) (li m) (li k₂) := by
    rw [← D.idH_idV]; exact (hl _ _ _).symm
  have i := li (C.id b)
  exact ((vcc rfl e₁).trans (ix _ _ _ _ _ _ _ _ _ i)).trans
    ((hcc ((vr _ _ _).trans (vl _ (li l) i).symm) ((vl _ _ _).trans (vr _ _ (ri r)).symm)).trans
      ((ix _ _ _ _ h₁ v (li k₂) _ _ _).symm.trans (vcc (hA Γ h₂ h₁ v u) rfl)))
theorem AA {a b c d} {t : H a b} {r₁ : H b c} {r₂ : H c d} {k₁ k r} (h : M t r₁ = k₁) (h' : M k₁ r₂ = k) (p : _ = r) (q : M t r = k) : vc (A Γ t r₁ h) (A Γ k₁ r₂ h') (li _) p = A Γ t r q := by
  have i := li (C.id b)
  subst p
  have e := Γ.plus_comp r₁ r₂
  have x := (as h rfl).symm.trans h'
  exact ((vcc rfl (hA Γ rfl h x h').symm).trans (ix _ _ _ _ _ _ _ _ _ i)).trans
    (hcc (vl _ _ _) e)
theorem BB {a b c d} {l₁ : H a b} {l₂ : H b c} {b : H c d} {k₂ k l} (h : M l₂ b = k₂) (h' : M l₁ k₂ = k) (p : _ = l) (q : M l b = k) : vc (B Γ l₁ k₂ h') (B Γ l₂ b h) p (li _) = B Γ l b q := by
  have i := li (C.id c)
  subst p
  have e := Γ.minus_comp l₁ l₂
  have x := (as rfl h).trans h'
  exact ((vcc (hB Γ rfl x h h').symm rfl).trans (ix _ _ _ _ _ _ _ _ _ i)).trans
    (hcc e (vl _ _ _))
theorem thV {a b c d e f} {t : H a b} {m : H c d} {bt : H e f} {l₁ : H a c} {l₂ : H c e} {r₁ : H b d} {r₂ : H d f} {k₁ k₂ k l r} (h₁ : M t r₁ = k₁) (h₁' : M l₁ m = k₁) (h₂ : M m r₂ = k₂) (h₂' : M l₂ bt = k₂) (p : _ = l) (q : _ = r) (h : M t r = k) (h' : M l bt = k) : vc (th Γ h₁ h₁') (th Γ h₂ h₂') p q = th Γ h h' := by
  have x : M k₁ r₂ = k := (as h₁ q).trans h
  have y : M l₁ k₂ = k := (as p h₂').symm.trans h'
  have i := li r₂
  have j := ri r₂
  refine (va _ _ _ _ _ p i _ _ (li l) q).trans ((vcc rfl ((va _ _ _ (ri l₁) i _ _ p j
    p i).symm.trans ((vcc (BA Γ h₁' h₂ x y) rfl).trans (va _ _ _ _ _ p (li _) _ _
    (li l) j)))).trans ?_)
  exact (va _ _ _ (li _) q _ _ _ (ri r) _ _).symm.trans
    (vcc (AA Γ h₁ x q h) (BB Γ h₂' y p h'))
theorem Ai (f : H a b) (h) : A Γ f (C.id b) h = D.idV f := (hcc rfl (Γ.plus_id b)).trans (hv _ _)
theorem Bi (f : H a b) (h) : B Γ (C.id a) f h = D.idV f := (hcc (Γ.minus_id a) rfl).trans (hv _ _)
theorem Ap (f : H a b) (h) : A Γ (C.id a) f h = Γ.plus f :=
  (hcc (D.idH_idV a).symm rfl).trans (hl _ _ _)
theorem Bm (f : H a b) (h) : B Γ f (C.id b) h = Γ.minus f :=
  (hcc rfl (D.idH_idV b).symm).trans (hr _ _ _)
theorem thI (f : H a b) (k) (h : M f (C.id b) = k) (h' : M (C.id a) f = k) : th Γ h h' = D.idV f := by
  have g := (ri f).symm.trans h
  subst g
  exact (vcc (Ai Γ f h) (Bi Γ f h')).trans (vl _ _ _)
theorem thJ (f : H a b) (k) (h : M (C.id a) f = k) (h' : M f (C.id b) = k) : th Γ h h' = D.idH f := by
  have g := (li f).symm.trans h
  subst g
  exact (vcc (Ap Γ f h) (Bm Γ f h')).trans (Γ.cancelV f)
theorem thp (f : H a b) (k) (h : M (C.id a) f = k) : th Γ h h = Γ.plus f := by
  have g := (li f).symm.trans h
  subst g
  exact (vcc (Ap Γ f h) (Bi Γ f h)).trans (vr _ _ _)
theorem thm (f : H a b) (k) (h : M f (C.id b) = k) : th Γ h h = Γ.minus f := by
  have g := (ri f).symm.trans h
  subst g
  exact (vcc (Ai Γ f h) (Bm Γ f h)).trans (vl _ _ _)
def toT : ThinStructure D where
  thin h := th Γ h rfl
  thin_idV f := thI Γ f _ _ _
  thin_idH f := thJ Γ f _ _ _
  thin_compH h₁ h₂ := thH Γ h₁ rfl h₂ rfl rfl rfl _ rfl
  thin_compV h₁ h₂ := thV Γ h₁ rfl h₂ rfl rfl rfl _ rfl
theorem thk (T : ThinStructure D) {t' : H a b} {bt' : H c d} {l' : H a c} {r' : H b d} (h : M t r = M l bt) (p : t = t') (q : bt = bt') (u : l = l') (v : r = r') (h' : M t' r' = M l' bt') : castSqCore p q u v (T.thin h) = T.thin h' := by
  subst p q u v; rfl
def toC (T : ThinStructure D) : ConnectionPair D where
  plus f := T.thin rfl
  minus f := T.thin rfl
  plus_id a := T.thin_idV _
  minus_id a := T.thin_idV _
  plus_comp f g := by
    rw [← T.thin_idV f, T.thin_compH, thk T, T.thin_compV, thk T]
    exact (li _).symm
  minus_comp f g := by
    rw [← T.thin_idV g, T.thin_compH, thk T, T.thin_compV, thk T]
    exact ri _
  cancelH f := by rw [T.thin_compH, thk T, T.thin_idV]; rw [li, ri]
  cancelV f := by rw [T.thin_compV, thk T, T.thin_idH]; rw [li, ri]
theorem Text {S T : ThinStructure D} (h : ∀ {a b c d} {t : H a b} {bt : H c d} {l : H a c} {r : H b d} (h : M t r = M l bt), S.thin h = T.thin h) : S = T := by
  cases S; cases T; congr; funext; exact h _
theorem Cext {S T : ConnectionPair D} (h : ∀ {a b} (f : H a b), S.plus f = T.plus f) (k : ∀ {a b} (f : H a b), S.minus f = T.minus f) : S = T := by
  cases S; cases T; congr <;> funext <;> solve | exact h _ | exact k _
def eqv (D : EdgeSymDoubleCat C) : ConnectionPair D ≃ ThinStructure D where
  toFun := toT
  invFun := toC
  left_inv Γ := Cext (fun f => thp Γ f _ _) (fun f => thm Γ f _ _)
  right_inv T := Text fun {a b c d t bt l r} x => by
    have e₁ : A (toC T) t r x = T.thin ((x.trans (li _).symm)) := by
      unfold A hc toC
      rw [← T.thin_idV t, T.thin_compH, thk T]
    have e₂ : B (toC T) l bt rfl = T.thin (ri _) := by
      unfold B hc toC
      rw [← T.thin_idV bt, T.thin_compH, thk T]
    refine (vcc e₁ e₂).trans ?_
    show castSqCore _ _ _ _ (D.compV _ _) = _
    rw [T.thin_compV, thk T]
theorem gc {t' : H a b} {bt' : H c d} {l' : H a c} {r' : H b d} {α : D.Sq t bt l r} (g : GeneratedByConn D Γ α) (p : t = t') (q : bt = bt') (u : l = l') (v : r = r') : GeneratedByConn D Γ (castSqCore p q u v α) := by
  subst p q u v; exact g
theorem gen (α : D.Sq t bt l r) : GeneratedByConn D Γ α ↔ ∃ h : M t r = M l bt, α = (toT Γ).thin h := by
  constructor
  · intro g
    induction g with
    | idV f => exact ⟨_, ((toT Γ).thin_idV f).symm⟩
    | idH f => exact ⟨_, ((toT Γ).thin_idH f).symm⟩
    | plus f => exact ⟨rfl, (thp Γ f _ _).symm⟩
    | minus f => exact ⟨rfl, (thm Γ f _ _).symm⟩
    | compH _ _ i j =>
      obtain ⟨x, rfl⟩ := i; obtain ⟨y, rfl⟩ := j; exact ⟨_, (toT Γ).thin_compH x y⟩
    | compV _ _ i j =>
      obtain ⟨x, rfl⟩ := i; obtain ⟨y, rfl⟩ := j; exact ⟨_, (toT Γ).thin_compV x y⟩
  · rintro ⟨h, rfl⟩
    exact gc Γ (.compV (gc Γ (.compH (.idV t) (.plus r)) (ri t) h rfl rfl) (gc Γ (.compH (.minus l) (.idV bt)) rfl (li bt) rfl rfl)) rfl rfl _ _
end
theorem Fext {A : SmallCat} {E} {F G : CatFunctor (piCat E) A} (o : F.obj = G.obj) (m : ∀ {a b} (p : DblPath E a b), HEq (F.map (.mk _ p)) (G.map (.mk _ p))) : F = G := by
  obtain ⟨p, q, _, _⟩ := F; obtain ⟨p', q', _, _⟩ := G
  cases (o : p = p')
  have : @q = @q' := by funext a b f; exact f.inductionOn fun p => eq_of_heq (m p)
  subst this; rfl
abbrev Dq E C := DoubleFunctor E (commSqDoubleCat C)
section
variable {C : SmallCat} {E : DoubleCat}
variable (F : Dq E C)
def ev : {a b : E.Obj} → DblPath E a b → C.Hom (F.obj a) (F.obj b)
  | _, _, .nil a => C.id _
  | _, _, .consH f p => C.comp (F.mapH f) (ev p)
  | _, _, .consV f p => C.comp (F.mapV f) (ev p)
theorem evA {a b c : E.Obj} (p : DblPath E a b) (q : DblPath E b c) : ev F (p.append q) = C.comp (ev F p) (ev F q) := by
  induction p with
  | nil a => exact (li _).symm
  | consH f p i => exact (congrArg _ (i q)).trans (C.comp_assoc _ _ _).symm
  | consV f p i => exact (congrArg _ (i q)).trans (C.comp_assoc _ _ _).symm
theorem evE {a b : E.Obj} {p q : DblPath E a b} (h : DblPathEq E p q) : ev F p = ev F q := by
  induction h with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | append_congr _ _ i j => rw [evA, evA, i, j]
  | hid_nil a => exact (ri _).trans (F.mapH_id a)
  | vid_nil a => exact (ri _).trans (F.mapV_id a)
  | hcomp_step f g =>
    exact (C.comp_assoc _ _ _).symm.trans (congrArg (C.comp · _) (F.mapH_comp f g).symm)
  | vcomp_step f g =>
    exact (C.comp_assoc _ _ _).symm.trans (congrArg (C.comp · _) (F.mapV_comp f g).symm)
  | sq_comm s =>
    exact (C.comp_assoc _ _ _).symm.trans ((congrArg (C.comp · _) (F.mapSq s).down).trans
      (C.comp_assoc _ _ _))
def evF : CatFunctor (piCat E) C where
  obj := F.obj
  map := Quot.lift (ev F) fun _ _ => evE F
  map_id _ := rfl
  map_comp f g := f.inductionOn fun p => g.inductionOn (evA F p)
theorem evP {E' : DoubleCat} (G : DoubleFunctor E E') (F : DoubleFunctor E' (commSqDoubleCat C)) : CatFunctor.comp (piMap G) (evF F) = evF (DoubleFunctor.comp G F) :=
  Fext rfl fun p => heq_of_eq <| by
    show ev F (piMapPath G p) = ev (G.comp F) p
    induction p with
    | nil a => rfl
    | consH f p i => exact congrArg _ i
    | consV f p i => exact congrArg _ i
def mH {a b : E.Obj} (f : E.HHom a b) : (piCat E).Hom a b := Quot.mk _ (.consH f (.nil b))
def mV {a b : E.Obj} (f : E.VHom a b) : (piCat E).Hom a b := Quot.mk _ (.consV f (.nil b))
def back (G : CatFunctor (piCat E) C) : Dq E C where
  obj := G.obj
  mapH f := G.map (mH f)
  mapH_id a := (congrArg G.map (Quot.sound (.hid_nil a))).trans (G.map_id a)
  mapH_comp f g := (congrArg G.map (Quot.sound (.hcomp_step f g)).symm).trans
    (G.map_comp (mH f) (mH g))
  mapV f := G.map (mV f)
  mapV_id a := (congrArg G.map (Quot.sound (.vid_nil a))).trans (G.map_id a)
  mapV_comp f g := (congrArg G.map (Quot.sound (.vcomp_step f g)).symm).trans
    (G.map_comp (mV f) (mV g))
  mapSq {_ _ _ _ t bt l r} s := ⟨(G.map_comp (mH t) (mV r)).symm.trans
    ((congrArg G.map (Quot.sound (.sq_comm s))).trans (G.map_comp (mV l) (mH bt)))⟩
  mapSq_idV _ := rfl
  mapSq_idH _ := rfl
  mapSq_compH _ _ := rfl
  mapSq_compV _ _ := rfl
theorem evB (G : CatFunctor (piCat E) C) : evF (back G) = G :=
  Fext rfl fun p => heq_of_eq <| by
    show ev (back G) p = _
    induction p with
    | nil a => exact (G.map_id a).symm
    | consH f p i => exact (congrArg _ i).trans (G.map_comp (mH f) (Quot.mk _ p)).symm
    | consV f p i => exact (congrArg _ i).trans (G.map_comp (mV f) (Quot.mk _ p)).symm
theorem Dext {o : E.Obj → C.Obj} {h h' : ∀ {a b}, E.HHom a b → H (o a) (o b)} {v v' : ∀ {a b}, E.VHom a b → H (o a) (o b)} (e : @h = @h') (k : @v = @v') (a b c d) (s : ∀ {a b c d t bt l r}, E.Sq (a := a) (b := b) (c := c) (d := d) t bt l r →
      PLift (C.comp (h t) (v r) = C.comp (v l) (h bt))) (x y z w a' b' c' d' s' x' y' z' w') : (⟨o, h, a, b, v, c, d, s, x, y, z, w⟩ : Dq E C) =
      ⟨o, h', a', b', v', c', d', s', x', y', z', w'⟩ := by
  subst e k
  have : @s = @s' := by funext; exact Subsingleton.elim (α := PLift _) _ _
  subst this; rfl
theorem bev : back (evF F) = F :=
  Dext (by funext a b f; exact ri _) (by funext a b f; exact ri _)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
end
def adj (C : SmallCat) : IsPiRightAdjointValue C (commSqDoubleCat C) where
  counit := evF (DoubleFunctor.id _)
  univ E G := ⟨back G, (evP _ _).trans (evB G), fun F h => by
    rw [← h, evP]; exact (bev F).symm⟩
theorem pic {A B X : DoubleCat} {C : SmallCat} (F : DoubleFunctor A B) (G : DoubleFunctor B X) (e : CatFunctor (piCat X) C) : CatFunctor.comp (piMap (F.comp G)) e =
      CatFunctor.comp (piMap F) (CatFunctor.comp (piMap G) e) :=
  Fext rfl fun p => heq_of_eq <| by
    refine congrArg (fun x => e.map (.mk _ x)) ?_
    induction p with
    | nil a => rfl
    | consH f p i => exact congrArg (DblPath.consH _) i
    | consV f p i => exact congrArg (DblPath.consV _) i
theorem pid {X : DoubleCat} {C : SmallCat} (e : CatFunctor (piCat X) C) : CatFunctor.comp (piMap (.id X)) e = e :=
  Fext rfl fun p => heq_of_eq <| by
    refine congrArg (fun x => e.map (.mk _ x)) ?_
    induction p with
    | nil a => rfl
    | consH f p i => exact congrArg (DblPath.consH _) i
    | consV f p i => exact congrArg (DblPath.consV _) i
theorem iso {C : SmallCat} {X Y : DoubleCat} (x : IsPiRightAdjointValue C X) (y : IsPiRightAdjointValue C Y) : Nonempty (DoubleIso X Y) := by
  obtain ⟨f, hf, _⟩ := y.univ X x.counit
  obtain ⟨g, hg, _⟩ := x.univ Y y.counit
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · obtain ⟨_, _, u⟩ := x.univ X x.counit
    exact (u _ ((pic f g _).trans ((congrArg _ hg).trans hf))).trans (u _ (pid _)).symm
  · obtain ⟨_, _, u⟩ := y.univ Y y.counit
    exact (u _ ((pic g f _).trans ((congrArg _ hf).trans hg))).trans (u _ (pid _)).symm
def qc : ConnectionPair quintetBool where
  plus f := (⟨rfl⟩, false)
  minus f := (⟨rfl⟩, false)
  plus_id _ := rfl
  minus_id _ := rfl
  plus_comp f g := by cases f <;> cases g <;> rfl
  minus_comp f g := by cases f <;> cases g <;> rfl
  cancelH f := by cases f <;> rfl
  cancelV f := by cases f <;> rfl
theorem qg {a b c d} {t : boolXorCat.Hom a b} {bt : boolXorCat.Hom c d} {l : boolXorCat.Hom a c} {r : boolXorCat.Hom b d} {α : quintetBool.Sq t bt l r} (g : GeneratedByConn quintetBool qc α) : α.2 = false := by
  induction g with
  | compH _ _ i j => exact congr (congrArg Bool.xor i) j
  | compV _ _ i j => exact congr (congrArg Bool.xor i) j
  | _ => rfl
theorem no : IsEmpty (ConnectionPair noConnDoubleCat) :=
  ⟨fun Γ => by
    have := (Γ.plus (a := false) (b := true) ⟨.inl rfl⟩).down
    simp at this⟩
end OMA.DC
open OMA.DC OMA.S_mo_44707 in
theorem OMA.solution : type_of% @OMA.S_mo_44707.main :=
  ⟨fun D => ⟨eqv D⟩, fun _ Γ => ⟨toT Γ, fun f => thp Γ f _ _, fun f => thm Γ f _ _, gen Γ⟩,
   fun C => ⟨adj C⟩, fun C _ x => iso x (adj C),
   ⟨qc, (⟨rfl⟩, true), fun g => Bool.noConfusion (qg g)⟩, no⟩
