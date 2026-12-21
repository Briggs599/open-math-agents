import OMAStatements.S_mo_229004

noncomputable section
namespace P229004
open OMA.S_mo_229004
lemma pm_ext {X Y : PointedSpace} : ∀ {f g : PointedMap X Y}, (∀ x, f.toFun x = g.toFun x) → f = g
 | ⟨f, _⟩, ⟨g, _⟩, h => by
  have : f = g := ContinuousMap.ext h
  subst this
  rfl
lemma comp_id' {X Y : PointedSpace} (f : PointedMap X Y) : f.comp (PointedMap.id X) = f :=
 pm_ext λ _ => rfl
lemma lext {Z : PointedSpace} {γ δ : (LoopSpacePt Z).carrier}
  (h : ∀ t, loopEval γ t = loopEval δ t) : γ = δ :=
 Path.ext (funext h)
lemma mkHom {X Y : PointedSpace} (f g : PointedMap X Y) (H : I × X.carrier → Y.carrier)
  (hc : Continuous H) (h0 : ∀ x, H (0, x) = f.toFun x) (h1 : ∀ x, H (1, x) = g.toFun x)
  (hp : ∀ t, H (t, X.pt) = Y.pt) : PointedHomotopic f g := by
 have hp' : ∀ t, ∀ x ∈ ({X.pt} : Set X.carrier), H (t, x) = f.toFun x := by
  intro t x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact (hp t).trans f.map_pt.symm
 exact ⟨{ toFun := H, continuous_toFun := hc, map_zero_left := h0, map_one_left := h1, prop' := hp' }⟩
lemma hpt {X Y : PointedSpace} {f g : PointedMap X Y}
  (F : ContinuousMap.HomotopyRel f.toFun g.toFun {X.pt}) (t : I) : F (t, X.pt) = Y.pt :=
 (F.eq_fst t (Set.mem_singleton _)).trans f.map_pt
lemma pht_refl {X Y : PointedSpace} (f : PointedMap X Y) : PointedHomotopic f f :=
 ContinuousMap.HomotopicRel.refl _
lemma pht_symm {X Y : PointedSpace} {f g : PointedMap X Y} (h : PointedHomotopic f g) :
  PointedHomotopic g f :=
 ContinuousMap.HomotopicRel.symm h
lemma pht_trans {X Y : PointedSpace} {f g k : PointedMap X Y} (h₁ : PointedHomotopic f g)
  (h₂ : PointedHomotopic g k) : PointedHomotopic f k :=
 ContinuousMap.HomotopicRel.trans h₁ h₂
lemma hcomp_left {X Y W : PointedSpace} (h : PointedMap Y W) {f f' : PointedMap X Y}
  (H : PointedHomotopic f f') : PointedHomotopic (h.comp f) (h.comp f') := by
 obtain ⟨F⟩ := H
 exact mkHom _ _ (λ p => h.toFun (F p)) (h.toFun.continuous.comp F.continuous)
  (λ x => congrArg h.toFun (F.apply_zero x)) (λ x => congrArg h.toFun (F.apply_one x))
  (λ t => by
   show h.toFun (F (t, X.pt)) = W.pt
   rw [hpt F t, h.map_pt])
lemma hcomp_right {X A Z : PointedSpace} (c : PointedMap X A) {f f' : PointedMap A Z}
  (H : PointedHomotopic f f') : PointedHomotopic (f.comp c) (f'.comp c) := by
 obtain ⟨F⟩ := H
 exact mkHom _ _ (λ p => F (p.1, c.toFun p.2))
  (F.continuous.comp (continuous_fst.prodMk (c.toFun.continuous.comp continuous_snd)))
  (λ x => F.apply_zero _) (λ x => F.apply_one _)
  (λ t => by
   show F (t, c.toFun X.pt) = Z.pt
   rw [c.map_pt]
   exact hpt F t)
lemma cls_ind {X Y : PointedSpace} {P : PointedHomotopyClasses X Y → Prop}
  (h : ∀ f, P (pointedClass f)) : ∀ q, P q :=
 λ q => Quotient.ind (s := pointedHomotopicSetoid X Y) (motive := P) h q
lemma cls_sound {X Y : PointedSpace} {f g : PointedMap X Y} (h : PointedHomotopic f g) :
  pointedClass f = pointedClass g :=
 Quotient.sound (s := pointedHomotopicSetoid X Y) h
lemma cls_exact {X Y : PointedSpace} {f g : PointedMap X Y}
  (h : pointedClass f = pointedClass g) : PointedHomotopic f g :=
 Quotient.exact (s := pointedHomotopicSetoid X Y) h
def lift1 {X Y X' Y' : PointedSpace} (m : PointedMap X Y → PointedMap X' Y')
  (hm : ∀ f f', PointedHomotopic f f' → PointedHomotopic (m f) (m f')) :
  PointedHomotopyClasses X Y → PointedHomotopyClasses X' Y' :=
 Quotient.lift (s := pointedHomotopicSetoid X Y) (λ f => pointedClass (m f))
  (λ f f' h => cls_sound (hm f f' h))
def lift2 {X Y : PointedSpace} (m : PointedMap X Y → PointedMap X Y → PointedMap X Y)
  (hm : ∀ f f' g g', PointedHomotopic f f' → PointedHomotopic g g' →
   PointedHomotopic (m f g) (m f' g')) :
  PointedHomotopyClasses X Y → PointedHomotopyClasses X Y → PointedHomotopyClasses X Y :=
 Quotient.lift₂ (s₁ := pointedHomotopicSetoid X Y) (s₂ := pointedHomotopicSetoid X Y)
  (λ f g => pointedClass (m f g)) (λ f g f' g' hf hg => cls_sound (hm f f' g g' hf hg))
def prc {X A Z : PointedSpace} (c : PointedMap X A) :
  PointedHomotopyClasses A Z → PointedHomotopyClasses X Z :=
 lift1 (λ f => f.comp c) (λ _ _ h => hcomp_right c h)
lemma prc_const {X A Z : PointedSpace} (c : PointedMap X A) :
  prc c (constClass A Z) = constClass X Z := by
 show pointedClass ((PointedMap.const A Z).comp c) = pointedClass (PointedMap.const X Z)
 exact congrArg pointedClass (pm_ext λ _ => rfl)
lemma prc_post {X A Z W : PointedSpace} (c : PointedMap X A) (h : PointedMap Z W)
  : ∀ a : PointedHomotopyClasses A Z, prc c (postCompClass h a) = postCompClass h (prc c a) :=
 cls_ind (λ _ => rfl)
lemma prc_pre {X A Z : PointedSpace} (c : PointedMap X A) (d : PointedMap A X)
  (h : PointedHomotopic (d.comp c) (PointedMap.id X)) :
  ∀ a : PointedHomotopyClasses X Z, prc c (prc d a) = a :=
 cls_ind (λ f => by
  have e := cls_sound (hcomp_left f h)
  rw [comp_id'] at e
  exact e)
lemma wedge_ind {X Y : PointedSpace} {P : (WedgeSum X Y).carrier → Prop}
  (hl : ∀ x, P ((wedgeInl X Y).toFun x)) (hr : ∀ y, P ((wedgeInr X Y).toFun y)) : ∀ q, P q :=
 λ q => Quotient.ind (s := wedgeSetoid X Y) (motive := P) (λ s => by
  cases s with
  | inl x => exact hl x
  | inr y => exact hr y) q
def flipC {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (H : I × A → B)
  (hH : Continuous H) : C(A, C(I, B)) :=
 ⟨λ a => ⟨λ t => H (t, a), hH.comp (continuous_id.prodMk continuous_const)⟩,
  ContinuousMap.continuous_of_continuous_uncurry _ (hH.comp (continuous_snd.prodMk continuous_fst))⟩
lemma wcod_resp {X Y Z : PointedSpace} {f f' : PointedMap X Z} {g g' : PointedMap Y Z}
  (hf : PointedHomotopic f f') (hg : PointedHomotopic g g') :
  PointedHomotopic (wedgeCod f g) (wedgeCod f' g') := by
 obtain ⟨F⟩ := hf
 obtain ⟨G⟩ := hg
 let cF : C(X.carrier, C(I, Z.carrier)) := flipC (λ p => F p) F.continuous
 let cG : C(Y.carrier, C(I, Z.carrier)) := flipC (λ p => G p) G.continuous
 have wd : ∀ a b : X.carrier ⊕ Y.carrier, wedgeRel X Y a b →
   Sum.elim cF cG a = Sum.elim cF cG b := by
  intro a b h
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  ·rfl
  ·ext t
   exact (hpt F t).trans (hpt G t).symm
  ·ext t
   exact (hpt G t).trans (hpt F t).symm
 let Φ : (WedgeSum X Y).carrier → C(I, Z.carrier) :=
  Quotient.lift (s := wedgeSetoid X Y) (Sum.elim cF cG) wd
 have hΦ : Continuous Φ :=
  continuous_quot_lift _ (Continuous.sumElim cF.continuous cG.continuous)
 refine mkHom _ _ (λ p => Φ p.2 p.1)
  (continuous_eval.comp ((hΦ.comp continuous_snd).prodMk continuous_fst)) ?_ ?_ ?_
 ·exact wedge_ind (λ x => F.apply_zero x) (λ y => G.apply_zero y)
 ·exact wedge_ind (λ x => F.apply_one x) (λ y => G.apply_one y)
 ·intro t
  exact hpt F t
def lpP0 {A : Type} [TopologicalSpace A] {Z : PointedSpace} (G : A → I → Z.carrier)
  (hG : Continuous λ p : A × I => G p.1 p.2) (h0 : ∀ a, G a 0 = Z.pt)
  (h1 : ∀ a, G a 1 = Z.pt) : C(A, Path Z.pt Z.pt) :=
 ⟨λ a => ({ toFun := G a, continuous_toFun := hG.comp (continuous_const.prodMk continuous_id), source' := h0 a, target' := h1 a } : Path Z.pt Z.pt),
  continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ hG)⟩
lemma evc {A : Type} [TopologicalSpace A] {Z : PointedSpace} {g : A → (LoopSpacePt Z).carrier}
  (hg : Continuous g) : Continuous λ p : A × I => loopEval (g p.1) p.2 :=
 continuous_eval.comp ((continuous_induced_dom.comp (hg.comp continuous_fst)).prodMk continuous_snd)
lemma sk0 {Y : PointedSpace} (y : Y.carrier) : suspMk Y 0 y = (ReducedSusp Y).pt :=
 Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
lemma sk1 {Y : PointedSpace} (y : Y.carrier) : suspMk Y 1 y = (ReducedSusp Y).pt :=
 Quotient.sound (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)
lemma skp {Y : PointedSpace} (t : I) : suspMk Y t Y.pt = (ReducedSusp Y).pt :=
 Quotient.sound (Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)
lemma susp_ind {Y : PointedSpace} {P : (ReducedSusp Y).carrier → Prop}
  (h : ∀ t y, P (suspMk Y t y)) : ∀ q, P q :=
 λ q => Quotient.ind (s := suspSetoid Y) (motive := P) (λ p => h p.1 p.2) q
def pj (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x
lemma continuous_pj : Continuous pj := continuous_projIcc (a := (0:ℝ)) (b := 1) (h := zero_le_one)
lemma pj_le {x : ℝ} (hx : x ≤ 0) : pj x = 0 := by
 unfold pj
 rw [Set.projIcc_of_le_left _ hx]
 try rfl
lemma pj_ge {x : ℝ} (hx : 1 ≤ x) : pj x = 1 := by
 unfold pj
 rw [Set.projIcc_of_right_le _ hx]
 try rfl
lemma pj_le' {x : ℝ} (hx : x ≤ 0) : ((pj x : I) : ℝ) = 0 := by
 rw [pj_le hx]
 try rfl
lemma pj_ge' {x : ℝ} (hx : 1 ≤ x) : ((pj x : I) : ℝ) = 1 := by
 rw [pj_ge hx]
 try rfl
lemma pj_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ((pj x : I) : ℝ) = x := by
 unfold pj
 rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]
lemma pj_val (t : I) : pj t = t := Set.projIcc_val _ t
variable {Y Z : PointedSpace}
def fe (f : PointedMap (ReducedSusp Y) Z) (x : ℝ) (y : Y.carrier) : Z.carrier :=
 f.toFun (suspMk Y (pj x) y)
lemma fe_le (f : PointedMap (ReducedSusp Y) Z) {x : ℝ} (hx : x ≤ 0) (y : Y.carrier) :
  fe f x y = Z.pt := by
 unfold fe
 rw [pj_le hx, sk0, f.map_pt]
lemma fe_ge (f : PointedMap (ReducedSusp Y) Z) {x : ℝ} (hx : 1 ≤ x) (y : Y.carrier) :
  fe f x y = Z.pt := by
 unfold fe
 rw [pj_ge hx, sk1, f.map_pt]
lemma fe_pt (f : PointedMap (ReducedSusp Y) Z) (x : ℝ) : fe f x Y.pt = Z.pt := by
 unfold fe
 rw [skp, f.map_pt]
lemma fe_val (f : PointedMap (ReducedSusp Y) Z) (t : I) (y : Y.carrier) :
  f.toFun (suspMk Y t y) = fe f t y := by
 unfold fe
 rw [pj_val]
lemma fe_cont (f : PointedMap (ReducedSusp Y) Z) :
  Continuous λ p : ℝ × Y.carrier => fe f p.1 p.2 :=
 f.toFun.continuous.comp (continuous_quotient_mk'.comp
  ((continuous_pj.comp continuous_fst).prodMk continuous_snd))
lemma fe_congr (f : PointedMap (ReducedSusp Y) Z) {u v : ℝ} (h : u = v) (y : Y.carrier) :
  fe f u y = fe f v y := by
 rw [h]
def smk (G : ℝ → Y.carrier → Z.carrier) (hc : Continuous λ p : ℝ × Y.carrier => G p.1 p.2)
  (h0 : ∀ y, G 0 y = Z.pt) (h1 : ∀ y, G 1 y = Z.pt) (hp : ∀ t, G t Y.pt = Z.pt) :
  PointedMap (ReducedSusp Y) Z where
 toFun := ⟨Quotient.lift (s := suspSetoid Y) (λ p : I × Y.carrier => G p.1 p.2) (by
   intro p q h
   have hv : ∀ r : I × Y.carrier, SuspBase Y r → G r.1 r.2 = Z.pt := by
    intro r hr
    rcases hr with h' | h' | h'
    ·rw [h']
     exact h0 _
    ·rw [h']
     exact h1 _
    ·rw [h']
     exact hp _
   rcases h with rfl | ⟨hp', hq'⟩
   ·rfl
   ·rw [hv p hp', hv q hq']),
  continuous_quot_lift _ (hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))⟩
 map_pt := by
  show G ((0 : I) : ℝ) Y.pt = Z.pt
  exact hp _
lemma shom (f g : PointedMap (ReducedSusp Y) Z) (K : I → ℝ → Y.carrier → Z.carrier)
  (hc : Continuous λ p : I × (ℝ × Y.carrier) => K p.1 p.2.1 p.2.2)
  (hb0 : ∀ s y, K s 0 y = Z.pt) (hb1 : ∀ s y, K s 1 y = Z.pt) (hbp : ∀ s t, K s t Y.pt = Z.pt)
  (e0 : ∀ (t : I) y, K 0 t y = f.toFun (suspMk Y t y))
  (e1 : ∀ (t : I) y, K 1 t y = g.toFun (suspMk Y t y)) : PointedHomotopic f g := by
 have wd : ∀ s : I, ∀ p q : I × Y.carrier, suspRel Y p q → K s p.1 p.2 = K s q.1 q.2 := by
  intro s p q h
  have hv : ∀ r : I × Y.carrier, SuspBase Y r → K s r.1 r.2 = Z.pt := by
   intro r hr
   rcases hr with h' | h' | h'
   ·rw [h']
    exact hb0 s _
   ·rw [h']
    exact hb1 s _
   ·rw [h']
    exact hbp s _
  rcases h with rfl | ⟨hp, hq⟩
  ·rfl
  ·rw [hv p hp, hv q hq]
 refine mkHom f g (λ p => Quotient.lift (s := suspSetoid Y)
  (λ r : I × Y.carrier => K p.1 r.1 r.2) (wd p.1) p.2) ?_ ?_ ?_ ?_
 ·exact (isQuotientMap_quotient_mk' (s := suspSetoid Y)).continuous_lift_prod_right
   (hc.comp (continuous_fst.prodMk ((continuous_subtype_val.comp
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))))
 ·exact susp_ind λ t y => e0 t y
 ·exact susp_ind λ t y => e1 t y
 ·intro s
  exact hbp s _
lemma p1a (f : PointedMap (ReducedSusp Y) Z) : suspAdjFrom (suspAdjTo f) = f :=
 pm_ext (susp_ind λ _ _ => rfl)
lemma p1b (g : PointedMap Y (LoopSpacePt Z)) : suspAdjTo (suspAdjFrom g) = g :=
 pm_ext λ _ => lext λ _ => rfl
lemma adjTo_resp {f f' : PointedMap (ReducedSusp Y) Z} (h : PointedHomotopic f f') :
  PointedHomotopic (suspAdjTo f) (suspAdjTo f') := by
 obtain ⟨F⟩ := h
 have hq : ∀ s : I, ∀ q, q = (ReducedSusp Y).pt → F (s, q) = Z.pt := by
  intro s q hq
  rw [hq]
  exact hpt F s
 let L := lpP0 (Z := Z) (λ (r : I × Y.carrier) (t : I) => F (r.1, suspMk Y t r.2))
  (F.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
   (continuous_quotient_mk'.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))))
  (λ r => hq r.1 _ (sk0 r.2)) (λ r => hq r.1 _ (sk1 r.2))
 refine mkHom _ _ (λ p => L p) L.continuous ?_ ?_ ?_
 ·intro y
  exact lext λ t => F.apply_zero _
 ·intro y
  exact lext λ t => F.apply_one _
 ·intro s
  exact lext λ t => hq s _ (skp t)
def aK (G : I × Y.carrier → (LoopSpacePt Z).carrier) (s : I) (t : ℝ) (y : Y.carrier) :
  Z.carrier :=
 loopEval (G (s, y)) (pj t)
lemma adjFrom_resp {g g' : PointedMap Y (LoopSpacePt Z)} (h : PointedHomotopic g g') :
  PointedHomotopic (suspAdjFrom g) (suspAdjFrom g') := by
 obtain ⟨G⟩ := h
 refine shom _ _ (aK G) ?_ ?_ ?_ ?_ ?_ ?_
 ·unfold aK
  exact (evc G.continuous).comp ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
   (continuous_pj.comp (continuous_fst.comp continuous_snd)))
 ·intro s y
  show loopEval (G (s, y)) (pj 0) = Z.pt
  rw [pj_le le_rfl]
  exact (G (s, y)).source
 ·intro s y
  show loopEval (G (s, y)) (pj 1) = Z.pt
  rw [pj_ge le_rfl]
  exact (G (s, y)).target
 ·intro s t
  show loopEval (G (s, Y.pt)) (pj t) = Z.pt
  rw [hpt G s]
  try rfl
 ·intro t y
  show loopEval (G (0, y)) (pj t) = loopEval (g.toFun y) t
  rw [G.apply_zero, pj_val]
 ·intro t y
  show loopEval (G (1, y)) (pj t) = loopEval (g'.toFun y) t
  rw [G.apply_one, pj_val]
def eAdj (Y Z : PointedSpace) :
  PointedHomotopyClasses (ReducedSusp Y) Z ≃ PointedHomotopyClasses Y (LoopSpacePt Z) where
 toFun := lift1 suspAdjTo (λ _ _ h => adjTo_resp h)
 invFun := lift1 suspAdjFrom (λ _ _ h => adjFrom_resp h)
 left_inv := by
  show ∀ q, _
  exact cls_ind (λ f => congrArg pointedClass (p1a f))
 right_inv := by
  show ∀ q, _
  exact cls_ind (λ g => congrArg pointedClass (p1b g))
def mG (f g : PointedMap (ReducedSusp Y) Z) (t : ℝ) (y : Y.carrier) : Z.carrier :=
 if t ≤ 1 / 2 then fe f (2 * t) y else fe g (2 * t - 1) y
lemma mG_le (f g : PointedMap (ReducedSusp Y) Z) (x : ℝ) (y : Y.carrier) (hx : x ≤ 1 / 2) :
  mG f g x y = fe f (2 * x) y := by
 unfold mG
 rw [if_pos hx]
lemma mG_gt (f g : PointedMap (ReducedSusp Y) Z) (x : ℝ) (y : Y.carrier) (hx : 1 / 2 < x) :
  mG f g x y = fe g (2 * x - 1) y := by
 unfold mG
 rw [if_neg (not_le.2 hx)]
lemma mG_cont (f g : PointedMap (ReducedSusp Y) Z) :
  Continuous λ p : ℝ × Y.carrier => mG f g p.1 p.2 := by
 unfold mG
 refine Continuous.if_le ?_ ?_ continuous_fst continuous_const ?_
 ·exact (fe_cont f).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
 ·exact (fe_cont g).comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
   continuous_snd)
 ·intro p hp
  rw [hp]
  exact (fe_ge f (by norm_num) _).trans (fe_le g (by norm_num) _).symm
def pmul (f g : PointedMap (ReducedSusp Y) Z) : PointedMap (ReducedSusp Y) Z :=
 smk (mG f g) (mG_cont f g)
  (λ y => by rw [mG_le f g 0 y (by norm_num)]; exact fe_le f (by norm_num) y)
  (λ y => by rw [mG_gt f g 1 y (by norm_num)]; exact fe_ge g (by norm_num) y)
  (λ t => by unfold mG; split_ifs <;> exact fe_pt _ _)
lemma pmul_apply (f g : PointedMap (ReducedSusp Y) Z) (t : I) (y : Y.carrier) :
  (pmul f g).toFun (suspMk Y t y) = mG f g t y := rfl
def pinv (f : PointedMap (ReducedSusp Y) Z) : PointedMap (ReducedSusp Y) Z :=
 smk (λ t y => fe f (1 - t) y)
  ((fe_cont f).comp (by fun_prop : Continuous λ p : ℝ × Y.carrier => ((1 : ℝ) - p.1, p.2)))
  (λ y => fe_ge f (by norm_num) y) (λ y => fe_le f (by norm_num) y) (λ _ => fe_pt f _)
lemma pinv_apply (f : PointedMap (ReducedSusp Y) Z) (t : I) (y : Y.carrier) :
  (pinv f).toFun (suspMk Y t y) = fe f (1 - t) y := rfl
lemma fe_pmul (f g : PointedMap (ReducedSusp Y) Z) (x : ℝ) (y : Y.carrier) :
  fe (pmul f g) x y = mG f g x y := by
 show mG f g ((pj x : I) : ℝ) y = mG f g x y
 rcases le_total x 0 with hx | hx
 ·rw [pj_le' hx, mG_le f g 0 y (by norm_num), mG_le f g x y (by linarith)]
  exact (fe_le f (by norm_num) y).trans (fe_le f (by linarith) y).symm
 ·rcases le_total x 1 with hx' | hx'
  ·rw [pj_mem hx hx']
  ·rw [pj_ge' hx', mG_gt f g 1 y (by norm_num), mG_gt f g x y (by linarith)]
   exact (fe_ge g (by norm_num) y).trans (fe_ge g (by linarith) y).symm
lemma fe_pinv (f : PointedMap (ReducedSusp Y) Z) (x : ℝ) (y : Y.carrier) :
  fe (pinv f) x y = fe f (1 - x) y := by
 show fe f (1 - ((pj x : I) : ℝ)) y = fe f (1 - x) y
 rcases le_total x 0 with hx | hx
 ·rw [pj_le' hx]
  exact (fe_ge f (by norm_num) y).trans (fe_ge f (by linarith) y).symm
 ·rcases le_total x 1 with hx' | hx'
  ·rw [pj_mem hx hx']
  ·rw [pj_ge' hx']
   exact (fe_le f (by norm_num) y).trans (fe_le f (by linarith) y).symm
def hfe (F : I × (ReducedSusp Y).carrier → Z.carrier) (s : I) (x : ℝ) (y : Y.carrier) :
  Z.carrier :=
 F (s, suspMk Y (pj x) y)
lemma hfe_le {F : I × (ReducedSusp Y).carrier → Z.carrier}
  (hF : ∀ s, F (s, (ReducedSusp Y).pt) = Z.pt) (s : I) {x : ℝ} (hx : x ≤ 0) (y : Y.carrier) :
  hfe F s x y = Z.pt := by
 unfold hfe
 rw [pj_le hx, sk0]
 exact hF s
lemma hfe_ge {F : I × (ReducedSusp Y).carrier → Z.carrier}
  (hF : ∀ s, F (s, (ReducedSusp Y).pt) = Z.pt) (s : I) {x : ℝ} (hx : 1 ≤ x) (y : Y.carrier) :
  hfe F s x y = Z.pt := by
 unfold hfe
 rw [pj_ge hx, sk1]
 exact hF s
lemma hfe_pt {F : I × (ReducedSusp Y).carrier → Z.carrier}
  (hF : ∀ s, F (s, (ReducedSusp Y).pt) = Z.pt) (s : I) (x : ℝ) : hfe F s x Y.pt = Z.pt := by
 unfold hfe
 rw [skp]
 exact hF s
lemma hfe_cont {F : I × (ReducedSusp Y).carrier → Z.carrier} (hc : Continuous F) :
  Continuous λ p : I × (ℝ × Y.carrier) => hfe F p.1 p.2.1 p.2.2 :=
 hc.comp (continuous_fst.prodMk (continuous_quotient_mk'.comp
  ((continuous_pj.comp (continuous_fst.comp continuous_snd)).prodMk
   (continuous_snd.comp continuous_snd))))
def smK (F G : I × (ReducedSusp Y).carrier → Z.carrier) (s : I) (t : ℝ) (y : Y.carrier) :
  Z.carrier :=
 if t ≤ 1 / 2 then hfe F s (2 * t) y else hfe G s (2 * t - 1) y
lemma pmul_resp {f f' g g' : PointedMap (ReducedSusp Y) Z} (hf : PointedHomotopic f f')
  (hg : PointedHomotopic g g') : PointedHomotopic (pmul f g) (pmul f' g') := by
 obtain ⟨F⟩ := hf
 obtain ⟨G⟩ := hg
 have hF : ∀ s, F (s, (ReducedSusp Y).pt) = Z.pt := hpt F
 have hG : ∀ s, G (s, (ReducedSusp Y).pt) = Z.pt := hpt G
 refine shom _ _ (smK F G) ?_ ?_ ?_ ?_ ?_ ?_
 ·unfold smK
  refine Continuous.if_le ?_ ?_ (continuous_fst.comp continuous_snd) continuous_const ?_
  ·exact (hfe_cont F.continuous).comp (continuous_fst.prodMk
    ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk
     (continuous_snd.comp continuous_snd)))
  ·exact (hfe_cont G.continuous).comp (continuous_fst.prodMk
    (((continuous_const.mul (continuous_fst.comp continuous_snd)).sub continuous_const).prodMk
     (continuous_snd.comp continuous_snd)))
  ·intro p hp
   rw [hp]
   exact (hfe_ge hF _ (by norm_num) _).trans (hfe_le hG _ (by norm_num) _).symm
 ·intro s y
  unfold smK
  rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact hfe_le hF _ (by norm_num) _
 ·intro s y
  unfold smK
  rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
  exact hfe_ge hG _ (by norm_num) _
 ·intro s t
  unfold smK
  split_ifs
  ·exact hfe_pt hF _ _
  ·exact hfe_pt hG _ _
 ·intro t y
  rw [pmul_apply]
  unfold smK mG
  split_ifs
  ·exact F.apply_zero _
  ·exact G.apply_zero _
 ·intro t y
  rw [pmul_apply]
  unfold smK mG
  split_ifs
  ·exact F.apply_one _
  ·exact G.apply_one _
lemma pinv_resp {f f' : PointedMap (ReducedSusp Y) Z} (hf : PointedHomotopic f f') :
  PointedHomotopic (pinv f) (pinv f') := by
 obtain ⟨F⟩ := hf
 have hF : ∀ s, F (s, (ReducedSusp Y).pt) = Z.pt := hpt F
 refine shom _ _ (λ s t y => hfe F s (1 - t) y) ?_ ?_ ?_ ?_ ?_ ?_
 ·exact (hfe_cont F.continuous).comp (continuous_fst.prodMk
   ((continuous_const.sub (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd)))
 ·intro s y
  exact hfe_ge hF _ (by norm_num) _
 ·intro s y
  exact hfe_le hF _ (by norm_num) _
 ·intro s t
  exact hfe_pt hF _ _
 ·intro t y
  rw [pinv_apply]
  exact F.apply_zero _
 ·intro t y
  rw [pinv_apply]
  exact F.apply_one _
lemma pmul_post {W : PointedSpace} (h : PointedMap Z W) (f g : PointedMap (ReducedSusp Y) Z) :
  h.comp (pmul f g) = pmul (h.comp f) (h.comp g) :=
 pm_ext (susp_ind λ t y => by
  show h.toFun (mG f g t y) = mG (h.comp f) (h.comp g) t y
  unfold mG
  split_ifs <;> rfl)
def rK (f : PointedMap (ReducedSusp Y) Z) (a b : ℝ → ℝ) (s : I) (t : ℝ) (y : Y.carrier) :
  Z.carrier :=
 fe f ((1 - (s : ℝ)) * a t + (s : ℝ) * b t) y
lemma repH (f g1 g2 : PointedMap (ReducedSusp Y) Z) (a b : ℝ → ℝ) (ha : Continuous a)
  (hb : Continuous b) (h0 : (a 0 ≤ 0 ∧ b 0 ≤ 0) ∨ (1 ≤ a 0 ∧ 1 ≤ b 0))
  (h1 : (a 1 ≤ 0 ∧ b 1 ≤ 0) ∨ (1 ≤ a 1 ∧ 1 ≤ b 1))
  (e1 : ∀ (t : I) (y : Y.carrier), g1.toFun (suspMk Y t y) = fe f (a t) y)
  (e2 : ∀ (t : I) (y : Y.carrier), g2.toFun (suspMk Y t y) = fe f (b t) y) :
  PointedHomotopic g1 g2 := by
 have key : ∀ (s : I) (u : ℝ), ((a u ≤ 0 ∧ b u ≤ 0) ∨ (1 ≤ a u ∧ 1 ≤ b u)) →
   ∀ y, rK f a b s u y = Z.pt := by
  intro s u hu y
  have s0 : (0 : ℝ) ≤ s := s.2.1
  have s1 : (s : ℝ) ≤ 1 := s.2.2
  unfold rK
  rcases hu with ⟨p, q⟩ | ⟨p, q⟩
  ·have hh := mul_nonneg (sub_nonneg.2 s1) (neg_nonneg.2 p)
   have hk := mul_nonneg s0 (neg_nonneg.2 q)
   exact fe_le f (by nlinarith) y
  ·have hh := mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 p)
   have hk := mul_nonneg s0 (sub_nonneg.2 q)
   exact fe_ge f (by nlinarith) y
 refine shom g1 g2 (rK f a b) ?_ (λ s y => key s 0 h0 y) (λ s y => key s 1 h1 y)
  (λ s t => fe_pt f _) ?_ ?_
 ·unfold rK
  exact (fe_cont f).comp ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
   (ha.comp (continuous_fst.comp continuous_snd))).add
   ((continuous_subtype_val.comp continuous_fst).mul
    (hb.comp (continuous_fst.comp continuous_snd)))).prodMk (continuous_snd.comp continuous_snd))
 ·intro t y
  rw [e1]
  unfold rK
  exact fe_congr f (by simp) y
 ·intro t y
  rw [e2]
  unfold rK
  exact fe_congr f (by simp) y
lemma sm_one (g : PointedMap (ReducedSusp Y) Z) :
  PointedHomotopic (pmul (PointedMap.const _ Z) g) g :=
 repH g (pmul (PointedMap.const _ Z) g) g (λ t => 2 * t - 1) (λ t => t) (by fun_prop) continuous_id
  (Or.inl ⟨by norm_num, le_refl _⟩) (Or.inr ⟨by norm_num, le_refl _⟩)
  (λ t y => by
   rw [pmul_apply]
   rcases le_or_gt (t : ℝ) (1 / 2) with h | h
   ·rw [mG_le _ _ _ _ h]
    exact (fe_le g (show 2 * (t : ℝ) - 1 ≤ 0 by linarith) y).symm
   ·rw [mG_gt _ _ _ _ h])
  (λ t y => fe_val g t y)
lemma sm_onr (f : PointedMap (ReducedSusp Y) Z) :
  PointedHomotopic (pmul f (PointedMap.const _ Z)) f :=
 repH f (pmul f (PointedMap.const _ Z)) f (λ t => 2 * t) (λ t => t) (by fun_prop) continuous_id
  (Or.inl ⟨by norm_num, le_refl _⟩) (Or.inr ⟨by norm_num, le_refl _⟩)
  (λ t y => by
   rw [pmul_apply]
   rcases le_or_gt (t : ℝ) (1 / 2) with h | h
   ·rw [mG_le _ _ _ _ h]
   ·rw [mG_gt _ _ _ _ h]
    exact (fe_ge f (show (1 : ℝ) ≤ 2 * t by linarith) y).symm)
  (λ t y => fe_val f t y)
lemma sm_invl (f : PointedMap (ReducedSusp Y) Z) :
  PointedHomotopic (pmul (pinv f) f) (PointedMap.const _ Z) :=
 repH f (pmul (pinv f) f) (PointedMap.const _ Z) (λ t => max (1 - 2 * t) (2 * t - 1)) (λ _ => 1) (by fun_prop) continuous_const
  (Or.inr ⟨le_max_of_le_left (by norm_num), le_refl _⟩)
  (Or.inr ⟨le_max_of_le_right (by norm_num), le_refl _⟩)
  (λ t y => by
   rw [pmul_apply]
   rcases le_or_gt (t : ℝ) (1 / 2) with h | h
   ·rw [mG_le _ _ _ _ h, fe_pinv]
    exact fe_congr f (show 1 - 2 * (t : ℝ) = max (1 - 2 * (t : ℝ)) (2 * (t : ℝ) - 1) from
     (max_eq_left (by linarith)).symm) y
   ·rw [mG_gt _ _ _ _ h]
    exact fe_congr f (show 2 * (t : ℝ) - 1 = max (1 - 2 * (t : ℝ)) (2 * (t : ℝ) - 1) from
     (max_eq_right (by linarith)).symm) y)
  (λ t y => (fe_ge f (show (1 : ℝ) ≤ 1 from le_refl _) y).symm)
lemma sm_invr (f : PointedMap (ReducedSusp Y) Z) :
  PointedHomotopic (pmul f (pinv f)) (PointedMap.const _ Z) :=
 repH f (pmul f (pinv f)) (PointedMap.const _ Z) (λ t => min (2 * t) (2 - 2 * t)) (λ _ => 0) (by fun_prop) continuous_const
  (Or.inl ⟨min_le_of_left_le (by norm_num), le_refl _⟩)
  (Or.inl ⟨min_le_of_right_le (by norm_num), le_refl _⟩)
  (λ t y => by
   rw [pmul_apply]
   rcases le_or_gt (t : ℝ) (1 / 2) with h | h
   ·rw [mG_le _ _ _ _ h]
    exact fe_congr f (show 2 * (t : ℝ) = min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)) from
     (min_eq_left (by linarith)).symm) y
   ·rw [mG_gt _ _ _ _ h, fe_pinv]
    exact fe_congr f (show 1 - (2 * (t : ℝ) - 1) = min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)) by
     rw [min_eq_right (show 2 - 2 * (t : ℝ) ≤ 2 * t by linarith)]
     ring) y)
  (λ t y => (fe_le f (show (0 : ℝ) ≤ 0 from le_refl _) y).symm)
def aph (t : ℝ) : ℝ := min (2 * t) (min (t + 1 / 4) ((t + 1) / 2))
lemma aph_cont : Continuous aph := by
 unfold aph
 fun_prop
lemma sm_assoc (f g k : PointedMap (ReducedSusp Y) Z) :
  PointedHomotopic (pmul (pmul f g) k) (pmul f (pmul g k)) :=
 repH (pmul f (pmul g k)) (pmul (pmul f g) k) (pmul f (pmul g k)) aph (λ t => t) aph_cont continuous_id
  (Or.inl ⟨by unfold aph; exact min_le_of_left_le (by norm_num), le_refl _⟩)
  (Or.inr ⟨by unfold aph; exact le_min (by norm_num) (le_min (by norm_num) (by norm_num)),
   le_refl _⟩)
  (λ t y => by
   have t0 : (0 : ℝ) ≤ t := t.2.1
   have t1 : (t : ℝ) ≤ 1 := t.2.2
   rw [pmul_apply, fe_pmul]
   rcases le_or_gt (t : ℝ) (1 / 4) with c1 | c1
   ·have hφ : aph t = 2 * t := by
     unfold aph
     rw [min_eq_left (show (t : ℝ) + 1 / 4 ≤ ((t : ℝ) + 1) / 2 by linarith),
      min_eq_left (show 2 * (t : ℝ) ≤ (t : ℝ) + 1 / 4 by linarith)]
    rw [hφ]
    simp only [mG, fe_pmul]
    split_ifs <;> first | rfl | (exfalso; linarith) | (apply fe_congr; ring)
   ·rcases le_or_gt (t : ℝ) (1 / 2) with c2 | c2
    ·have hφ : aph t = t + 1 / 4 := by
      unfold aph
      rw [min_eq_left (show (t : ℝ) + 1 / 4 ≤ ((t : ℝ) + 1) / 2 by linarith),
       min_eq_right (show (t : ℝ) + 1 / 4 ≤ 2 * (t : ℝ) by linarith)]
     rw [hφ]
     simp only [mG, fe_pmul]
     split_ifs <;> first | rfl | (exfalso; linarith) | (apply fe_congr; ring)
    ·have hφ : aph t = (t + 1) / 2 := by
      unfold aph
      rw [min_eq_right (show ((t : ℝ) + 1) / 2 ≤ (t : ℝ) + 1 / 4 by linarith),
       min_eq_right (show ((t : ℝ) + 1) / 2 ≤ 2 * (t : ℝ) by linarith)]
     rw [hφ]
     simp only [mG, fe_pmul]
     split_ifs <;> first | rfl | (exfalso; linarith) | (apply fe_congr; ring))
  (λ t y => fe_val _ t y)
def sGrp (Y : PointedSpace) : NaturalGroupStructure (ReducedSusp Y) where
 mul Z := lift2 pmul (λ _ _ _ _ hf hg => pmul_resp hf hg)
 one_mul Z := cls_ind λ g => by
  have e := cls_sound (sm_one g)
  exact e
 mul_one Z := cls_ind λ f => by
  have e := cls_sound (sm_onr f)
  exact e
 natural := by
  intro Z W h
  refine cls_ind λ f => cls_ind λ g => ?_
  exact congrArg pointedClass (pmul_post h f g)
 mul_assoc Z := cls_ind λ f => cls_ind λ g => cls_ind λ k => by
  have e := cls_sound (sm_assoc f g k)
  exact e
 inv Z := lift1 pinv (λ _ _ h => pinv_resp h)
 inv_mul_cancel Z := cls_ind λ f => by
  have e := cls_sound (sm_invl f)
  exact e
 mul_inv_cancel Z := cls_ind λ f => by
  have e := cls_sound (sm_invr f)
  exact e
def magTr {X A : PointedSpace} (s : PointedMap X A) (r : PointedMap A X)
  (h : PointedHomotopic (r.comp s) (PointedMap.id X)) (M : NaturalUnitalMagma A) :
  NaturalUnitalMagma X where
 mul Z a b := prc s (M.mul Z (prc r a) (prc r b))
 one_mul Z a := by
  show prc s (M.mul Z (prc r (constClass X Z)) (prc r a)) = a
  rw [prc_const, M.one_mul, prc_pre s r h]
 mul_one Z a := by
  show prc s (M.mul Z (prc r a) (prc r (constClass X Z))) = a
  rw [prc_const, M.mul_one, prc_pre s r h]
 natural := by
  intro Z W k a b
  show postCompClass k (prc s (M.mul Z (prc r a) (prc r b))) =
   prc s (M.mul W (prc r (postCompClass k a)) (prc r (postCompClass k b)))
  rw [prc_post, prc_post, ← M.natural, prc_post]
def grpTr {X A : PointedSpace} (E : PointedHomotopyEquiv X A) (N : NaturalGroupStructure A) :
  NaturalGroupStructure X :=
 { magTr E.toFun E.invFun E.left_inv N.1 with
  mul_assoc := λ Z a b c => by
   show prc E.toFun (N.mul Z (prc E.invFun (prc E.toFun (N.mul Z (prc E.invFun a)
     (prc E.invFun b)))) (prc E.invFun c)) =
    prc E.toFun (N.mul Z (prc E.invFun a) (prc E.invFun (prc E.toFun (N.mul Z
     (prc E.invFun b) (prc E.invFun c)))))
   rw [prc_pre E.invFun E.toFun E.right_inv, prc_pre E.invFun E.toFun E.right_inv,
    N.mul_assoc]
  inv := λ Z a => prc E.toFun (N.inv Z (prc E.invFun a))
  inv_mul_cancel := λ Z a => by
   show prc E.toFun (N.mul Z (prc E.invFun (prc E.toFun (N.inv Z (prc E.invFun a))))
    (prc E.invFun a)) = constClass X Z
   rw [prc_pre E.invFun E.toFun E.right_inv, N.inv_mul_cancel, prc_const]
  mul_inv_cancel := λ Z a => by
   show prc E.toFun (N.mul Z (prc E.invFun a)
    (prc E.invFun (prc E.toFun (N.inv Z (prc E.invFun a))))) = constClass X Z
   rw [prc_pre E.invFun E.toFun E.right_inv, N.mul_inv_cancel, prc_const] }
def cmul {X Z : PointedSpace} (C : CoHSpace X) (f g : PointedMap X Z) : PointedMap X Z :=
 (wedgeCod f g).comp C.comul
lemma cmul_one {X Z : PointedSpace} (C : CoHSpace X) (g : PointedMap X Z) :
  PointedHomotopic (cmul C (PointedMap.const X Z) g) g := by
 have L : ∀ q, (wedgeCod (PointedMap.const X Z) g).toFun q =
   g.toFun ((wedgeProj₂ X X).toFun q) :=
  wedge_ind (λ _ => g.map_pt.symm) (λ _ => rfl)
 have E : cmul C (PointedMap.const X Z) g = g.comp ((wedgeProj₂ X X).comp C.comul) :=
  pm_ext λ _ => L _
 rw [E]
 have := hcomp_left g C.counit_right
 rw [comp_id'] at this
 exact this
lemma cmul_onr {X Z : PointedSpace} (C : CoHSpace X) (f : PointedMap X Z) :
  PointedHomotopic (cmul C f (PointedMap.const X Z)) f := by
 have L : ∀ q, (wedgeCod f (PointedMap.const X Z)).toFun q =
   f.toFun ((wedgeProj₁ X X).toFun q) :=
  wedge_ind (λ _ => rfl) (λ _ => f.map_pt.symm)
 have E : cmul C f (PointedMap.const X Z) = f.comp ((wedgeProj₁ X X).comp C.comul) :=
  pm_ext λ _ => L _
 rw [E]
 have := hcomp_left f C.counit_left
 rw [comp_id'] at this
 exact this
lemma cmul_post {X Z W : PointedSpace} (C : CoHSpace X) (h : PointedMap Z W)
  (f g : PointedMap X Z) : h.comp (cmul C f g) = cmul C (h.comp f) (h.comp g) := by
 have L : ∀ q, h.toFun ((wedgeCod f g).toFun q) = (wedgeCod (h.comp f) (h.comp g)).toFun q :=
  wedge_ind (λ _ => rfl) (λ _ => rfl)
 exact pm_ext λ _ => L _
def magFromCoh {X : PointedSpace} (C : CoHSpace X) : NaturalUnitalMagma X where
 mul Z := lift2 (cmul C) (λ _ _ _ _ hf hg => hcomp_right C.comul (wcod_resp hf hg))
 one_mul Z := cls_ind λ g => by
  have e := cls_sound (cmul_one C g)
  exact e
 mul_one Z := cls_ind λ f => by
  have e := cls_sound (cmul_onr C f)
  exact e
 natural := by
  intro Z W h
  refine cls_ind λ f => cls_ind λ g => ?_
  exact congrArg pointedClass (cmul_post C h f g)
lemma cmul_assoc {X Z : PointedSpace} (G : HomotopyCoGroup X) (f g k : PointedMap X Z) :
  PointedHomotopic (cmul G.toCoHSpace (cmul G.toCoHSpace f g) k)
   (cmul G.toCoHSpace f (cmul G.toCoHSpace g k)) := by
 let W := wedgeCod f (wedgeCod g k)
 have L : ∀ q, (wedgeCod f g).toFun q =
   W.toFun ((wedgeAssoc X X X).toFun ((wedgeInl (WedgeSum X X) X).toFun q)) :=
  wedge_ind (λ _ => rfl) (λ _ => rfl)
 have L2 : ∀ q, (wedgeCod (cmul G.toCoHSpace f g) k).toFun q =
   W.toFun ((wedgeAssoc X X X).toFun ((wedgeMap G.comul (PointedMap.id X)).toFun q)) :=
  wedge_ind (λ _ => L _) (λ _ => rfl)
 have L3 : ∀ q, (wedgeCod f (cmul G.toCoHSpace g k)).toFun q =
   W.toFun ((wedgeMap (PointedMap.id X) G.comul).toFun q) :=
  wedge_ind (λ _ => rfl) (λ _ => rfl)
 have E1 : cmul G.toCoHSpace (cmul G.toCoHSpace f g) k =
   W.comp ((wedgeAssoc X X X).comp ((wedgeMap G.comul (PointedMap.id X)).comp G.comul)) :=
  pm_ext λ _ => L2 _
 have E2 : cmul G.toCoHSpace f (cmul G.toCoHSpace g k) =
   W.comp ((wedgeMap (PointedMap.id X) G.comul).comp G.comul) :=
  pm_ext λ _ => L3 _
 rw [E1, E2]
 exact hcomp_left W G.coassoc
lemma cmul_invl {X Z : PointedSpace} (G : HomotopyCoGroup X) (f : PointedMap X Z) :
  PointedHomotopic (cmul G.toCoHSpace (f.comp G.coinv) f) (PointedMap.const X Z) := by
 have L : ∀ q, (wedgeCod (f.comp G.coinv) f).toFun q =
   f.toFun ((wedgeFold X).toFun ((wedgeMap G.coinv (PointedMap.id X)).toFun q)) :=
  wedge_ind (λ _ => rfl) (λ _ => rfl)
 have E : cmul G.toCoHSpace (f.comp G.coinv) f =
   f.comp ((wedgeFold X).comp ((wedgeMap G.coinv (PointedMap.id X)).comp G.comul)) :=
  pm_ext λ _ => L _
 rw [E]
 have := hcomp_left f G.coinv_left
 have E2 : f.comp (PointedMap.const X X) = PointedMap.const X Z := pm_ext λ _ => f.map_pt
 rw [E2] at this
 exact this
lemma cmul_invr {X Z : PointedSpace} (G : HomotopyCoGroup X) (f : PointedMap X Z) :
  PointedHomotopic (cmul G.toCoHSpace f (f.comp G.coinv)) (PointedMap.const X Z) := by
 have L : ∀ q, (wedgeCod f (f.comp G.coinv)).toFun q =
   f.toFun ((wedgeFold X).toFun ((wedgeMap (PointedMap.id X) G.coinv).toFun q)) :=
  wedge_ind (λ _ => rfl) (λ _ => rfl)
 have E : cmul G.toCoHSpace f (f.comp G.coinv) =
   f.comp ((wedgeFold X).comp ((wedgeMap (PointedMap.id X) G.coinv).comp G.comul)) :=
  pm_ext λ _ => L _
 rw [E]
 have := hcomp_left f G.coinv_right
 have E2 : f.comp (PointedMap.const X X) = PointedMap.const X Z := pm_ext λ _ => f.map_pt
 rw [E2] at this
 exact this
def grpFromCog {X : PointedSpace} (G : HomotopyCoGroup X) : NaturalGroupStructure X :=
 { magFromCoh G.toCoHSpace with
  mul_assoc := λ Z => cls_ind λ f => cls_ind λ g => cls_ind λ k => by
   have e := cls_sound (cmul_assoc G f g k)
   exact e
  inv := λ Z => lift1 (λ f => f.comp G.coinv) (λ _ _ h => hcomp_right G.coinv h)
  inv_mul_cancel := λ Z => cls_ind λ f => by
   have e := cls_sound (cmul_invl G f)
   exact e
  mul_inv_cancel := λ Z => cls_ind λ f => by
   have e := cls_sound (cmul_invr G f)
   exact e }
def mcom {X : PointedSpace} (M : NaturalUnitalMagma X) : PointedMap X (WedgeSum X X) :=
 Quotient.out (s := pointedHomotopicSetoid X (WedgeSum X X))
  (M.mul _ (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X)))
lemma mcom_key {X Z : PointedSpace} (M : NaturalUnitalMagma X) (h : PointedMap (WedgeSum X X) Z) :
  pointedClass (h.comp (mcom M)) = M.mul Z (pointedClass (h.comp (wedgeInl X X)))
   (pointedClass (h.comp (wedgeInr X X))) := by
 have e : pointedClass (mcom M) =
   M.mul _ (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X)) :=
  Quotient.out_eq (s := pointedHomotopicSetoid X (WedgeSum X X)) _
 have := M.natural h (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X))
 rw [← e] at this
 exact this
lemma coh_l {X : PointedSpace} (M : NaturalUnitalMagma X) :
  PointedHomotopic ((wedgeProj₁ X X).comp (mcom M)) (PointedMap.id X) := by
 apply cls_exact
 rw [mcom_key]
 have h1 : (wedgeProj₁ X X).comp (wedgeInl X X) = PointedMap.id X := pm_ext λ _ => rfl
 have h2 : (wedgeProj₁ X X).comp (wedgeInr X X) = PointedMap.const X X := pm_ext λ _ => rfl
 rw [h1, h2]
 exact M.mul_one X _
lemma coh_r {X : PointedSpace} (M : NaturalUnitalMagma X) :
  PointedHomotopic ((wedgeProj₂ X X).comp (mcom M)) (PointedMap.id X) := by
 apply cls_exact
 rw [mcom_key]
 have h1 : (wedgeProj₂ X X).comp (wedgeInl X X) = PointedMap.const X X := pm_ext λ _ => rfl
 have h2 : (wedgeProj₂ X X).comp (wedgeInr X X) = PointedMap.id X := pm_ext λ _ => rfl
 rw [h1, h2]
 exact M.one_mul X _
def cohFromMag {X : PointedSpace} (M : NaturalUnitalMagma X) : CoHSpace X where
 comul := mcom M
 counit_left := coh_l M
 counit_right := coh_r M
def minv {X : PointedSpace} (N : NaturalGroupStructure X) : PointedMap X X :=
 Quotient.out (s := pointedHomotopicSetoid X X) (N.inv X (pointedClass (PointedMap.id X)))
lemma minv_eq {X : PointedSpace} (N : NaturalGroupStructure X) :
  pointedClass (minv N) = N.inv X (pointedClass (PointedMap.id X)) :=
 Quotient.out_eq (s := pointedHomotopicSetoid X X) _
lemma cog_assoc {X : PointedSpace} (N : NaturalGroupStructure X) :
  PointedHomotopic ((wedgeAssoc X X X).comp ((wedgeMap (mcom N.1)
   (PointedMap.id X)).comp (mcom N.1)))
   ((wedgeMap (PointedMap.id X) (mcom N.1)).comp
    (mcom N.1)) := by
 apply cls_exact
 have k1 := mcom_key N.1
  ((wedgeAssoc X X X).comp (wedgeMap (mcom N.1) (PointedMap.id X)))
 have k2 := mcom_key N.1 ((wedgeAssoc X X X).comp (wedgeInl (WedgeSum X X) X))
 have k3 := mcom_key N.1 (wedgeMap (PointedMap.id X) (mcom N.1))
 have k4 := mcom_key N.1 (wedgeInr X (WedgeSum X X))
 have s1 : ((wedgeAssoc X X X).comp (wedgeMap (mcom N.1)
   (PointedMap.id X))).comp (wedgeInl X X) =
   ((wedgeAssoc X X X).comp (wedgeInl (WedgeSum X X) X)).comp (mcom N.1) :=
  pm_ext λ _ => rfl
 have s2 : ((wedgeAssoc X X X).comp (wedgeMap (mcom N.1)
   (PointedMap.id X))).comp (wedgeInr X X) =
   (wedgeInr X (WedgeSum X X)).comp (wedgeInr X X) := pm_ext λ _ => rfl
 have s3 : ((wedgeAssoc X X X).comp (wedgeInl (WedgeSum X X) X)).comp (wedgeInl X X) =
   wedgeInl X (WedgeSum X X) := pm_ext λ _ => rfl
 have s4 : ((wedgeAssoc X X X).comp (wedgeInl (WedgeSum X X) X)).comp (wedgeInr X X) =
   (wedgeInr X (WedgeSum X X)).comp (wedgeInl X X) := pm_ext λ _ => rfl
 have s5 : (wedgeMap (PointedMap.id X) (mcom N.1)).comp (wedgeInl X X) =
   wedgeInl X (WedgeSum X X) := pm_ext λ _ => rfl
 have s6 : (wedgeMap (PointedMap.id X) (mcom N.1)).comp (wedgeInr X X) =
   (wedgeInr X (WedgeSum X X)).comp (mcom N.1) := pm_ext λ _ => rfl
 have e1 : pointedClass ((wedgeAssoc X X X).comp ((wedgeMap (mcom N.1)
   (PointedMap.id X)).comp (mcom N.1))) =
   pointedClass (((wedgeAssoc X X X).comp (wedgeMap (mcom N.1)
   (PointedMap.id X))).comp (mcom N.1)) := rfl
 rw [e1, k1, s1, s2, k2, s3, s4, N.mul_assoc, ← k4, ← s5, ← s6, ← k3]
lemma cog_il {X : PointedSpace} (N : NaturalGroupStructure X) :
  PointedHomotopic ((wedgeFold X).comp ((wedgeMap (minv N) (PointedMap.id X)).comp
   (mcom N.1))) (PointedMap.const X X) := by
 apply cls_exact
 have k := mcom_key N.1 ((wedgeFold X).comp (wedgeMap (minv N) (PointedMap.id X)))
 have s1 : ((wedgeFold X).comp (wedgeMap (minv N) (PointedMap.id X))).comp (wedgeInl X X) = minv N :=
  pm_ext λ _ => rfl
 have s2 : ((wedgeFold X).comp (wedgeMap (minv N) (PointedMap.id X))).comp (wedgeInr X X) =
   PointedMap.id X := pm_ext λ _ => rfl
 have e1 : pointedClass ((wedgeFold X).comp ((wedgeMap (minv N) (PointedMap.id X)).comp
   (mcom N.1))) = pointedClass (((wedgeFold X).comp
   (wedgeMap (minv N) (PointedMap.id X))).comp (mcom N.1)) := rfl
 rw [e1, k, s1, s2, minv_eq]
 exact N.inv_mul_cancel X _
lemma cog_ir {X : PointedSpace} (N : NaturalGroupStructure X) :
  PointedHomotopic ((wedgeFold X).comp ((wedgeMap (PointedMap.id X) (minv N)).comp
   (mcom N.1))) (PointedMap.const X X) := by
 apply cls_exact
 have k := mcom_key N.1 ((wedgeFold X).comp (wedgeMap (PointedMap.id X) (minv N)))
 have s1 : ((wedgeFold X).comp (wedgeMap (PointedMap.id X) (minv N))).comp (wedgeInl X X) =
   PointedMap.id X := pm_ext λ _ => rfl
 have s2 : ((wedgeFold X).comp (wedgeMap (PointedMap.id X) (minv N))).comp (wedgeInr X X) =
   minv N := pm_ext λ _ => rfl
 have e1 : pointedClass ((wedgeFold X).comp ((wedgeMap (PointedMap.id X) (minv N)).comp
   (mcom N.1))) = pointedClass (((wedgeFold X).comp
   (wedgeMap (PointedMap.id X) (minv N))).comp (mcom N.1)) := rfl
 rw [e1, k, s1, s2, minv_eq]
 exact N.mul_inv_cancel X _
def cogFromGrp {X : PointedSpace} (N : NaturalGroupStructure X) : HomotopyCoGroup X where
 comul := mcom N.1
 counit_left := coh_l _
 counit_right := coh_r _
 coassoc := cog_assoc N
 coinv := minv N
 coinv_left := cog_il N
 coinv_right := cog_ir N
lemma part2 (X Y : PointedSpace) (h : Nonempty (PointedHomotopyEquiv X (ReducedSusp Y))) :
  Nonempty (HomotopyCoGroup X) := by
 obtain ⟨E⟩ := h
 exact ⟨cogFromGrp (grpTr E (sGrp Y))⟩
lemma part4 (X : PointedSpace) (C : CoHSpace X) :
  PointedHomotopic ((wedgeIncl X X).comp C.comul) (diagMap X) := by
 obtain ⟨F1⟩ := C.counit_left
 obtain ⟨F2⟩ := C.counit_right
 have L : ∀ q, (wedgeIncl X X).toFun q =
   ((wedgeProj₁ X X).toFun q, (wedgeProj₂ X X).toFun q) :=
  wedge_ind (λ _ => rfl) (λ _ => rfl)
 refine mkHom _ _ (λ p => (F1 p, F2 p)) (F1.continuous.prodMk F2.continuous) ?_ ?_ ?_
 ·intro x
  show (F1 (0, x), F2 (0, x)) = (wedgeIncl X X).toFun (C.comul.toFun x)
  rw [F1.apply_zero, F2.apply_zero]
  exact (L _).symm
 ·intro x
  show (F1 (1, x), F2 (1, x)) = (x, x)
  rw [F1.apply_one, F2.apply_one]
  try rfl
 ·intro t
  show (F1 (t, X.pt), F2 (t, X.pt)) = (X.pt, X.pt)
  rw [hpt F1 t, hpt F2 t]
lemma part4b (X : PointedSpace) (C : CoHSpace X) (R : ReducedCohomologyCupData)
  (a b : R.H X) : R.cup a b = R.zero X := by
 rw [R.cup_eq_diag, ← R.map_homotopic (part4 X C), R.map_comp, R.wedge_vanish, R.map_zero]
lemma part5a (X Y : PointedSpace) (h : Nonempty (PointedHomotopyEquiv X (ReducedSusp Y))) :
  ∃ s : PointedMap X (ReducedSusp (LoopSpacePt X)),
   PointedHomotopic ((suspCounit X).comp s) (PointedMap.id X) := by
 obtain ⟨E⟩ := h
 refine ⟨(suspMap (loopMap E.invFun)).comp ((suspMap (suspUnit Y)).comp E.toFun), ?_⟩
 have L : ∀ q, (suspCounit X).toFun ((suspMap (loopMap E.invFun)).toFun
   ((suspMap (suspUnit Y)).toFun q)) = E.invFun.toFun q :=
  susp_ind λ _ _ => rfl
 have e : (suspCounit X).comp ((suspMap (loopMap E.invFun)).comp
   ((suspMap (suspUnit Y)).comp E.toFun)) = E.invFun.comp E.toFun :=
  pm_ext λ _ => L _
 rw [e]
 exact E.left_inv
lemma part5b (X : PointedSpace)
  (h : ∃ s : PointedMap X (ReducedSusp (LoopSpacePt X)),
   PointedHomotopic ((suspCounit X).comp s) (PointedMap.id X)) : Nonempty (CoHSpace X) := by
 obtain ⟨s, hs⟩ := h
 exact ⟨cohFromMag (magTr s (suspCounit X) hs (sGrp (LoopSpacePt X)).toNaturalUnitalMagma)⟩
end P229004
open P229004 in
theorem OMA.solution : type_of% @OMA.S_mo_229004.main := by
 refine ⟨λ Y Z => ⟨p1a, p1b, ⟨eAdj Y Z, λ _ => rfl⟩⟩,
  λ Y => pm_ext (susp_ind λ _ _ => rfl),
  λ X => pm_ext λ _ => lext λ _ => rfl, part2,
  λ X => ⟨⟨λ ⟨C⟩ => ⟨magFromCoh C⟩, λ ⟨M⟩ => ⟨cohFromMag M⟩⟩,
   ⟨λ ⟨G⟩ => ⟨grpFromCog G⟩, λ ⟨N⟩ => ⟨cogFromGrp N⟩⟩⟩,
  λ X C => ⟨part4 X C, λ R a b => part4b X C R a b⟩, part5a, part5b⟩
end
