import OMAStatements.S_mo_512813

namespace OMA.S_mo_512813.D175
open OMA.S_mo_512813
def Yh (C:SmallCat) {X Y:C.Obj} (e:C.Hom X Y):Prop:=
 ∃ i:C.Hom Y X,C.comp e i=C.id X∧C.comp i e=C.id Y
section
variable {B A:SmallCat} {L:SmallFunctor B A} {Q:SmallFunctor A B} (a:SmallAdjunction L Q)
def Yb (X:B.Obj):B.Hom X (Q.obj (L.obj X)):=a.unit.app X
def Ya (Z:A.Obj):A.Hom (L.obj (Q.obj Z)) Z:=a.counit.app Z
theorem Ym {X Y:B.Obj} (f:B.Hom X Y):
  B.comp f (Yb a Y)=B.comp (Yb a X) (Q.map (L.map f)):=a.unit.naturality f
theorem Yaj {Z W:A.Obj} (g:A.Hom Z W):
  A.comp (L.map (Q.map g)) (Ya a W)=A.comp (Ya a Z) g:=a.counit.naturality g
theorem YR (X:B.Obj):A.comp (L.map (Yb a X)) (Ya a (L.obj X))=A.id (L.obj X):=a.left_triangle X
theorem YG (Z:A.Obj):B.comp (Yb a (Q.obj Z)) (Q.map (Ya a Z))=B.id (Q.obj Z):=a.right_triangle Z
theorem Yn {X:B.Obj} {Z:A.Obj} (g:A.Hom (L.obj X) Z):
  A.comp (L.map (B.comp (Yb a X) (Q.map g))) (Ya a Z)=g:=by
 rw[L.map_comp,A.comp_assoc,Yaj a g,<- A.comp_assoc,YR a,A.id_comp]
theorem Yy {X:B.Obj} {Z:A.Obj} (f:B.Hom X (Q.obj Z)):
  B.comp (Yb a X) (Q.map (A.comp (L.map f) (Ya a Z)))=f:=by
 rw[Q.map_comp,<- B.comp_assoc,<- Ym a f,B.comp_assoc,YG a,B.comp_id]
theorem Yak:IsFullyFaithful L↔∀ X,Yh B (Yb a X):=by
 constructor
 .intro hL X
  obtain ⟨m,hm⟩:=(hL (Q.obj (L.obj X)) X).2 (Ya a (L.obj X))
  refine ⟨m,?_,?_⟩
  .apply (hL X X).1
   rw[L.map_comp,hm,YR a,L.map_id]
  .rw[Ym a m,hm,YG a]
 .intro hη X Y
  obtain ⟨iY,k,l⟩:=hη Y
  obtain ⟨iX,o,r⟩:=hη X
  have i:∀ g g':A.Hom (L.obj X) (L.obj Y),
    B.comp (Yb a X) (Q.map g)=B.comp (Yb a X) (Q.map g')->g=g':=by
   intro g g' h
   rw[<- Yn a g,<- Yn a g',h]
  refine ⟨fun f g h=>?_,fun h=>⟨B.comp (B.comp (Yb a X) (Q.map h)) iY,?_⟩⟩
  .have e1:B.comp f (Yb a Y)=B.comp g (Yb a Y):=by
    rw[Ym a f,Ym a g,h]
   have:=congrArg (fun t=>B.comp t iY) e1
   simp only[B.comp_assoc,k,B.comp_id] at this
   exact this
  .apply i
   rw[<- Ym a,B.comp_assoc,l,B.comp_id]
end
section
variable {B A:SmallCat} {Q:SmallFunctor A B} {R:SmallFunctor B A} (a:SmallAdjunction Q R)
def Yf (W:A.Obj):A.Hom W (R.obj (Q.obj W)):=a.unit.app W
def Yc (Y:B.Obj):B.Hom (Q.obj (R.obj Y)) Y:=a.counit.app Y
theorem Yal {W W':A.Obj} (g:A.Hom W W'):
  A.comp g (Yf a W')=A.comp (Yf a W) (R.map (Q.map g)):=a.unit.naturality g
theorem Yo {Y Z:B.Obj} (f:B.Hom Y Z):
  B.comp (Q.map (R.map f)) (Yc a Z)=B.comp (Yc a Y) f:=a.counit.naturality f
theorem YH (W:A.Obj):B.comp (Q.map (Yf a W)) (Yc a (Q.obj W))=B.id (Q.obj W):=a.left_triangle W
theorem Yz (Y:B.Obj):A.comp (Yf a (R.obj Y)) (R.map (Yc a Y))=A.id (R.obj Y):=a.right_triangle Y
theorem YA {W:A.Obj} {Y:B.Obj} (k:A.Hom W (R.obj Y)):
  A.comp (Yf a W) (R.map (B.comp (Q.map k) (Yc a Y)))=k:=by
 rw[R.map_comp,<- A.comp_assoc,<- Yal a k,A.comp_assoc,Yz a,A.comp_id]
theorem YS {W:A.Obj} {Y:B.Obj} (s:B.Hom (Q.obj W) Y):
  B.comp (Q.map (A.comp (Yf a W) (R.map s))) (Yc a Y)=s:=by
 rw[Q.map_comp,B.comp_assoc,Yo a s,<- B.comp_assoc,YH a,B.id_comp]
theorem Yam:IsFullyFaithful R↔∀ Y,Yh B (Yc a Y):=by
 constructor
 .intro hR Y
  obtain ⟨n,hn⟩:=(hR Y (Q.obj (R.obj Y))).2 (Yf a (R.obj Y))
  refine ⟨n,?_,?_⟩
  .rw[<- Yo a n,hn,YH a]
  .apply (hR Y Y).1
   rw[R.map_comp,hn,Yz a,R.map_id]
 .intro hε Y Z
  obtain ⟨iY,l,o⟩:=hε Y
  have i:∀ k k':A.Hom (R.obj Y) (R.obj Z),
    B.comp (Q.map k) (Yc a Z)=B.comp (Q.map k') (Yc a Z)->k=k':=by
   intro k k' h
   rw[<- YA a k,<- YA a k',h]
  refine ⟨fun f g h=>?_,fun k=>⟨B.comp iY (B.comp (Q.map k) (Yc a Z)),?_⟩⟩
  .have e1:B.comp (Yc a Y) f=B.comp (Yc a Y) g:=by
    rw[<- Yo a f,<- Yo a g,h]
   have:=congrArg (fun t=>B.comp iY t) e1
   simp only[<- B.comp_assoc,o,B.id_comp] at this
   exact this
  .apply i
   rw[Yo a,<- B.comp_assoc,l,B.id_comp]
end
theorem Yan (C:SmallCat) {P Y:C.Obj} (e:C.Hom P Y)
  (k:∀ t t':C.Hom P P,C.comp t e=C.comp t' e->t=t')
  (i:∃ n:C.Hom Y P,C.comp n e=C.id Y):Yh C e:=by
 obtain ⟨n,hn⟩:=i
 refine ⟨n,k _ _ ?_,hn⟩
 rw[C.comp_assoc,hn,C.comp_id,C.id_comp]
theorem Yao (C:SmallCat) {X P:C.Obj} (e:C.Hom X P)
  (k:∀ t t':C.Hom P P,C.comp e t=C.comp e t'->t=t')
  (i:∃ m:C.Hom P X,C.comp e m=C.id X):Yh C e:=by
 obtain ⟨m,hm⟩:=i
 refine ⟨m,hm,k _ _ ?_⟩
 rw[<- C.comp_assoc,hm,C.comp_id,C.id_comp]
section
variable {B A:SmallCat} {L R:SmallFunctor B A} {Q:SmallFunctor A B}
 (a1:SmallAdjunction L Q) (a2:SmallAdjunction Q R)
theorem YI {Y' Y:B.Obj} (t:B.Hom Y' (Q.obj (R.obj Y))):
  B.comp (Yb a1 Y') (B.comp (Q.map (A.comp (L.map t) (Ya a1 (R.obj Y)))) (Yc a2 Y)) =
   B.comp t (Yc a2 Y):=by
 rw[Q.map_comp,<- B.comp_assoc,<- B.comp_assoc,<- Ym a1 t,B.comp_assoc t,YG a1,B.comp_id]
theorem YJ {X Y:B.Obj} (s:B.Hom (Q.obj (L.obj X)) Y):
  B.comp (B.comp (Yb a1 X) (Q.map (A.comp (Yf a2 (L.obj X)) (R.map s)))) (Yc a2 Y) =
   B.comp (Yb a1 X) s:=by
 rw[Q.map_comp,B.comp_assoc,B.comp_assoc,Yo a2 s,<- B.comp_assoc (Q.map _),YH a2,B.id_comp]
theorem Yap (hη:∀ X,Yh B (Yb a1 X)) (Y:B.Obj):Yh B (Yc a2 Y):=by
 apply Yan
 .intro t t' h
  obtain ⟨i,l,o⟩:=hη (Q.obj (R.obj Y))
  rw[<- YI a1 a2 t,<- YI a1 a2 t'] at h
  have h2:=congrArg (B.comp i) h
  simp only[<- B.comp_assoc,o,B.id_comp] at h2
  have h3:=congrArg (fun k=>A.comp (Yf a2 _) (R.map k)) h2
  simp only[YA] at h3
  have h4:=congrArg (fun g=>B.comp (Yb a1 _) (Q.map g)) h3
  simp only[Yy] at h4
  exact h4
 .obtain ⟨i,l,o⟩:=hη Y
  let k:=A.comp (Yf a2 (L.obj Y)) (R.map i)
  refine ⟨B.comp (Yb a1 Y) (Q.map k),?_⟩
  rw[<- YI a1 a2,Yn a1,YS a2,l]
theorem Yaq (hε:∀ Y,Yh B (Yc a2 Y)) (X:B.Obj):Yh B (Yb a1 X):=by
 apply Yao
 .intro s s' h
  obtain ⟨i,l,o⟩:=hε (Q.obj (L.obj X))
  rw[<- YJ a1 a2 s,<- YJ a1 a2 s'] at h
  have h2:=congrArg (fun t=>B.comp t i) h
  simp only[B.comp_assoc,l,B.comp_id] at h2
  have h3:=congrArg (fun f=>A.comp (L.map f) (Ya a1 _)) h2
  simp only[Yn] at h3
  have h4:=congrArg (fun k=>B.comp (Q.map k) (Yc a2 _)) h3
  simp only[YS] at h4
  exact h4
 .obtain ⟨i,l,o⟩:=hε X
  let s:=B.comp (Q.map (A.comp (L.map i) (Ya a1 (R.obj X)))) (Yc a2 X)
  refine ⟨s,?_⟩
  rw[<- YJ a1 a2 s]
  show B.comp (B.comp (Yb a1 X) (Q.map (A.comp (Yf a2 (L.obj X))
   (R.map (B.comp (Q.map (A.comp (L.map i) (Ya a1 (R.obj X)))) (Yc a2 X)))))) (Yc a2 X)=_
  rw[YA a2,Yy a1,o]
end
theorem Yar (B A:SmallCat) (L R:SmallFunctor B A) (Q:SmallFunctor A B)
  (a1:SmallAdjunction L Q) (a2:SmallAdjunction Q R):IsFullyFaithful L↔IsFullyFaithful R:=by
 rw[Yak a1,Yam a2]
 exact ⟨fun h=>Yap a1 a2 h,fun h=>Yaq a1 a2 h⟩
theorem Yp {P:Poset} {F G:PosetFun P} {α β:PosetNat F G}
  (h:∀ x a,α.app x a=β.app x a):α=β:=by
 cases α with
 | mk a1 n1=>
  cases β with
  | mk a2 n2=>
   have:a1=a2:=funext fun x=>funext fun a=>h x a
   subst this
   rfl
theorem Yas {J:SmallCat} {X Y:CatFun J} {α β:CatNat X Y}
  (h:∀ j a,α.app j a=β.app j a):α=β:=by
 cases α with
 | mk a1 n1=>
  cases β with
  | mk a2 n2=>
   have:a1=a2:=funext fun x=>funext fun a=>h x a
   subst this
   rfl
theorem Yat {P:Poset} {A B:FunOmega P} (h:A.toFun=B.toFun):A=B:=by
 cases A with
 | mk f1 p1=>
  cases B with
  | mk f2 p2=>
   dsimp only at h
   subst h
   rfl
theorem mm {P:Poset} (X:PosetFun P) {x y z:P.Carrier} (h1:P.le x y) (h2:P.le y z)
  (h3:P.le x z) (a:X.obj x):X.map h2 (X.map h1 a)=X.map h3 a:=by
 rw[<- X.map_comp]
theorem YT {P:Poset} (X:PosetFun P) {x y y' z:P.Carrier} (h1:P.le x y) (h2:P.le y z)
  (h3:P.le x y') (h4:P.le y' z) (a:X.obj x):X.map h2 (X.map h1 a)=X.map h4 (X.map h3 a):=by
 rw[mm X h1 h2 (P.le_trans h1 h2),mm X h3 h4 (P.le_trans h1 h2)]
theorem YU {P:Poset} (X:PosetFun P) {x y:P.Carrier} (h1:P.le x y) (h2:P.le y x)
  (a:X.obj x):X.map h2 (X.map h1 a)=a:=by
 rw[mm X h1 h2 (P.le_refl x)]
 exact X.map_id x a
theorem Ys {P:Poset} (X:PosetFun P) {x:P.Carrier} (h:P.le x x) (a:X.obj x):
  X.map h a=a:=X.map_id x a
theorem Yau {C:Poset} (X:PosetFun C) (g:MonoMap C C) (hg:∀ c,g.toFun c=c):
  precompPosetFun g X=X:=by
 cases g with
 | mk f hm=>
  have:f=fun c=>c:=funext hg
  subst this
  rfl
section P1
variable {C D:Poset} (FQ:MonoMap C D) (GQ:MonoMap D C)
theorem Yav (hsec:GaloisSection FQ GQ):PreservesDirSup FQ:=by
 intro S s _ hs
 refine ⟨?_,?_⟩
 .intro y ⟨x,hx,i⟩
  subst i
  exact FQ.mono (hs.1 x hx)
 .intro u hu
  apply (hsec.1 s u).2
  apply hs.2
  intro x hx
  exact (hsec.1 x u).1 (hu _ ⟨x,hx,rfl⟩)
theorem Yaw (hsec:GaloisSection FQ GQ) (hGQ:PreservesDirSup GQ) (hFQ:PreservesDirSup FQ)
  (S:FunOmega C):precompOmega FQ hFQ (precompOmega GQ hGQ S)=S:=by
 apply Yat
 exact Yau S.toFun ⟨fun c=>GQ.toFun (FQ.toFun c),fun h=>GQ.mono (FQ.mono h)⟩ hsec.2
theorem Yq (hsec:GaloisSection FQ GQ) (c:C.Carrier):C.le c (GQ.toFun (FQ.toFun c)):=
 (hsec.1 c (FQ.toFun c)).1 (D.le_refl _)
theorem Yax (hsec:GaloisSection FQ GQ) (d:D.Carrier):D.le (FQ.toFun (GQ.toFun d)) d:=
 (hsec.1 (GQ.toFun d) d).2 (C.le_refl _)
theorem Yay (hsec:GaloisSection FQ GQ) (hGQ:PreservesDirSup GQ) (hFQ:PreservesDirSup FQ):
  FunOmegaAdjunction (precompOmega GQ hGQ) (fun f=>precompOmegaNat GQ hGQ f)
   (precompOmega FQ hFQ) (fun g=>precompOmegaNat FQ hFQ g):=by
 refine ⟨fun X=>⟨fun c a=>X.toFun.map (Yq FQ GQ hsec c) a,fun h a=>?_⟩,
  fun Y=>⟨fun d a=>Y.toFun.map (Yax FQ GQ hsec d) a,fun h a=>?_⟩,?_,?_,?_,?_⟩
 .exact YT X.toFun _ _ _ _ a
 .exact YT Y.toFun _ _ _ _ a
 .intro XW XE f
  apply Yp
  intro x a
  exact (f.naturality _ a).symm
 .intro YWx YEx g
  apply Yp
  intro x a
  exact (g.naturality _ a).symm
 .intro X
  apply Yp
  intro x a
  exact YU X.toFun _ _ a
 .intro Y
  apply Yp
  intro x a
  exact YU Y.toFun _ _ a
end P1
theorem YV {C D:Poset} (GQ:MonoMap D C) (hGQ:PreservesDirSup GQ)
  (J:SmallCat) (V:FunOmegaToTopos C J) (Vbar:FunOmegaToTopos D J)
  (e:∀ S,CatNatIso (V.obj S) (Vbar.obj (precompOmega GQ hGQ S)))
  (he:∀ {A B:FunOmega C} (f:FunOmegaHom A B),
   catNatComp (V.map f) (e B).hom =
   catNatComp (e A).hom (Vbar.map (precompOmegaNat GQ hGQ f)))
  (l:IsLeftExactOmega Vbar):IsLeftExactOmega V:=by
 have i:∀ {A B:FunOmega C} (f:FunOmegaHom A B) j (x:(V.obj A).obj j),
   (e B).hom.app j ((V.map f).app j x) =
    (Vbar.map (precompOmegaNat GQ hGQ f)).app j ((e A).hom.app j x):=by
  intro A B f j x
  have:=congrArg (fun γ=>γ.app j x) (he f)
  exact this
 have k:∀ (S:FunOmega C) j (x y:(V.obj S).obj j),
   (e S).hom.app j x=(e S).hom.app j y->x=y:=by
  intro S j x y h
  rw[<- (e S).hom_inv j x,<- (e S).hom_inv j y,h]
 refine ⟨?_,?_⟩
 .intro T hT j
  have O:(precompOmega GQ hGQ T).toFun=termPosetFun D:=by
   show precompPosetFun GQ T.toFun=termPosetFun D
   rw[hT]
   rfl
  obtain ⟨t,ht⟩:=l.1 _ O j
  refine ⟨(e T).inv.app j t,fun x=>?_⟩
  apply k
  rw[(e T).inv_hom]
  exact ht _
 .intro A B E α β Pb hPb pW pE hpW hpE j
  cases Pb with
  | mk fPb hpres=>
   dsimp only at hPb
   subst hPb
   have hl:=l.2 (precompOmega GQ hGQ A) (precompOmega GQ hGQ B) (precompOmega GQ hGQ E)
    (precompOmegaNat GQ hGQ α) (precompOmegaNat GQ hGQ β)
    (precompOmega GQ hGQ ⟨pbPosetFun α β,hpres⟩) rfl
    (precompOmegaNat GQ hGQ pW) (precompOmegaNat GQ hGQ pE)
    (fun x u=>hpW (GQ.toFun x) u) (fun x u=>hpE (GQ.toFun x) u) j
   obtain ⟨I,o⟩:=hl
   refine ⟨?_,?_⟩
   .intro x y N
    have h1:=congrArg (fun z=>z.1.1) N
    have h2:=congrArg (fun z=>z.1.2) N
    simp only at h1 h2
    apply k
    apply I
    apply Subtype.ext
    simp only
    rw[<- i,<- i,<- i,<- i,h1,h2]
   .intro ⟨⟨a,b⟩,hab⟩
    simp only at hab
    have r:(Vbar.map (precompOmegaNat GQ hGQ α)).app j ((e A).hom.app j a) =
      (Vbar.map (precompOmegaNat GQ hGQ β)).app j ((e B).hom.app j b):=by
     rw[<- i,<- i,hab]
    obtain ⟨w,hw⟩:=o ⟨((e A).hom.app j a,(e B).hom.app j b),r⟩
    have K:=congrArg (fun z=>z.1.1) hw
    have M:=congrArg (fun z=>z.1.2) hw
    simp only at K M
    refine ⟨(e _).inv.app j w,?_⟩
    apply Subtype.ext
    simp only
    have k1:(V.map pW).app j ((e _).inv.app j w)=a:=by
     apply k
     rw[i,(e _).inv_hom]
     exact K
    have k2:(V.map pE).app j ((e _).inv.app j w)=b:=by
     apply k
     rw[i,(e _).inv_hom]
     exact M
    rw[k1,k2]
theorem YK (a b:NatInf):natInfLe a b∨natInfLe b a:=by
 cases a with
 | fin m=>
  cases b with
  | fin n=>exact Nat.le_total m n
  | infty=>exact Or.inl trivial
 | infty=>
  cases b with
  | fin n=>exact Or.inr trivial
  | infty=>exact Or.inl trivial
def Yd:NatInf->Prop:=fun c=>∃ n,c=.fin n
theorem Yt:IsDirected natInfPoset Yd:=by
 refine ⟨⟨.fin 0,0,rfl⟩,?_⟩
 intro x y ⟨m,hm⟩ ⟨n,hn⟩
 subst hm;subst hn
 refine ⟨.fin (Nat.max m n),⟨_,rfl⟩,?_,?_⟩
 .exact Nat.le_max_left m n
 .exact Nat.le_max_right m n
theorem Yu:IsSup natInfPoset Yd .infty:=by
 refine ⟨fun x _=>by cases x<;>trivial,?_⟩
 intro u hu
 cases u with
 | fin k=>
  have:=hu (.fin (k + 1)) ⟨_,rfl⟩
  exact absurd this (Nat.not_succ_le_self k)
 | infty=>trivial
def YB (k:Nat):PosetFun natInfPoset where
 obj:=fun c=>PLift (natInfLe (.fin k) c)
 map:=fun h a=>⟨natInfPoset.le_trans a.down h⟩
 map_id:=fun _ _=>rfl
 map_comp:=fun _ _ _=>rfl
theorem YW (k:Nat) (S:NatInf->Prop) (s:NatInf) (hS:IsDirected natInfPoset S)
  (hs:IsSup natInfPoset S s) (hk:natInfLe (.fin k) s):∃ x,S x∧natInfLe (.fin k) x:=by
 apply Classical.byContradiction
 intro l
 have i:∀ x,S x->¬ natInfLe (.fin k) x:=fun x hx h=>l ⟨x,hx,h⟩
 cases k with
 | zero=>
  obtain ⟨x,hx⟩:=hS.1
  apply i x hx
  cases x with
  | fin n=>exact Nat.zero_le n
  | infty=>trivial
 | succ k=>
  have hb:natInfLe s (.fin k):=by
   apply hs.2
   intro x hx
   have:=i x hx
   cases x with
   | fin n=>exact Nat.le_of_lt_succ (Nat.lt_of_not_le this)
   | infty=>exact absurd trivial this
  have:=natInfPoset.le_trans hk hb
  exact Nat.not_succ_le_self k this
def yN (k:Nat):FunOmega natInfPoset where
 toFun:=YB k
 preserves:=by
  intro S s hS hs
  refine ⟨?_,?_⟩
  .intro a
   obtain ⟨x,hx,i⟩:=YW k S s hS hs a.down
   exact ⟨x,hx,⟨i⟩,rfl⟩
  .intro x y hx hy a b _
   obtain ⟨z,hz,hxz,hyz⟩:=hS.2 x y hx hy
   exact ⟨z,hz,hxz,hyz,rfl⟩
def Yaz:PosetFun idlNatInfPoset where
 obj:=fun d=>PLift (idlNatInfLe .prinInfty d)
 map:=fun h a=>⟨idlNatInfPoset.le_trans a.down h⟩
 map_id:=fun _ _=>rfl
 map_comp:=fun _ _ _=>rfl
theorem YaA (x:IdlNatInf) (h:¬ idlNatInfLe .prinInfty x):idlNatInfLe x .natIdeal:=by
 cases x with
 | prinFin n=>trivial
 | natIdeal=>trivial
 | prinInfty=>exact absurd trivial h
theorem YX (S:IdlNatInf->Prop) (s:IdlNatInf)
  (hs:IsSup idlNatInfPoset S s) (hk:idlNatInfLe .prinInfty s):
  ∃ x,S x∧idlNatInfLe .prinInfty x:=by
 apply Classical.byContradiction
 intro i
 have hb:idlNatInfLe s .natIdeal:=by
  apply hs.2
  intro x hx
  exact YaA x (fun h=>i ⟨x,hx,h⟩)
 have:=idlNatInfPoset.le_trans hk hb
 exact this
def yI:FunOmega idlNatInfPoset where
 toFun:=Yaz
 preserves:=by
  intro S s hS hs
  refine ⟨?_,?_⟩
  .intro a
   obtain ⟨x,hx,i⟩:=YX S s hs a.down
   exact ⟨x,hx,⟨i⟩,rfl⟩
  .intro x y hx hy a b _
   obtain ⟨z,hz,hxz,hyz⟩:=hS.2 x y hx hy
   exact ⟨z,hz,hxz,hyz,rfl⟩
def YC (P:Poset):FunOmega P where
 toFun:=
  {obj:=fun _=>Empty
   map:=fun _ a=>a.elim
   map_id:=fun _ a=>a.elim
   map_comp:=fun _ _ a=>a.elim }
 preserves:=by
  intro S s _ _
  exact ⟨fun a=>a.elim,fun _ _ _ _ a=>a.elim⟩
def YL (n:Nat):FunOmegaHom (YC natInfPoset) (yN n):=
 ⟨fun _ a=>a.elim,fun _ a=>a.elim⟩
theorem YaB (T:FunOmega natInfPoset) (f:∀ n,FunOmegaHom T (yN n)):
  ∀ c,T.toFun.obj c->False:=by
 have i:∀ m,T.toFun.obj (.fin m)->False:=by
  intro m a
  have:=((f (m + 1)).app (.fin m) a).down
  exact Nat.not_succ_le_self m this
 intro c a
 cases c with
 | fin m=>exact i m a
 | infty=>
  obtain ⟨x,⟨m,hm⟩,b,_⟩:=(T.preserves Yd .infty Yt Yu).1 a
  subst hm
  exact i m b
theorem YY:IsCountableProd (fun n=>yN n) (YC natInfPoset) YL:=by
 intro T f
 have he:=YaB T f
 refine ⟨⟨fun c a=>(he c a).elim,fun _ a=>(he _ a).elim⟩,?_,?_⟩
 .intro n
  apply Yp
  intro x a
  exact (he x a).elim
 .intro u' _
  apply Yp
  intro x a
  exact (he x a).elim
theorem YaC (n:Nat) (d:IdlNatInf) (h:idlNatInfLe .prinInfty d):
  natInfLe (.fin n) (G0Map.toFun d):=by
 cases d with
 | prinFin m=>exact h.elim
 | natIdeal=>exact h.elim
 | prinInfty=>trivial
def YZ (hGQ:PreservesDirSup G0Map) (n:Nat):
  FunOmegaHom yI (precompOmega G0Map hGQ (yN n)):=
 ⟨fun d a=>⟨YaC n d a.down⟩,fun _ _=>rfl⟩
theorem YaD:GaloisSection F0Map G0Map:=by
 refine ⟨?_,?_⟩
 .intro c d
  cases c<;>cases d<;>exact Iff.rfl
 .intro c
  cases c<;>rfl
theorem YaE:GaloisAdj G0Map H0Map:=by
 intro c d
 cases c<;>cases d<;>exact Iff.rfl
theorem Yr:PreservesDirSup G0Map:=by
 intro S s hS hs
 refine ⟨?_,?_⟩
 .intro y ⟨x,hx,I⟩
  subst I
  exact G0Map.mono (hs.1 x hx)
 .intro u hu
  have o:∀ x,S x->natInfLe (G0Map.toFun x) u:=fun x hx=>hu _ ⟨x,hx,rfl⟩
  cases s with
  | prinFin k=>
   have:∃ x,S x∧idlNatInfLe (.prinFin k) x:=by
    apply Classical.byContradiction
    intro r
    have i:∀ x,S x->¬ idlNatInfLe (.prinFin k) x:=fun x hx h=>r ⟨x,hx,h⟩
    cases k with
    | zero=>
     obtain ⟨x,hx⟩:=hS.1
     apply i x hx
     cases x with
     | prinFin n=>exact Nat.zero_le n
     | natIdeal=>trivial
     | prinInfty=>trivial
    | succ k=>
     have hb:idlNatInfLe (.prinFin (k + 1)) (.prinFin k):=by
      refine hs.2 (.prinFin k) ?_
      intro x hx
      have:=i x hx
      cases x with
      | prinFin n=>exact Nat.le_of_lt_succ (Nat.lt_of_not_le this)
      | natIdeal=>exact absurd trivial this
      | prinInfty=>exact absurd trivial this
     exact Nat.not_succ_le_self k hb
   obtain ⟨x,hx,l⟩:=this
   exact natInfPoset.le_trans (G0Map.mono l) (o x hx)
  | natIdeal=>
   cases u with
   | infty=>trivial
   | fin k=>
    have hb:idlNatInfLe .natIdeal (.prinFin k):=by
     refine hs.2 (.prinFin k) ?_
     intro x hx
     have:=o x hx
     cases x with
     | prinFin n=>exact this
     | natIdeal=>exact this.elim
     | prinInfty=>exact this.elim
    exact hb.elim
  | prinInfty=>
   obtain ⟨x,hx,l⟩:=YX S .prinInfty hs trivial
   exact natInfPoset.le_trans (G0Map.mono l) (o x hx)
theorem YaF (hGQ:PreservesDirSup G0Map):
  ¬ IsCountableProd (fun n=>precompOmega G0Map hGQ ((fun n=>yN n) n))
    (precompOmega G0Map hGQ (YC natInfPoset))
    (fun n=>precompOmegaNat G0Map hGQ (YL n)):=by
 intro h
 obtain ⟨u,_,_⟩:=h yI (YZ hGQ)
 exact (u.app .prinInfty ⟨trivial⟩).elim
theorem YaG (hGQ:PreservesDirSup G0Map):
  ¬ ∃ (L:FunOmega idlNatInfPoset->FunOmega natInfPoset)
    (Lmap:∀ {X Y},FunOmegaHom X Y->FunOmegaHom (L X) (L Y)),
   FunOmegaAdjunction L Lmap (precompOmega G0Map hGQ)
    (fun f=>precompOmegaNat G0Map hGQ f):=by
 intro ⟨L,Lmap,unit,counit,_,_,_,_⟩
 obtain ⟨u,_,_⟩:=YY (L yI) (fun n=>posetNatComp (Lmap (YZ hGQ n)) (counit (yN n)))
 have w:=(posetNatComp (unit yI) (precompOmegaNat G0Map hGQ u)).app .prinInfty ⟨trivial⟩
 exact w.elim
theorem YaH:∃ (hsec:GaloisSection F0Map G0Map) (hGQ:PreservesDirSup G0Map),
   GaloisAdj G0Map H0Map ∧
   (∃ (S:Nat->FunOmega natInfPoset) (Pr:FunOmega natInfPoset)
     (π:∀ n,FunOmegaHom Pr (S n)),
    IsCountableProd S Pr π ∧
    ¬ IsCountableProd (fun n=>precompOmega G0Map hGQ (S n))
      (precompOmega G0Map hGQ Pr)
      (fun n=>precompOmegaNat G0Map hGQ (π n))) ∧
   (¬ ∃ (L:FunOmega idlNatInfPoset->FunOmega natInfPoset)
      (Lmap:∀ {X Y},FunOmegaHom X Y->FunOmegaHom (L X) (L Y)),
    FunOmegaAdjunction L Lmap (precompOmega G0Map hGQ)
     (fun f=>precompOmegaNat G0Map hGQ f)):=
 ⟨YaD,Yr,YaE,⟨fun n=>yN n,YC natInfPoset,YL,YY,YaF Yr⟩,
  YaG Yr⟩
theorem YaI:(¬ PreservesDirSup H0Map) ∧
   (∃ T:FunOmega idlNatInfPoset,¬ PreservesDirColim natInfPoset (precompPosetFun H0Map T.toFun)) ∧
   (∀ (hFQ:PreservesDirSup F0Map),
    ∃ T:FunOmega idlNatInfPoset,
     ¬ Nonempty (CatNatIso ((extVBar constUnitContra).obj T)
      ((extV constUnitContra).obj (precompOmega F0Map hFQ T)))):=by
 refine ⟨?_,⟨yI,?_⟩,fun hFQ=>⟨yI,?_⟩⟩
 .intro h
  have:=(h Yd .infty Yt Yu).2 .natIdeal (by
   intro y ⟨x,⟨n,hn⟩,i⟩
   subst hn;subst i
   trivial)
  exact this
 .intro h
  obtain ⟨x,⟨n,hn⟩,b,_⟩:=(h Yd .infty Yt Yu).1 (⟨trivial⟩:PLift (idlNatInfLe .prinInfty .prinInfty))
  subst hn
  exact b.down
 .intro ⟨e⟩
  have q:=e.hom.app PUnit.unit (Quot.mk _ ⟨.infty,⟨trivial⟩,PUnit.unit⟩)
  have hq:∀ p:(Σ n:Nat,(precompOmega F0Map hFQ yI).toFun.obj (.fin n) ×
    (constUnitContra.obj (.fin n)).obj PUnit.unit),False:=fun p=>p.2.1.down
  exact Quot.lift hq (fun _ _ _=>rfl) q
theorem Ye (n:Nat):natInfPoset.le (.fin n) .infty:=trivial
theorem Yv (n:Nat):natInfLe (.fin n) .infty:=trivial
theorem YM (S:FunOmega natInfPoset) (t:S.toFun.obj .infty):
  ∃ n,∃ b:S.toFun.obj (.fin n),S.toFun.map (Ye n) b=t:=by
 obtain ⟨x,⟨n,hn⟩,b,hb⟩:=(S.preserves Yd .infty Yt Yu).1 t
 subst hn
 exact ⟨n,b,hb⟩
theorem YaJ (S:FunOmega natInfPoset) (m n:Nat) (a:S.toFun.obj (.fin m))
  (b:S.toFun.obj (.fin n))
  (h:S.toFun.map (Ye m) a =
   S.toFun.map (Ye n) b):
  ∃ k,∃ hm:m ≤ k,∃ hn:n ≤ k,
   S.toFun.map (show natInfPoset.le (.fin m) (.fin k) from hm) a =
   S.toFun.map (show natInfPoset.le (.fin n) (.fin k) from hn) b:=by
 obtain ⟨z,⟨k,hk⟩,hxz,hyz,heq⟩:=
  (S.preserves Yd .infty Yt Yu).2 (.fin m) (.fin n) ⟨m,rfl⟩ ⟨n,rfl⟩ a b h
 subst hk
 exact ⟨k,hxz,hyz,heq⟩
noncomputable def Yg (S:FunOmega natInfPoset) (t:S.toFun.obj .infty):Nat:=
 Classical.choose (YM S t)
noncomputable def Yj (S:FunOmega natInfPoset) (t:S.toFun.obj .infty):
  S.toFun.obj (.fin (Yg S t)):=
 Classical.choose (Classical.choose_spec (YM S t))
theorem Yaa (S:FunOmega natInfPoset) (t:S.toFun.obj .infty):
  S.toFun.map (Ye (Yg S t)) (Yj S t)=t:=
 Classical.choose_spec (Classical.choose_spec (YM S t))
def YaK {J:SmallCat} {X Y:CatFun J} (hom:CatNat X Y) (inv:∀ j,Y.obj j->X.obj j)
  (h1:∀ j x,inv j (hom.app j x)=x) (h2:∀ j y,hom.app j (inv j y)=y):
  CatNatIso X Y where
 hom:=hom
 inv:=⟨inv,fun {jW jE} f y=>by
  calc inv jE (Y.map f y)=inv jE (Y.map f (hom.app jW (inv jW y))):=by rw[h2]
   _=inv jE (hom.app jE (X.map f (inv jW y))):=by rw[hom.naturality]
   _=X.map f (inv jW y):=h1 _ _⟩
 hom_inv:=h1
 inv_hom:=h2
section iso
variable {J:SmallCat} (U:ContraNatInfFun J) (S:FunOmega natInfPoset) (j:J.Obj)
noncomputable def Yw :
  (Σ c:NatInf,(precompPosetFun G0Map S.toFun).obj (H0Map.toFun c) × (U.obj c).obj j) ->
   Quot (CoendNatRel U S.toFun j)
 | ⟨.fin n,t,u⟩=>Quot.mk (CoendNatRel U S.toFun j) ⟨n,t,u⟩
 | ⟨.infty,t,u⟩=>Quot.mk (CoendNatRel U S.toFun j) ⟨Yg S t,Yj S t,
   (U.map (Yv (Yg S t))).app j u⟩
theorem YaL (a b:Σ c:NatInf,(precompPosetFun G0Map S.toFun).obj (H0Map.toFun c) × (U.obj c).obj j)
  (hab:CoendFullRel U (precompPosetFun G0Map S.toFun) j a b):Yw U S j a=Yw U S j b:=by
 cases hab with
 | @step cW cE h t u=>
  cases cW with
  | fin m=>
   cases cE with
   | fin n=>
    exact Quot.sound (CoendNatRel.step (U:=U) (S:=S.toFun) (j:=j) h t u)
   | infty=>
    show Quot.mk (CoendNatRel U S.toFun j) ⟨m,t,(U.map h).app j u⟩ =
     Quot.mk (CoendNatRel U S.toFun j) ⟨Yg S (S.toFun.map (Ye m) t),Yj S (S.toFun.map (Ye m) t),
      (U.map (Yv (Yg S (S.toFun.map (Ye m) t)))).app j u⟩
    generalize ht':S.toFun.map (Ye m) t=t'
    have i:=Yaa S t'
    obtain ⟨k,hm,hn,heq⟩:=YaJ S _ _ t (Yj S t') (ht'.trans i.symm)
    have hk:natInfLe (.fin k) .infty:=trivial
    have e1:(U.map h).app j u=(U.map (show natInfLe (.fin m) (.fin k) from hm)).app j
      ((U.map hk).app j u):=U.map_comp (show natInfLe (.fin m) (.fin k) from hm) hk j u
    have e2:(U.map (Yv (Yg S t'))).app j u =
      (U.map (show natInfLe (.fin (Yg S t')) (.fin k) from hn)).app j
      ((U.map hk).app j u):=U.map_comp (show natInfLe (.fin (Yg S t')) (.fin k) from hn) hk j u
    rw[e1,e2,Quot.sound (CoendNatRel.step (U:=U) (S:=S.toFun) (j:=j) hm t ((U.map hk).app j u)),
     Quot.sound (CoendNatRel.step (U:=U) (S:=S.toFun) (j:=j) hn (Yj S t') ((U.map hk).app j u))]
    exact congrArg (fun z=>Quot.mk (CoendNatRel U S.toFun j) ⟨k,z,(U.map hk).app j u⟩) heq
  | infty=>
   cases cE with
   | fin n=>exact h.elim
   | infty=>
    have e1:(U.map h).app j u=u:=U.map_id .infty j u
    have e2:(precompPosetFun G0Map S.toFun).map (H0Map.mono (x:=.infty) (y:=.infty) h) t=t:=S.toFun.map_id .infty t
    rw[e1,e2]
noncomputable def YN:Quot (CoendFullRel U (precompPosetFun G0Map S.toFun) j) ->
  Quot (CoendNatRel U S.toFun j):=
 Quot.lift (Yw U S j) (YaL U S j)
def YO:Quot (CoendNatRel U S.toFun j) ->
  Quot (CoendFullRel U (precompPosetFun G0Map S.toFun) j):=
 Quot.lift (fun p=>Quot.mk _ ⟨.fin p.1,p.2.1,p.2.2⟩) (by
  intro a b hab
  cases hab with
  | step h s u=>
   exact Quot.sound (CoendFullRel.step (U:=U) (T:=precompPosetFun G0Map S.toFun) (j:=j)
    (show natInfLe (.fin _) (.fin _) from h) s u))
theorem YaM (x:Quot (CoendNatRel U S.toFun j)):YN U S j (YO U S j x)=x:=by
 induction x using Quot.ind with
 | _ p=>rfl
theorem YaN (y:Quot (CoendFullRel U (precompPosetFun G0Map S.toFun) j)):
  YO U S j (YN U S j y)=y:=by
 induction y using Quot.ind with
 | _ p=>
  obtain ⟨c,t,u⟩:=p
  cases c with
  | fin n=>rfl
  | infty=>
   show Quot.mk (CoendFullRel U (precompPosetFun G0Map S.toFun) j) ⟨.fin (Yg S t),Yj S t,
     (U.map (Yv (Yg S t))).app j u⟩=Quot.mk (CoendFullRel U (precompPosetFun G0Map S.toFun) j) ⟨.infty,t,u⟩
   rw[Quot.sound (CoendFullRel.step (U:=U) (T:=precompPosetFun G0Map S.toFun) (j:=j)
    (Yv (Yg S t)) (Yj S t) u)]
   exact congrArg (fun z=>Quot.mk (CoendFullRel U (precompPosetFun G0Map S.toFun) j)
    ⟨.infty,z,u⟩) (Yaa S t)
end iso
noncomputable def Yk {J:SmallCat} (U:ContraNatInfFun J) (hGQ:PreservesDirSup G0Map)
  (S:FunOmega natInfPoset):
  CatNatIso ((extV U).obj S) ((extVBar U).obj (precompOmega G0Map hGQ S)):=
 YaK ⟨fun j=>YO U S j,fun f x=>by
   induction x using Quot.ind with
   | _ p=>rfl⟩
  (fun j=>YN U S j) (fun j x=>YaM U S j x) (fun j y=>YaN U S j y)
theorem Yab {J:SmallCat} (U:ContraNatInfFun J) (hGQ:PreservesDirSup G0Map)
  {A B:FunOmega natInfPoset} (f:FunOmegaHom A B):
  catNatComp ((extV U).map f) (Yk U hGQ B).hom =
   catNatComp (Yk U hGQ A).hom ((extVBar U).map (precompOmegaNat G0Map hGQ f)):=by
 apply Yas
 intro j x
 induction x using Quot.ind with
 | _ p=>rfl
theorem YaO {J:SmallCat} (U:ContraNatInfFun J) (hGQ:PreservesDirSup G0Map):
  ∃ (e:∀ S,CatNatIso ((extV U).obj S) ((extVBar U).obj (precompOmega G0Map hGQ S))),
   ∀ {A B:FunOmega natInfPoset} (f:FunOmegaHom A B),
    catNatComp ((extV U).map f) (e B).hom =
    catNatComp (e A).hom ((extVBar U).map (precompOmegaNat G0Map hGQ f)):=
 ⟨Yk U hGQ,fun f=>Yab U hGQ f⟩
def YD (P:Poset):FunOmega P where
 toFun:=termPosetFun P
 preserves:=by
  intro S s hS _
  refine ⟨fun _=>?_,fun x y hx hy _ _ _=>?_⟩
  .obtain ⟨x,hx⟩:=hS.1
   exact ⟨x,hx,PUnit.unit,rfl⟩
  .obtain ⟨z,hz,hxz,hyz⟩:=hS.2 x y hx hy
   exact ⟨z,hz,hxz,hyz,rfl⟩
def YE (n:Nat):FunOmegaHom (yN n) (YD natInfPoset):=
 ⟨fun _ _=>PUnit.unit,fun _ _=>rfl⟩
def YP (n:Nat):FunOmega natInfPoset where
 toFun:=pbPosetFun (YE n) (YE n)
 preserves:=by
  intro S s hS hs
  refine ⟨fun a=>?_,fun x y hx hy _ _ _=>?_⟩
  .obtain ⟨x,hx,i⟩:=YW n S s hS hs a.1.1.down
   exact ⟨x,hx,⟨(⟨i⟩,⟨i⟩),rfl⟩,rfl⟩
  .obtain ⟨z,hz,hxz,hyz⟩:=hS.2 x y hx hy
   exact ⟨z,hz,hxz,hyz,rfl⟩
def Yac (n:Nat):FunOmegaHom (YP n) (yN n):=⟨fun _ u=>u.1.1,fun _ _=>rfl⟩
def Yad (n:Nat):FunOmegaHom (YP n) (yN n):=⟨fun _ u=>u.1.2,fun _ _=>rfl⟩
section
variable {J:SmallCat} (U:ContraNatInfFun J)
def YQ (n:Nat) (j:J.Obj):Quot (CoendNatRel U (YB n) j)->(U.obj (.fin n)).obj j:=
 Quot.lift (fun p=>(U.map p.2.1.down).app j p.2.2) (by
  intro a b hab
  cases hab with
  | step h s u=>
   exact (U.map_comp s.down (show natInfLe (.fin _) (.fin _) from h) j u).symm)
theorem Yae (hV:IsLeftExactOmega (extV U)) (j:J.Obj) (n:Nat)
  (uW uE:(U.obj (.fin n)).obj j):uW=uE:=by
 obtain ⟨t,ht⟩:=hV.1 (YD natInfPoset) rfl j
 have hb:=hV.2 (yN n) (yN n) (YD natInfPoset) (YE n) (YE n) (YP n) rfl
  (Yac n) (Yad n) (fun _ _=>rfl) (fun _ _=>rfl) j
 let qW:Quot (CoendNatRel U (YB n) j):=Quot.mk _ ⟨n,⟨Nat.le_refl n⟩,uW⟩
 let qE:Quot (CoendNatRel U (YB n) j):=Quot.mk _ ⟨n,⟨Nat.le_refl n⟩,uE⟩
 obtain ⟨w,hw⟩:=hb.2 ⟨(qW,qE),(ht _).trans (ht _).symm⟩
 have l:=congrArg (fun z=>z.1.1) hw
 have o:=congrArg (fun z=>z.1.2) hw
 simp only at l o
 have i:((extV U).map (Yac n)).app j w=((extV U).map (Yad n)).app j w:=by
  induction w using Quot.ind with
  | _ p=>
   obtain ⟨m,⟨⟨a,b⟩,hp⟩,u⟩:=p
   cases a
   cases b
   rfl
 have hq:qW=qE:=l.symm.trans (i.trans o)
 have k:=congrArg (YQ U n j) hq
 have e1:YQ U n j qW=uW:=U.map_id (.fin n) j uW
 have e2:YQ U n j qE=uE:=U.map_id (.fin n) j uE
 rw[<- e1,<- e2]
 exact k
theorem Yx (hU:PreservesCofilteredLim U) (hV:IsLeftExactOmega (extV U)) (j:J.Obj)
  (c:NatInf) (uW uE:(U.obj c).obj j):uW=uE:=by
 cases c with
 | fin n=>exact Yae U hV j n uW uE
 | infty=>
  apply (hU j).1
  apply Subtype.ext
  funext n
  exact Yae U hV j n _ _
theorem Yaf (hU:PreservesCofilteredLim U) (hV:IsLeftExactOmega (extV U)):
  IsPointwiseFlat U:=by
 intro j
 refine ⟨?_,?_⟩
 .obtain ⟨t,_⟩:=hV.1 (YD natInfPoset) rfl j
  obtain ⟨⟨m,_,u⟩,_⟩:=Quot.exists_rep t
  exact ⟨.fin m,⟨u⟩⟩
 .intro cW cE uW uE
  rcases YK cW cE with h | h
  .exact ⟨cE,h,natInfPoset.le_refl cE,uE,Yx U hU hV j _ _ _,U.map_id cE j uE⟩
  .exact ⟨cW,natInfPoset.le_refl cW,h,uW,U.map_id cW j uW,Yx U hU hV j _ _ _⟩
end
section
variable {J:SmallCat} (U:ContraNatInfFun J) (hflat:IsPointwiseFlat U) (j:J.Obj)
include hflat in
theorem Yag (c:NatInf) (a b:(U.obj c).obj j):a=b:=by
 obtain ⟨cR,hW,hE,uR,ha,hb⟩:=(hflat j).2 c c a b
 exact ha.symm.trans hb
theorem Yah (cW cE:NatInf) (wW:(U.obj cW).obj j) (wE:(U.obj cE).obj j):
  ∃ c,∃ _:natInfPoset.le cW c,∃ _:natInfPoset.le cE c,Nonempty ((U.obj c).obj j):=by
 rcases YK cW cE with h | h
 .exact ⟨cE,h,natInfPoset.le_refl cE,⟨wE⟩⟩
 .exact ⟨cW,natInfPoset.le_refl cW,h,⟨wW⟩⟩
abbrev YF (T:PosetFun idlNatInfPoset):=
 Σ c:NatInf,T.obj (H0Map.toFun c) × (U.obj c).obj j
def Yi (T:PosetFun idlNatInfPoset) (a b:YF U j T):Prop:=
 ∃ c,∃ hW:natInfPoset.le a.1 c,∃ hE:natInfPoset.le b.1 c,Nonempty ((U.obj c).obj j) ∧
  T.map (H0Map.mono hW) a.2.1=T.map (H0Map.mono hE) b.2.1
theorem YaP (T:PosetFun idlNatInfPoset) (a:YF U j T) {cW cE:NatInf}
  (h:natInfLe cW cE) (t:T.obj (H0Map.toFun cW)) (u:(U.obj cE).obj j):
  Yi U j T a ⟨cW,t,(U.map h).app j u⟩=Yi U j T a ⟨cE,T.map (H0Map.mono (x:=cW) (y:=cE) h) t,u⟩:=by
 apply propext
 constructor
 .intro ⟨c,ha,hx,⟨w⟩,heq⟩
  rcases YK c cE with hc | hc
  .refine ⟨cE,natInfPoset.le_trans ha hc,natInfPoset.le_refl cE,⟨u⟩,?_⟩
   show T.map _ a.2.1=T.map _ (T.map _ t)
   rw[mm T _ _ (H0Map.mono (x:=cW) (y:=cE) h),
    <- mm T (H0Map.mono ha) (H0Map.mono hc),heq,mm T]
  .refine ⟨c,ha,hc,⟨w⟩,?_⟩
   show T.map _ a.2.1=T.map _ (T.map _ t)
   rw[heq,mm T]
 .intro ⟨c,ha,hy,⟨w⟩,heq⟩
  refine ⟨c,ha,natInfPoset.le_trans h hy,⟨w⟩,?_⟩
  show T.map _ a.2.1=T.map _ t
  rw[heq]
  exact mm T _ _ _ t
include hflat in
theorem Yl (T:PosetFun idlNatInfPoset) (a b:YF U j T):
  Quot.mk (CoendFullRel U T j) a=Quot.mk (CoendFullRel U T j) b↔Yi U j T a b:=by
 constructor
 .intro h
  have hl:∀ x y:YF U j T,CoendFullRel U T j x y->Yi U j T a x=Yi U j T a y:=by
   intro x y i
   cases i with
   | step h t u=>exact YaP U j T a h t u
  have:=congrArg (Quot.lift (Yi U j T a) hl) h
  simp only at this
  rw[<- this]
  exact ⟨a.1,natInfPoset.le_refl _,natInfPoset.le_refl _,⟨a.2.2⟩,rfl⟩
 .intro ⟨c,ha,hb,⟨w⟩,heq⟩
  obtain ⟨cW,tW,uW⟩:=a
  obtain ⟨cE,tE,uE⟩:=b
  have e1:uW=(U.map ha).app j w:=Yag U hflat j _ _ _
  have e2:uE=(U.map hb).app j w:=Yag U hflat j _ _ _
  rw[e1,e2,Quot.sound (CoendFullRel.step (U:=U) (T:=T) (j:=j) ha tW w),
   Quot.sound (CoendFullRel.step (U:=U) (T:=T) (j:=j) hb tE w)]
  exact congrArg (fun z=>Quot.mk (CoendFullRel U T j) ⟨c,z,w⟩) heq
end
theorem Yai {J:SmallCat} (U:ContraNatInfFun J) (hflat:IsPointwiseFlat U):
  IsLeftExactOmega (extVBar U):=by
 refine ⟨?_,?_⟩
 .intro T hT j
  cases T with
  | mk fT hpres=>
   dsimp only at hT
   subst hT
   obtain ⟨c,⟨u⟩⟩:=(hflat j).1
   refine ⟨Quot.mk _ ⟨c,PUnit.unit,u⟩,fun x=>?_⟩
   induction x using Quot.ind with
   | _ p=>
    obtain ⟨c',t',u'⟩:=p
    apply (Yl U hflat j _ _ _).2
    obtain ⟨d,h1,h2,l⟩:=Yah U j c' c u' u
    exact ⟨d,h1,h2,l,rfl⟩
 .intro A B E α β Pb hPb pW pE hpW hpE j
  cases Pb with
  | mk fPb hpres=>
   dsimp only at hPb
   subst hPb
   have K:∀ x u,pW.app x u=u.1.1:=hpW
   have M:∀ x u,pE.app x u=u.1.2:=hpE
   refine ⟨?_,?_⟩
   .intro x y i
    have h1:=congrArg (fun z=>z.1.1) i
    have h2:=congrArg (fun z=>z.1.2) i
    simp only at h1 h2
    induction x using Quot.ind with
    | _ p=>
     induction y using Quot.ind with
     | _ q=>
      obtain ⟨c,π,w⟩:=p
      obtain ⟨c',π',w'⟩:=q
      have k1:=(Yl U hflat j A.toFun _ _).1 h1
      have k2:=(Yl U hflat j B.toFun _ _).1 h2
      obtain ⟨d,g1,I,⟨wd⟩,o⟩:=k1
      obtain ⟨d',g2,N,⟨wd'⟩,r⟩:=k2
      simp only[K,M] at o r
      obtain ⟨e,f1,f2,l⟩:=Yah U j d d' wd wd'
      apply (Yl U hflat j _ _ _).2
      refine ⟨e,natInfPoset.le_trans g1 f1,natInfPoset.le_trans I f1,l,?_⟩
      apply Subtype.ext
      apply Prod.ext
      .exact (mm A.toFun (H0Map.mono g1) (H0Map.mono f1) _ π.1.1).symm.trans
        ((congrArg (A.toFun.map (H0Map.mono f1)) o).trans
         (mm A.toFun (H0Map.mono I) (H0Map.mono f1) _ π'.1.1))
      .exact (mm B.toFun (H0Map.mono g2) (H0Map.mono f2) _ π.1.2).symm.trans
        ((congrArg (B.toFun.map (H0Map.mono f2)) r).trans
         (mm B.toFun (H0Map.mono N) (H0Map.mono f2) _ π'.1.2))
   .intro ⟨⟨x,y⟩,i⟩
    obtain ⟨⟨cW,a,uW⟩,rfl⟩:=Quot.exists_rep x
    obtain ⟨⟨cE,b,uE⟩,rfl⟩:=Quot.exists_rep y
    have k:=(Yl U hflat j E.toFun _ _).1 i
    obtain ⟨d,h1,h2,⟨w⟩,heq⟩:=k
    have O:α.app (H0Map.toFun d) (A.toFun.map (H0Map.mono h1) a) =
      β.app (H0Map.toFun d) (B.toFun.map (H0Map.mono h2) b):=by
     rw[α.naturality,β.naturality]
     exact heq
    refine ⟨Quot.mk _ ⟨d,⟨(A.toFun.map (H0Map.mono h1) a,B.toFun.map (H0Map.mono h2) b),O⟩,w⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    .show Quot.mk (CoendFullRel U A.toFun j) ⟨d,pW.app _ _,w⟩=Quot.mk _ ⟨cW,a,uW⟩
     rw[K]
     apply (Yl U hflat j A.toFun _ _).2
     exact ⟨d,natInfPoset.le_refl d,h1,⟨w⟩,Ys A.toFun _ _⟩
    .show Quot.mk (CoendFullRel U B.toFun j) ⟨d,pE.app _ _,w⟩=Quot.mk _ ⟨cE,b,uE⟩
     rw[M]
     apply (Yl U hflat j B.toFun _ _).2
     exact ⟨d,natInfPoset.le_refl d,h2,⟨w⟩,Ys B.toFun _ _⟩
end OMA.S_mo_512813.D175
open OMA.S_mo_512813 OMA.S_mo_512813.D175 in
theorem OMA.solution : type_of% @OMA.S_mo_512813.main:=by
 refine ⟨?_,?_,YaH,YaI,?_⟩
 .intro C D FQ GQ hsec hGQ
  refine ⟨Yav FQ GQ hsec,fun hFQ=>⟨?_,?_,?_⟩⟩
  .exact fun S=>Yaw FQ GQ hsec hGQ hFQ S
  .exact Yay FQ GQ hsec hGQ hFQ
  .intro J V Vbar ⟨e,he⟩ hlex
   exact YV GQ hGQ J V Vbar e he hlex
 .exact fun B A L R Q a1 a2=>Yar B A L R Q a1 a2
 .intro J U hU
  have back:IsLeftExactOmega (extVBar U)->IsLeftExactOmega (extV U):=fun h=>
   YV G0Map Yr J (extV U) (extVBar U)
    (Yk U Yr)
    (fun f=>Yab U Yr f) h
  refine ⟨fun hGQ=>YaO U hGQ,⟨fun h=>?_,back⟩,⟨fun h=>?_,?_⟩⟩
  .exact Yai U (Yaf U hU h)
  .exact Yaf U hU (back h)
  .exact Yai U
