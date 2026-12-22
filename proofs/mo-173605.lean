import OMAStatements.S_mo_173605

namespace OMA.S_mo_173605
namespace D191
abbrev FF:=FinGrpdFunctor
abbrev FG:=FinGrpdObj
abbrev FC:=@FinGrpdFunctor.comp
abbrev Ob (G:FinGrpdObj):Type:=Fin G.objCard
abbrev Hm (G:FinGrpdObj) (a b:Fin G.objCard):Type:=Fin (G.homCard a b)
theorem fE {n:Nat} {a b:Fin n} (h:a.1=b.1):a=b:=Fin.ext h
theorem cA {s:Sort _} {β:Sort _} {a b:s} (f:s->β) (h:a=b):f a=f b:=congrArg f h
abbrev GE:=@IsGrpdEquiv
abbrev IF:=@IsIsofibration
theorem z1:0<1:=Nat.zero_lt_one
noncomputable section
variable {C:Cat.{u}}
theorem YU {A B D:C.Obj} {i:C.Hom A B} {g:C.Hom A D} (P:PushoutSquare C i g)
   {Z:C.Obj} (k k':C.Hom P.obj Z) (h1:C.comp P.inl k=C.comp P.inl k')
   (h2:C.comp P.inr k=C.comp P.inr k'):k=k':=by
 have hc:C.comp i (C.comp P.inl k')=C.comp g (C.comp P.inr k'):=by
   rw [<- C.assoc,<- C.assoc,P.comm]
 exact (P.desc_uniq _ _ hc k h1 h2).trans (P.desc_uniq _ _ hc k' rfl rfl).symm
theorem YV {X Y:C.Obj} (P:BinaryProd C X Y) {W:C.Obj} (k k':C.Hom W P.obj)
   (h1:C.comp k P.fst=C.comp k' P.fst) (h2:C.comp k P.snd=C.comp k' P.snd):k=k' :=
 (P.lift_uniq _ _ k h1 h2).trans (P.lift_uniq _ _ k' rfl rfl).symm
theorem Yaq (cfo:BrownCFO C) (X Y:C.Obj) :
   cfo.F _ _ (cfo.binProd X Y).fst:=by
 let T:=cfo.isTerm;let Q:=cfo.binProd X Y;let P:=cfo.pullback_of_fib (T.toTerm X) (T.toTerm Y) (cfo.all_fibrant Y);have hq:C.comp Q.fst (T.toTerm X)=C.comp Q.snd (T.toTerm Y) :=
   (T.uniq _ _).trans (T.uniq _ _).symm
 let I:=P.lift Q.fst Q.snd hq;let R:=Q.lift P.fst P.snd;have h1:C.comp I R=C.id _:=YV Q _ _
   (by rw [C.assoc,Q.lift_fst,P.lift_fst,C.id_comp])
   (by rw [C.assoc,Q.lift_snd,P.lift_snd,C.id_comp])
 have h2:C.comp R I=C.id _:=(P.lift_uniq _ _ (by rw [P.comm]) _ (by rw [C.assoc,P.lift_fst,Q.lift_fst])
   (by rw [C.assoc,P.lift_snd,Q.lift_snd])).trans (P.lift_uniq _ _ _ _ (C.id_comp _) (C.id_comp _)).symm
 have:C.comp I P.fst=Q.fst:=P.lift_fst _ _ _;rw [<- this];exact cfo.F_comp _ _ (cfo.F_iso _ ⟨⟨R,h1,h2⟩⟩) (cfo.F_pullback _ _ _)
theorem YW (cfo:BrownCFO C) (Z:C.Obj):IsAcyclicFib cfo (cfo.pathObj Z).d0:=by
 let PZ:=cfo.pathObj Z;refine ⟨?_,?_⟩
 . rw [<- (cfo.binProd Z Z).lift_fst PZ.d0 PZ.d1];exact cfo.F_comp _ _ PZ.pair_f (Yaq cfo Z Z)
 . refine cfo.W_two_of_three_right PZ.refl PZ.d0 PZ.refl_w ?_;rw [PZ.d0_refl];exact cfo.W_iso _ ⟨⟨C.id Z,C.id_comp _,C.id_comp _⟩⟩
def cH (G:FG) {a b a' b':Ob G} (ha:a=a') (hb:b=b')
   (m:Hm G a b):Hm G a' b':=ha▸hb▸m
section
variable {G H:FG} {a b c a' b' c':Ob G}
theorem Yc (ha:a=a') (hb:b=b') (m:Hm G a b):(cH G ha hb m).1=m.1:=by
 subst ha hb; rfl
theorem YG (ha:a=a'):cH G ha ha (G.id a)=G.id a':=by subst ha; rfl
theorem YH (ha:a=a') (hb:b=b') (hc:c=c') (m:Hm G a b)
   (n:Hm G b c):cH G ha hc (G.comp m n)=G.comp (cH G ha hb m) (cH G hb hc n):=by
 subst ha hb hc; rfl
theorem Yp (F:FF G H) (ha:a=a') (hb:b=b') (m:Hm G a b) :
   (F.2 (cH G ha hb m)).1=(F.2 m).1:=by subst ha hb; rfl
theorem Yt {y y':Ob G} (h:y=y') (m:Hm G a y) :
   (Eq.ndrec (motive:=fun b=>(Hm G a b)) m h).1=m.1:=by subst h; rfl
theorem Yk (F F':FF G H) (ho:∀ x,F.1 x=F'.1 x)
   (hh:∀ {x y:Ob G} (m:Hm G x y),(F.2 m).1=(F'.2 m).1) :
   F=F':=by
 obtain ⟨o1,h1,_,_⟩:=F;obtain ⟨o2,h2,_,_⟩:=F';have e:o1=o2:=funext ho;subst e;have:@h1=@h2:=by funext x y m; exact fE (hh m)
 subst this; rfl
theorem vE {F F':FF G H} (h:F=F') {x y:Ob G} (m:Hm G x y) :
   (F.2 m).1=(F'.2 m).1:=by subst h; rfl
theorem oE {F F':FF G H} (h:F=F') (x:Ob G):F.1 x=F'.1 x:=by
 subst h; rfl
theorem ia (m:Hm G a b) (n:Hm G b c):G.comp (G.inv m) (G.comp m n)=n:=by
 rw [<- G.assoc,G.inv_comp,G.id_comp]
theorem ai (m:Hm G b a) (n:Hm G b c):G.comp m (G.comp (G.inv m) n)=n:=by
 rw [<- G.assoc,G.comp_inv,G.id_comp]
theorem fi (F:FF G H) (m:Hm G a b) :
   F.2 (G.inv m)=H.inv (F.2 m):=by
 have h:H.comp (F.2 (G.inv m)) (F.2 m)=F.2 (G.id b):=by rw [<- F.map_comp,G.inv_comp]
 rw [F.map_id] at h;rw [<- H.comp_id (F.2 (G.inv m)),<- H.comp_inv (F.2 m),<- H.assoc,h,H.id_comp]
theorem Yar {d:Ob G} (p:Hm G a b) (h:Hm G b c) (q:Hm G d c) :
   G.comp (G.inv p) (G.comp (G.comp p (G.comp h (G.inv q))) q)=h:=by
 rw [G.assoc p,ia,G.assoc,G.inv_comp,G.comp_id]
theorem cl {m:Hm G a b} {n n':Hm G b c} (h:G.comp m n=G.comp m n'):n=n':=by
 rw [<- ia m n,h,ia]
theorem cr {m:Hm G b c} {n n':Hm G a b} (h:G.comp n m=G.comp n' m):n=n':=by
 rw [<- G.comp_id n,<- G.comp_inv m,<- G.assoc,h,G.assoc,G.comp_inv,G.comp_id]
end
theorem Yas {X Y:FG} (f:FF X Y) (h:IsIso FinGrpdCat f):GE f:=by
 obtain ⟨⟨g,h1,h2⟩⟩:=h;refine ⟨fun a b e=>fE ?_,fun {x y} m=>?_,fun y=>⟨g.1 y,⟨cH Y (oE h2 y).symm rfl (Y.id y)⟩⟩⟩
 . have:=(vE h1 a).symm.trans ((cA (fun t=>(g.2 t).1) e).trans (vE h1 b))
   exact this
 . refine ⟨cH X (oE h1 x) (oE h1 y) (g.2 m),fE ?_⟩;exact (Yp f _ _ _).trans (vE h2 m)
theorem Yat {X Y Z:FG} {f:FF X Y} {g:FF Y Z}
   (hf:GE f) (hg:GE g):GE (FC f g):=by
 refine ⟨fun a b e=>hf.1 _ _ (hg.1 _ _ e),fun m=>?_,fun z=>?_⟩
 . obtain ⟨b,hb⟩:=hg.2.1 m; obtain ⟨a,ha⟩:=hf.2.1 b;exact ⟨a,by show g.2 (f.2 a)=m; rw [ha,hb]⟩
 . obtain ⟨y,⟨n⟩⟩:=hg.2.2 z; obtain ⟨x,⟨m⟩⟩:=hf.2.2 y;exact ⟨x,⟨Z.comp (g.2 m) n⟩⟩
theorem Yau {X Y Z:FG} {f:FF X Y} {g:FF Y Z}
   (hg:GE g) (hfg:GE (FC f g)):GE f:=by
 refine ⟨fun a b e=>hfg.1 _ _ (cA g.2 e),fun m=>?_,fun y=>?_⟩
 . obtain ⟨a,ha⟩:=hfg.2.1 (g.2 m);exact ⟨a,hg.1 _ _ ha⟩
 . obtain ⟨x,⟨n⟩⟩:=hfg.2.2 (g.1 y);obtain ⟨b,_⟩:=hg.2.1 n;exact ⟨x,⟨b⟩⟩
theorem Yav {X Y Z:FG} {f:FF X Y} {g:FF Y Z}
   (hf:GE f) (hfg:GE (FC f g)):GE g:=by
 refine ⟨fun {y y'} a b e=>?_,fun {y y'} h=>?_,fun z=>?_⟩
 . obtain ⟨x,⟨I⟩⟩:=hf.2.2 y; obtain ⟨x',⟨R⟩⟩:=hf.2.2 y';obtain ⟨c,hc⟩:=hf.2.1 (Y.comp I (Y.comp a (Y.inv R)));obtain ⟨d,hd⟩:=hf.2.1 (Y.comp I (Y.comp b (Y.inv R)));have:c=d:=hfg.1 _ _ (by
     show g.2 (f.2 c)=g.2 (f.2 d);rw [hc,hd,g.map_comp,g.map_comp,e,<- g.map_comp,<- g.map_comp])
   subst this;exact cr (cl (hc.symm.trans hd))
 . obtain ⟨x,⟨I⟩⟩:=hf.2.2 y; obtain ⟨x',⟨R⟩⟩:=hf.2.2 y';obtain ⟨c,hc⟩:=hfg.2.1 (Z.comp (g.2 I) (Z.comp h (Z.inv (g.2 R))));refine ⟨Y.comp (Y.inv I) (Y.comp (f.2 c) R),?_⟩;change g.2 (f.2 c)=_ at hc;rw [g.map_comp,g.map_comp,hc,fi]; exact Yar _ _ _
 . obtain ⟨x,⟨n⟩⟩:=hfg.2.2 z;exact ⟨f.1 x,⟨n⟩⟩
theorem Yaw {X Y:FG} (f:FF X Y) (h:IsIso FinGrpdCat f):IF f:=by
 obtain ⟨⟨g,h1,h2⟩⟩:=h;intro x y m;refine ⟨g.1 y,oE h2 y,cH X (oE h1 x) rfl (g.2 m),fE ?_⟩;exact (Yt _ _).trans ((Yp f _ _ _).trans (vE h2 m))
theorem Yax {X Y Z:FG} {f:FF X Y} {g:FF Y Z}
   (hf:IF f) (hg:IF g):IF (FC f g):=by
 intro x z m;obtain ⟨y',hy,b,hb⟩:=hg (f.1 x) z m;obtain ⟨x',hx,a,ha⟩:=hf x y' b;refine ⟨x',(cA g.1 hx).trans hy,a,fE ((Yt _ _).trans ?_)⟩;rw [<- hb,Yt,<- ha];subst hx; rfl
theorem Yay (k:Nat):∀ g:Nat->Nat,(∀ n≤k,g n<k)->∃ n m,n<m/\m<=k/\g n=g m:=by
 induction k with
 | zero=>intro g h; have:=h 0 (Nat.le_refl 0); omega
 | succ k ih =>
   intro g h;have:=h (k+1) (Nat.le_refl _);by_cases hc:∃ n≤k,g n=g (k+1)
   . obtain ⟨n,hn,e⟩:=hc; exact ⟨n,k+1,by omega,by omega,e⟩
   . obtain ⟨n,m,h1,h2,e⟩:=ih (fun n=>if g n=k then g (k+1) else g n) fun n hn=>by
       have:=h n (by omega); have:g n≠g (k+1):=fun e=>hc ⟨n,hn,e⟩
       split <;> omega
     have:g n≠g (k+1):=fun e=>hc ⟨n,by omega,e⟩
     have:g m≠g (k+1):=fun e=>hc ⟨m,h2,e⟩
     refine ⟨n,m,h1,by omega,?_⟩
     split at e <;> split at e <;> omega
def YE (Z:FG) (o:Ob Z):FF ptGrpd Z where
 onObj _:=o
 onHom _:=Z.id o
 map_id _:=rfl
 map_comp _ _:=(Z.id_comp _).symm
theorem YI {Z:FG} (u v:FF ptGrpd Z)
   (h:u.1 ⟨0,z1⟩=v.1 ⟨0,z1⟩):u=v:=by
 obtain ⟨o1,h1,m1,c1⟩:=u;obtain ⟨o2,h2,m2,c2⟩:=v;have e:o1=o2:=funext fun x=>match x with | ⟨0,_⟩=>h
 subst e;have:@h1=@h2:=by
   funext x y f
   match x,y,f with
   | ⟨0,_⟩,⟨0,_⟩,⟨0,_⟩=>exact (m1 _).trans (m2 _).symm
 subst this; rfl
theorem f1:∀ (a b:Fin 1),a=b
 | ⟨0,_⟩,⟨0,_⟩=>rfl
theorem YJ {X:FG} (F:FF X bz2Grpd) {x y z:Ob X}
   (a:Hm X x y) (b:Hm X y z) :
   (F.2 (X.comp a b)).1=((F.2 a).1+(F.2 b).1)%2:=by
 rw [F.map_comp]; rfl
theorem YK {X:FG} (F:FF X bz2Grpd) (x:Ob X) :
   (F.2 (X.id x)).1=0:=by
 rw [F.map_id]; rfl
theorem YX {X:FG} (F:FF X bz2Grpd) {x y:Ob X}
   (a:Hm X x y):(F.2 (X.inv a)).1=(F.2 a).1:=by
 have h:=YJ F (X.inv a) a;rw [X.inv_comp,YK] at h;have h1:=(F.2 (X.inv a)).2;have h2:=(F.2 a).2;change _<2 at h1 h2;omega
theorem YY {X:FG} (F:FF X bz2Grpd) {a b c:Ob X}
   (s:Hm X a b) (β:Hm X a c) (f:Hm X b c) {p q r:Nat}
   (ha:(F.2 s).1=p) (hb:(F.2 β).1=q) (hf:(F.2 f).1=r) :
   (F.2 (X.comp (X.comp (X.inv s) β) (X.inv f))).1=(p+q+r)%2:=by
 rw [YJ,YJ,YX,YX,ha,hb,hf]; omega
theorem YZ {X:FG} (F:FF X bz2Grpd) {a y y':Ob X}
   (h:y=y') (m:Hm X a y) :
   (F.2 (Eq.ndrec (motive:=fun b=>(Hm X a b)) m h)).1=(F.2 m).1:=by
 subst h; rfl
theorem Yy {i j:Ob twoPtGrpd} (m:Hm twoPtGrpd i j):i=j:=by
 by_cases h:i=j
 . exact h
 . have hf:m.1<(if i=j then 1 else 0):=m.2;simp [h] at hf
def Yaz (G:FG) (a b:Ob G):FF twoPtGrpd G where
 onObj i:=if i.1=0 then a else b
 onHom {i j} m:=Eq.ndrec (motive:=fun c=>Fin (G.homCard (if i.1=0 then a else b)
   (if c.1=0 then a else b))) (G.id _) (Yy m)
 map_id _:=rfl
 map_comp {i j k} f g:=by
   cases Yy f; cases Yy g; exact (G.id_comp _).symm
section
variable {A:Cat.{u}} {WA:∀ (X Y:A.Obj),A.Hom X Y->Prop}
def mk {X Y:A.Obj} (p:LocZigZag A WA X Y):LocHom A WA X Y:=Quot.mk _ p
def Yj (X:A.Obj):LocHom A WA X X:=Quot.mk _ (.nil X)
def bH {X Y:A.Obj} (w:A.Hom Y X) (hw:WA Y X w):LocHom A WA X Y:=Quot.mk _ (.bwd w hw (.nil Y))
theorem YaA {X Y Z T:A.Obj} (p:LocZigZag A WA X Y) (q:LocZigZag A WA Y Z)
   (r:LocZigZag A WA Z T):(p.append q).append r=p.append (q.append r):=by
 induction p with
 | nil=>rfl
 | fwd f p ih=>exact cA (LocZigZag.fwd f) (ih q)
 | bwd w hw p ih=>exact cA (LocZigZag.bwd w hw) (ih q)
theorem YaB {X Y:A.Obj} (p:LocZigZag A WA X Y):p.append (.nil Y)=p:=by
 induction p with
 | nil=>rfl
 | fwd f p ih=>exact cA (LocZigZag.fwd f) ih
 | bwd w hw p ih=>exact cA (LocZigZag.bwd w hw) ih
theorem Yq {X Y Z T:A.Obj} (a:LocHom A WA X Y) (b:LocHom A WA Y Z)
   (c:LocHom A WA Z T):(a.comp b).comp c=a.comp (b.comp c):=by
 induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
 exact cA (Quot.mk _) (YaA _ _ _)
theorem Yd {X Y:A.Obj} (a:LocHom A WA X Y):(Yj X).comp a=a:=by
 induction a using Quot.ind; rfl
theorem Yaa {X Y:A.Obj} (a:LocHom A WA X Y):a.comp (Yj Y)=a:=by
 induction a using Quot.ind; exact cA (Quot.mk _) (YaB _)
theorem Yu {X Y Z:A.Obj} (f:A.Hom X Y) (g:A.Hom Y Z) :
   (LocHom.ofHom (W:=WA) f).comp (LocHom.ofHom g)=LocHom.ofHom (A.comp f g) :=
 Quot.sound (LocRel.comp_eq f g)
theorem Yab (X:A.Obj):LocHom.ofHom (W:=WA) (A.id X)=Yj X:=Quot.sound LocRel.id_eq
theorem wb {X Y:A.Obj} (w:A.Hom X Y) (hw:WA X Y w) :
   (LocHom.ofHom w).comp (bH w hw)=Yj X:=Quot.sound (LocRel.inv_right w hw)
theorem bw {X Y:A.Obj} (w:A.Hom X Y) (hw:WA X Y w) :
   (bH w hw).comp (LocHom.ofHom w)=Yj Y:=Quot.sound (LocRel.inv_left w hw)
variable {B:Cat.{u}} {WB:∀ (X Y:B.Obj),B.Hom X Y->Prop}
theorem Yac (F0 G0:A.Obj->B.Obj)
   (Fm:∀ {X Y:A.Obj},LocHom A WA X Y->LocHom B WB (F0 X) (F0 Y))
   (Gm:∀ {X Y:A.Obj},LocHom A WA X Y->LocHom B WB (G0 X) (G0 Y))
   (hFc:∀ {X Y Z:A.Obj} (p:LocHom A WA X Y) (q:LocHom A WA Y Z),
     Fm (p.comp q)=(Fm p).comp (Fm q))
   (hGc:∀ {X Y Z:A.Obj} (p:LocHom A WA X Y) (q:LocHom A WA Y Z),
     Gm (p.comp q)=(Gm p).comp (Gm q))
   (hFi:∀ X,Fm (Yj X)=Yj (F0 X)) (hGi:∀ X,Gm (Yj X)=Yj (G0 X))
   (U:∀ X,LocHom B WB (F0 X) (G0 X))
   (hb:∀ {X Y:A.Obj} (f:A.Hom X Y),
     (Fm (LocHom.ofHom f)).comp (U Y)=(U X).comp (Gm (LocHom.ofHom f)))
   {X Y:A.Obj} (p:LocHom A WA X Y):(Fm p).comp (U Y)=(U X).comp (Gm p):=by
 induction p using Quot.ind with
 | mk p =>
 induction p with
 | nil X =>
   change (Fm (Yj X)).comp _=(U X).comp (Gm (Yj X));rw [hFi,hGi,Yd,Yaa]
 | @fwd X Y Z f r ih =>
   change (Fm (mk r)).comp _=(U _).comp (Gm (mk r)) at ih;change (Fm ((LocHom.ofHom f).comp (mk r))).comp _=(U X).comp (Gm ((LocHom.ofHom f).comp (mk r)));rw [hFc,hGc,Yq,ih,<- Yq,hb,Yq]
 | @bwd X Y Z w hw r ih =>
   change (Fm (mk r)).comp _=(U _).comp (Gm (mk r)) at ih;change (Fm ((bH w hw).comp (mk r))).comp _=(U X).comp (Gm ((bH w hw).comp (mk r)));rw [hFc,hGc,Yq,ih,<- Yq,<- Yq];congr 1;have h1:=hb w;have e1:(Fm (bH w hw)).comp (Fm (LocHom.ofHom w))=Yj _:=by rw [<- hFc,bw,hFi]
   have e2:(Gm (LocHom.ofHom w)).comp (Gm (bH w hw))=Yj _:=by rw [<- hGc,wb,hGi]
   calc (Fm (bH w hw)).comp (U Y)
      =(Fm (bH w hw)).comp ((U Y).comp ((Gm (LocHom.ofHom w)).comp (Gm (bH w hw)))):=by
         rw [e2,Yaa]
     _=(((Fm (bH w hw)).comp (Fm (LocHom.ofHom w))).comp (U X)).comp (Gm (bH w hw)):=by
         rw [<- Yq (U Y),<- h1]; simp only [Yq]
     _=(U X).comp (Gm (bH w hw)):=by rw [e1,Yd]
variable (V:Functor A B)
   (hV:∀ {X Y:A.Obj} (f:A.Hom X Y),WA X Y f->WB (V.obj X) (V.obj Y) (V.map f))
def zz :
   ∀ {X Y:A.Obj},LocZigZag A WA X Y->LocZigZag B WB (V.obj X) (V.obj Y)
 | _,_,.nil X=>.nil (V.obj X)
 | _,_,.fwd f r=>.fwd (V.map f) (zz r)
 | _,_,.bwd w hw r=>.bwd (V.map w) (hV w hw) (zz r)
theorem YL
   {X Y Z:A.Obj} (p:LocZigZag A WA X Y) (q:LocZigZag A WA Y Z) :
   zz V hV (p.append q)=(zz V hV p).append (zz V hV q):=by
 induction p with
 | nil=>rfl
 | fwd f p ih=>exact cA (LocZigZag.fwd _) (ih q)
 | bwd w hw p ih=>exact cA (LocZigZag.bwd _ _) (ih q)
theorem YaC
   {X Y:A.Obj} {p q:LocZigZag A WA X Y} (h:LocRel A WA p q) :
   LocRel B WB (zz V hV p) (zz V hV q):=by
 induction h with
 | refl p=>exact .refl _
 | symm _ ih=>exact .symm ih
 | trans _ _ i1 i2=>exact .trans i1 i2
 | @id_eq X =>
   simp only [zz,V.map_id]; exact .id_eq
 | comp_eq f g =>
   simp only [zz,V.map_comp]; exact .comp_eq _ _
 | inv_right w hw=>exact .inv_right _ _
 | inv_left w hw=>exact .inv_left _ _
 | congr_append _ _ i1 i2 =>
   rw [YL,YL]; exact .congr_append i1 i2
def Yg
   {X Y:A.Obj}:LocHom A WA X Y->LocHom B WB (V.obj X) (V.obj Y) :=
 Quot.lift (fun p=>Quot.mk _ (zz V hV p)) (fun _ _ h=>Quot.sound (YaC V hV h))
theorem Yv
   {X Y Z:A.Obj} (p:LocHom A WA X Y) (q:LocHom A WA Y Z) :
   Yg V hV (p.comp q)=(Yg V hV p).comp (Yg V hV q):=by
 induction p using Quot.ind; induction q using Quot.ind
 exact cA (Quot.mk _) (YL V hV _ _)
end
theorem c2 {s β γ:Sort _} (f:s->β->γ) {a a':s} {b b':β} (h1:a=a') (h2:b=b') :
   f a b=f a' b':=by subst h1 h2; rfl
section
variable {n m:Nat}
theorem YaD (a:Fin n) (b:Fin m):a.1*m+b.1<n*m:=by
 have h:=Nat.mul_le_mul_right m (a.2:a.1+1<=n);rw [Nat.succ_mul] at h; have:=b.2; omega
def pe (a:Fin n) (b:Fin m):Fin (n*m):=⟨a.1*m+b.1,YaD a b⟩
theorem Yad (c:Fin (n*m)):0<m:=by
 cases m with
 | zero=>have:=c.2; simp at this
 | succ k=>exact Nat.succ_pos k
def q1 (c:Fin (n*m)):Fin n:=⟨c.1 / m,(Nat.div_lt_iff_lt_mul (Yad c)).2 c.2⟩
def q2 (c:Fin (n*m)):Fin m:=⟨c.1%m,Nat.mod_lt _ (Yad c)⟩
theorem Ya (a:Fin n) (b:Fin m):q1 (pe a b)=a:=by
 have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le _) b.2;apply fE; show (a.1*m+b.1) / m=a.1;rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt b.2,Nat.zero_add]
theorem Yb (a:Fin n) (b:Fin m):q2 (pe a b)=b:=by
 apply fE; show (a.1*m+b.1)%m=b.1;rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b.2]
theorem Yr (c:Fin (n*m)):pe (q1 c) (q2 c)=c:=by
 apply fE; show c.1 / m*m+c.1%m=c.1;rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
end
abbrev Ye (G H:FG):FG where
 objCard:=G.objCard*H.objCard
 homCard c d:=G.homCard (q1 c) (q1 d)*H.homCard (q2 c) (q2 d)
 id c:=pe (G.id _) (H.id _)
 comp a b:=pe (G.comp (q1 a) (q1 b)) (H.comp (q2 a) (q2 b))
 inv a:=pe (G.inv (q1 a)) (H.inv (q2 a))
 id_comp a:=by simp only [Ya,Yb,G.id_comp,H.id_comp,Yr]
 comp_id a:=by simp only [Ya,Yb,G.comp_id,H.comp_id,Yr]
 assoc a b c:=by simp only [Ya,Yb,G.assoc,H.assoc]
 inv_comp a:=by simp only [Ya,Yb,G.inv_comp,H.inv_comp]
 comp_inv a:=by simp only [Ya,Yb,G.comp_inv,H.comp_inv]
section
variable {G H W:FG}
def p1:FF (Ye G H) G:=⟨q1,q1,fun _=>Ya _ _,fun _ _=>Ya _ _⟩
def p2:FF (Ye G H) H:=⟨q2,q2,fun _=>Yb _ _,fun _ _=>Yb _ _⟩
def pr (F:FF W G) (F':FF W H):FF W (Ye G H) where
 onObj x:=pe (F.1 x) (F'.1 x)
 onHom m:=pe (cH G (Ya _ _).symm (Ya _ _).symm (F.2 m))
   (cH H (Yb _ _).symm (Yb _ _).symm (F'.2 m))
 map_id x:=by
   show _=pe _ _;rw [F.map_id,F'.map_id,YG,YG]
 map_comp f g:=by
   show _=pe _ _;rw [Ya (cH G _ _ (F.2 f)),Ya (cH G _ _ (F.2 g)),Yb (cH G _ _ (F.2 f)),
     Yb (cH G _ _ (F.2 g)),F.map_comp,F'.map_comp,YH _ (Ya _ _).symm,YH _ (Yb _ _).symm]
theorem YF {c d c' d':Fin (Ye G H).objCard} (hc:c=c') (hd:d=d')
   (a:Hm (Ye G H) c d) (b:Hm (Ye G H) c' d')
   (h1:(q1 a).1=(q1 b).1) (h2:(q2 a).1=(q2 b).1):a.1=b.1:=by
 subst hc hd;rw [<- Yr a,<- Yr b,fE h1,fE h2]
theorem Yae (F:FF W G) (F':FF W H) (k:FF W (Ye G H))
   (h1:FC k p1=F) (h2:FC k p2=F'):k=pr F F':=by
 have ho:∀ x,k.1 x=(pr F F').1 x:=fun x=>by
   show k.1 x=pe (F.1 x) (F'.1 x); rw [<- oE h1,<- oE h2]; exact (Yr _).symm
 refine Yk _ _ ho (fun m=>YF (ho _) (ho _) _ _ ((vE h1 m).trans ?_) ((vE h2 m).trans ?_))
 . exact ((cA Fin.val (Ya _ _)).trans (Yc _ _ _)).symm
 . exact ((cA Fin.val (Yb _ _)).trans (Yc _ _ _)).symm
end
abbrev YaE (K:Nat):FG where
 objCard:=K
 homCard _ _:=1
 id _:=⟨0,z1⟩
 comp _ _:=⟨0,z1⟩
 inv _:=⟨0,z1⟩
 id_comp f:=f1 _ _
 comp_id f:=f1 _ _
 assoc _ _ _:=rfl
 inv_comp _:=rfl
 comp_inv _:=rfl
section
variable {N:Nat} {P:Fin N->Prop}
def LL (N:Nat) (P:Fin N->Prop):List (Fin N) :=
 (List.finRange N).filter (fun i=>@decide (P i) (Classical.propDecidable _))
def dc (k:Fin (LL N P).length):Fin N:=(LL N P)[k.1]
def ec (i:Fin N) (h:P i):Fin (LL N P).length :=
 ⟨(LL N P).idxOf i,List.idxOf_lt_length_of_mem (List.mem_filter.2 ⟨List.mem_finRange i,
   @decide_eq_true _ (Classical.propDecidable _) h⟩)⟩
theorem Yf (i:Fin N) (h:P i):dc (ec i h)=i:=List.getElem_idxOf _
theorem Yz (k:Fin (LL N P).length) (h:P (dc k)):ec (dc k) h=k :=
 fE (List.Nodup.idxOf_getElem (List.Nodup.sublist List.filter_sublist (List.nodup_finRange N)) _ _)
theorem Yl (k:Fin (LL N P).length):P (dc k) :=
 @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.1 (List.getElem_mem (l:=LL N P) k.2)).2
theorem Ym {k:Fin (LL N P).length} {i:Fin N} {h:P i} (e:i=dc k):ec i h=k:=by
 subst e; exact Yz k h
end
structure SD (G:FG) where
 P:Ob G->Prop
 Q:∀ {x y:Ob G},(Hm G x y)->Prop
 hi:∀ x,P x->Q (G.id x)
 hc:∀ {x y z} (a:Hm G x y) (b:Hm G y z),P x->P y ->
   P z->Q a->Q b->Q (G.comp a b)
 hv:∀ {x y} (a:Hm G x y),P x->P y->Q a->Q (G.inv a)
theorem sP {G:FG} (S:SD G) (k:Fin (LL _ S.P).length):S.P (dc k):=Yl k
theorem sQ {G:FG} (S:SD G) {i j:Ob G} (k:Fin (LL _ (@SD.Q G S i j)).length):S.Q (dc k):=Yl k
abbrev Yi {G:FG} (S:SD G):FG where
 objCard:=(LL _ S.P).length
 homCard i j:=(LL _ (@SD.Q G S (dc i) (dc j))).length
 id i:=ec (G.id (dc i)) (S.hi _ (sP S i))
 comp a b:=ec (G.comp (dc a) (dc b)) (S.hc (dc a) (dc b) (sP S _) (sP S _) (sP S _) (Yl a) (Yl b))
 inv a:=ec (G.inv (dc a)) (S.hv (dc a) (sP S _) (sP S _) (Yl a))
 id_comp a:=Ym (by simp only [Yf,G.id_comp])
 comp_id a:=Ym (by simp only [Yf,G.comp_id])
 assoc a b c:=Ym (by simp only [Yf,G.assoc])
 inv_comp a:=Ym (by simp only [Yf,G.inv_comp])
 comp_inv a:=Ym (by simp only [Yf,G.comp_inv])
section
variable {G W:FG} (S:SD G)
theorem Qc {a b a' b':Ob G} (ha:a=a') (hb:b=b') (m:Hm G a b)
   (h:S.Q m):S.Q (cH G ha hb m):=by subst ha hb; exact h
theorem Yaf (i:Fin (Yi S).objCard):dc ((Yi S).id i)=G.id (dc i):=Yf _ (S.hi _ (sP S i))
theorem Yag {i j k:Fin (Yi S).objCard} (a:Hm (Yi S) i j) (b:Hm (Yi S) j k) :
   dc ((Yi S).comp a b)=G.comp (dc a) (dc b) :=
 Yf _ (S.hc (dc a) (dc b) (sP S _) (sP S _) (sP S _) (Yl a) (Yl b))
def io:FF (Yi S) G:=⟨dc,dc,Yaf S,Yag S⟩
def Yn (F:FF W G) (hP:∀ x,S.P (F.1 x))
   (hQ:∀ {x y} (m:Hm W x y),S.Q (F.2 m)):FF W (Yi S) where
 onObj x:=ec _ (hP x)
 onHom m:=ec (cH G (Yf _ _).symm (Yf _ _).symm (F.2 m)) (Qc S _ _ _ (hQ m))
 map_id x:=Ym ((cA (cH G _ _) (F.map_id x)).trans ((YG _).trans (Yaf S _).symm))
 map_comp f g:=Ym ((cA (cH G _ _) (F.map_comp f g)).trans ((YH _ (Yf _ _).symm _ _ _).trans
   ((c2 G.comp (Yf _ (Qc S _ _ _ (hQ f))).symm (Yf _ (Qc S _ _ _ (hQ g))).symm).trans
   (Yag S _ _).symm)))
theorem Yah {i j i' j':Fin (Yi S).objCard} (hi:i=i') (hj:j=j')
   (a:Hm (Yi S) i j) (b:Hm (Yi S) i' j') (h:(dc a).1=(dc b).1) :
   a.1=b.1:=by
 subst hi hj;rw [<- Yz a (Yl a),<- Yz b (Yl b)];have:dc a=dc b:=fE h;simp only [this]
theorem YaF (k k':FF W (Yi S))
   (h:FC k (io S)=FC k' (io S)):k=k':=by
 have ho:∀ x,k.1 x=k'.1 x:=fun x=>by
   rw [<- Yz (k.1 x) (Yl _)]; exact Ym (oE h x:dc (k.1 x)=dc (k'.1 x))
 exact Yk _ _ ho (fun m=>Yah S (ho _) (ho _) _ _ (vE h m:(dc (k.2 m)).1=(dc (k'.2 m)).1))
theorem YA (F:FF W G) hP hQ:FC (Yn S F hP hQ) (io S)=F :=
 Yk _ _ (fun x=>Yf (F.1 x) (hP x))
   (fun m=>(cA Fin.val (Yf (cH G _ _ (F.2 m)) (Qc S _ _ _ (hQ m)))).trans (Yc _ _ _))
end
section
variable {G:FG} {a b c a' b' c':Ob G}
theorem YaG (h:a=a'):(G.id a).1=(G.id a').1:=by subst h; rfl
theorem Yo (ha:a=a') (hb:b=b') (hc:c=c') {u:Hm G a b} {u':Hm G a' b'}
   {v:Hm G b c} {v':Hm G b' c'} (h1:u.1=u'.1) (h2:v.1=v'.1) :
   (G.comp u v).1=(G.comp u' v').1:=by
 subst ha hb hc; rw [fE h1,fE h2]
theorem YaH (ha:a=a') (hb:b=b') {u:Hm G a b} {u':Hm G a' b'}
   (h1:u.1=u'.1):(G.inv u).1=(G.inv u').1:=by
 subst ha hb; rw [fE h1]
end
section
variable {G H W:FG}
theorem Yai (F:FF W G) (F':FF W H):FC (pr F F') p1=F :=
 Yk _ _ (fun _=>Ya _ _) (fun _=>(cA Fin.val (Ya _ _)).trans (Yc _ _ _))
theorem Yaj (F:FF W G) (F':FF W H):FC (pr F F') p2=F' :=
 Yk _ _ (fun _=>Yb _ _) (fun _=>(cA Fin.val (Yb _ _)).trans (Yc _ _ _))
end
section
variable {A B E:FG} (f:FF A B) (p:FF E B)
theorem pq {c c':Fin (Ye A E).objCard} {a:Hm A (q1 c) (q1 c')} {b:Hm E (q2 c) (q2 c')}
   (h:(f.2 a).1=(p.2 b).1):(f.2 (q1 (pe a b))).1=(p.2 (q2 (pe a b))).1:=by
 rw [Ya,Yb]; exact h
def Yh:SD (Ye A E) where
 P c:=f.1 (q1 c)=p.1 (q2 c)
 Q h:=(f.2 (q1 h)).1=(p.2 (q2 h)).1
 hi x hx:=pq f p (by rw [f.map_id,p.map_id]; exact YaG hx)
 hc u v hx hy hz hu hv:=pq f p (by rw [f.map_comp,p.map_comp]; exact Yo hx hy hz hu hv)
 hv u hx hy hu:=pq f p (by rw [fi,fi]; exact YaH hx hy hu)
theorem YM {y:Ob A} {e:Ob E} (h:f.1 y=p.1 e) :
   (Yh f p).P (pe y e):=by
 show f.1 (q1 (pe y e))=p.1 (q2 (pe y e)); rw [Ya,Yb]; exact h
def YN:FF (Yi (Yh f p)) A:=FC (io _) p1
def YaI:PullbackSquare FinGrpdCat f p where
 obj:=Yi (Yh f p)
 fst:=YN f p
 snd:=FC (io _) p2
 comm:=Yk _ _ (fun o=>sP (Yh f p) o) (fun m=>sQ (Yh f p) m)
 lift u v h:=Yn (Yh f p) (pr u v)
   (fun x=>YM f p (oE h x))
   (fun m=>pq f p ((Yp f _ _ _).trans ((vE h m).trans (Yp p _ _ _).symm)))
 lift_fst u v h:=(cA (fun t=>FC t p1) (YA _ _ _ _)).trans (Yai _ _)
 lift_snd u v h:=(cA (fun t=>FC t p2) (YA _ _ _ _)).trans (Yaj _ _)
 lift_uniq u v h k h1 h2:=YaF _ _ _ ((Yae u v (FC k (io _)) h1 h2).trans (YA _ _ _ _).symm)
theorem YaJ (hp:IF p):IF (YN f p):=by
 intro o y g;change (Hm A (q1 (dc o)) y) at g;have hc:f.1 (q1 (dc o))=p.1 (q2 (dc o)):=sP (Yh f p) o;obtain ⟨e',hE,v,hv⟩:=hp (q2 (dc o)) (f.1 y) (cH B hc rfl (f.2 g));have hP:=YM f p hE.symm;have e1:y=q1 (dc (ec (P:=(Yh f p).P) _ hP)):=by rw [Yf,Ya]
 have e2:e'=q2 (dc (ec (P:=(Yh f p).P) _ hP)):=by rw [Yf,Yb]
 have hQ:(Yh f p).Q (pe (cH A rfl e1 g) (cH E rfl e2 v)):=pq f p (
   (Yp f _ _ g).trans ((((Yc _ _ _).symm.trans (cA Fin.val hv.symm)).trans
     (Yt hE _)).trans (Yp p _ _ v).symm))
 refine ⟨ec _ hP,e1.symm,ec (P:=(Yh f p).Q) _ hQ,fE ((Yt _ _).trans ?_)⟩;show (q1 (dc (ec _ hQ))).1=g.1;rw [Yf (pe (cH A rfl e1 g) (cH E rfl e2 v)) hQ,Ya (cH A rfl e1 g),Yc]
theorem YaK (hp:IF p) (hw:GE p):GE (YN f p):=by
 refine ⟨fun m1 m2 e=>?_,fun {o o'} g=>?_,fun y=>?_⟩
 . have h1:(f.2 (q1 (dc m1))).1=(p.2 (q2 (dc m1))).1:=sQ (Yh f p) m1;have h2:(f.2 (q1 (dc m2))).1=(p.2 (q2 (dc m2))).1:=sQ (Yh f p) m2;have e':q1 (dc m1)=q1 (dc m2):=e;have e2:q2 (dc m1)=q2 (dc m2):=hw.1 _ _ (fE (by rw [<- h1,<- h2,e']))
   have:dc m1=dc m2:=by rw [<- Yr (dc m1),<- Yr (dc m2),e',e2]
   exact (Yz m1 (Yl m1)).symm.trans (Ym this)
 . change (Hm A (q1 (dc o)) (q1 (dc o'))) at g;have hc:f.1 (q1 (dc o))=p.1 (q2 (dc o)):=sP (Yh f p) o;have hc':f.1 (q1 (dc o'))=p.1 (q2 (dc o')):=sP (Yh f p) o';obtain ⟨v,hv⟩:=hw.2.1 (cH B hc hc' (f.2 g));have hQ:(Yh f p).Q (pe g v):=pq f p (by rw [hv,Yc])
   exact ⟨ec _ hQ,by show q1 (dc (ec _ hQ))=g; rw [Yf,Ya]⟩
 . obtain ⟨e,⟨β⟩⟩:=hw.2.2 (f.1 y);obtain ⟨e',hE,_,_⟩:=hp e (f.1 y) β;have hP:=YM f p hE.symm;exact ⟨ec _ hP,⟨cH A (by show y=q1 (dc (ec _ hP)); rw [Yf,Ya]) rfl (A.id y)⟩⟩
end
theorem Yak {G H:FG} {a b a' b':Fin (Ye G H).objCard} (ha:a=a') (hb:b=b')
   (t:Hm (Ye G H) a b):(q1 (cH (Ye G H) ha hb t)).1=(q1 t).1:=by subst ha hb; rfl
theorem Yal {G H:FG} {a b a' b':Fin (Ye G H).objCard} (ha:a=a') (hb:b=b')
   (t:Hm (Ye G H) a b):(q2 (cH (Ye G H) ha hb t)).1=(q2 t).1:=by subst ha hb; rfl
def bd (X:FG):Nat :=
 (List.finRange (X.objCard*X.objCard)).foldr (fun c m=>max (X.homCard (q1 c) (q2 c)) m) 0
theorem Yam (X:FG) (x y:Ob X):X.homCard x y<=bd X:=by
 have:∀ (l:List (Fin (X.objCard*X.objCard))) c,c ∈ l ->
     X.homCard (q1 c) (q2 c)<=l.foldr (fun c m=>max (X.homCard (q1 c) (q2 c)) m) 0:=by
   intro l; induction l with
   | nil=>intro c h; cases h
   | cons d l ih =>
     intro c h; simp only [List.foldr];cases h with
     | head=>exact Nat.le_max_left _ _
     | tail _ h=>exact Nat.le_trans (ih c h) (Nat.le_max_right _ _)
 have h:=this _ (pe x y) (List.mem_finRange _);rw [Ya,Yb] at h; exact h
abbrev YB (X:FG):=Ye (Ye X X) (YaE (bd X))
def aP (X:FG) (c:Fin (YB X).objCard):Prop:=(q2 c).1<X.homCard (q1 (q1 c)) (q2 (q1 c))
theorem Yan (X:FG) {t:Fin (Ye X X).objCard} {k:Fin (bd X)} (h:k.1<X.homCard (q1 t) (q2 t)) :
   aP X (pe t k):=by unfold aP; rw [Yb,Ya]; exact h
def SP (X:FG):SD (YB X) where
 P:=aP X
 Q {c c'} h:=∀ (hc:aP X c) (hc':aP X c'),
   X.comp (q1 (q1 h)) ⟨(q2 c').1,hc'⟩=X.comp ⟨(q2 c).1,hc⟩ (q2 (q1 h))
 hi c _ h1 h2:=by simp only [Ye,Ya,Yb,X.id_comp,X.comp_id]
 hc a b _ hy _ ha hb h1 h3:=by
   simp only [Ye,Ya,Yb];rw [X.assoc,hb hy h3,<- X.assoc,ha h1 hy,X.assoc]
 hv a _ _ ha h1 h2:=by
   simp only [Ye,Ya,Yb];refine cr (m:=q2 (q1 a)) ?_;rw [X.assoc,<- ha h2 h1,ia,X.assoc,X.inv_comp,X.comp_id]
section
variable (X:FG)
abbrev PO:=Yi (SP X)
def d0:FF (PO X) X:=FC (io _) (FC p1 p1)
def d1:FF (PO X) X:=FC (io _) (FC p1 p2)
def YO (x:Ob X):Fin (bd X):=⟨(X.id x).1,Nat.lt_of_lt_of_le (X.id x).2 (Yam X x x)⟩
def Yw:FF X X:=⟨fun x=>x,fun m=>m,fun _=>rfl,fun _ _=>rfl⟩
def rf:FF X (YB X) :=
 pr (pr (Yw X) (Yw X)) ⟨YO X,fun _=>⟨0,z1⟩,fun _=>rfl,fun _ _=>rfl⟩
theorem YC (x:Ob X):q1 (q1 ((rf X).1 x))=x:=by simp only [rf,pr,Yw,Ya]
theorem YD (x:Ob X):q2 (q1 ((rf X).1 x))=x:=by simp only [rf,pr,Yw,Ya,Yb]
theorem YP (x:Ob X):(q2 ((rf X).1 x)).1=(X.id x).1:=cA Fin.val (Yb _ (YO X x))
theorem YQ {x y:Ob X} (m:Hm X x y):(q1 (q1 ((rf X).2 m))).1=m.1 :=
 (cA (fun t=>(q1 t).1) (Ya _ _)).trans ((Yak _ _ _).trans
   ((cA Fin.val (Ya _ _)).trans (Yc _ _ _)))
theorem YR {x y:Ob X} (m:Hm X x y):(q2 (q1 ((rf X).2 m))).1=m.1 :=
 (cA (fun t=>(q2 t).1) (Ya _ _)).trans ((Yal _ _ _).trans
   ((cA Fin.val (Yb _ _)).trans (Yc _ _ _)))
theorem YS {x y:Ob X} (m:Hm X x y):(SP X).Q ((rf X).2 m):=by
 intro hc hc';apply fE;rw [Yo (YC X x) (YC X y) (YD X y) (u':=m) (v':=X.id y) (YQ X m) (YP X y),
   Yo (YC X x) (YD X x) (YD X y) (u':=X.id x) (v':=m) (YP X x) (YR X m),X.comp_id,X.id_comp]
theorem Yao (x:Ob X):(SP X).P ((rf X).1 x) :=
 Yan X (by show (YO X x).1<X.homCard (q1 (pe x x)) (q2 (pe x x)); rw [Ya,Yb]; exact (X.id x).2)
def refl:FF X (PO X) :=
 Yn (SP X) (rf X) (Yao X) (fun m=>YS X m)
end
theorem Yap {G H:FG} {a b a' b':Fin (Ye G H).objCard} (ha:a=a') (hb:b=b')
   (t:Hm (Ye G H) a b) :
   q1 (cH (Ye G H) ha hb t)=cH G (cA q1 ha) (cA q1 hb) (q1 t):=by subst ha hb; rfl
section
variable (X:FG)
theorem YT:FC (refl X) (d0 X)=Yw X :=
 (cA (fun t=>FC t (FC p1 p1)) (YA _ _ _ _)).trans
   (Yk _ _ (YC X) (YQ X))
theorem YaL:FC (refl X) (d1 X)=Yw X :=
 (cA (fun t=>FC t (FC p1 p2)) (YA _ _ _ _)).trans
   (Yk _ _ (YD X) (YR X))
theorem eo (x:Ob X):dc ((refl X).1 x)=(rf X).1 x:=Yf _ (Yao X x)
theorem Ys (x:Ob X):q1 (q1 (dc ((refl X).1 x)))=x :=
 (cA (fun c=>q1 (q1 c)) (eo X x)).trans (YC X x)
theorem Yx (x:Ob X):q2 (q1 (dc ((refl X).1 x)))=x :=
 (cA (fun c=>q2 (q1 c)) (eo X x)).trans (YD X x)
theorem rK (x:Ob X):(q2 (dc ((refl X).1 x))).1=(X.id x).1 :=
 (cA (fun c=>(q2 c).1) (eo X x)).trans (YP X x)
theorem YaM {x y:Ob X} (m:Hm X x y):(q1 (q1 (dc ((refl X).2 m)))).1=m.1 :=
 (cA (fun t=>(q1 (q1 t)).1) (Yf _ (Qc _ _ _ _ (YS X m)))).trans
   ((cA (fun t=>(q1 t).1) (Yap _ _ _)).trans ((Yak _ _ _).trans (YQ X m)))
theorem YaN {x y:Ob X} (m:Hm X x y):(q2 (q1 (dc ((refl X).2 m)))).1=m.1 :=
 (cA (fun t=>(q2 (q1 t)).1) (Yf _ (Qc _ _ _ _ (YS X m)))).trans
   ((cA (fun t=>(q2 t).1) (Yap _ _ _)).trans ((Yal _ _ _).trans (YR X m)))
theorem YaO:GE (refl X):=by
 refine ⟨fun m1 m2 e=>fE ((vE (YT X) m1).symm.trans
   ((cA (fun t=>((d0 X).2 t).1) e).trans (vE (YT X) m2))),fun {x y} h=>?_,fun o=>?_⟩
 . have hq:=sQ (SP X) h (sP (SP X) _) (sP (SP X) _);let A:=q1 (q1 (dc h));refine ⟨cH X (Ys X x) (Ys X y) A,?_⟩;have hA:A.1=(q2 (q1 (dc h))).1:=by
     have:=cA Fin.val hq;rw [Yo (Ys X x) (Ys X y) (Yx X y) (u':=cH X (Ys X x) (Ys X y) A) (v':=X.id y)
       (Yc _ _ _).symm (rK X y),X.comp_id,Yc,
       Yo (Ys X x) (Yx X x) (Yx X y) (u':=X.id x) (v':=cH X (Yx X x) (Yx X y) (q2 (q1 (dc h))))
       (rK X x) (Yc _ _ _).symm,X.id_comp,Yc] at this
     exact this
   refine fE (Yah (SP X) rfl rfl _ _ (YF rfl rfl _ _ (YF rfl rfl _ _ ?_ ?_) (cA Fin.val (f1 _ _))))
   . exact (YaM X _).trans (Yc _ _ _)
   . exact (YaN X _).trans ((Yc _ _ _).trans hA)
 . let c:=dc o;have hc:(SP X).P c:=sP (SP X) o;let x:=q1 (q1 c);let g:Hm X x (q2 (q1 c)):=⟨(q2 c).1,hc⟩;have e1:x=q1 (q1 (dc ((refl X).1 x))):=(Ys X x).symm;have e2:x=q2 (q1 (dc ((refl X).1 x))):=(Yx X x).symm;let a:=cH X e1 rfl (X.id x);let b:=cH X e2 rfl g;have hQ:(SP X).Q (pe (pe a b) (⟨0,z1⟩:Fin 1):Hm (YB X) (dc ((refl X).1 x)) c):=by
     intro h1 h2;apply fE;show (X.comp (q1 (q1 (pe (pe a b) _))) _).1=(X.comp _ (q2 (q1 (pe (pe a b) _)))).1;rw [Ya,Ya,Yb];rw [Yo e1.symm rfl rfl (u':=X.id x) (v':=g) (Yc _ _ _) rfl,
       Yo e1.symm e2.symm rfl (u':=X.id x) (v':=g) (rK X x) (Yc _ _ _)]
   exact ⟨x,⟨ec _ hQ⟩⟩
theorem YaP:IF (pr (d0 X) (d1 X)):=by
 intro o t w;let g:Hm X (q1 (q1 (dc o))) (q2 (q1 (dc o))):=⟨_,sP (SP X) o⟩;let a:Hm X (q1 (q1 (dc o))) (q1 t):=cH X (Ya _ _) rfl (q1 w);let b:Hm X (q2 (q1 (dc o))) (q2 t):=cH X (Yb _ _) rfl (q2 w);let g':=X.comp (X.inv a) (X.comp g b);have hP:(SP X).P (pe t ⟨g'.1,Nat.lt_of_lt_of_le g'.2 (Yam X _ _)⟩):=Yan X g'.2;obtain ⟨o',eo'⟩:∃ o',dc o'=pe t _:=⟨_,Yf _ hP⟩;have ex:q1 t=q1 (q1 (dc o')):=by rw [eo',Ya]
 have ey:q2 t=q2 (q1 (dc o')):=by rw [eo',Ya]
 let a':=cH X rfl ex a;let b':=cH X rfl ey b;have hQ:(SP X).Q (pe (pe a' b') (⟨0,z1⟩:Fin 1):Hm (YB X) (dc o) (dc o')):=by
   intro h1 h2; apply fE;show (X.comp (q1 (q1 (pe (pe a' b') _))) _).1=(X.comp _ (q2 (q1 (pe (pe a' b') _)))).1;rw [Ya,Ya,Yb,Yo rfl ex.symm ey.symm (u':=a) (v':=g') (Yc _ _ _) (by show (q2 (dc o')).1=_; rw [eo',Yb]),
     Yo rfl rfl ey.symm (u':=g) (v':=b) rfl (Yc _ _ _),ai]
 have hO:(pr (d0 X) (d1 X)).1 o'=t:=by
   show pe (q1 (q1 (dc o'))) (q2 (q1 (dc o')))=t;rw [<- ex,<- ey,Yr]
 refine ⟨o',hO,ec _ hQ,fE ((Yt _ _).trans (YF rfl hO _ _ ?_ ?_))⟩
 . refine ((cA Fin.val (Ya _ _)).trans (Yc _ _ _)).trans ?_;show (q1 (q1 (dc (ec _ hQ)))).1=_;rw [Yf _ hQ,Ya,Ya,Yc,Yc]; rfl
 . refine ((cA Fin.val (Yb _ _)).trans (Yc _ _ _)).trans ?_;show (q2 (q1 (dc (ec _ hQ)))).1=_;rw [Yf _ hQ,Ya,Yb,Yc,Yc]; rfl
end
def YaQ (X:FG):FF X ptGrpd :=
 ⟨fun _=>⟨0,z1⟩,fun _=>⟨0,z1⟩,fun _=>rfl,fun _ _=>rfl⟩
def YaR:BrownCFO FinGrpdCat where
 W _ _ F:=GE F
 F _ _ F:=IF F
 W_iso f h:=Yas f h
 W_two_of_three_comp _ _ hf hg:=Yat hf hg
 W_two_of_three_left _ _ hg hfg:=Yau hg hfg
 W_two_of_three_right _ _ hf hfg:=Yav hf hfg
 F_iso f h:=Yaw f h
 F_comp _ _ hf hg:=Yax hf hg
 term:=ptGrpd
 isTerm:=⟨YaQ,fun X f=>Yk _ _ (fun _=>f1 _ _) (fun _=>cA Fin.val (f1 _ _))⟩
 all_fibrant X x y g:=⟨x,f1 _ _,X.id x,f1 _ _⟩
 pullback_of_fib f p _:=YaI f p
 F_pullback f p hp:=YaJ f p hp
 AF_pullback f p hp hw:=YaK f p hp hw
 binProd X Y:=⟨Ye X Y,p1,p2,fun F G=>pr F G,Yai,Yaj,fun F G k h1 h2=>Yae F G k h1 h2⟩
 pathObj X:=⟨PO X,refl X,d0 X,d1 X,YaO X,YT X,YaL X,YaP X⟩
theorem YaS:type_of% @main:=by
 refine ⟨?_,?_,?_,⟨⟨YaR,fun _=>Iff.rfl,fun _=>Iff.rfl⟩,?_,?_,?_⟩⟩
 . intro C cfo A B D i g P hi;refine ⟨fun Z u H h=>hi _ (YW cfo Z) H u h.symm,?_,?_,?_⟩
   . intro Z u v H h0 h1;obtain ⟨Ht,e1,e2⟩:=hi _ (YW cfo Z) H u h0.symm;have hc:C.comp i (C.comp Ht (cfo.pathObj Z).d1)=C.comp g v:=by
       rw [<- C.assoc,e1,h1]
     exact ⟨P.desc _ _ hc,Ht,P.inr_desc _ _ _,e1,e2,(P.inl_desc _ _ _).symm⟩
   . intro Z;let PZ:=cfo.pathObj Z;have hid:IsIso C (C.id PZ.obj):=⟨⟨C.id _,C.id_comp _,C.id_comp _⟩⟩;exact ⟨⟨PZ.obj,C.id _,C.id _,C.id _,cfo.W_iso _ hid,C.id_comp _,C.id_comp _,rfl,rfl,
       cfo.F_iso _ hid,cfo.W_iso _ hid⟩⟩
   . intro Z P2Z w0 w1 KB KD M h0 h1 h2 h3 h4 h5;obtain ⟨L,eL1,eL2⟩:=hi _ P2Z.e0_af M KB h4.symm;have hc:C.comp i (C.comp L P2Z.e1)=C.comp g KD:=by rw [<- C.assoc,eL1,h5]
     refine ⟨P.desc _ _ hc,?_,?_,P.inr_desc _ _ _⟩
     . refine YU P _ _ ?_ ?_
       . rw [<- C.assoc,P.inl_desc,C.assoc,<- P2Z.same_d0,<- C.assoc,eL2,h0]
       . rw [<- C.assoc,P.inr_desc,h2]
     . refine YU P _ _ ?_ ?_
       . rw [<- C.assoc,P.inl_desc,C.assoc,<- P2Z.same_d1,<- C.assoc,eL2,h1]
       . rw [<- C.assoc,P.inr_desc,h3]
 . intro C cfo B D S Z w0 w1;have ext:∀ {Y:C.Obj} (k k':C.Hom S.obj Y),C.comp S.inl k=C.comp S.inl k' ->
       C.comp S.inr k=C.comp S.inr k'->k=k':=fun k k' h1 h2 =>
     (S.desc_uniq _ _ k h1 h2).trans (S.desc_uniq _ _ k' rfl rfl).symm
   constructor
   . rintro ⟨K,h0,h1⟩;exact ⟨⟨C.comp S.inl K,by rw [C.assoc,h0],by rw [C.assoc,h1]⟩,
       ⟨C.comp S.inr K,by rw [C.assoc,h0],by rw [C.assoc,h1]⟩⟩
   . rintro ⟨⟨KB,a0,a1⟩,⟨KD,b0,b1⟩⟩;refine ⟨S.desc KB KD,ext _ _ ?_ ?_,ext _ _ ?_ ?_⟩ <;>
       rw [<- C.assoc] <;> simp only [S.inl_desc,S.inr_desc] <;> assumption
 . intro C cfo J adj hL;have hR:∀ {X Y:C.Obj} (f:C.Hom X Y),cfo.W X Y f ->
       LevelwiseW cfo J _ _ ((constFunctor C J).map f):=fun _ hw _=>hw
   refine ⟨⟨Yg _ @hL,Yg _ @hR,fun _=>rfl,fun _=>rfl,fun _=>rfl,Yv _ @hL,fun _=>rfl,
     Yv _ @hR,
     fun X=>LocHom.ofHom (adj.unit X),fun Y=>LocHom.ofHom (adj.counit Y),?_,?_,?_,?_⟩⟩
   . intro X1 X2 p;refine Yac (fun X=>X) _ (fun p=>p) (fun p=>Yg _ @hR (Yg _ @hL p)) (fun _ _=>rfl)
       (fun p q=>(cA _ (Yv _ @hL p q)).trans (Yv _ @hR _ _)) (fun _=>rfl) (fun _=>rfl) (fun X=>LocHom.ofHom (adj.unit X)) ?_ p
     intro X Y f;exact (Yu _ _).trans ((cA LocHom.ofHom (adj.unit_nat f)).trans (Yu _ _).symm)
   . intro Y1 Y2 q;refine Yac _ (fun X=>X) (fun p=>Yg _ @hL (Yg _ @hR p)) (fun p=>p)
       (fun p q=>(cA _ (Yv _ @hR p q)).trans (Yv _ @hL _ _)) (fun _ _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun Y=>LocHom.ofHom (adj.counit Y)) ?_ q
     intro X Y f;exact (Yu _ _).trans ((cA LocHom.ofHom (adj.counit_nat f)).trans (Yu _ _).symm)
   . intro X;exact (Yu _ _).trans ((cA LocHom.ofHom (adj.triangle_left X)).trans (Yab _))
   . intro Y;exact (Yu _ _).trans ((cA LocHom.ofHom (adj.triangle_right Y)).trans (Yab _))
 . rintro ⟨S,inj,h⟩;obtain ⟨n,m,h1,_,e⟩:=Yay S.objCard (fun n=>((inj n).1 ⟨0,z1⟩).1)
     (fun n _=>((inj n).1 _).2)
   obtain ⟨d,hd,_⟩:=h twoPtGrpd (fun j=>YE twoPtGrpd (if j=n then ⟨0,by decide⟩ else ⟨1,by decide⟩))
   have a:=cA (fun F=>(FinGrpdFunctor.onObj F ⟨0,z1⟩).1) (hd n)
   have b:=cA (fun F=>(FinGrpdFunctor.onObj F ⟨0,z1⟩).1) (hd m)
   have e':(inj n).1 ⟨0,z1⟩=(inj m).1 ⟨0,z1⟩:=fE e;simp only [FinGrpdFunctor.comp,YE,e',if_neg (Nat.ne_of_gt h1),if_true] at a b;omega
 . refine ⟨⟨ptGrpd,FinGrpdCat.id _,FinGrpdCat.id _,rfl,fun u _ _=>u,fun _ _ _=>rfl,
     fun u v h=>?_,fun _ _ _ k h1 _=>h1⟩,rfl⟩
   have:=cA (fun F=>FinGrpdFunctor.onObj F (⟨0,by decide⟩:Fin 2)) h
   exact (YI u v this :)
 . intro cfo hW hF;let PZ:=cfo.pathObj bz2Grpd;let Q:=cfo.binProd bz2Grpd bz2Grpd;let G:FG:=PZ.obj;let pr:FF G Q.obj:=Q.lift PZ.d0 PZ.d1;have hd0:FC pr Q.fst=PZ.d0:=Q.lift_fst _ _;have hd1:FC pr Q.snd=PZ.d1:=Q.lift_snd _ _;let triv:FF bz2Grpd bz2Grpd :=
     ⟨fun x=>x,fun _=>⟨0,Nat.zero_lt_succ 1⟩,fun _=>rfl,fun _ _=>rfl⟩
   let Lf:FF bz2Grpd Q.obj:=Q.lift triv (FinGrpdCat.id bz2Grpd);have hL1:FC Lf Q.fst=triv:=Q.lift_fst _ _;have hL2:FC Lf Q.snd=FinGrpdCat.id bz2Grpd:=Q.lift_snd _ _;let o0:Ob bz2Grpd:=⟨0,z1⟩;let x0:Ob G:=PZ.refl.1 o0;have hx:pr.1 x0=Lf.1 o0:=by
     have:FinGrpdCat.comp (FinGrpdCat.comp ptToBz2 PZ.refl) pr=FinGrpdCat.comp ptToBz2 Lf :=
       YV Q _ _ (YI _ _ (f1 _ _)) (YI _ _ (f1 _ _))
     exact cA (fun F=>FinGrpdFunctor.onObj F ⟨0,z1⟩) this
   let g:Hm Q.obj (Lf.1 o0) (Lf.1 o0) :=
     Lf.2 (⟨1,by decide⟩:Hm bz2Grpd o0 o0)
   obtain ⟨x',hO,f,hf⟩:=((hF pr).1 PZ.pair_f) x0 (pr.1 x0)
     (cH _ hx.symm hx.symm g)
   have v0:(PZ.d0.2 f).1=0:=by
     rw [<- vE hd0 f];change (Q.fst.2 (pr.2 f)).1=0;rw [<- YZ Q.fst hO,hf];exact (Yp Q.fst _ _ g).trans (vE hL1 _)
   have v1:(PZ.d1.2 f).1=1:=by
     rw [<- vE hd1 f];change (Q.snd.2 (pr.2 f)).1=1;rw [<- YZ Q.snd hO,hf];exact (Yp Q.snd _ _ g).trans (vE hL2 _)
   have full:∀ (n:Hm G x0 x0),∃ a,PZ.refl.2 a=n :=
     fun n=>((hW PZ.refl).1 PZ.refl_w).2.1 (x:=o0) (y:=o0) n
   have noEnd:∀ n:Hm G x0 x0,(PZ.d0.2 n).1=0 ->
       (PZ.d1.2 n).1=1->False:=by
     intro n e0 e1;obtain ⟨a,ha⟩:=full n;have k0:=vE PZ.d0_refl a;have k1:=vE PZ.d1_refl a;change (PZ.d0.2 (PZ.refl.2 a)).1=a.1 at k0;change (PZ.d1.2 (PZ.refl.2 a)).1=a.1 at k1;rw [ha] at k0 k1;omega
   refine ⟨Yaz G x0 x',Yk _ _ (fun _=>f1 _ _) ?_,Yk _ _ (fun _=>f1 _ _) ?_,?_,?_⟩
   . intro i j m; cases Yy m; exact YK PZ.d0 _
   . intro i j m; cases Yy m; exact YK PZ.d1 _
   . intro K hK;have e:x0=x':=by
       have h0:=cA (fun F=>FinGrpdFunctor.onObj F (⟨0,by decide⟩:Fin 2)) hK
       have h1:=cA (fun F=>FinGrpdFunctor.onObj F (⟨1,by decide⟩:Fin 2)) hK
       exact h0.symm.trans h1
     subst e;exact noEnd f v0 v1
   . intro K s β ⟨a0,a1,b0,b1⟩;exact noEnd (G.comp (G.comp (G.inv s) β) (G.inv f)) (YY PZ.d0 s β f a0 b0 v0)
       (YY PZ.d1 s β f a1 b1 v1)
end
end D191
end OMA.S_mo_173605
theorem OMA.solution : type_of% @OMA.S_mo_173605.main:=OMA.S_mo_173605.D191.YaS
